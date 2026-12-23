module

public import Anderson2D.Profiles.TestMartingale
public import Anderson2D.Variation.FirstVariation

/-!
# The grid Doob step at the test `X'_{n,y}`

The integrated grid Doob inequality of §42.4.3 for `V₀(θ(r))` and `V₁^∧(θ(r))` at the sphere
test `X'_{n,y}`, with the refreshes of the grid scores and their decay paid by Abel summation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Kernel

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The chord coordinates are continuous. -/
private theorem gd_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · show Continuous fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.1 / N)
    fun_prop
  · show Continuous fun x : ℝ × ℝ => Real.sin (2 * Real.pi * x.1 / N)
    fun_prop
  · show Continuous fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.2 / N)
    fun_prop
  · show Continuous fun x : ℝ × ℝ => Real.sin (2 * Real.pi * x.2 / N)
    fun_prop

omit [NeZero N] in
/-- `λ_R(x − y)` is jointly continuous for `R > 0`. -/
private theorem gd_lam_cont {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := gd_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

omit [NeZero N] in
/-- `λ_R(x − y) = λ_R(y − x)`. -/
private theorem gd_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
/-- `0 ≤ λ_R ≤ 4c_R²/R²`. -/
private theorem gd_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x − y) = 1`. -/
private theorem gd_lam_int2 {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [gd_lam_symm R x]
  exact sphereLam_integral N hR x

omit [NeZero N] in
private theorem gd_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

omit [NeZero N] in
private theorem gd_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem gd_kerP (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := gd_box_finite N
  induction n with
  | zero =>
    refine ⟨(gd_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := gd_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using gd_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((gd_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (gd_box_meas N) fun y _ =>
          mul_nonneg (gd_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((gd_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (gd_lam_bound hR x y).1]
              exact (gd_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (gd_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (gd_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((gd_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gd_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (gd_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (gd_lam_bound hR x y).1 (gd_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, gd_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((gd_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gd_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (gd_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (gd_lam_bound hR x r.2).1 (gd_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact gd_lam_int2 hR x

/-- `P_n` has unit mass in its first variable. -/
private theorem gd_kerP_left (n : ℕ) (z : ℝ × ℝ) : ∫ x in torusBox N, kerP N n x z = 1 := by
  have := gd_box_finite N
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    obtain ⟨hm, hb, -⟩ := gd_kerP (N := N) n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hint : Integrable (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
        (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((gd_lam_cont hR).measurable.mul
          (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      · change ‖sphereLam N (2 ^ (n + 1)) r.1 r.2 * kerP N n r.2 z‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gd_lam_bound hR r.1 r.2).1
          (hb r.2 z).1)]
        exact mul_le_mul (gd_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
          (le_trans (gd_lam_bound hR r.1 r.2).1 (gd_lam_bound hR r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

end Kernel

section Dens

variable {N : ℕ} [NeZero N]

/-- The chord coordinates are `N`-periodic in the first coordinate. -/
private theorem gd_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The chord coordinates are `N`-periodic in the second coordinate. -/
private theorem gd_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `P_n(z, ·)` is `N`-periodic in each coordinate of its second variable. -/
private theorem gd_kerP_per (n : ℕ) (z : ℝ × ℝ) (a b : ℝ) :
    kerP N n z (a + N, b) = kerP N n z (a, b) ∧ kerP N n z (a, b + N) = kerP N n z (a, b) := by
  induction n generalizing z with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [kerP, sphereLam, lamRaw, gd_chordVec_add_fst]
    · simp only [kerP, sphereLam, lamRaw, gd_chordVec_add_snd]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a + N, b) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).1]
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b + N) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).2]

/-- Reflected integral of a periodic function over one period. -/
private theorem gd_ico_flip {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, f (c - t) = ∫ t in Set.Ico 0 T, f t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_left]
  have h := hf.intervalIntegral_add_eq (c - T) 0
  rw [zero_add] at h
  rw [sub_zero, show c = (c - T) + T by ring]
  rw [show c - T + T - T = c - T by ring]
  exact h

omit [NeZero N] in
/-- A bounded measurable function is integrable on the box. -/
private theorem gd_integrableOn_box {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : IntegrableOn f (torusBox N) := by
  have := gd_box_finite N
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

omit [NeZero N] in
/-- The integral over `[0, N)²` of `g (y − x)` for `N`-periodic `g` is `∫ g`. -/
private theorem gd_box_flip {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (y - x)) (torusBox N) :=
    gd_integrableOn_box (hm.comp (measurable_const.sub measurable_id)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := gd_integrableOn_box hm hB
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  have p1 : ∀ a b, g (a + N, b) = g (a, b) := fun a b => by
    simpa using h1 (a, b)
  have p2 : ∀ a b, g (a, b + N) = g (a, b) := fun a b => by
    simpa using h2 (a, b)
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (y - (a, b))
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (y.1 - a, b) := by
        congr 1
        funext a
        exact gd_ico_flip hN (fun b => g (y.1 - a, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        gd_ico_flip hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

omit [NeZero N] in
/-- A density of the torus is bounded in absolute value. -/
private theorem gd_dens_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) :
    |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
/-- The mass of the reflected density. -/
private theorem gd_dens_flip {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = 1 := by
  rw [gd_box_flip hg.meas (gd_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

/-- The convolved integrand is jointly measurable. -/
private theorem gd_conv_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      g (r.1.1 - r.2) * kerP N n r.2 r.1.2 :=
  (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
    ((gd_kerP (N := N) n).1.comp (measurable_snd.prodMk measurable_fst.snd))

/-- The kernel `G_{n,y}` is a density of the torus with the same sup bound. -/
private theorem gd_gKer_density {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) : TorusDensity N C₀ L (gKer N n g y) := by
  have hfin := gd_box_finite N
  cases n with
  | zero =>
    refine ⟨hg.meas.comp (measurable_const.sub measurable_id), fun x => hg.nonneg _,
      fun x => hg.le _, fun x => ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · show g (y - (x + ((N : ℝ), 0))) = g (y - x)
        have := (hg.periodic (y - (x + ((N : ℝ), 0)))).1
        rw [show y - (x + ((N : ℝ), 0)) + ((N : ℝ), 0) = y - x by
          ext <;> simp <;> ring] at this
        exact this.symm
      · show g (y - (x + (0, (N : ℝ)))) = g (y - x)
        have := (hg.periodic (y - (x + (0, (N : ℝ))))).2
        rw [show y - (x + (0, (N : ℝ))) + (0, (N : ℝ)) = y - x by
          ext <;> simp <;> ring] at this
        exact this.symm
    · exact gd_dens_flip hg y
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := gd_kerP (N := N) n
    have hC : ∀ z, 0 ≤ g (y - z) := fun z => hg.nonneg _
    have hB : ∀ z x, 0 ≤ g (y - z) * kerP N n z x ∧
        g (y - z) * kerP N n z x ≤ C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4) := fun z x =>
      ⟨mul_nonneg (hC z) (hkb z x).1,
        mul_le_mul (hg.le (y - z)) (hkb z x).2 (hkb z x).1
          (le_trans (hg.nonneg (y - z)) (hg.le (y - z)))⟩
    have hmeas : Measurable fun x => ∫ z in torusBox N, g (y - z) * kerP N n z x := by
      have hF : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => g (y - q.2) * kerP N n q.2 q.1 :=
        (hg.meas.comp (measurable_const.sub measurable_snd)).mul
          (hkm.comp (measurable_snd.prodMk measurable_fst))
      exact (hF.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (torusBox N))).measurable
    have hintz : ∀ x, IntegrableOn (fun z => g (y - z) * kerP N n z x) (torusBox N) := fun x =>
      gd_integrableOn_box ((hg.meas.comp (measurable_const.sub measurable_id)).mul
        (hkm.comp (measurable_id.prodMk measurable_const)))
        (B := C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4))
        fun z => by rw [abs_of_nonneg (hB z x).1]; exact (hB z x).2
    refine ⟨hmeas, fun x => setIntegral_nonneg (gd_box_meas N) fun z _ => (hB z x).1, fun x => ?_,
      fun x => ?_, ?_⟩
    · show ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
      calc ∫ z in torusBox N, g (y - z) * kerP N n z x
          ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
            refine setIntegral_mono_on (hintz x) ?_ (gd_box_meas N) fun z _ =>
              mul_le_mul_of_nonneg_right (hg.le _) (hkb z x).1
            refine Integrable.const_mul ?_ _
            exact gd_integrableOn_box (hkm.comp (measurable_id.prodMk measurable_const))
              (B := sphereC N 1 ^ 2 * 4) fun z => by
                rw [abs_of_nonneg (hkb z x).1]; exact (hkb z x).2
        _ = C₀ / L ^ 2 := by rw [integral_const_mul, gd_kerP_left, mul_one]
    · refine ⟨?_, ?_⟩
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + ((N : ℝ), 0)) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (gd_kerP_per (N := N) n z x.1 x.2).1
        have e : x + ((N : ℝ), 0) = (x.1 + N, x.2) := by ext <;> simp
        rw [e, this]
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + (0, (N : ℝ))) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (gd_kerP_per (N := N) n z x.1 x.2).2
        have e : x + (0, (N : ℝ)) = (x.1, x.2 + N) := by ext <;> simp
        rw [e, this]
    · show ∫ x in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
      have hint : Integrable (Function.uncurry fun x z => g (y - z) * kerP N n z x)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact ((hg.meas.comp (measurable_const.sub measurable_snd)).mul
            (hkm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖g (y - r.2) * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (hB r.2 r.1).1]
          exact (hB r.2 r.1).2
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hk1, mul_one]
      exact gd_dens_flip hg y

/-- `G_{n,y}(x)` is jointly measurable in `(y, x)`. -/
private theorem gd_gKer_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g q.1 q.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    exact ((gd_conv_meas hg n).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

end Dens

section MartLayer

open Anderson2D.Clock ProbabilityTheory

variable {m n : ℕ}

/-- The seed of a node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem gd_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of a step before node `j` is measurable with respect to the past of node `j`. -/
private theorem gd_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (gd_seed_meas (Nat.succ_le_of_lt h)))

/-- The event `{a ∈ A_i}` with `i ≤ j` belongs to the past of node `j`. -/
private theorem gd_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    gd_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift `y_j(a)` as a sum over the steps before node `j`. -/
private theorem gd_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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
private theorem gd_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => gd_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (gd_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (gd_coin_meas hij a (measurableSet_singleton true)).inter
    (gd_mem_rung_meas hij.le a).compl

/-- The node times are nondecreasing. -/
private theorem gd_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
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
private theorem gd_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (gd_time_mono g (Nat.le_succ k))

/-- The node times are nonnegative. -/
private theorem gd_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockTime g k := by
  have h0 : clockTime g 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact g.time_zero
  rw [← h0]; exact gd_time_mono g (Nat.zero_le k)

/-- The steps telescope: `Σ_{k ∈ [a, b)} h_k = s_b − s_a`. -/
private theorem gd_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, clockStep g k = clockTime g b - clockTime g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, clockStep]; ring

end MartLayer

section Unitary

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The rows of a unitary matrix are orthonormal. -/
private theorem gd_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    ∑ l, S a l * conj (S c l) = if a = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) a) c
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The columns of a unitary matrix are orthonormal. -/
private theorem gd_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (l m : κ) :
    ∑ k, conj (S k l) * S k m = if l = m then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) l) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `Σ_c |S_ac|² = 1`. -/
private theorem gd_row_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    ∑ c, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (gd_row hS a a)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `Σ_a |S_ac|² = 1`. -/
private theorem gd_col_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    ∑ a, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (gd_col hS c c)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `ϖ_a = Σ_{c ≠ a} |S_ac|²`. -/
private theorem gd_cAp_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    cAp S a = ∑ c ∈ Finset.univ.erase a, ‖S a c‖ ^ 2 := by
  have h := gd_row_norm hS a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [cAp]
  linarith

/-- `ϖ_c = Σ_{a ≠ c} |S_ac|²`. -/
private theorem gd_cAp_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    cAp S c = ∑ a ∈ Finset.univ.erase c, ‖S a c‖ ^ 2 := by
  have h := gd_col_norm hS c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
  rw [cAp]
  linarith

/-- `0 ≤ ϖ_a`. -/
private theorem gd_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    0 ≤ cAp S a := by
  rw [gd_cAp_row hS]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype κ] [DecidableEq κ] in
/-- `ϖ_a ≤ 1`. -/
private theorem gd_cAp_le_one (S : Matrix κ κ ℂ) (a : κ) : cAp S a ≤ 1 := by
  rw [cAp]
  nlinarith [sq_nonneg ‖S a a‖]

/-- `|S_ac|² ≤ ϖ_a` for `c ≠ a`. -/
private theorem gd_sq_le_cAp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S a c‖ ^ 2 ≤ cAp S a := by
  rw [gd_cAp_row hS]
  exact Finset.single_le_sum (f := fun c => ‖S a c‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

/-- `|S_ca|² ≤ ϖ_a` for `c ≠ a`. -/
private theorem gd_sq_le_cAp' {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S c a‖ ^ 2 ≤ cAp S a := by
  rw [gd_cAp_col hS]
  exact Finset.single_le_sum (f := fun c => ‖S c a‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

/-- A label of zero aperture is decoupled: `S_ac = S_ca = 0` for `c ≠ a`. -/
private theorem gd_cAp_zero {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a : κ}
    (h0 : cAp S a = 0) {c : κ} (h : c ≠ a) : S a c = 0 ∧ S c a = 0 := by
  have h1 := gd_sq_le_cAp hS h
  have h2 := gd_sq_le_cAp' hS h
  rw [h0] at h1 h2
  constructor
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _)))
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _)))

/-- Two unitary matrices that agree off the entry `(b, b)` and both decouple the label `b`
have the same products `S_al conj S_cl`. -/
private theorem gd_dec_prod {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (a c l : κ) :
    P₁ a l * conj (P₁ c l) = P₂ a l * conj (P₂ c l) := by
  have n1 : ‖P₁ b b‖ ^ 2 = 1 := by rw [cAp] at hb₁; linarith
  have n2 : ‖P₂ b b‖ ^ 2 = 1 := by rw [cAp] at hb₂; linarith
  by_cases hl : l = b
  · by_cases ha : a = b
    · by_cases hc : c = b
      · rw [hl, ha, hc, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, n1, n2]
      · rw [hl, ha, (gd_cAp_zero h₁ hb₁ hc).2, (gd_cAp_zero h₂ hb₂ hc).2]
        simp
    · rw [hl, (gd_cAp_zero h₁ hb₁ ha).2, (gd_cAp_zero h₂ hb₂ ha).2]
      simp
  · rw [he a l fun h => hl h.2, he c l fun h => hl h.2]

/-- The vectors `Y` of two such matrices agree. -/
private theorem gd_dec_Y {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (X : κ → F) (a c : κ) :
    vecY P₁ X a c = vecY P₂ X a c := by
  simp only [vecY, gd_dec_prod h₁ h₂ hb₁ hb₂ he]

omit [Fintype κ] in
/-- The apertures of two such matrices agree. -/
private theorem gd_dec_cAp {P₁ P₂ : Matrix κ κ ℂ} {b : κ} (hb₁ : cAp P₁ b = 0)
    (hb₂ : cAp P₂ b = 0) (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (a : κ) :
    cAp P₁ a = cAp P₂ a := by
  by_cases ha : a = b
  · subst ha; rw [hb₁, hb₂]
  · rw [cAp, cAp, he a a fun h => ha h.1]

/-- The weights `ĥ` of two such matrices agree. -/
private theorem gd_dec_cH {P₁ P₂ : Matrix κ κ ℂ} {b : κ} (hb₁ : cAp P₁ b = 0)
    (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (a c : κ) :
    cH P₁ a c = cH P₂ a c := by
  have n1 : ‖P₁ b b‖ ^ 2 = 1 := by rw [cAp] at hb₁; linarith
  have n2 : ‖P₂ b b‖ ^ 2 = 1 := by rw [cAp] at hb₂; linarith
  have hW : ‖P₁ a c‖ = ‖P₂ a c‖ := by
    by_cases h : a = b ∧ c = b
    · rw [h.1, h.2]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (n1.trans n2.symm)
    · rw [he a c h]
  simp only [cH, cU, hW, gd_dec_cAp hb₁ hb₂ he]

/-- The three functionals `Σ_a d̂_a`, `V₀(θ)`, `V₁^∧(θ)` of two such matrices agree. -/
private theorem gd_dec_dg {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (X : κ → F) :
    ∑ a, cRowE P₁ X a = ∑ a, cRowE P₂ X a := by
  simp only [cRowE, vecYsq, gd_dec_Y h₁ h₂ hb₁ hb₂ he]

/-- The score `V₀(θ)` of two such matrices agree. -/
private theorem gd_dec_V0 {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (𝒜 : Finset κ) (X : κ → F)
    (θ : κ → ℝ) : scoreV0 𝒜 P₁ X θ = scoreV0 𝒜 P₂ X θ := by
  simp only [scoreV0, vecD, gd_dec_Y h₁ h₂ hb₁ hb₂ he, gd_dec_cAp hb₁ hb₂ he]

/-- The score `V₁^∧(θ)` of two such matrices agree. -/
private theorem gd_dec_V1 {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (𝒜 : Finset κ) (X : κ → F)
    (θ : κ → ℝ) : scoreV1and 𝒜 P₁ X θ = scoreV1and 𝒜 P₂ X θ := by
  simp only [scoreV1and, vecYsq, gd_dec_Y h₁ h₂ hb₁ hb₂ he, gd_dec_cH hb₁ hb₂ he]

end Unitary

section PhysCopies

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

omit [Fintype ι] in
/-- The entry of `J` outside the column of the site of the row vanishes. -/
private theorem gd_copyIso_of_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp} {i : ι}
    (h : c.1 ≠ i) : copyIso τ A c i = 0 := by
  simp [copyIso, h]

omit [Fintype ι] in
/-- The entry of `J` on an ordinary copy at `i`. -/
private theorem gd_copyIso_some (τ : ℝ) (A : Finset (ι × Fin ncp)) (i : ι) (k : Fin ncp) :
    copyIso τ A (i, some k) i = if (i, k) ∈ A then 0 else Real.sqrt (copyP τ A i) := by
  simp [copyIso]

omit [Fintype ι] in
/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem gd_copyBeta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) (ncp : ℕ) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

omit [Fintype ι] in
/-- `t_i ≥ τ` for `τ ≤ 1`. -/
private theorem gd_le_copyT {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp)) (i : ι) :
    τ ≤ copyT τ A i :=
  le_add_of_nonneg_right (mul_nonneg (gd_copyBeta_nonneg hτ1 ncp) (Nat.cast_nonneg _))

omit [Fintype ι] in
/-- `t_i > 0`. -/
private theorem gd_copyT_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 < copyT τ A i :=
  lt_of_lt_of_le hτ0 (gd_le_copyT hτ1 A i)

omit [Fintype ι] in
/-- `p_i ≥ 0`. -/
private theorem gd_copyP_nonneg {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (gd_copyBeta_nonneg hτ1 ncp) (gd_copyT_pos hτ0 hτ1 A i).le

/-- The entry of the copy matrix: `Ŝ_{cc'} = δ_{cc'} + J_c B_{c.1 c'.1} J_{c'}`, as `J` has one
nonzero entry in each row. -/
private theorem gd_copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ)
    (c c' : CopyIdx ι ncp) :
    copyMatrix τ A S c c' = (1 : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ) c c' +
      (copyIso τ A c c.1 : ℂ) * (S - 1) c.1 c'.1 * (copyIso τ A c' c'.1 : ℂ) := by
  unfold copyMatrix
  rw [Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  have h1 : ∀ j, ∑ i, (copyIso τ A c i : ℂ) * (S - 1) i j =
      (copyIso τ A c c.1 : ℂ) * (S - 1) c.1 j := by
    intro j
    rw [Finset.sum_eq_single c.1]
    · intro i _ hi
      rw [gd_copyIso_of_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [gd_copyIso_of_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

end PhysCopies

section PhysState

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- The shifts of open copies do not enter `Ĥ`. -/
private theorem gd_physHam_update (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp} (hc : c ∉ A)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physHam H σ A (Function.update y c z) = physHam H σ A y := by
  unfold physHam
  congr 2
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [Function.update_of_ne (fun h' => hc (by rw [← h']; exact h))]
  · rfl

/-- The shifts of open copies do not enter the state. -/
private theorem gd_state_update (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    (τ E : ℝ) {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp} (hc : c ∉ A)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physCopyState H σ τ A (Function.update y c z) E = physCopyState H σ τ A y E := by
  unfold physCopyState
  rw [gd_physHam_update H σ hc]

omit [NeZero N] in
/-- Closing a copy at `c.1` leaves `n_x` unchanged at `x ≠ c.1`. -/
private theorem gd_openCount_ne {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp}
    {x : Site N} (hx : x ≠ c.1) : openCount (insert c A) x = openCount A x := by
  unfold openCount
  congr 1
  ext k
  have hne : (x, k) ≠ c := fun h => hx (by rw [← h])
  simp [hne]

omit [NeZero N] in
/-- `t_x ≥ τ`. -/
private theorem gd_copyT_ge {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (Site N × Fin ncp))
    (x : Site N) : τ ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- The state is unitary and symmetric when the argument is invertible and `σ ≥ 0`. -/
private theorem gd_state_unitary {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {y : Site N × Fin ncp → ℝ} {E : ℝ}
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState H σ τ A y E)ᵀ = physCopyState H σ τ A y E := by
  have hH' : (physHam H σ A y)ᵀ = physHam H σ A y := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (hτ0.le.trans (gd_copyT_ge hτ1 A x))
  exact ⟨scatMatrix_mem_unitaryGroup hH' ha E hinv, scatMatrix_transpose hH' _ E 0⟩

/-- An unmarked site `σ_j = 0` carries no row or column of `B`. -/
private theorem gd_B_unmarked (H : Matrix (Site N) (Site N) ℝ) {σ : Site N → ℝ} (τ : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (E : ℝ) {j : Site N}
    (hj : σ j = 0) (i : Site N) : (physCopyState H σ τ A y E - 1) i j = 0 := by
  unfold physCopyState scatMatrix
  rw [add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal]
  simp [physAbsorb, hj]

/-- Closing a copy at an unmarked site changes nothing. -/
private theorem gd_close_unmarked (H : Matrix (Site N) (Site N) ℝ) {σ : Site N → ℝ}
    (τ E : ℝ) (A : Finset (Site N × Fin ncp)) {c : Site N × Fin ncp} (hσ : σ c.1 = 0)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physCopyState H σ τ (insert c A) (Function.update y c z) E = physCopyState H σ τ A y E := by
  have hH : physHam H σ (insert c A) (Function.update y c z) = physHam H σ A y := by
    unfold physHam
    congr 2
    funext x
    by_cases hx : x = c.1
    · subst hx; simp [hσ]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hne : (x, k) ≠ c := fun h => hx (by rw [← h])
      simp only [Finset.mem_insert, hne, false_or]
      split_ifs <;> simp [Function.update_of_ne hne]
  have ha : physAbsorb σ τ (insert c A) = physAbsorb σ τ A := by
    funext x
    unfold physAbsorb
    by_cases hx : x = c.1
    · subst hx; simp [hσ]
    · unfold copyT; rw [gd_openCount_ne hx]
  unfold physCopyState
  rw [hH, ha]

end PhysState

section Shifts

/-- `y ↦ z(y) = (y + iβ)/(y − iβ)` is injective for `β ≠ 0`. -/
private theorem gd_closePhase_inj {β : ℝ} (hβ : β ≠ 0) : Function.Injective (closePhase β) := by
  have hne : ∀ y : ℝ, ((y : ℂ) - β * Complex.I) ≠ 0 := fun y h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, Complex.zero_im] at this
    apply hβ
    linarith
  intro y y' h
  simp only [closePhase] at h
  rw [div_eq_div_iff (hne y) (hne y')] at h
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im] at him
  have : β * (y' - y) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hβ
  · linarith

/-- The phases with `1 − z(y) s = 0` form a null set of an absolutely continuous law. -/
private theorem gd_bad_null {ν : Measure ℝ} (hac : ν ≪ volume) {β : ℝ} (hβ : β ≠ 0) (s : ℂ) :
    ∀ᵐ y ∂ν, 1 - closePhase β y * s ≠ 0 := by
  rw [ae_iff]
  refine hac ?_
  have hsub : {y : ℝ | ¬(1 - closePhase β y * s ≠ 0)}.Subsingleton := by
    intro y hy y' hy'
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hy hy'
    have hs : s ≠ 0 := by rintro rfl; simp at hy
    apply gd_closePhase_inj hβ
    have : closePhase β y * s = closePhase β y' * s := by linear_combination hy' - hy
    exact mul_right_cancel₀ hs this
  exact hsub.countable.measure_zero volume

/-- For a positive scale the shift law is absolutely continuous. -/
private theorem gd_shift_ac (χ : ℝ → ℝ) (Λ : ℝ) {β : ℝ≥0} (hβ : β ≠ 0) :
    shiftLaw χ Λ β ≪ volume := by
  rw [shiftLaw]
  refine Measure.AbsolutelyContinuous.smul_left ?_ _
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hβ]
  exact withDensity_absolutelyContinuous _ _

end Shifts

section Bridge

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The label of a closed copy is decoupled in the copy matrix. -/
private theorem gd_closed_row {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (hA : (i, k₀) ∈ A) (S : Matrix (Site N) (Site N) ℂ) (c : CopyIdx (Site N) ncp) :
    copyMatrix τ A S (i, some k₀) c = (1 : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ)
      (i, some k₀) c := by
  rw [gd_copyMatrix_apply, gd_copyIso_some]
  simp [hA]

/-- The label of a closed copy is decoupled in the copy matrix. -/
private theorem gd_closed_col {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (hA : (i, k₀) ∈ A) (S : Matrix (Site N) (Site N) ℂ) (c : CopyIdx (Site N) ncp) :
    copyMatrix τ A S c (i, some k₀) = (1 : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ)
      c (i, some k₀) := by
  rw [gd_copyMatrix_apply, gd_copyIso_some]
  simp [hA]

/-- The aperture of a closed copy vanishes. -/
private theorem gd_closed_cAp {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (hA : (i, k₀) ∈ A) (S : Matrix (Site N) (Site N) ℂ) :
    cAp (copyMatrix τ A S) (i, some k₀) = 0 := by
  rw [cAp, gd_closed_row hA]
  simp

/-- The aperture of the label of a Redheffer step at a unimodular phase vanishes. -/
private theorem gd_redheffer_cAp {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (b : κ) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) :
    cAp (redheffer S b z) b = 0 := by
  have hR := redheffer_mem_unitaryGroup' hS b hz.le hd
  rw [gd_cAp_row hR]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hc' : c ≠ b := (Finset.mem_erase.1 hc).1
  have hp : portTrans z = 0 := by
    unfold portTrans
    rw [Complex.normSq_eq_norm_sq, hz]
    simp
  simp [redheffer, hc', hp]

/-- The copy matrix does not change when a copy at a site with vanishing row and column of
`S - 1` is closed. -/
private theorem gd_copyIso_insert_ne (τ : ℝ) (A : Finset (Site N × Fin ncp)) {i j : Site N}
    (k₀ : Fin ncp) (hj : j ≠ i) (c : CopyIdx (Site N) ncp) :
    copyIso τ (insert (i, k₀) A) c j = copyIso τ A c j := by
  have hc : copyT τ (insert (i, k₀) A) j = copyT τ A j := by
    unfold copyT; rw [gd_openCount_ne (A := A) (c := (i, k₀)) hj]
  have hp : copyP τ (insert (i, k₀) A) j = copyP τ A j := by
    unfold copyP; rw [hc]
  simp only [copyIso, hc, hp, Finset.mem_insert, Prod.mk.injEq, hj, false_and, false_or]

/-- Closing a copy at a site whose row and column of `S - 1` vanish leaves the copy matrix
unchanged. -/
private theorem gd_copyMatrix_insert_unmarked (τ : ℝ) (A : Finset (Site N × Fin ncp)) {i : Site N}
    (k₀ : Fin ncp) (S : Matrix (Site N) (Site N) ℂ) (hrow : ∀ k, (S - 1) i k = 0)
    (hcol : ∀ k, (S - 1) k i = 0) :
    copyMatrix τ (insert (i, k₀) A) S = copyMatrix τ A S := by
  ext c c'
  rw [gd_copyMatrix_apply, gd_copyMatrix_apply]
  congr 1
  by_cases h1 : c.1 = i
  · rw [h1, hrow]; simp
  by_cases h2 : c'.1 = i
  · rw [h2, hcol]; simp
  rw [gd_copyIso_insert_ne τ A k₀ h1, gd_copyIso_insert_ne τ A k₀ h2]

/-- The diagonal entry of the copy matrix at an open copy. -/
private theorem gd_copy_diag {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {A : Finset (Site N × Fin ncp)}
    {i : Site N} {k₀ : Fin ncp} (hc : (i, k₀) ∉ A) (S : Matrix (Site N) (Site N) ℂ) :
    copyMatrix τ A S (i, some k₀) (i, some k₀) = 1 + (copyP τ A i : ℂ) * (S - 1) i i := by
  rw [gd_copyMatrix_apply, gd_copyIso_some]
  simp only [hc, ite_false]
  have hp0 : 0 ≤ copyP τ A i := gd_copyP_nonneg hτ0 hτ1 A i
  have : ((Real.sqrt (copyP τ A i) : ℝ) : ℂ) * ((Real.sqrt (copyP τ A i) : ℝ) : ℂ) =
      (copyP τ A i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  simp only [Matrix.one_apply_eq]
  linear_combination (S - 1) i i * this

/-- The row and column of the label of a Redheffer step at a unimodular phase vanish off the
diagonal. -/
private theorem gd_redheffer_label_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    {b : κ} {z : ℂ} (hz : ‖z‖ = 1) {c : κ} (hc : c ≠ b) :
    redheffer S b z b c = 0 ∧ redheffer S b z c b = 0 := by
  have hp : portTrans z = 0 := by
    unfold portTrans
    rw [Complex.normSq_eq_norm_sq, hz]
    simp
  simp [redheffer, hc, hp]

/-- Closing a marked copy: the functional at the new copy matrix is the functional at the
Redheffer step of the copy matrix before the closure. -/
private theorem gd_marked_step {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    {A : Finset (Site N × Fin ncp)} (y : Site N × Fin ncp → ℝ) {i : Site N} {k₀ : Fin ncp}
    (hc : (i, k₀) ∉ A) (hσi : 0 < σ i) (z : ℝ)
    (hd : 1 - closePhase (copyBeta τ ncp) z *
      (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i) ≠ 0)
    {V : Finset (CopyIdx (Site N) ncp) →
      Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ → ℝ}
    (hV : ∀ (𝒜 : Finset (CopyIdx (Site N) ncp))
      (P₁ P₂ : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ) (b : CopyIdx (Site N) ncp),
      P₁ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ → P₂ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ →
      cAp P₁ b = 0 → cAp P₂ b = 0 → (∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) →
      V 𝒜 P₁ = V 𝒜 P₂) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    V 𝒜 (copyMatrix τ (insert (i, k₀) A)
        (physCopyState H σ τ (insert (i, k₀) A) (Function.update y (i, k₀) z) E)) =
      V 𝒜 (redheffer (copyMatrix τ A (physCopyState H σ τ A y E)) (i, some k₀)
        (closePhase (copyBeta τ ncp) z)) := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hy := gd_state_update H σ τ E hc y z
  obtain ⟨hS, -⟩ := gd_state_unitary hH hσ hτ0 hτ1.le (hinv A y)
  have hSh := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hinvu : IsUnit (scatArg (physHam H σ A (Function.update y (i, k₀) z))
      (physAbsorb σ τ A) E 0).det := by
    rw [gd_physHam_update H σ hc]; exact hinv A y
  have hdu : 1 - closePhase (copyBeta τ ncp) (Function.update y (i, k₀) z (i, k₀)) *
      (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A (Function.update y (i, k₀) z) E - 1) i i)
        ≠ 0 := by
    rw [hy, Function.update_self]; exact hd
  have hins := (physCopyState_insert (H := H) (σ := σ) hτ0 hτ1 hncp hσi hc
    (Function.update y (i, k₀) z) E hinvu hdu).2
  rw [hy, Function.update_self] at hins
  obtain ⟨hS', -⟩ := gd_state_unitary hH hσ hτ0 hτ1.le (hinv (insert (i, k₀) A)
    (Function.update y (i, k₀) z))
  have hP' := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (insert (i, k₀) A) hS'
  have hdiag := gd_copy_diag hτ0 hτ1.le hc (physCopyState H σ τ A y E)
  have hz' : ‖closePhase (copyBeta τ ncp) z‖ = 1 := norm_closePhase hβ z
  have hdR : 1 - closePhase (copyBeta τ ncp) z *
      copyMatrix τ A (physCopyState H σ τ A y E) (i, some k₀) (i, some k₀) ≠ 0 := by
    rw [hdiag]; exact hd
  have hR := redheffer_mem_unitaryGroup' hSh (i, some k₀) hz'.le hdR
  refine hV 𝒜 _ _ (i, some k₀) hP' hR (gd_closed_cAp (Finset.mem_insert_self _ _) _)
    (gd_redheffer_cAp hSh _ hz' hdR) ?_
  intro a c hac
  rw [hins]
  by_cases ha : a = (i, some k₀)
  · have hc' : c ≠ (i, some k₀) := fun h => hac ⟨ha, h⟩
    rw [ha, gd_closed_row (Finset.mem_insert_self _ _), (gd_redheffer_label_zero hz' hc').1]
    simp [Matrix.one_apply_ne hc'.symm]
  by_cases hcc : c = (i, some k₀)
  · rw [hcc, gd_closed_col (Finset.mem_insert_self _ _), (gd_redheffer_label_zero hz' ha).2]
    simp [Matrix.one_apply_ne ha]
  have := copyMatrix_close (A := A) hτ0 hτ1 hncp hc (physCopyState H σ τ A y E)
    (closePhase (copyBeta τ ncp) z) ha hcc
  rw [hdiag] at this
  exact this

end Bridge

section Sym

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `B = S − 1` is symmetric with `S`. -/
private theorem gd_B_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    (S - 1) k i = (S - 1) i k := by
  have := congrFun (congrFun hsym i) k
  simp only [Matrix.transpose_apply] at this
  simp only [Matrix.sub_apply, Matrix.one_apply, this, eq_comm]

end Sym

section Bridge2

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- Closing an unmarked copy leaves the copy matrix of the state unchanged. -/
private theorem gd_unmarked_step {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    {A : Finset (Site N × Fin ncp)} (y : Site N × Fin ncp → ℝ) {i : Site N} {k₀ : Fin ncp}
    (hσi : σ i = 0) (z : ℝ) :
    copyMatrix τ (insert (i, k₀) A)
        (physCopyState H σ τ (insert (i, k₀) A) (Function.update y (i, k₀) z) E) =
      copyMatrix τ A (physCopyState H σ τ A y E) := by
  have h1 := gd_close_unmarked H τ E A (c := (i, k₀)) hσi y z
  rw [h1]
  obtain ⟨-, hsym⟩ := gd_state_unitary hH hσ hτ0 hτ1.le (hinv A y)
  have hcol : ∀ k, (physCopyState H σ τ A y E - 1) k i = 0 := fun k =>
    gd_B_unmarked H τ A y E hσi k
  exact gd_copyMatrix_insert_unmarked τ A k₀ _ (fun k => by rw [← gd_B_symm hsym, hcol])
    hcol

/-- The active copies after closing the open copy `(i, k₀)`. -/
private theorem gd_active_insert (Mk : Finset (Site N)) (A : Finset (Site N × Fin ncp))
    (i : Site N) (k₀ : Fin ncp) :
    activeCopies Mk (insert (i, k₀) A) = (activeCopies Mk A).erase (i, some k₀) := by
  ext d
  obtain ⟨d1, d2⟩ := d
  cases d2 with
  | none => simp [activeCopies]
  | some k =>
    simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, Option.some.injEq, ne_eq, Prod.mk.injEq, not_or]
    constructor
    · rintro ⟨h1, k', hk', h2, h3⟩
      cases hk'
      refine ⟨fun h => h2 ⟨h.1, h.2⟩, h1, k, rfl, h3⟩
    · rintro ⟨h1, h2, k', hk', h3⟩
      cases hk'
      exact ⟨h2, k, rfl, fun h => h1 ⟨h.1, h.2⟩, h3⟩

end Bridge2

section Func

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `d_a = Σ_l |S_al|² ‖X_l − X_a‖²` for unitary `S`. -/
private theorem gd_cRowE_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [cRowE, ← (variations_le hS X).1 a, rowEn]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : a = l
  · subst h; simp
  · simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, norm_sub_rev (X a) (X l)]

/-- `d_a = Σ_{l ≠ a} |S_al|² ‖X_l − X_a‖²`. -/
private theorem gd_cRowE_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [gd_cRowE_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

/-- `0 ≤ d_a`. -/
private theorem gd_cRowE_nonneg (S : Matrix κ κ ℂ) (X : κ → F) (a : κ) : 0 ≤ cRowE S X a :=
  Finset.sum_nonneg fun _ _ => by unfold vecYsq; positivity

/-- `D_a = Σ_l |S_al|² (X_l − X_a)` for unitary `S`. -/
private theorem gd_vecD_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ) :
    vecD S X a = ∑ l, ‖S a l‖ ^ 2 • (X l - X a) := by
  have hre : ∀ l, (S a l * conj (S a l)).re = ‖S a l‖ ^ 2 := fun l => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [vecD, vecY, ite_true, hre, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    gd_row_norm hS a, one_smul]

/-- `D_a = Σ_{l ≠ a} |S_al|² (X_l − X_a)`. -/
private theorem gd_vecD_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : vecD S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 • (X l - X a) := by
  rw [gd_vecD_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

omit [Fintype κ] [DecidableEq κ] [InnerProductSpace ℝ F] in
/-- `‖X_l − X_a‖ ≤ √B` from `‖X_l − X_a‖² ≤ B`. -/
private theorem gd_norm_le_sqrt {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B)
    (l a : κ) : ‖X l - X a‖ ≤ Real.sqrt B := by
  have := Real.abs_le_sqrt (hB l a)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- `|D_a| ≤ √B ϖ_a` when all pairwise squared distances are at most `B`. -/
private theorem gd_vecD_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : ‖vecD S X a‖ ≤ Real.sqrt B * cAp S a := by
  rw [gd_vecD_erase hS, gd_cAp_row hS, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (gd_norm_le_sqrt hB l a) (sq_nonneg _)

/-- `d_a ≤ B ϖ_a` when all pairwise squared distances are at most `B`. -/
private theorem gd_cRowE_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : cRowE S X a ≤ B * cAp S a := by
  rw [gd_cRowE_erase hS, gd_cAp_row hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB l a) (sq_nonneg _)

/-- `Σ_a d̂_a ≤ |κ| B` for unitary `S` when all pairwise squared distances are at most `B`. -/
private theorem gd_bound_dg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) : 0 ≤ ∑ a, cRowE S X a ∧
      ∑ a, cRowE S X a ≤ Fintype.card κ * B := by
  refine ⟨Finset.sum_nonneg fun a _ => gd_cRowE_nonneg S X a, ?_⟩
  calc ∑ a, cRowE S X a ≤ ∑ _a : κ, B := Finset.sum_le_sum fun a _ => by
        have h0 : 0 ≤ B := by have := hB a a; simpa using this
        have := gd_cRowE_le hS hB a
        have h1 := gd_cAp_le_one S a
        nlinarith [gd_cAp_nonneg hS a]
    _ = _ := by simp

/-- `0 ≤ V₀(θ) ≤ |κ| B` for unitary `S`, `θ ∈ [0, 1]`. -/
private theorem gd_bound_V0 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV0 𝒜 S X θ ∧ scoreV0 𝒜 S X θ ≤ Fintype.card κ * B := by
  have hterm : ∀ a, 0 ≤ θ a * ‖vecD S X a‖ ^ 2 / cAp S a ∧
      θ a * ‖vecD S X a‖ ^ 2 / cAp S a ≤ B := by
    intro a
    have hB0 : 0 ≤ B := by have := hB a a; simpa using this
    have hap := gd_cAp_nonneg hS a
    refine ⟨div_nonneg (mul_nonneg (hθ a).1 (sq_nonneg _)) hap, ?_⟩
    rcases hap.eq_or_lt with h | h
    · rw [← h, div_zero]; exact hB0
    · rw [div_le_iff₀ h]
      have hD := gd_vecD_le hS hB a
      have h2 : ‖vecD S X a‖ ^ 2 ≤ B * cAp S a ^ 2 := by
        calc ‖vecD S X a‖ ^ 2 ≤ (Real.sqrt B * cAp S a) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hD 2
          _ = B * cAp S a ^ 2 := by rw [mul_pow, Real.sq_sqrt hB0]
      have h1 := gd_cAp_le_one S a
      calc θ a * ‖vecD S X a‖ ^ 2 ≤ 1 * ‖vecD S X a‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hθ a).2 (sq_nonneg _)
        _ ≤ B * cAp S a ^ 2 := by linarith
        _ ≤ B * cAp S a := by nlinarith [mul_nonneg hB0 h.le]
  refine ⟨Finset.sum_nonneg fun a _ => (hterm a).1, ?_⟩
  calc scoreV0 𝒜 S X θ ≤ ∑ _a ∈ 𝒜, B := Finset.sum_le_sum fun a _ => (hterm a).2
    _ ≤ ∑ _a : κ, B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun a _ _ => by have := hB a a; simpa using this
    _ = _ := by simp

/-- `0 ≤ ĥ_ac ≤ 1` for unitary `S`. -/
private theorem gd_cH_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    0 ≤ cH S a c ∧ cH S a c ≤ 1 := by
  have hu : 0 ≤ cU S a c :=
    div_nonneg (sq_nonneg _) (mul_nonneg (gd_cAp_nonneg hS a) (gd_cAp_nonneg hS c))
  unfold cH
  refine ⟨div_nonneg hu (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- `0 ≤ V₁^∧(θ) ≤ |κ| B` for unitary `S`, `θ ∈ [0, 1]`. -/
private theorem gd_bound_V1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV1and 𝒜 S X θ ∧ scoreV1and 𝒜 S X θ ≤ Fintype.card κ * B := by
  have hY : ∀ a c, 0 ≤ vecYsq S X a c := fun a c => by unfold vecYsq; positivity
  have hterm : ∀ a c, 0 ≤ θ a * θ c * cH S a c * vecYsq S X a c ∧
      θ a * θ c * cH S a c * vecYsq S X a c ≤ vecYsq S X a c := fun a c => by
    have h1 := gd_cH_mem hS a c
    have ha := hθ a
    have hc := hθ c
    have hp : 0 ≤ θ a * θ c * cH S a c := mul_nonneg (mul_nonneg ha.1 hc.1) h1.1
    refine ⟨mul_nonneg hp (hY a c), ?_⟩
    have : θ a * θ c * cH S a c ≤ 1 := by
      have e1 : θ a * θ c ≤ 1 := by nlinarith [ha.1, hc.1, ha.2, hc.2]
      nlinarith [mul_nonneg ha.1 hc.1, h1.1, h1.2]
    nlinarith [hY a c]
  refine ⟨Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => (hterm a c).1, ?_⟩
  calc scoreV1and 𝒜 S X θ ≤ ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, vecYsq S X a c :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => (hterm a c).2
    _ ≤ ∑ a ∈ 𝒜, ∑ c, vecYsq S X a c := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hY a c
    _ ≤ ∑ a, ∑ c, vecYsq S X a c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun a _ _ => Finset.sum_nonneg fun c _ => hY a c
    _ = ∑ a, cRowE S X a := rfl
    _ ≤ _ := (gd_bound_dg hS hB).2

end Func

section Meas

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Q : Type*} [MeasurableSpace Q]

private theorem gd_vecY1_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => (vecY (S p) (X p) i k).1 := by
  have h1 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).re :=
    fun l => Complex.measurable_re.comp
      ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  refine Measurable.sub (Finset.measurable_sum _ fun l _ => (h1 l).smul (hX l)) ?_
  split_ifs
  · exact hX i
  · exact measurable_const

private theorem gd_vecY2_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => (vecY (S p) (X p) i k).2 := by
  have h2 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).im :=
    fun l => Complex.measurable_im.comp
      ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  exact Finset.measurable_sum _ fun l _ => (h2 l).smul (hX l)

private theorem gd_vecYsq_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => vecYsq (S p) (X p) i k :=
  ((gd_vecY1_meas hS hX i k).norm.pow_const 2).add ((gd_vecY2_meas hS hX i k).norm.pow_const 2)

private theorem gd_cAp_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a : κ) : Measurable fun p => cAp (S p) a :=
  measurable_const.sub ((hS a a).norm.pow_const 2)

private theorem gd_cH_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a c : κ) : Measurable fun p => cH (S p) a c := by
  have hU : Measurable fun p => cU (S p) a c :=
    ((hS a c).norm.pow_const 2).div ((gd_cAp_meas hS a).mul (gd_cAp_meas hS c))
  unfold cH
  exact hU.div (measurable_const.add hU)

private theorem gd_dg_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) :
    Measurable fun p => ∑ a, cRowE (S p) (X p) a :=
  Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ => gd_vecYsq_meas hS hX a c

private theorem gd_V0_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => scoreV0 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV0
  refine Finset.measurable_sum _ fun a _ => ?_
  have hD : Measurable fun p => ‖vecD (S p) (X p) a‖ := (gd_vecY1_meas hS hX a a).norm
  exact ((hθ a).mul (hD.pow_const 2)).div (gd_cAp_meas hS a)

private theorem gd_V1_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => scoreV1and 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV1and
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
    (((hθ a).mul (hθ c)).mul (gd_cH_meas hS a c)).mul (gd_vecYsq_meas hS hX a c)

end Meas

section Sph

/-- `x ↦ f_{R,x}(i)` is continuous. -/
private theorem gd_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := gd_chordVec_cont N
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

end Sph

section Dich

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The argument of the resolvent applied to a vector. -/
private theorem gd_arg_mulVec (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ) (τ : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (E : ℝ) (v : Site N → ℂ)
    (x : Site N) :
    (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 *ᵥ v) x =
      (H.map (fun t => (t : ℂ)) *ᵥ v) x +
        (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ) : ℂ) - E -
          Complex.I * (physAbsorb σ τ A x : ℂ)) * v x := by
  have e1 : (physHam H σ A y).map (fun t => (t : ℂ)) = H.map (fun t => (t : ℂ)) +
      Matrix.diagonal fun x => (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ)) : ℂ) := by
    ext i k
    simp only [physHam, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Complex.ofReal_add]
    split_ifs <;> simp
  simp only [scatArg]
  rw [e1]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
    Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
  ring

/-- Singularity of the argument does not depend on the closed copies and their shifts: a
kernel vector vanishes on the sites of positive strength. -/
private theorem gd_dichotomy {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    {A₁ A₂ : Finset (Site N × Fin ncp)} {y₁ y₂ : Site N × Fin ncp → ℝ}
    (h : ¬ IsUnit (scatArg (physHam H σ A₁ y₁) (physAbsorb σ τ A₁) E 0).det) :
    ¬ IsUnit (scatArg (physHam H σ A₂ y₂) (physAbsorb σ τ A₂) E 0).det := by
  rw [isUnit_iff_ne_zero, not_not] at h ⊢
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have ht : ∀ (A : Finset (Site N × Fin ncp)) x, 0 < copyT τ A x := fun A x => by
    unfold copyT copyBeta
    have : 0 ≤ (1 - τ) / ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    have := Nat.cast_nonneg (α := ℝ) (openCount A x)
    positivity
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A₁ x := fun x =>
    mul_nonneg (hσ x) (ht A₁ x).le
  have hH₁ : (physHam H σ A₁ y₁)ᵀ = physHam H σ A₁ y₁ := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  -- `Σ a_x |v_x|² = 0`
  have hHerm : ((physHam H σ A₁ y₁).map (fun t => (t : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i k
    have := congrFun (congrFun hH₁ i) k
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have him' : (star v ⬝ᵥ ((physHam H σ A₁ y₁).map (fun t => (t : ℂ))) *ᵥ v).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm v v)
  have h0 : star v ⬝ᵥ (scatArg (physHam H σ A₁ y₁) (physAbsorb σ τ A₁) E 0 *ᵥ v) = 0 := by
    rw [hMv]; simp
  have hs : star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have hT : star v ⬝ᵥ (Matrix.diagonal (fun x => ((physAbsorb σ τ A₁ x : ℝ) : ℂ)) *ᵥ v) =
      ((∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at h0
  rw [hs, hT] at h0
  generalize hTdef : (∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 : ℝ) = T at h0
  generalize (∑ x, ‖v x‖ ^ 2 : ℝ) = S at h0
  have h1 := congrArg Complex.im h0
  simp [him'] at h1
  have hsum : ∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 = 0 := by rw [hTdef]; linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)] at hsum
  have hz : ∀ x, σ x = 0 ∨ v x = 0 := by
    intro x
    have := hsum x (Finset.mem_univ x)
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl ((mul_eq_zero.1 h).resolve_right (ht A₁ x).ne')
    · exact Or.inr (by simpa using h)
  -- the same vector is in the kernel at `(A₂, y₂)`
  have hloc : ∀ (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) x,
      (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ) : ℂ) - E -
        Complex.I * (physAbsorb σ τ A x : ℂ)) * v x = -(E : ℂ) * v x := by
    intro A y x
    rcases hz x with h | h
    · simp [h, physAbsorb]
    · simp [h]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  funext x
  have h1x := congrFun hMv x
  rw [gd_arg_mulVec, hloc] at h1x
  rw [gd_arg_mulVec, hloc]
  exact h1x

/-- The state is unitary and symmetric with an invertible argument, or is `1`. -/
private theorem gd_state_cases {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det ∧
      physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ) ∨
      physCopyState H σ τ A y E = 1 := by
  by_cases hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det
  · exact Or.inl ⟨hinv, (gd_state_unitary hH hσ hτ0 hτ1 hinv).1⟩
  · refine Or.inr ?_
    rw [physCopyState, scatMatrix, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hinv]
    simp

end Dich

section Fun

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Two unitary matrices that agree off the label `b`, where both have aperture zero, give the
same value of each functional. -/
private theorem gd_fun_dec (i : Fin 3) {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (θ : κ → ℝ) (𝒜 : Finset κ) (X : κ → F) :
    testMartingale_fun i θ 𝒜 P₁ X = testMartingale_fun i θ 𝒜 P₂ X := by
  fin_cases i
  · exact gd_dec_dg h₁ h₂ hb₁ hb₂ he X
  · exact gd_dec_V0 h₁ h₂ hb₁ hb₂ he 𝒜 X θ
  · exact gd_dec_V1 h₁ h₂ hb₁ hb₂ he 𝒜 X θ

/-- `Y = 0` for the identity matrix. -/
private theorem gd_vecY_one (X : κ → F) (a c : κ) : vecY (1 : Matrix κ κ ℂ) X a c = 0 := by
  have h1 : ∀ l, (((1 : Matrix κ κ ℂ) a l) * (starRingEnd ℂ) ((1 : Matrix κ κ ℂ) c l)) =
      if a = l ∧ c = l then 1 else 0 := by
    intro l
    by_cases hc : c = l <;> by_cases ha : a = l <;> simp [Matrix.one_apply, hc, ha]
  have hre : ∀ l, ((((1 : Matrix κ κ ℂ) a l) * (starRingEnd ℂ) ((1 : Matrix κ κ ℂ) c l)).re) =
      if a = l ∧ c = l then 1 else 0 := fun l => by rw [h1]; split_ifs <;> simp
  have him : ∀ l, ((((1 : Matrix κ κ ℂ) a l) * (starRingEnd ℂ) ((1 : Matrix κ κ ℂ) c l)).im) =
      0 := fun l => by rw [h1]; split_ifs <;> simp
  unfold vecY
  refine Prod.ext ?_ ?_
  · simp only [hre, ite_smul, one_smul, zero_smul]
    by_cases h : a = c
    · subst h
      simp
    · simp only [h, if_false, sub_zero]
      exact Finset.sum_eq_zero fun l _ => by
        rw [if_neg]; rintro ⟨h1, h2⟩; exact h (h1.trans h2.symm)
  · simp [him]

/-- All three functionals vanish at the identity. -/
private theorem gd_fun_one (i : Fin 3) (θ : κ → ℝ) (𝒜 : Finset κ) (X : κ → F) :
    testMartingale_fun i θ 𝒜 (1 : Matrix κ κ ℂ) X = 0 := by
  have hY : ∀ a c, vecYsq (1 : Matrix κ κ ℂ) X a c = 0 := fun a c => by
    simp [vecYsq, gd_vecY_one]
  have hD : ∀ a, vecD (1 : Matrix κ κ ℂ) X a = 0 := fun a => by
    simp [vecD, gd_vecY_one]
  fin_cases i
  · simp [testMartingale_fun, cRowE, hY]
  · simp [testMartingale_fun, scoreV0, hD]
  · simp [testMartingale_fun, scoreV1and, hY]

/-- The functionals are bounded on unitary matrices when the data lie within squared distance `B`
of each other. -/
private theorem gd_fun_bd (i : Fin 3) {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ testMartingale_fun i θ 𝒜 S X ∧ testMartingale_fun i θ 𝒜 S X ≤ Fintype.card κ * B := by
  fin_cases i
  · exact gd_bound_dg hS hB
  · exact gd_bound_V0 hS hB hθ 𝒜
  · exact gd_bound_V1 hS hB hθ 𝒜

end Fun

section Avg

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The torus box is measurable. -/
private theorem gd_torusBox_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- The averaged functionals agree for matrices that agree off a decoupled label. -/
private theorem gd_avg_dec (n : ℕ) (g : ℝ × ℝ → ℝ) (i : Fin 3)
    {P₁ P₂ : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (h₁ : P₁ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ)
    (h₂ : P₂ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) {b : CopyIdx (Site N) ncp}
    (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (θ : CopyIdx (Site N) ncp → ℝ)
    (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    testMartingale_avg N n g i θ 𝒜 P₁ = testMartingale_avg N n g i θ 𝒜 P₂ := by
  simp only [testMartingale_avg, gd_fun_dec i h₁ h₂ hb₁ hb₂ he]

/-- Two points of the sphere data are at squared distance at most `64`. -/
private theorem gd_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
    ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤ 64 := by
  have hc := sphere_c_sq_le N hR hRN
  have h4 : |sphereC N R| ≤ 4 := by
    have := sq_abs (sphereC N R)
    nlinarith [abs_nonneg (sphereC N R)]
  have hi : ‖sphereTest N R x i‖ = |sphereC N R| := sphere_norm_stereo _ _ _ _
  have hj : ‖sphereTest N R x j‖ = |sphereC N R| := sphere_norm_stereo _ _ _ _
  have h8 : ‖sphereTest N R x i - sphereTest N R x j‖ ≤ 8 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hi, hj]; linarith
  nlinarith [norm_nonneg (sphereTest N R x i - sphereTest N R x j)]

end Avg

section Avg2

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The averaged functionals are bounded on unitary matrices: `0 ≤ avg ≤ |κ| · 64`. -/
private theorem gd_avg_bd (i : Fin 3) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) {S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (hS : S ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) {θ : CopyIdx (Site N) ncp → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    0 ≤ testMartingale_avg N n g i θ 𝒜 S ∧
      testMartingale_avg N n g i θ 𝒜 S ≤ Fintype.card (CopyIdx (Site N) ncp) * 64 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hb : ∀ x, 0 ≤ testMartingale_fun i θ 𝒜 S
        (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) ∧
      testMartingale_fun i θ 𝒜 S
        (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) ≤
        Fintype.card (CopyIdx (Site N) ncp) * 64 := fun x =>
    gd_fun_bd i hS (fun l a => gd_sphere_dist hR hn x l.1 a.1) hθ 𝒜
  have hint : Integrable g (volume.restrict (torusBox N)) := by
    by_contra hni
    have := integral_undef hni
    rw [hg.mass] at this
    norm_num at this
  refine ⟨setIntegral_nonneg (gd_torusBox_meas N) fun x _ => mul_nonneg (hg.nonneg x) (hb x).1, ?_⟩
  unfold testMartingale_avg
  calc ∫ x in torusBox N, g x * testMartingale_fun i θ 𝒜 S
        (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1)
      ≤ ∫ x in torusBox N, g x * (Fintype.card (CopyIdx (Site N) ncp) * 64) := by
        refine integral_mono_of_nonneg ?_ (hint.mul_const _) ?_
        · exact Filter.Eventually.of_forall fun x => mul_nonneg (hg.nonneg x) (hb x).1
        · exact Filter.Eventually.of_forall fun x =>
            mul_le_mul_of_nonneg_left (hb x).2 (hg.nonneg x)
    _ = _ := by rw [integral_mul_const, hg.mass, one_mul]

/-- The averaged functionals vanish at the identity. -/
private theorem gd_avg_one (n : ℕ) (g : ℝ × ℝ → ℝ) (i : Fin 3)
    (θ : CopyIdx (Site N) ncp → ℝ) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    testMartingale_avg N n g i θ 𝒜 1 = 0 := by
  simp [testMartingale_avg, gd_fun_one]

/-- Joint measurability of the averaged functionals in the parameters of the matrix, the score
and the density. -/
private theorem gd_avg_meas {Q : Type*} [MeasurableSpace Q] (n : ℕ) (i : Fin 3)
    {g : Q → ℝ × ℝ → ℝ} (hg : Measurable fun p : Q × (ℝ × ℝ) => g p.1 p.2)
    {S : Q → Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (hS : ∀ a c, Measurable fun p => S p a c) {θ : Q → CopyIdx (Site N) ncp → ℝ}
    (hθ : ∀ a, Measurable fun p => θ p a) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    Measurable fun p => testMartingale_avg N n (g p) i (θ p) 𝒜 (S p) := by
  have hS' : ∀ a c, Measurable fun p : Q × (ℝ × ℝ) => S p.1 a c := fun a c =>
    (hS a c).comp measurable_fst
  have hθ' : ∀ a, Measurable fun p : Q × (ℝ × ℝ) => θ p.1 a := fun a => (hθ a).comp measurable_fst
  have hX : ∀ l : CopyIdx (Site N) ncp, Measurable fun p : Q × (ℝ × ℝ) =>
      sphereTest N (2 ^ n) p.2 l.1 := fun l =>
    (gd_sphereTest_cont N (2 ^ n) l.1).measurable.comp measurable_snd
  have hf : Measurable fun p : Q × (ℝ × ℝ) => g p.1 p.2 * testMartingale_fun i (θ p.1) 𝒜 (S p.1)
      (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) p.2 c.1) := by
    refine hg.mul ?_
    fin_cases i
    · exact gd_dg_meas hS' hX
    · exact gd_V0_meas hS' hX hθ' 𝒜
    · exact gd_V1_meas hS' hX hθ' 𝒜
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

end Avg2

section Laws

open ProbabilityTheory Anderson2D.Boundary Anderson2D.Clock

/-- The bump law of any width is a finite measure. -/
private theorem gd_bumpLaw_fin (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := by
    by_cases hw : w = 0
    · simp only [hw, div_zero]; exact integrable_zero _ _ _
    · exact (hi.comp_div hw).div_const w
  exact isFiniteMeasure_withDensity_ofReal hi'.2

/-- The cell law of Lemma 24 is a finite measure. -/
private theorem gd_cell_fin (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) :
    IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have hb : ∀ w, IsFiniteMeasure (bumpLaw w) := gd_bumpLaw_fin
  have hu : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => by unfold unifLaw; infer_instance
  have hcm : IsFiniteMeasure (cellMarked (cellSide M) D₁ D₂ Db cc) := by
    unfold cellMarked markedLaw markedPrior boundaryLaw; infer_instance
  have hp : 0 ≤ markProb M := (Real.exp_pos _).le
  have h1 : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ y, ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)
        ≤ ∫⁻ y, ENNReal.ofReal (markProb M) *
            (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y :=
          lintegral_mono fun y => by
            rw [ENNReal.ofReal_mul hp]
            exact mul_le_mul_right ENNReal.ofReal_toReal_le _
      _ = ENNReal.ofReal (markProb M) *
            ∫⁻ y, (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y :=
          lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((Measure.lintegral_rnDeriv_le).trans_lt (measure_lt_top _ _))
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
        mul_nonneg hp ENNReal.toReal_nonneg
      linarith))
  have h2 := isFiniteMeasure_of_le _ hle
  unfold stdCellLaw cellLaw
  infer_instance

/-- Under the exposed law every strength is zero or the mark strength `σ` almost surely. -/
private theorem gd_law_marks (e : Experiment) :
    ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := by
  have := gd_cell_fin e.χ e.M e.D₁ e.D₂ e.Db e.cc
  set μ := stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc with hμ
  have hs : IsFiniteMeasure (cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by
    unfold cellStateLaw; infer_instance
  have hset : MeasurableSet {w : e.Sample | ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M} := by
    have : {w : e.Sample | ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M} =
        ⋂ x, ({w : e.Sample | w.2 x = 0} ∪ {w | w.2 x = markProb e.M}) := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun x => (measurableSet_eq_fun
      ((measurable_pi_apply x).comp measurable_snd) measurable_const).union
      (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd) measurable_const)
  unfold Experiment.law stdExposed exposedLaw
  rw [ae_map_iff (exposedMap_measurable _ _ _ _ _).aemeasurable hset]
  have hcell : ∀ᵐ q ∂(cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      q.1.1 = true → q.2.1 = 1 := by
    unfold cellStateLaw
    rw [ae_add_measure_iff]
    constructor
    · have h1 : ∀ᵐ u ∂(Measure.dirac ((1 : ℝ), (0 : ℝ))), u.1 = 1 := by
        rw [ae_dirac_iff (measurableSet_eq_fun measurable_fst measurable_const)]
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
        (ν := Measure.dirac ((1 : ℝ), (0 : ℝ)))).ae h1] with q hq _
      exact hq
    · have h2 : ∀ᵐ p ∂(μ.restrict {p | p.1 = false}), p.1 = false :=
        ae_restrict_mem (measurableSet_eq_fun measurable_fst measurable_const)
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ.restrict {p | p.1 = false})
        (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).ae h2] with q hq h
      rw [hq] at h
      exact absurd h (by simp)
  have hpi : ∀ᵐ q ∂(Measure.pi fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      ∀ c, (q c).1.1 = true → (q c).2.1 = 1 := by
    rw [ae_all_iff]
    intro c
    rw [ae_iff] at hcell ⊢
    exact Measure.pi_eval_preimage_null
      (fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
        cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))) (i := c) hcell
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun _ : candSet e.N
      (candPeriod e.M) e.c₀ => cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ))))
      (ν := Measure.pi fun _ : Site e.N => gaussianReal 0 (Real.toNNReal e.M⁻¹))).ae hpi
  filter_upwards [hprod] with q hq x
  unfold exposedMap
  simp only
  split_ifs with h1 h2
  · right; rw [hq _ h2]; ring
  · left; rfl
  · left; rfl

end Laws

section StateMeas

open Anderson2D.Clock ProbabilityTheory Anderson2D.Boundary

/-- The argument `Ĥ − E − iD` of the state is continuous in the sample and the shifts. -/
private theorem gd_arg_cont (e : Experiment) (A : Finset (Fin e.m)) {X : Type*}
    [TopologicalSpace X] {f : X → e.Sample} {g : X → Fin e.m → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    Continuous fun p : X =>
      scatArg (physHam (torusHam e.N (f p).1) (f p).2 (e.closed A) (g p ∘ e.lab))
        (physAbsorb (f p).2 e.τ (e.closed A)) e.cc.E 0 := by
  unfold scatArg physHam torusHam physAbsorb
  have hs : Continuous fun p : X => fun x : Site e.N =>
      ∑ k, if (x, k) ∈ e.closed A then (f p).2 x * (g p ∘ e.lab) (x, k) else 0 :=
    continuous_pi fun x => continuous_finsetSum _ fun k _ =>
      continuous_if_const _ (fun _ => by fun_prop) fun _ => continuous_const
  have hH : Continuous fun p : X =>
      (hopping e.N).map Complex.re + Matrix.diagonal (f p).1 +
        Matrix.diagonal fun x => ∑ k, if (x, k) ∈ e.closed A then
          (f p).2 x * (g p ∘ e.lab) (x, k) else 0 :=
    (continuous_const.add (Continuous.matrix_diagonal (by fun_prop))).add
      (Continuous.matrix_diagonal hs)
  have ha : Continuous fun p : X => fun x : Site e.N =>
      (((f p).2 x * copyT e.τ (e.closed A) x : ℝ) : ℂ) := by fun_prop
  have hHc := hH.matrix_map Complex.continuous_ofReal
  have hD := Continuous.matrix_diagonal ha
  fun_prop

/-- The entries of the state are measurable in the sample and the shifts. -/
private theorem gd_state_meas (e : Experiment) (A : Finset (Fin e.m)) (i k : Site e.N)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → e.Sample} {g : X → Fin e.m → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Measurable fun p : X => e.state (f p) A (g p) i k := by
  have hM := gd_arg_cont e A hf hg
  have hinv : Measurable fun p : X =>
      (scatArg (physHam (torusHam e.N (f p).1) (f p).2 (e.closed A) (g p ∘ e.lab))
        (physAbsorb (f p).2 e.τ (e.closed A)) e.cc.E 0)⁻¹ i k := by
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    exact (hM.matrix_det.measurable.inv).mul
      ((hM.matrix_adjugate.matrix_elem i k).measurable)
  have hsq : ∀ x, Continuous fun p : X =>
      ((Real.sqrt (physAbsorb (f p).2 e.τ (e.closed A) x) : ℝ) : ℂ) := fun x => by
    unfold physAbsorb; fun_prop
  have e1 : (fun p : X => e.state (f p) A (g p) i k) = fun p =>
      (1 : Matrix (Site e.N) (Site e.N) ℂ) i k + 2 * Complex.I *
        (((Real.sqrt (physAbsorb (f p).2 e.τ (e.closed A) i) : ℝ) : ℂ) *
          (scatArg (physHam (torusHam e.N (f p).1) (f p).2 (e.closed A) (g p ∘ e.lab))
            (physAbsorb (f p).2 e.τ (e.closed A)) e.cc.E 0)⁻¹ i k *
          ((Real.sqrt (physAbsorb (f p).2 e.τ (e.closed A) k) : ℝ) : ℂ)) := by
    funext p
    simp only [Experiment.state, physCopyState, scatMatrix, scatResolvent_eq, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [e1]
  exact measurable_const.add (measurable_const.mul
    (((hsq i).measurable.mul hinv).mul (hsq k).measurable))

/-- A function of the sample and the state at node `k` is measurable on the grid space. -/
private theorem gd_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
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
    (gd_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (gd_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

/-- The functions of the entries used for the scores are measurable. -/
private theorem gd_entry_meas {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
    {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k) :
    (∀ i, Measurable fun p => scatAlpha (S p) i) ∧
    (∀ i, Measurable fun p => rowEn (scatW (S p)) (siteVec N) i) ∧
    Measurable fun p => transEnergy (S p) := by
  have hW : ∀ i k, Measurable fun p => scatW (S p) i k := fun i k => by
    simp only [scatW, Matrix.sub_apply]
    exact ((hS i k).sub measurable_const).norm.pow_const 2
  refine ⟨fun i => Finset.measurable_sum _ fun k _ => hW i k,
    fun i => Finset.measurable_sum _ fun k _ => (hW i k).mul_const _, ?_⟩
  unfold transEnergy
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => by
    simp only [Matrix.sub_apply]
    exact (((hS i k).sub measurable_const).norm.pow_const 2).mul_const _

end StateMeas

section CopyMeas

/-- The entries of the copy matrix are measurable when those of `S` are. -/
private theorem gd_copyMatrix_meas {Q : Type*} [MeasurableSpace Q] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ncp : ℕ} (τ : ℝ) (A : Finset (ι × Fin ncp)) {S : Q → Matrix ι ι ℂ}
    (hS : ∀ i k, Measurable fun p => S p i k) (a b : CopyIdx ι ncp) :
    Measurable fun p => copyMatrix τ A (S p) a b := by
  simp only [copyMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.map_apply]
  have h : Measurable fun p => ∑ j, (∑ j₁, ((copyIso τ A a j₁ : ℝ) : ℂ) *
      (S p j₁ j - (1 : Matrix ι ι ℂ) j₁ j)) * ((copyIso τ A b j : ℝ) : ℂ) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    refine Measurable.mul ?_ measurable_const
    exact Finset.measurable_sum _ fun j₁ _ => measurable_const.mul ((hS j₁ j).sub measurable_const)
  exact h.const_add _

end CopyMeas

section WY

open Anderson2D.Clock

/-- The torus Hamiltonian is symmetric. -/
private theorem gd_torusHam_symm (N : ℕ) [NeZero N] (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  have h := physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)
  simpa [physHam] using h
/-- The clock generator of a function of the closed labels and their shifts is the copy
generator after relabelling. -/
private theorem gd_gen_relabel (e : Experiment) (ν : Measure ℝ)
    (Φ : Finset e.Lab → (e.Lab → ℝ) → ℝ) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (s : ℝ) :
    clockGen (fun _ => ν) (fun A y _ => Φ (e.closed A) (y ∘ e.lab)) A y s =
      physGen ν Φ (e.closed A) (y ∘ e.lab) := by
  unfold clockGen physGen
  have hmap : Finset.univ \ e.closed A = Aᶜ.map e.lab.symm.toEmbedding := by
    ext c
    simp only [Experiment.closed, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Finset.mem_compl]
    constructor
    · intro h
      exact ⟨e.lab c, fun hc => h ⟨e.lab c, hc, by simp⟩, by simp⟩
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      rw [e.lab.symm.injective hba] at hb
      exact ha hb
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : e.closed (insert a A) = insert (e.lab.symm a) (e.closed A) := by
    simp [Experiment.closed, Finset.map_insert]
  have h2 : ∀ z, Function.update y a z ∘ e.lab =
      Function.update (y ∘ e.lab) (e.lab.symm a) z := fun z =>
    Function.update_comp_equiv y e.lab a z
  simp only [h1, h2, Equiv.coe_toEmbedding]

end WY

section WY2

open Anderson2D.Clock

/-- The state of every closure pattern is unitary when the strengths are nonnegative. -/
private theorem gd_state_unit (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    e.state w A y' ∈ unitaryGroup (Site e.N) ℂ := by
  rcases gd_state_cases (gd_torusHam_symm e.N w.1) hσ hτ0 hτ1.le (E := e.cc.E)
    (e.closed A) (y' ∘ e.lab) with ⟨-, h⟩ | h
  · exact h
  · show physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (y' ∘ e.lab) e.cc.E ∈ _
    rw [h]; exact one_mem _

end WY2

section FrLimit

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- `y ↦ (y + iβ)/(y − iβ)` is continuous for `β ≠ 0`. -/
private theorem gd_closePhase_cont {β : ℝ} (hβ : β ≠ 0) : Continuous (closePhase β) := by
  have hne : ∀ y : ℝ, ((y : ℂ) - β * Complex.I) ≠ 0 := fun y h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, Complex.zero_im] at this
    apply hβ
    linarith
  exact Continuous.div (by fun_prop) (by fun_prop) hne

/-- The entries of `(q, z) ↦ S_q(z)` along the closing phase are jointly measurable when the
entries of `S_q` are. -/
private theorem gd_redheffer_meas {Q : Type*} [MeasurableSpace Q] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {S : Q → Matrix κ κ ℂ} (hS : ∀ a c, Measurable fun q => S q a c) (b : κ)
    {β : ℝ} (hβ : β ≠ 0) (a c : κ) :
    Measurable fun p : Q × ℝ => redheffer (S p.1) b (closePhase β p.2) a c := by
  have hzm : Measurable fun p : Q × ℝ => closePhase β p.2 :=
    (gd_closePhase_cont hβ).measurable.comp measurable_snd
  have hpt : Measurable fun p : Q × ℝ => portTrans (closePhase β p.2) := by
    unfold portTrans
    exact Complex.measurable_ofReal.comp
      ((measurable_const.sub (Complex.continuous_normSq.measurable.comp hzm)).sqrt)
  have hcj : Measurable fun p : Q × ℝ => (starRingEnd ℂ) (closePhase β p.2) :=
    Complex.continuous_conj.measurable.comp hzm
  have hS' : ∀ a c, Measurable fun p : Q × ℝ => S p.1 a c := fun a c => (hS a c).comp measurable_fst
  have hden : Measurable fun p : Q × ℝ => 1 - closePhase β p.2 * S p.1 b b :=
    measurable_const.sub (hzm.mul (hS' b b))
  unfold redheffer
  by_cases ha : a = b <;> by_cases hc : c = b <;> simp only [ha, hc, ite_true, ite_false]
  · exact ((hS' b b).sub hcj).div hden
  · exact (hpt.mul (hS' b c)).div hden
  · exact (hpt.mul (hS' a b)).div hden
  · exact (hS' a c).add (((hzm.mul (hS' a b)).mul (hS' b c)).div hden)

end FrLimit

section Box

/-- The torus box has area `N²`. -/
private theorem gd_box_vol (N : ℕ) :
    (volume.restrict (torusBox N)).real Set.univ = (N : ℝ) ^ 2 := by
  rw [measureReal_def, Measure.restrict_apply_univ, torusBox, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico]
  simp [← ENNReal.ofReal_mul, sq]

/-- The steps up to `j ≤ n` sum to at most the final time. -/
private theorem gd_steps_le {ng : ℕ} (gr : GridNodes ng) {T : ℝ} (hfit : clockTime gr ng = T)
    {j : ℕ} (hj : j ≤ ng) : ∑ k ∈ Finset.range j, clockStep gr k ≤ T := by
  have h0 : clockTime gr 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
  have := gd_sum_step gr (Nat.zero_le j)
  rw [← Finset.range_eq_Ico, h0, sub_zero] at this
  rw [this]
  exact hfit ▸ gd_time_mono gr hj

end Box

section FunMeas

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Q : Type*} [MeasurableSpace Q]

/-- The three functionals of the Hilbert test are measurable in parameters on which the matrix,
the data and the scores depend measurably. -/
private theorem gd_fun_meas (i : Fin 3) {S : Q → Matrix κ κ ℂ}
    (hS : ∀ a c, Measurable fun p => S p a c) {X : Q → κ → EuclideanSpace ℝ (Fin 5)}
    (hX : ∀ l, Measurable fun p => X p l) {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => testMartingale_fun i (θ p) 𝒜 (S p) (X p) := by
  fin_cases i
  · exact gd_dg_meas hS hX
  · exact gd_V0_meas hS hX hθ 𝒜
  · exact gd_V1_meas hS hX hθ 𝒜

end FunMeas

section Rows

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `V₀(θ)` and `V₁^∧(θ)` on `𝒜` only read the rows of `S` indexed by `𝒜`. -/
private theorem gd_fun_rows (i : Fin 3) (hi : i = 1 ∨ i = 2) {P₁ P₂ : Matrix κ κ ℂ}
    (θ : κ → ℝ) (𝒜 : Finset κ) (h : ∀ a ∈ 𝒜, P₁ a = P₂ a) (X : κ → F) :
    testMartingale_fun i θ 𝒜 P₁ X = testMartingale_fun i θ 𝒜 P₂ X := by
  rcases hi with rfl | rfl
  · show scoreV0 𝒜 P₁ X θ = scoreV0 𝒜 P₂ X θ
    unfold scoreV0
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [vecD, vecY, cAp, h a ha]
  · show scoreV1and 𝒜 P₁ X θ = scoreV1and 𝒜 P₂ X θ
    unfold scoreV1and
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
    have hc' : c ∈ 𝒜 := Finset.mem_of_mem_erase hc
    simp only [cH, cU, cAp, vecYsq, vecY, h a ha, h c hc']

/-- Off the label `b` the rows of the Redheffer step of the identity are those of the
identity. -/
private theorem gd_redheffer_one_row (b : κ) (z : ℂ) {a : κ} (ha : a ≠ b) :
    redheffer (1 : Matrix κ κ ℂ) b z a = (1 : Matrix κ κ ℂ) a := by
  funext l
  unfold redheffer
  by_cases hl : l = b
  · subst hl; simp [ha, Matrix.one_apply_ne ha]
  · simp [ha, hl, Matrix.one_apply_ne ha]

/-- `V₀(θ)` and `V₁^∧(θ)` vanish on `𝒜 \ {b}` at a Redheffer step of the identity. -/
private theorem gd_fun_redheffer_one (i : Fin 3) (hi : i = 1 ∨ i = 2) (θ : κ → ℝ) (𝒜 : Finset κ)
    (b : κ) (z : ℂ) (X : κ → F) :
    testMartingale_fun i θ (𝒜.erase b) (redheffer (1 : Matrix κ κ ℂ) b z) X = 0 := by
  rw [gd_fun_rows i hi θ (𝒜.erase b) (P₂ := 1)
    (fun a ha => gd_redheffer_one_row b z (Finset.ne_of_mem_erase ha)) X]
  exact gd_fun_one i θ _ X

/-- Scaling of the scores: `λ^i Ψ_i(θ) ≤ Ψ_i(θ')` for `i = 1, 2` when `0 ≤ λθ ≤ θ'` and `S` is
unitary (`V₀` is linear and `V₁^∧` bilinear in the scores, with nonnegative coefficients). -/
private theorem gd_fun_scale (i : Fin 3) (hi : i = 1 ∨ i = 2) {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) {θ θ' : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a) {l : ℝ}
    (hl : 0 ≤ l) (hθθ : ∀ a, l * θ a ≤ θ' a) (𝒜 : Finset κ) :
    l ^ (i : ℕ) * testMartingale_fun i θ 𝒜 S X ≤ testMartingale_fun i θ' 𝒜 S X := by
  rcases hi with rfl | rfl
  · show l ^ 1 * scoreV0 𝒜 S X θ ≤ scoreV0 𝒜 S X θ'
    unfold scoreV0
    rw [pow_one, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hq : 0 ≤ ‖vecD S X a‖ ^ 2 / cAp S a := div_nonneg (sq_nonneg _) (gd_cAp_nonneg hS a)
    rw [mul_div_assoc, mul_div_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hθθ a) hq
  · show l ^ 2 * scoreV1and 𝒜 S X θ ≤ scoreV1and 𝒜 S X θ'
    unfold scoreV1and
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have hq : 0 ≤ cH S a c * vecYsq S X a c :=
      mul_nonneg (gd_cH_mem hS a c).1 (by unfold vecYsq; positivity)
    have h1 : l ^ 2 * (θ a * θ c) ≤ θ' a * θ' c := by
      have e : l ^ 2 * (θ a * θ c) = (l * θ a) * (l * θ c) := by ring
      rw [e]
      exact mul_le_mul (hθθ a) (hθθ c) (mul_nonneg hl (hθ c)) ((mul_nonneg hl (hθ a)).trans (hθθ a))
    calc l ^ 2 * (θ a * θ c * cH S a c * vecYsq S X a c)
        = l ^ 2 * (θ a * θ c) * (cH S a c * vecYsq S X a c) := by ring
      _ ≤ θ' a * θ' c * (cH S a c * vecYsq S X a c) := mul_le_mul_of_nonneg_right h1 hq
      _ = θ' a * θ' c * cH S a c * vecYsq S X a c := by ring

end Rows

section AvgX

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The functionals at the sphere data are measurable in the centre `x`. -/
private theorem gd_fun_meas_x (i : Fin 3) (n : ℕ) (θ : CopyIdx (Site N) ncp → ℝ)
    (𝒜 : Finset (CopyIdx (Site N) ncp))
    (S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ) :
    Measurable fun x : ℝ × ℝ => testMartingale_fun i θ 𝒜 S
      (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) :=
  gd_fun_meas (Q := ℝ × ℝ) i (S := fun _ => S) (fun _ _ => measurable_const)
    (X := fun x c => sphereTest N (2 ^ n) x c.1)
    (fun l => (gd_sphereTest_cont N (2 ^ n) l.1).measurable) (θ := fun _ => θ)
    (fun _ => measurable_const) 𝒜

/-- The integrand of an averaged functional is integrable over the box at a unitary matrix and
scores in `[0, 1]`. -/
private theorem gd_avg_int (i : Fin 3) {C₀ L : ℝ} {G : ℝ × ℝ → ℝ} (hG : TorusDensity N C₀ L G)
    {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) {S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (hS : S ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) {θ : CopyIdx (Site N) ncp → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    Integrable (fun x => G x * testMartingale_fun i θ 𝒜 S
      (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1))
      (volume.restrict (torusBox N)) := by
  haveI := gd_box_finite N
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  refine Integrable.of_bound (hG.meas.mul (gd_fun_meas_x i n θ 𝒜 S)).aestronglyMeasurable
    (C₀ / L ^ 2 * (Fintype.card (CopyIdx (Site N) ncp) * 64)) (ae_of_all _ fun x => ?_)
  have hb := gd_fun_bd i hS (fun l a => gd_sphere_dist hR hn x l.1 a.1) hθ 𝒜
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG.nonneg x) hb.1)]
  exact mul_le_mul (hG.le x) hb.2 hb.1 ((hG.nonneg x).trans (hG.le x))

/-- Scaling of the scores in the averaged functionals: `λ^i avg(θ) ≤ avg(θ')`. -/
private theorem gd_avg_scale (i : Fin 3) (hi : i = 1 ∨ i = 2) {C₀ L : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : TorusDensity N C₀ L G) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    {S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (hS : S ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) {θ θ' : CopyIdx (Site N) ncp → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (hθ' : ∀ a, 0 ≤ θ' a ∧ θ' a ≤ 1) {l : ℝ} (hl : 0 ≤ l)
    (hθθ : ∀ a, l * θ a ≤ θ' a) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    l ^ (i : ℕ) * testMartingale_avg N n G i θ 𝒜 S ≤ testMartingale_avg N n G i θ' 𝒜 S := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  unfold testMartingale_avg
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
    (gd_avg_int i hG hn hS hθ' 𝒜) (Filter.Eventually.of_forall fun x => ?_)
  · have hb := gd_fun_bd i hS (fun l a => gd_sphere_dist hR hn x l.1 a.1) hθ 𝒜
    exact mul_nonneg (pow_nonneg hl _) (mul_nonneg (hG.nonneg x) hb.1)
  · have h := gd_fun_scale i hi hS (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1)
      (fun a => (hθ a).1) hl hθθ 𝒜
    calc l ^ (i : ℕ) * (G x * testMartingale_fun i θ 𝒜 S
          (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1))
        = G x * (l ^ (i : ℕ) * testMartingale_fun i θ 𝒜 S
          (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hG.nonneg x)

end AvgX

section Scores

open scoped Classical in
/-- The grid scores lie in `[0, 1]` for `C₅ ≥ 0`. -/
private theorem gd_score_mem (e : Experiment) {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ}
    (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (ω : e.GridΩ ng) (k : ℕ) (i : Site e.N) :
    0 ≤ e.gridScore gr C₅ r ω k i ∧ e.gridScore gr C₅ r ω k i ≤ 1 := by
  unfold Experiment.gridScore
  split_ifs with h
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have hle : Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.nodeS ω k') i) k ≤ k := Nat.findGreatest_le k
    have := mul_nonneg hC₅ (sub_nonneg.2 (gd_time_mono gr hle))
    linarith
  · exact ⟨le_rfl, zero_le_one⟩

open scoped Classical in
/-- The decay of the grid scores over one step: `θ_{k+1} ≥ e^{−C₅ h_k} θ_k` (a visit at node
`k + 1` only moves the last visit forward). -/
private theorem gd_score_decay (e : Experiment) {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ}
    (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (ω : e.GridΩ ng) (k : ℕ) (i : Site e.N) :
    Real.exp (-(C₅ * clockStep gr k)) * e.gridScore gr C₅ r ω k i ≤
      e.gridScore gr C₅ r ω (k + 1) i := by
  have h1 := gd_score_mem e gr hC₅ r ω (k + 1) i
  unfold Experiment.gridScore at h1 ⊢
  by_cases hk : ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i
  · have hk1 : ∃ k' ≤ k + 1, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i := by
      obtain ⟨k', hk', h⟩ := hk
      exact ⟨k', hk'.trans (Nat.le_succ k), h⟩
    rw [if_pos hk, if_pos hk1, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hmono : Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.nodeS ω k') i) k ≤ Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.nodeS ω k') i) (k + 1) := Nat.findGreatest_mono_right _ (Nat.le_succ k)
    have := mul_le_mul_of_nonneg_left (gd_time_mono gr hmono) hC₅
    unfold clockStep
    linarith
  · rw [if_neg hk, mul_zero]
    exact h1.1

/-- The physical mean squared step `e_i` at node `k` is measurable on the grid space. -/
private theorem gd_physE_meas (e : Experiment) {ng : ℕ} (k : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.physE (e.nodeS ω k) i := by
  refine gd_grid_meas e (n := ng) (G := fun w A y' => e.physE (e.state w A y') i)
    (fun A => ?_) k
  have hS : ∀ a c, Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 a c :=
    fun a c => gd_state_meas e A a c (f := Prod.fst) (g := Prod.snd) continuous_fst
      continuous_snd
  have := gd_entry_meas hS
  unfold Experiment.physE
  exact (this.2.1 i).div (this.1 i)

open scoped Classical in
/-- The grid scores at node `k` are measurable on the grid space. -/
private theorem gd_score_meas (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ)
    (r : ℝ → ℝ) (k : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.gridScore gr C₅ r ω k i := by
  have hB : ∀ k' ≤ k, MeasurableSet {ω : e.GridΩ ng | r (clockTime gr k') ^ 2 ≤
      e.physE (e.nodeS ω k') i} := fun k' _ =>
    measurableSet_le measurable_const (gd_physE_meas e k' i)
  have hex : MeasurableSet {ω : e.GridΩ ng | ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
      e.physE (e.nodeS ω k') i} := by
    have : {ω : e.GridΩ ng | ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} =
        ⋃ k', ⋃ (_ : k' ≤ k), {ω | r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun k' => MeasurableSet.iUnion fun hk' => hB k' hk'
  have hfg : Measurable fun ω : e.GridΩ ng => Nat.findGreatest (fun k' =>
      r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i) k := measurable_findGreatest hB
  unfold Experiment.gridScore
  refine Measurable.ite hex ?_ measurable_const
  exact Real.measurable_exp.comp ((measurable_const.mul (measurable_const.sub
    ((measurable_from_nat (f := fun j => clockTime gr j)).comp hfg))).neg)

end Scores

section Bridge3

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The test average of `𝓛_fr` is the sum over the labels `b ∈ 𝒜` of the mean jumps of the
averaged functional under the Redheffer step at `b` (§41.2.4). -/
private theorem gd_frGen_avg {C₀ L : ℝ} {G : ℝ × ℝ → ℝ} (hG : TorusDensity N C₀ L G) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ N) (i : Fin 3) {θ : CopyIdx (Site N) ncp → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    {β : ℝ} (hβ : 0 < β) {S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (hS : S ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    ∑ b ∈ 𝒜, ∫ z, (testMartingale_avg N n G i θ (𝒜.erase b) (redheffer S b (closePhase β z)) -
        testMartingale_avg N n G i θ 𝒜 S) ∂ν =
      ∫ x in torusBox N, G x * frGen 𝒜 ν β (fun 𝒜' S' => testMartingale_fun i θ 𝒜' S'
          (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1)) S := by
  haveI := gd_box_finite N
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hX : ∀ l : CopyIdx (Site N) ncp, Measurable fun p : (ℝ × ℝ) × ℝ =>
      sphereTest N (2 ^ n) p.1 l.1 := fun l =>
    (gd_sphereTest_cont N (2 ^ n) l.1).measurable.comp measurable_fst
  set f : CopyIdx (Site N) ncp → (ℝ × ℝ) → ℝ → ℝ := fun b x z =>
    G x * (testMartingale_fun i θ (𝒜.erase b) (redheffer S b (closePhase β z))
        (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) -
      testMartingale_fun i θ 𝒜 S (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1))
    with hf
  have hint : ∀ b, Integrable (Function.uncurry (f b)) ((volume.restrict (torusBox N)).prod ν) := by
    intro b
    have hgood := gd_bad_null hac hβ.ne' (S b b)
    have hRm : ∀ a c, Measurable fun p : (ℝ × ℝ) × ℝ =>
        redheffer S b (closePhase β p.2) a c := fun a c =>
      gd_redheffer_meas (Q := ℝ × ℝ) (S := fun _ => S) (fun _ _ => measurable_const) b hβ.ne' a c
    have hm : Measurable (Function.uncurry (f b)) :=
      (hG.meas.comp measurable_fst).mul
        ((gd_fun_meas i hRm hX (θ := fun _ => θ) (fun _ => measurable_const) _).sub
          (gd_fun_meas i (S := fun _ => S) (fun _ _ => measurable_const) hX (θ := fun _ => θ)
            (fun _ => measurable_const) _))
    refine Integrable.of_bound hm.aestronglyMeasurable
      (C₀ / L ^ 2 * (Fintype.card (CopyIdx (Site N) ncp) * 64)) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox N))
      (ν := ν)).ae hgood] with ⟨x, z⟩ hp
    have hRz := redheffer_mem_unitaryGroup' hS b (norm_closePhase hβ z).le hp
    have h1 := gd_fun_bd i hRz (fun l a => gd_sphere_dist hR hn x l.1 a.1) hθ (𝒜.erase b)
    have h2 := gd_fun_bd i hS (fun l a => gd_sphere_dist hR hn x l.1 a.1) hθ 𝒜
    simp only [hf, Function.uncurry_apply_pair]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.nonneg x)]
    exact mul_le_mul (hG.le x) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      ((hG.nonneg x).trans (hG.le x))
  have hterm : ∀ b, ∫ z, (testMartingale_avg N n G i θ (𝒜.erase b)
        (redheffer S b (closePhase β z)) - testMartingale_avg N n G i θ 𝒜 S) ∂ν =
      ∫ x in torusBox N, ∫ z, f b x z ∂ν := by
    intro b
    rw [integral_integral_swap (hint b)]
    refine integral_congr_ae ?_
    filter_upwards [gd_bad_null hac hβ.ne' (S b b)] with z hz
    have hRz := redheffer_mem_unitaryGroup' hS b (norm_closePhase hβ z).le hz
    unfold testMartingale_avg
    rw [← integral_sub (gd_avg_int i hG hn hRz hθ _) (gd_avg_int i hG hn hS hθ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hf]
    ring
  have hint2 : ∀ b ∈ 𝒜, Integrable (fun x => ∫ z, f b x z ∂ν) (volume.restrict (torusBox N)) :=
    fun b _ => (hint b).integral_prod_left
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← integral_finsetSum _ hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hf, frGen, integral_const_mul, Finset.mul_sum]

/-- At a nonsingular physical state, the generator of the averaged functional is the sum over the
active copies of the mean jumps under the Redheffer steps (§41.2.4): closing an unmarked copy
changes nothing, and closing a marked open copy is the Redheffer step at its label with the
phase `z(y)`. -/
private theorem gd_phys_sum {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    {ν : Measure ℝ} (hac : ν ≪ volume) (n : ℕ) (G : ℝ × ℝ → ℝ) (i : Fin 3)
    (θ : CopyIdx (Site N) ncp → ℝ) (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    physGen ν (fun A' y' => testMartingale_avg N n G i θ
        (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A')
        (copyMatrix τ A' (physCopyState H σ τ A' y' E))) A y =
      ∑ b ∈ activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A,
        ∫ z, (testMartingale_avg N n G i θ
          ((activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A).erase b)
          (redheffer (copyMatrix τ A (physCopyState H σ τ A y E)) b
            (closePhase (copyBeta τ ncp) z)) -
          testMartingale_avg N n G i θ (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
            (copyMatrix τ A (physCopyState H σ τ A y E))) ∂ν := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  unfold physGen
  have hT : ∀ c ∈ Finset.univ \ A,
      (∫ z, (testMartingale_avg N n G i θ
          (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) (insert c A))
          (copyMatrix τ (insert c A)
            (physCopyState H σ τ (insert c A) (Function.update y c z) E)) -
        testMartingale_avg N n G i θ (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
          (copyMatrix τ A (physCopyState H σ τ A y E))) ∂ν) =
      if σ c.1 ≠ 0 then ∫ z, (testMartingale_avg N n G i θ
          ((activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A).erase (c.1, some c.2))
          (redheffer (copyMatrix τ A (physCopyState H σ τ A y E)) (c.1, some c.2)
            (closePhase (copyBeta τ ncp) z)) -
        testMartingale_avg N n G i θ (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
          (copyMatrix τ A (physCopyState H σ τ A y E))) ∂ν else 0 := by
    intro c hc
    obtain ⟨x₀, k₀⟩ := c
    have hc' : (x₀, k₀) ∉ A := by simpa using hc
    rw [gd_active_insert]
    by_cases hm : σ x₀ = 0
    · have hnot : (x₀, some k₀) ∉ activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A := by
        simp [activeCopies, hm]
      simp only [hm, ne_eq, not_true_eq_false, ite_false]
      rw [Finset.erase_eq_of_notMem hnot]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [gd_unmarked_step hH hσ hτ0 hτ1 hinv y hm z, sub_self]
      simp
    · have hpos : 0 < σ x₀ := lt_of_le_of_ne (hσ x₀) (Ne.symm hm)
      simp only [hm, ne_eq, not_false_eq_true, ite_true]
      refine integral_congr_ae ?_
      filter_upwards [gd_bad_null hac hβ.ne'
        (1 + (copyP τ A x₀ : ℂ) * (physCopyState H σ τ A y E - 1) x₀ x₀)] with z hz
      rw [gd_marked_step hH hσ hτ0 hτ1 hncp hinv y hc' hpos z hz
        (fun 𝒜 P₁ P₂ b h1 h2 hb1 hb2 he => gd_avg_dec n G i h1 h2 hb1 hb2 he θ 𝒜)]
  rw [Finset.sum_congr rfl hT]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun c : Site N × Fin ncp => ((c.1, some c.2) : CopyIdx (Site N) ncp))
    ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hc
    simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hc.2, c.2, rfl, hc.1⟩
  · intro c _ c' _ h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 h.2
  · intro b hb
    simp only [activeCopies, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
    obtain ⟨hb1, k, hk, hk2⟩ := hb
    refine ⟨(b.1, k), ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact ⟨hk2, by simpa using hb1⟩
    · ext <;> simp [hk]
  · intro c _
    rfl

/-- The generator of the averaged functional `V₀(θ)` or `V₁^∧(θ)` at a physical state is the
test average of the frozen-score generator `𝓛_fr` of its copy matrix (§41.2.4); when some
argument is singular, every state is `1` and both sides vanish. -/
private theorem gd_phys_gen {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume) {C₀ L : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : TorusDensity N C₀ L G) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) (i : Fin 3)
    (hi : i = 1 ∨ i = 2) {θ : CopyIdx (Site N) ncp → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    physGen ν (fun A' y' => testMartingale_avg N n G i θ
        (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A')
        (copyMatrix τ A' (physCopyState H σ τ A' y' E))) A y =
      ∫ x in torusBox N, G x * frGen (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A) ν
        (copyBeta τ ncp) (fun 𝒜' S' => testMartingale_fun i θ 𝒜' S'
          (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1))
        (copyMatrix τ A (physCopyState H σ τ A y E)) := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  by_cases hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det
  · rw [gd_phys_sum hH hσ hτ0 hτ1 hncp hinv hac n G i θ A y]
    exact gd_frGen_avg hG hn i hθ hac hβ (copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A
      (gd_state_unitary hH hσ hτ0 hτ1.le (hinv A y)).1) _
  · push_neg at hinv
    obtain ⟨A₁, y₁, h₁⟩ := hinv
    have hone : ∀ A' y', physCopyState H σ τ A' y' E = 1 := fun A' y' =>
      ((gd_state_cases hH hσ hτ0 hτ1.le A' y').resolve_left fun h =>
        gd_dichotomy hH hσ hτ0 hτ1.le (A₂ := A') (y₂ := y') h₁ h.1)
    have hc : ∀ A' : Finset (Site N × Fin ncp),
        copyMatrix τ A' (1 : Matrix (Site N) (Site N) ℂ) = 1 := fun A' => by simp [copyMatrix]
    simp only [physGen, frGen, hone, hc, gd_avg_one, gd_fun_redheffer_one i hi, gd_fun_one,
      sub_self, integral_zero, Finset.sum_const_zero, mul_zero]

end Bridge3

/-- The averaged scored variation `V(θ_k)` at the state of node `j` (`i = 1`: `V₀`, `i = 2`:
`V₁^∧`), at the test `X'_{n,y}` with the grid scores of node `k` (§42.4.3). -/
def gridDoob_val (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r : ℝ → ℝ) (n : ℕ)
    (g : ℝ × ℝ → ℝ) (i : Fin 3) (k j : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng) : ℝ :=
  testMartingale_avg e.N n (gKer e.N n g y) i (fun c => e.gridScore gr C₅ r ω k c.1)
    (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω j))
    (copyMatrix e.τ (e.nodeA ω j) (e.nodeS ω j))

/-- The frozen-score generator `𝓛_fr V(θ_k)` at the state of node `k`, at the test `X'_{n,y}`
(§41.2.4, §42.4.3). -/
def gridDoob_gen (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r : ℝ → ℝ) (n : ℕ)
    (g : ℝ × ℝ → ℝ) (i : Fin 3) (k : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng) : ℝ :=
  ∫ x in torusBox e.N, gKer e.N n g y x *
    frGen (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k))
      e.shift (copyBeta e.τ e.ncp)
      (fun 𝒜' S' => testMartingale_fun i (fun c => e.gridScore gr C₅ r ω k c.1) 𝒜' S'
        (fun c : CopyIdx (Site e.N) e.ncp => sphereTest e.N (2 ^ n) x c.1))
      (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))

/-- The compensated frozen-score process
`M_j = Σ_{k<j} (V(θ_k)(s_{k+1}) − V(θ_k)(s_k) − h_k 𝓛_fr V(θ_k)(s_k))` (§42.4.3). -/
def gridDoob_mart (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r : ℝ → ℝ) (n : ℕ)
    (g : ℝ × ℝ → ℝ) (i : Fin 3) (j : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng) : ℝ :=
  ∑ k ∈ Finset.range j, (gridDoob_val e gr C₅ r n g i k (k + 1) y ω -
    gridDoob_val e gr C₅ r n g i k k y ω - clockStep gr k * gridDoob_gen e gr C₅ r n g i k y ω)

section GridMeas

/-- A function selected by a finite set with measurable membership events is measurable. -/
private theorem gd_select {Q : Type*} [MeasurableSpace Q] {α : Type*} [Finite α]
    {h : Q → Finset α} (hh : ∀ a, MeasurableSet {p | a ∈ h p})
    {F : Finset α → Q → ℝ} (hF : ∀ s, Measurable (F s)) : Measurable fun p => F (h p) p := by
  classical
  have := Fintype.ofFinite α
  have hsum : (fun p => F (h p) p) = fun p => ∑ s : Finset α, if h p = s then F s p else 0 := by
    funext p
    rw [Finset.sum_ite_eq Finset.univ (h p) fun s => F s p, if_pos (Finset.mem_univ _)]
  rw [hsum]
  refine Finset.measurable_sum _ fun s _ => Measurable.ite ?_ (hF s) measurable_const
  have : {p | h p = s} = ⋂ a, {p | a ∈ h p ↔ a ∈ s} := by
    ext p
    simp [Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ s
  · simpa only [ha, iff_true] using hh a
  · simp only [ha, iff_false]
    exact (hh a).compl

/-- The membership events of the active copies at node `k` are measurable on the grid space. -/
private theorem gd_active_meas (e : Experiment) {ng : ℕ} (k : ℕ) (a : CopyIdx (Site e.N) e.ncp) :
    MeasurableSet {ω : e.GridΩ ng |
      a ∈ activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k)} := by
  obtain ⟨x, _ | k₀⟩ := a
  · have : {ω : e.GridΩ ng | (x, none) ∈
        activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k)} = ∅ := by
      ext ω
      simp [activeCopies]
    rw [this]
    exact MeasurableSet.empty
  · have h1 : MeasurableSet {ω : e.GridΩ ng | ω.1.2 x ≠ 0} :=
      (measurableSet_eq_fun ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
        measurable_const).compl
    have h2 : MeasurableSet {ω : e.GridΩ ng | e.lab (x, k₀) ∈ clockRung ω.2 k} :=
      measurable_snd (gridPast_le k _ (gd_mem_rung_meas (n := ng) (m := e.m) le_rfl
        (e.lab (x, k₀))))
    have : {ω : e.GridΩ ng | (x, some k₀) ∈ activeCopies
        (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k)} =
        {ω | ω.1.2 x ≠ 0} ∩ {ω | e.lab (x, k₀) ∈ clockRung ω.2 k}ᶜ := by
      ext ω
      simp [activeCopies, Experiment.nodeA, Experiment.closed]
    rw [this]
    exact h1.inter h2.compl

/-- The entries of the copy matrix at node `k` are measurable on the grid space. -/
private theorem gd_Sh_meas (e : Experiment) {ng : ℕ} (k : ℕ) (a c : CopyIdx (Site e.N) e.ncp) :
    Measurable fun ω : e.GridΩ ng => copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k) a c :=
  gd_grid_meas e (n := ng) (G := fun w A y' => copyMatrix e.τ (e.closed A) (e.state w A y') a c)
    (fun A => gd_copyMatrix_meas e.τ (e.closed A) (fun i k => gd_state_meas e A i k
      (f := Prod.fst) (g := Prod.snd) continuous_fst continuous_snd) a c) k

/-- The averaged scored variations are jointly measurable in the centre and the grid sample. -/
private theorem gd_val_meas (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r : ℝ → ℝ)
    (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (i : Fin 3) (k j : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => gridDoob_val e gr C₅ r n g i k j p.1 p.2 := by
  refine gd_select (h := fun p : (ℝ × ℝ) × e.GridΩ ng =>
    activeCopies (Finset.univ.filter fun x : Site e.N => p.2.1.2 x ≠ 0) (e.nodeA p.2 j))
    (fun a => measurable_snd (gd_active_meas e j a))
    (F := fun 𝒜 p => testMartingale_avg e.N n (gKer e.N n g p.1) i
      (fun c => e.gridScore gr C₅ r p.2 k c.1) 𝒜 (copyMatrix e.τ (e.nodeA p.2 j) (e.nodeS p.2 j)))
    fun 𝒜 => ?_
  exact gd_avg_meas (Q := (ℝ × ℝ) × e.GridΩ ng) n i (g := fun p => gKer e.N n g p.1)
    ((gd_gKer_meas hg n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (fun a c => (gd_Sh_meas e j a c).comp measurable_snd)
    (θ := fun p c => e.gridScore gr C₅ r p.2 k c.1)
    (fun a => (gd_score_meas e gr C₅ r k a.1).comp measurable_snd) 𝒜

/-- The frozen-score generators are jointly measurable in the centre and the grid sample. -/
private theorem gd_gen_meas (e : Experiment) [IsProbabilityMeasure e.shift] (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (i : Fin 3) (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => gridDoob_gen e gr C₅ r n g i k p.1 p.2 := by
  have hβ : copyBeta e.τ e.ncp ≠ 0 := (div_pos (by linarith) (by exact_mod_cast hncp)).ne'
  have hS : ∀ a c, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      copyMatrix e.τ (e.nodeA p.2 k) (e.nodeS p.2 k) a c := fun a c =>
    (gd_Sh_meas e k a c).comp measurable_snd
  have hθ : ∀ a : CopyIdx (Site e.N) e.ncp, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      e.gridScore gr C₅ r p.2 k a.1 := fun a => (gd_score_meas e gr C₅ r k a.1).comp measurable_snd
  refine gd_select (h := fun p : (ℝ × ℝ) × e.GridΩ ng =>
    activeCopies (Finset.univ.filter fun x : Site e.N => p.2.1.2 x ≠ 0) (e.nodeA p.2 k))
    (fun a => measurable_snd (gd_active_meas e k a))
    (F := fun 𝒜 p => ∫ x in torusBox e.N, gKer e.N n g p.1 x *
      frGen 𝒜 e.shift (copyBeta e.τ e.ncp)
        (fun 𝒜' S' => testMartingale_fun i (fun c => e.gridScore gr C₅ r p.2 k c.1) 𝒜' S'
          (fun c : CopyIdx (Site e.N) e.ncp => sphereTest e.N (2 ^ n) x c.1))
        (copyMatrix e.τ (e.nodeA p.2 k) (e.nodeS p.2 k))) fun 𝒜 => ?_
  have hX : ∀ l : CopyIdx (Site e.N) e.ncp,
      Measurable fun q : (((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ)) × ℝ =>
        sphereTest e.N (2 ^ n) q.1.2 l.1 := fun l =>
    (gd_sphereTest_cont e.N _ l.1).measurable.comp (measurable_snd.comp measurable_fst)
  have hθ' : ∀ a : CopyIdx (Site e.N) e.ncp,
      Measurable fun q : (((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ)) × ℝ =>
        e.gridScore gr C₅ r q.1.1.2 k a.1 := fun a =>
    (hθ a).comp (measurable_fst.comp measurable_fst)
  have hfr : Measurable fun q : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) =>
      frGen 𝒜 e.shift (copyBeta e.τ e.ncp)
        (fun 𝒜' S' => testMartingale_fun i (fun c => e.gridScore gr C₅ r q.1.2 k c.1) 𝒜' S'
          (fun c : CopyIdx (Site e.N) e.ncp => sphereTest e.N (2 ^ n) q.2 c.1))
        (copyMatrix e.τ (e.nodeA q.1.2 k) (e.nodeS q.1.2 k)) := by
    unfold frGen
    refine Finset.measurable_sum _ fun b _ => ?_
    have hR := gd_redheffer_meas (Q := ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ))
      (S := fun q => copyMatrix e.τ (e.nodeA q.1.2 k) (e.nodeS q.1.2 k))
      (fun a c => (hS a c).comp measurable_fst) b hβ
    have h1 := gd_fun_meas i hR hX (θ := fun q c => e.gridScore gr C₅ r q.1.1.2 k c.1) hθ'
      (𝒜.erase b)
    have h2 := gd_fun_meas i (S := fun q : (((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ)) × ℝ =>
        copyMatrix e.τ (e.nodeA q.1.1.2 k) (e.nodeS q.1.1.2 k))
      (fun a c => (hS a c).comp (measurable_fst.comp measurable_fst)) hX
      (θ := fun q c => e.gridScore gr C₅ r q.1.1.2 k c.1) hθ' 𝒜
    exact ((h1.sub h2).stronglyMeasurable.integral_prod_right' (ν := e.shift)).measurable
  have hK : Measurable fun q : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) => gKer e.N n g q.1.1 q.2 :=
    (gd_gKer_meas hg n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact ((hK.mul hfr).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (torusBox e.N))).measurable

end GridMeas

section GenNode

/-- At a sample with nonnegative strengths, the clock generator of the averaged functional with
the scores of node `k` is the frozen-score generator `𝓛_fr V(θ_k)` of the copy matrix of
node `k`. -/
private theorem gd_gen_node (e : Experiment) [IsProbabilityMeasure e.shift] (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hac : e.shift ≪ volume) {ng : ℕ} (gr : GridNodes ng)
    {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) (i : Fin 3) (hi : i = 1 ∨ i = 2)
    {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (y : ℝ × ℝ) (k : ℕ) :
    clockGen (fun _ => e.shift) (fun A y' _ => testMartingale_avg e.N n (gKer e.N n g y) i
        (fun c => e.gridScore gr C₅ r ω k c.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
        (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) (clockRung ω.2 k) (clockY ω.2 k) 0 =
      gridDoob_gen e gr C₅ r n g i k y ω := by
  have h := gd_gen_relabel e e.shift (fun A' y'' => testMartingale_avg e.N n (gKer e.N n g y) i
    (fun c => e.gridScore gr C₅ r ω k c.1)
    (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) A')
    (copyMatrix e.τ A' (physCopyState (torusHam e.N ω.1.1) ω.1.2 e.τ A' y'' e.cc.E)))
    (clockRung ω.2 k) (clockY ω.2 k) 0
  refine h.trans ?_
  exact gd_phys_gen (gd_torusHam_symm e.N ω.1.1) hω hτ0 hτ1 hncp hac (gd_gKer_density hg n y) hn
    i hi (fun a => gd_score_mem e gr hC₅ r ω k a.1) _ _

/-- At a sample with nonnegative strengths, `|𝓛_fr V(θ_k)| ≤ m · 64 |κ|`. -/
private theorem gd_gen_bd (e : Experiment) [IsProbabilityMeasure e.shift] (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hac : e.shift ≪ volume) {ng : ℕ} (gr : GridNodes ng)
    {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) (i : Fin 3) (hi : i = 1 ∨ i = 2)
    {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (y : ℝ × ℝ) (k : ℕ) :
    |gridDoob_gen e gr C₅ r n g i k y ω| ≤ e.m * testMartingale_Fb e := by
  rw [← gd_gen_node e hτ0 hτ1 hncp hac gr hC₅ r n hg hn i hi hω y k]
  have hθ : ∀ a : CopyIdx (Site e.N) e.ncp, 0 ≤ e.gridScore gr C₅ r ω k a.1 ∧
      e.gridScore gr C₅ r ω k a.1 ≤ 1 := fun a => gd_score_mem e gr hC₅ r ω k a.1
  have hb : ∀ A y', 0 ≤ testMartingale_avg e.N n (gKer e.N n g y) i
        (fun c => e.gridScore gr C₅ r ω k c.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
        (copyMatrix e.τ (e.closed A) (e.state ω.1 A y')) ∧
      testMartingale_avg e.N n (gKer e.N n g y) i
        (fun c => e.gridScore gr C₅ r ω k c.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
        (copyMatrix e.τ (e.closed A) (e.state ω.1 A y')) ≤ testMartingale_Fb e := fun A y' =>
    gd_avg_bd i (gd_gKer_density hg n y) hn (copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp
      (e.closed A) (gd_state_unit e hω hτ0 hτ1 A y')) hθ _
  have hFb : 0 ≤ testMartingale_Fb e := by unfold testMartingale_Fb; positivity
  unfold clockGen
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ a ∈ (clockRung ω.2 k)ᶜ, |∫ z, (testMartingale_avg e.N n (gKer e.N n g y) i
        (fun c => e.gridScore gr C₅ r ω k c.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
          (e.closed (insert a (clockRung ω.2 k))))
        (copyMatrix e.τ (e.closed (insert a (clockRung ω.2 k)))
          (e.state ω.1 (insert a (clockRung ω.2 k)) (Function.update (clockY ω.2 k) a z))) -
      testMartingale_avg e.N n (gKer e.N n g y) i
        (fun c => e.gridScore gr C₅ r ω k c.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
          (e.closed (clockRung ω.2 k)))
        (copyMatrix e.τ (e.closed (clockRung ω.2 k)) (e.state ω.1 (clockRung ω.2 k)
          (clockY ω.2 k)))) ∂e.shift| ≤ testMartingale_Fb e := by
    intro a _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := testMartingale_Fb e)
      (Filter.Eventually.of_forall fun z => ?_)).trans (le_of_eq ?_)
    · have h1 := hb (insert a (clockRung ω.2 k)) (Function.update (clockY ω.2 k) a z)
      have h2 := hb (clockRung ω.2 k) (clockY ω.2 k)
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [probReal_univ, mul_one]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hFb
  exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin e.m).le

end GenNode

section Path

/-- The pathwise frozen-score inequality: with `M_j = Σ_{k<j} (u_k − v_k − h_k G_k)` and the
decay `e^{−c h_k} u_k ≤ v_{k+1}`,
`Σ_{k<j} h_k G_k ≤ v_j + Σ_{k<j} (c h_k v_k + c h₀ B h_k + c h_k (|M_{k+1}| + |M_k|)) + |M_j|`. -/
private theorem gd_path {v u G h M : ℕ → ℝ} {c h₀ B : ℝ} (hc : 0 ≤ c) (hv : ∀ k, 0 ≤ v k)
    (hu : ∀ k, 0 ≤ u k) (hdec : ∀ k, Real.exp (-(c * h k)) * u k ≤ v (k + 1))
    (hh : ∀ k, 0 ≤ h k) (hG : ∀ k, |G k| ≤ B)
    (hM : ∀ j, M j = ∑ k ∈ Finset.range j, (u k - v k - h k * G k)) (j : ℕ)
    (hh₀ : ∀ k < j, h k ≤ h₀) :
    ∑ k ∈ Finset.range j, h k * G k ≤ v j + (∑ k ∈ Finset.range j,
      (c * h k * v k + c * h₀ * B * h k + c * h k * (|M (k + 1)| + |M k|))) + |M j| := by
  have hstep : ∀ k ∈ Finset.range j, u k - v k ≤ (v (k + 1) - v k) +
      (c * h k * v k + c * h₀ * B * h k + c * h k * (|M (k + 1)| + |M k|)) := by
    intro k hk
    have hk' := hh₀ k (Finset.mem_range.1 hk)
    have h1 : u k ≤ v (k + 1) + c * h k * u k := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(c * h k))) (hu k)
      have e3 : (-(c * h k) + 1) * u k = u k - c * h k * u k := by ring
      linarith [hdec k]
    have hdiff : M (k + 1) - M k = u k - v k - h k * G k := by
      rw [hM, hM, Finset.sum_range_succ]; ring
    have hB : h k * G k ≤ h₀ * B := by
      calc h k * G k ≤ h k * |G k| := mul_le_mul_of_nonneg_left (le_abs_self _) (hh k)
        _ ≤ h₀ * B := mul_le_mul hk' (hG k) (abs_nonneg _) ((hh k).trans hk')
    have hMd : M (k + 1) - M k ≤ |M (k + 1)| + |M k| := by
      have := le_abs_self (M (k + 1)); have := neg_abs_le (M k); linarith
    have hch : 0 ≤ c * h k := mul_nonneg hc (hh k)
    have h4 := mul_le_mul_of_nonneg_left (show v k + h k * G k + (M (k + 1) - M k) ≤
      v k + h₀ * B + (|M (k + 1)| + |M k|) by linarith) hch
    have e1 : c * h k * u k = c * h k * (v k + h k * G k + (M (k + 1) - M k)) := by
      rw [hdiff]; ring
    have e2 : c * h k * (v k + h₀ * B + (|M (k + 1)| + |M k|)) =
        c * h k * v k + c * h₀ * B * h k + c * h k * (|M (k + 1)| + |M k|) := by ring
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_range_sub] at hsum
  have hMj : M j = (∑ k ∈ Finset.range j, (u k - v k)) - ∑ k ∈ Finset.range j, h k * G k := by
    rw [hM, ← Finset.sum_sub_distrib]
  have := neg_abs_le (M j)
  linarith [hv 0]

/-- Integration of the pathwise inequality against a finite measure. -/
private theorem gd_int_ineq {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {j : ℕ} {h : ℕ → ℝ} {c cst : ℝ} {FG FV FM : ℕ → X → ℝ} {FA : X → ℝ}
    (hG : ∀ k, Integrable (FG k) P) (hV : ∀ k, Integrable (FV k) P) (hA : Integrable FA P)
    (hM : ∀ k, Integrable (FM k) P)
    (hpt : ∀ᵐ p ∂P, ∑ k ∈ Finset.range j, h k * FG k p ≤ FA p +
      c * (∑ k ∈ Finset.range j, h k * FV k p) + cst + |FM j p| +
      c * ∑ k ∈ Finset.range j, h k * (|FM (k + 1) p| + |FM k p|)) :
    ∑ k ∈ Finset.range j, h k * ∫ p, FG k p ∂P ≤ ∫ p, FA p ∂P +
      c * ∑ k ∈ Finset.range j, h k * ∫ p, FV k p ∂P + cst * P.real Set.univ +
      ∫ p, |FM j p| ∂P +
      c * ∑ k ∈ Finset.range j, h k * ∫ p, (|FM (k + 1) p| + |FM k p|) ∂P := by
  have iL : Integrable (fun p => ∑ k ∈ Finset.range j, h k * FG k p) P :=
    integrable_finsetSum _ fun k _ => (hG k).const_mul (h k)
  have iV0 : Integrable (fun p => ∑ k ∈ Finset.range j, h k * FV k p) P :=
    integrable_finsetSum _ fun k _ => (hV k).const_mul (h k)
  have iMM0 : Integrable (fun p => ∑ k ∈ Finset.range j, h k * (|FM (k + 1) p| + |FM k p|)) P :=
    integrable_finsetSum _ fun k _ => ((hM (k + 1)).abs.add (hM k).abs).const_mul (h k)
  have i1 : Integrable (fun p => FA p + c * ∑ k ∈ Finset.range j, h k * FV k p) P :=
    hA.add (iV0.const_mul c)
  have i2 : Integrable (fun p => FA p + c * (∑ k ∈ Finset.range j, h k * FV k p) + cst) P :=
    i1.add (integrable_const cst)
  have i3 : Integrable (fun p => FA p + c * (∑ k ∈ Finset.range j, h k * FV k p) + cst +
      |FM j p|) P := i2.add (hM j).abs
  have h1 : ∫ p, ∑ k ∈ Finset.range j, h k * FG k p ∂P ≤ ∫ p, (FA p +
      c * (∑ k ∈ Finset.range j, h k * FV k p) + cst + |FM j p| +
      c * ∑ k ∈ Finset.range j, h k * (|FM (k + 1) p| + |FM k p|)) ∂P :=
    integral_mono_ae iL (i3.add (iMM0.const_mul c)) hpt
  have iGk : ∀ k ∈ Finset.range j, Integrable (fun p => h k * FG k p) P :=
    fun k _ => (hG k).const_mul (h k)
  have iVk : ∀ k ∈ Finset.range j, Integrable (fun p => h k * FV k p) P :=
    fun k _ => (hV k).const_mul (h k)
  have iMk : ∀ k ∈ Finset.range j,
      Integrable (fun p => h k * (|FM (k + 1) p| + |FM k p|)) P :=
    fun k _ => ((hM (k + 1)).abs.add (hM k).abs).const_mul (h k)
  rw [integral_finsetSum _ iGk] at h1
  rw [integral_add i3 (iMM0.const_mul c), integral_add i2 (hM j).abs,
    integral_add i1 (integrable_const cst), integral_add hA (iV0.const_mul c),
    integral_const_mul, integral_const_mul, integral_finsetSum _ iVk,
    integral_finsetSum _ iMk, integral_const, smul_eq_mul] at h1
  simp only [integral_const_mul] at h1
  linarith

end Path

section Integrate

/-- Almost every grid sample has nonnegative strengths. -/
private theorem gd_ae_nonneg (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ x, 0 ≤ ω.1.2 x := by
  have hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := (gd_law_marks e).mono fun w hw x => by
    rcases hw x with h | h <;> rw [h]
    exact (Real.exp_pos _).le
  have hgl : e.gridLaw hν gr =
      e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
  rw [hgl]
  exact Measure.quasiMeasurePreserving_fst.ae hlaw

/-- The grid law is finite when the law of the sample is. -/
private theorem gd_gridLaw_fin (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [IsFiniteMeasure e.law] {ng : ℕ} (gr : GridNodes ng) : IsFiniteMeasure (e.gridLaw hν gr) := by
  have hgl : e.gridLaw hν gr =
      e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
  rw [hgl]
  infer_instance

/-- The grid law is s-finite when the law of the sample is finite. -/
private theorem gd_gridLaw_sfin (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [IsFiniteMeasure e.law] {ng : ℕ} (gr : GridNodes ng) : SFinite (e.gridLaw hν gr) := by
  have := gd_gridLaw_fin e gr
  exact @instSFiniteOfSigmaFinite _ _ _ (IsFiniteMeasure.toSigmaFinite _)

/-- A measurable function on the box times the grid space that is bounded at the samples with
nonnegative strengths is integrable. -/
private theorem gd_P_int (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [IsFiniteMeasure e.law] {ng : ℕ} (gr : GridNodes ng)
    {f : (ℝ × ℝ) × e.GridΩ ng → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ y, |f (y, ω)| ≤ C) :
    Integrable f ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  haveI := gd_box_finite e.N
  haveI := gd_gridLaw_fin e gr
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
    (ν := e.gridLaw hν gr)).ae (gd_ae_nonneg e gr)] with p hp
  rw [Real.norm_eq_abs]
  exact hb p.2 hp p.1

/-- The restriction to a measurable family of events is measurable. -/
private theorem gd_ind_meas {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {𝒜 : X → Set Y} (h𝒜 : MeasurableSet {p : X × Y | p.2 ∈ 𝒜 p.1}) {H : X → Y → ℝ}
    (hH : Measurable fun p : X × Y => H p.1 p.2) :
    Measurable fun p : X × Y => (𝒜 p.1).indicator (H p.1) p.2 := by
  have : (fun p : X × Y => (𝒜 p.1).indicator (H p.1) p.2) =
      {p : X × Y | p.2 ∈ 𝒜 p.1}.indicator (fun p => H p.1 p.2) := by
    funext p
    by_cases hp : p.2 ∈ 𝒜 p.1
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ {p : X × Y | p.2 ∈ 𝒜 p.1}
        from hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ {p : X × Y | p.2 ∈ 𝒜 p.1}
        from hp)]
  rw [this]
  exact hH.indicator h𝒜

/-- The restriction to an event is bounded by the function. -/
private theorem gd_ind_abs {Y : Type*} (s : Set Y) (H : Y → ℝ) (ω : Y) :
    |s.indicator H ω| ≤ |H ω| := by
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω, abs_zero]; exact abs_nonneg _

/-- The centre average as an integral over the box times the grid space. -/
private theorem gd_cAvg_eq (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [IsFiniteMeasure e.law] {ng : ℕ}
    (gr : GridNodes ng) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)} {H : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hI : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator (H p.1) p.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    e.cAvg hν gr 𝒜 H = ((e.N : ℝ) ^ 2)⁻¹ *
      ∫ p, (𝒜 p.1).indicator (H p.1) p.2
        ∂(volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr) := by
  haveI := gd_gridLaw_sfin e gr
  unfold Experiment.cAvg
  rw [integral_prod _ hI]

end Integrate

section Core

/-- At a sample with nonnegative strengths, the averaged scored variations lie in
`[0, 64 |κ|]`. -/
private theorem gd_val_bd (e : Experiment) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) (i : Fin 3)
    {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (y : ℝ × ℝ) (k j : ℕ) :
    0 ≤ gridDoob_val e gr C₅ r n g i k j y ω ∧
      gridDoob_val e gr C₅ r n g i k j y ω ≤ testMartingale_Fb e :=
  gd_avg_bd i (gd_gKer_density hg n y) hn (copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp
    (e.nodeA ω j) (gd_state_unit e hω hτ0 hτ1 _ _)) (fun a => gd_score_mem e gr hC₅ r ω k a.1) _

/-- The decay `e^{−i C₅ h_k} V(θ_k)(s_{k+1}) ≤ V(θ_{k+1})(s_{k+1})`. -/
private theorem gd_val_decay (e : Experiment) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) (i : Fin 3)
    (hi : i = 1 ∨ i = 2) {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (y : ℝ × ℝ) (k : ℕ) :
    Real.exp (-(((i : ℕ) : ℝ) * C₅ * clockStep gr k)) * gridDoob_val e gr C₅ r n g i k (k + 1) y ω ≤
      gridDoob_val e gr C₅ r n g i (k + 1) (k + 1) y ω := by
  have h := gd_avg_scale i hi (gd_gKer_density hg n y) hn
    (copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (e.nodeA ω (k + 1))
      (gd_state_unit e hω hτ0 hτ1 (clockRung ω.2 (k + 1)) (clockY ω.2 (k + 1))))
    (fun a => gd_score_mem e gr hC₅ r ω k a.1) (fun a => gd_score_mem e gr hC₅ r ω (k + 1) a.1)
    (Real.exp_pos _).le (fun a => gd_score_decay e gr hC₅ r ω k a.1)
    (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω (k + 1)))
  have he : Real.exp (-(((i : ℕ) : ℝ) * C₅ * clockStep gr k)) =
      Real.exp (-(C₅ * clockStep gr k)) ^ (i : ℕ) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [he]
  exact h

/-- At a sample with nonnegative strengths, `|M_j| ≤ Σ_{k<j} (2 F_b + h_k m F_b)`. -/
private theorem gd_mart_bd (e : Experiment) [IsProbabilityMeasure e.shift] (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hac : e.shift ≪ volume) {ng : ℕ} (gr : GridNodes ng)
    {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) (i : Fin 3) (hi : i = 1 ∨ i = 2)
    {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (y : ℝ × ℝ) (j : ℕ) :
    |gridDoob_mart e gr C₅ r n g i j y ω| ≤ ∑ k ∈ Finset.range j,
      (2 * testMartingale_Fb e + clockStep gr k * (e.m * testMartingale_Fb e)) := by
  unfold gridDoob_mart
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have h1 := gd_val_bd e hτ0 hτ1 hncp gr hC₅ r n hg hn i hω y k (k + 1)
  have h2 := gd_val_bd e hτ0 hτ1 hncp gr hC₅ r n hg hn i hω y k k
  have h3 := gd_gen_bd e hτ0 hτ1 hncp hac gr hC₅ r n hg hn i hi hω y k
  have h4 : |clockStep gr k * gridDoob_gen e gr C₅ r n g i k y ω| ≤
      clockStep gr k * (e.m * testMartingale_Fb e) := by
    rw [abs_mul, abs_of_nonneg (gd_step_nonneg gr k)]
    exact mul_le_mul_of_nonneg_left h3 (gd_step_nonneg gr k)
  have := abs_le.1 h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The compensated process is measurable on the box times the grid space. -/
private theorem gd_mart_meas (e : Experiment) [IsProbabilityMeasure e.shift] (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (i : Fin 3) (j : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => gridDoob_mart e gr C₅ r n g i j p.1 p.2 := by
  unfold gridDoob_mart
  exact Finset.measurable_sum _ fun k _ =>
    ((gd_val_meas e gr C₅ r n hg i k (k + 1)).sub (gd_val_meas e gr C₅ r n hg i k k)).sub
      (measurable_const.mul (gd_gen_meas e hτ1 hncp gr C₅ r n hg i k))

/-- The integrated frozen-score inequality (§42.4.3): for `i = 1, 2`,
`⟨⟨𝓛_fr V⟩⟩_{s_j} ≤ ⟨V(s_j)⟩ + i C₅ ⟨⟨V⟩⟩_{s_j} + i C₅ h₀ m F_b T + (1 + 2 i C₅ T) K` when every
`⟨|M_{j'}|⟩` with `j' ≤ n` is at most `K`. -/
private theorem gd_core (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hac : e.shift ≪ volume) {ng : ℕ} (gr : GridNodes ng) {h₀ T : ℝ} (hfit : GridFits gr h₀ T)
    (hh₀ : 0 ≤ h₀) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) (i : Fin 3) (hi : i = 1 ∨ i = 2)
    {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {jt : ℕ} (hjt : jt ≤ ng)
    {K : ℝ} (hK : ∀ j ≤ ng, e.cAvg hν gr (fun _ => Set.univ)
      (fun y ω => |gridDoob_mart e gr C₅ r n g i j y ω|) ≤ K) :
    e.cInt hν gr 𝒜 (fun k y ω => gridDoob_gen e gr C₅ r n g i k y ω) jt ≤
      e.cAvg hν gr 𝒜 (fun y ω => gridDoob_val e gr C₅ r n g i jt jt y ω) +
      (((i : ℕ) : ℝ) * C₅) * e.cInt hν gr 𝒜 (fun k y ω => gridDoob_val e gr C₅ r n g i k k y ω) jt +
      (((i : ℕ) : ℝ) * C₅) * h₀ * (e.m * testMartingale_Fb e) * T +
      (1 + 2 * (((i : ℕ) : ℝ) * C₅) * T) * K := by
  haveI : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  haveI := gd_box_finite e.N
  haveI := gd_gridLaw_fin e gr
  haveI := gd_gridLaw_sfin e gr
  set P := (volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr) with hP
  set c : ℝ := ((i : ℕ) : ℝ) * C₅ with hc
  set B : ℝ := e.m * testMartingale_Fb e with hB
  have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) hC₅
  have hFb : 0 ≤ testMartingale_Fb e := by unfold testMartingale_Fb; positivity
  have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hFb
  have hN2 : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have := Nat.cast_pos (α := ℝ).2 (NeZero.pos e.N); positivity
  have hsteps : ∑ k ∈ Finset.range jt, clockStep gr k ≤ T := gd_steps_le gr hfit.2 hjt
  have hT0 : 0 ≤ T := hfit.2 ▸ gd_time_nonneg gr ng
  have hh₀k : ∀ k < jt, clockStep gr k ≤ h₀ := fun k hk => hfit.1 k (lt_of_lt_of_le hk hjt)
  -- the functions on the box times the grid space
  set FG : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun k p =>
    (𝒜 p.1).indicator (fun ω => gridDoob_gen e gr C₅ r n g i k p.1 ω) p.2 with hFG
  set FV : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun k p =>
    (𝒜 p.1).indicator (fun ω => gridDoob_val e gr C₅ r n g i k k p.1 ω) p.2 with hFV
  set FM : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun j p => gridDoob_mart e gr C₅ r n g i j p.1 p.2
    with hFM
  have iG : ∀ k, Integrable (FG k) P := fun k =>
    gd_P_int e gr (gd_ind_meas h𝒜 (gd_gen_meas e hτ1 hncp gr C₅ r n hg i k)) (C := B)
      fun ω hω y => (gd_ind_abs _ _ _).trans
        (gd_gen_bd e hτ0 hτ1 hncp hac gr hC₅ r n hg hn i hi hω y k)
  have hvabs : ∀ k j ω, (∀ x, 0 ≤ ω.1.2 x) → ∀ y,
      |gridDoob_val e gr C₅ r n g i k j y ω| ≤ testMartingale_Fb e := fun k j ω hω y => by
    have := gd_val_bd e hτ0 hτ1 hncp gr hC₅ r n hg hn i hω y k j
    rw [abs_of_nonneg this.1]; exact this.2
  have iV : ∀ k, Integrable (FV k) P := fun k =>
    gd_P_int e gr (gd_ind_meas h𝒜 (gd_val_meas e gr C₅ r n hg i k k)) (C := testMartingale_Fb e)
      fun ω hω y => (gd_ind_abs _ _ _).trans (hvabs k k ω hω y)
  have iA : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      (𝒜 p.1).indicator (fun ω => gridDoob_val e gr C₅ r n g i jt jt p.1 ω) p.2) P :=
    gd_P_int e gr (gd_ind_meas h𝒜 (gd_val_meas e gr C₅ r n hg i jt jt))
      (C := testMartingale_Fb e) fun ω hω y => (gd_ind_abs _ _ _).trans (hvabs jt jt ω hω y)
  have iM : ∀ j, Integrable (FM j) P := fun j =>
    gd_P_int e gr (gd_mart_meas e hτ1 hncp gr C₅ r n hg i j) fun ω hω y =>
      gd_mart_bd e hτ0 hτ1 hncp hac gr hC₅ r n hg hn i hi hω y j
  -- the pathwise inequality
  have hpt : ∀ᵐ p ∂P, ∑ k ∈ Finset.range jt, clockStep gr k * FG k p ≤
      (𝒜 p.1).indicator (fun ω => gridDoob_val e gr C₅ r n g i jt jt p.1 ω) p.2 +
      c * (∑ k ∈ Finset.range jt, clockStep gr k * FV k p) + c * h₀ * B * T + |FM jt p| +
      c * ∑ k ∈ Finset.range jt, clockStep gr k * (|FM (k + 1) p| + |FM k p|) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
      (ν := e.gridLaw hν gr)).ae (gd_ae_nonneg e gr)] with p hp
    have hMM : 0 ≤ c * ∑ k ∈ Finset.range jt, clockStep gr k * (|FM (k + 1) p| + |FM k p|) :=
      mul_nonneg hc0 (Finset.sum_nonneg fun k _ =>
        mul_nonneg (gd_step_nonneg gr k) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    have hcst : c * h₀ * B * (∑ k ∈ Finset.range jt, clockStep gr k) ≤ c * h₀ * B * T :=
      mul_le_mul_of_nonneg_left hsteps (mul_nonneg (mul_nonneg hc0 hh₀) hB0)
    by_cases hin : p.2 ∈ 𝒜 p.1
    · simp only [hFG, hFV, Set.indicator_of_mem hin]
      have h := gd_path (v := fun k => gridDoob_val e gr C₅ r n g i k k p.1 p.2)
        (u := fun k => gridDoob_val e gr C₅ r n g i k (k + 1) p.1 p.2)
        (G := fun k => gridDoob_gen e gr C₅ r n g i k p.1 p.2) (h := clockStep gr)
        (M := fun j => FM j p) (c := c) (h₀ := h₀) (B := B) hc0
        (fun k => (gd_val_bd e hτ0 hτ1 hncp gr hC₅ r n hg hn i hp p.1 k k).1)
        (fun k => (gd_val_bd e hτ0 hτ1 hncp gr hC₅ r n hg hn i hp p.1 k (k + 1)).1)
        (fun k => gd_val_decay e hτ0 hτ1 hncp gr hC₅ r n hg hn i hi hp p.1 k)
        (gd_step_nonneg gr) (fun k => gd_gen_bd e hτ0 hτ1 hncp hac gr hC₅ r n hg hn i hi hp p.1 k)
        (fun j => rfl) jt hh₀k
      simp only [Finset.sum_add_distrib] at h
      have e1 : ∑ k ∈ Finset.range jt, c * clockStep gr k *
          gridDoob_val e gr C₅ r n g i k k p.1 p.2 =
          c * ∑ k ∈ Finset.range jt, clockStep gr k * gridDoob_val e gr C₅ r n g i k k p.1 p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have e2 : ∑ k ∈ Finset.range jt, c * h₀ * B * clockStep gr k =
          c * h₀ * B * ∑ k ∈ Finset.range jt, clockStep gr k := by rw [Finset.mul_sum]
      have e3 : ∑ k ∈ Finset.range jt, c * clockStep gr k * (|FM (k + 1) p| + |FM k p|) =
          c * ∑ k ∈ Finset.range jt, clockStep gr k * (|FM (k + 1) p| + |FM k p|) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    · simp only [hFG, hFV, Set.indicator_of_notMem hin, mul_zero, Finset.sum_const_zero]
      have : 0 ≤ c * h₀ * B * T := mul_nonneg (mul_nonneg (mul_nonneg hc0 hh₀) hB0) hT0
      have := abs_nonneg (FM jt p)
      linarith
  have hI := gd_int_ineq iG iV iA iM hpt
  -- back to centre averages
  have hcG : e.cInt hν gr 𝒜 (fun k y ω => gridDoob_gen e gr C₅ r n g i k y ω) jt =
      (∑ k ∈ Finset.range jt, clockStep gr k * ∫ p, FG k p ∂P) / (e.N : ℝ) ^ 2 := by
    unfold Experiment.cInt
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gd_cAvg_eq e gr (iG k)]
    ring
  have hcV : e.cInt hν gr 𝒜 (fun k y ω => gridDoob_val e gr C₅ r n g i k k y ω) jt =
      (∑ k ∈ Finset.range jt, clockStep gr k * ∫ p, FV k p ∂P) / (e.N : ℝ) ^ 2 := by
    unfold Experiment.cInt
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gd_cAvg_eq e gr (iV k)]
    ring
  have hcA : e.cAvg hν gr 𝒜 (fun y ω => gridDoob_val e gr C₅ r n g i jt jt y ω) =
      (∫ p, (𝒜 p.1).indicator (fun ω => gridDoob_val e gr C₅ r n g i jt jt p.1 ω) p.2 ∂P) /
        (e.N : ℝ) ^ 2 := by
    rw [gd_cAvg_eq e gr iA]
    ring
  have hMK : ∀ j ≤ ng, ∫ p, |FM j p| ∂P ≤ (e.N : ℝ) ^ 2 * K := fun j hj => by
    have h := hK j hj
    rw [gd_cAvg_eq e gr (by simpa only [Set.indicator_univ] using (iM j).abs)] at h
    simp only [Set.indicator_univ] at h
    rw [inv_mul_le_iff₀ hN2] at h
    exact h
  have hK0 : 0 ≤ K := by
    refine le_trans ?_ (hK 0 (Nat.zero_le _))
    unfold Experiment.cAvg
    refine mul_nonneg (inv_nonneg.2 hN2.le) (integral_nonneg fun y => integral_nonneg fun ω => ?_)
    simp only [Set.indicator_univ]
    exact abs_nonneg _
  have hMM : ∑ k ∈ Finset.range jt, clockStep gr k * ∫ p, (|FM (k + 1) p| + |FM k p|) ∂P ≤
      2 * ((e.N : ℝ) ^ 2 * K) * T := by
    have h1 : ∀ k ∈ Finset.range jt, clockStep gr k * ∫ p, (|FM (k + 1) p| + |FM k p|) ∂P ≤
        clockStep gr k * (2 * ((e.N : ℝ) ^ 2 * K)) := fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [integral_add (iM (k + 1)).abs (iM k).abs]
      have := hMK (k + 1) (by omega)
      have := hMK k (by omega)
      exact mul_le_mul_of_nonneg_left (by linarith) (gd_step_nonneg gr k)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hsteps (by positivity)
  have hPu : P.real Set.univ ≤ (e.N : ℝ) ^ 2 := by
    have h := Measure.prod_prod (μ := volume.restrict (torusBox e.N)) (ν := e.gridLaw hν gr)
      Set.univ Set.univ
    rw [Set.univ_prod_univ] at h
    rw [measureReal_def, hP, h, ENNReal.toReal_mul, ← gd_box_vol e.N]
    have hl : (e.gridLaw hν gr Set.univ).toReal ≤ 1 := by
      have hgl : e.gridLaw hν gr =
          e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
      rw [hgl, ← Set.univ_prod_univ, Measure.prod_prod,
        measure_univ (μ := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift), mul_one]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass)
    have h0 : 0 ≤ (volume.restrict (torusBox e.N)).real Set.univ := measureReal_nonneg
    calc (volume.restrict (torusBox e.N) Set.univ).toReal * (e.gridLaw hν gr Set.univ).toReal
        ≤ (volume.restrict (torusBox e.N) Set.univ).toReal * 1 :=
          mul_le_mul_of_nonneg_left hl h0
      _ = _ := by rw [mul_one]; rfl
  have hcst : c * h₀ * B * T * P.real Set.univ ≤ c * h₀ * B * T * (e.N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hPu (mul_nonneg (mul_nonneg (mul_nonneg hc0 hh₀) hB0) hT0)
  have hMj := hMK jt hjt
  have hcMM := mul_le_mul_of_nonneg_left hMM hc0
  rw [hcG, hcV, hcA]
  rw [div_le_iff₀ hN2]
  have expand : ((∫ p, (𝒜 p.1).indicator (fun ω => gridDoob_val e gr C₅ r n g i jt jt p.1 ω) p.2
      ∂P) / (e.N : ℝ) ^ 2 + c * ((∑ k ∈ Finset.range jt, clockStep gr k * ∫ p, FV k p ∂P) /
      (e.N : ℝ) ^ 2) + c * h₀ * B * T + (1 + 2 * c * T) * K) * (e.N : ℝ) ^ 2 =
      (∫ p, (𝒜 p.1).indicator (fun ω => gridDoob_val e gr C₅ r n g i jt jt p.1 ω) p.2 ∂P) +
      c * (∑ k ∈ Finset.range jt, clockStep gr k * ∫ p, FV k p ∂P) +
      c * h₀ * B * T * (e.N : ℝ) ^ 2 + (e.N : ℝ) ^ 2 * K + c * (2 * ((e.N : ℝ) ^ 2 * K) * T) := by
    have hN : (e.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne e.N)
    field_simp
    ring
  rw [expand]
  linarith

end Core

section MartEq

/-- At a sample with nonnegative strengths, the compensated process of the frozen functional is
`M_j` of `gridDoob_mart`. -/
private theorem gd_mart_eq (e : Experiment) [IsProbabilityMeasure e.shift] (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hac : e.shift ≪ volume) {ng : ℕ} (gr : GridNodes ng)
    {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) (i : Fin 3) (hi : i = 1 ∨ i = 2)
    {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (y : ℝ × ℝ) (j : ℕ) :
    e.gridMart gr (fun k ω A y' => testMartingale_avg e.N n (gKer e.N n g y) i
        (fun c => e.gridScore gr C₅ r ω k c.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
        (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω =
      gridDoob_mart e gr C₅ r n g i j y ω := by
  unfold Experiment.gridMart gridDoob_mart
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gd_gen_node e hτ0 hτ1 hncp hac gr hC₅ r n hg hn i hi hω y k]
  rfl

/-- The centre average of `|M_j|` over all samples is that of the compensated process of the
frozen functional. -/
private theorem gd_cAvg_mart (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hac : e.shift ≪ volume) {ng : ℕ}
    (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) (i : Fin 3)
    (hi : i = 1 ∨ i = 2) (j : ℕ) :
    e.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e.gridMart gr (fun k ω A y' =>
        testMartingale_avg e.N n (gKer e.N n g y) i (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω|) =
      e.cAvg hν gr (fun _ => Set.univ) (fun y ω => |gridDoob_mart e gr C₅ r n g i j y ω|) := by
  unfold Experiment.cAvg
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine integral_congr_ae ?_
  filter_upwards [gd_ae_nonneg e gr] with ω hω
  simp only [Set.indicator_univ]
  rw [gd_mart_eq e hτ0 hτ1 hncp hac gr hC₅ r n hg hn i hi hω y j]

end MartEq

/-- The grid Doob inequality for `V₀(θ(r))` and `V₁^∧(θ(r))` at the test `X'_{n,y}`
with refreshes and the decay of the scores (§42.4.3). -/
theorem grid_doob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cd : ℝ) (hCd : 0 < Cd) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T : ℝ, 0 < T → 0 < e.τ → e.τ < 1 →
    ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N Cd L g →
    ∀ C₅ : ℝ, 0 ≤ C₅ → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (r : ℝ → ℝ) (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} → ∀ (jt : ℕ), jt ≤ ng →
      let 𝒜c := fun (ω : e'.GridΩ ng) (k : ℕ) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω k)
      let Sh := fun (ω : e'.GridΩ ng) (k : ℕ) => copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (a : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k a.1
      let mart := Cm * (2 ^ n / L) * Real.sqrt ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T)
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
            (fun 𝒜' S' => scoreV0 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k)) jt ≤
        e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N n g y fun X =>
          scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) +
        C₅ * e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          scoreV0 (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt +
        (1 + 3 * C₅ * T) * mart + η ∧
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
            (fun 𝒜' S' => scoreV1and 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k)) jt ≤
        e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N n g y fun X =>
          scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) +
        2 * C₅ * e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          scoreV1and (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt +
        (1 + 6 * C₅ * T) * mart + η := by
  obtain ⟨Cm, hCm, hTM⟩ := test_martingale hχ Cd hCd
  refine ⟨Cm, hCm, ?_⟩
  intro e hχe _ hmass T hT hτ0 hτ1 n L hnL hLN g hg C₅ hC₅ η hη
  have hCT : 0 ≤ C₅ * T := mul_nonneg hC₅ hT.le
  set η' : ℝ := η / (2 * (1 + 4 * C₅ * T)) with hη'
  have hη'0 : 0 < η' := by rw [hη']; positivity
  obtain ⟨n₀, hn₀⟩ := hTM e hχe hmass T hT hτ0 hτ1 n L hnL hLN g hg η' hη'0
  refine ⟨max n₀ 1, fun ncp hncp => ?_⟩
  have hncp0 : 0 < ncp := lt_of_lt_of_le one_pos (le_of_max_le_right hncp)
  obtain ⟨hν, h₀, hh₀, hfitTM⟩ := hn₀ ncp (le_of_max_le_left hncp)
  intro e'
  have hncpR : (0 : ℝ) < ncp := by exact_mod_cast hncp0
  have hβ : 0 < copyBeta e.τ ncp := div_pos (by linarith) hncpR
  have hb0 : (copyBeta e.τ ncp).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hβ
  have hac : e'.shift ≪ volume := gd_shift_ac e.χ (shiftCut e.M / markProb e.M) hb0
  have hn : (2 : ℝ) ^ n ≤ e'.N := hnL.trans hLN
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hL0 : 0 < L := lt_of_lt_of_le hR hnL
  have hFb : 0 ≤ testMartingale_Fb e' := by unfold testMartingale_Fb; positivity
  set B : ℝ := e'.m * testMartingale_Fb e' with hB
  have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hFb
  have hX0 : 0 ≤ C₅ * B * T := mul_nonneg (mul_nonneg hC₅ hB0) hT.le
  set h₁ : ℝ := η / (2 * (2 * C₅ * B * T + 1)) with hh₁
  have hh₁0 : 0 < h₁ := by rw [hh₁]; positivity
  refine ⟨hν, min h₀ h₁, lt_min hh₀ hh₁0, ?_⟩
  intro ng gr hfit r 𝒜 h𝒜 jt hjt 𝒜c Sh th mart
  have hfit' : GridFits gr h₀ T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_left _ _), hfit.2⟩
  have hmart : 0 ≤ mart :=
    mul_nonneg (mul_nonneg hCm.le (div_nonneg hR.le hL0.le)) (Real.sqrt_nonneg _)
  have hTMg := hfitTM ng gr hfit' C₅ hC₅ r
  have hmin : 0 ≤ min h₀ h₁ := le_min hh₀.le hh₁0.le
  have hm1 : C₅ * min h₀ h₁ * B * T ≤ C₅ * h₁ * B * T := by
    have := mul_le_mul_of_nonneg_left (min_le_right h₀ h₁) hX0
    linarith [show C₅ * min h₀ h₁ * B * T = C₅ * B * T * min h₀ h₁ by ring,
      show C₅ * h₁ * B * T = C₅ * B * T * h₁ by ring]
  have hm2 : 2 * (C₅ * h₁ * B * T) ≤ η / 2 := by
    have e1 : 2 * (C₅ * h₁ * B * T) = (C₅ * B * T) * η / (2 * C₅ * B * T + 1) := by
      rw [hh₁]; field_simp
    rw [e1, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hη1 : (1 + 4 * C₅ * T) * η' = η / 2 := by
    rw [hη']; field_simp
  have hK1 : ∀ j ≤ ng, e'.cAvg hν gr (fun _ => Set.univ)
      (fun y ω => |gridDoob_mart e' gr C₅ r n g 1 j y ω|) ≤ mart + η' := fun j hj => by
    rw [← gd_cAvg_mart e' hτ0 hτ1 hncp0 hac gr hC₅ r n hg hn 1 (Or.inl rfl) j]
    exact (hTMg j hj).2.1
  have hK2 : ∀ j ≤ ng, e'.cAvg hν gr (fun _ => Set.univ)
      (fun y ω => |gridDoob_mart e' gr C₅ r n g 2 j y ω|) ≤ mart + η' := fun j hj => by
    rw [← gd_cAvg_mart e' hτ0 hτ1 hncp0 hac gr hC₅ r n hg hn 2 (Or.inr rfl) j]
    exact (hTMg j hj).2.2
  have c1 := gd_core e' hmass hτ0 hτ1 hncp0 hac gr hfit hmin hC₅ r n hg hn 1 (Or.inl rfl) h𝒜 hjt
    hK1
  have c2 := gd_core e' hmass hτ0 hτ1 hncp0 hac gr hfit hmin hC₅ r n hg hn 2 (Or.inr rfl) h𝒜 hjt
    hK2
  have h1 : (((1 : Fin 3) : ℕ) : ℝ) = 1 := by norm_num
  have h2 : (((2 : Fin 3) : ℕ) : ℝ) = 2 := by norm_num
  rw [h1] at c1
  rw [h2] at c2
  show e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_gen e' gr C₅ r n g 1 k y ω) jt ≤
      e'.cAvg hν gr 𝒜 (fun y ω => gridDoob_val e' gr C₅ r n g 1 jt jt y ω) +
      C₅ * e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_val e' gr C₅ r n g 1 k k y ω) jt +
      (1 + 3 * C₅ * T) * mart + η ∧
    e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_gen e' gr C₅ r n g 2 k y ω) jt ≤
      e'.cAvg hν gr 𝒜 (fun y ω => gridDoob_val e' gr C₅ r n g 2 jt jt y ω) +
      2 * C₅ * e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_val e' gr C₅ r n g 2 k k y ω) jt +
      (1 + 6 * C₅ * T) * mart + η
  have hη'm : 0 ≤ C₅ * T * η' := mul_nonneg hCT hη'0.le
  have hCm' : 0 ≤ C₅ * T * mart := mul_nonneg hCT hmart
  constructor
  · have e1 : 1 * C₅ * min h₀ h₁ * B * T = C₅ * min h₀ h₁ * B * T := by ring
    have e2 : (1 + 2 * (1 * C₅) * T) * (mart + η') =
        mart + 2 * (C₅ * T * mart) + (1 + 4 * C₅ * T) * η' - 2 * (C₅ * T * η') := by ring
    have e3 : (1 + 3 * C₅ * T) * mart = mart + 3 * (C₅ * T * mart) := by ring
    have e4 : 1 * C₅ * e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_val e' gr C₅ r n g 1 k k y ω) jt =
        C₅ * e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_val e' gr C₅ r n g 1 k k y ω) jt := by ring
    linarith
  · have e1 : 2 * C₅ * min h₀ h₁ * B * T = 2 * (C₅ * min h₀ h₁ * B * T) := by ring
    have e2 : (1 + 2 * (2 * C₅) * T) * (mart + η') =
        mart + 4 * (C₅ * T * mart) + (1 + 4 * C₅ * T) * η' := by ring
    have e3 : (1 + 6 * C₅ * T) * mart = mart + 6 * (C₅ * T * mart) := by ring
    linarith

/-! ### The threshold before the cell choice -/

/-- `grid_doob` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem grid_doob' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cd : ℝ) (hCd : 0 < Cd) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T : ℝ, 0 < T → 0 < e.τ → e.τ < 1 →
    ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N Cd L g →
    ∀ C₅ : ℝ, 0 ≤ C₅ → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (r : ℝ → ℝ) (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} → ∀ (jt : ℕ), jt ≤ ng →
      let 𝒜c := fun (ω : e'.GridΩ ng) (k : ℕ) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω k)
      let Sh := fun (ω : e'.GridΩ ng) (k : ℕ) => copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (a : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k a.1
      let mart := Cm * (2 ^ n / L) * Real.sqrt ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T)
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
            (fun 𝒜' S' => scoreV0 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k)) jt ≤
        e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N n g y fun X =>
          scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) +
        C₅ * e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          scoreV0 (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt +
        (1 + 3 * C₅ * T) * mart + η ∧
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          frGen (𝒜c ω k) e'.shift (copyBeta e'.τ e'.ncp)
            (fun 𝒜' S' => scoreV1and 𝒜' S' (fun a => X a.1) (th ω k)) (Sh ω k)) jt ≤
        e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N n g y fun X =>
          scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) +
        2 * C₅ * e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          scoreV1and (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt +
        (1 + 6 * C₅ * T) * mart + η := by
  obtain ⟨Cm, hCm, hTM⟩ := test_martingale' hχ Cd hCd
  refine ⟨Cm, hCm, ?_⟩
  intro e hχe _ T hT hτ0 hτ1 n L hnL hLN g hg C₅ hC₅ η hη
  have hCT : 0 ≤ C₅ * T := mul_nonneg hC₅ hT.le
  set η' : ℝ := η / (2 * (1 + 4 * C₅ * T)) with hη'
  have hη'0 : 0 < η' := by rw [hη']; positivity
  obtain ⟨n₀, hn₀⟩ := hTM e hχe T hT hτ0 hτ1 n L hnL hLN g hg η' hη'0
  refine ⟨max n₀ 1, fun cc' hmass ncp hncp => ?_⟩
  have hncp0 : 0 < ncp := lt_of_lt_of_le one_pos (le_of_max_le_right hncp)
  obtain ⟨hν, h₀, hh₀, hfitTM⟩ := hn₀ cc' hmass ncp (le_of_max_le_left hncp)
  intro e'
  have hncpR : (0 : ℝ) < ncp := by exact_mod_cast hncp0
  have hβ : 0 < copyBeta e.τ ncp := div_pos (by linarith) hncpR
  have hb0 : (copyBeta e.τ ncp).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hβ
  have hac : e'.shift ≪ volume := gd_shift_ac e.χ (shiftCut e.M / markProb e.M) hb0
  have hn : (2 : ℝ) ^ n ≤ e'.N := hnL.trans hLN
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hL0 : 0 < L := lt_of_lt_of_le hR hnL
  have hFb : 0 ≤ testMartingale_Fb e' := by unfold testMartingale_Fb; positivity
  set B : ℝ := e'.m * testMartingale_Fb e' with hB
  have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hFb
  have hX0 : 0 ≤ C₅ * B * T := mul_nonneg (mul_nonneg hC₅ hB0) hT.le
  set h₁ : ℝ := η / (2 * (2 * C₅ * B * T + 1)) with hh₁
  have hh₁0 : 0 < h₁ := by rw [hh₁]; positivity
  refine ⟨hν, min h₀ h₁, lt_min hh₀ hh₁0, ?_⟩
  intro ng gr hfit r 𝒜 h𝒜 jt hjt 𝒜c Sh th mart
  have hfit' : GridFits gr h₀ T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_left _ _), hfit.2⟩
  have hmart : 0 ≤ mart :=
    mul_nonneg (mul_nonneg hCm.le (div_nonneg hR.le hL0.le)) (Real.sqrt_nonneg _)
  have hTMg := hfitTM ng gr hfit' C₅ hC₅ r
  have hmin : 0 ≤ min h₀ h₁ := le_min hh₀.le hh₁0.le
  have hm1 : C₅ * min h₀ h₁ * B * T ≤ C₅ * h₁ * B * T := by
    have := mul_le_mul_of_nonneg_left (min_le_right h₀ h₁) hX0
    linarith [show C₅ * min h₀ h₁ * B * T = C₅ * B * T * min h₀ h₁ by ring,
      show C₅ * h₁ * B * T = C₅ * B * T * h₁ by ring]
  have hm2 : 2 * (C₅ * h₁ * B * T) ≤ η / 2 := by
    have e1 : 2 * (C₅ * h₁ * B * T) = (C₅ * B * T) * η / (2 * C₅ * B * T + 1) := by
      rw [hh₁]; field_simp
    rw [e1, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hη1 : (1 + 4 * C₅ * T) * η' = η / 2 := by
    rw [hη']; field_simp
  have hK1 : ∀ j ≤ ng, e'.cAvg hν gr (fun _ => Set.univ)
      (fun y ω => |gridDoob_mart e' gr C₅ r n g 1 j y ω|) ≤ mart + η' := fun j hj => by
    rw [← gd_cAvg_mart e' hτ0 hτ1 hncp0 hac gr hC₅ r n hg hn 1 (Or.inl rfl) j]
    exact (hTMg j hj).2.1
  have hK2 : ∀ j ≤ ng, e'.cAvg hν gr (fun _ => Set.univ)
      (fun y ω => |gridDoob_mart e' gr C₅ r n g 2 j y ω|) ≤ mart + η' := fun j hj => by
    rw [← gd_cAvg_mart e' hτ0 hτ1 hncp0 hac gr hC₅ r n hg hn 2 (Or.inr rfl) j]
    exact (hTMg j hj).2.2
  have c1 := gd_core e' hmass hτ0 hτ1 hncp0 hac gr hfit hmin hC₅ r n hg hn 1 (Or.inl rfl) h𝒜 hjt
    hK1
  have c2 := gd_core e' hmass hτ0 hτ1 hncp0 hac gr hfit hmin hC₅ r n hg hn 2 (Or.inr rfl) h𝒜 hjt
    hK2
  have h1 : (((1 : Fin 3) : ℕ) : ℝ) = 1 := by norm_num
  have h2 : (((2 : Fin 3) : ℕ) : ℝ) = 2 := by norm_num
  rw [h1] at c1
  rw [h2] at c2
  show e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_gen e' gr C₅ r n g 1 k y ω) jt ≤
      e'.cAvg hν gr 𝒜 (fun y ω => gridDoob_val e' gr C₅ r n g 1 jt jt y ω) +
      C₅ * e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_val e' gr C₅ r n g 1 k k y ω) jt +
      (1 + 3 * C₅ * T) * mart + η ∧
    e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_gen e' gr C₅ r n g 2 k y ω) jt ≤
      e'.cAvg hν gr 𝒜 (fun y ω => gridDoob_val e' gr C₅ r n g 2 jt jt y ω) +
      2 * C₅ * e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_val e' gr C₅ r n g 2 k k y ω) jt +
      (1 + 6 * C₅ * T) * mart + η
  have hη'm : 0 ≤ C₅ * T * η' := mul_nonneg hCT hη'0.le
  have hCm' : 0 ≤ C₅ * T * mart := mul_nonneg hCT hmart
  constructor
  · have e1 : 1 * C₅ * min h₀ h₁ * B * T = C₅ * min h₀ h₁ * B * T := by ring
    have e2 : (1 + 2 * (1 * C₅) * T) * (mart + η') =
        mart + 2 * (C₅ * T * mart) + (1 + 4 * C₅ * T) * η' - 2 * (C₅ * T * η') := by ring
    have e3 : (1 + 3 * C₅ * T) * mart = mart + 3 * (C₅ * T * mart) := by ring
    have e4 : 1 * C₅ * e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_val e' gr C₅ r n g 1 k k y ω) jt =
        C₅ * e'.cInt hν gr 𝒜 (fun k y ω => gridDoob_val e' gr C₅ r n g 1 k k y ω) jt := by ring
    linarith
  · have e1 : 2 * C₅ * min h₀ h₁ * B * T = 2 * (C₅ * min h₀ h₁ * B * T) := by ring
    have e2 : (1 + 2 * (2 * C₅) * T) * (mart + η') =
        mart + 4 * (C₅ * T * mart) + (1 + 4 * C₅ * T) * η' := by ring
    have e3 : (1 + 6 * C₅ * T) * mart = mart + 6 * (C₅ * T * mart) := by ring
    linarith

end Anderson2D.Variation
