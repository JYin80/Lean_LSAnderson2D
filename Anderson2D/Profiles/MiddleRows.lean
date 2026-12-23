module

public import Anderson2D.Profiles.MovingThreshold
public import Anderson2D.Variation.Triangle

/-!
# The middle rows, integrated

The extension at the end of §42.4.3: triples with a high middle row and a low outer row,
integrated on the clock grid against events, cost at most `2 Q⁻¹ s 𝔣`.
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
private theorem mr_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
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
private theorem mr_lam_cont {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := mr_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

omit [NeZero N] in
/-- `λ_R(x − y) = λ_R(y − x)`. -/
private theorem mr_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
/-- `0 ≤ λ_R ≤ 4c_R²/R²`. -/
private theorem mr_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x − y) = 1`. -/
private theorem mr_lam_int2 {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [mr_lam_symm R x]
  exact sphereLam_integral N hR x

omit [NeZero N] in
private theorem mr_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

omit [NeZero N] in
private theorem mr_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem mr_kerP (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := mr_box_finite N
  induction n with
  | zero =>
    refine ⟨(mr_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := mr_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using mr_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((mr_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (mr_box_meas N) fun y _ =>
          mul_nonneg (mr_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((mr_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mr_lam_bound hR x y).1]
              exact (mr_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (mr_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (mr_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((mr_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mr_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (mr_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (mr_lam_bound hR x y).1 (mr_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, mr_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((mr_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mr_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (mr_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (mr_lam_bound hR x r.2).1 (mr_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact mr_lam_int2 hR x

/-- `P_n` has unit mass in its first variable. -/
private theorem mr_kerP_left (n : ℕ) (z : ℝ × ℝ) : ∫ x in torusBox N, kerP N n x z = 1 := by
  have := mr_box_finite N
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    obtain ⟨hm, hb, -⟩ := mr_kerP (N := N) n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hint : Integrable (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
        (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((mr_lam_cont hR).measurable.mul
          (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      · change ‖sphereLam N (2 ^ (n + 1)) r.1 r.2 * kerP N n r.2 z‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mr_lam_bound hR r.1 r.2).1
          (hb r.2 z).1)]
        exact mul_le_mul (mr_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
          (le_trans (mr_lam_bound hR r.1 r.2).1 (mr_lam_bound hR r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

end Kernel

section Dens

variable {N : ℕ} [NeZero N]

/-- The chord coordinates are `N`-periodic in the first coordinate. -/
private theorem mr_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The chord coordinates are `N`-periodic in the second coordinate. -/
private theorem mr_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `P_n(z, ·)` is `N`-periodic in each coordinate of its second variable. -/
private theorem mr_kerP_per (n : ℕ) (z : ℝ × ℝ) (a b : ℝ) :
    kerP N n z (a + N, b) = kerP N n z (a, b) ∧ kerP N n z (a, b + N) = kerP N n z (a, b) := by
  induction n generalizing z with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [kerP, sphereLam, lamRaw, mr_chordVec_add_fst]
    · simp only [kerP, sphereLam, lamRaw, mr_chordVec_add_snd]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a + N, b) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).1]
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b + N) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).2]

/-- Reflected integral of a periodic function over one period. -/
private theorem mr_ico_flip {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, f (c - t) = ∫ t in Set.Ico 0 T, f t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_left]
  have h := hf.intervalIntegral_add_eq (c - T) 0
  rw [zero_add] at h
  rw [sub_zero, show c = (c - T) + T by ring]
  rw [show c - T + T - T = c - T by ring]
  exact h

/-- Shifted integral of a periodic function over one period. -/
private theorem mr_ico_shift {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, f (t - c) = ∫ t in Set.Ico 0 T, f t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hf.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

omit [NeZero N] in
/-- A bounded measurable function is integrable on the box. -/
private theorem mr_integrableOn_box {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : IntegrableOn f (torusBox N) := by
  have := mr_box_finite N
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

omit [NeZero N] in
/-- The integral over `[0, N)²` of `g (y − x)` for `N`-periodic `g` is `∫ g`. -/
private theorem mr_box_flip {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (y - x)) (torusBox N) :=
    mr_integrableOn_box (hm.comp (measurable_const.sub measurable_id)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := mr_integrableOn_box hm hB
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
        exact mr_ico_flip hN (fun b => g (y.1 - a, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        mr_ico_flip hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

omit [NeZero N] in
/-- The integral over `[0, N)²` of `g (x − y)` for `N`-periodic `g` is `∫ g`. -/
private theorem mr_box_shift {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (x - y)) (torusBox N) :=
    mr_integrableOn_box (hm.comp (measurable_id.sub measurable_const)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := mr_integrableOn_box hm hB
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  have p1 : ∀ a b, g (a + N, b) = g (a, b) := fun a b => by
    simpa using h1 (a, b)
  have p2 : ∀ a b, g (a, b + N) = g (a, b) := fun a b => by
    simpa using h2 (a, b)
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a - y.1, b) := by
        congr 1
        funext a
        exact mr_ico_shift hN (fun b => g (a - y.1, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        mr_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1


omit [NeZero N] in
/-- A density of the torus is bounded in absolute value. -/
private theorem mr_dens_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) :
    |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
/-- The mass of the reflected density. -/
private theorem mr_dens_flip {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = 1 := by
  rw [mr_box_flip hg.meas (mr_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

omit [NeZero N] in
/-- The mass of the shifted density. -/
private theorem mr_dens_shift {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = 1 := by
  rw [mr_box_shift hg.meas (mr_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

/-- The convolved integrand is jointly measurable. -/
private theorem mr_conv_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      g (r.1.1 - r.2) * kerP N n r.2 r.1.2 :=
  (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
    ((mr_kerP (N := N) n).1.comp (measurable_snd.prodMk measurable_fst.snd))

/-- The kernel `G_{n,y}` is a density of the torus with the same sup bound. -/
private theorem mr_gKer_density {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) : TorusDensity N C₀ L (gKer N n g y) := by
  have hfin := mr_box_finite N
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
    · exact mr_dens_flip hg y
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := mr_kerP (N := N) n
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
      exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable
    have hintz : ∀ x, IntegrableOn (fun z => g (y - z) * kerP N n z x) (torusBox N) := fun x =>
      mr_integrableOn_box ((hg.meas.comp (measurable_const.sub measurable_id)).mul
        (hkm.comp (measurable_id.prodMk measurable_const))) (B := C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4))
        fun z => by rw [abs_of_nonneg (hB z x).1]; exact (hB z x).2
    refine ⟨hmeas, fun x => setIntegral_nonneg (mr_box_meas N) fun z _ => (hB z x).1, fun x => ?_,
      fun x => ?_, ?_⟩
    · show ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
      calc ∫ z in torusBox N, g (y - z) * kerP N n z x
          ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
            refine setIntegral_mono_on (hintz x) ?_ (mr_box_meas N) fun z _ =>
              mul_le_mul_of_nonneg_right (hg.le _) (hkb z x).1
            refine Integrable.const_mul ?_ _
            exact mr_integrableOn_box (hkm.comp (measurable_id.prodMk measurable_const))
              (B := sphereC N 1 ^ 2 * 4) fun z => by
                rw [abs_of_nonneg (hkb z x).1]; exact (hkb z x).2
        _ = C₀ / L ^ 2 := by rw [integral_const_mul, mr_kerP_left, mul_one]
    · refine ⟨?_, ?_⟩
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + ((N : ℝ), 0)) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (mr_kerP_per (N := N) n z x.1 x.2).1
        have e : x + ((N : ℝ), 0) = (x.1 + N, x.2) := by ext <;> simp
        rw [e, this]
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + (0, (N : ℝ))) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (mr_kerP_per (N := N) n z x.1 x.2).2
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
      exact mr_dens_flip hg y


/-- `G_{n,y}(x)` is jointly measurable in `(y, x)`. -/
private theorem mr_gKer_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g q.1 q.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    exact ((mr_conv_meas hg n).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `G_{n,y}(x) ≥ 0` and `G_{n,y}(x) ≤ C₀ L⁻²`. -/
private theorem mr_gKer_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y x : ℝ × ℝ) : 0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 :=
  ⟨(mr_gKer_density hg n y).nonneg x, (mr_gKer_density hg n y).le x⟩

/-- `∫_y G_{n,y}(x) dy = 1`. -/
private theorem mr_gKer_marg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (x : ℝ × ℝ) : ∫ y in torusBox N, gKer N n g y x = 1 := by
  have hfin := mr_box_finite N
  cases n with
  | zero => exact mr_dens_shift hg x
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := mr_kerP (N := N) n
    change ∫ y in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
    have hint : Integrable (Function.uncurry fun y z => g (y - z) * kerP N n z x)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((mr_conv_meas hg n).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
      · change ‖g (r.1 - r.2) * kerP N n r.2 x‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg.nonneg _) (hkb r.2 x).1)]
        exact mul_le_mul (hg.le (r.1 - r.2)) (hkb r.2 x).2 (hkb r.2 x).1
          (le_trans (hg.nonneg (r.1 - r.2)) (hg.le (r.1 - r.2)))
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, mr_dens_shift hg, one_mul]
    exact mr_kerP_left n x

end Dens


section MartLayer

variable {m n : ℕ}

/-- The seed of a node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem mr_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of a step before node `j` is measurable with respect to the past of node `j`. -/
private theorem mr_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (mr_seed_meas (Nat.succ_le_of_lt h)))

/-- The event `{a ∈ A_i}` with `i ≤ j` belongs to the past of node `j`. -/
private theorem mr_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    mr_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift `y_j(a)` as a sum over the steps before node `j`. -/
private theorem mr_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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
private theorem mr_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => mr_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (mr_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (mr_coin_meas hij a (measurableSet_singleton true)).inter
    (mr_mem_rung_meas hij.le a).compl

/-- The node times are nondecreasing. -/
private theorem mr_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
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
private theorem mr_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (mr_time_mono g (Nat.le_succ k))

/-- The node times are nonnegative. -/
private theorem mr_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockTime g k := by
  have h0 : clockTime g 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact g.time_zero
  rw [← h0]; exact mr_time_mono g (Nat.zero_le k)

/-- The steps telescope: `Σ_{k ∈ [a, b)} h_k = s_b − s_a`. -/
private theorem mr_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, clockStep g k = clockTime g b - clockTime g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, clockStep]; ring


end MartLayer

section Unitary

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The rows of a unitary matrix are orthonormal. -/
private theorem mr_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    ∑ l, S a l * conj (S c l) = if a = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) a) c
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `Σ_c |S_ac|² = 1`. -/
private theorem mr_row_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    ∑ c, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (mr_row hS a a)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]


end Unitary

section PhysState

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- `t_x ≥ τ`. -/
private theorem mr_copyT_ge {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (Site N × Fin ncp))
    (x : Site N) : τ ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- The state is unitary and symmetric when the argument is invertible and `σ ≥ 0`. -/
private theorem mr_state_unitary {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {y : Site N × Fin ncp → ℝ} {E : ℝ}
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState H σ τ A y E)ᵀ = physCopyState H σ τ A y E := by
  have hH' : (physHam H σ A y)ᵀ = physHam H σ A y := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (hτ0.le.trans (mr_copyT_ge hτ1 A x))
  exact ⟨scatMatrix_mem_unitaryGroup hH' ha E hinv, scatMatrix_transpose hH' _ E 0⟩


end PhysState

section Sph

/-- `x ↦ f_{R,x}(i)` is continuous. -/
private theorem mr_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := mr_chordVec_cont N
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



/-- The state is unitary and symmetric with an invertible argument, or is `1`. -/
private theorem mr_state_cases {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det ∧
      physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ) ∨
      physCopyState H σ τ A y E = 1 := by
  by_cases hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det
  · exact Or.inl ⟨hinv, (mr_state_unitary hH hσ hτ0 hτ1 hinv).1⟩
  · refine Or.inr ?_
    rw [physCopyState, scatMatrix, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hinv]
    simp

end Dich


section Avg

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- Two points of the sphere data are at squared distance at most `64`. -/
private theorem mr_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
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

section Laws

open ProbabilityTheory Anderson2D.Boundary Anderson2D.Clock

/-- The bump law of any width is a finite measure. -/
private theorem mr_bumpLaw_fin (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := by
    by_cases hw : w = 0
    · simp only [hw, div_zero]; exact integrable_zero _ _ _
    · exact (hi.comp_div hw).div_const w
  exact isFiniteMeasure_withDensity_ofReal hi'.2

/-- The cell law of Lemma 24 is a finite measure. -/
private theorem mr_cell_fin (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) :
    IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have hb : ∀ w, IsFiniteMeasure (bumpLaw w) := mr_bumpLaw_fin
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
private theorem mr_law_marks (e : Experiment) :
    ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := by
  have := mr_cell_fin e.χ e.M e.D₁ e.D₂ e.Db e.cc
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
      cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))), ∀ c, (q c).1.1 = true → (q c).2.1 = 1 := by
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
private theorem mr_arg_cont (e : Experiment) (A : Finset (Fin e.m)) {X : Type*}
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
private theorem mr_state_meas (e : Experiment) (A : Finset (Fin e.m)) (i k : Site e.N)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → e.Sample} {g : X → Fin e.m → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Measurable fun p : X => e.state (f p) A (g p) i k := by
  have hM := mr_arg_cont e A hf hg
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
private theorem mr_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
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
    (mr_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (mr_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

/-- The functions of the entries used for the scores are measurable. -/
private theorem mr_entry_meas {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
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


section WY

/-- The torus Hamiltonian is symmetric. -/
private theorem mr_torusHam_symm (N : ℕ) [NeZero N] (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  have h := physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)
  simpa [physHam] using h


end WY

section Energy2

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- `‖X_i − X_k‖² = r_{ik}²` for the chord data of the sites. -/
private theorem mr_siteVec_sq (N : ℕ) [NeZero N] (i k : Site N) :
    ‖siteVec N i - siteVec N k‖ ^ 2 = chordSq N i k := by
  simp only [siteVec, chordVec, siteEmb, chordSq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The squared distance of two sphere data is integrable over the torus box. -/
private theorem mr_sphere_int {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (i j : Site N) :
    Integrable (fun x => ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2)
      (volume.restrict (torusBox N)) := by
  haveI := mr_box_finite N
  refine Integrable.of_bound (C := 64) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (((mr_sphereTest_cont N R i).sub (mr_sphereTest_cont N R j)).norm.pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact mr_sphere_dist hR hRN x i j


end Energy2

section EnergyNode

/-- The unitary state at a sample with nonnegative strengths, for `τ ≤ 1`. -/
private theorem mr_state_unit' (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    e.state w A y' ∈ unitaryGroup (Site e.N) ℂ := by
  rcases mr_state_cases (mr_torusHam_symm e.N w.1) hσ hτ0 hτ1 (E := e.cc.E)
    (e.closed A) (y' ∘ e.lab) with ⟨-, h⟩ | h
  · exact h
  · show physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (y' ∘ e.lab) e.cc.E ∈ _
    rw [h]; exact one_mem _

/-- At a sample with nonnegative strengths, `0 ≤ d ≤ Σ_{ij} r_ij²`. -/
private theorem mr_trans_bd (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ transEnergy (e.state w A y) ∧
      transEnergy (e.state w A y) ≤ ∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j := by
  have hU := mr_state_unit' e hσ hτ0 hτ1 A y
  have hc : ∀ i j : Site e.N, 0 ≤ chordSq e.N i j := fun i j => by
    rw [← mr_siteVec_sq]; exact sq_nonneg _
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (hc i j), ?_⟩
  unfold transEnergy
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have : chordSq e.N i i = 0 := by rw [← mr_siteVec_sq]; simp
    rw [this]; simp
  · have h1 : ‖(e.state w A y - 1) i j‖ ^ 2 ≤ 1 := by
      have : ‖(e.state w A y - 1) i j‖ = ‖e.state w A y i j‖ := by
        simp [Matrix.sub_apply, Matrix.one_apply_ne hij]
      rw [this]
      calc ‖e.state w A y i j‖ ^ 2 ≤ ∑ c, ‖e.state w A y i c‖ ^ 2 :=
            Finset.single_le_sum (f := fun c => ‖e.state w A y i c‖ ^ 2)
              (fun c _ => sq_nonneg _) (Finset.mem_univ j)
        _ = 1 := mr_row_norm hU i
    nlinarith [hc i j]

/-- `d(S(A, y))` is measurable in the sample and the shifts. -/
private theorem mr_trans_meas (e : Experiment) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) :=
  (mr_entry_meas (fun i k => mr_state_meas e A i k continuous_fst continuous_snd)).2.2

/-- `|∫ G dν^A|` mixed over the closed sets at a time `s ≥ 0` is at most a bound of `G`. -/
private theorem mr_mix_le {m : ℕ} (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Gb : ℝ} (hGb : ∀ A y, |G A y| ≤ Gb) {s : ℝ}
    (hs : 0 ≤ s) : |clockMix ν G s| ≤ Gb := by
  have hw0 : ∀ A, 0 ≤ clockWeight m s A := fun A => by
    unfold clockWeight
    have : 0 ≤ 1 - Real.exp (-s) := by
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
    positivity
  have hw1 : ∑ A, clockWeight m s A = 1 := by
    unfold clockWeight
    rw [Fin.sum_pow_mul_eq_add_pow]; simp
  unfold clockMix
  calc |∑ A, clockWeight m s A * ∫ y, G A y ∂(stateLaw ν A)|
      ≤ ∑ A, clockWeight m s A * Gb := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw0 A)]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 A)
        have := norm_integral_le_of_norm_le_const (μ := stateLaw ν A) (f := G A) (C := Gb)
          (Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hGb A y))
        rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
        exact this
    _ = Gb := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The mixed expectation of a nonnegative state function is nonnegative at times `s ≥ 0`. -/
private theorem mr_mix_nonneg {m : ℕ} (ν : Fin m → Measure ℝ)
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} (hG : ∀ A y, 0 ≤ G A y) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ clockMix ν G s := by
  unfold clockMix clockWeight
  have : 0 ≤ 1 - Real.exp (-s) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
  exact Finset.sum_nonneg fun A _ => mul_nonneg (by positivity)
    (integral_nonneg fun y => hG A y)

/-- The expected energy at node `k` of the grid: `∫ E_clock d(s_k) d law = V f̄(s_k)`. -/
private theorem mr_energy_node (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {n : ℕ} (g : GridNodes n)
    (k : ℕ) :
    Integrable (fun ω : e.GridΩ n => transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
      (e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) ∧
    Integrable (fun w => ∫ ω, transEnergy (e.state w (clockRung ω k) (clockY ω k))
      ∂(clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) e.law ∧
    ∫ w, (∫ ω, transEnergy (e.state w (clockRung ω k) (clockY ω k))
      ∂(clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) ∂e.law =
      (e.N : ℝ) ^ 2 * e.energy (clockTime g k) := by
  have hmeas : Measurable fun ω : e.GridΩ n =>
      transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) :=
    mr_grid_meas e (G := fun w A y => transEnergy (e.state w A y)) (mr_trans_meas e) k
  have h1 : ∀ᵐ w ∂e.law, ∀ ω' : ClockSpace (Fin 1) n e.m,
      ‖transEnergy (e.state w (clockRung ω' k) (clockY ω' k))‖ ≤
        (∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j) := by
    filter_upwards [hlaw] with w hw ω'
    have := mr_trans_bd e hw hτ0 hτ1 (clockRung ω' k) (clockY ω' k)
    rw [Real.norm_of_nonneg this.1]; exact this.2
  have hae : ∀ᵐ ω ∂(e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)),
      ‖transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k))‖ ≤
        (∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := e.law)
      (ν := clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)).ae h1] with ω hω
    exact hω ω.2
  have hint : Integrable (fun ω : e.GridΩ n =>
      transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
      (e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) :=
    ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded hae⟩
  refine ⟨hint, hint.integral_prod_left, ?_⟩
  have hw : ∀ᵐ w ∂e.law, ∫ ω, transEnergy (e.state w (clockRung ω k) (clockY ω k))
      ∂(clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift) =
      clockMix (fun _ => e.shift) (fun A y => transEnergy (e.state w A y)) (clockTime g k) := by
    filter_upwards [hlaw] with w hw
    refine clockMix_node (ι := Fin 1) g (fun _ => e.shift)
      (G := fun A y => transEnergy (e.state w A y)) (Gb := (∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j))
      (fun A => ?_) (fun A y => ?_) k
    · exact (mr_entry_meas (fun i k => mr_state_meas e A i k (f := fun _ => w) (g := id)
        continuous_const continuous_id)).2.2
    · have := mr_trans_bd e hw hτ0 hτ1 A y
      rw [abs_of_nonneg this.1]; exact this.2
  rw [integral_congr_ae hw]
  unfold Experiment.energy Experiment.mean
  have hN : ((e.N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne e.N))
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- `𝔣 ≥ 0` and `f̄(s) ≤ 𝔣` on `[0, T]` (§42.3.1). -/
private theorem mr_fsup (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ e.fsup T ∧ ∀ s ∈ Set.Icc 0 T, e.energy s ≤ e.fsup T := by
  set B := (∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j) with hB
  have hb : ∀ s, 0 ≤ s → 0 ≤ e.energy s ∧
      e.energy s ≤ ((e.N : ℝ) ^ 2)⁻¹ * (B * e.law.real Set.univ) := by
    intro s hs
    unfold Experiment.energy Experiment.mean
    have hae : ∀ᵐ w ∂e.law,
        0 ≤ clockMix (fun _ => e.shift) (fun A y => transEnergy (e.state w A y)) s ∧
        ‖clockMix (fun _ => e.shift) (fun A y => transEnergy (e.state w A y)) s‖ ≤ B := by
      filter_upwards [hlaw] with w hw
      refine ⟨mr_mix_nonneg _ (fun A y => (mr_trans_bd e hw hτ0 hτ1 A y).1) hs, ?_⟩
      rw [Real.norm_eq_abs]
      refine mr_mix_le _ (fun A y => ?_) hs
      have := mr_trans_bd e hw hτ0 hτ1 A y
      rw [abs_of_nonneg this.1]; exact this.2
    have hN : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
    refine ⟨mul_nonneg hN (integral_nonneg_of_ae (hae.mono fun w h => h.1)), ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hN
    have := norm_integral_le_of_norm_le_const (hae.mono fun w h => h.2)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hbdd : BddAbove (e.energy '' Set.Icc 0 T) :=
    ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact (hb s hs.1).2⟩
  have hle : ∀ s ∈ Set.Icc 0 T, e.energy s ≤ e.fsup T := fun s hs =>
    le_csSup hbdd ⟨s, hs, rfl⟩
  exact ⟨(hb 0 le_rfl).1.trans (hle 0 ⟨le_rfl, hT⟩), hle⟩


end EnergyNode

section SiteLevel

variable {N : ℕ} [NeZero N]

/-- `W_ik ≥ 0`. -/
private theorem mr_W_nonneg (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) : 0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- `α_i ≥ 0`. -/
private theorem mr_alpha_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => mr_W_nonneg S i k

/-- The row energy of nonnegative weights is nonnegative. -/
private theorem mr_rowEn_nonneg {W : Site N → Site N → ℝ} (hW : ∀ i k, 0 ≤ W i k)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (X : Site N → F) (i : Site N) :
    0 ≤ rowEn W X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

/-- `α_i ≤ 4` for a unitary matrix. -/
private theorem mr_alpha_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) : scatAlpha S i ≤ 4 := by
  rw [scatAlpha_eq hS i]
  have h0 : ‖S i i‖ ^ 2 ≤ 1 := by
    have := Finset.single_le_sum (f := fun c => ‖S i c‖ ^ 2) (fun c _ => sq_nonneg _)
      (Finset.mem_univ i)
    simpa [mr_row_norm hS i] using this
  have h1 : ‖S i i‖ ≤ 1 := by nlinarith [norm_nonneg (S i i)]
  have h2 : ‖(S - 1) i i‖ ≤ 2 := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    calc ‖S i i - 1‖ ≤ ‖S i i‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have h3 := Complex.abs_re_le_norm ((S - 1) i i)
  have h4 := neg_abs_le ((S - 1) i i).re
  linarith

/-- The row energy of the sphere data integrates to at most the row energy of the sites. -/
private theorem mr_rowEn_sphere {R : ℝ} (hR1 : 1 ≤ R) (hRN : R ≤ N) {W : Site N → Site N → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) (i : Site N) :
    Integrable (fun x => rowEn W (sphereTest N R x) i) (volume.restrict (torusBox N)) ∧
      ∫ x in torusBox N, rowEn W (sphereTest N R x) i ≤ rowEn W (siteVec N) i := by
  obtain ⟨Cp, -, hpair⟩ := sphere_pair
  have hR : (0 : ℝ) < R := by linarith
  have hint : ∀ k : Site N, Integrable
      (fun x => W i k * ‖sphereTest N R x i - sphereTest N R x k‖ ^ 2)
      (volume.restrict (torusBox N)) := fun k => (mr_sphere_int hR hRN i k).const_mul _
  refine ⟨integrable_finsetSum _ fun k _ => hint k, ?_⟩
  unfold rowEn
  rw [integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hW i k)
  exact (hpair N R hR1 hRN i k).1.trans (min_le_left _ _)

/-- The transmission energy is the sum of the row energies of the site data. -/
private theorem mr_trans_eq (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ i, rowEn (scatW S) (siteVec N) i := by
  rw [transEnergy_eq_sum_siteEnergy]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold siteEnergy rowEn
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mr_siteVec_sq]

end SiteLevel

section Point

/-- `d_i(X) = e_i α_i` at the site data `X = (X_i)`. -/
private theorem mr_rowEn_phys (e : Experiment) (S : Matrix (Site e.N) (Site e.N) ℂ)
    (i : Site e.N) : rowEn (scatW S) (siteVec e.N) i = e.physE S i * scatAlpha S i := by
  unfold Experiment.physE
  by_cases h : scatAlpha S i = 0
  · have hz : ∀ k, scatW S i k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mr_W_nonneg S i k)).1 h k (Finset.mem_univ k)
    unfold rowEn
    simp [hz, h]
  · rw [div_mul_cancel₀ _ h]

/-- The middle rows at the sphere data of a symmetric unitary state: nonnegative and bounded
uniformly in the centre, integrable, and the integral over the centres is at most `2 Q⁻¹ d(S)`. -/
private theorem mr_point (e : Experiment) {S : Matrix (Site e.N) (Site e.N) ℂ}
    (hS : S ∈ unitaryGroup (Site e.N) ℂ) (hsym : Sᵀ = S) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N)
    {ρ₀ Q : ℝ} (hρ₀ : 0 ≤ ρ₀) (hQ : 0 < Q) (J Lo : Finset (Site e.N))
    (hJ : ∀ j ∈ J, Q * ρ₀ ≤ e.physE S j) (hLo : ∀ i ∈ Lo, e.physE S i < ρ₀) :
    (∀ x, 0 ≤ ∑ j ∈ J, ∑ i ∈ Lo, (scatW S j i + scatW S i j) / scatAlpha S i *
        rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i ∧
      ∑ j ∈ J, ∑ i ∈ Lo, (scatW S j i + scatW S i j) / scatAlpha S i *
        rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i ≤ 512 * Fintype.card (Site e.N)) ∧
    Integrable (fun x => ∑ j ∈ J, ∑ i ∈ Lo, (scatW S j i + scatW S i j) / scatAlpha S i *
        rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i) (volume.restrict (torusBox e.N)) ∧
    ∫ x in torusBox e.N, ∑ j ∈ J, ∑ i ∈ Lo, (scatW S j i + scatW S i j) / scatAlpha S i *
        rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i ≤ 2 / Q * transEnergy S := by
  haveI := mr_box_finite e.N
  have hR1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hW := mr_W_nonneg S
  have hc : ∀ j i, 0 ≤ (scatW S j i + scatW S i j) / scatAlpha S i := fun j i =>
    div_nonneg (add_nonneg (hW j i) (hW i j)) (mr_alpha_nonneg S i)
  have hDI := fun i => mr_rowEn_sphere hR1 hm hW i
  refine ⟨fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hc j i) (mr_rowEn_nonneg hW _ i)
  · have hD : ∀ k ∈ Lo, rowEn (scatW S) (sphereTest e.N (2 ^ m) x) k ≤ 64 * scatAlpha S k := by
      intro k _
      unfold rowEn scatAlpha
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (mr_sphere_dist (by linarith) hm x k l) (hW k l)
    have h1 := movingThreshold_middle_rows (S := S) hsym (ρ := 64) (by norm_num)
      (fun i => rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i) J Lo hD
    refine h1.trans ?_
    have h2 : ∑ j ∈ J, scatAlpha S j ≤ ∑ j ∈ (Finset.univ : Finset (Site e.N)), (4 : ℝ) :=
      (Finset.sum_le_sum fun j _ => mr_alpha_le hS j).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun _ _ _ => by norm_num)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    nlinarith
  · exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      (hDI i).1.const_mul _
  · rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (hDI i).1.const_mul _]
    have hin : ∀ j ∈ J, ∫ x in torusBox e.N, ∑ i ∈ Lo, (scatW S j i + scatW S i j) /
        scatAlpha S i * rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i =
        ∑ i ∈ Lo, (scatW S j i + scatW S i j) / scatAlpha S i *
          ∫ x in torusBox e.N, rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i := by
      intro j _
      rw [integral_finsetSum _ fun i _ => (hDI i).1.const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [Finset.sum_congr rfl hin]
    have hD : ∀ k ∈ Lo, (fun i => ∫ x in torusBox e.N,
        rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i) k ≤ ρ₀ * scatAlpha S k := by
      intro k hk
      refine ((hDI k).2.trans (le_of_eq (mr_rowEn_phys e S k))).trans ?_
      exact mul_le_mul_of_nonneg_right (hLo k hk).le (mr_alpha_nonneg S k)
    have h1 := movingThreshold_middle_rows (S := S) hsym hρ₀
      (fun i => ∫ x in torusBox e.N, rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i) J Lo hD
    refine h1.trans ?_
    have h3 : ∀ j ∈ J, ρ₀ * scatAlpha S j ≤ rowEn (scatW S) (siteVec e.N) j / Q := by
      intro j hj
      rw [mr_rowEn_phys e S j]
      have : ρ₀ ≤ e.physE S j / Q := (le_div_iff₀ hQ).2 (by linarith [hJ j hj])
      calc ρ₀ * scatAlpha S j ≤ e.physE S j / Q * scatAlpha S j :=
            mul_le_mul_of_nonneg_right this (mr_alpha_nonneg S j)
        _ = e.physE S j * scatAlpha S j / Q := by ring
    calc 2 * ρ₀ * ∑ j ∈ J, scatAlpha S j = 2 * ∑ j ∈ J, ρ₀ * scatAlpha S j := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * ∑ j ∈ J, rowEn (scatW S) (siteVec e.N) j / Q :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3) (by norm_num)
      _ ≤ 2 * ∑ j, rowEn (scatW S) (siteVec e.N) j / Q := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ =>
            div_nonneg (mr_rowEn_nonneg hW _ j) hQ.le
      _ = 2 / Q * transEnergy S := by
          rw [mr_trans_eq, ← Finset.sum_div]
          ring

end Point

section NodeFacts

/-- The aggregate matrix at a sample with nonnegative strengths is unitary and symmetric. -/
private theorem mr_state_ok (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    e.state w A y' ∈ unitaryGroup (Site e.N) ℂ ∧ (e.state w A y')ᵀ = e.state w A y' := by
  rcases mr_state_cases (mr_torusHam_symm e.N w.1) hσ hτ0 hτ1 (E := e.cc.E)
    (e.closed A) (y' ∘ e.lab) with ⟨hinv, -⟩ | h
  · exact mr_state_unitary (mr_torusHam_symm e.N w.1) hσ hτ0 hτ1 hinv
  · have h' : e.state w A y' = 1 := h
    rw [h']
    exact ⟨one_mem _, Matrix.transpose_one⟩

/-- The entries of the aggregate matrix at node `k` are measurable on the grid space. -/
private theorem mr_nodeS_meas (e : Experiment) {ng : ℕ} (k : ℕ) (i l : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.nodeS ω k i l :=
  mr_grid_meas e (G := fun w A y' => e.state w A y' i l)
    (fun A => mr_state_meas e A i l continuous_fst continuous_snd) k

/-- The middle rows at the sphere data are jointly measurable in the state and the centre. -/
private theorem mr_phi_meas {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) [NeZero N]
    {S : Ω → Matrix (Site N) (Site N) ℂ} (hS : ∀ i l, Measurable fun p => S p i l)
    (E : Ω → Site N → ℝ) (hE : ∀ i, Measurable fun p => E p i) (t₁ t₂ R : ℝ) :
    Measurable fun q : Ω × (ℝ × ℝ) =>
      ∑ j ∈ Finset.univ.filter (fun j => t₁ ≤ E q.1 j),
        ∑ i ∈ (Finset.univ.filter fun i => t₂ ≤ E q.1 i)ᶜ,
          (scatW (S q.1) j i + scatW (S q.1) i j) / scatAlpha (S q.1) i *
            rowEn (scatW (S q.1)) (sphereTest N R q.2) i := by
  have hW : ∀ i l, Measurable fun p => scatW (S p) i l := fun i l => by
    simp only [scatW, Matrix.sub_apply]
    exact ((hS i l).sub measurable_const).norm.pow_const 2
  have hα : ∀ i, Measurable fun p => scatAlpha (S p) i := fun i =>
    Finset.measurable_sum _ fun l _ => hW i l
  have hRow : ∀ i, Measurable fun q : Ω × (ℝ × ℝ) =>
      rowEn (scatW (S q.1)) (sphereTest N R q.2) i := fun i =>
    Finset.measurable_sum _ fun l _ => ((hW i l).comp measurable_fst).mul
      ((((mr_sphereTest_cont N R i).sub (mr_sphereTest_cont N R l)).norm.pow 2).measurable.comp
        measurable_snd)
  have hterm : ∀ j i, Measurable fun q : Ω × (ℝ × ℝ) =>
      (scatW (S q.1) j i + scatW (S q.1) i j) / scatAlpha (S q.1) i *
        rowEn (scatW (S q.1)) (sphereTest N R q.2) i := fun j i =>
    ((((hW j i).comp measurable_fst).add ((hW i j).comp measurable_fst)).div
      ((hα i).comp measurable_fst)).mul (hRow i)
  have e1 : ∀ q : Ω × (ℝ × ℝ),
      (∑ j ∈ Finset.univ.filter (fun j => t₁ ≤ E q.1 j),
        ∑ i ∈ (Finset.univ.filter fun i => t₂ ≤ E q.1 i)ᶜ,
          (scatW (S q.1) j i + scatW (S q.1) i j) / scatAlpha (S q.1) i *
            rowEn (scatW (S q.1)) (sphereTest N R q.2) i) =
      ∑ j, if t₁ ≤ E q.1 j then ∑ i, if ¬ t₂ ≤ E q.1 i then
        (scatW (S q.1) j i + scatW (S q.1) i j) / scatAlpha (S q.1) i *
          rowEn (scatW (S q.1)) (sphereTest N R q.2) i else 0 else 0 := by
    intro q
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Finset.compl_filter, Finset.sum_filter]
    · rfl
  simp only [e1]
  exact Finset.measurable_sum _ fun j _ => Measurable.ite
    (measurableSet_le measurable_const ((hE j).comp measurable_fst))
    (Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_le measurable_const ((hE i).comp measurable_fst)).compl (hterm j i)
      measurable_const) measurable_const

end NodeFacts

section Marginal

variable {N : ℕ} [NeZero N]

/-- The centre integral of the kernel average of a bounded function is its integral over the
sphere centres: `∫_y ∫_x G_{n,y}(x) φ(x) dx dy = ∫_x φ(x) dx`. -/
private theorem mr_marg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    {φ : ℝ × ℝ → ℝ} (hφm : Measurable φ) {B : ℝ} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ B) :
    ∫ y in torusBox N, ∫ x in torusBox N, gKer N n g y x * φ x = ∫ x in torusBox N, φ x := by
  haveI := mr_box_finite N
  have hfm : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g q.1 q.2 * φ q.2 :=
    (mr_gKer_meas hg n).mul (hφm.comp measurable_snd)
  have hint : Integrable (Function.uncurry fun y x : ℝ × ℝ => gKer N n g y x * φ x)
      ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
    refine Integrable.of_bound (C := C₀ / L ^ 2 * B) hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    have h1 := mr_gKer_bound hg n q.1 q.2
    have h2 := hφ q.2
    show ‖gKer N n g q.1 q.2 * φ q.2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
    exact mul_le_mul h1.2 h2.2 h2.1 (le_trans h1.1 h1.2)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∫ y in torusBox N, gKer N n g y x * φ x = φ x
  rw [integral_mul_const, mr_gKer_marg hg n x, one_mul]

end Marginal

section Node

/-- The centre average at node `k` of the middle rows: at most `2 Q⁻¹ f̄(s_k)`. -/
private theorem mr_node (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) {Cd L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N Cd L g) {ng : ℕ} (gr : GridNodes ng)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (k : ℕ) {ρ₀ Q : ℝ} (hρ₀ : 0 ≤ ρ₀) (hQ : 0 < Q) :
    e.cAvg hν gr 𝒜 (fun y ω => testAt e.N m g y fun X =>
        ∑ j ∈ Finset.univ.filter (fun j => Q * ρ₀ ≤ e.physE (e.nodeS ω k) j),
          ∑ i ∈ (Finset.univ.filter fun i => ρ₀ ≤ e.physE (e.nodeS ω k) i)ᶜ,
            (scatW (e.nodeS ω k) j i + scatW (e.nodeS ω k) i j) / scatAlpha (e.nodeS ω k) i *
              rowEn (scatW (e.nodeS ω k)) X i) ≤
      2 / Q * e.energy (clockTime gr k) := by
  haveI := mr_box_finite e.N
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (e.GridΩ ng), μ = e.gridLaw hν gr := ⟨_, rfl⟩
  have hμfin : IsFiniteMeasure μ := by
    haveI : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
    rw [hμ]
    unfold Experiment.gridLaw
    infer_instance
  have hμσ : SigmaFinite μ := inferInstance
  have hμs : SFinite μ := inferInstance
  have hgl : μ = e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := by
    rw [hμ]; rfl
  set B₀ : ℝ := 512 * Fintype.card (Site e.N) with hB₀
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : e.GridΩ ng → (Site e.N → EuclideanSpace ℝ (Fin 5)) → ℝ, Φ = fun ω X =>
    ∑ j ∈ Finset.univ.filter (fun j => Q * ρ₀ ≤ e.physE (e.nodeS ω k) j),
      ∑ i ∈ (Finset.univ.filter fun i => ρ₀ ≤ e.physE (e.nodeS ω k) i)ᶜ,
        (scatW (e.nodeS ω k) j i + scatW (e.nodeS ω k) i j) / scatAlpha (e.nodeS ω k) i *
          rowEn (scatW (e.nodeS ω k)) X i := ⟨_, rfl⟩
  have hgoal : (fun y ω => testAt e.N m g y fun X =>
      ∑ j ∈ Finset.univ.filter (fun j => Q * ρ₀ ≤ e.physE (e.nodeS ω k) j),
        ∑ i ∈ (Finset.univ.filter fun i => ρ₀ ≤ e.physE (e.nodeS ω k) i)ᶜ,
          (scatW (e.nodeS ω k) j i + scatW (e.nodeS ω k) i j) / scatAlpha (e.nodeS ω k) i *
            rowEn (scatW (e.nodeS ω k)) X i) =
      fun (y : ℝ × ℝ) (ω : e.GridΩ ng) => testAt e.N m g y (Φ ω) := by
    rw [hΦ]
  rw [hgoal]
  set H : ℝ × ℝ → e.GridΩ ng → ℝ := fun y ω => testAt e.N m g y (Φ ω) with hH
  -- the good samples
  have hgood : ∀ᵐ ω ∂μ, ∀ x, 0 ≤ ω.1.2 x := by
    rw [hgl]
    exact (Measure.quasiMeasurePreserving_fst (μ := e.law)
      (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)).ae hlaw
  -- pointwise facts at a good sample
  have hpt : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) →
      (∀ x, 0 ≤ Φ ω (sphereTest e.N (2 ^ m) x) ∧ Φ ω (sphereTest e.N (2 ^ m) x) ≤ B₀) ∧
      Integrable (fun x => Φ ω (sphereTest e.N (2 ^ m) x)) (volume.restrict (torusBox e.N)) ∧
      ∫ x in torusBox e.N, Φ ω (sphereTest e.N (2 ^ m) x) ≤
        2 / Q * transEnergy (e.nodeS ω k) := by
    intro ω hω
    obtain ⟨hU, hsym⟩ := mr_state_ok e hω hτ0 hτ1.le (clockRung ω.2 k) (clockY ω.2 k)
    rw [hΦ]
    refine mr_point e (S := e.nodeS ω k) hU hsym hm hρ₀ hQ
      (Finset.univ.filter (fun j => Q * ρ₀ ≤ e.physE (e.nodeS ω k) j))
      ((Finset.univ.filter fun i => ρ₀ ≤ e.physE (e.nodeS ω k) i)ᶜ)
      (fun j hj => (Finset.mem_filter.1 hj).2) (fun i hi => ?_)
    have := Finset.mem_compl.1 hi
    simpa [Finset.mem_filter] using this
  -- the kernel
  have hKd := fun y => mr_gKer_density hg m y
  have hKi : ∀ y, Integrable (fun x => gKer e.N m g y x) (volume.restrict (torusBox e.N)) :=
    fun y => mr_integrableOn_box (hKd y).meas (B := Cd / L ^ 2) fun x => by
      rw [abs_of_nonneg ((hKd y).nonneg x)]; exact (hKd y).le x
  -- measurability
  have hSm : ∀ i l, Measurable fun ω : e.GridΩ ng => e.nodeS ω k i l :=
    fun i l => mr_nodeS_meas e k i l
  have hEm : ∀ i, Measurable fun ω : e.GridΩ ng => e.physE (e.nodeS ω k) i := fun i => by
    unfold Experiment.physE
    exact ((mr_entry_meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) hSm).2.1 i).div
      ((mr_entry_meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) hSm).1 i)
  have hΦm := mr_phi_meas e.N hSm (fun ω i => e.physE (e.nodeS ω k) i) hEm (Q * ρ₀) ρ₀
    (2 ^ m : ℝ)
  have hΦm' : Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ q.1 (sphereTest e.N (2 ^ m) q.2) := by
    rw [hΦ]; exact hΦm
  have hK : Measurable fun q : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) => gKer e.N m g q.1.1 q.2 :=
    (mr_gKer_meas hg m).comp (measurable_fst.fst.prodMk measurable_snd)
  have hΦ'' : Measurable fun q : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) =>
      Φ q.1.2 (sphereTest e.N (2 ^ m) q.2) :=
    hΦm'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hFm : Measurable fun q : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) =>
      gKer e.N m g q.1.1 q.2 * Φ q.1.2 (sphereTest e.N (2 ^ m) q.2) := hK.mul hΦ''
  have hHm : Measurable fun q : (ℝ × ℝ) × e.GridΩ ng => H q.1 q.2 :=
    (hFm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox e.N))).measurable
  -- bounds of `H` at good samples
  have hHb : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ y, 0 ≤ H y ω ∧ H y ω ≤ B₀ := by
    intro ω hω y
    obtain ⟨hb, hi, -⟩ := hpt ω hω
    refine ⟨integral_nonneg fun x => mul_nonneg ((hKd y).nonneg x) (hb x).1, ?_⟩
    calc H y ω = ∫ x in torusBox e.N, gKer e.N m g y x * Φ ω (sphereTest e.N (2 ^ m) x) := rfl
      _ ≤ ∫ x in torusBox e.N, gKer e.N m g y x * B₀ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
            mul_nonneg ((hKd y).nonneg x) (hb x).1) ((hKi y).mul_const _)
            (Filter.Eventually.of_forall fun x => ?_)
          exact mul_le_mul_of_nonneg_left (hb x).2 ((hKd y).nonneg x)
      _ = B₀ := by rw [integral_mul_const, (hKd y).mass, one_mul]
  -- `H` is integrable on the product of the box and the grid law
  have hint : Integrable (Function.uncurry H)
      ((volume.restrict (torusBox e.N)).prod μ) := by
    refine Integrable.of_bound (C := B₀) hHm.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
      (ν := μ)).ae hgood] with q hq
    show ‖H q.1 q.2‖ ≤ B₀
    have := hHb q.2 hq q.1
    rw [Real.norm_of_nonneg this.1]
    exact this.2
  have hHi : ∀ y, Integrable (H y) μ := fun y => by
    refine Integrable.of_bound (C := B₀) (hHm.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards [hgood] with ω hω
    have := hHb ω hω y
    rw [Real.norm_of_nonneg this.1]
    exact this.2
  -- the energy at the node
  have hnode := mr_energy_node e hlaw hτ0 hτ1.le gr k
  have hTi : Integrable (fun ω : e.GridΩ ng => transEnergy (e.nodeS ω k)) μ := by
    rw [hgl]; exact hnode.1
  have hTint : ∫ ω, transEnergy (e.nodeS ω k) ∂μ = (e.N : ℝ) ^ 2 * e.energy (clockTime gr k) := by
    rw [hgl]
    have := integral_prod (fun ω : e.GridΩ ng => transEnergy (e.nodeS ω k)) hnode.1
    rw [this]
    exact hnode.2.2
  -- the centre integral of `H` at a good sample
  have hmarg : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) →
      ∫ y in torusBox e.N, H y ω ≤ 2 / Q * transEnergy (e.nodeS ω k) := by
    intro ω hω
    obtain ⟨hb, -, hle⟩ := hpt ω hω
    have hφm : Measurable fun x : ℝ × ℝ => Φ ω (sphereTest e.N (2 ^ m) x) :=
      hΦm'.comp (measurable_prodMk_left (x := ω))
    have := mr_marg hg m hφm hb
    calc ∫ y in torusBox e.N, H y ω
        = ∫ y in torusBox e.N, ∫ x in torusBox e.N,
            gKer e.N m g y x * Φ ω (sphereTest e.N (2 ^ m) x) := rfl
      _ = ∫ x in torusBox e.N, Φ ω (sphereTest e.N (2 ^ m) x) := this
      _ ≤ _ := hle
  unfold Experiment.cAvg
  rw [← hμ]
  have hN2 : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have := Nat.cast_pos (α := ℝ).2 (NeZero.pos e.N); positivity
  rw [inv_mul_le_iff₀ hN2]
  -- drop the events
  have hHnn : ∀ᵐ ω ∂μ, ∀ y, 0 ≤ H y ω := hgood.mono fun ω hω y => (hHb ω hω y).1
  have hind : ∀ y, ∀ᵐ ω ∂μ, 0 ≤ (𝒜 y).indicator (H y) ω := fun y =>
    hHnn.mono fun ω hω => Set.indicator_nonneg (fun ω _ => hω y) ω
  have hindle : ∀ y, ∀ᵐ ω ∂μ, (𝒜 y).indicator (H y) ω ≤ H y ω := fun y =>
    hHnn.mono fun ω hω => Set.indicator_le_self' (fun ω _ => hω y) ω
  have hinner : ∀ y, ∫ ω, (𝒜 y).indicator (H y) ω ∂μ ≤ ∫ ω, H y ω ∂μ := fun y =>
    integral_mono_of_nonneg (hind y) (hHi y) (hindle y)
  have hinn0 : ∀ y, 0 ≤ ∫ ω, (𝒜 y).indicator (H y) ω ∂μ := fun y =>
    integral_nonneg_of_ae (hind y)
  have hJint : Integrable (fun y => ∫ ω, H y ω ∂μ) (volume.restrict (torusBox e.N)) :=
    hint.integral_prod_left
  have hstep1 : ∫ y in torusBox e.N, ∫ ω, (𝒜 y).indicator (H y) ω ∂μ ≤
      ∫ y in torusBox e.N, ∫ ω, H y ω ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall hinn0) hJint
      (Filter.Eventually.of_forall hinner)
  refine hstep1.trans ?_
  rw [integral_integral_swap hint]
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ ∫ y in torusBox e.N, H y ω :=
    hgood.mono fun ω hω => integral_nonneg fun y => (hHb ω hω y).1
  have hle : ∀ᵐ ω ∂μ, ∫ y in torusBox e.N, H y ω ≤ 2 / Q * transEnergy (e.nodeS ω k) :=
    hgood.mono fun ω hω => hmarg ω hω
  have hstep2 : ∫ ω, (∫ y in torusBox e.N, H y ω) ∂μ ≤
      ∫ ω, 2 / Q * transEnergy (e.nodeS ω k) ∂μ :=
    integral_mono_of_nonneg hnn (hTi.const_mul _) hle
  refine hstep2.trans (le_of_eq ?_)
  rw [integral_const_mul, hTint]
  ring

end Node

/-- The middle rows of the extension of §42.4.3
integrated: rows `j` with `e_j ≥ Qρ²`, low rows `e_i < ρ²`, bound `2Q⁻¹ s_{jt} 𝔣`. -/
theorem middle_rows_int (e : Experiment) (hν : IsProbabilityMeasure e.shift)
    (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (m : ℕ)
    (hm : (2 : ℝ) ^ m ≤ e.N) {Cd L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N Cd L g)
    {T h₀ : ℝ} {ng : ℕ} {gr : GridNodes ng} (hfit : GridFits gr h₀ T) (jt : ℕ) (hjt : jt ≤ ng)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (ρ : ℝ → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    let sel := fun (ω : e.GridΩ ng) (k : ℕ) => Finset.univ.filter fun i =>
      ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i
    let J := fun (ω : e.GridΩ ng) (k : ℕ) => Finset.univ.filter fun j =>
      Q * ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) j
    e.cInt hν gr 𝒜 (fun k y ω => testAt e.N m g y fun X =>
        ∑ j ∈ J ω k, ∑ i ∈ (sel ω k)ᶜ,
          (scatW (e.nodeS ω k) j i + scatW (e.nodeS ω k) i j) / scatAlpha (e.nodeS ω k) i *
            rowEn (scatW (e.nodeS ω k)) X i) jt ≤
      2 / Q * clockTime gr jt * e.fsup T := by
  intro sel J
  -- The bound holds for every family of events: measurability of `𝒜` is not used.
  have _ := h𝒜
  haveI : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hmarks : ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := mr_law_marks e
  have hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := hmarks.mono fun w hw x => by
    rcases hw x with h | h <;> rw [h]
    exact (Real.exp_pos _).le
  have hT0 : 0 ≤ T := hfit.2 ▸ mr_time_nonneg gr ng
  have hfs := mr_fsup e hlaw hτ0 hτ1.le hT0
  have hnode : ∀ k ∈ Finset.range jt,
      e.cAvg hν gr 𝒜 (fun y ω => testAt e.N m g y fun X =>
        ∑ j ∈ J ω k, ∑ i ∈ (sel ω k)ᶜ,
          (scatW (e.nodeS ω k) j i + scatW (e.nodeS ω k) i j) / scatAlpha (e.nodeS ω k) i *
            rowEn (scatW (e.nodeS ω k)) X i) ≤ 2 / Q * e.fsup T := by
    intro k hk
    have hk' : k < ng := (Finset.mem_range.1 hk).trans_le hjt
    have hkT : clockTime gr k ≤ T := hfit.2 ▸ mr_time_mono gr hk'.le
    have hn := mr_node e hlaw hτ0 hτ1 hm hg gr 𝒜 k (ρ₀ := ρ (clockTime gr k) ^ 2)
      (sq_nonneg _) hQ
    refine hn.trans ?_
    exact mul_le_mul_of_nonneg_left (hfs.2 _ ⟨mr_time_nonneg gr k, hkT⟩) (by positivity)
  unfold Experiment.cInt
  have hsteps : ∑ k ∈ Finset.range jt, clockStep gr k = clockTime gr jt := by
    have h0 : clockTime gr 0 = 0 := by
      simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
    have := mr_sum_step gr (Nat.zero_le jt)
    rw [← Finset.range_eq_Ico, h0, sub_zero] at this
    exact this
  calc ∑ k ∈ Finset.range jt, clockStep gr k * e.cAvg hν gr 𝒜 (fun y ω => testAt e.N m g y
        fun X => ∑ j ∈ J ω k, ∑ i ∈ (sel ω k)ᶜ,
          (scatW (e.nodeS ω k) j i + scatW (e.nodeS ω k) i j) / scatAlpha (e.nodeS ω k) i *
            rowEn (scatW (e.nodeS ω k)) X i)
      ≤ ∑ k ∈ Finset.range jt, clockStep gr k * (2 / Q * e.fsup T) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hnode k hk) (mr_step_nonneg gr k)
    _ = 2 / Q * clockTime gr jt * e.fsup T := by
        rw [← Finset.sum_mul, hsteps]; ring

end Anderson2D.Variation
