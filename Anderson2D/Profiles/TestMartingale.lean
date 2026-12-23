module

public import Anderson2D.Profiles.JumpVariance
public import Anderson2D.Clock.Martingale

/-!
# The martingale term of the Hilbert test, (42.14)

On the experiment, run on a clock grid, the frozen-score martingales of the averaged energy and
of the two scored variations, evaluated at the Hilbert test `X′_{n,y}` with the physical scores,
have average absolute value at most `C(R/L)√((1 + log(L/R)) T 𝔣)`, up to `η`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Grid

section Kernel

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The chord coordinates are continuous. -/
private theorem tm_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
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
private theorem tm_lam_cont {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := tm_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

omit [NeZero N] in
/-- `λ_R(x − y) = λ_R(y − x)`. -/
private theorem tm_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
/-- `0 ≤ λ_R ≤ 4c_R²/R²`. -/
private theorem tm_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x − y) = 1`. -/
private theorem tm_lam_int2 {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [tm_lam_symm R x]
  exact sphereLam_integral N hR x

omit [NeZero N] in
private theorem tm_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

omit [NeZero N] in
private theorem tm_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem tm_kerP (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := tm_box_finite N
  induction n with
  | zero =>
    refine ⟨(tm_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := tm_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using tm_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((tm_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (tm_box_meas N) fun y _ =>
          mul_nonneg (tm_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((tm_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (tm_lam_bound hR x y).1]
              exact (tm_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (tm_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (tm_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((tm_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tm_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (tm_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (tm_lam_bound hR x y).1 (tm_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, tm_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((tm_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tm_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (tm_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (tm_lam_bound hR x r.2).1 (tm_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact tm_lam_int2 hR x

/-- `P_n` has unit mass in its first variable. -/
private theorem tm_kerP_left (n : ℕ) (z : ℝ × ℝ) : ∫ x in torusBox N, kerP N n x z = 1 := by
  have := tm_box_finite N
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    obtain ⟨hm, hb, -⟩ := tm_kerP (N := N) n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hint : Integrable (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
        (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((tm_lam_cont hR).measurable.mul
          (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      · change ‖sphereLam N (2 ^ (n + 1)) r.1 r.2 * kerP N n r.2 z‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tm_lam_bound hR r.1 r.2).1
          (hb r.2 z).1)]
        exact mul_le_mul (tm_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
          (le_trans (tm_lam_bound hR r.1 r.2).1 (tm_lam_bound hR r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

end Kernel

section Dens

variable {N : ℕ} [NeZero N]

/-- The chord coordinates are `N`-periodic in the first coordinate. -/
private theorem tm_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The chord coordinates are `N`-periodic in the second coordinate. -/
private theorem tm_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `P_n(z, ·)` is `N`-periodic in each coordinate of its second variable. -/
private theorem tm_kerP_per (n : ℕ) (z : ℝ × ℝ) (a b : ℝ) :
    kerP N n z (a + N, b) = kerP N n z (a, b) ∧ kerP N n z (a, b + N) = kerP N n z (a, b) := by
  induction n generalizing z with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [kerP, sphereLam, lamRaw, tm_chordVec_add_fst]
    · simp only [kerP, sphereLam, lamRaw, tm_chordVec_add_snd]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a + N, b) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).1]
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b + N) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).2]

/-- Reflected integral of a periodic function over one period. -/
private theorem tm_ico_flip {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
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
private theorem tm_ico_shift {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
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
private theorem tm_integrableOn_box {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : IntegrableOn f (torusBox N) := by
  have := tm_box_finite N
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

omit [NeZero N] in
/-- The integral over `[0, N)²` of `g (y − x)` for `N`-periodic `g` is `∫ g`. -/
private theorem tm_box_flip {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (y - x)) (torusBox N) :=
    tm_integrableOn_box (hm.comp (measurable_const.sub measurable_id)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := tm_integrableOn_box hm hB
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
        exact tm_ico_flip hN (fun b => g (y.1 - a, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        tm_ico_flip hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

omit [NeZero N] in
/-- The integral over `[0, N)²` of `g (x − y)` for `N`-periodic `g` is `∫ g`. -/
private theorem tm_box_shift {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (x - y)) (torusBox N) :=
    tm_integrableOn_box (hm.comp (measurable_id.sub measurable_const)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := tm_integrableOn_box hm hB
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
        exact tm_ico_shift hN (fun b => g (a - y.1, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        tm_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1


omit [NeZero N] in
/-- A density of the torus is bounded in absolute value. -/
private theorem tm_dens_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) :
    |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
/-- The mass of the reflected density. -/
private theorem tm_dens_flip {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = 1 := by
  rw [tm_box_flip hg.meas (tm_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

omit [NeZero N] in
/-- The mass of the shifted density. -/
private theorem tm_dens_shift {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = 1 := by
  rw [tm_box_shift hg.meas (tm_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

/-- The convolved integrand is jointly measurable. -/
private theorem tm_conv_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      g (r.1.1 - r.2) * kerP N n r.2 r.1.2 :=
  (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
    ((tm_kerP (N := N) n).1.comp (measurable_snd.prodMk measurable_fst.snd))

/-- The kernel `G_{n,y}` is a density of the torus with the same sup bound. -/
private theorem tm_gKer_density {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) : TorusDensity N C₀ L (gKer N n g y) := by
  have hfin := tm_box_finite N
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
    · exact tm_dens_flip hg y
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := tm_kerP (N := N) n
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
      tm_integrableOn_box ((hg.meas.comp (measurable_const.sub measurable_id)).mul
        (hkm.comp (measurable_id.prodMk measurable_const))) (B := C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4))
        fun z => by rw [abs_of_nonneg (hB z x).1]; exact (hB z x).2
    refine ⟨hmeas, fun x => setIntegral_nonneg (tm_box_meas N) fun z _ => (hB z x).1, fun x => ?_,
      fun x => ?_, ?_⟩
    · show ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
      calc ∫ z in torusBox N, g (y - z) * kerP N n z x
          ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
            refine setIntegral_mono_on (hintz x) ?_ (tm_box_meas N) fun z _ =>
              mul_le_mul_of_nonneg_right (hg.le _) (hkb z x).1
            refine Integrable.const_mul ?_ _
            exact tm_integrableOn_box (hkm.comp (measurable_id.prodMk measurable_const))
              (B := sphereC N 1 ^ 2 * 4) fun z => by
                rw [abs_of_nonneg (hkb z x).1]; exact (hkb z x).2
        _ = C₀ / L ^ 2 := by rw [integral_const_mul, tm_kerP_left, mul_one]
    · refine ⟨?_, ?_⟩
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + ((N : ℝ), 0)) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (tm_kerP_per (N := N) n z x.1 x.2).1
        have e : x + ((N : ℝ), 0) = (x.1 + N, x.2) := by ext <;> simp
        rw [e, this]
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + (0, (N : ℝ))) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (tm_kerP_per (N := N) n z x.1 x.2).2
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
      exact tm_dens_flip hg y


/-- `G_{n,y}(x)` is jointly measurable in `(y, x)`. -/
private theorem tm_gKer_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g q.1 q.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    exact ((tm_conv_meas hg n).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `G_{n,y}(x) ≥ 0` and `G_{n,y}(x) ≤ C₀ L⁻²`. -/
private theorem tm_gKer_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y x : ℝ × ℝ) : 0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 :=
  ⟨(tm_gKer_density hg n y).nonneg x, (tm_gKer_density hg n y).le x⟩

/-- `∫_y G_{n,y}(x) dy = 1`. -/
private theorem tm_gKer_marg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (x : ℝ × ℝ) : ∫ y in torusBox N, gKer N n g y x = 1 := by
  have hfin := tm_box_finite N
  cases n with
  | zero => exact tm_dens_shift hg x
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := tm_kerP (N := N) n
    change ∫ y in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
    have hint : Integrable (Function.uncurry fun y z => g (y - z) * kerP N n z x)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((tm_conv_meas hg n).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
      · change ‖g (r.1 - r.2) * kerP N n r.2 x‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg.nonneg _) (hkb r.2 x).1)]
        exact mul_le_mul (hg.le (r.1 - r.2)) (hkb r.2 x).2 (hkb r.2 x).1
          (le_trans (hg.nonneg (r.1 - r.2)) (hg.le (r.1 - r.2)))
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, tm_dens_shift hg, one_mul]
    exact tm_kerP_left n x

end Dens

section MartLayer

open Anderson2D.Clock ProbabilityTheory

variable {m n : ℕ}

/-- The seed of a node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem tm_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of a step before node `j` is measurable with respect to the past of node `j`. -/
private theorem tm_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (tm_seed_meas (Nat.succ_le_of_lt h)))

/-- The event `{a ∈ A_i}` with `i ≤ j` belongs to the past of node `j`. -/
private theorem tm_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    tm_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift `y_j(a)` as a sum over the steps before node `j`. -/
private theorem tm_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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
private theorem tm_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => tm_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (tm_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (tm_coin_meas hij a (measurableSet_singleton true)).inter
    (tm_mem_rung_meas hij.le a).compl

/-- The rung set at node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem tm_rung_meas {k j : ℕ} (hkj : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockRung ω k := by
  refine @measurable_to_countable' _ _ _ _ (clockPast (Fin 1) n m j) _ fun A => ?_
  have hinter : (fun ω : ClockSpace (Fin 1) n m => clockRung ω k) ⁻¹' {A} =
      ⋂ a, {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using tm_mem_rung_meas hkj a
  · simpa only [ha, iff_false, Set.compl_ofPred] using (tm_mem_rung_meas hkj a).compl

/-- A pattern-dependent state function at node `k ≤ j` is measurable with respect to the past of
node `j` once the pattern is. -/
private theorem tm_obs_meas {P : Type*} [Countable P] [MeasurableSpace P]
    [MeasurableSingletonClass P] {F : P → Finset (Fin m) → (Fin m → ℝ) → ℝ}
    (hFm : ∀ p A, Measurable (F p A)) {ℓ : ClockSpace (Fin 1) n m → P} {k j : ℕ} (hkj : k ≤ j)
    (hℓ : Measurable[clockPast (Fin 1) n m j] ℓ) :
    Measurable[clockPast (Fin 1) n m j]
      fun ω : ClockSpace (Fin 1) n m => F (ℓ ω) (clockRung ω k) (clockY ω k) := by
  have hf : Measurable fun q : (P × Finset (Fin m)) × (Fin m → ℝ) => F q.1.1 q.1.2 q.2 :=
    measurable_from_prod_countable_right fun q => hFm q.1 q.2
  exact hf.comp ((hℓ.prodMk (tm_rung_meas hkj)).prodMk
    ((tm_y_meas k).mono (gridPast_mono hkj) le_rfl))


/-- The conditional expectation of a pattern-selected function is that of the selected member
on the event of the pattern. -/
private theorem tm_ce_pattern {Ω : Type*} {𝓖 m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {P : Type*} [Fintype P] (ℓ : Ω → P)
    (hℓ : ∀ p, MeasurableSet[𝓖] {ω | ℓ ω = p}) (f : P → Ω → ℝ) (hf : ∀ p, Integrable (f p) μ)
    (hsel : Integrable (fun ω => f (ℓ ω) ω) μ) :
    ∀ᵐ ω ∂μ, ∀ p, ℓ ω = p → μ[fun ω => f (ℓ ω) ω | 𝓖] ω = μ[f p | 𝓖] ω := by
  rw [ae_all_iff]
  intro p
  set S : Set Ω := {ω | ℓ ω = p} with hS
  have e : S.indicator (fun ω => f (ℓ ω) ω) = S.indicator (f p) := by
    funext ω
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      have : ℓ ω = p := h
      rw [this]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have h1 := condExp_indicator (m := 𝓖) hsel (hℓ p)
  have h2 := condExp_indicator (m := 𝓖) (hf p) (hℓ p)
  rw [e] at h1
  filter_upwards [h1, h2] with ω h1 h2 hω
  have hω' : ω ∈ S := hω
  rw [Set.indicator_of_mem hω'] at h1 h2
  rw [← h1, h2]

/-- `(∫ |f|)² ≤ ∫ f²` for a probability measure. -/
private theorem tm_abs_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, |f ω| ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  have hi : Integrable f μ := hf.integrable one_le_two
  have hi2 : Integrable (fun ω => f ω ^ 2) μ := hf.integrable_sq
  have hia : Integrable (fun ω => |f ω|) μ := hi.abs
  set c := ∫ ω, |f ω| ∂μ with hc
  have h0 : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∫ ω, (|f ω| - c) ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - c ^ 2 := by
    have : ∀ ω, (|f ω| - c) ^ 2 = f ω ^ 2 - 2 * c * |f ω| + c ^ 2 := fun ω => by
      rw [sub_sq, sq_abs]; ring
    simp_rw [this]
    have i12 : Integrable (fun ω => f ω ^ 2 - 2 * c * |f ω|) μ := hi2.sub (hia.const_mul _)
    rw [integral_add i12 (integrable_const _), integral_sub hi2 (hia.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    rw [← hc]; ring
  have hc0 : 0 ≤ c := integral_nonneg fun _ => abs_nonneg _
  apply Real.le_sqrt_of_sq_le
  linarith

/-- Subtracting a conditional expectation does not increase the second moment. -/
private theorem tm_sq_sub_condExp_le {Ω : Type*} {mF m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : mF ≤ m0) {D : Ω → ℝ} (hD : MemLp D 2 μ) :
    ∫ ω, (D ω - μ[D | mF] ω) ^ 2 ∂μ ≤ ∫ ω, D ω ^ 2 ∂μ := by
  have hE : MemLp (μ[D | mF]) 2 μ := hD.condExp one_le_two
  have hint : Integrable (μ[D | mF] * D) μ := hE.integrable_mul hD
  have hcross : ∫ ω, (μ[D | mF] * D) ω ∂μ = ∫ ω, μ[D | mF] ω ^ 2 ∂μ := by
    rw [← integral_condExp hm]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hint
      (hD.integrable one_le_two)] with ω h
    rw [h, Pi.mul_apply, sq]
  have hexp : ∀ ω, (D ω - μ[D | mF] ω) ^ 2 =
      D ω ^ 2 - 2 * (μ[D | mF] * D) ω + μ[D | mF] ω ^ 2 := fun ω => by
    simp only [Pi.mul_apply]
    ring
  have i1 : Integrable (fun ω => D ω ^ 2) μ := hD.integrable_sq
  have i2 : Integrable (fun ω => 2 * (μ[D | mF] * D) ω) μ := hint.const_mul 2
  have i3 : Integrable (fun ω => μ[D | mF] ω ^ 2) μ := hE.integrable_sq
  have i12 : Integrable (fun ω => D ω ^ 2 - 2 * (μ[D | mF] * D) ω) μ := i1.sub i2
  have h0 : 0 ≤ ∫ ω, μ[D | mF] ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_add i12 i3,
    integral_sub i1 i2, integral_const_mul, hcross]
  linarith


/-- The node times are nondecreasing. -/
private theorem tm_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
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
private theorem tm_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (tm_time_mono g (Nat.le_succ k))

/-- The node times are nonnegative. -/
private theorem tm_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockTime g k := by
  have h0 : clockTime g 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact g.time_zero
  rw [← h0]; exact tm_time_mono g (Nat.zero_le k)

/-- The steps telescope: `Σ_{k ∈ [a, b)} h_k = s_b − s_a`. -/
private theorem tm_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, clockStep g k = clockTime g b - clockTime g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, clockStep]; ring

/-- The generator of a state function measurable in the shifts is measurable in the shifts. -/
private theorem tm_gen_meas (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ} (hF : ∀ A, Measurable (F A))
    (A : Finset (Fin m)) :
    Measurable fun y => clockGen (fun _ : Fin m => ν) (fun A y _ => F A y) A y 0 := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have h : Measurable fun q : (Fin m → ℝ) × ℝ =>
      F (insert a A) (Function.update q.1 a q.2) - F A q.1 :=
    ((hF _).comp measurable_update').sub ((hF A).comp measurable_fst)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- The frozen-pattern compensated process has `L¹` norm at most
`(Σ_k (h_k ∫ Γ_k + 6m²‖F‖²h_k²))^{1/2} + Σ_k 3m²‖F‖h_k²`. -/
private theorem tm_mart_L1 (g : GridNodes n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {P : Type*} [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (F : ℕ → P → Finset (Fin m) → (Fin m → ℝ) → ℝ) {Fb : ℝ} (hFb0 : 0 ≤ Fb)
    (hFm : ∀ k p A, Measurable (F k p A)) (hFb : ∀ k p A y, |F k p A y| ≤ Fb)
    (ℓ : ℕ → ClockSpace (Fin 1) n m → P)
    (hℓ : ∀ k p, MeasurableSet[clockPast (Fin 1) n m k] {ω | ℓ k ω = p})
    (Γ : ℕ → ClockSpace (Fin 1) n m → ℝ) (hΓm : ∀ k, Measurable (Γ k)) {B : ℝ}
    (hΓb : ∀ k ω, |Γ k ω| ≤ B)
    (hΓ : ∀ k ω, clockSqRate (fun _ => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k)
      (clockY ω k) 0 ≤ Γ k ω) (j : ℕ) :
    ∫ ω, |∑ k ∈ Finset.range j, (F k (ℓ k ω) (clockRung ω (k + 1)) (clockY ω (k + 1)) -
        F k (ℓ k ω) (clockRung ω k) (clockY ω k) - clockStep g k *
          clockGen (fun _ => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k) (clockY ω k) 0)|
        ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) ≤
      Real.sqrt (∑ k ∈ Finset.range j, (clockStep g k *
        ∫ ω, Γ k ω ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) +
          6 * (m : ℝ) ^ 2 * Fb ^ 2 * clockStep g k ^ 2)) +
        ∑ k ∈ Finset.range j, 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := by
  set μ := clockMeasure (ι := Fin 1) g fun _ : Fin m => ν with hμ
  -- the pieces
  set Jp : ℕ → P → ClockSpace (Fin 1) n m → ℝ :=
    fun k p => clockJump g (fun A y _ => F k p A y) k with hJp
  set J : ℕ → ClockSpace (Fin 1) n m → ℝ := fun k ω => Jp k (ℓ k ω) ω with hJ
  have hJω : ∀ k ω, J k ω = F k (ℓ k ω) (clockRung ω (k + 1)) (clockY ω (k + 1)) -
      F k (ℓ k ω) (clockRung ω k) (clockY ω k) := fun k ω => rfl
  have hℓm : ∀ k j', k ≤ j' → Measurable[clockPast (Fin 1) n m j'] (ℓ k) := fun k j' hk =>
    @measurable_to_countable' _ _ _ _ (clockPast (Fin 1) n m j') _ fun p =>
      gridPast_mono hk _ (hℓ k p)
  have hJpm : ∀ k p, Measurable[clockPast (Fin 1) n m (k + 1)] (Jp k p) := fun k p =>
    (tm_obs_meas (F := F k) (hFm k) (ℓ := fun _ => p) le_rfl measurable_const).sub
      (tm_obs_meas (F := F k) (hFm k) (ℓ := fun _ => p) k.le_succ measurable_const)
  have hJm : ∀ k, Measurable[clockPast (Fin 1) n m (k + 1)] (J k) := fun k =>
    (tm_obs_meas (F := F k) (hFm k) (ℓ := ℓ k) le_rfl (hℓm k _ k.le_succ)).sub
      (tm_obs_meas (F := F k) (hFm k) (ℓ := ℓ k) k.le_succ (hℓm k _ k.le_succ))
  have hJb : ∀ k ω, |J k ω| ≤ 2 * Fb := fun k ω => by
    rw [hJω]
    calc _ ≤ |F k (ℓ k ω) (clockRung ω (k + 1)) (clockY ω (k + 1))| +
          |F k (ℓ k ω) (clockRung ω k) (clockY ω k)| := abs_sub _ _
      _ ≤ Fb + Fb := add_le_add (hFb _ _ _ _) (hFb _ _ _ _)
      _ = 2 * Fb := by ring
  have hJpb : ∀ k p ω, |Jp k p ω| ≤ 2 * Fb := fun k p ω => by
    calc _ ≤ |F k p (clockRung ω (k + 1)) (clockY ω (k + 1))| +
          |F k p (clockRung ω k) (clockY ω k)| := abs_sub _ _
      _ ≤ Fb + Fb := add_le_add (hFb _ _ _ _) (hFb _ _ _ _)
      _ = 2 * Fb := by ring
  have hJm' : ∀ k, Measurable (J k) := fun k => (hJm k).mono (gridPast_le _) le_rfl
  have hJpm' : ∀ k p, Measurable (Jp k p) := fun k p => (hJpm k p).mono (gridPast_le _) le_rfl
  have hbd : ∀ {f : ClockSpace (Fin 1) n m → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ ω, |f ω| ≤ C) →
      Integrable f μ := fun {f} hf {C} hC => ⟨hf.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun ω =>
      (Real.norm_eq_abs _).le.trans (hC ω))⟩
  have hJi : ∀ k, Integrable (J k) μ := fun k => hbd (hJm' k) (hJb k)
  have hJpi : ∀ k p, Integrable (Jp k p) μ := fun k p => hbd (hJpm' k p) (hJpb k p)
  have hJ2i : ∀ k, Integrable (fun ω => J k ω ^ 2) μ := fun k =>
    hbd ((hJm' k).pow_const 2) (C := (2 * Fb) ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hJb k ω) 2
  have hJp2i : ∀ k p, Integrable (fun ω => Jp k p ω ^ 2) μ := fun k p =>
    hbd ((hJpm' k p).pow_const 2) (C := (2 * Fb) ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hJpb k p ω) 2
  have hεk : ∀ k, 0 ≤ 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := fun k => by positivity
  have hh : ∀ k, 0 ≤ clockStep g k := fun k => tm_step_nonneg g k
  -- the conditional mean and second moment of one step
  have hmean : ∀ k, ∀ᵐ ω ∂μ, |μ[J k | clockPast (Fin 1) n m k] ω - clockStep g k *
      clockGen (fun _ => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k) (clockY ω k) 0| ≤
      3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := by
    intro k
    have hp : ∀ p, ∀ᵐ ω ∂μ, |μ[Jp k p | clockPast (Fin 1) n m k] ω - clockStep g k *
        clockGen (fun _ => ν) (fun A y _ => F k p A y) (clockRung ω k) (clockY ω k)
          (clockTime g (k + 1))| ≤ 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := fun p =>
      clock_step_mean (ι := Fin 1) g (fun _ : Fin m => ν) (F := fun A y _ => F k p A y)
        (Fb := Fb) (fun A _ => hFm k p A) (fun A y _ => hFb k p A y) k
    have hsel := tm_ce_pattern (μ := μ) (𝓖 := clockPast (Fin 1) n m k) (ℓ k) (hℓ k)
      (Jp k) (hJpi k) (hJi k)
    filter_upwards [ae_all_iff.2 hp, hsel] with ω h1 h2
    have h3 := h1 (ℓ k ω)
    rw [h2 (ℓ k ω) rfl]
    exact h3
  have hsq : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω => J k ω ^ 2 | clockPast (Fin 1) n m k] ω ≤
      clockStep g k * Γ k ω + 6 * (m : ℝ) ^ 2 * Fb ^ 2 * clockStep g k ^ 2 := by
    intro k
    have hp : ∀ p, ∀ᵐ ω ∂μ, |μ[fun ω => Jp k p ω ^ 2 | clockPast (Fin 1) n m k] ω -
        clockStep g k * clockSqRate (fun _ => ν) (fun A y _ => F k p A y) (clockRung ω k)
          (clockY ω k) (clockTime g (k + 1))| ≤ 6 * (m : ℝ) ^ 2 * Fb ^ 2 * clockStep g k ^ 2 :=
      fun p => clock_step_sq (ι := Fin 1) g (fun _ : Fin m => ν) (F := fun A y _ => F k p A y)
        (Fb := Fb) (fun A _ => hFm k p A) (fun A y _ => hFb k p A y) k
    have hsel := tm_ce_pattern (μ := μ) (𝓖 := clockPast (Fin 1) n m k) (ℓ k) (hℓ k)
      (fun p ω => Jp k p ω ^ 2) (hJp2i k) (hJ2i k)
    filter_upwards [ae_all_iff.2 hp, hsel] with ω h1 h2
    have h3 := (abs_le.1 (h1 (ℓ k ω))).2
    have h5 := mul_le_mul_of_nonneg_left (hΓ k ω) (hh k)
    have h2' := h2 (ℓ k ω) rfl
    have e1 : clockSqRate (fun _ => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k)
        (clockY ω k) (clockTime g (k + 1)) = clockSqRate (fun _ => ν)
        (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k) (clockY ω k) 0 := rfl
    rw [e1] at h3
    calc μ[fun ω => J k ω ^ 2 | clockPast (Fin 1) n m k] ω
        = μ[fun ω' => Jp k (ℓ k ω) ω' ^ 2 | clockPast (Fin 1) n m k] ω := h2'
      _ ≤ _ := by linarith
  -- the martingale part
  set Z : ℕ → ClockSpace (Fin 1) n m → ℝ :=
    fun k ω => J k ω - μ[J k | clockPast (Fin 1) n m k] ω with hZ
  set S : ℕ → ClockSpace (Fin 1) n m → ℝ := fun i => ∑ k ∈ Finset.range i, Z k with hS
  have hJL2 : ∀ k, MemLp (J k) 2 μ := fun k =>
    MemLp.of_bound (hJm' k).aestronglyMeasurable (2 * Fb)
      (Filter.Eventually.of_forall fun ω => (Real.norm_eq_abs _).le.trans (hJb k ω))
  have hZL2 : ∀ k, MemLp (Z k) 2 μ := fun k => (hJL2 k).sub ((hJL2 k).condExp one_le_two)
  have hZi : ∀ k, Integrable (Z k) μ := fun k => (hZL2 k).integrable one_le_two
  have hZm : ∀ k, Measurable[clockPast (Fin 1) n m (k + 1)] (Z k) := fun k =>
    (hJm k).sub ((stronglyMeasurable_condExp (m := clockPast (Fin 1) n m k)
      (μ := μ) (f := J k)).measurable.mono (gridPast_mono k.le_succ) le_rfl)
  have hZce : ∀ k, μ[Z k | clockPast (Fin 1) n m k] =ᵐ[μ] 0 := fun k => by
    have h1 : μ[J k - μ[J k | clockPast (Fin 1) n m k] | clockPast (Fin 1) n m k] =ᵐ[μ]
        μ[J k | clockPast (Fin 1) n m k] - μ[μ[J k | clockPast (Fin 1) n m k] |
          clockPast (Fin 1) n m k] :=
      condExp_sub (m := clockPast (Fin 1) n m k) (μ := μ) (hJi k)
        (integrable_condExp (m := clockPast (Fin 1) n m k) (f := J k))
    have h2 : μ[μ[J k | clockPast (Fin 1) n m k] | clockPast (Fin 1) n m k] =
        μ[J k | clockPast (Fin 1) n m k] :=
      condExp_of_stronglyMeasurable (gridPast_le k) stronglyMeasurable_condExp integrable_condExp
    refine h1.trans ?_
    rw [h2, sub_self]
  have hSL2 : ∀ i, MemLp (S i) 2 μ := fun i => memLp_finsetSum' _ fun k _ => hZL2 k
  have hSm : ∀ i, Measurable[clockPast (Fin 1) n m i] (S i) := fun i => by
    let := clockPast (Fin 1) n m i
    have : S i = fun ω => ∑ k ∈ Finset.range i, Z k ω := by
      funext ω; simp [hS, Finset.sum_apply]
    rw [this]
    refine Finset.measurable_sum _ fun k hk => ?_
    exact (hZm k).mono (gridPast_mono (Finset.mem_range.1 hk)) le_rfl
  have hM : Martingale S (clockFilt (Fin 1) n m) μ := by
    refine martingale_nat (fun i => (hSm i).stronglyMeasurable) (fun i => (hSL2 i).integrable one_le_two)
      fun i => ?_
    have hsucc : S (i + 1) = S i + Z i := by
      simp only [hS, Finset.sum_range_succ]
    have hadd := condExp_add ((hSL2 i).integrable one_le_two) (hZi i)
      (clockPast (Fin 1) n m i) (μ := μ)
    have hSi : μ[S i | clockPast (Fin 1) n m i] = S i :=
      condExp_of_stronglyMeasurable (gridPast_le i) (hSm i).stronglyMeasurable
        ((hSL2 i).integrable one_le_two)
    rw [hsucc]
    show S i =ᵐ[μ] μ[S i + Z i | clockPast (Fin 1) n m i]
    filter_upwards [hadd, hZce i] with ω h1 h2
    rw [h1]
    simp only [Pi.add_apply, Pi.zero_apply] at h2 ⊢
    rw [h2, add_zero]
    exact (congrFun hSi ω).symm
  -- the remainder
  set G : ℕ → ClockSpace (Fin 1) n m → ℝ := fun k ω =>
    clockGen (fun _ : Fin m => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k) (clockY ω k) 0
    with hG
  have hGm : ∀ k, Measurable (G k) := fun k => by
    have := tm_obs_meas (n := n) (m := m) (F := fun p A y =>
      clockGen (fun _ : Fin m => ν) (fun A y _ => F k p A y) A y 0)
      (fun p A => tm_gen_meas ν (fun A' => hFm k p A') A) (ℓ := ℓ k) (k := k) (j := k) le_rfl
      (hℓm k k le_rfl)
    exact this.mono (gridPast_le k) le_rfl
  set R : ℕ → ClockSpace (Fin 1) n m → ℝ :=
    fun k ω => μ[J k | clockPast (Fin 1) n m k] ω - clockStep g k * G k ω with hR
  have hRm : ∀ k, Measurable (R k) := fun k =>
    ((stronglyMeasurable_condExp (m := clockPast (Fin 1) n m k) (μ := μ) (f := J k)).measurable.mono
      (gridPast_le k) le_rfl).sub (measurable_const.mul (hGm k))
  have hRb : ∀ k, ∀ᵐ ω ∂μ, |R k ω| ≤ 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := fun k => by
    filter_upwards [hmean k] with ω h
    exact h
  have hRi : ∀ k, Integrable (R k) μ := fun k =>
    Integrable.of_bound (hRm k).aestronglyMeasurable _ (by
      filter_upwards [hRb k] with ω h
      exact (Real.norm_eq_abs _).le.trans h)
  have hsum : ∀ ω, ∑ k ∈ Finset.range j, (F k (ℓ k ω) (clockRung ω (k + 1)) (clockY ω (k + 1)) -
        F k (ℓ k ω) (clockRung ω k) (clockY ω k) - clockStep g k *
          clockGen (fun _ => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k) (clockY ω k) 0) =
      S j ω + ∑ k ∈ Finset.range j, R k ω := fun ω => by
    simp only [hS, Finset.sum_apply, hZ, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hJω]
    ring
  have hSj : MemLp (S j) 2 μ := hSL2 j
  have hRsum : Integrable (fun ω => ∑ k ∈ Finset.range j, R k ω) μ :=
    integrable_finsetSum _ fun k _ => hRi k
  have step1 : ∫ ω, |S j ω + ∑ k ∈ Finset.range j, R k ω| ∂μ ≤
      ∫ ω, |S j ω| ∂μ + ∑ k ∈ Finset.range j, ∫ ω, |R k ω| ∂μ := by
    have hi1 : Integrable (fun ω => |S j ω|) μ := (hSj.integrable one_le_two).abs
    have hi2 : Integrable (fun ω => ∑ k ∈ Finset.range j, |R k ω|) μ :=
      integrable_finsetSum _ fun k _ => (hRi k).abs
    rw [← integral_finsetSum _ fun k _ => (hRi k).abs, ← integral_add hi1 hi2]
    refine integral_mono ((((hSj.integrable one_le_two)).add hRsum).abs) (hi1.add hi2) fun ω => ?_
    exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  have step2 : ∑ k ∈ Finset.range j, ∫ ω, |R k ω| ∂μ ≤
      ∑ k ∈ Finset.range j, 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    calc ∫ ω, |R k ω| ∂μ ≤ ∫ _ω, 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 ∂μ :=
          integral_mono_ae (hRi k).abs (integrable_const _) (hRb k)
      _ = _ := by simp
  have step3 : ∫ ω, |S j ω| ∂μ ≤ Real.sqrt (∑ k ∈ Finset.range j, (clockStep g k *
        ∫ ω, Γ k ω ∂μ + 6 * (m : ℝ) ^ 2 * Fb ^ 2 * clockStep g k ^ 2)) := by
    refine (tm_abs_le_sqrt hSj).trans (Real.sqrt_le_sqrt ?_)
    have hiso := clock_isometry hM (fun i => hSL2 i) j
    have hS0 : S 0 = 0 := by simp [hS]
    rw [hS0] at hiso
    simp only [Pi.zero_apply, sub_zero] at hiso
    rw [hiso]
    refine Finset.sum_le_sum fun k _ => ?_
    have hdiff : ∀ ω, S (k + 1) ω - S k ω = Z k ω := fun ω => by
      simp only [hS, Finset.sum_range_succ, Finset.sum_apply]; ring
    simp_rw [hdiff]
    have hΓi : Integrable (Γ k) μ := Integrable.of_bound (hΓm k).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => (Real.norm_eq_abs _).le.trans (hΓb k ω))
    calc ∫ ω, Z k ω ^ 2 ∂μ ≤ ∫ ω, J k ω ^ 2 ∂μ :=
          tm_sq_sub_condExp_le (gridPast_le k) (hJL2 k)
      _ = ∫ ω, μ[fun ω => J k ω ^ 2 | clockPast (Fin 1) n m k] ω ∂μ :=
          (integral_condExp (gridPast_le k)).symm
      _ ≤ ∫ ω, (clockStep g k * Γ k ω + 6 * (m : ℝ) ^ 2 * Fb ^ 2 * clockStep g k ^ 2) ∂μ :=
          integral_mono_ae integrable_condExp ((hΓi.const_mul _).add (integrable_const _)) (hsq k)
      _ = _ := by
          rw [integral_add (hΓi.const_mul _) (integrable_const _), integral_const_mul]
          simp
  calc _ = ∫ ω, |S j ω + ∑ k ∈ Finset.range j, R k ω| ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only [hsum ω]
    _ ≤ _ := by linarith

end MartLayer

section Unitary

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The rows of a unitary matrix are orthonormal. -/
private theorem tm_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    ∑ l, S a l * conj (S c l) = if a = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) a) c
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The columns of a unitary matrix are orthonormal. -/
private theorem tm_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (l m : κ) :
    ∑ k, conj (S k l) * S k m = if l = m then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) l) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `Σ_c |S_ac|² = 1`. -/
private theorem tm_row_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    ∑ c, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (tm_row hS a a)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `Σ_a |S_ac|² = 1`. -/
private theorem tm_col_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    ∑ a, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (tm_col hS c c)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `ϖ_a = Σ_{c ≠ a} |S_ac|²`. -/
private theorem tm_cAp_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    cAp S a = ∑ c ∈ Finset.univ.erase a, ‖S a c‖ ^ 2 := by
  have h := tm_row_norm hS a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [cAp]
  linarith

/-- `ϖ_c = Σ_{a ≠ c} |S_ac|²`. -/
private theorem tm_cAp_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    cAp S c = ∑ a ∈ Finset.univ.erase c, ‖S a c‖ ^ 2 := by
  have h := tm_col_norm hS c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
  rw [cAp]
  linarith

/-- `0 ≤ ϖ_a`. -/
private theorem tm_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    0 ≤ cAp S a := by
  rw [tm_cAp_row hS]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype κ] [DecidableEq κ] in
/-- `ϖ_a ≤ 1`. -/
private theorem tm_cAp_le_one (S : Matrix κ κ ℂ) (a : κ) : cAp S a ≤ 1 := by
  rw [cAp]
  nlinarith [sq_nonneg ‖S a a‖]

/-- `|S_ac|² ≤ ϖ_a` for `c ≠ a`. -/
private theorem tm_sq_le_cAp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S a c‖ ^ 2 ≤ cAp S a := by
  rw [tm_cAp_row hS]
  exact Finset.single_le_sum (f := fun c => ‖S a c‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

/-- `|S_ca|² ≤ ϖ_a` for `c ≠ a`. -/
private theorem tm_sq_le_cAp' {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S c a‖ ^ 2 ≤ cAp S a := by
  rw [tm_cAp_col hS]
  exact Finset.single_le_sum (f := fun c => ‖S c a‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

/-- A label of zero aperture is decoupled: `S_ac = S_ca = 0` for `c ≠ a`. -/
private theorem tm_cAp_zero {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a : κ}
    (h0 : cAp S a = 0) {c : κ} (h : c ≠ a) : S a c = 0 ∧ S c a = 0 := by
  have h1 := tm_sq_le_cAp hS h
  have h2 := tm_sq_le_cAp' hS h
  rw [h0] at h1 h2
  constructor
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _)))
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _)))

/-- Two unitary matrices that agree off the entry `(b, b)` and both decouple the label `b`
have the same products `S_al conj S_cl`. -/
private theorem tm_dec_prod {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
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
      · rw [hl, ha, (tm_cAp_zero h₁ hb₁ hc).2, (tm_cAp_zero h₂ hb₂ hc).2]
        simp
    · rw [hl, (tm_cAp_zero h₁ hb₁ ha).2, (tm_cAp_zero h₂ hb₂ ha).2]
      simp
  · rw [he a l fun h => hl h.2, he c l fun h => hl h.2]

/-- The vectors `Y` of two such matrices agree. -/
private theorem tm_dec_Y {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (X : κ → F) (a c : κ) :
    vecY P₁ X a c = vecY P₂ X a c := by
  simp only [vecY, tm_dec_prod h₁ h₂ hb₁ hb₂ he]

omit [Fintype κ] in
/-- The apertures of two such matrices agree. -/
private theorem tm_dec_cAp {P₁ P₂ : Matrix κ κ ℂ} {b : κ} (hb₁ : cAp P₁ b = 0)
    (hb₂ : cAp P₂ b = 0) (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (a : κ) :
    cAp P₁ a = cAp P₂ a := by
  by_cases ha : a = b
  · subst ha; rw [hb₁, hb₂]
  · rw [cAp, cAp, he a a fun h => ha h.1]

/-- The weights `ĥ` of two such matrices agree. -/
private theorem tm_dec_cH {P₁ P₂ : Matrix κ κ ℂ} {b : κ} (hb₁ : cAp P₁ b = 0)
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
  simp only [cH, cU, hW, tm_dec_cAp hb₁ hb₂ he]

/-- The three functionals `Σ_a d̂_a`, `V₀(θ)`, `V₁^∧(θ)` of two such matrices agree. -/
private theorem tm_dec_dg {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (X : κ → F) :
    ∑ a, cRowE P₁ X a = ∑ a, cRowE P₂ X a := by
  simp only [cRowE, vecYsq, tm_dec_Y h₁ h₂ hb₁ hb₂ he]

/-- The score `V₀(θ)` of two such matrices agree. -/
private theorem tm_dec_V0 {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (𝒜 : Finset κ) (X : κ → F)
    (θ : κ → ℝ) : scoreV0 𝒜 P₁ X θ = scoreV0 𝒜 P₂ X θ := by
  simp only [scoreV0, vecD, tm_dec_Y h₁ h₂ hb₁ hb₂ he, tm_dec_cAp hb₁ hb₂ he]

/-- The score `V₁^∧(θ)` of two such matrices agree. -/
private theorem tm_dec_V1 {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (𝒜 : Finset κ) (X : κ → F)
    (θ : κ → ℝ) : scoreV1and 𝒜 P₁ X θ = scoreV1and 𝒜 P₂ X θ := by
  simp only [scoreV1and, vecYsq, tm_dec_Y h₁ h₂ hb₁ hb₂ he, tm_dec_cH hb₁ hb₂ he]

end Unitary

section PhysCopies

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

omit [Fintype ι] in
/-- The entry of `J` outside the column of the site of the row vanishes. -/
private theorem tm_copyIso_of_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp} {i : ι}
    (h : c.1 ≠ i) : copyIso τ A c i = 0 := by
  simp [copyIso, h]

omit [Fintype ι] in
/-- The entry of `J` on an ordinary copy at `i`. -/
private theorem tm_copyIso_some (τ : ℝ) (A : Finset (ι × Fin ncp)) (i : ι) (k : Fin ncp) :
    copyIso τ A (i, some k) i = if (i, k) ∈ A then 0 else Real.sqrt (copyP τ A i) := by
  simp [copyIso]

omit [Fintype ι] in
/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem tm_copyBeta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) (ncp : ℕ) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

omit [Fintype ι] in
/-- `t_i ≥ τ` for `τ ≤ 1`. -/
private theorem tm_le_copyT {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp)) (i : ι) :
    τ ≤ copyT τ A i :=
  le_add_of_nonneg_right (mul_nonneg (tm_copyBeta_nonneg hτ1 ncp) (Nat.cast_nonneg _))

omit [Fintype ι] in
/-- `t_i > 0`. -/
private theorem tm_copyT_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 < copyT τ A i :=
  lt_of_lt_of_le hτ0 (tm_le_copyT hτ1 A i)

omit [Fintype ι] in
/-- `p_i ≥ 0`. -/
private theorem tm_copyP_nonneg {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (tm_copyBeta_nonneg hτ1 ncp) (tm_copyT_pos hτ0 hτ1 A i).le

/-- The entry of the copy matrix: `Ŝ_{cc'} = δ_{cc'} + J_c B_{c.1 c'.1} J_{c'}`, as `J` has one
nonzero entry in each row. -/
private theorem tm_copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ)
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
      rw [tm_copyIso_of_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [tm_copyIso_of_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

end PhysCopies

section PhysState

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- The shifts of open copies do not enter `Ĥ`. -/
private theorem tm_physHam_update (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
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
private theorem tm_state_update (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    (τ E : ℝ) {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp} (hc : c ∉ A)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physCopyState H σ τ A (Function.update y c z) E = physCopyState H σ τ A y E := by
  unfold physCopyState
  rw [tm_physHam_update H σ hc]

omit [NeZero N] in
/-- Closing a copy at `c.1` leaves `n_x` unchanged at `x ≠ c.1`. -/
private theorem tm_openCount_ne {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp}
    {x : Site N} (hx : x ≠ c.1) : openCount (insert c A) x = openCount A x := by
  unfold openCount
  congr 1
  ext k
  have hne : (x, k) ≠ c := fun h => hx (by rw [← h])
  simp [hne]

omit [NeZero N] in
/-- `t_x ≥ τ`. -/
private theorem tm_copyT_ge {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (Site N × Fin ncp))
    (x : Site N) : τ ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- The state is unitary and symmetric when the argument is invertible and `σ ≥ 0`. -/
private theorem tm_state_unitary {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {y : Site N × Fin ncp → ℝ} {E : ℝ}
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState H σ τ A y E)ᵀ = physCopyState H σ τ A y E := by
  have hH' : (physHam H σ A y)ᵀ = physHam H σ A y := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (hτ0.le.trans (tm_copyT_ge hτ1 A x))
  exact ⟨scatMatrix_mem_unitaryGroup hH' ha E hinv, scatMatrix_transpose hH' _ E 0⟩

/-- An unmarked site `σ_j = 0` carries no row or column of `B`. -/
private theorem tm_B_unmarked (H : Matrix (Site N) (Site N) ℝ) {σ : Site N → ℝ} (τ : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (E : ℝ) {j : Site N}
    (hj : σ j = 0) (i : Site N) : (physCopyState H σ τ A y E - 1) i j = 0 := by
  unfold physCopyState scatMatrix
  rw [add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal]
  simp [physAbsorb, hj]

/-- Closing a copy at an unmarked site changes nothing. -/
private theorem tm_close_unmarked (H : Matrix (Site N) (Site N) ℝ) {σ : Site N → ℝ}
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
    · unfold copyT; rw [tm_openCount_ne hx]
  unfold physCopyState
  rw [hH, ha]

end PhysState

section Shifts

/-- `y ↦ z(y) = (y + iβ)/(y − iβ)` is injective for `β ≠ 0`. -/
private theorem tm_closePhase_inj {β : ℝ} (hβ : β ≠ 0) : Function.Injective (closePhase β) := by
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
private theorem tm_bad_null {ν : Measure ℝ} (hac : ν ≪ volume) {β : ℝ} (hβ : β ≠ 0) (s : ℂ) :
    ∀ᵐ y ∂ν, 1 - closePhase β y * s ≠ 0 := by
  rw [ae_iff]
  refine hac ?_
  have hsub : {y : ℝ | ¬(1 - closePhase β y * s ≠ 0)}.Subsingleton := by
    intro y hy y' hy'
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hy hy'
    have hs : s ≠ 0 := by rintro rfl; simp at hy
    apply tm_closePhase_inj hβ
    have : closePhase β y * s = closePhase β y' * s := by linear_combination hy' - hy
    exact mul_right_cancel₀ hs this
  exact hsub.countable.measure_zero volume

/-- For a positive scale the shift law is absolutely continuous. -/
private theorem tm_shift_ac (χ : ℝ → ℝ) (Λ : ℝ) {β : ℝ≥0} (hβ : β ≠ 0) :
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
private theorem tm_closed_row {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (hA : (i, k₀) ∈ A) (S : Matrix (Site N) (Site N) ℂ) (c : CopyIdx (Site N) ncp) :
    copyMatrix τ A S (i, some k₀) c = (1 : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ)
      (i, some k₀) c := by
  rw [tm_copyMatrix_apply, tm_copyIso_some]
  simp [hA]

/-- The label of a closed copy is decoupled in the copy matrix. -/
private theorem tm_closed_col {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (hA : (i, k₀) ∈ A) (S : Matrix (Site N) (Site N) ℂ) (c : CopyIdx (Site N) ncp) :
    copyMatrix τ A S c (i, some k₀) = (1 : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ)
      c (i, some k₀) := by
  rw [tm_copyMatrix_apply, tm_copyIso_some]
  simp [hA]

/-- The aperture of a closed copy vanishes. -/
private theorem tm_closed_cAp {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (hA : (i, k₀) ∈ A) (S : Matrix (Site N) (Site N) ℂ) :
    cAp (copyMatrix τ A S) (i, some k₀) = 0 := by
  rw [cAp, tm_closed_row hA]
  simp

/-- The aperture of the label of a Redheffer step at a unimodular phase vanishes. -/
private theorem tm_redheffer_cAp {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (b : κ) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) :
    cAp (redheffer S b z) b = 0 := by
  have hR := redheffer_mem_unitaryGroup' hS b hz.le hd
  rw [tm_cAp_row hR]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hc' : c ≠ b := (Finset.mem_erase.1 hc).1
  have hp : portTrans z = 0 := by
    unfold portTrans
    rw [Complex.normSq_eq_norm_sq, hz]
    simp
  simp [redheffer, hc', hp]

/-- The copy matrix does not change when a copy at a site with vanishing row and column of
`S - 1` is closed. -/
private theorem tm_copyIso_insert_ne (τ : ℝ) (A : Finset (Site N × Fin ncp)) {i j : Site N}
    (k₀ : Fin ncp) (hj : j ≠ i) (c : CopyIdx (Site N) ncp) :
    copyIso τ (insert (i, k₀) A) c j = copyIso τ A c j := by
  have hc : copyT τ (insert (i, k₀) A) j = copyT τ A j := by
    unfold copyT; rw [tm_openCount_ne (A := A) (c := (i, k₀)) hj]
  have hp : copyP τ (insert (i, k₀) A) j = copyP τ A j := by
    unfold copyP; rw [hc]
  simp only [copyIso, hc, hp, Finset.mem_insert, Prod.mk.injEq, hj, false_and, false_or]

/-- Closing a copy at a site whose row and column of `S - 1` vanish leaves the copy matrix
unchanged. -/
private theorem tm_copyMatrix_insert_unmarked (τ : ℝ) (A : Finset (Site N × Fin ncp)) {i : Site N}
    (k₀ : Fin ncp) (S : Matrix (Site N) (Site N) ℂ) (hrow : ∀ k, (S - 1) i k = 0)
    (hcol : ∀ k, (S - 1) k i = 0) :
    copyMatrix τ (insert (i, k₀) A) S = copyMatrix τ A S := by
  ext c c'
  rw [tm_copyMatrix_apply, tm_copyMatrix_apply]
  congr 1
  by_cases h1 : c.1 = i
  · rw [h1, hrow]; simp
  by_cases h2 : c'.1 = i
  · rw [h2, hcol]; simp
  rw [tm_copyIso_insert_ne τ A k₀ h1, tm_copyIso_insert_ne τ A k₀ h2]


/-- The diagonal entry of the copy matrix at an open copy. -/
private theorem tm_copy_diag {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {A : Finset (Site N × Fin ncp)}
    {i : Site N} {k₀ : Fin ncp} (hc : (i, k₀) ∉ A) (S : Matrix (Site N) (Site N) ℂ) :
    copyMatrix τ A S (i, some k₀) (i, some k₀) = 1 + (copyP τ A i : ℂ) * (S - 1) i i := by
  rw [tm_copyMatrix_apply, tm_copyIso_some]
  simp only [hc, ite_false]
  have hp0 : 0 ≤ copyP τ A i := tm_copyP_nonneg hτ0 hτ1 A i
  have : ((Real.sqrt (copyP τ A i) : ℝ) : ℂ) * ((Real.sqrt (copyP τ A i) : ℝ) : ℂ) =
      (copyP τ A i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  simp only [Matrix.one_apply_eq]
  linear_combination (S - 1) i i * this


/-- The row and column of the label of a Redheffer step at a unimodular phase vanish off the
diagonal. -/
private theorem tm_redheffer_label_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    {b : κ} {z : ℂ} (hz : ‖z‖ = 1) {c : κ} (hc : c ≠ b) :
    redheffer S b z b c = 0 ∧ redheffer S b z c b = 0 := by
  have hp : portTrans z = 0 := by
    unfold portTrans
    rw [Complex.normSq_eq_norm_sq, hz]
    simp
  simp [redheffer, hc, hp]

/-- Closing a marked copy: the functional at the new copy matrix is the functional at the
Redheffer step of the copy matrix before the closure. -/
private theorem tm_marked_step {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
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
  have hy := tm_state_update H σ τ E hc y z
  obtain ⟨hS, -⟩ := tm_state_unitary hH hσ hτ0 hτ1.le (hinv A y)
  have hSh := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hinvu : IsUnit (scatArg (physHam H σ A (Function.update y (i, k₀) z))
      (physAbsorb σ τ A) E 0).det := by
    rw [tm_physHam_update H σ hc]; exact hinv A y
  have hdu : 1 - closePhase (copyBeta τ ncp) (Function.update y (i, k₀) z (i, k₀)) *
      (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A (Function.update y (i, k₀) z) E - 1) i i)
        ≠ 0 := by
    rw [hy, Function.update_self]; exact hd
  have hins := (physCopyState_insert (H := H) (σ := σ) hτ0 hτ1 hncp hσi hc
    (Function.update y (i, k₀) z) E hinvu hdu).2
  rw [hy, Function.update_self] at hins
  obtain ⟨hS', -⟩ := tm_state_unitary hH hσ hτ0 hτ1.le (hinv (insert (i, k₀) A)
    (Function.update y (i, k₀) z))
  have hP' := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (insert (i, k₀) A) hS'
  have hdiag := tm_copy_diag hτ0 hτ1.le hc (physCopyState H σ τ A y E)
  have hz' : ‖closePhase (copyBeta τ ncp) z‖ = 1 := norm_closePhase hβ z
  have hdR : 1 - closePhase (copyBeta τ ncp) z *
      copyMatrix τ A (physCopyState H σ τ A y E) (i, some k₀) (i, some k₀) ≠ 0 := by
    rw [hdiag]; exact hd
  have hR := redheffer_mem_unitaryGroup' hSh (i, some k₀) hz'.le hdR
  refine hV 𝒜 _ _ (i, some k₀) hP' hR (tm_closed_cAp (Finset.mem_insert_self _ _) _)
    (tm_redheffer_cAp hSh _ hz' hdR) ?_
  intro a c hac
  rw [hins]
  by_cases ha : a = (i, some k₀)
  · have hc' : c ≠ (i, some k₀) := fun h => hac ⟨ha, h⟩
    rw [ha, tm_closed_row (Finset.mem_insert_self _ _), (tm_redheffer_label_zero hz' hc').1]
    simp [Matrix.one_apply_ne hc'.symm]
  by_cases hcc : c = (i, some k₀)
  · rw [hcc, tm_closed_col (Finset.mem_insert_self _ _), (tm_redheffer_label_zero hz' ha).2]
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
private theorem tm_B_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    (S - 1) k i = (S - 1) i k := by
  have := congrFun (congrFun hsym i) k
  simp only [Matrix.transpose_apply] at this
  simp only [Matrix.sub_apply, Matrix.one_apply, this, eq_comm]

end Sym

section Bridge2

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- Closing an unmarked copy leaves the copy matrix of the state unchanged. -/
private theorem tm_unmarked_step {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    {A : Finset (Site N × Fin ncp)} (y : Site N × Fin ncp → ℝ) {i : Site N} {k₀ : Fin ncp}
    (hσi : σ i = 0) (z : ℝ) :
    copyMatrix τ (insert (i, k₀) A)
        (physCopyState H σ τ (insert (i, k₀) A) (Function.update y (i, k₀) z) E) =
      copyMatrix τ A (physCopyState H σ τ A y E) := by
  have h1 := tm_close_unmarked H τ E A (c := (i, k₀)) hσi y z
  rw [h1]
  obtain ⟨-, hsym⟩ := tm_state_unitary hH hσ hτ0 hτ1.le (hinv A y)
  have hcol : ∀ k, (physCopyState H σ τ A y E - 1) k i = 0 := fun k =>
    tm_B_unmarked H τ A y E hσi k
  exact tm_copyMatrix_insert_unmarked τ A k₀ _ (fun k => by rw [← tm_B_symm hsym, hcol])
    hcol

/-- The active copies after closing the open copy `(i, k₀)`. -/
private theorem tm_active_insert (Mk : Finset (Site N)) (A : Finset (Site N × Fin ncp))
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


/-- The squared jump rate of the physical frozen functional at a state is the frozen squared
rate of its copy matrix. -/
private theorem tm_phys_sqRate {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    {ν : Measure ℝ} (hac : ν ≪ volume)
    {V : Finset (CopyIdx (Site N) ncp) →
      Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ → ℝ}
    (hV : ∀ (𝒜 : Finset (CopyIdx (Site N) ncp))
      (P₁ P₂ : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ) (b : CopyIdx (Site N) ncp),
      P₁ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ → P₂ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ →
      cAp P₁ b = 0 → cAp P₂ b = 0 → (∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) →
      V 𝒜 P₁ = V 𝒜 P₂)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    physSqRate ν (fun A' y' => V (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A')
        (copyMatrix τ A' (physCopyState H σ τ A' y' E))) A y =
      frSqRate (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A) ν (copyBeta τ ncp) V
        (copyMatrix τ A (physCopyState H σ τ A y E)) := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  unfold physSqRate frSqRate
  -- each summand
  have hT : ∀ c ∈ Finset.univ \ A,
      (∫ z, (V (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) (insert c A))
          (copyMatrix τ (insert c A) (physCopyState H σ τ (insert c A) (Function.update y c z) E)) -
        V (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
          (copyMatrix τ A (physCopyState H σ τ A y E))) ^ 2 ∂ν) =
      if σ c.1 ≠ 0 then ∫ z, (V ((activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A).erase
          (c.1, some c.2)) (redheffer (copyMatrix τ A (physCopyState H σ τ A y E))
            (c.1, some c.2) (closePhase (copyBeta τ ncp) z)) -
        V (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
          (copyMatrix τ A (physCopyState H σ τ A y E))) ^ 2 ∂ν else 0 := by
    intro c hc
    obtain ⟨i, k₀⟩ := c
    have hc' : (i, k₀) ∉ A := by simpa using hc
    rw [tm_active_insert]
    by_cases hm : σ i = 0
    · have hnot : (i, some k₀) ∉ activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A := by
        simp [activeCopies, hm]
      simp only [hm, ne_eq, not_true_eq_false, ite_false]
      rw [Finset.erase_eq_of_notMem hnot]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [tm_unmarked_step hH hσ hτ0 hτ1 hinv y hm z, sub_self]
      simp
    · have hpos : 0 < σ i := lt_of_le_of_ne (hσ i) (Ne.symm hm)
      simp only [hm, ne_eq, not_false_eq_true, ite_true]
      refine integral_congr_ae ?_
      filter_upwards [tm_bad_null hac hβ.ne'
        (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i)] with z hz
      rw [tm_marked_step hH hσ hτ0 hτ1 hncp hinv y hc' hpos z hz hV]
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

end Bridge2

section Func

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `d_a = Σ_l |S_al|² ‖X_l − X_a‖²` for unitary `S`. -/
private theorem tm_cRowE_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [cRowE, ← (variations_le hS X).1 a, rowEn]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : a = l
  · subst h; simp
  · simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, norm_sub_rev (X a) (X l)]

/-- `d_a = Σ_{l ≠ a} |S_al|² ‖X_l − X_a‖²`. -/
private theorem tm_cRowE_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [tm_cRowE_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

/-- `0 ≤ d_a`. -/
private theorem tm_cRowE_nonneg (S : Matrix κ κ ℂ) (X : κ → F) (a : κ) : 0 ≤ cRowE S X a :=
  Finset.sum_nonneg fun _ _ => by unfold vecYsq; positivity

/-- `D_a = Σ_l |S_al|² (X_l − X_a)` for unitary `S`. -/
private theorem tm_vecD_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ) :
    vecD S X a = ∑ l, ‖S a l‖ ^ 2 • (X l - X a) := by
  have hre : ∀ l, (S a l * conj (S a l)).re = ‖S a l‖ ^ 2 := fun l => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [vecD, vecY, ite_true, hre, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    tm_row_norm hS a, one_smul]

/-- `D_a = Σ_{l ≠ a} |S_al|² (X_l − X_a)`. -/
private theorem tm_vecD_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : vecD S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 • (X l - X a) := by
  rw [tm_vecD_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

omit [Fintype κ] [DecidableEq κ] [InnerProductSpace ℝ F] in
/-- `‖X_l − X_a‖ ≤ √B` from `‖X_l − X_a‖² ≤ B`. -/
private theorem tm_norm_le_sqrt {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B)
    (l a : κ) : ‖X l - X a‖ ≤ Real.sqrt B := by
  have := Real.abs_le_sqrt (hB l a)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- `|D_a| ≤ √B ϖ_a` when all pairwise squared distances are at most `B`. -/
private theorem tm_vecD_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : ‖vecD S X a‖ ≤ Real.sqrt B * cAp S a := by
  rw [tm_vecD_erase hS, tm_cAp_row hS, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (tm_norm_le_sqrt hB l a) (sq_nonneg _)

/-- `d_a ≤ B ϖ_a` when all pairwise squared distances are at most `B`. -/
private theorem tm_cRowE_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : cRowE S X a ≤ B * cAp S a := by
  rw [tm_cRowE_erase hS, tm_cAp_row hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB l a) (sq_nonneg _)

/-- `Σ_a d̂_a ≤ |κ| B` for unitary `S` when all pairwise squared distances are at most `B`. -/
private theorem tm_bound_dg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) : 0 ≤ ∑ a, cRowE S X a ∧
      ∑ a, cRowE S X a ≤ Fintype.card κ * B := by
  refine ⟨Finset.sum_nonneg fun a _ => tm_cRowE_nonneg S X a, ?_⟩
  calc ∑ a, cRowE S X a ≤ ∑ _a : κ, B := Finset.sum_le_sum fun a _ => by
        have h0 : 0 ≤ B := by have := hB a a; simpa using this
        have := tm_cRowE_le hS hB a
        have h1 := tm_cAp_le_one S a
        nlinarith [tm_cAp_nonneg hS a]
    _ = _ := by simp

/-- `0 ≤ V₀(θ) ≤ |κ| B` for unitary `S`, `θ ∈ [0, 1]`. -/
private theorem tm_bound_V0 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV0 𝒜 S X θ ∧ scoreV0 𝒜 S X θ ≤ Fintype.card κ * B := by
  have hterm : ∀ a, 0 ≤ θ a * ‖vecD S X a‖ ^ 2 / cAp S a ∧ θ a * ‖vecD S X a‖ ^ 2 / cAp S a ≤ B := by
    intro a
    have hB0 : 0 ≤ B := by have := hB a a; simpa using this
    have hap := tm_cAp_nonneg hS a
    refine ⟨div_nonneg (mul_nonneg (hθ a).1 (sq_nonneg _)) hap, ?_⟩
    rcases hap.eq_or_lt with h | h
    · rw [← h, div_zero]; exact hB0
    · rw [div_le_iff₀ h]
      have hD := tm_vecD_le hS hB a
      have h2 : ‖vecD S X a‖ ^ 2 ≤ B * cAp S a ^ 2 := by
        calc ‖vecD S X a‖ ^ 2 ≤ (Real.sqrt B * cAp S a) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hD 2
          _ = B * cAp S a ^ 2 := by rw [mul_pow, Real.sq_sqrt hB0]
      have h1 := tm_cAp_le_one S a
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
private theorem tm_cH_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    0 ≤ cH S a c ∧ cH S a c ≤ 1 := by
  have hu : 0 ≤ cU S a c :=
    div_nonneg (sq_nonneg _) (mul_nonneg (tm_cAp_nonneg hS a) (tm_cAp_nonneg hS c))
  unfold cH
  refine ⟨div_nonneg hu (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- `0 ≤ V₁^∧(θ) ≤ |κ| B` for unitary `S`, `θ ∈ [0, 1]`. -/
private theorem tm_bound_V1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV1and 𝒜 S X θ ∧ scoreV1and 𝒜 S X θ ≤ Fintype.card κ * B := by
  have hY : ∀ a c, 0 ≤ vecYsq S X a c := fun a c => by unfold vecYsq; positivity
  have hterm : ∀ a c, 0 ≤ θ a * θ c * cH S a c * vecYsq S X a c ∧
      θ a * θ c * cH S a c * vecYsq S X a c ≤ vecYsq S X a c := fun a c => by
    have h1 := tm_cH_mem hS a c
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
    _ ≤ _ := (tm_bound_dg hS hB).2

end Func

section Meas

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Q : Type*} [MeasurableSpace Q]

private theorem tm_vecY1_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => (vecY (S p) (X p) i k).1 := by
  have h1 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).re :=
    fun l => Complex.measurable_re.comp ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  refine Measurable.sub (Finset.measurable_sum _ fun l _ => (h1 l).smul (hX l)) ?_
  split_ifs
  · exact hX i
  · exact measurable_const

private theorem tm_vecY2_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => (vecY (S p) (X p) i k).2 := by
  have h2 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).im :=
    fun l => Complex.measurable_im.comp ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  exact Finset.measurable_sum _ fun l _ => (h2 l).smul (hX l)

private theorem tm_vecYsq_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => vecYsq (S p) (X p) i k :=
  ((tm_vecY1_meas hS hX i k).norm.pow_const 2).add ((tm_vecY2_meas hS hX i k).norm.pow_const 2)

private theorem tm_cAp_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a : κ) : Measurable fun p => cAp (S p) a :=
  measurable_const.sub ((hS a a).norm.pow_const 2)

private theorem tm_cH_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a c : κ) : Measurable fun p => cH (S p) a c := by
  have hU : Measurable fun p => cU (S p) a c :=
    ((hS a c).norm.pow_const 2).div ((tm_cAp_meas hS a).mul (tm_cAp_meas hS c))
  unfold cH
  exact hU.div (measurable_const.add hU)

private theorem tm_dg_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) :
    Measurable fun p => ∑ a, cRowE (S p) (X p) a :=
  Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ => tm_vecYsq_meas hS hX a c

private theorem tm_V0_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => scoreV0 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV0
  refine Finset.measurable_sum _ fun a _ => ?_
  have hD : Measurable fun p => ‖vecD (S p) (X p) a‖ := (tm_vecY1_meas hS hX a a).norm
  exact ((hθ a).mul (hD.pow_const 2)).div (tm_cAp_meas hS a)

private theorem tm_V1_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => scoreV1and 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV1and
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
    (((hθ a).mul (hθ c)).mul (tm_cH_meas hS a c)).mul (tm_vecYsq_meas hS hX a c)

end Meas

section Sph

/-- `x ↦ f_{R,x}(i)` is continuous. -/
private theorem tm_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := tm_chordVec_cont N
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
private theorem tm_arg_mulVec (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ) (τ : ℝ)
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
private theorem tm_dichotomy {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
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
  rw [tm_arg_mulVec, hloc] at h1x
  rw [tm_arg_mulVec, hloc]
  exact h1x

/-- The state is unitary and symmetric with an invertible argument, or is `1`. -/
private theorem tm_state_cases {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det ∧
      physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ) ∨
      physCopyState H σ τ A y E = 1 := by
  by_cases hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det
  · exact Or.inl ⟨hinv, (tm_state_unitary hH hσ hτ0 hτ1 hinv).1⟩
  · refine Or.inr ?_
    rw [physCopyState, scatMatrix, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hinv]
    simp

end Dich

section Fun

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The three functionals of the Hilbert test (42.14) at a copy matrix `S` with the vector data
`X` and the scores `θ`: `i = 0` is the row energy sum `Σ_a d̂_a`, `i = 1` is `V₀(θ)` and `i = 2`
is `V₁^∧(θ)`. -/
def testMartingale_fun (i : Fin 3) (θ : κ → ℝ) (𝒜 : Finset κ) (S : Matrix κ κ ℂ) (X : κ → F) :
    ℝ :=
  match i with
  | 0 => ∑ a, cRowE S X a
  | 1 => scoreV0 𝒜 S X θ
  | 2 => scoreV1and 𝒜 S X θ

/-- Two unitary matrices that agree off the label `b`, where both have aperture zero, give the
same value of each functional. -/
private theorem tm_fun_dec (i : Fin 3) {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (θ : κ → ℝ) (𝒜 : Finset κ) (X : κ → F) :
    testMartingale_fun i θ 𝒜 P₁ X = testMartingale_fun i θ 𝒜 P₂ X := by
  fin_cases i
  · exact tm_dec_dg h₁ h₂ hb₁ hb₂ he X
  · exact tm_dec_V0 h₁ h₂ hb₁ hb₂ he 𝒜 X θ
  · exact tm_dec_V1 h₁ h₂ hb₁ hb₂ he 𝒜 X θ

/-- `Y = 0` for the identity matrix. -/
private theorem tm_vecY_one (X : κ → F) (a c : κ) : vecY (1 : Matrix κ κ ℂ) X a c = 0 := by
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
private theorem tm_fun_one (i : Fin 3) (θ : κ → ℝ) (𝒜 : Finset κ) (X : κ → F) :
    testMartingale_fun i θ 𝒜 (1 : Matrix κ κ ℂ) X = 0 := by
  have hY : ∀ a c, vecYsq (1 : Matrix κ κ ℂ) X a c = 0 := fun a c => by
    simp [vecYsq, tm_vecY_one]
  have hD : ∀ a, vecD (1 : Matrix κ κ ℂ) X a = 0 := fun a => by
    simp [vecD, tm_vecY_one]
  fin_cases i
  · simp [testMartingale_fun, cRowE, hY]
  · simp [testMartingale_fun, scoreV0, hD]
  · simp [testMartingale_fun, scoreV1and, hY]

/-- The functionals are bounded on unitary matrices when the data lie within squared distance `B`
of each other. -/
private theorem tm_fun_bd (i : Fin 3) {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ testMartingale_fun i θ 𝒜 S X ∧ testMartingale_fun i θ 𝒜 S X ≤ Fintype.card κ * B := by
  fin_cases i
  · exact tm_bound_dg hS hB
  · exact tm_bound_V0 hS hB hθ 𝒜
  · exact tm_bound_V1 hS hB hθ 𝒜

end Fun

section Avg

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The average `∫_x g(x) Ψ_i(S, f_{R,x})` of a functional of the Hilbert test against the
density `g`, with the sphere data `f_{R,x}` at `R = 2^n`, read on the copy labels
(the average of (42.12)). -/
def testMartingale_avg (N : ℕ) [NeZero N] {ncp : ℕ} (n : ℕ) (g : ℝ × ℝ → ℝ) (i : Fin 3)
    (θ : CopyIdx (Site N) ncp → ℝ) (𝒜 : Finset (CopyIdx (Site N) ncp))
    (S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ) : ℝ :=
  ∫ x in torusBox N, g x * testMartingale_fun i θ 𝒜 S
    (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1)

/-- The torus box is measurable. -/
private theorem tm_torusBox_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- The averaged functionals agree for matrices that agree off a decoupled label. -/
private theorem tm_avg_dec (n : ℕ) (g : ℝ × ℝ → ℝ) (i : Fin 3)
    {P₁ P₂ : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (h₁ : P₁ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ)
    (h₂ : P₂ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) {b : CopyIdx (Site N) ncp}
    (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (θ : CopyIdx (Site N) ncp → ℝ)
    (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    testMartingale_avg N n g i θ 𝒜 P₁ = testMartingale_avg N n g i θ 𝒜 P₂ := by
  simp only [testMartingale_avg, tm_fun_dec i h₁ h₂ hb₁ hb₂ he]

/-- Two points of the sphere data are at squared distance at most `64`. -/
private theorem tm_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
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
private theorem tm_avg_bd (i : Fin 3) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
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
    tm_fun_bd i hS (fun l a => tm_sphere_dist hR hn x l.1 a.1) hθ 𝒜
  have hint : Integrable g (volume.restrict (torusBox N)) := by
    by_contra hni
    have := integral_undef hni
    rw [hg.mass] at this
    norm_num at this
  refine ⟨setIntegral_nonneg (tm_torusBox_meas N) fun x _ => mul_nonneg (hg.nonneg x) (hb x).1, ?_⟩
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
private theorem tm_avg_one (n : ℕ) (g : ℝ × ℝ → ℝ) (i : Fin 3)
    (θ : CopyIdx (Site N) ncp → ℝ) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    testMartingale_avg N n g i θ 𝒜 1 = 0 := by
  simp [testMartingale_avg, tm_fun_one]

/-- Joint measurability of the averaged functionals in the parameters of the matrix, the score
and the density. -/
private theorem tm_avg_meas {Q : Type*} [MeasurableSpace Q] (n : ℕ) (i : Fin 3)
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
    (tm_sphereTest_cont N (2 ^ n) l.1).measurable.comp measurable_snd
  have hf : Measurable fun p : Q × (ℝ × ℝ) => g p.1 p.2 * testMartingale_fun i (θ p.1) 𝒜 (S p.1)
      (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) p.2 c.1) := by
    refine hg.mul ?_
    fin_cases i
    · exact tm_dg_meas hS' hX
    · exact tm_V0_meas hS' hX hθ' 𝒜
    · exact tm_V1_meas hS' hX hθ' 𝒜
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

end Avg2

section Phys

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The squared jump rate of the physical frozen functional at a state is at most `K` times the
row energy sum of its copy matrix, given the bound for the copy rate (42.12) when every
argument is invertible; when some argument is singular the state is the identity and every
functional vanishes. -/
private theorem tm_phys_rate {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {ν : Measure ℝ} (hac : ν ≪ volume) (n : ℕ) (g : ℝ × ℝ → ℝ) (K : ℝ)
    (θ : CopyIdx (Site N) ncp → ℝ)
    (hjv : (∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det) →
      ∀ (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (i : Fin 3),
      frSqRate (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A) ν (copyBeta τ ncp)
        (fun 𝒜' S' => testMartingale_avg N n g i θ 𝒜' S')
        (copyMatrix τ A (physCopyState H σ τ A y E)) ≤
      K * testMartingale_avg N n g 0 θ (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
        (copyMatrix τ A (physCopyState H σ τ A y E)))
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (i : Fin 3) :
    physSqRate ν (fun A' y' => testMartingale_avg N n g i θ
        (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A')
        (copyMatrix τ A' (physCopyState H σ τ A' y' E))) A y ≤
      K * testMartingale_avg N n g 0 θ (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
        (copyMatrix τ A (physCopyState H σ τ A y E)) := by
  by_cases hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det
  · rw [tm_phys_sqRate hH hσ hτ0 hτ1 hncp hinv hac (V := fun 𝒜' S' => testMartingale_avg N n g i θ 𝒜' S')
      (fun 𝒜 P₁ P₂ b h1 h2 hb1 hb2 he => tm_avg_dec n g i h1 h2 hb1 hb2 he θ 𝒜) A y]
    exact hjv hinv A y i
  · push Not at hinv
    obtain ⟨A₁, y₁, h₁⟩ := hinv
    have hone : ∀ A' y', physCopyState H σ τ A' y' E = 1 := fun A' y' =>
      ((tm_state_cases hH hσ hτ0 hτ1.le A' y').resolve_left fun h =>
        tm_dichotomy hH hσ hτ0 hτ1.le (A₂ := A') (y₂ := y') h₁ h.1)
    have hc : ∀ A' : Finset (Site N × Fin ncp), copyMatrix τ A' (1 : Matrix (Site N) (Site N) ℂ) =
        1 := fun A' => by simp [copyMatrix]
    simp only [physSqRate, hone, hc, tm_avg_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero, le_refl]

end Phys

section Laws

open ProbabilityTheory Anderson2D.Boundary Anderson2D.Clock

/-- The bump law of any width is a finite measure. -/
private theorem tm_bumpLaw_fin (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := by
    by_cases hw : w = 0
    · simp only [hw, div_zero]; exact integrable_zero _ _ _
    · exact (hi.comp_div hw).div_const w
  exact isFiniteMeasure_withDensity_ofReal hi'.2

/-- The cell law of Lemma 24 is a finite measure. -/
private theorem tm_cell_fin (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) :
    IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have hb : ∀ w, IsFiniteMeasure (bumpLaw w) := tm_bumpLaw_fin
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
private theorem tm_law_marks (e : Experiment) :
    ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := by
  have := tm_cell_fin e.χ e.M e.D₁ e.D₂ e.Db e.cc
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
private theorem tm_arg_cont (e : Experiment) (A : Finset (Fin e.m)) {X : Type*}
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
private theorem tm_state_meas (e : Experiment) (A : Finset (Fin e.m)) (i k : Site e.N)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → e.Sample} {g : X → Fin e.m → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Measurable fun p : X => e.state (f p) A (g p) i k := by
  have hM := tm_arg_cont e A hf hg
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
private theorem tm_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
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
    (tm_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (tm_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

/-- The functions of the entries used for the scores are measurable. -/
private theorem tm_entry_meas {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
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
private theorem tm_copyMatrix_meas {Q : Type*} [MeasurableSpace Q] {ι : Type*} [Fintype ι]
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

section Pattern

open Anderson2D.Clock

open scoped Classical in
/-- The pattern of the visits of a site up to node `k`: zero without a visit, otherwise one more
than the index of the last node `k' ≤ k` with `r(s_{k'})² ≤ e_i(s_{k'})`, cut at `n + 1`. -/
def testMartingale_pat (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (r : ℝ → ℝ) (w : e.Sample)
    (cl : ClockSpace (Fin 1) ng e.m) (k : ℕ) (x : Site e.N) : Fin (ng + 2) :=
  ⟨min (if ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x then
      Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k + 1 else 0) (ng + 1),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The score of a site at node `k` determined by its pattern: zero without a visit, otherwise
`exp (−C₅ (s_k − s_ℓ))` for the last visit `ℓ`. -/
def testMartingale_th {ng : ℕ} {ι : Type*} (gr : GridNodes ng) (C₅ : ℝ) (k : ℕ)
    (p : ι → Fin (ng + 2)) (x : ι) : ℝ :=
  if (p x : ℕ) = 0 then 0 else
    Real.exp (-(C₅ * max 0 (clockTime gr k - clockTime gr ((p x : ℕ) - 1))))

/-- The scores `testMartingale_th` lie in `[0, 1]` for `C₅ ≥ 0`. -/
private theorem tm_th_mem {ng : ℕ} {ι : Type*} (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (k : ℕ)
    (p : ι → Fin (ng + 2)) (x : ι) : 0 ≤ testMartingale_th gr C₅ k p x ∧
      testMartingale_th gr C₅ k p x ≤ 1 := by
  unfold testMartingale_th
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have := mul_nonneg hC₅ (le_max_left (0 : ℝ) (clockTime gr k - clockTime gr ((p x : ℕ) - 1)))
    linarith

/-- The grid score is the score of the pattern. -/
private theorem tm_score_pat (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r : ℝ → ℝ)
    (w : e.Sample) (cl : ClockSpace (Fin 1) ng e.m) {k : ℕ} (hk : k ≤ ng) (x : Site e.N) :
    e.gridScore gr C₅ r (w, cl) k x =
      testMartingale_th gr C₅ k (testMartingale_pat e gr r w cl k) x := by
  classical
  unfold Experiment.gridScore testMartingale_th testMartingale_pat
  by_cases hex : ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
      e.physE (e.state w (clockRung cl k') (clockY cl k')) x
  · have hex' : ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS (w, cl) k') x := hex
    have hle : Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k ≤ k := Nat.findGreatest_le k
    have hmin : min (Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k + 1) (ng + 1) =
        Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k + 1 := min_eq_left (by omega)
    simp only [hex, hex', if_true, hmin, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    rw [max_eq_right (sub_nonneg.2 (tm_time_mono gr hle))]
    rfl
  · have hex' : ¬ ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS (w, cl) k') x := hex
    simp [hex, hex']

end Pattern

section PatternMeas

open Anderson2D.Clock

/-- The fibres of the pattern at node `k` are measurable with respect to the past of node `k`. -/
private theorem tm_pat_fibre (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (r : ℝ → ℝ)
    (w : e.Sample) (k : ℕ) (p : Site e.N → Fin (ng + 2)) :
    MeasurableSet[clockPast (Fin 1) ng e.m k] {cl | testMartingale_pat e gr r w cl k = p} := by
  classical
  have hS : ∀ A i k', Measurable fun y' : Fin e.m → ℝ => e.state w A y' i k' := fun A i k' =>
    tm_state_meas e A i k' (f := fun _ => w) (g := id) continuous_const continuous_id
  have hF : ∀ (x : Site e.N) (_ : Unit) (A : Finset (Fin e.m)),
      Measurable fun y' : Fin e.m → ℝ => e.physE (e.state w A y') x := fun x _ A => by
    have := tm_entry_meas (hS A)
    unfold Experiment.physE
    exact (this.2.1 x).div (this.1 x)
  have hphys : ∀ (x : Site e.N) (k' : ℕ), k' ≤ k → Measurable[clockPast (Fin 1) ng e.m k]
      fun cl : ClockSpace (Fin 1) ng e.m => e.physE (e.state w (clockRung cl k') (clockY cl k')) x :=
    fun x k' hk' => tm_obs_meas (P := Unit) (F := fun _ A y' => e.physE (e.state w A y') x)
      (hF x) (ℓ := fun _ => ()) hk' (by let := clockPast (Fin 1) ng e.m k; exact measurable_const)
  have hx : ∀ x : Site e.N, Measurable[clockPast (Fin 1) ng e.m k]
      fun cl : ClockSpace (Fin 1) ng e.m => testMartingale_pat e gr r w cl k x := by
    intro x
    let := clockPast (Fin 1) ng e.m k
    have hB : ∀ k' ≤ k, MeasurableSet {cl : ClockSpace (Fin 1) ng e.m | r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x} := fun k' hk' =>
      measurableSet_le measurable_const (hphys x k' hk')
    have hex : MeasurableSet {cl : ClockSpace (Fin 1) ng e.m | ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x} := by
      have : {cl : ClockSpace (Fin 1) ng e.m | ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
          e.physE (e.state w (clockRung cl k') (clockY cl k')) x} =
          ⋃ k', ⋃ (_ : k' ≤ k), {cl | r (clockTime gr k') ^ 2 ≤
            e.physE (e.state w (clockRung cl k') (clockY cl k')) x} := by ext; simp
      rw [this]
      exact MeasurableSet.iUnion fun k' => MeasurableSet.iUnion fun hk' => hB k' hk'
    have hfg : Measurable fun cl : ClockSpace (Fin 1) ng e.m => Nat.findGreatest
        (fun k' => r (clockTime gr k') ^ 2 ≤
          e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k :=
      measurable_findGreatest hB
    have hval : Measurable fun cl : ClockSpace (Fin 1) ng e.m =>
        (if ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
          e.physE (e.state w (clockRung cl k') (clockY cl k')) x then
        Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
          e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k + 1 else 0) :=
      Measurable.ite hex (hfg.add_const 1) measurable_const
    exact (measurable_from_nat (f := fun v : ℕ => (⟨min v (ng + 1),
      Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (ng + 2)))).comp hval
  have : {cl : ClockSpace (Fin 1) ng e.m | testMartingale_pat e gr r w cl k = p} =
      ⋂ x, (fun cl : ClockSpace (Fin 1) ng e.m => testMartingale_pat e gr r w cl k x) ⁻¹' {p x} := by
    ext cl; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun x => hx x (measurableSet_singleton _)

end PatternMeas

section WY

open Anderson2D.Clock

/-- The torus Hamiltonian is symmetric. -/
private theorem tm_torusHam_symm (N : ℕ) [NeZero N] (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  have h := physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)
  simpa [physHam] using h

/-- The clock squared rate of a function of the closed labels and their shifts is the copy
squared rate after relabelling. -/
private theorem tm_sqRate_relabel (e : Experiment) (ν : Measure ℝ)
    (Φ : Finset e.Lab → (e.Lab → ℝ) → ℝ) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (s : ℝ) :
    clockSqRate (fun _ => ν) (fun A y _ => Φ (e.closed A) (y ∘ e.lab)) A y s =
      physSqRate ν Φ (e.closed A) (y ∘ e.lab) := by
  unfold clockSqRate physSqRate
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

/-- The `i = 0` functional does not depend on the active set or the scores. -/
private theorem tm_avg_zero {N : ℕ} [NeZero N] {ncp : ℕ} (n : ℕ) (G : ℝ × ℝ → ℝ)
    (θ θ' : CopyIdx (Site N) ncp → ℝ) (𝒜 𝒜' : Finset (CopyIdx (Site N) ncp))
    (S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ) :
    testMartingale_avg N n G 0 θ 𝒜 S = testMartingale_avg N n G 0 θ' 𝒜' S := rfl

/-- The state of every closure pattern is unitary when the strengths are nonnegative. -/
private theorem tm_state_unit (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    e.state w A y' ∈ unitaryGroup (Site e.N) ℂ := by
  rcases tm_state_cases (tm_torusHam_symm e.N w.1) hσ hτ0 hτ1.le (E := e.cc.E)
    (e.closed A) (y' ∘ e.lab) with ⟨-, h⟩ | h
  · exact h
  · show physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (y' ∘ e.lab) e.cc.E ∈ _
    rw [h]; exact one_mem _

/-- The averaged functionals of the state are measurable in the shifts. -/
private theorem tm_F_meas (e : Experiment) (w : e.Sample) (A : Finset (Fin e.m)) (n : ℕ)
    {G : ℝ × ℝ → ℝ} (hG : Measurable G) (i : Fin 3) (θ : CopyIdx (Site e.N) e.ncp → ℝ)
    (𝒜 : Finset (CopyIdx (Site e.N) e.ncp)) :
    Measurable fun y' : Fin e.m → ℝ =>
      testMartingale_avg e.N n G i θ 𝒜 (copyMatrix e.τ (e.closed A) (e.state w A y')) := by
  have hS : ∀ a c, Measurable fun y' : Fin e.m → ℝ =>
      copyMatrix e.τ (e.closed A) (e.state w A y') a c := fun a c =>
    tm_copyMatrix_meas e.τ (e.closed A) (fun i k => tm_state_meas e A i k (f := fun _ => w)
      (g := id) continuous_const continuous_id) a c
  exact tm_avg_meas (Q := Fin e.m → ℝ) n i (g := fun _ => G) (hG.comp measurable_snd) hS
    (θ := fun _ => θ) (fun _ => measurable_const) 𝒜

/-- The averaged functionals of the state are bounded by `|κ| · 64` for scores in `[0, 1]`. -/
private theorem tm_F_bd (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {C₀ L : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : TorusDensity e.N C₀ L G) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N) (i : Fin 3)
    {θ : CopyIdx (Site e.N) e.ncp → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (𝒜 : Finset (CopyIdx (Site e.N) e.ncp)) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    0 ≤ testMartingale_avg e.N n G i θ 𝒜 (copyMatrix e.τ (e.closed A) (e.state w A y')) ∧
      testMartingale_avg e.N n G i θ 𝒜 (copyMatrix e.τ (e.closed A) (e.state w A y')) ≤
        Fintype.card (CopyIdx (Site e.N) e.ncp) * 64 :=
  tm_avg_bd i hG hn (copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (e.closed A)
    (tm_state_unit e hσ hτ0 hτ1 A y')) hθ 𝒜

end WY2

section TmDefs

open Anderson2D.Clock

/-- The bound `|κ| · 64` of the averaged functionals of the Hilbert test. -/
def testMartingale_Fb (e : Experiment) : ℝ := (Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64

/-- The mean over the clocks of the row energy sum of the copy matrix at node `k`, averaged
against the kernel `G`, at the sample `w`. -/
def testMartingale_D (e : Experiment) [IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng) (n : ℕ) (G : ℝ × ℝ → ℝ)
    (k : ℕ) (w : e.Sample) : ℝ :=
  ∫ cl, testMartingale_avg e.N n G 0 (fun _ => 0) ∅
    (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k)))
    ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)

/-- The quantity `Σ_{k<j} (h_k K D_k + 6 m² F² h_k²)` under the square root of the `L¹` bound of
the martingale term. -/
def testMartingale_A (e : Experiment) [IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng) (n : ℕ) (G : ℝ × ℝ → ℝ)
    (K : ℝ) (j : ℕ) (w : e.Sample) : ℝ :=
  ∑ k ∈ Finset.range j, (clockStep gr k * (K * testMartingale_D e gr n G k w) +
    6 * (e.m : ℝ) ^ 2 * testMartingale_Fb e ^ 2 * clockStep gr k ^ 2)

/-- The quantity `Σ_{k<j} 3 m² F h_k²` added to the square root in the `L¹` bound. -/
def testMartingale_C3 (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, 3 * (e.m : ℝ) ^ 2 * testMartingale_Fb e * clockStep gr k ^ 2

/-- The bound (42.12) at the sample `w` for the three functionals against the kernel `G`, with
constant `K`: whenever every argument is invertible, the squared jump rate of the copy matrix is
at most `K` times its row energy sum. -/
def testMartingale_jv (e : Experiment) (n : ℕ) (G : ℝ × ℝ → ℝ) (K : ℝ) (w : e.Sample) : Prop :=
  ∀ θ0 : Site e.N → ℝ, (∀ x, 0 ≤ θ0 x ∧ θ0 x ≤ 1) →
    (∀ (A' : Finset (Site e.N × Fin e.ncp)) (y' : Site e.N × Fin e.ncp → ℝ),
      IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 A' y') (physAbsorb w.2 e.τ A')
        e.cc.E 0).det) →
    ∀ (A : Finset (Site e.N × Fin e.ncp)) (y : Site e.N × Fin e.ncp → ℝ) (i : Fin 3),
    frSqRate (activeCopies (Finset.univ.filter fun x => w.2 x ≠ 0) A) e.shift
      (copyBeta e.τ e.ncp) (fun 𝒜' S' => testMartingale_avg e.N n G i (fun c => θ0 c.1) 𝒜' S')
      (copyMatrix e.τ A (physCopyState (torusHam e.N w.1) w.2 e.τ A y e.cc.E)) ≤
    K * testMartingale_avg e.N n G 0 (fun c => θ0 c.1)
      (activeCopies (Finset.univ.filter fun x => w.2 x ≠ 0) A)
      (copyMatrix e.τ A (physCopyState (torusHam e.N w.1) w.2 e.τ A y e.cc.E))

end TmDefs

section WY3

open Anderson2D.Clock

/-- The row energy sum of the copy matrix at the nodes, against a kernel, is jointly measurable in
the sample and the shifts. -/
private theorem tm_dg_joint (e : Experiment) (n : ℕ) {G : ℝ × ℝ → ℝ} (hG : Measurable G)
    (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed A) (e.state p.1 A p.2)) := by
  have hS : ∀ a c, Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      copyMatrix e.τ (e.closed A) (e.state p.1 A p.2) a c := fun a c =>
    tm_copyMatrix_meas e.τ (e.closed A) (fun i k => tm_state_meas e A i k
      (f := Prod.fst) (g := Prod.snd) continuous_fst continuous_snd) a c
  exact tm_avg_meas (Q := e.Sample × (Fin e.m → ℝ)) n 0 (g := fun _ => G)
    (hG.comp measurable_snd) hS (θ := fun _ => fun _ => 0) (fun _ => measurable_const) ∅

/-- The row energy sum of the copy matrix at node `k` is measurable in the clock for a fixed
sample. -/
private theorem tm_dg_node (e : Experiment) {ng : ℕ} (n : ℕ) {G : ℝ × ℝ → ℝ} (hG : Measurable G)
    (w : e.Sample) (k : ℕ) :
    Measurable fun cl : ClockSpace (Fin 1) ng e.m => testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k))) := by
  have h := tm_grid_meas (e := e) (n := ng) (G := fun w A y' => testMartingale_avg e.N n G 0
    (fun _ => 0) ∅ (copyMatrix e.τ (e.closed A) (e.state w A y'))) (fun A => tm_dg_joint e n hG A) k
  have h2 := h.comp (measurable_prodMk_left (x := w) (α := e.Sample)
    (β := ClockSpace (Fin 1) ng e.m))
  exact h2


/-- The `L¹` bound of the frozen-score martingale term at a fixed sample and centre: it is at most
`(Σ_k (h_k E Γ_k + 6 m² F² h_k²))^{1/2} + Σ_k 3 m² F h_k²`, where `Γ_k` is the constant `K`
times the row energy sum of the copy matrix at node `k` against the kernel `G`. -/
private theorem tm_wy_bound (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (w : e.Sample)
    (hσ : ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hac : e.shift ≪ volume) (n : ℕ) {C₀ L : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : TorusDensity e.N C₀ L G) (hn : (2 : ℝ) ^ n ≤ e.N) {K : ℝ} (hK : 0 ≤ K)
    (hjv : testMartingale_jv e n G K w)
    (i : Fin 3) {j : ℕ} (hj : j ≤ ng) :
    ∫ cl, |e.gridMart gr (fun k ω A y' => testMartingale_avg e.N n G i
          (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j (w, cl)|
        ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) ≤
      Real.sqrt (testMartingale_A e gr n G K j w) + testMartingale_C3 e gr j := by
  have hFb0 : (0 : ℝ) ≤ (Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64 := by positivity
  let F : ℕ → (Site e.N → Fin (ng + 2)) → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ :=
    fun k p A y' => testMartingale_avg e.N n G i (fun c => testMartingale_th gr C₅ k p c.1)
      (activeCopies (Finset.univ.filter fun x : Site e.N => w.2 x ≠ 0) (e.closed A))
      (copyMatrix e.τ (e.closed A) (e.state w A y'))
  have hFm : ∀ k p A, Measurable (F k p A) := fun k p A => tm_F_meas e w A n hG.meas i _ _
  have hFb : ∀ k p A y', |F k p A y'| ≤ (Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64 :=
    fun k p A y' => by
      have := tm_F_bd e hσ hτ0 hτ1 hncp hG hn i (θ := fun c => testMartingale_th gr C₅ k p c.1)
        (fun a => tm_th_mem gr hC₅ k p a.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => w.2 x ≠ 0) (e.closed A)) A y'
      rw [abs_of_nonneg this.1]; exact this.2
  have hℓ : ∀ (k : ℕ) (p : Site e.N → Fin (ng + 2)),
      MeasurableSet[clockPast (Fin 1) ng e.m k] {cl | testMartingale_pat e gr r w cl k = p} :=
    fun k p => tm_pat_fibre e gr r w k p
  let Γ : ℕ → ClockSpace (Fin 1) ng e.m → ℝ := fun k cl =>
    K * testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k)))
  have hΓm : ∀ k, Measurable (Γ k) := fun k => measurable_const.mul (tm_dg_node e n hG.meas w k)
  have hΓb : ∀ k cl, |Γ k cl| ≤ K * ((Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64) :=
    fun k cl => by
      have := tm_F_bd e hσ hτ0 hτ1 hncp hG hn 0 (θ := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
        ∅ (clockRung cl k) (clockY cl k)
      show |K * _| ≤ _
      rw [abs_of_nonneg (mul_nonneg hK this.1)]
      exact mul_le_mul_of_nonneg_left this.2 hK
  have hΓ : ∀ k cl, clockSqRate (fun _ => e.shift)
      (fun A y _ => F k (testMartingale_pat e gr r w cl k) A y) (clockRung cl k) (clockY cl k) 0 ≤
      Γ k cl := by
    intro k cl
    have hrate := tm_phys_rate (tm_torusHam_symm e.N w.1) hσ hτ0 hτ1 hncp hac n G K
      (fun c => testMartingale_th gr C₅ k (testMartingale_pat e gr r w cl k) c.1)
      (hjv (testMartingale_th gr C₅ k (testMartingale_pat e gr r w cl k))
        (fun x => tm_th_mem gr hC₅ k _ x))
      (e.closed (clockRung cl k)) (clockY cl k ∘ e.lab) i
    have hrel := tm_sqRate_relabel e e.shift
      (fun A' y'' => testMartingale_avg e.N n G i
        (fun c => testMartingale_th gr C₅ k (testMartingale_pat e gr r w cl k) c.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => w.2 x ≠ 0) A')
        (copyMatrix e.τ A' (physCopyState (torusHam e.N w.1) w.2 e.τ A' y'' e.cc.E)))
      (clockRung cl k) (clockY cl k) 0
    exact hrel.le.trans (hrate.trans (le_of_eq (congrArg (fun t => K * t) (tm_avg_zero n G _ _ _ _ _))))
  have hmain := tm_mart_L1 (m := e.m) (n := ng) gr e.shift F hFb0 hFm hFb
    (fun k cl => testMartingale_pat e gr r w cl k) hℓ Γ hΓm hΓb hΓ j
  have hconv : Real.sqrt (∑ k ∈ Finset.range j, (clockStep gr k *
        ∫ cl, Γ k cl ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) +
          6 * (e.m : ℝ) ^ 2 * ((Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64) ^ 2 *
            clockStep gr k ^ 2)) +
        ∑ k ∈ Finset.range j, 3 * (e.m : ℝ) ^ 2 * ((Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64) *
          clockStep gr k ^ 2 = Real.sqrt (testMartingale_A e gr n G K j w) + testMartingale_C3 e gr j := by
    unfold testMartingale_A testMartingale_C3 testMartingale_D testMartingale_Fb
    simp only [Γ, integral_const_mul]
  rw [← hconv]
  refine le_trans (le_of_eq ?_) hmain
  refine integral_congr_ae (Filter.Eventually.of_forall fun cl => ?_)
  show |e.gridMart gr _ j (w, cl)| = _
  congr 1
  unfold Experiment.gridMart
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkj : k ≤ ng := (Finset.mem_range.1 hk).le.trans hj
  have hθ : (fun c : CopyIdx (Site e.N) e.ncp => e.gridScore gr C₅ r (w, cl) k c.1) =
      fun c => testMartingale_th gr C₅ k (testMartingale_pat e gr r w cl k) c.1 :=
    funext fun c => tm_score_pat e gr C₅ r w cl hkj c.1
  simp only [hθ]
  rfl

end WY3

section Joint

open Anderson2D.Clock

/-- A function of an extra parameter, the sample and the state at node `k` is measurable on the
product of the parameter space and the grid space. -/
private theorem tm_grid_meas2 (e : Experiment) {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {G : Z → e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hG : ∀ A, Measurable fun p : Z × (e.Sample × (Fin e.m → ℝ)) => G p.1 p.2.1 A p.2.2)
    (k : ℕ) :
    Measurable fun p : Z × e.GridΩ n => G p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) := by
  have hsum : (fun p : Z × e.GridΩ n => G p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k)) =
      fun p => ∑ A : Finset (Fin e.m),
        if clockRung p.2.2 k = A then G p.1 p.2.1 A (clockY p.2.2 k) else 0 := by
    funext p
    rw [Finset.sum_ite_eq Finset.univ (clockRung p.2.2 k) fun A => G p.1 p.2.1 A (clockY p.2.2 k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  have hY : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockY ω k :=
    (tm_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (hY.comp (measurable_snd.comp measurable_snd)))))
    measurable_const
  have hinter : {p : Z × e.GridΩ n | clockRung p.2.2 k = A} =
      (Prod.snd ∘ Prod.snd) ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext p
    simp [Finset.ext_iff]
  rw [hinter]
  refine (measurable_snd.comp measurable_snd) (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (tm_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

/-- The row energy sum of the copy matrix against the kernel `G_{n,y}` is jointly measurable in
the centre `y`, the sample and the shifts. -/
private theorem tm_dgy_joint (e : Experiment) (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (A : Finset (Fin e.m)) :
    Measurable fun p : (ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ)) =>
      testMartingale_avg e.N n (gKer e.N n g p.1) 0 (fun _ => 0) ∅
        (copyMatrix e.τ (e.closed A) (e.state p.2.1 A p.2.2)) := by
  have hS : ∀ a c, Measurable fun p : (ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ)) =>
      copyMatrix e.τ (e.closed A) (e.state p.2.1 A p.2.2) a c := fun a c =>
    tm_copyMatrix_meas e.τ (e.closed A) (fun i k => tm_state_meas e A i k
      (f := fun p : (ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ)) => p.2.1) (g := fun p => p.2.2)
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)) a c
  exact tm_avg_meas (Q := (ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ))) n 0
    (g := fun p => gKer e.N n g p.1) (tm_gKer_meas hg n |>.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hS
    (θ := fun _ => fun _ => 0) (fun _ => measurable_const) ∅

end Joint

section Energy

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- Moving the innermost of three finite sums outwards. -/
private theorem tm_sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

/-- The row energy sum of the copy matrix is the site energy `Σ_{ij} |S_ij|² ‖X_i − X_j‖²`. -/
private theorem tm_copy_energy {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (Site N × Fin ncp)) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (X : Site N → EuclideanSpace ℝ (Fin 5)) :
    ∑ a, cRowE (copyMatrix τ A S) (fun c : CopyIdx (Site N) ncp => X c.1) a =
      ∑ i, ∑ j, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 := by
  have hU := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hk : ∀ u v : EuclideanSpace ℝ (Fin 5), ‖u - v‖ ^ 2 = ∑ k, (u k - v k) ^ 2 := fun u v => by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have h1 : ∀ a : CopyIdx (Site N) ncp,
      cRowE (copyMatrix τ A S) (fun c : CopyIdx (Site N) ncp => X c.1) a =
        ∑ l, ∑ k : Fin 5, ‖copyMatrix τ A S a l‖ ^ 2 * (X a.1 k - X l.1 k) ^ 2 := fun a => by
    rw [tm_cRowE_eq hU]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [norm_sub_rev, hk, Finset.mul_sum]
  have h2 : ∑ a : CopyIdx (Site N) ncp, cRowE (copyMatrix τ A S)
      (fun c : CopyIdx (Site N) ncp => X c.1) a =
      ∑ k : Fin 5, dataEnergy (copyMatrix τ A S) (fun c : CopyIdx (Site N) ncp => X c.1 k) := by
    rw [Finset.sum_congr rfl fun a _ => h1 a, tm_sum_comm3]
    rfl
  have h3 : ∑ i, ∑ j, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 =
      ∑ k : Fin 5, dataEnergy S (fun i : Site N => X i k) := by
    unfold dataEnergy
    have : ∀ i j : Site N, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 =
        ∑ k : Fin 5, ‖S i j‖ ^ 2 * (X i k - X j k) ^ 2 := fun i j => by
      rw [hk, Finset.mul_sum]
    simp only [this]
    exact tm_sum_comm3 (fun i j k => ‖S i j‖ ^ 2 * (X i k - X j k) ^ 2)
  rw [h2, h3]
  exact Finset.sum_congr rfl fun k _ => dataEnergy_copyMatrix hτ0 hτ1.le hncp A S (fun i : Site N => X i k)

end Energy

section Energy2

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- `‖X_i − X_k‖² = r_{ik}²` for the chord data of the sites. -/
private theorem tm_siteVec_sq (N : ℕ) [NeZero N] (i k : Site N) :
    ‖siteVec N i - siteVec N k‖ ^ 2 = chordSq N i k := by
  simp only [siteVec, chordVec, siteEmb, chordSq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The squared distance of two sphere data is integrable over the torus box. -/
private theorem tm_sphere_int {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (i j : Site N) :
    Integrable (fun x => ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2)
      (volume.restrict (torusBox N)) := by
  haveI := tm_box_finite N
  refine Integrable.of_bound (C := 64) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (((tm_sphereTest_cont N R i).sub (tm_sphereTest_cont N R j)).norm.pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact tm_sphere_dist hR hRN x i j

/-- `∫_x Σ_a d̂_a(f_{R,x}) dx ≤ d(S)`: the averaged copy row energy is at most the transmission
energy of the aggregate matrix. -/
private theorem tm_energy_x {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (Site N × Fin ncp)) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) :
    ∫ x in torusBox N, ∑ a, cRowE (copyMatrix τ A S)
      (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) a ≤ transEnergy S := by
  haveI := tm_box_finite N
  obtain ⟨Cp, -, hpair⟩ := sphere_pair
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hint : ∀ i j : Site N, Integrable (fun x => ‖S i j‖ ^ 2 *
      ‖sphereTest N (2 ^ n) x i - sphereTest N (2 ^ n) x j‖ ^ 2) (volume.restrict (torusBox N)) :=
    fun i j => (tm_sphere_int hR hn i j).const_mul _
  simp only [tm_copy_energy hτ0 hτ1 hncp A hS]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  unfold transEnergy
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  have h1 := (hpair N (2 ^ n) hR1 hn i j).1
  have h2 : ∫ x in torusBox N, ‖sphereTest N (2 ^ n) x i - sphereTest N (2 ^ n) x j‖ ^ 2 ≤
      chordSq N i j := by
    refine h1.trans ?_
    refine (min_le_left _ _).trans (le_of_eq ?_)
    exact tm_siteVec_sq N i j
  by_cases hij : i = j
  · subst hij
    have : chordSq N i i = 0 := by rw [← tm_siteVec_sq]; simp
    rw [this] at h2
    have h0 : 0 ≤ ∫ x in torusBox N, ‖sphereTest N (2 ^ n) x i - sphereTest N (2 ^ n) x i‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h3 := le_antisymm h2 h0
    rw [h3, this]; simp
  · have : ‖(S - 1) i j‖ = ‖S i j‖ := by simp [Matrix.sub_apply, Matrix.one_apply_ne hij]
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

end Energy2

section Marg

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The centre integral of the averaged row energy sum is the integral of the row energy sum over
the sphere centres: `∫_y d_{G_{n,y}} dy = ∫_x Σ_a d̂_a(f_{R,x}) dx`. -/
private theorem tm_dg_marg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ N) {Sh : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (hU : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) (θ : CopyIdx (Site N) ncp → ℝ)
    (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    ∫ y in torusBox N, testMartingale_avg N n (gKer N n g y) 0 θ 𝒜 Sh =
      ∫ x in torusBox N, ∑ a, cRowE Sh
        (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) a := by
  haveI := tm_box_finite N
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  set φ : ℝ × ℝ → ℝ := fun x => ∑ a, cRowE Sh
    (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) a with hφ
  have hφm : Measurable φ := by
    have := tm_dg_meas (Q := ℝ × ℝ) (S := fun _ => Sh) (fun a c => measurable_const)
      (X := fun x l => sphereTest N (2 ^ n) x l.1)
      (fun l => (tm_sphereTest_cont N (2 ^ n) l.1).measurable)
    exact this
  have hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ Fintype.card (CopyIdx (Site N) ncp) * 64 := fun x =>
    tm_bound_dg hU (fun l a => tm_sphere_dist hR hn x l.1 a.1)
  have hfm : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g q.1 q.2 * φ q.2 :=
    (tm_gKer_meas hg n).mul (hφm.comp measurable_snd)
  have hint : Integrable (Function.uncurry fun y x : ℝ × ℝ => gKer N n g y x * φ x)
      ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
    refine Integrable.of_bound (C := C₀ / L ^ 2 * (Fintype.card (CopyIdx (Site N) ncp) * 64))
      hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    have h1 := tm_gKer_bound hg n q.1 q.2
    have h2 := hφb q.2
    show ‖gKer N n g q.1 q.2 * φ q.2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
    exact mul_le_mul h1.2 h2.2 h2.1 (le_trans h1.1 h1.2)
  show ∫ y in torusBox N, ∫ x in torusBox N, gKer N n g y x * φ x = ∫ x in torusBox N, φ x
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∫ y in torusBox N, gKer N n g y x * φ x = φ x
  rw [integral_mul_const, tm_gKer_marg hg n x, one_mul]

end Marg

section EnergyNode

open Anderson2D.Clock

/-- The unitary state at a sample with nonnegative strengths, for `τ ≤ 1`. -/
private theorem tm_state_unit' (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    e.state w A y' ∈ unitaryGroup (Site e.N) ℂ := by
  rcases tm_state_cases (tm_torusHam_symm e.N w.1) hσ hτ0 hτ1 (E := e.cc.E)
    (e.closed A) (y' ∘ e.lab) with ⟨-, h⟩ | h
  · exact h
  · show physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (y' ∘ e.lab) e.cc.E ∈ _
    rw [h]; exact one_mem _

/-- At a sample with nonnegative strengths, `0 ≤ d ≤ Σ_{ij} r_ij²`. -/
private theorem tm_trans_bd (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ transEnergy (e.state w A y) ∧
      transEnergy (e.state w A y) ≤ ∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j := by
  have hU := tm_state_unit' e hσ hτ0 hτ1 A y
  have hc : ∀ i j : Site e.N, 0 ≤ chordSq e.N i j := fun i j => by
    rw [← tm_siteVec_sq]; exact sq_nonneg _
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (hc i j), ?_⟩
  unfold transEnergy
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have : chordSq e.N i i = 0 := by rw [← tm_siteVec_sq]; simp
    rw [this]; simp
  · have h1 : ‖(e.state w A y - 1) i j‖ ^ 2 ≤ 1 := by
      have : ‖(e.state w A y - 1) i j‖ = ‖e.state w A y i j‖ := by
        simp [Matrix.sub_apply, Matrix.one_apply_ne hij]
      rw [this]
      calc ‖e.state w A y i j‖ ^ 2 ≤ ∑ c, ‖e.state w A y i c‖ ^ 2 :=
            Finset.single_le_sum (f := fun c => ‖e.state w A y i c‖ ^ 2)
              (fun c _ => sq_nonneg _) (Finset.mem_univ j)
        _ = 1 := tm_row_norm hU i
    nlinarith [hc i j]

/-- `d(S(A, y))` is measurable in the sample and the shifts. -/
private theorem tm_trans_meas (e : Experiment) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) :=
  (tm_entry_meas (fun i k => tm_state_meas e A i k continuous_fst continuous_snd)).2.2

/-- `|∫ G dν^A|` mixed over the closed sets at a time `s ≥ 0` is at most a bound of `G`. -/
private theorem tm_mix_le {m : ℕ} (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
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
private theorem tm_mix_nonneg {m : ℕ} (ν : Fin m → Measure ℝ)
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} (hG : ∀ A y, 0 ≤ G A y) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ clockMix ν G s := by
  unfold clockMix clockWeight
  have : 0 ≤ 1 - Real.exp (-s) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
  exact Finset.sum_nonneg fun A _ => mul_nonneg (by positivity)
    (integral_nonneg fun y => hG A y)

/-- The expected energy at node `k` of the grid: `∫ E_clock d(s_k) d law = V f̄(s_k)`. -/
private theorem tm_energy_node (e : Experiment) [hν : IsProbabilityMeasure e.shift]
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
    tm_grid_meas e (G := fun w A y => transEnergy (e.state w A y)) (tm_trans_meas e) k
  have h1 : ∀ᵐ w ∂e.law, ∀ ω' : ClockSpace (Fin 1) n e.m,
      ‖transEnergy (e.state w (clockRung ω' k) (clockY ω' k))‖ ≤
        (∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j) := by
    filter_upwards [hlaw] with w hw ω'
    have := tm_trans_bd e hw hτ0 hτ1 (clockRung ω' k) (clockY ω' k)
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
    · exact (tm_entry_meas (fun i k => tm_state_meas e A i k (f := fun _ => w) (g := id)
        continuous_const continuous_id)).2.2
    · have := tm_trans_bd e hw hτ0 hτ1 A y
      rw [abs_of_nonneg this.1]; exact this.2
  rw [integral_congr_ae hw]
  unfold Experiment.energy Experiment.mean
  have hN : ((e.N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne e.N))
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- `𝔣 ≥ 0` and `f̄(s) ≤ 𝔣` on `[0, T]` (§42.3.1). -/
private theorem tm_fsup (e : Experiment) [hν : IsProbabilityMeasure e.shift]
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
      refine ⟨tm_mix_nonneg _ (fun A y => (tm_trans_bd e hw hτ0 hτ1 A y).1) hs, ?_⟩
      rw [Real.norm_eq_abs]
      refine tm_mix_le _ (fun A y => ?_) hs
      have := tm_trans_bd e hw hτ0 hτ1 A y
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

section DLem

open Anderson2D.Clock

/-- The clock mean `D_k` of the row energy sum is jointly measurable in the centre and the
sample. -/
private theorem tm_D_meas (e : Experiment) [IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.Sample => testMartingale_D e gr n (gKer e.N n g p.1) k p.2 := by
  have h := tm_grid_meas2 e (n := ng) (G := fun y w A y' => testMartingale_avg e.N n
    (gKer e.N n g y) 0 (fun _ => 0) ∅ (copyMatrix e.τ (e.closed A) (e.state w A y')))
    (fun A => tm_dgy_joint e n hg A) k
  have hrearr : Measurable fun q : ((ℝ × ℝ) × e.Sample) × ClockSpace (Fin 1) ng e.m =>
      (q.1.1, (q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h2 := h.comp hrearr
  exact (h2.stronglyMeasurable.integral_prod_right'
    (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)).measurable

/-- For a sample with nonnegative strengths, `0 ≤ D_k ≤ F`. -/
private theorem tm_D_bd (e : Experiment) [IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) {n : ℕ} {C₀ L : ℝ} {G : ℝ × ℝ → ℝ} (hG : TorusDensity e.N C₀ L G)
    (hn : (2 : ℝ) ^ n ≤ e.N) (k : ℕ) :
    0 ≤ testMartingale_D e gr n G k w ∧ testMartingale_D e gr n G k w ≤ testMartingale_Fb e := by
  have hb : ∀ cl : ClockSpace (Fin 1) ng e.m, 0 ≤ testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k))) ∧
      testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k))) ≤
        testMartingale_Fb e := fun cl =>
    tm_F_bd e hσ hτ0 hτ1 hncp hG hn 0 (θ := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) ∅
      (clockRung cl k) (clockY cl k)
  refine ⟨integral_nonneg fun cl => (hb cl).1, ?_⟩
  have := norm_integral_le_of_norm_le_const
    (μ := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)
    (f := fun cl : ClockSpace (Fin 1) ng e.m => testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k))))
    (C := testMartingale_Fb e)
    (Filter.Eventually.of_forall fun cl => by
      rw [Real.norm_of_nonneg (hb cl).1]; exact (hb cl).2)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

end DLem

section Step1

open Anderson2D.Clock

/-- `√a ≤ (a/λ + λ)/2` for `a ≥ 0`, `λ > 0`. -/
private theorem tm_amgm {a : ℝ} (ha : 0 ≤ a) {l : ℝ} (hl : 0 < l) :
    Real.sqrt a ≤ (a / l + l) / 2 := by
  have h1 := Real.sq_sqrt ha
  have h2 : 0 ≤ (Real.sqrt a - l) ^ 2 := sq_nonneg _
  rw [div_add' _ _ _ hl.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith [h1, h2]

/-- The steps `h_k` are nonnegative, so `C₃ ≥ 0`. -/
private theorem tm_C3_nonneg (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (j : ℕ) :
    0 ≤ testMartingale_C3 e gr j := by
  unfold testMartingale_C3 testMartingale_Fb
  exact Finset.sum_nonneg fun k _ => by
    have := tm_step_nonneg gr k
    positivity

/-- `A ≥ 0` at a sample with nonnegative strengths, for `K ≥ 0`. -/
private theorem tm_A_nonneg (e : Experiment) [IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) {n : ℕ} {C₀ L : ℝ} {G : ℝ × ℝ → ℝ} (hG : TorusDensity e.N C₀ L G)
    (hn : (2 : ℝ) ^ n ≤ e.N) {K : ℝ} (hK : 0 ≤ K) (j : ℕ) :
    0 ≤ testMartingale_A e gr n G K j w ∧
      testMartingale_A e gr n G K j w ≤ ∑ k ∈ Finset.range j,
        (clockStep gr k * (K * testMartingale_Fb e) +
          6 * (e.m : ℝ) ^ 2 * testMartingale_Fb e ^ 2 * clockStep gr k ^ 2) := by
  unfold testMartingale_A
  refine ⟨Finset.sum_nonneg fun k _ => ?_, Finset.sum_le_sum fun k _ => ?_⟩
  · have h1 := tm_step_nonneg gr k
    have h2 := (tm_D_bd e gr hσ hτ0 hτ1 hncp hG hn k).1
    positivity
  · have h1 := tm_step_nonneg gr k
    have h2 := (tm_D_bd e gr hσ hτ0 hτ1 hncp hG hn k).2
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK) h1
    linarith

end Step1

section Step1b

open Anderson2D.Clock

/-- For a fixed centre, the mean of the martingale term over the grid law is at most the
sample mean of the Young-type bound `(A/λ + λ)/2 + C₃`. -/
private theorem tm_step1 (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hac : e.shift ≪ volume) {ng : ℕ} (gr : GridNodes ng)
    {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) {K : ℝ} (hK : 0 ≤ K)
    (hjv : ∀ᵐ w ∂e.law, ∀ y : ℝ × ℝ, testMartingale_jv e n (gKer e.N n g y) K w)
    (i : Fin 3) {j : ℕ} (hj : j ≤ ng) {l : ℝ} (hl : 0 < l) (y : ℝ × ℝ) :
    ∫ ω, |e.gridMart gr (fun k ω A y' => testMartingale_avg e.N n (gKer e.N n g y) i
          (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω| ∂(e.gridLaw hν gr) ≤
      ∫ w, ((testMartingale_A e gr n (gKer e.N n g y) K j w / l + l) / 2 +
        testMartingale_C3 e gr j) ∂e.law := by
  have hgy := tm_gKer_density hg n y
  set Ψ : e.Sample → ℝ := fun w => (testMartingale_A e gr n (gKer e.N n g y) K j w / l + l) / 2 +
    testMartingale_C3 e gr j with hΨ
  have hC3 := tm_C3_nonneg e gr j
  have hΨm : Measurable Ψ := by
    have hD : ∀ k, Measurable fun w : e.Sample => testMartingale_D e gr n (gKer e.N n g y) k w :=
      fun k => (tm_D_meas e gr n hg k).comp (measurable_prodMk_left (x := y))
    have hA : Measurable fun w : e.Sample => testMartingale_A e gr n (gKer e.N n g y) K j w := by
      unfold testMartingale_A
      exact Finset.measurable_sum _ fun k _ =>
        (measurable_const.mul (measurable_const.mul (hD k))).add measurable_const
    exact ((hA.div_const l).add_const l |>.div_const 2).add_const _
  set Amax := ∑ k ∈ Finset.range j, (clockStep gr k * (K * testMartingale_Fb e) +
    6 * (e.m : ℝ) ^ 2 * testMartingale_Fb e ^ 2 * clockStep gr k ^ 2) with hAmax
  have hΨ0 : ∀ᵐ w ∂e.law, 0 ≤ Ψ w ∧ Ψ w ≤ (Amax / l + l) / 2 + testMartingale_C3 e gr j := by
    filter_upwards [hlaw] with w hw
    have hA := tm_A_nonneg e gr hw hτ0 hτ1 hncp hgy hn hK j
    refine ⟨by simp only [hΨ]; have := hA.1; positivity, ?_⟩
    simp only [hΨ]
    have : testMartingale_A e gr n (gKer e.N n g y) K j w / l ≤ Amax / l :=
      div_le_div_of_nonneg_right hA.2 hl.le
    linarith
  have hΨi : Integrable Ψ e.law := by
    refine Integrable.of_bound (C := (Amax / l + l) / 2 + testMartingale_C3 e gr j)
      hΨm.aestronglyMeasurable ?_
    filter_upwards [hΨ0] with w hw
    rw [Real.norm_of_nonneg hw.1]; exact hw.2
  by_cases hI : Integrable (fun ω : e.GridΩ ng => |e.gridMart gr (fun k ω A y' =>
      testMartingale_avg e.N n (gKer e.N n g y) i (fun c => e.gridScore gr C₅ r ω k c.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
        (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω|) (e.gridLaw hν gr)
  · have hgl : e.gridLaw hν gr =
        e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
    rw [hgl] at hI ⊢
    rw [integral_prod _ hI]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => integral_nonneg
      fun cl => abs_nonneg _) hΨi ?_
    filter_upwards [hlaw, hjv] with w hw hjw
    have hmain := tm_wy_bound e gr hC₅ r w hw hτ0 hτ1 hncp hac n hgy hn hK (hjw y) i hj
    refine hmain.trans ?_
    have hA := (tm_A_nonneg e gr hw hτ0 hτ1 hncp hgy hn hK j).1
    have := tm_amgm hA hl
    show _ ≤ (testMartingale_A e gr n (gKer e.N n g y) K j w / l + l) / 2 +
      testMartingale_C3 e gr j
    linarith
  · rw [integral_undef hI]
    exact integral_nonneg_of_ae (hΨ0.mono fun w hw => hw.1)

end Step1b

section Step2

open Anderson2D.Clock

/-- The transmission energy at node `k` is measurable in the clock, at a fixed sample. -/
private theorem tm_trans_clock_meas (e : Experiment) {ng : ℕ} (w : e.Sample) (k : ℕ) :
    Measurable fun cl : ClockSpace (Fin 1) ng e.m =>
      transEnergy (e.state w (clockRung cl k) (clockY cl k)) := by
  have h := tm_grid_meas e (n := ng) (G := fun w A y => transEnergy (e.state w A y))
    (tm_trans_meas e) k
  have h2 := h.comp (measurable_prodMk_left (x := w) (α := e.Sample)
    (β := ClockSpace (Fin 1) ng e.m))
  exact h2

/-- For a fixed sample with nonnegative strengths, the centre integral of `D_k` is at most the
clock mean of the transmission energy at node `k`. -/
private theorem tm_Dy (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) {n : ℕ} {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hn : (2 : ℝ) ^ n ≤ e.N) (k : ℕ) :
    ∫ y in torusBox e.N, testMartingale_D e gr n (gKer e.N n g y) k w ≤
      ∫ cl, transEnergy (e.state w (clockRung cl k) (clockY cl k))
        ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := by
  haveI := tm_box_finite e.N
  set H : (ℝ × ℝ) → ClockSpace (Fin 1) ng e.m → ℝ := fun y cl =>
    testMartingale_avg e.N n (gKer e.N n g y) 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k)))
    with hH
  have hHm : Measurable fun q : (ℝ × ℝ) × ClockSpace (Fin 1) ng e.m => H q.1 q.2 := by
    have h := tm_grid_meas2 e (n := ng) (G := fun y w A y' => testMartingale_avg e.N n
      (gKer e.N n g y) 0 (fun _ => 0) ∅ (copyMatrix e.τ (e.closed A) (e.state w A y')))
      (fun A => tm_dgy_joint e n hg A) k
    have h2 := h.comp (f := fun q : (ℝ × ℝ) × ClockSpace (Fin 1) ng e.m => (q.1, (w, q.2)))
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact h2
  have hHb : ∀ y cl, 0 ≤ H y cl ∧ H y cl ≤ testMartingale_Fb e := fun y cl =>
    tm_F_bd e hσ hτ0 hτ1 hncp (tm_gKer_density hg n y) hn 0 (θ := fun _ => 0)
      (fun _ => ⟨le_rfl, zero_le_one⟩) ∅ (clockRung cl k) (clockY cl k)
  have hint : Integrable (Function.uncurry H) ((volume.restrict (torusBox e.N)).prod
      (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) := by
    refine Integrable.of_bound (C := testMartingale_Fb e) hHm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    show ‖H q.1 q.2‖ ≤ _
    rw [Real.norm_of_nonneg (hHb q.1 q.2).1]; exact (hHb q.1 q.2).2
  have hswap := integral_integral_swap hint
  show ∫ y in torusBox e.N, ∫ cl, H y cl ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)
    ≤ _
  rw [hswap]
  have hTm := tm_trans_clock_meas e (ng := ng) w k
  have hTi : Integrable (fun cl : ClockSpace (Fin 1) ng e.m =>
      transEnergy (e.state w (clockRung cl k) (clockY cl k)))
      (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := by
    refine Integrable.of_bound (C := ∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j)
      hTm.aestronglyMeasurable (Filter.Eventually.of_forall fun cl => ?_)
    have := tm_trans_bd e hσ hτ0 hτ1.le (clockRung cl k) (clockY cl k)
    rw [Real.norm_of_nonneg this.1]; exact this.2
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun cl =>
    integral_nonneg fun y => (hHb y cl).1) hTi (Filter.Eventually.of_forall fun cl => ?_)
  have hU := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (e.closed (clockRung cl k))
    (tm_state_unit e hσ hτ0 hτ1 (clockRung cl k) (clockY cl k))
  have h1 := tm_dg_marg hg hn hU (fun _ => 0) ∅
  have h2 := tm_energy_x hτ0 hτ1 hncp (e.closed (clockRung cl k))
    (tm_state_unit e hσ hτ0 hτ1 (clockRung cl k) (clockY cl k)) hn
  exact h1.le.trans h2

end Step2

section Step3

open Anderson2D.Clock

/-- The centre and sample integral of `D_k` is at most `V 𝔣` (the sample mean of the energy). -/
private theorem tm_Dint (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {ng : ℕ} (gr : GridNodes ng) {n : ℕ} {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) {T : ℝ}
    (hT : 0 ≤ T) (hfit : clockTime gr ng = T) {k : ℕ} (hk : k ≤ ng) :
    ∫ y in torusBox e.N, ∫ w, testMartingale_D e gr n (gKer e.N n g y) k w ∂e.law ≤
      (e.N : ℝ) ^ 2 * e.fsup T := by
  haveI := tm_box_finite e.N
  have hDm := tm_D_meas e gr n hg k
  have hint : Integrable (Function.uncurry fun (y : ℝ × ℝ) (w : e.Sample) =>
      testMartingale_D e gr n (gKer e.N n g y) k w)
      ((volume.restrict (torusBox e.N)).prod e.law) := by
    refine Integrable.of_bound (C := testMartingale_Fb e) hDm.aestronglyMeasurable ?_
    have hae : ∀ᵐ w ∂e.law, ∀ y : ℝ × ℝ,
        ‖testMartingale_D e gr n (gKer e.N n g y) k w‖ ≤ testMartingale_Fb e := by
      filter_upwards [hlaw] with w hw y
      have := tm_D_bd e gr hw hτ0 hτ1 hncp (tm_gKer_density hg n y) hn k
      rw [Real.norm_of_nonneg this.1]; exact this.2
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
      (ν := e.law)).ae hae] with q hq
    exact hq q.1
  rw [integral_integral_swap hint]
  have hnode := tm_energy_node e hlaw hτ0 hτ1.le gr k
  have hfs := tm_fsup e hlaw hτ0 hτ1.le hT
  have hk0 := tm_time_nonneg gr k
  have hkT : clockTime gr k ≤ T := hfit ▸ tm_time_mono gr hk
  calc _ ≤ ∫ w, (∫ cl, transEnergy (e.state w (clockRung cl k) (clockY cl k))
        ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) ∂e.law := by
        refine integral_mono_of_nonneg ?_ hnode.2.1 ?_
        · filter_upwards [hlaw] with w hw
          exact integral_nonneg fun y =>
            (tm_D_bd e gr hw hτ0 hτ1 hncp (tm_gKer_density hg n y) hn k).1
        · filter_upwards [hlaw] with w hw
          exact tm_Dy e gr hw hτ0 hτ1 hncp hg hn k
    _ = (e.N : ℝ) ^ 2 * e.energy (clockTime gr k) := hnode.2.2
    _ ≤ (e.N : ℝ) ^ 2 * e.fsup T :=
        mul_le_mul_of_nonneg_left (hfs.2 _ ⟨hk0, hkT⟩) (by positivity)

end Step3

section Global

open Anderson2D.Clock

/-- The torus box has area `N²`. -/
private theorem tm_box_vol (N : ℕ) :
    (volume.restrict (torusBox N)).real Set.univ = (N : ℝ) ^ 2 := by
  rw [measureReal_def, Measure.restrict_apply_univ, torusBox, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico]
  simp [← ENNReal.ofReal_mul, sq]

/-- `D_k` is integrable on the product of the box and the law. -/
private theorem tm_D_int (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {ng : ℕ} (gr : GridNodes ng) {n : ℕ} {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) (k : ℕ) :
    Integrable (fun p : (ℝ × ℝ) × e.Sample => testMartingale_D e gr n (gKer e.N n g p.1) k p.2)
      ((volume.restrict (torusBox e.N)).prod e.law) := by
  haveI := tm_box_finite e.N
  refine Integrable.of_bound (C := testMartingale_Fb e) (tm_D_meas e gr n hg k).aestronglyMeasurable ?_
  have hae : ∀ᵐ w ∂e.law, ∀ y : ℝ × ℝ,
      ‖testMartingale_D e gr n (gKer e.N n g y) k w‖ ≤ testMartingale_Fb e := by
    filter_upwards [hlaw] with w hw y
    have := tm_D_bd e gr hw hτ0 hτ1 hncp (tm_gKer_density hg n y) hn k
    rw [Real.norm_of_nonneg this.1]; exact this.2
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
    (ν := e.law)).ae hae] with q hq
  exact hq q.1

/-- The mean over the centre, the sample and the clocks of the martingale term of the Hilbert test
is at most the Young-type bound `((K 𝔣 T + c₂) / λ + λ) / 2 + c₃`, for every `λ > 0`. -/
private theorem tm_global (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hmass : e.law.real Set.univ ≤ 1)
    (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hac : e.shift ≪ volume) {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ)
    (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N)
    {K : ℝ} (hK : 0 ≤ K)
    (hjv : ∀ᵐ w ∂e.law, ∀ y : ℝ × ℝ, testMartingale_jv e n (gKer e.N n g y) K w)
    (i : Fin 3) {j : ℕ} (hj : j ≤ ng) {T : ℝ} (hT : 0 ≤ T) (hfit : clockTime gr ng = T)
    {l : ℝ} (hl : 0 < l) :
    e.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e.gridMart gr (fun k ω A y' =>
        testMartingale_avg e.N n (gKer e.N n g y) i (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω|) ≤
      ((K * T * e.fsup T + ∑ k ∈ Finset.range j,
        6 * (e.m : ℝ) ^ 2 * testMartingale_Fb e ^ 2 * clockStep gr k ^ 2) / l + l) / 2 +
        testMartingale_C3 e gr j := by
  haveI := tm_box_finite e.N
  have hC3 := tm_C3_nonneg e gr j
  have hFb : 0 ≤ testMartingale_Fb e := by unfold testMartingale_Fb; positivity
  set c₂ : ℝ := ∑ k ∈ Finset.range j,
    6 * (e.m : ℝ) ^ 2 * testMartingale_Fb e ^ 2 * clockStep gr k ^ 2 with hc₂
  have hc₂0 : 0 ≤ c₂ := Finset.sum_nonneg fun k _ => by
    have := tm_step_nonneg gr k
    positivity
  set Cst : ℝ := (c₂ / l + l) / 2 + testMartingale_C3 e gr j with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  set a : ℕ → ℝ := fun k => clockStep gr k * K / (2 * l) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := tm_step_nonneg gr k
    simp only [ha]; positivity
  set D : ℕ → (ℝ × ℝ) × e.Sample → ℝ := fun k p =>
    testMartingale_D e gr n (gKer e.N n g p.1) k p.2 with hD
  set Ψ : (ℝ × ℝ) → e.Sample → ℝ := fun y w =>
    (testMartingale_A e gr n (gKer e.N n g y) K j w / l + l) / 2 +
      testMartingale_C3 e gr j with hΨ
  have hΨeq : ∀ p : (ℝ × ℝ) × e.Sample, Ψ p.1 p.2 =
      (∑ k ∈ Finset.range j, a k * D k p) + Cst := by
    intro p
    have hA : testMartingale_A e gr n (gKer e.N n g p.1) K j p.2 =
        (∑ k ∈ Finset.range j, clockStep gr k * (K * D k p)) + c₂ := by
      unfold testMartingale_A
      rw [Finset.sum_add_distrib]
    have hB : ∑ k ∈ Finset.range j, a k * D k p =
        (∑ k ∈ Finset.range j, clockStep gr k * (K * D k p)) / (2 * l) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ha]
      field_simp
    show (testMartingale_A e gr n (gKer e.N n g p.1) K j p.2 / l + l) / 2 +
      testMartingale_C3 e gr j = _
    rw [hA, hB]
    generalize (∑ k ∈ Finset.range j, clockStep gr k * (K * D k p)) = S
    simp only [hCst]
    field_simp
    ring
  set P := (volume.restrict (torusBox e.N)).prod e.law with hP
  have hΨi : Integrable (fun p : (ℝ × ℝ) × e.Sample => Ψ p.1 p.2) P := by
    have : (fun p : (ℝ × ℝ) × e.Sample => Ψ p.1 p.2) =
        fun p => (∑ k ∈ Finset.range j, a k * D k p) + Cst := funext hΨeq
    rw [this]
    exact (integrable_finsetSum _ fun k _ =>
      (tm_D_int e hlaw hτ0 hτ1 hncp gr hg hn k).const_mul (a k)).add (integrable_const _)
  have hJint : Integrable (fun y : ℝ × ℝ => ∫ w, Ψ y w ∂e.law)
      (volume.restrict (torusBox e.N)) := hΨi.integral_prod_left
  have hIJ : ∀ y : ℝ × ℝ, ∫ ω, |e.gridMart gr (fun k ω A y' =>
        testMartingale_avg e.N n (gKer e.N n g y) i (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω| ∂(e.gridLaw hν gr) ≤
      ∫ w, Ψ y w ∂e.law := fun y =>
    tm_step1 e hlaw hτ0 hτ1 hncp hac gr hC₅ r n hg hn hK hjv i hj hl y
  have hmono := integral_mono_of_nonneg (μ := volume.restrict (torusBox e.N))
    (f := fun y : ℝ × ℝ => ∫ ω, |e.gridMart gr (fun k ω A y' =>
        testMartingale_avg e.N n (gKer e.N n g y) i (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω| ∂(e.gridLaw hν gr))
    (Filter.Eventually.of_forall fun y => integral_nonneg fun ω => abs_nonneg _) hJint
    (Filter.Eventually.of_forall hIJ)
  have hPint : ∫ y in torusBox e.N, ∫ w, Ψ y w ∂e.law = ∫ p, Ψ p.1 p.2 ∂P :=
    (integral_prod (fun p : (ℝ × ℝ) × e.Sample => Ψ p.1 p.2) hΨi).symm
  have hPuniv : P.real Set.univ = (e.N : ℝ) ^ 2 * e.law.real Set.univ := by
    have h := Measure.prod_prod (μ := volume.restrict (torusBox e.N)) (ν := e.law)
      Set.univ Set.univ
    rw [Set.univ_prod_univ] at h
    rw [measureReal_def, hP, h, ENNReal.toReal_mul, ← tm_box_vol e.N]
    rfl
  have hsum : ∫ p, Ψ p.1 p.2 ∂P =
      (∑ k ∈ Finset.range j, a k * ∫ p, D k p ∂P) + Cst * P.real Set.univ := by
    have : (fun p : (ℝ × ℝ) × e.Sample => Ψ p.1 p.2) =
        fun p => (∑ k ∈ Finset.range j, a k * D k p) + Cst := funext hΨeq
    rw [this, integral_add (integrable_finsetSum _ fun k _ =>
      (tm_D_int e hlaw hτ0 hτ1 hncp gr hg hn k).const_mul (a k)) (integrable_const _),
      integral_finsetSum _ fun k _ => (tm_D_int e hlaw hτ0 hτ1 hncp gr hg hn k).const_mul (a k),
      integral_const, smul_eq_mul]
    simp only [integral_const_mul]
    ring
  have hDk : ∀ k ∈ Finset.range j, ∫ p, D k p ∂P ≤ (e.N : ℝ) ^ 2 * e.fsup T := fun k hk => by
    have h := tm_Dint e hlaw hτ0 hτ1 hncp gr hg hn hT hfit
      (Nat.le_of_lt ((Finset.mem_range.1 hk).trans_le hj))
    rw [hP, integral_prod _ (tm_D_int e hlaw hτ0 hτ1 hncp gr hg hn k)]
    exact h
  have hfs := tm_fsup e hlaw hτ0 hτ1.le hT
  have hN2 : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have := Nat.cast_pos (α := ℝ).2 (NeZero.pos e.N); positivity
  have hlaw0 : 0 ≤ e.law.real Set.univ := measureReal_nonneg
  have hsteps : ∑ k ∈ Finset.range j, clockStep gr k ≤ T := by
    have h0 : clockTime gr 0 = 0 := by
      simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
    have := tm_sum_step gr (Nat.zero_le j)
    rw [← Finset.range_eq_Ico, h0, sub_zero] at this
    rw [this]
    exact hfit ▸ tm_time_mono gr hj
  have hsuma : ∑ k ∈ Finset.range j, a k ≤ K * T / (2 * l) := by
    simp only [ha]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    calc _ ≤ T * K := mul_le_mul_of_nonneg_right hsteps hK
      _ = K * T := mul_comm _ _
  have hfin1 : ∫ p, Ψ p.1 p.2 ∂P ≤ (e.N : ℝ) ^ 2 * (K * T * e.fsup T / (2 * l) + Cst) := by
    rw [hsum, hPuniv]
    have h1 : ∑ k ∈ Finset.range j, a k * ∫ p, D k p ∂P ≤
        ∑ k ∈ Finset.range j, a k * ((e.N : ℝ) ^ 2 * e.fsup T) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hDk k hk) (ha0 k)
    rw [← Finset.sum_mul] at h1
    have h2 : (∑ k ∈ Finset.range j, a k) * ((e.N : ℝ) ^ 2 * e.fsup T) ≤
        K * T / (2 * l) * ((e.N : ℝ) ^ 2 * e.fsup T) :=
      mul_le_mul_of_nonneg_right hsuma (mul_nonneg hN2.le hfs.1)
    have h3 : Cst * ((e.N : ℝ) ^ 2 * e.law.real Set.univ) ≤ Cst * (e.N : ℝ) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_left hmass hN2.le]) hCst0
    have h4 : K * T / (2 * l) * ((e.N : ℝ) ^ 2 * e.fsup T) =
        (e.N : ℝ) ^ 2 * (K * T * e.fsup T / (2 * l)) := by ring
    nlinarith
  unfold Experiment.cAvg
  simp only [Set.indicator_univ]
  rw [inv_mul_le_iff₀ hN2]
  refine hmono.trans ?_
  rw [hPint]
  refine hfin1.trans (le_of_eq ?_)
  simp only [hCst]
  field_simp
  ring

end Global

section ShiftLaws

open ProbabilityTheory

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem tm_chi_mem {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- The Cauchy law of scale `b ≠ 0` centred at `0` charges every interval `[-t, t]`, `t > 0`. -/
private theorem tm_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) {b : ℝ≥0} (hb : b ≠ 0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
    (measurable_cauchyPDF 0 b).aemeasurable]
  have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro _
    rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact cauchyPDF_pos 0 hb x
  rw [this, Real.volume_Icc]
  simp [ht]

/-- The law (37.3) with cutoff `A > 0` and scale `b ≠ 0` is a probability measure. -/
private theorem tm_shiftLaw_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) {b : ℝ≥0}
    (hb : b ≠ 0) : IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(A / 2)) (A / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact tm_cauchy_Icc_ne (by linarith) hb h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (tm_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- `χ(y/A) = χ(y/|A|)`: the law (37.3) depends on `|A|` only. -/
private theorem tm_shiftLaw_abs {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    shiftLaw χ A b = shiftLaw χ |A| b := by
  rcases abs_choice A with h | h
  · rw [h]
  · rw [h]
    have : (fun y : ℝ => ENNReal.ofReal (χ (y / A))) = fun y => ENNReal.ofReal (χ (y / -A)) := by
      funext y; rw [div_neg, hχ.1]
    unfold shiftLaw
    simp only [this]

/-- With cutoff `0` the law (37.3) is the Cauchy law. -/
private theorem tm_shiftLaw_zero {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (b : ℝ≥0) :
    shiftLaw χ 0 b = cauchyMeasure 0 b := by
  unfold shiftLaw
  simp only [div_zero, hχ.2.2.2.1 0 (by norm_num), ENNReal.ofReal_one]
  rw [show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one, measure_univ, inv_one,
    one_smul]

end ShiftLaws

section Limit

open ProbabilityTheory Filter Topology

/-- The truncated law (37.3) integrates `F` as `(∫ χ(z/Λ) dC)⁻¹ ∫ χ(z/Λ) F dC` against the
Cauchy law `C`. -/
private theorem tm_shift_integral {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (b : ℝ≥0) (Λ : ℝ)
    (F : ℝ → ℝ) :
    ∫ z, F z ∂(shiftLaw χ Λ b) =
      (∫ z, χ (z / Λ) ∂(cauchyMeasure 0 b))⁻¹ *
        ∫ z, χ (z / Λ) * F z ∂(cauchyMeasure 0 b) := by
  obtain ⟨K, hK⟩ := hχ.2.1
  have hcont : Continuous χ := hK.continuous
  have hmeas : Measurable fun z : ℝ => ENNReal.ofReal (χ (z / Λ)) :=
    ENNReal.measurable_ofReal.comp (hcont.measurable.comp (measurable_id.div_const Λ))
  have hlt : ∀ᵐ z ∂(cauchyMeasure 0 b), ENNReal.ofReal (χ (z / Λ)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have key : ∀ g : ℝ → ℝ, ∫ z, g z ∂((cauchyMeasure 0 b).withDensity
      fun z => ENNReal.ofReal (χ (z / Λ))) = ∫ z, χ (z / Λ) * g z ∂(cauchyMeasure 0 b) := by
    intro g
    rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [ENNReal.toReal_ofReal (tm_chi_mem hχ _).1, smul_eq_mul]
  unfold shiftLaw
  simp only
  rw [integral_smul_measure, key F, ENNReal.toReal_inv, smul_eq_mul]
  congr 2
  have h1 := key (fun _ => 1)
  rw [integral_const, smul_eq_mul, mul_one] at h1
  simp only [mul_one] at h1
  rw [← h1]
  rfl

/-- For a bounded measurable `F`, the truncated laws `ν_Λ` converge to the Cauchy law as
`Λ → ∞`, in the sense of the integral of `F`. -/
private theorem tm_lim_shift {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (b : ℝ≥0) {F : ℝ → ℝ}
    (hFm : Measurable F) {B : ℝ} (hF : ∀ᵐ z ∂(cauchyMeasure 0 b), |F z| ≤ B) :
    Tendsto (fun Λ : ℝ => ∫ z, F z ∂(shiftLaw χ Λ b)) atTop
      (𝓝 (∫ z, F z ∂(cauchyMeasure 0 b))) := by
  obtain ⟨K, hK⟩ := hχ.2.1
  have hcont : Continuous χ := hK.continuous
  have hlim : ∀ g : ℝ → ℝ, Measurable g → ∀ {B' : ℝ}, (∀ᵐ z ∂(cauchyMeasure 0 b), |g z| ≤ B') →
      Tendsto (fun Λ : ℝ => ∫ z, χ (z / Λ) * g z ∂(cauchyMeasure 0 b)) atTop
        (𝓝 (∫ z, g z ∂(cauchyMeasure 0 b))) := by
    intro g hgm B' hg
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B') ?_ ?_
      (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun Λ =>
        ((hcont.measurable.comp (measurable_id.div_const Λ)).mul hgm).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun Λ => ?_
      filter_upwards [hg] with z hz
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h := tm_chi_mem hχ (z / Λ)
      rw [abs_of_nonneg h.1]
      calc _ ≤ 1 * |g z| := mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)
        _ ≤ B' := by rw [one_mul]; exact hz
    · refine Filter.Eventually.of_forall fun z => ?_
      have h1 : Tendsto (fun Λ : ℝ => z / Λ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun Λ : ℝ => χ (z / Λ)) atTop (𝓝 1) := by
        have := (hcont.tendsto 0).comp h1
        rwa [hχ.2.2.2.1 0 (by norm_num)] at this
      simpa using h2.mul_const (g z)
  have hnum := hlim F hFm hF
  have hden := hlim (fun _ => 1) measurable_const (B' := 1) (Filter.Eventually.of_forall fun _ => by simp)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at hden
  have := hden.inv₀ (by norm_num) |>.mul hnum
  rw [inv_one, one_mul] at this
  refine this.congr fun Λ => ?_
  rw [tm_shift_integral hχ b Λ F]

end Limit

section FrLimit

open ProbabilityTheory Filter Topology

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- `y ↦ (y + iβ)/(y − iβ)` is continuous for `β ≠ 0`. -/
private theorem tm_closePhase_cont {β : ℝ} (hβ : β ≠ 0) : Continuous (closePhase β) := by
  have hne : ∀ y : ℝ, ((y : ℂ) - β * Complex.I) ≠ 0 := fun y h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, Complex.zero_im] at this
    apply hβ
    linarith
  exact Continuous.div (by fun_prop) (by fun_prop) hne

/-- The entries of `z ↦ S(z)` along the closing phase are measurable. -/
private theorem tm_redheffer_meas {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℂ)
    (b : κ) {β : ℝ} (hβ : β ≠ 0) (a c : κ) :
    Measurable fun z : ℝ => redheffer S b (closePhase β z) a c := by
  have hzm : Measurable (closePhase β) := (tm_closePhase_cont hβ).measurable
  have hpt : Measurable fun z : ℝ => portTrans (closePhase β z) := by
    unfold portTrans
    exact Complex.measurable_ofReal.comp
      ((measurable_const.sub (Complex.continuous_normSq.measurable.comp hzm)).sqrt)
  have hcj : Measurable fun z : ℝ => (starRingEnd ℂ) (closePhase β z) :=
    Complex.continuous_conj.measurable.comp hzm
  unfold redheffer
  by_cases ha : a = b <;> by_cases hc : c = b <;> simp only [ha, hc, ite_true, ite_false]
  · exact (measurable_const.sub hcj).div (measurable_const.sub (hzm.mul measurable_const))
  · exact (hpt.mul measurable_const).div (measurable_const.sub (hzm.mul measurable_const))
  · exact (hpt.mul measurable_const).div (measurable_const.sub (hzm.mul measurable_const))
  · exact measurable_const.add (((hzm.mul measurable_const).mul measurable_const).div
      (measurable_const.sub (hzm.mul measurable_const)))

/-- If the squared jump rates of the truncated shift laws are bounded by `R` for all large
cutoffs, the same bound holds for the Cauchy law (cutoff `0`). -/
private theorem tm_frSq_limit {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {β : ℝ} (hβ : 0 < β)
    {C₀ L : ℝ} {G : ℝ × ℝ → ℝ} (hG : TorusDensity N C₀ L G) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (i : Fin 3) {θ : CopyIdx (Site N) ncp → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (𝒜 : Finset (CopyIdx (Site N) ncp))
    {S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (hS : S ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) {R : ℝ}
    (h : ∀ᶠ Λ : ℝ in atTop, frSqRate 𝒜 (shiftLaw χ Λ β.toNNReal) β
      (fun 𝒜' S' => testMartingale_avg N n G i θ 𝒜' S') S ≤ R) :
    frSqRate 𝒜 (shiftLaw χ 0 β.toNNReal) β
      (fun 𝒜' S' => testMartingale_avg N n G i θ 𝒜' S') S ≤ R := by
  have hb0 : β.toNNReal ≠ 0 := by rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hβ
  have hac : cauchyMeasure 0 β.toNNReal ≪ volume := by
    rw [cauchyMeasure_of_scale_ne_zero 0 hb0]; exact withDensity_absolutelyContinuous _ _
  rw [tm_shiftLaw_zero hχ]
  unfold frSqRate at h ⊢
  refine le_of_tendsto (tendsto_finsetSum _ fun b _ => ?_) h
  have hredm : ∀ a c, Measurable fun z : ℝ => redheffer S b (closePhase β z) a c :=
    fun a c => tm_redheffer_meas S b hβ.ne' a c
  have hVm : Measurable fun z : ℝ => testMartingale_avg N n G i θ (𝒜.erase b)
      (redheffer S b (closePhase β z)) :=
    tm_avg_meas (Q := ℝ) n i (g := fun _ => G) (hG.meas.comp measurable_snd)
      (S := fun z => redheffer S b (closePhase β z)) hredm (θ := fun _ => θ)
      (fun _ => measurable_const) (𝒜.erase b)
  refine tm_lim_shift hχ β.toNNReal ((hVm.sub measurable_const).pow_const 2)
    (B := (Fintype.card (CopyIdx (Site N) ncp) * 64 : ℝ) ^ 2) ?_
  filter_upwards [tm_bad_null hac hβ.ne' (S b b)] with z hz
  have hR := redheffer_mem_unitaryGroup' hS b (norm_closePhase hβ z).le hz
  have h1 := tm_avg_bd i hG hn hR hθ (𝒜.erase b)
  have h2 := tm_avg_bd i hG hn hS hθ 𝒜
  rw [abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])

end FrLimit

section JVMain

open Filter Topology

/-- (42.12) transferred to the experiment: with `C = Cjv · b_{R,L}`, for every sample whose
strengths are `0` or the mark probability and every `n_cp` large, the squared jump rates of the
three averaged functionals of the copy matrix are at most `C` times its averaged row energy sum,
whenever every argument is invertible. -/
private theorem tm_jv_main {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ Cjv : ℝ, 0 < Cjv ∧ ∀ e : Experiment, e.χ = χ → 0 < e.τ → e.τ < 1 →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ ncp : ℕ, n₀ ≤ ncp →
        ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ e.N → ∀ G : ℝ × ℝ → ℝ,
        TorusDensity e.N C₀ L G → ∀ w : e.Sample,
        (∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M) →
          testMartingale_jv (e.withNcp ncp) n G (Cjv * bRL (2 ^ n) L) w := by
  obtain ⟨c₀, Cjv, hc₀, hCjv, hjvthm⟩ := jump_variance hχ C₀ hC₀
  refine ⟨Cjv, hCjv, fun e hχe hτ0 hτ1 => ?_⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = |shiftCut e.M / markProb e.M| := ⟨_, rfl⟩
  refine ⟨⌈32 / e.τ⌉₊ + ⌈1 / (c₀ * Λ)⌉₊ + 1, by omega, fun ncp hn n L hnL hLN G hG w hw => ?_⟩
  have hncp : 0 < ncp := by omega
  have hncpR : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta e.τ ncp := div_pos (by linarith) hncpR
  have hσ : 0 < markProb e.M := Real.exp_pos _
  have hσ' : ∀ x, 0 ≤ w.2 x := fun x => by
    rcases hw x with h | h <;> rw [h]
    exact hσ.le
  have hsh : (e.withNcp ncp).shift = shiftLaw χ Λ (copyBeta e.τ ncp).toNNReal := by
    show shiftLaw e.χ (shiftCut e.M / markProb e.M) _ = _
    rw [hχe, tm_shiftLaw_abs hχ, hΛ]
    rfl
  have hp : ∀ (A : Finset (Site e.N × Fin ncp)) (i : Site e.N), copyP e.τ A i ≤ 1 / 32 := by
    intro A i
    refine (copyP_le hτ0 hτ1.le hncp A i).trans ?_
    have h1 : 32 / e.τ ≤ ncp := by
      have := Nat.le_ceil (32 / e.τ)
      have h2 : (⌈32 / e.τ⌉₊ : ℝ) ≤ ncp := by exact_mod_cast (by omega : _ ≤ ncp)
      linarith
    rw [div_le_iff₀ hτ0] at h1
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hβ1 : copyBeta e.τ ncp ≤ 1 := by
    unfold copyBeta
    rw [div_le_iff₀ hncpR]
    have : (1 : ℝ) ≤ ncp := by exact_mod_cast hncp
    linarith
  unfold testMartingale_jv
  intro θ0 hθ0 hinv A y i
  have hθ0' : ∀ a : CopyIdx (Site e.N) ncp, 0 ≤ θ0 a.1 ∧ θ0 a.1 ≤ 1 := fun a => hθ0 a.1
  have hnN : (2 : ℝ) ^ n ≤ e.N := hnL.trans hLN
  have hU : copyMatrix e.τ A (physCopyState (torusHam e.N w.1) w.2 e.τ A y e.cc.E) ∈
      unitaryGroup (CopyIdx (Site e.N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A
      (tm_state_unitary (tm_torusHam_symm e.N w.1) hσ' hτ0 hτ1.le (hinv A y)).1
  have hmain : ∀ Λ' : ℝ, 0 < Λ' → copyBeta e.τ ncp / Λ' ≤ c₀ →
      frSqRate (activeCopies (Finset.univ.filter fun x => w.2 x ≠ 0) A)
        (shiftLaw χ Λ' (copyBeta e.τ ncp).toNNReal) (copyBeta e.τ ncp)
        (fun 𝒜' S' => testMartingale_avg e.N n G i (fun c => θ0 c.1) 𝒜' S')
        (copyMatrix e.τ A (physCopyState (torusHam e.N w.1) w.2 e.τ A y e.cc.E)) ≤
      Cjv * bRL (2 ^ n) L * testMartingale_avg e.N n G 0 (fun c => θ0 c.1)
        (activeCopies (Finset.univ.filter fun x => w.2 x ≠ 0) A)
        (copyMatrix e.τ A (physCopyState (torusHam e.N w.1) w.2 e.τ A y e.cc.E)) := by
    intro Λ' hΛ' hratio
    have hadm : PhysAdm c₀ w.1 w.2 (markProb e.M) e.τ e.cc.E (Λ' * markProb e.M) A :=
      { ncp_pos := hncp, tau_pos := hτ0, tau_lt := hτ1, sigma_pos := hσ,
        astar_pos := mul_pos hΛ' hσ, marks := hw,
        ratio := by rw [mul_div_cancel_right₀ _ hσ.ne']; exact hratio,
        small_p := fun i => hp A i, inv := hinv }
    have h := hjvthm e.N ncp w.1 w.2 (markProb e.M) e.τ e.cc.E (Λ' * markProb e.M) A y hadm n L
      hnL hLN G hG θ0 hθ0
    rw [mul_div_cancel_right₀ _ hσ.ne'] at h
    dsimp only at h
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rw [hsh]
  rcases (hΛ ▸ abs_nonneg (shiftCut e.M / markProb e.M)).eq_or_lt with h0 | hpos
  · rw [← h0]
    refine tm_frSq_limit hχ hβ hG hnN i hθ0' _ hU ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / c₀)] with Λ' h1 h2
    refine hmain Λ' h1 ?_
    rw [div_le_iff₀ h1]
    have : 1 ≤ c₀ * Λ' := by
      rw [div_le_iff₀ hc₀] at h2
      linarith
    linarith
  · refine hmain Λ hpos ?_
    rw [div_le_iff₀ hpos]
    have h1 : 1 / (c₀ * Λ) ≤ ncp := by
      have := Nat.le_ceil (1 / (c₀ * Λ))
      have h2 : (⌈1 / (c₀ * Λ)⌉₊ : ℝ) ≤ ncp := by exact_mod_cast (by omega : _ ≤ ncp)
      linarith
    have hcΛ : 0 < c₀ * Λ := mul_pos hc₀ hpos
    rw [div_le_iff₀ hcΛ] at h1
    unfold copyBeta
    rw [div_le_iff₀ hncpR]
    nlinarith

end JVMain

section Final

open Anderson2D.Clock

/-- The steps up to `j ≤ n` sum to at most the final time. -/
private theorem tm_steps_le {ng : ℕ} (gr : GridNodes ng) {T : ℝ} (hfit : clockTime gr ng = T)
    {j : ℕ} (hj : j ≤ ng) : ∑ k ∈ Finset.range j, clockStep gr k ≤ T := by
  have h0 : clockTime gr 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
  have := tm_sum_step gr (Nat.zero_le j)
  rw [← Finset.range_eq_Ico, h0, sub_zero] at this
  rw [this]
  exact hfit ▸ tm_time_mono gr hj

/-- For steps at most `h₀` the sum of `A h_k²` is at most `A h₀ T`. -/
private theorem tm_sumsq_le {ng : ℕ} (gr : GridNodes ng) {T h₀ : ℝ} (hfit : GridFits gr h₀ T)
    {j : ℕ} (hj : j ≤ ng) (hh₀ : 0 ≤ h₀) {A : ℝ} (hA : 0 ≤ A) :
    ∑ k ∈ Finset.range j, A * clockStep gr k ^ 2 ≤ A * h₀ * T := by
  have h1 : ∀ k ∈ Finset.range j, A * clockStep gr k ^ 2 ≤ A * h₀ * clockStep gr k := fun k hk => by
    have hk0 := tm_step_nonneg gr k
    have hk1 := hfit.1 k ((Finset.mem_range.1 hk).trans_le hj)
    calc A * clockStep gr k ^ 2 = A * (clockStep gr k * clockStep gr k) := by ring
      _ ≤ A * (h₀ * clockStep gr k) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk1 hk0) hA
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 : 0 ≤ A * h₀ := mul_nonneg hA hh₀
  exact mul_le_mul_of_nonneg_left (tm_steps_le gr hfit.2 hj) h2

/-- The Young-type bound at the best scale: `((P + c)/λ + λ)/2 + c' ≤ √P + η` for
`c ≤ (η/2)²` and `c' ≤ η/2`. -/
private theorem tm_young {P c c' η : ℝ} (hP : 0 ≤ P) (hc : c ≤ (η / 2) ^ 2)
    (hc' : c' ≤ η / 2) (hη : 0 < η) :
    ∃ l : ℝ, 0 < l ∧ ((P + c) / l + l) / 2 + c' ≤ Real.sqrt P + η := by
  have hpos : 0 < P + (η / 2) ^ 2 := by positivity
  refine ⟨Real.sqrt (P + (η / 2) ^ 2), Real.sqrt_pos.2 hpos, ?_⟩
  set l := Real.sqrt (P + (η / 2) ^ 2) with hl
  have hl2 : l ^ 2 = P + (η / 2) ^ 2 := Real.sq_sqrt hpos.le
  have hl0 : 0 < l := Real.sqrt_pos.2 hpos
  have h1 : (P + c) / l ≤ l := by
    rw [div_le_iff₀ hl0]
    nlinarith
  have h2 : l ≤ Real.sqrt P + η / 2 := by
    rw [hl]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hP, Real.sqrt_nonneg P]
  linarith

/-- The shift law of the experiment with `n_cp` copies is a probability measure. -/
private theorem tm_shift_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (e : Experiment)
    (hχe : e.χ = χ) {ncp : ℕ} (hncp : 0 < ncp) (hτ1 : e.τ < 1) :
    IsProbabilityMeasure (e.withNcp ncp).shift := by
  have hncpR : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta e.τ ncp := div_pos (by linarith) hncpR
  have hb0 : (copyBeta e.τ ncp).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hβ
  have hsh : (e.withNcp ncp).shift =
      shiftLaw χ |shiftCut e.M / markProb e.M| (copyBeta e.τ ncp).toNNReal := by
    show shiftLaw e.χ (shiftCut e.M / markProb e.M) _ = _
    rw [hχe, tm_shiftLaw_abs hχ]
    rfl
  rw [hsh]
  rcases (abs_nonneg (shiftCut e.M / markProb e.M)).eq_or_lt with h | h
  · rw [← h, tm_shiftLaw_zero hχ]; infer_instance
  · exact tm_shiftLaw_prob hχ h hb0

end Final

/-- (42.14): `⟨|M_A(t)|⟩_all ≤ C(R/L) √((1 + log(L/R)) T 𝔣)` for the frozen-score
martingales of `d_g`, `V₀(θ)`, `V₁^∧(θ)` at the test `X'_{n,y}`, with the physical scores
`θ = θ(r)` of §42.3.2 (`C₅ ≥ 0`), on an experiment whose law has mass at most one. -/
theorem test_martingale {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ → e.law Set.univ ≤ 1 →
    ∀ T : ℝ, 0 < T → 0 < e.τ → e.τ < 1 →
    ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N C₀ L g →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (C₅ : ℝ), 0 ≤ C₅ → ∀ (r : ℝ → ℝ) (j : ℕ), j ≤ ng →
      let 𝒜c := fun (ω : e'.GridΩ ng) (A : Finset (Fin e'.m)) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.closed A)
      let Shc := fun (ω : e'.GridΩ ng) (A : Finset (Fin e'.m)) (y' : Fin e'.m → ℝ) =>
        copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y')
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (c : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k c.1
      let bound := C * (2 ^ n / L) * Real.sqrt ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T)
      e'.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e'.gridMart gr (fun _ ω A y' =>
          testAt e'.N n g y fun X => ∑ a, cRowE (Shc ω A y') (fun c => X c.1) a) j ω|) ≤
          bound + η ∧
      e'.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e'.gridMart gr (fun k ω A y' =>
          testAt e'.N n g y fun X =>
            scoreV0 (𝒜c ω A) (Shc ω A y') (fun c => X c.1) (th ω k)) j ω|) ≤ bound + η ∧
      e'.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e'.gridMart gr (fun k ω A y' =>
          testAt e'.N n g y fun X =>
            scoreV1and (𝒜c ω A) (Shc ω A y') (fun c => X c.1) (th ω k)) j ω|) ≤ bound + η := by
  obtain ⟨Cjv, hCjv, hjvm⟩ := tm_jv_main hχ C₀ hC₀
  refine ⟨Real.sqrt Cjv, Real.sqrt_pos.2 hCjv, ?_⟩
  intro e hχe hmass T hT hτ0 hτ1 n L hnL hLN g hg η hη
  obtain ⟨n₀, hn₀, hjvn⟩ := hjvm e hχe hτ0 hτ1
  refine ⟨n₀, fun ncp hncp => ?_⟩
  have hncp0 : 0 < ncp := lt_of_lt_of_le hn₀ hncp
  have hν := tm_shift_prob hχ e hχe hncp0 hτ1
  intro e'
  have hncpR : (0 : ℝ) < ncp := by exact_mod_cast hncp0
  have hβ : 0 < copyBeta e.τ ncp := div_pos (by linarith) hncpR
  have hb0 : (copyBeta e.τ ncp).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hβ
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hL0 : 0 < L := lt_of_lt_of_le hR hnL
  have hn : (2 : ℝ) ^ n ≤ e'.N := hnL.trans hLN
  set K : ℝ := Cjv * bRL (2 ^ n) L with hKdef
  have hK : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (L / 2 ^ n) := Real.log_nonneg ((one_le_div hR).2 hnL)
    unfold bRL at hKdef
    rw [hKdef]
    positivity
  have hFb : 0 ≤ testMartingale_Fb e' := by unfold testMartingale_Fb; positivity
  set P1 : ℝ := 6 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' ^ 2 * T + 1 with hP1
  set P2 : ℝ := 3 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' * T + 1 with hP2
  have hP1p : 0 < P1 := by rw [hP1]; positivity
  have hP2p : 0 < P2 := by rw [hP2]; positivity
  refine ⟨hν, min ((η / 2) ^ 2 / P1) ((η / 2) / P2), lt_min (by positivity) (by positivity), ?_⟩
  intro ng gr hfit C₅ hC₅ r j hj
  intro 𝒜c Shc th bound
  haveI : IsFiniteMeasure e'.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hmass' : e'.law Set.univ ≤ 1 := hmass
  have hmassR : e'.law.real Set.univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass')
  have hmarks : ∀ᵐ w ∂e'.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := tm_law_marks e'
  have hlaw : ∀ᵐ w ∂e'.law, ∀ x, 0 ≤ w.2 x := hmarks.mono fun w hw x => by
    rcases hw x with h | h <;> rw [h]
    exact (Real.exp_pos _).le
  have hac : e'.shift ≪ volume := tm_shift_ac e.χ (shiftCut e.M / markProb e.M) hb0
  have hjv : ∀ᵐ w ∂e'.law, ∀ y : ℝ × ℝ, testMartingale_jv e' n (gKer e'.N n g y) K w :=
    hmarks.mono fun w hw y => hjvn ncp hncp n L hnL hLN (gKer e.N n g y)
      (tm_gKer_density hg n y) w hw
  have hfs := tm_fsup e' hlaw hτ0 hτ1.le hT.le
  have hh₀ : 0 ≤ min ((η / 2) ^ 2 / P1) ((η / 2) / P2) := le_min (by positivity) (by positivity)
  have hc₂ : ∑ k ∈ Finset.range j, 6 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' ^ 2 *
      Anderson2D.Clock.clockStep gr k ^ 2 ≤ (η / 2) ^ 2 := by
    have h1 := tm_sumsq_le gr hfit hj hh₀ (A := 6 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' ^ 2)
      (by positivity)
    refine h1.trans ?_
    have h2 : min ((η / 2) ^ 2 / P1) ((η / 2) / P2) ≤ (η / 2) ^ 2 / P1 := min_le_left _ _
    rw [le_div_iff₀ hP1p] at h2
    nlinarith
  have hc₃ : testMartingale_C3 e' gr j ≤ η / 2 := by
    unfold testMartingale_C3
    have h1 := tm_sumsq_le gr hfit hj hh₀ (A := 3 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e')
      (by positivity)
    refine h1.trans ?_
    have h2 : min ((η / 2) ^ 2 / P1) ((η / 2) / P2) ≤ (η / 2) / P2 := min_le_right _ _
    rw [le_div_iff₀ hP2p] at h2
    nlinarith
  have hP : 0 ≤ K * T * e'.fsup T := mul_nonneg (mul_nonneg hK hT.le) hfs.1
  obtain ⟨l, hl, hlb⟩ := tm_young hP hc₂ hc₃ hη
  have hbd : Real.sqrt (K * T * e'.fsup T) = Real.sqrt Cjv * (2 ^ n / L) *
      Real.sqrt ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T) := by
    have : K * T * e'.fsup T = Cjv * (2 ^ n / L) ^ 2 *
        ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T) := by
      rw [hKdef]; unfold bRL; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul hCjv.le, Real.sqrt_sq (by positivity)]
  have fin : ∀ i : Fin 3, e'.cAvg hν gr (fun _ => Set.univ)
      (fun (y : ℝ × ℝ) (ω : e'.GridΩ ng) => |e'.gridMart gr
        (fun (k : ℕ) (ω : e'.GridΩ ng) (A : Finset (Fin e'.m)) (y' : Fin e'.m → ℝ) =>
          testMartingale_avg e'.N n (gKer e'.N n g y) i (fun c => e'.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.closed A))
          (copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y'))) j ω|) ≤ bound + η := by
    intro i
    have h := tm_global e' hmassR hlaw hτ0 hτ1 hncp0 hac gr hC₅ r n hg hn hK hjv i hj hT.le
      hfit.2 hl
    refine h.trans (hlb.trans (le_of_eq ?_))
    rw [hbd]
  exact ⟨fin 0, fin 1, fin 2⟩


/-! ### The threshold before the cell choice -/

section Primes

open Filter Topology

/-- `tm_jv_main` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem tm_jv_main' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ Cjv : ℝ, 0 < Cjv ∧ ∀ e : Experiment, e.χ = χ → 0 < e.τ → e.τ < 1 →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ cc' : CellChoice (cellSide e.M),
      ∀ ncp : ℕ, n₀ ≤ ncp →
        ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ e.N → ∀ G : ℝ × ℝ → ℝ,
        TorusDensity e.N C₀ L G → ∀ w : e.Sample,
        (∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M) →
          testMartingale_jv ((e.withCell cc').withNcp ncp) n G (Cjv * bRL (2 ^ n) L) w := by
  obtain ⟨c₀, Cjv, hc₀, hCjv, hjvthm⟩ := jump_variance hχ C₀ hC₀
  suffices key : ∀ e : Experiment, e.χ = χ → 0 < e.τ → e.τ < 1 → ∀ Λ : ℝ,
      Λ = |shiftCut e.M / markProb e.M| → ∀ ncp : ℕ,
      ⌈32 / e.τ⌉₊ + ⌈1 / (c₀ * Λ)⌉₊ + 1 ≤ ncp →
      ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ e.N → ∀ G : ℝ × ℝ → ℝ,
      TorusDensity e.N C₀ L G → ∀ w : e.Sample,
      (∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M) →
        testMartingale_jv (e.withNcp ncp) n G (Cjv * bRL (2 ^ n) L) w by
    refine ⟨Cjv, hCjv, fun e hχe hτ0 hτ1 => ?_⟩
    refine ⟨⌈32 / e.τ⌉₊ + ⌈1 / (c₀ * |shiftCut e.M / markProb e.M|)⌉₊ + 1, by omega,
      fun cc' ncp hn n L hnL hLN G hG w hw => ?_⟩
    exact key (e.withCell cc') hχe hτ0 hτ1 _ rfl ncp hn n L hnL hLN G hG w hw
  intro e hχe hτ0 hτ1 Λ hΛ ncp hn n L hnL hLN G hG w hw
  have hncp : 0 < ncp := by omega
  have hncpR : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta e.τ ncp := div_pos (by linarith) hncpR
  have hσ : 0 < markProb e.M := Real.exp_pos _
  have hσ' : ∀ x, 0 ≤ w.2 x := fun x => by
    rcases hw x with h | h <;> rw [h]
    exact hσ.le
  have hsh : (e.withNcp ncp).shift = shiftLaw χ Λ (copyBeta e.τ ncp).toNNReal := by
    show shiftLaw e.χ (shiftCut e.M / markProb e.M) _ = _
    rw [hχe, tm_shiftLaw_abs hχ, hΛ]
    rfl
  have hp : ∀ (A : Finset (Site e.N × Fin ncp)) (i : Site e.N), copyP e.τ A i ≤ 1 / 32 := by
    intro A i
    refine (copyP_le hτ0 hτ1.le hncp A i).trans ?_
    have h1 : 32 / e.τ ≤ ncp := by
      have := Nat.le_ceil (32 / e.τ)
      have h2 : (⌈32 / e.τ⌉₊ : ℝ) ≤ ncp := by exact_mod_cast (by omega : _ ≤ ncp)
      linarith
    rw [div_le_iff₀ hτ0] at h1
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hβ1 : copyBeta e.τ ncp ≤ 1 := by
    unfold copyBeta
    rw [div_le_iff₀ hncpR]
    have : (1 : ℝ) ≤ ncp := by exact_mod_cast hncp
    linarith
  unfold testMartingale_jv
  intro θ0 hθ0 hinv A y i
  have hθ0' : ∀ a : CopyIdx (Site e.N) ncp, 0 ≤ θ0 a.1 ∧ θ0 a.1 ≤ 1 := fun a => hθ0 a.1
  have hnN : (2 : ℝ) ^ n ≤ e.N := hnL.trans hLN
  have hU : copyMatrix e.τ A (physCopyState (torusHam e.N w.1) w.2 e.τ A y e.cc.E) ∈
      unitaryGroup (CopyIdx (Site e.N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A
      (tm_state_unitary (tm_torusHam_symm e.N w.1) hσ' hτ0 hτ1.le (hinv A y)).1
  have hmain : ∀ Λ' : ℝ, 0 < Λ' → copyBeta e.τ ncp / Λ' ≤ c₀ →
      frSqRate (activeCopies (Finset.univ.filter fun x => w.2 x ≠ 0) A)
        (shiftLaw χ Λ' (copyBeta e.τ ncp).toNNReal) (copyBeta e.τ ncp)
        (fun 𝒜' S' => testMartingale_avg e.N n G i (fun c => θ0 c.1) 𝒜' S')
        (copyMatrix e.τ A (physCopyState (torusHam e.N w.1) w.2 e.τ A y e.cc.E)) ≤
      Cjv * bRL (2 ^ n) L * testMartingale_avg e.N n G 0 (fun c => θ0 c.1)
        (activeCopies (Finset.univ.filter fun x => w.2 x ≠ 0) A)
        (copyMatrix e.τ A (physCopyState (torusHam e.N w.1) w.2 e.τ A y e.cc.E)) := by
    intro Λ' hΛ' hratio
    have hadm : PhysAdm c₀ w.1 w.2 (markProb e.M) e.τ e.cc.E (Λ' * markProb e.M) A :=
      { ncp_pos := hncp, tau_pos := hτ0, tau_lt := hτ1, sigma_pos := hσ,
        astar_pos := mul_pos hΛ' hσ, marks := hw,
        ratio := by rw [mul_div_cancel_right₀ _ hσ.ne']; exact hratio,
        small_p := fun i => hp A i, inv := hinv }
    have h := hjvthm e.N ncp w.1 w.2 (markProb e.M) e.τ e.cc.E (Λ' * markProb e.M) A y hadm n L
      hnL hLN G hG θ0 hθ0
    rw [mul_div_cancel_right₀ _ hσ.ne'] at h
    dsimp only at h
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rw [hsh]
  rcases (hΛ ▸ abs_nonneg (shiftCut e.M / markProb e.M)).eq_or_lt with h0 | hpos
  · rw [← h0]
    refine tm_frSq_limit hχ hβ hG hnN i hθ0' _ hU ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / c₀)] with Λ' h1 h2
    refine hmain Λ' h1 ?_
    rw [div_le_iff₀ h1]
    have : 1 ≤ c₀ * Λ' := by
      rw [div_le_iff₀ hc₀] at h2
      linarith
    linarith
  · refine hmain Λ hpos ?_
    rw [div_le_iff₀ hpos]
    have h1 : 1 / (c₀ * Λ) ≤ ncp := by
      have := Nat.le_ceil (1 / (c₀ * Λ))
      have h2 : (⌈1 / (c₀ * Λ)⌉₊ : ℝ) ≤ ncp := by exact_mod_cast (by omega : _ ≤ ncp)
      linarith
    have hcΛ : 0 < c₀ * Λ := mul_pos hc₀ hpos
    rw [div_le_iff₀ hcΛ] at h1
    unfold copyBeta
    rw [div_le_iff₀ hncpR]
    nlinarith

/-- `test_martingale` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem test_martingale' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ →
    ∀ T : ℝ, 0 < T → 0 < e.τ → e.τ < 1 →
    ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N C₀ L g →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (C₅ : ℝ), 0 ≤ C₅ → ∀ (r : ℝ → ℝ) (j : ℕ), j ≤ ng →
      let 𝒜c := fun (ω : e'.GridΩ ng) (A : Finset (Fin e'.m)) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.closed A)
      let Shc := fun (ω : e'.GridΩ ng) (A : Finset (Fin e'.m)) (y' : Fin e'.m → ℝ) =>
        copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y')
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (c : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k c.1
      let bound := C * (2 ^ n / L) * Real.sqrt ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T)
      e'.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e'.gridMart gr (fun _ ω A y' =>
          testAt e'.N n g y fun X => ∑ a, cRowE (Shc ω A y') (fun c => X c.1) a) j ω|) ≤
          bound + η ∧
      e'.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e'.gridMart gr (fun k ω A y' =>
          testAt e'.N n g y fun X =>
            scoreV0 (𝒜c ω A) (Shc ω A y') (fun c => X c.1) (th ω k)) j ω|) ≤ bound + η ∧
      e'.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e'.gridMart gr (fun k ω A y' =>
          testAt e'.N n g y fun X =>
            scoreV1and (𝒜c ω A) (Shc ω A y') (fun c => X c.1) (th ω k)) j ω|) ≤ bound + η := by
  obtain ⟨Cjv, hCjv, hjvm⟩ := tm_jv_main' hχ C₀ hC₀
  refine ⟨Real.sqrt Cjv, Real.sqrt_pos.2 hCjv, ?_⟩
  intro e hχe T hT hτ0 hτ1 n L hnL hLN g hg η hη
  obtain ⟨n₀, hn₀, hjvn⟩ := hjvm e hχe hτ0 hτ1
  refine ⟨n₀, fun cc' hmass ncp hncp => ?_⟩
  have hncp0 : 0 < ncp := lt_of_lt_of_le hn₀ hncp
  have hν := tm_shift_prob hχ (e.withCell cc') hχe hncp0 hτ1
  intro e'
  have hncpR : (0 : ℝ) < ncp := by exact_mod_cast hncp0
  have hβ : 0 < copyBeta e.τ ncp := div_pos (by linarith) hncpR
  have hb0 : (copyBeta e.τ ncp).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hβ
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hL0 : 0 < L := lt_of_lt_of_le hR hnL
  have hn : (2 : ℝ) ^ n ≤ e'.N := hnL.trans hLN
  set K : ℝ := Cjv * bRL (2 ^ n) L with hKdef
  have hK : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (L / 2 ^ n) := Real.log_nonneg ((one_le_div hR).2 hnL)
    unfold bRL at hKdef
    rw [hKdef]
    positivity
  have hFb : 0 ≤ testMartingale_Fb e' := by unfold testMartingale_Fb; positivity
  set P1 : ℝ := 6 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' ^ 2 * T + 1 with hP1
  set P2 : ℝ := 3 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' * T + 1 with hP2
  have hP1p : 0 < P1 := by rw [hP1]; positivity
  have hP2p : 0 < P2 := by rw [hP2]; positivity
  refine ⟨hν, min ((η / 2) ^ 2 / P1) ((η / 2) / P2), lt_min (by positivity) (by positivity), ?_⟩
  intro ng gr hfit C₅ hC₅ r j hj
  intro 𝒜c Shc th bound
  haveI : IsFiniteMeasure e'.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hmass' : e'.law Set.univ ≤ 1 := hmass
  have hmassR : e'.law.real Set.univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass')
  have hmarks : ∀ᵐ w ∂e'.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := tm_law_marks e'
  have hlaw : ∀ᵐ w ∂e'.law, ∀ x, 0 ≤ w.2 x := hmarks.mono fun w hw x => by
    rcases hw x with h | h <;> rw [h]
    exact (Real.exp_pos _).le
  have hac : e'.shift ≪ volume := tm_shift_ac e.χ (shiftCut e.M / markProb e.M) hb0
  have hjv : ∀ᵐ w ∂e'.law, ∀ y : ℝ × ℝ, testMartingale_jv e' n (gKer e'.N n g y) K w :=
    hmarks.mono fun w hw y => hjvn cc' ncp hncp n L hnL hLN (gKer e.N n g y)
      (tm_gKer_density hg n y) w hw
  have hfs := tm_fsup e' hlaw hτ0 hτ1.le hT.le
  have hh₀ : 0 ≤ min ((η / 2) ^ 2 / P1) ((η / 2) / P2) := le_min (by positivity) (by positivity)
  have hc₂ : ∑ k ∈ Finset.range j, 6 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' ^ 2 *
      Anderson2D.Clock.clockStep gr k ^ 2 ≤ (η / 2) ^ 2 := by
    have h1 := tm_sumsq_le gr hfit hj hh₀ (A := 6 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' ^ 2)
      (by positivity)
    refine h1.trans ?_
    have h2 : min ((η / 2) ^ 2 / P1) ((η / 2) / P2) ≤ (η / 2) ^ 2 / P1 := min_le_left _ _
    rw [le_div_iff₀ hP1p] at h2
    nlinarith
  have hc₃ : testMartingale_C3 e' gr j ≤ η / 2 := by
    unfold testMartingale_C3
    have h1 := tm_sumsq_le gr hfit hj hh₀ (A := 3 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e')
      (by positivity)
    refine h1.trans ?_
    have h2 : min ((η / 2) ^ 2 / P1) ((η / 2) / P2) ≤ (η / 2) / P2 := min_le_right _ _
    rw [le_div_iff₀ hP2p] at h2
    nlinarith
  have hP : 0 ≤ K * T * e'.fsup T := mul_nonneg (mul_nonneg hK hT.le) hfs.1
  obtain ⟨l, hl, hlb⟩ := tm_young hP hc₂ hc₃ hη
  have hbd : Real.sqrt (K * T * e'.fsup T) = Real.sqrt Cjv * (2 ^ n / L) *
      Real.sqrt ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T) := by
    have : K * T * e'.fsup T = Cjv * (2 ^ n / L) ^ 2 *
        ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T) := by
      rw [hKdef]; unfold bRL; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul hCjv.le, Real.sqrt_sq (by positivity)]
  have fin : ∀ i : Fin 3, e'.cAvg hν gr (fun _ => Set.univ)
      (fun (y : ℝ × ℝ) (ω : e'.GridΩ ng) => |e'.gridMart gr
        (fun (k : ℕ) (ω : e'.GridΩ ng) (A : Finset (Fin e'.m)) (y' : Fin e'.m → ℝ) =>
          testMartingale_avg e'.N n (gKer e'.N n g y) i (fun c => e'.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.closed A))
          (copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y'))) j ω|) ≤ bound + η := by
    intro i
    have h := tm_global e' hmassR hlaw hτ0 hτ1 hncp0 hac gr hC₅ r n hg hn hK hjv i hj hT.le
      hfit.2 hl
    refine h.trans (hlb.trans (le_of_eq ?_))
    rw [hbd]
  exact ⟨fin 0, fin 1, fin 2⟩

end Primes

end Anderson2D.Variation
