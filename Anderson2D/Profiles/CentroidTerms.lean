module

public import Anderson2D.Profiles.TestMartingale
public import Anderson2D.Profiles.Scores
public import Anderson2D.Profiles.Sphere
public import Anderson2D.Variation.FirstVariation

/-!
# The centroid terms, (42.19)

The integrated `V_*(θ(r))` at the sphere test `X'_{m,y}` against the selected centroids above a
threshold `Λ ≤ Λ₀`, (42.19), and the total bound `⟨⟨V₊(θ)⟩⟩ ≤ s 𝔣`.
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
private theorem ct_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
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
private theorem ct_lam_cont {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := ct_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

omit [NeZero N] in
/-- `λ_R(x − y) = λ_R(y − x)`. -/
private theorem ct_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
/-- `0 ≤ λ_R ≤ 4c_R²/R²`. -/
private theorem ct_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x − y) = 1`. -/
private theorem ct_lam_int2 {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [ct_lam_symm R x]
  exact sphereLam_integral N hR x

omit [NeZero N] in
private theorem ct_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

omit [NeZero N] in
private theorem ct_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem ct_kerP (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := ct_box_finite N
  induction n with
  | zero =>
    refine ⟨(ct_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := ct_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using ct_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((ct_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (ct_box_meas N) fun y _ =>
          mul_nonneg (ct_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((ct_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (ct_lam_bound hR x y).1]
              exact (ct_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (ct_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (ct_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((ct_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ct_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (ct_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (ct_lam_bound hR x y).1 (ct_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, ct_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((ct_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ct_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (ct_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (ct_lam_bound hR x r.2).1 (ct_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact ct_lam_int2 hR x

/-- `P_n` has unit mass in its first variable. -/
private theorem ct_kerP_left (n : ℕ) (z : ℝ × ℝ) : ∫ x in torusBox N, kerP N n x z = 1 := by
  have := ct_box_finite N
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    obtain ⟨hm, hb, -⟩ := ct_kerP (N := N) n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hint : Integrable (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
        (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((ct_lam_cont hR).measurable.mul
          (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      · change ‖sphereLam N (2 ^ (n + 1)) r.1 r.2 * kerP N n r.2 z‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ct_lam_bound hR r.1 r.2).1
          (hb r.2 z).1)]
        exact mul_le_mul (ct_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
          (le_trans (ct_lam_bound hR r.1 r.2).1 (ct_lam_bound hR r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

end Kernel

section Dens

variable {N : ℕ} [NeZero N]

/-- The chord coordinates are `N`-periodic in the first coordinate. -/
private theorem ct_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The chord coordinates are `N`-periodic in the second coordinate. -/
private theorem ct_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `P_n(z, ·)` is `N`-periodic in each coordinate of its second variable. -/
private theorem ct_kerP_per (n : ℕ) (z : ℝ × ℝ) (a b : ℝ) :
    kerP N n z (a + N, b) = kerP N n z (a, b) ∧ kerP N n z (a, b + N) = kerP N n z (a, b) := by
  induction n generalizing z with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [kerP, sphereLam, lamRaw, ct_chordVec_add_fst]
    · simp only [kerP, sphereLam, lamRaw, ct_chordVec_add_snd]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a + N, b) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).1]
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b + N) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).2]

/-- Reflected integral of a periodic function over one period. -/
private theorem ct_ico_flip {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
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
private theorem ct_ico_shift {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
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
private theorem ct_integrableOn_box {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : IntegrableOn f (torusBox N) := by
  have := ct_box_finite N
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

omit [NeZero N] in
/-- The integral over `[0, N)²` of `g (y − x)` for `N`-periodic `g` is `∫ g`. -/
private theorem ct_box_flip {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (y - x)) (torusBox N) :=
    ct_integrableOn_box (hm.comp (measurable_const.sub measurable_id)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := ct_integrableOn_box hm hB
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
        exact ct_ico_flip hN (fun b => g (y.1 - a, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        ct_ico_flip hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

omit [NeZero N] in
/-- The integral over `[0, N)²` of `g (x − y)` for `N`-periodic `g` is `∫ g`. -/
private theorem ct_box_shift {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (x - y)) (torusBox N) :=
    ct_integrableOn_box (hm.comp (measurable_id.sub measurable_const)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := ct_integrableOn_box hm hB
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
        exact ct_ico_shift hN (fun b => g (a - y.1, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        ct_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1


omit [NeZero N] in
/-- A density of the torus is bounded in absolute value. -/
private theorem ct_dens_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) :
    |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
/-- The mass of the reflected density. -/
private theorem ct_dens_flip {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = 1 := by
  rw [ct_box_flip hg.meas (ct_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

omit [NeZero N] in
/-- The mass of the shifted density. -/
private theorem ct_dens_shift {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = 1 := by
  rw [ct_box_shift hg.meas (ct_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

/-- The convolved integrand is jointly measurable. -/
private theorem ct_conv_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      g (r.1.1 - r.2) * kerP N n r.2 r.1.2 :=
  (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
    ((ct_kerP (N := N) n).1.comp (measurable_snd.prodMk measurable_fst.snd))

/-- The kernel `G_{n,y}` is a density of the torus with the same sup bound. -/
private theorem ct_gKer_density {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) : TorusDensity N C₀ L (gKer N n g y) := by
  have hfin := ct_box_finite N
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
    · exact ct_dens_flip hg y
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := ct_kerP (N := N) n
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
      ct_integrableOn_box ((hg.meas.comp (measurable_const.sub measurable_id)).mul
        (hkm.comp (measurable_id.prodMk measurable_const)))
        (B := C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4))
        fun z => by rw [abs_of_nonneg (hB z x).1]; exact (hB z x).2
    refine ⟨hmeas, fun x => setIntegral_nonneg (ct_box_meas N) fun z _ => (hB z x).1, fun x => ?_,
      fun x => ?_, ?_⟩
    · show ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
      calc ∫ z in torusBox N, g (y - z) * kerP N n z x
          ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
            refine setIntegral_mono_on (hintz x) ?_ (ct_box_meas N) fun z _ =>
              mul_le_mul_of_nonneg_right (hg.le _) (hkb z x).1
            refine Integrable.const_mul ?_ _
            exact ct_integrableOn_box (hkm.comp (measurable_id.prodMk measurable_const))
              (B := sphereC N 1 ^ 2 * 4) fun z => by
                rw [abs_of_nonneg (hkb z x).1]; exact (hkb z x).2
        _ = C₀ / L ^ 2 := by rw [integral_const_mul, ct_kerP_left, mul_one]
    · refine ⟨?_, ?_⟩
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + ((N : ℝ), 0)) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (ct_kerP_per (N := N) n z x.1 x.2).1
        have e : x + ((N : ℝ), 0) = (x.1 + N, x.2) := by ext <;> simp
        rw [e, this]
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + (0, (N : ℝ))) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (ct_kerP_per (N := N) n z x.1 x.2).2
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
      exact ct_dens_flip hg y


/-- `G_{n,y}(x)` is jointly measurable in `(y, x)`. -/
private theorem ct_gKer_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g q.1 q.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    exact ((ct_conv_meas hg n).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `G_{n,y}(x) ≥ 0` and `G_{n,y}(x) ≤ C₀ L⁻²`. -/
private theorem ct_gKer_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y x : ℝ × ℝ) : 0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 :=
  ⟨(ct_gKer_density hg n y).nonneg x, (ct_gKer_density hg n y).le x⟩

/-- `∫_y G_{n,y}(x) dy = 1`. -/
private theorem ct_gKer_marg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (x : ℝ × ℝ) : ∫ y in torusBox N, gKer N n g y x = 1 := by
  have hfin := ct_box_finite N
  cases n with
  | zero => exact ct_dens_shift hg x
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := ct_kerP (N := N) n
    change ∫ y in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
    have hint : Integrable (Function.uncurry fun y z => g (y - z) * kerP N n z x)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((ct_conv_meas hg n).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
      · change ‖g (r.1 - r.2) * kerP N n r.2 x‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg.nonneg _) (hkb r.2 x).1)]
        exact mul_le_mul (hg.le (r.1 - r.2)) (hkb r.2 x).2 (hkb r.2 x).1
          (le_trans (hg.nonneg (r.1 - r.2)) (hg.le (r.1 - r.2)))
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, ct_dens_shift hg, one_mul]
    exact ct_kerP_left n x

end Dens

section MartLayer

open Anderson2D.Clock ProbabilityTheory

variable {m n : ℕ}

/-- The seed of a node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem ct_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of a step before node `j` is measurable with respect to the past of node `j`. -/
private theorem ct_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (ct_seed_meas (Nat.succ_le_of_lt h)))

/-- The event `{a ∈ A_i}` with `i ≤ j` belongs to the past of node `j`. -/
private theorem ct_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    ct_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift `y_j(a)` as a sum over the steps before node `j`. -/
private theorem ct_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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
private theorem ct_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => ct_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (ct_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (ct_coin_meas hij a (measurableSet_singleton true)).inter
    (ct_mem_rung_meas hij.le a).compl

/-- The node times are nondecreasing. -/
private theorem ct_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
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
private theorem ct_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (ct_time_mono g (Nat.le_succ k))

/-- The node times are nonnegative. -/
private theorem ct_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockTime g k := by
  have h0 : clockTime g 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact g.time_zero
  rw [← h0]; exact ct_time_mono g (Nat.zero_le k)

/-- The steps telescope: `Σ_{k ∈ [a, b)} h_k = s_b − s_a`. -/
private theorem ct_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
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
private theorem ct_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    ∑ l, S a l * conj (S c l) = if a = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) a) c
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `Σ_c |S_ac|² = 1`. -/
private theorem ct_row_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    ∑ c, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (ct_row hS a a)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `ϖ_a = Σ_{c ≠ a} |S_ac|²`. -/
private theorem ct_cAp_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    cAp S a = ∑ c ∈ Finset.univ.erase a, ‖S a c‖ ^ 2 := by
  have h := ct_row_norm hS a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [cAp]
  linarith

/-- `0 ≤ ϖ_a`. -/
private theorem ct_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    0 ≤ cAp S a := by
  rw [ct_cAp_row hS]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Unitary

section PhysCopies

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

omit [Fintype ι] in
/-- The entry of `J` outside the column of the site of the row vanishes. -/
private theorem ct_copyIso_of_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp} {i : ι}
    (h : c.1 ≠ i) : copyIso τ A c i = 0 := by
  simp [copyIso, h]

omit [Fintype ι] in
/-- The entry of `J` on an ordinary copy at `i`. -/
private theorem ct_copyIso_some (τ : ℝ) (A : Finset (ι × Fin ncp)) (i : ι) (k : Fin ncp) :
    copyIso τ A (i, some k) i = if (i, k) ∈ A then 0 else Real.sqrt (copyP τ A i) := by
  simp [copyIso]

omit [Fintype ι] in
/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem ct_copyBeta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) (ncp : ℕ) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

omit [Fintype ι] in
/-- `t_i ≥ τ` for `τ ≤ 1`. -/
private theorem ct_le_copyT {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp)) (i : ι) :
    τ ≤ copyT τ A i :=
  le_add_of_nonneg_right (mul_nonneg (ct_copyBeta_nonneg hτ1 ncp) (Nat.cast_nonneg _))

omit [Fintype ι] in
/-- `t_i > 0`. -/
private theorem ct_copyT_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 < copyT τ A i :=
  lt_of_lt_of_le hτ0 (ct_le_copyT hτ1 A i)

omit [Fintype ι] in
/-- `p_i ≥ 0`. -/
private theorem ct_copyP_nonneg {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (ct_copyBeta_nonneg hτ1 ncp) (ct_copyT_pos hτ0 hτ1 A i).le

/-- The entry of the copy matrix: `Ŝ_{cc'} = δ_{cc'} + J_c B_{c.1 c'.1} J_{c'}`, as `J` has one
nonzero entry in each row. -/
private theorem ct_copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ)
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
      rw [ct_copyIso_of_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [ct_copyIso_of_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

end PhysCopies

section PhysState

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- `t_x ≥ τ`. -/
private theorem ct_copyT_ge {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (Site N × Fin ncp))
    (x : Site N) : τ ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- The state is unitary and symmetric when the argument is invertible and `σ ≥ 0`. -/
private theorem ct_state_unitary {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {y : Site N × Fin ncp → ℝ} {E : ℝ}
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState H σ τ A y E)ᵀ = physCopyState H σ τ A y E := by
  have hH' : (physHam H σ A y)ᵀ = physHam H σ A y := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (hτ0.le.trans (ct_copyT_ge hτ1 A x))
  exact ⟨scatMatrix_mem_unitaryGroup hH' ha E hinv, scatMatrix_transpose hH' _ E 0⟩

end PhysState

section Func

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `d_a = Σ_l |S_al|² ‖X_l − X_a‖²` for unitary `S`. -/
private theorem ct_cRowE_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [cRowE, ← (variations_le hS X).1 a, rowEn]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : a = l
  · subst h; simp
  · simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, norm_sub_rev (X a) (X l)]

/-- `D_a = Σ_l |S_al|² (X_l − X_a)` for unitary `S`. -/
private theorem ct_vecD_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ) :
    vecD S X a = ∑ l, ‖S a l‖ ^ 2 • (X l - X a) := by
  have hre : ∀ l, (S a l * conj (S a l)).re = ‖S a l‖ ^ 2 := fun l => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [vecD, vecY, ite_true, hre, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ct_row_norm hS a, one_smul]

end Func

section Sph

/-- `x ↦ f_{R,x}(i)` is continuous. -/
private theorem ct_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := ct_chordVec_cont N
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
private theorem ct_state_cases {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det ∧
      physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ) ∨
      physCopyState H σ τ A y E = 1 := by
  by_cases hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det
  · exact Or.inl ⟨hinv, (ct_state_unitary hH hσ hτ0 hτ1 hinv).1⟩
  · refine Or.inr ?_
    rw [physCopyState, scatMatrix, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hinv]
    simp

end Dich

section Avg

variable {N : ℕ} [NeZero N]

/-- Two points of the sphere data are at squared distance at most `64`. -/
private theorem ct_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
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
private theorem ct_bumpLaw_fin (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := by
    by_cases hw : w = 0
    · simp only [hw, div_zero]; exact integrable_zero _ _ _
    · exact (hi.comp_div hw).div_const w
  exact isFiniteMeasure_withDensity_ofReal hi'.2

/-- The cell law of Lemma 24 is a finite measure. -/
private theorem ct_cell_fin (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) :
    IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have hb : ∀ w, IsFiniteMeasure (bumpLaw w) := ct_bumpLaw_fin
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
private theorem ct_law_marks (e : Experiment) :
    ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := by
  have := ct_cell_fin e.χ e.M e.D₁ e.D₂ e.Db e.cc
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
private theorem ct_arg_cont (e : Experiment) (A : Finset (Fin e.m)) {X : Type*}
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
private theorem ct_state_meas (e : Experiment) (A : Finset (Fin e.m)) (i k : Site e.N)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → e.Sample} {g : X → Fin e.m → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Measurable fun p : X => e.state (f p) A (g p) i k := by
  have hM := ct_arg_cont e A hf hg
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
private theorem ct_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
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
    (ct_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (ct_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

/-- The functions of the entries used for the scores are measurable. -/
private theorem ct_entry_meas {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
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

open Anderson2D.Clock

/-- The torus Hamiltonian is symmetric. -/
private theorem ct_torusHam_symm (N : ℕ) [NeZero N] (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  have h := physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)
  simpa [physHam] using h

end WY

section Energy2

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- `‖X_i − X_k‖² = r_{ik}²` for the chord data of the sites. -/
private theorem ct_siteVec_sq (N : ℕ) [NeZero N] (i k : Site N) :
    ‖siteVec N i - siteVec N k‖ ^ 2 = chordSq N i k := by
  simp only [siteVec, chordVec, siteEmb, chordSq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The squared distance of two sphere data is integrable over the torus box. -/
private theorem ct_sphere_int {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (i j : Site N) :
    Integrable (fun x => ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2)
      (volume.restrict (torusBox N)) := by
  have := ct_box_finite N
  refine Integrable.of_bound (C := 64) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (((ct_sphereTest_cont N R i).sub
      (ct_sphereTest_cont N R j)).norm.pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ct_sphere_dist hR hRN x i j

end Energy2

section EnergyNode

open Anderson2D.Clock

/-- The unitary state at a sample with nonnegative strengths, for `τ ≤ 1`. -/
private theorem ct_state_unit' (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    e.state w A y' ∈ unitaryGroup (Site e.N) ℂ := by
  rcases ct_state_cases (ct_torusHam_symm e.N w.1) hσ hτ0 hτ1 (E := e.cc.E)
    (e.closed A) (y' ∘ e.lab) with ⟨-, h⟩ | h
  · exact h
  · show physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (y' ∘ e.lab) e.cc.E ∈ _
    rw [h]; exact one_mem _

/-- At a sample with nonnegative strengths, `0 ≤ d ≤ Σ_{ij} r_ij²`. -/
private theorem ct_trans_bd (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ transEnergy (e.state w A y) ∧
      transEnergy (e.state w A y) ≤ ∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j := by
  have hU := ct_state_unit' e hσ hτ0 hτ1 A y
  have hc : ∀ i j : Site e.N, 0 ≤ chordSq e.N i j := fun i j => by
    rw [← ct_siteVec_sq]; exact sq_nonneg _
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (hc i j), ?_⟩
  unfold transEnergy
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have : chordSq e.N i i = 0 := by rw [← ct_siteVec_sq]; simp
    rw [this]; simp
  · have h1 : ‖(e.state w A y - 1) i j‖ ^ 2 ≤ 1 := by
      have : ‖(e.state w A y - 1) i j‖ = ‖e.state w A y i j‖ := by
        simp [Matrix.sub_apply, Matrix.one_apply_ne hij]
      rw [this]
      calc ‖e.state w A y i j‖ ^ 2 ≤ ∑ c, ‖e.state w A y i c‖ ^ 2 :=
            Finset.single_le_sum (f := fun c => ‖e.state w A y i c‖ ^ 2)
              (fun c _ => sq_nonneg _) (Finset.mem_univ j)
        _ = 1 := ct_row_norm hU i
    nlinarith [hc i j]

/-- `d(S(A, y))` is measurable in the sample and the shifts. -/
private theorem ct_trans_meas (e : Experiment) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) :=
  (ct_entry_meas (fun i k => ct_state_meas e A i k continuous_fst continuous_snd)).2.2

/-- `|∫ G dν^A|` mixed over the closed sets at a time `s ≥ 0` is at most a bound of `G`. -/
private theorem ct_mix_le {m : ℕ} (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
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
private theorem ct_mix_nonneg {m : ℕ} (ν : Fin m → Measure ℝ)
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} (hG : ∀ A y, 0 ≤ G A y) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ clockMix ν G s := by
  unfold clockMix clockWeight
  have : 0 ≤ 1 - Real.exp (-s) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
  exact Finset.sum_nonneg fun A _ => mul_nonneg (by positivity)
    (integral_nonneg fun y => hG A y)

/-- The expected energy at node `k` of the grid: `∫ E_clock d(s_k) d law = V f̄(s_k)`. -/
private theorem ct_energy_node (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ ≤ 1) {n : ℕ} (g : GridNodes n)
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
    ct_grid_meas e (G := fun w A y => transEnergy (e.state w A y)) (ct_trans_meas e) k
  have h1 : ∀ᵐ w ∂e.law, ∀ ω' : ClockSpace (Fin 1) n e.m,
      ‖transEnergy (e.state w (clockRung ω' k) (clockY ω' k))‖ ≤
        (∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j) := by
    filter_upwards [hlaw] with w hw ω'
    have := ct_trans_bd e hw hτ0 hτ1 (clockRung ω' k) (clockY ω' k)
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
      (G := fun A y => transEnergy (e.state w A y))
      (Gb := (∑ i : Site e.N, ∑ j : Site e.N, chordSq e.N i j))
      (fun A => ?_) (fun A y => ?_) k
    · exact (ct_entry_meas (fun i k => ct_state_meas e A i k (f := fun _ => w) (g := id)
        continuous_const continuous_id)).2.2
    · have := ct_trans_bd e hw hτ0 hτ1 A y
      rw [abs_of_nonneg this.1]; exact this.2
  rw [integral_congr_ae hw]
  unfold Experiment.energy Experiment.mean
  have hN : ((e.N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne e.N))
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- `𝔣 ≥ 0` and `f̄(s) ≤ 𝔣` on `[0, T]` (§42.3.1). -/
private theorem ct_fsup (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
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
      refine ⟨ct_mix_nonneg _ (fun A y => (ct_trans_bd e hw hτ0 hτ1 A y).1) hs, ?_⟩
      rw [Real.norm_eq_abs]
      refine ct_mix_le _ (fun A y => ?_) hs
      have := ct_trans_bd e hw hτ0 hτ1 A y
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

/-! ### The copy entries of an open ordinary copy, (41.16) -/

section CopyAlg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype ι] in
/-- `p_i > 0` for `0 < τ < 1` and `n_cp ≥ 1`. -/
private theorem ct_copyP_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 < copyP τ A i := by
  have hn : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn
  unfold copyP
  refine div_pos hβ ?_
  unfold copyT
  have := mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) (openCount A i))
  linarith

omit [Fintype ι] in
/-- The squares of the entries of `J` in the column of `j` sum to `1`: `τ/t_j + n_j p_j = 1`
(§37.2.1). -/
private theorem ct_iso_col {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (j : ι) : ∑ o : Option (Fin ncp), copyIso τ A (j, o) j ^ 2 = 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have ht : 0 < copyT τ A j := by
    unfold copyT
    have := mul_nonneg hβ (Nat.cast_nonneg (α := ℝ) (openCount A j))
    linarith
  have hp : 0 ≤ copyP τ A j := div_nonneg hβ ht.le
  rw [Fintype.sum_option]
  have h1 : ∀ k : Fin ncp, copyIso τ A (j, some k) j ^ 2 =
      if (j, k) ∉ A then copyP τ A j else 0 := by
    intro k
    by_cases hk : (j, k) ∈ A <;> simp [copyIso, hk, Real.sq_sqrt hp]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [copyIso, ite_true, Option.elim_none]
  rw [Real.sq_sqrt (div_nonneg hτ0.le ht.le)]
  have hn : (((Finset.univ.filter fun k : Fin ncp => (j, k) ∉ A).card : ℕ) : ℝ) =
      openCount A j := rfl
  rw [hn]
  unfold copyP
  have hT : copyT τ A j = τ + copyBeta τ ncp * openCount A j := rfl
  field_simp
  rw [hT]
  ring

/-- The row of an open ordinary copy `b = (j, k)` meets the copies of a site `l ≠ j` with total
weight `Σ_o |Ŝ_{b(l,o)}|² = p_j W_jl`. -/
private theorem ct_row_sq {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {A : Finset (ι × Fin ncp)}
    {j l : ι} {k : Fin ncp} (h : (j, k) ∉ A) (hl : l ≠ j) (S : Matrix ι ι ℂ) :
    ∑ o : Option (Fin ncp), ‖copyMatrix τ A S (j, some k) (l, o)‖ ^ 2 =
      copyP τ A j * scatW S j l := by
  have hp := ct_copyP_nonneg hτ0 hτ1 A j
  have hterm : ∀ o : Option (Fin ncp), ‖copyMatrix τ A S (j, some k) (l, o)‖ ^ 2 =
      copyP τ A j * scatW S j l * copyIso τ A (l, o) l ^ 2 := by
    intro o
    have hne : ((j, some k) : CopyIdx ι ncp) ≠ (l, o) := fun e => hl (congrArg Prod.fst e).symm
    rw [ct_copyMatrix_apply, Matrix.one_apply_ne hne, zero_add]
    dsimp only
    rw [ct_copyIso_some, ite_eq_right h, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      Real.sq_sqrt hp]
    unfold scatW
    ring
  rw [Finset.sum_congr rfl fun o _ => hterm o, ← Finset.mul_sum, ct_iso_col hτ0 hτ1, mul_one]

/-- `D̂_b = p_j D_j`, `D_j = Σ_l W_jl (X_l − X_j)`, for an open ordinary copy `b` at `j` and
unitary `S` (41.16) [eq:SB11]. -/
private theorem ct_vecD_copy {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp) {A : Finset (ι × Fin ncp)} {j : ι}
    {k : Fin ncp} (h : (j, k) ∉ A) (X : ι → F) :
    vecD (copyMatrix τ A S) (fun c => X c.1) (j, some k) = copyP τ A j • rowCent (scatW S) X j := by
  have hU := copyMatrix_mem_unitaryGroup hτ0 hτ1 hncp A hS
  rw [ct_vecD_eq hU, rowCent, Finset.smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [← Finset.sum_smul, smul_smul]
  by_cases hl : l = j
  · subst hl
    simp
  · rw [ct_row_sq hτ0 hτ1 h hl]

/-- `d̂_b = p_j d_j` for an open ordinary copy `b` at `j` and unitary `S` (41.16) [eq:SB11]. -/
private theorem ct_cRowE_copy {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp) {A : Finset (ι × Fin ncp)} {j : ι}
    {k : Fin ncp} (h : (j, k) ∉ A) (X : ι → F) :
    cRowE (copyMatrix τ A S) (fun c => X c.1) (j, some k) = copyP τ A j * rowEn (scatW S) X j := by
  have hU := copyMatrix_mem_unitaryGroup hτ0 hτ1 hncp A hS
  rw [ct_cRowE_eq hU, rowEn, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [← Finset.sum_mul]
  by_cases hl : l = j
  · subst hl
    simp
  · rw [ct_row_sq hτ0 hτ1 h hl, norm_sub_rev]
    ring

/-- `α_i = −2 Re B_ii` for unitary `S`. -/
private theorem ct_alpha_eq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i = -2 * ((S - 1) i i).re := by
  have hrow' : ∑ j, ‖S i j‖ ^ 2 = 1 := ct_row_norm hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 + (if i = j then 1 - 2 * (S i i).re else 0) := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, ite_true, Complex.sq_norm,
        Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    · simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hij]
  unfold scatAlpha scatW
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, hrow',
    Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
  ring

/-- `W_ij ≤ α_i`. -/
private theorem ct_W_le_alpha (S : Matrix ι ι ℂ) (i j : ι) : scatW S i j ≤ scatAlpha S i :=
  Finset.single_le_sum (f := fun j => scatW S i j) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- `α_i ≥ 0`. -/
private theorem ct_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `ϖ_b = p_j α_j − p_j² W_jj` for an open ordinary copy `b` at `j` and unitary `S`
(41.16) [eq:SB11]. -/
private theorem ct_cAp_copy {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp) {A : Finset (ι × Fin ncp)} {j : ι}
    {k : Fin ncp} (h : (j, k) ∉ A) :
    cAp (copyMatrix τ A S) (j, some k) =
      copyP τ A j * scatAlpha S j - copyP τ A j ^ 2 * scatW S j j := by
  rw [cAp, copyMatrix_self hτ0 hτ1 hncp h S]
  have hα := ct_alpha_eq hS j
  have hW : scatW S j j = ‖(S - 1) j j‖ ^ 2 := rfl
  have hnorm : ‖1 + (copyP τ A j : ℂ) * (S - 1) j j‖ ^ 2 =
      1 + 2 * copyP τ A j * ((S - 1) j j).re + copyP τ A j ^ 2 * scatW S j j := by
    rw [hW, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  rw [hnorm]
  linear_combination (-copyP τ A j) * hα

/-- `ϖ_b ≥ (7/8) p_j α_j` for an open ordinary copy `b` at `j`, `p_j ≤ 1/32`. -/
private theorem ct_cAp_ge {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp) {A : Finset (ι × Fin ncp)} {j : ι}
    {k : Fin ncp} (h : (j, k) ∉ A) (hp : copyP τ A j ≤ 1 / 32) :
    7 / 8 * (copyP τ A j * scatAlpha S j) ≤ cAp (copyMatrix τ A S) (j, some k) := by
  rw [ct_cAp_copy hS hτ0 hτ1 hncp h]
  have hp0 := ct_copyP_nonneg hτ0 hτ1 A j
  have hW := ct_W_le_alpha S j j
  have hα := ct_alpha_nonneg S j
  have h1 : copyP τ A j ^ 2 * scatW S j j ≤ copyP τ A j ^ 2 * scatAlpha S j :=
    mul_le_mul_of_nonneg_left hW (sq_nonneg _)
  nlinarith [mul_nonneg hp0 hα]

omit [DecidableEq ι] in
/-- `0 ≤ Z_j(X) ≤ d_j(X)` for nonnegative weights. -/
private theorem ct_rowZ_le {W : ι → ι → ℝ} (hW : ∀ i k, 0 ≤ W i k) (X : ι → F) (j : ι) :
    0 ≤ rowZ W X j ∧ rowZ W X j ≤ rowEn W X j := by
  have hα : 0 ≤ wAlpha W j := Finset.sum_nonneg fun k _ => hW j k
  have hd : 0 ≤ rowEn W X j := Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (sq_nonneg _)
  refine ⟨div_nonneg (sq_nonneg _) hα, ?_⟩
  rcases hα.eq_or_lt with h0 | hpos
  · rw [rowZ, ← h0, div_zero]; exact hd
  · rw [rowZ, div_le_iff₀ hpos]
    have h1 : ‖rowCent W X j‖ ≤ ∑ k, W j k * ‖X j - X k‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      rw [norm_smul, Real.norm_of_nonneg (hW j k), norm_sub_rev]
    have h2 : (∑ k, W j k * ‖X j - X k‖) ^ 2 ≤
        (∑ k, Real.sqrt (W j k) ^ 2) * ∑ k, (Real.sqrt (W j k) * ‖X j - X k‖) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (W j k))
        (fun k => Real.sqrt (W j k) * ‖X j - X k‖)
      refine le_trans (le_of_eq ?_) this
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hW j k)]
    have h3 : (∑ k, Real.sqrt (W j k) ^ 2) = wAlpha W j :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hW j k)
    have h4 : ∑ k, (Real.sqrt (W j k) * ‖X j - X k‖) ^ 2 = rowEn W X j :=
      Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hW j k)]
    rw [h3, h4] at h2
    have h0 : 0 ≤ ‖rowCent W X j‖ := norm_nonneg _
    calc ‖rowCent W X j‖ ^ 2 ≤ (∑ k, W j k * ‖X j - X k‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ wAlpha W j * rowEn W X j := h2
      _ = rowEn W X j * wAlpha W j := mul_comm _ _

/-- `Σ_{c ∈ 𝒜} p_{c.1} f_{c.1} ≤ Σ_i f_i` over the open ordinary copies, `f ≥ 0`. -/
private theorem ct_open_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} {Mk : Finset ι} {s : Finset (CopyIdx ι ncp)}
    (hs : s ⊆ activeCopies Mk A) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ c ∈ s, copyP τ A c.1 * f c.1 ≤ ∑ i, f i := by
  have hp0 : ∀ i, 0 ≤ copyP τ A i := fun i => (ct_copyP_pos hτ0 hτ1 hncp A i).le
  have hsub : s ⊆ activeCopies Finset.univ A := fun c hc => by
    have := hs hc
    simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
    exact this.2
  have hopen : ∑ c ∈ activeCopies Finset.univ A, copyP τ A c.1 * f c.1 =
      ∑ i, copyOmega τ A i * f i := by
    rw [activeCopies, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option]
    simp only [Finset.mem_univ, true_and, reduceCtorEq, false_and, exists_false, ite_false,
      zero_add, Option.some.injEq, exists_eq_left']
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    unfold copyOmega openCount
    ring
  have hω : ∀ i, copyOmega τ A i ≤ 1 := by
    intro i
    have hn : (0 : ℝ) < ncp := by exact_mod_cast hncp
    have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn
    have hc : (0 : ℝ) ≤ openCount A i := Nat.cast_nonneg _
    have ht : 0 < copyT τ A i := by
      unfold copyT
      nlinarith
    unfold copyOmega copyP
    rw [← mul_div_assoc, div_le_one ht]
    unfold copyT
    nlinarith
  calc ∑ c ∈ s, copyP τ A c.1 * f c.1
      ≤ ∑ c ∈ activeCopies Finset.univ A, copyP τ A c.1 * f c.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => mul_nonneg (hp0 _) (hf _)
    _ = ∑ i, copyOmega τ A i * f i := hopen
    _ ≤ ∑ i, f i := Finset.sum_le_sum fun i _ => by
        have := hf i
        nlinarith [hω i]

/-- An active copy is an open ordinary copy. -/
private theorem ct_active {A : Finset (ι × Fin ncp)} {Mk : Finset ι} {c : CopyIdx ι ncp}
    (hc : c ∈ activeCopies Mk A) : ∃ k, c = (c.1, some k) ∧ (c.1, k) ∉ A := by
  simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨-, k, hk, hA⟩ := hc
  exact ⟨k, Prod.ext rfl hk, hA⟩

end CopyAlg

/-! ### The weights of the centroids and the bound of `V₊`, §42.4.3 [step:FV3] -/

section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [DecidableEq ι] in
/-- The weight `K_j = (8/7)(θ_j + (8/7) Σ_l θ_l W_jl/α_j)` of the row `j` in the bound of
`V_*` by the row centroids. -/
def centroidTerms_K (W : ι → ι → ℝ) (θ : ι → ℝ) (j : ι) : ℝ :=
  8 / 7 * (θ j + 8 / 7 * ((∑ l, θ l * W j l) / wAlpha W j))

omit [DecidableEq ι] in
/-- `0 ≤ K_j ≤ 120/49` for nonnegative weights and scores in `[0, 1]`. -/
private theorem ct_K_mem {W : ι → ι → ℝ} (hW : ∀ i k, 0 ≤ W i k) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (j : ι) :
    0 ≤ centroidTerms_K W θ j ∧ centroidTerms_K W θ j ≤ 120 / 49 := by
  have hα : 0 ≤ wAlpha W j := Finset.sum_nonneg fun k _ => hW j k
  have hs0 : 0 ≤ ∑ l, θ l * W j l := Finset.sum_nonneg fun l _ => mul_nonneg (hθ l).1 (hW j l)
  have hs1 : ∑ l, θ l * W j l ≤ wAlpha W j := Finset.sum_le_sum fun l _ => by
    have := hW j l
    nlinarith [(hθ l).2]
  have hq0 : 0 ≤ (∑ l, θ l * W j l) / wAlpha W j := div_nonneg hs0 hα
  have hq1 : (∑ l, θ l * W j l) / wAlpha W j ≤ 1 := by
    rcases hα.eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · exact (div_le_one h).2 hs1
  unfold centroidTerms_K
  constructor <;> nlinarith [(hθ j).1, (hθ j).2]

omit [DecidableEq ι] in
/-- `Σ_j K_j α_j ≤ (120/49) Σ_j θ_j α_j` for symmetric nonnegative weights. -/
private theorem ct_K_alpha {W : ι → ι → ℝ} (hW : ∀ i k, 0 ≤ W i k)
    (hsym : ∀ i k, W i k = W k i) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    ∑ j, centroidTerms_K W θ j * wAlpha W j ≤ 120 / 49 * ∑ j, θ j * wAlpha W j := by
  have hterm : ∀ j, centroidTerms_K W θ j * wAlpha W j ≤
      8 / 7 * (θ j * wAlpha W j) + 64 / 49 * ∑ l, θ l * W j l := by
    intro j
    have hα : 0 ≤ wAlpha W j := Finset.sum_nonneg fun k _ => hW j k
    have hs0 : 0 ≤ ∑ l, θ l * W j l := Finset.sum_nonneg fun l _ => mul_nonneg (hθ l).1 (hW j l)
    have e : centroidTerms_K W θ j * wAlpha W j = 8 / 7 * (θ j * wAlpha W j) +
        64 / 49 * ((∑ l, θ l * W j l) / wAlpha W j * wAlpha W j) := by
      unfold centroidTerms_K; ring
    have hq : (∑ l, θ l * W j l) / wAlpha W j * wAlpha W j ≤ ∑ l, θ l * W j l := by
      rcases hα.eq_or_lt with h | h
      · rw [← h, mul_zero]; exact hs0
      · rw [div_mul_cancel₀ _ h.ne']
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 64 / 49)]
  have hswap : ∑ j, ∑ l, θ l * W j l = ∑ l, θ l * wAlpha W l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [wAlpha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hsym]
  calc ∑ j, centroidTerms_K W θ j * wAlpha W j
      ≤ ∑ j, (8 / 7 * (θ j * wAlpha W j) + 64 / 49 * ∑ l, θ l * W j l) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = 8 / 7 * (∑ j, θ j * wAlpha W j) + 64 / 49 * ∑ j, ∑ l, θ l * W j l := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 120 / 49 * ∑ j, θ j * wAlpha W j := by rw [hswap]; ring

/-- `|Ŝ_{ba}|² = p_j p_l W_jl` for distinct open ordinary copies `b` at `j`, `a` at `l`. -/
private theorem ct_pair_sq {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {A : Finset (ι × Fin ncp)}
    (S : Matrix ι ι ℂ) {j l : ι} {k₁ k₂ : Fin ncp} (h₁ : (j, k₁) ∉ A) (h₂ : (l, k₂) ∉ A)
    (hne : ((j, some k₁) : CopyIdx ι ncp) ≠ (l, some k₂)) :
    ‖copyMatrix τ A S (j, some k₁) (l, some k₂)‖ ^ 2 =
      copyP τ A j * copyP τ A l * scatW S j l := by
  rw [ct_copyMatrix_apply, Matrix.one_apply_ne hne, zero_add]
  dsimp only
  rw [ct_copyIso_some, ct_copyIso_some, ite_eq_right h₁, ite_eq_right h₂, norm_mul, norm_mul,
    Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    Real.sq_sqrt (ct_copyP_nonneg hτ0 hτ1 A j), Real.sq_sqrt (ct_copyP_nonneg hτ0 hτ1 A l)]
  unfold scatW
  ring

/-- `V_*(θ) ≥ 0` for unitary `S` and `θ ≥ 0`. -/
private theorem ct_vstar_nonneg {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (𝒜 : Finset ι) (X : ι → F) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) : 0 ≤ scoreVstar 𝒜 S X θ := by
  have hap := ct_cAp_nonneg hS
  unfold scoreVstar scoreV0
  refine add_nonneg (Finset.sum_nonneg fun a _ => ?_) (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => ?_)
  · exact div_nonneg (mul_nonneg (hθ a) (sq_nonneg _)) (hap a)
  · exact div_nonneg (mul_nonneg (mul_nonneg (hθ a) (div_nonneg (sq_nonneg _) (hap b)))
      (sq_nonneg _)) (hap b)

/-- `V₊(θ) ≥ 0` for unitary `S` and `θ ≥ 0`. -/
private theorem ct_vplus_nonneg {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (𝒜 : Finset ι) (X : ι → F) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) : 0 ≤ scoreVplus 𝒜 S X θ := by
  have hap := ct_cAp_nonneg hS
  have hu : ∀ a b, 0 ≤ cU S a b := fun a b => div_nonneg (sq_nonneg _) (mul_nonneg (hap a) (hap b))
  unfold scoreVplus
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  have hY : 0 ≤ vecYsq S X a c := by unfold vecYsq; positivity
  have hf : 0 ≤ cU S a b * cU S b c / (1 + cU S a b + cU S b c) :=
    div_nonneg (mul_nonneg (hu a b) (hu b c)) (by linarith [hu a b, hu b c])
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hθ a) (hθ c)) (hap b)) hf) hY

/-- The centroid bound of §42.4.3 [step:FV3]: for unitary `S` and `p ≤ 1/32`,
`V_*(θ) ≤ Σ_j K_j Z_j(X)` over the active copies, with copy scores `θ_{c.1}`. -/
private theorem ct_vstar_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) (A : Finset (ι × Fin ncp))
    (hp : ∀ i, copyP τ A i ≤ 1 / 32) (Mk : Finset ι) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (X : ι → F) :
    scoreVstar (activeCopies Mk A) (copyMatrix τ A S) (fun c => X c.1) (fun c => θ c.1) ≤
      ∑ j, centroidTerms_K (scatW S) θ j * rowZ (scatW S) X j := by
  set 𝒜 := activeCopies Mk A with h𝒜
  set Sh := copyMatrix τ A S with hSh
  set Xh : CopyIdx ι ncp → F := fun c => X c.1 with hXh
  have hU : Sh ∈ unitaryGroup (CopyIdx ι ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hW0 : ∀ i k, 0 ≤ scatW S i k := fun _ _ => sq_nonneg _
  have hwa : ∀ j, wAlpha (scatW S) j = scatAlpha S j := fun _ => rfl
  have hb : ∀ b ∈ 𝒜, θ b.1 * ‖vecD Sh Xh b‖ ^ 2 / cAp Sh b +
      ∑ a ∈ 𝒜.erase b, θ a.1 * cP Sh b a * ‖vecD Sh Xh b‖ ^ 2 / cAp Sh b ≤
      copyP τ A b.1 * (centroidTerms_K (scatW S) θ b.1 * rowZ (scatW S) X b.1) := by
    rintro ⟨j, o⟩ hb
    obtain ⟨k₁, hbk, hA⟩ := ct_active hb
    have ho : o = some k₁ := congrArg Prod.snd hbk
    subst ho
    dsimp only at hA ⊢
    have hp0 := ct_copyP_nonneg hτ0 hτ1.le A j
    have hpp := ct_copyP_pos hτ0 hτ1 hncp A j
    set q := ‖vecD Sh Xh (j, some k₁)‖ ^ 2 / cAp Sh (j, some k₁) with hq
    have hq0 : 0 ≤ q := div_nonneg (sq_nonneg _) (ct_cAp_nonneg hU _)
    have hc := ct_cAp_ge hS hτ0 hτ1.le hncp hA (hp j)
    have hqle : q ≤ 8 / 7 * copyP τ A j * rowZ (scatW S) X j := by
      have hD : vecD Sh Xh (j, some k₁) = copyP τ A j • rowCent (scatW S) X j :=
        ct_vecD_copy hS hτ0 hτ1.le hncp hA X
      rw [hq, hD, norm_smul, Real.norm_of_nonneg hp0, mul_pow]
      rcases (ct_alpha_nonneg S j).eq_or_lt with hα0 | hαpos
      · have hW0' : ∀ l, scatW S j l = 0 := fun l =>
          le_antisymm (hα0 ▸ ct_W_le_alpha S j l) (sq_nonneg _)
        have hD0 : rowCent (scatW S) X j = 0 := by simp [rowCent, hW0']
        simp [hD0, rowZ]
      · have hden : 0 < 7 / 8 * (copyP τ A j * scatAlpha S j) := by positivity
        calc copyP τ A j ^ 2 * ‖rowCent (scatW S) X j‖ ^ 2 / cAp Sh (j, some k₁)
            ≤ copyP τ A j ^ 2 * ‖rowCent (scatW S) X j‖ ^ 2 /
                (7 / 8 * (copyP τ A j * scatAlpha S j)) :=
              div_le_div_of_nonneg_left (by positivity) hden hc
          _ = 8 / 7 * copyP τ A j * rowZ (scatW S) X j := by
              rw [rowZ, hwa]
              field_simp
    have hcP : ∀ a ∈ 𝒜.erase (j, some k₁),
        cP Sh (j, some k₁) a ≤ 8 / 7 * (copyP τ A a.1 * scatW S j a.1 / scatAlpha S j) := by
      rintro ⟨l, o'⟩ ha
      obtain ⟨hne, ha'⟩ := Finset.mem_erase.1 ha
      obtain ⟨k₂, hak, hA₂⟩ := ct_active ha'
      have ho' : o' = some k₂ := congrArg Prod.snd hak
      subst ho'
      dsimp only at hA₂ ⊢
      have hsq := ct_pair_sq hτ0 hτ1.le S hA hA₂ (Ne.symm hne)
      unfold cP
      rw [hsq]
      rcases (ct_alpha_nonneg S j).eq_or_lt with hα0 | hαpos
      · have hW0' : scatW S j l = 0 :=
          le_antisymm (hα0 ▸ ct_W_le_alpha S j l) (sq_nonneg _)
        rw [hW0', mul_zero, zero_div, mul_zero, zero_div, mul_zero]
      · have hden : 0 < 7 / 8 * (copyP τ A j * scatAlpha S j) := by positivity
        have hpl := ct_copyP_nonneg hτ0 hτ1.le A l
        calc copyP τ A j * copyP τ A l * scatW S j l / cAp Sh (j, some k₁)
            ≤ copyP τ A j * copyP τ A l * scatW S j l /
                (7 / 8 * (copyP τ A j * scatAlpha S j)) :=
              div_le_div_of_nonneg_left (by have := hW0 j l; positivity) hden hc
          _ = 8 / 7 * (copyP τ A l * scatW S j l / scatAlpha S j) := by
              field_simp
    have hsum : ∑ a ∈ 𝒜.erase (j, some k₁), θ a.1 * cP Sh (j, some k₁) a ≤
        8 / 7 * ((∑ l, θ l * scatW S j l) / scatAlpha S j) := by
      calc ∑ a ∈ 𝒜.erase (j, some k₁), θ a.1 * cP Sh (j, some k₁) a
          ≤ ∑ a ∈ 𝒜.erase (j, some k₁),
              θ a.1 * (8 / 7 * (copyP τ A a.1 * scatW S j a.1 / scatAlpha S j)) :=
            Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hcP a ha) (hθ a.1).1
        _ = 8 / 7 * ((∑ a ∈ 𝒜.erase (j, some k₁),
              copyP τ A a.1 * (θ a.1 * scatW S j a.1)) / scatAlpha S j) := by
            rw [Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
        _ ≤ 8 / 7 * ((∑ l, θ l * scatW S j l) / scatAlpha S j) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_
              (ct_alpha_nonneg S j)) (by norm_num)
            exact ct_open_le hτ0 hτ1 hncp (Finset.erase_subset _ _)
              fun l => mul_nonneg (hθ l).1 (hW0 j l)
    have e1 : θ j * ‖vecD Sh Xh (j, some k₁)‖ ^ 2 / cAp Sh (j, some k₁) +
        ∑ a ∈ 𝒜.erase (j, some k₁), θ a.1 * cP Sh (j, some k₁) a *
          ‖vecD Sh Xh (j, some k₁)‖ ^ 2 / cAp Sh (j, some k₁) =
        q * (θ j + ∑ a ∈ 𝒜.erase (j, some k₁), θ a.1 * cP Sh (j, some k₁) a) := by
      rw [mul_add, Finset.mul_sum, hq]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    rw [e1]
    have hB' : 0 ≤ θ j + 8 / 7 * ((∑ l, θ l * scatW S j l) / scatAlpha S j) := by
      have h1 : 0 ≤ (∑ l, θ l * scatW S j l) / scatAlpha S j :=
        div_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (hθ l).1 (hW0 j l))
          (ct_alpha_nonneg S j)
      have := (hθ j).1
      positivity
    calc q * (θ j + ∑ a ∈ 𝒜.erase (j, some k₁), θ a.1 * cP Sh (j, some k₁) a)
        ≤ q * (θ j + 8 / 7 * ((∑ l, θ l * scatW S j l) / scatAlpha S j)) :=
          mul_le_mul_of_nonneg_left (by linarith) hq0
      _ ≤ 8 / 7 * copyP τ A j * rowZ (scatW S) X j *
            (θ j + 8 / 7 * ((∑ l, θ l * scatW S j l) / scatAlpha S j)) :=
          mul_le_mul_of_nonneg_right hqle hB'
      _ = copyP τ A j * (centroidTerms_K (scatW S) θ j * rowZ (scatW S) X j) := by
          unfold centroidTerms_K
          rw [hwa]
          ring
  have hswap : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, θ a.1 * cP Sh b a * ‖vecD Sh Xh b‖ ^ 2 / cAp Sh b =
      ∑ b ∈ 𝒜, ∑ a ∈ 𝒜.erase b, θ a.1 * cP Sh b a * ‖vecD Sh Xh b‖ ^ 2 / cAp Sh b := by
    refine Finset.sum_comm' fun a b => ?_
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨ha, hba, hb⟩; exact ⟨⟨fun h => hba h.symm, ha⟩, hb⟩
    · rintro ⟨⟨hab, ha⟩, hb⟩; exact ⟨ha, fun h => hab h.symm, hb⟩
  have hK0 : ∀ j, 0 ≤ centroidTerms_K (scatW S) θ j * rowZ (scatW S) X j := fun j =>
    mul_nonneg (ct_K_mem hW0 hθ j).1 (ct_rowZ_le hW0 X j).1
  calc scoreVstar 𝒜 Sh Xh (fun c => θ c.1)
      = ∑ b ∈ 𝒜, (θ b.1 * ‖vecD Sh Xh b‖ ^ 2 / cAp Sh b +
          ∑ a ∈ 𝒜.erase b, θ a.1 * cP Sh b a * ‖vecD Sh Xh b‖ ^ 2 / cAp Sh b) := by
        unfold scoreVstar scoreV0
        rw [hswap, Finset.sum_add_distrib]
    _ ≤ ∑ b ∈ 𝒜, copyP τ A b.1 * (centroidTerms_K (scatW S) θ b.1 * rowZ (scatW S) X b.1) :=
        Finset.sum_le_sum hb
    _ ≤ ∑ j, centroidTerms_K (scatW S) θ j * rowZ (scatW S) X j :=
        ct_open_le hτ0 hτ1 hncp (subset_refl _) hK0

/-- The total of `V₊`: for unitary `S` and scores in `[0, 1]`, `V₊(θ) ≤ Σ_i d_i(X)` over the
active copies (TeX of §42.4.3 [step:FV3]: `V₊ ≤ d(X'_y)`). -/
private theorem ct_vplus_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) (A : Finset (ι × Fin ncp)) (Mk : Finset ι)
    {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (X : ι → F) :
    scoreVplus (activeCopies Mk A) (copyMatrix τ A S) (fun c => X c.1) (fun c => θ c.1) ≤
      ∑ i, rowEn (scatW S) X i := by
  set 𝒜 := activeCopies Mk A with h𝒜
  set Sh := copyMatrix τ A S with hSh
  set Xh : CopyIdx ι ncp → F := fun c => X c.1 with hXh
  have hU : Sh ∈ unitaryGroup (CopyIdx ι ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hY : ∀ a c, 0 ≤ vecYsq Sh Xh a c := fun a c => by unfold vecYsq; positivity
  have hap : ∀ a, 0 ≤ cAp Sh a := ct_cAp_nonneg hU
  have hu : ∀ a b, 0 ≤ cU Sh a b := fun a b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (hap a) (hap b))
  have hE0 : ∀ a, 0 ≤ cRowE Sh Xh a := fun a => Finset.sum_nonneg fun c _ => hY a c
  have hwt : ∀ a, ∑ b ∈ 𝒜.erase a, cAp Sh b * cU Sh a b ≤ 1 := by
    intro a
    have h1 : ∀ b, cAp Sh b * cU Sh a b ≤ ‖Sh a b‖ ^ 2 / cAp Sh a := by
      intro b
      rcases (hap b).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]; exact div_nonneg (sq_nonneg _) (hap a)
      · rcases (hap a).eq_or_lt with h0' | hpos'
        · rw [cU, ← h0', zero_mul, div_zero, mul_zero]
        · rw [cU]
          field_simp
          exact le_rfl
    calc ∑ b ∈ 𝒜.erase a, cAp Sh b * cU Sh a b
        ≤ ∑ b ∈ Finset.univ.erase a, ‖Sh a b‖ ^ 2 / cAp Sh a := by
          refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase _ (Finset.subset_univ _))
            fun b _ _ => div_nonneg (sq_nonneg _) (hap a)
      _ = cAp Sh a / cAp Sh a := by rw [← Finset.sum_div, ← ct_cAp_row hU]
      _ ≤ 1 := div_self_le_one _
  have hterm : ∀ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
      θ a.1 * θ c.1 * cAp Sh b * (cU Sh a b * cU Sh b c / (1 + cU Sh a b + cU Sh b c)) *
        vecYsq Sh Xh a c ≤ cRowE Sh Xh a := by
    intro a _
    calc ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
          θ a.1 * θ c.1 * cAp Sh b * (cU Sh a b * cU Sh b c / (1 + cU Sh a b + cU Sh b c)) *
            vecYsq Sh Xh a c
        ≤ ∑ b ∈ 𝒜.erase a, ∑ c, cAp Sh b * cU Sh a b * vecYsq Sh Xh a c := by
          refine Finset.sum_le_sum fun b _ => ?_
          refine (Finset.sum_le_sum fun c _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun c _ _ => mul_nonneg (mul_nonneg (hap b) (hu a b)) (hY a c))
          have hfr : cU Sh a b * cU Sh b c / (1 + cU Sh a b + cU Sh b c) ≤ cU Sh a b := by
            rw [div_le_iff₀ (by linarith [hu a b, hu b c])]
            nlinarith [hu a b, hu b c]
          have hfr0 : 0 ≤ cU Sh a b * cU Sh b c / (1 + cU Sh a b + cU Sh b c) :=
            div_nonneg (mul_nonneg (hu a b) (hu b c)) (by linarith [hu a b, hu b c])
          have hθ2 : θ a.1 * θ c.1 ≤ 1 := by
            nlinarith [(hθ a.1).1, (hθ a.1).2, (hθ c.1).1, (hθ c.1).2]
          have hθ0 : 0 ≤ θ a.1 * θ c.1 := mul_nonneg (hθ a.1).1 (hθ c.1).1
          have h2 : cAp Sh b * (cU Sh a b * cU Sh b c / (1 + cU Sh a b + cU Sh b c)) *
              vecYsq Sh Xh a c ≤ cAp Sh b * cU Sh a b * vecYsq Sh Xh a c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfr (hap b)) (hY a c)
          have h3 : 0 ≤ cAp Sh b * (cU Sh a b * cU Sh b c / (1 + cU Sh a b + cU Sh b c)) *
              vecYsq Sh Xh a c := mul_nonneg (mul_nonneg (hap b) hfr0) (hY a c)
          calc θ a.1 * θ c.1 * cAp Sh b *
                (cU Sh a b * cU Sh b c / (1 + cU Sh a b + cU Sh b c)) * vecYsq Sh Xh a c
              = (θ a.1 * θ c.1) * (cAp Sh b *
                (cU Sh a b * cU Sh b c / (1 + cU Sh a b + cU Sh b c)) * vecYsq Sh Xh a c) := by
                ring
            _ ≤ 1 * (cAp Sh b * (cU Sh a b * cU Sh b c / (1 + cU Sh a b + cU Sh b c)) *
                vecYsq Sh Xh a c) := mul_le_mul_of_nonneg_right hθ2 h3
            _ ≤ cAp Sh b * cU Sh a b * vecYsq Sh Xh a c := by linarith
      _ = (∑ b ∈ 𝒜.erase a, cAp Sh b * cU Sh a b) * cRowE Sh Xh a := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [cRowE, Finset.mul_sum]
      _ ≤ 1 * cRowE Sh Xh a := mul_le_mul_of_nonneg_right (hwt a) (hE0 a)
      _ = cRowE Sh Xh a := one_mul _
  have hcopy : ∀ a ∈ 𝒜, cRowE Sh Xh a = copyP τ A a.1 * rowEn (scatW S) X a.1 := by
    rintro ⟨j, o⟩ ha
    obtain ⟨k₁, hak, hA⟩ := ct_active ha
    have ho : o = some k₁ := congrArg Prod.snd hak
    subst ho
    exact ct_cRowE_copy hS hτ0 hτ1.le hncp hA X
  calc scoreVplus 𝒜 Sh Xh (fun c => θ c.1) ≤ ∑ a ∈ 𝒜, cRowE Sh Xh a :=
        Finset.sum_le_sum hterm
    _ = ∑ a ∈ 𝒜, copyP τ A a.1 * rowEn (scatW S) X a.1 := Finset.sum_congr rfl hcopy
    _ ≤ ∑ i, rowEn (scatW S) X i := ct_open_le hτ0 hτ1 hncp (subset_refl _) fun i =>
        Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

end Weights

/-! ### Smoothing against the kernel `G_{n,y}` -/

section Smooth

variable {N : ℕ} [NeZero N]

/-- `∫_x g(y − x) (P_{n−1} * u)(x) dx = ∫_x G_{n,y}(x) u(x) dx` for bounded measurable `u`. -/
private theorem ct_conv_swap {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) (y : ℝ × ℝ) :
    ∫ x in torusBox N, g (y - x) * convPrev N n u x =
      ∫ x in torusBox N, gKer N n g y x * u x := by
  cases n with
  | zero => rfl
  | succ n =>
    have := ct_box_finite N
    have hk := ct_kerP (N := N) n
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hint : Integrable (Function.uncurry fun x z : ℝ × ℝ => g (y - x) * (kerP N n x z * u z))
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound (C := C₀ / L ^ 2 * ((sphereC N 1 ^ 2 * 4) * B)) ?_
        (Filter.Eventually.of_forall fun q => ?_)
      · exact ((hg.meas.comp (measurable_const.sub measurable_fst)).mul
          (hk.1.mul (hu.comp measurable_snd))).aestronglyMeasurable
      · show ‖g (y - q.1) * (kerP N n q.1 q.2 * u q.2)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hk.2.1 q.1 q.2).1]
        have hc : 0 ≤ sphereC N 1 ^ 2 * 4 := (hk.2.1 q.1 q.2).1.trans (hk.2.1 q.1 q.2).2
        exact mul_le_mul (ct_dens_abs hg _) (mul_le_mul (hk.2.1 q.1 q.2).2 (hB q.2)
          (abs_nonneg _) hc) (mul_nonneg (hk.2.1 q.1 q.2).1 (abs_nonneg _))
          ((abs_nonneg _).trans (ct_dens_abs hg 0))
    show ∫ x in torusBox N, g (y - x) * ∫ z in torusBox N, kerP N n x z * u z =
      ∫ x in torusBox N, (∫ z in torusBox N, g (y - z) * kerP N n z x) * u x
    calc ∫ x in torusBox N, g (y - x) * ∫ z in torusBox N, kerP N n x z * u z
        = ∫ x in torusBox N, ∫ z in torusBox N, g (y - x) * (kerP N n x z * u z) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          exact (integral_const_mul _ _).symm
      _ = ∫ z in torusBox N, ∫ x in torusBox N, g (y - x) * (kerP N n x z * u z) :=
          integral_integral_swap hint
      _ = ∫ z in torusBox N, (∫ x in torusBox N, g (y - x) * kerP N n x z) * u z := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          show _ = (∫ x in torusBox N, g (y - x) * kerP N n x z) * u z
          rw [← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          show g (y - x) * (kerP N n x z * u z) = g (y - x) * kerP N n x z * u z
          ring

/-- Smoothing a jointly measurable, almost surely bounded function `Φ(ω, x)` against `G_{n,y}`:
measurability and integrability in `(y, ω)`, and `∫_y E ∫_x G_{n,y} Φ = E ∫_x Φ`. -/
private theorem ct_smooth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    {Φ : Ω → ℝ × ℝ → ℝ} (hΦ : Measurable fun p : Ω × (ℝ × ℝ) => Φ p.1 p.2) {B : ℝ}
    (hB : ∀ᵐ ω ∂μ, ∀ x, |Φ ω x| ≤ B) :
    Measurable (fun p : (ℝ × ℝ) × Ω => ∫ x in torusBox N, gKer N n g p.1 x * Φ p.2 x) ∧
    Integrable (fun p : (ℝ × ℝ) × Ω => ∫ x in torusBox N, gKer N n g p.1 x * Φ p.2 x)
      ((volume.restrict (torusBox N)).prod μ) ∧
    (∀ y, Integrable (fun ω => ∫ x in torusBox N, gKer N n g y x * Φ ω x) μ) ∧
    ∫ y in torusBox N, ∫ ω, (∫ x in torusBox N, gKer N n g y x * Φ ω x) ∂μ =
      ∫ ω, (∫ x in torusBox N, Φ ω x) ∂μ := by
  have := ct_box_finite N
  have hfm : Measurable fun q : ((ℝ × ℝ) × Ω) × (ℝ × ℝ) => gKer N n g q.1.1 q.2 * Φ q.1.2 q.2 :=
    ((ct_gKer_meas hg n).comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hΦ.comp (measurable_fst.snd.prodMk measurable_snd))
  have hm : Measurable (fun p : (ℝ × ℝ) × Ω => ∫ x in torusBox N, gKer N n g p.1 x * Φ p.2 x) :=
    (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      hfm.stronglyMeasurable).measurable
  set Bd := C₀ / L ^ 2 * B * (volume.restrict (torusBox N)).real Set.univ with hBd
  have hbd : ∀ ω, (∀ x, |Φ ω x| ≤ B) → ∀ y,
      ‖∫ x in torusBox N, gKer N n g y x * Φ ω x‖ ≤ Bd := by
    intro ω hω y
    refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => ?_)
    have h1 := ct_gKer_bound hg n y x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1]
    exact mul_le_mul h1.2 (hω x) (abs_nonneg _) (h1.1.trans h1.2)
  have hint : Integrable (fun p : (ℝ × ℝ) × Ω => ∫ x in torusBox N, gKer N n g p.1 x * Φ p.2 x)
      ((volume.restrict (torusBox N)).prod μ) := by
    refine Integrable.of_bound (C := Bd) hm.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox N))
      (ν := μ)).ae hB] with p hp
    exact hbd p.2 hp p.1
  have hy : ∀ y, Integrable (fun ω => ∫ x in torusBox N, gKer N n g y x * Φ ω x) μ := fun y =>
    Integrable.of_bound (C := Bd) (hm.comp measurable_prodMk_left).aestronglyMeasurable
      (hB.mono fun ω hω => hbd ω hω y)
  refine ⟨hm, hint, hy, ?_⟩
  rw [integral_integral_swap (f := fun y ω => ∫ x in torusBox N, gKer N n g y x * Φ ω x) hint]
  refine integral_congr_ae ?_
  filter_upwards [hB] with ω hω
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hω 0)
  have hint2 : Integrable (Function.uncurry fun y x : ℝ × ℝ => gKer N n g y x * Φ ω x)
      ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
    refine Integrable.of_bound (C := C₀ / L ^ 2 * B)
      ((ct_gKer_meas hg n).mul
        (hΦ.comp (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    have h1 := ct_gKer_bound hg n q.1 q.2
    show ‖gKer N n g q.1 q.2 * Φ ω q.2‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1]
    exact mul_le_mul h1.2 (hω q.2) (abs_nonneg _) (h1.1.trans h1.2)
  show ∫ y in torusBox N, ∫ x in torusBox N, gKer N n g y x * Φ ω x = ∫ x in torusBox N, Φ ω x
  rw [integral_integral_swap hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∫ y in torusBox N, gKer N n g y x * Φ ω x = Φ ω x
  rw [integral_mul_const, ct_gKer_marg hg n x, one_mul]

/-- `x ↦ d_j(W, f_{R,x})` is integrable on the box and `∫_x d_j(W, f_{R,x}) dx ≤ d_j(W, X⁰)`
for nonnegative weights, `R = 2^n ≤ N`. -/
private theorem ct_rowEn_int {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) {W : Site N → Site N → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) (j : Site N) :
    Integrable (fun x => rowEn W (sphereTest N (2 ^ n) x) j) (volume.restrict (torusBox N)) ∧
    ∫ x in torusBox N, rowEn W (sphereTest N (2 ^ n) x) j ≤ rowEn W (siteVec N) j := by
  have := ct_box_finite N
  obtain ⟨Cp, -, hpair⟩ := sphere_pair
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hint : ∀ k : Site N, Integrable (fun x => W j k *
      ‖sphereTest N (2 ^ n) x j - sphereTest N (2 ^ n) x k‖ ^ 2) (volume.restrict (torusBox N)) :=
    fun k => (ct_sphere_int hR hn j k).const_mul _
  refine ⟨integrable_finsetSum _ fun k _ => hint k, ?_⟩
  unfold rowEn
  rw [integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (((hpair N (2 ^ n) hR1 hn j k).1).trans (min_le_left _ _))
    (hW j k)

/-- `d_j(W, f_{R,x}) ≤ 64 Σ_k W_jk` for nonnegative weights, `R = 2^n ≤ N`. -/
private theorem ct_rowEn_le {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) {W : Site N → Site N → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) (x : ℝ × ℝ) (j : Site N) :
    0 ≤ rowEn W (sphereTest N (2 ^ n) x) j ∧
      rowEn W (sphereTest N (2 ^ n) x) j ≤ ∑ k, W j k * 64 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (sq_nonneg _),
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ct_sphere_dist hR hn x j k) (hW j k)⟩

/-- Measurability of `d_j(W(p), X(p))` and `Z_j(W(p), X(p))` in a parameter. -/
private theorem ct_row_meas {Z : Type*} [MeasurableSpace Z] {W : Z → Site N → Site N → ℝ}
    (hW : ∀ i k, Measurable fun p => W p i k) {X : Z → Site N → EuclideanSpace ℝ (Fin 5)}
    (hX : ∀ i, Measurable fun p => X p i) (j : Site N) :
    Measurable (fun p => rowEn (W p) (X p) j) ∧ Measurable (fun p => rowZ (W p) (X p) j) := by
  refine ⟨?_, ?_⟩
  · unfold rowEn
    exact Finset.measurable_sum _ fun k _ => (hW j k).mul (((hX j).sub (hX k)).norm.pow_const 2)
  · unfold rowZ rowCent wAlpha
    refine ((Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2).div
      (Finset.measurable_sum _ fun k _ => hW j k)
    exact (hW j k).smul ((hX k).sub (hX j))

end Smooth

/-! ### Measurability and bounds of the node quantities -/

section NodeMeas

open Anderson2D.Clock

/-- The weights `W_ij = |(S − 1)_ij|²` of the state at node `k` are measurable. -/
private theorem ct_W_meas (e : Experiment) {n : ℕ} (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ n => scatW (e.nodeS ω k) i j := by
  refine ct_grid_meas e (G := fun w A y => scatW (e.state w A y) i j) (fun A => ?_) k
  have hS := ct_state_meas e A i j (f := Prod.fst) (g := Prod.snd) continuous_fst continuous_snd
  show Measurable fun p : e.Sample × (Fin e.m → ℝ) => ‖(e.state p.1 A p.2 - 1) i j‖ ^ 2
  simp only [Matrix.sub_apply]
  exact (hS.sub_const _).norm.pow_const 2

/-- `α_i` and `e_i = d_i/α_i` of the state at node `k` are measurable. -/
private theorem ct_E_meas (e : Experiment) {n : ℕ} (k : ℕ) (i : Site e.N) :
    Measurable (fun ω : e.GridΩ n => scatAlpha (e.nodeS ω k) i) ∧
    Measurable fun ω : e.GridΩ n => e.physE (e.nodeS ω k) i := by
  have h := fun A => ct_entry_meas (fun i k => ct_state_meas e A i k (f := Prod.fst)
    (g := Prod.snd) continuous_fst continuous_snd)
  refine ⟨ct_grid_meas e (G := fun w A y => scatAlpha (e.state w A y) i)
    (fun A => (h A).1 i) k, ?_⟩
  refine ct_grid_meas e (G := fun w A y => e.physE (e.state w A y) i) (fun A => ?_) k
  unfold Experiment.physE
  exact ((h A).2.1 i).div ((h A).1 i)

/-- The score `θ_i(s_k; r)` of §42.3.2 is measurable. -/
private theorem ct_score_meas (e : Experiment) {n : ℕ} (gr : GridNodes n) (C₅ : ℝ) (r : ℝ → ℝ)
    (k : ℕ) (i : Site e.N) : Measurable fun ω : e.GridΩ n => e.gridScore gr C₅ r ω k i := by
  classical
  have hB : ∀ k' ≤ k, MeasurableSet {ω : e.GridΩ n |
      r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} :=
    fun k' _ => measurableSet_le measurable_const (ct_E_meas e k' i).2
  have hex : MeasurableSet {ω : e.GridΩ n |
      ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} := by
    have : {ω : e.GridΩ n | ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} =
        ⋃ k', ⋃ (_ : k' ≤ k), {ω | r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun k' => MeasurableSet.iUnion fun hk' => hB k' hk'
  have hfg : Measurable fun ω : e.GridΩ n => Nat.findGreatest
      (fun k' => r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS ω k') i) k :=
    measurable_findGreatest hB
  unfold Experiment.gridScore
  exact Measurable.ite hex ((measurable_from_nat (f := fun v : ℕ =>
    Real.exp (-(C₅ * (clockTime gr k - clockTime gr v))))).comp hfg) measurable_const

/-- The scores lie in `[0, 1]` for `C₅ ≥ 0`. -/
private theorem ct_score_mem (e : Experiment) {n : ℕ} (gr : GridNodes n) {C₅ : ℝ} (hC₅ : 0 ≤ C₅)
    (r : ℝ → ℝ) (ω : e.GridΩ n) (k : ℕ) (i : Site e.N) :
    0 ≤ e.gridScore gr C₅ r ω k i ∧ e.gridScore gr C₅ r ω k i ≤ 1 := by
  classical
  unfold Experiment.gridScore
  split_ifs
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have := ct_time_mono gr (Nat.findGreatest_le (P := fun k' => r (clockTime gr k') ^ 2 ≤
      e.physE (e.nodeS ω k') i) k)
    nlinarith
  · exact ⟨le_rfl, zero_le_one⟩

/-- The state at a sample with nonnegative strengths is symmetric, for `τ ≤ 1`. -/
private theorem ct_state_symm (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    (e.state w A y')ᵀ = e.state w A y' := by
  rcases ct_state_cases (ct_torusHam_symm e.N w.1) hσ hτ0 hτ1 (E := e.cc.E)
    (e.closed A) (y' ∘ e.lab) with ⟨hinv, -⟩ | h
  · exact (ct_state_unitary (ct_torusHam_symm e.N w.1) hσ hτ0 hτ1 hinv).2
  · show (physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (y' ∘ e.lab) e.cc.E)ᵀ =
      physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (y' ∘ e.lab) e.cc.E
    rw [h, Matrix.transpose_one]

/-- `W_ik = W_ki` for a symmetric matrix. -/
private theorem ct_W_symm {ι : Type*} [DecidableEq ι] {S : Matrix ι ι ℂ} (hT : Sᵀ = S)
    (i k : ι) : scatW S i k = scatW S k i := by
  have h1 : S i k = S k i := by
    conv_lhs => rw [← hT]
    rfl
  have h2 : (S - 1) i k = (S - 1) k i := by
    rw [Matrix.sub_apply, Matrix.sub_apply, h1]
    by_cases hik : i = k
    · subst hik; rfl
    · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]
  unfold scatW
  rw [h2]

/-- `0 ≤ W_ij ≤ 4` for a unitary matrix. -/
private theorem ct_W_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i j : ι) : 0 ≤ scatW S i j ∧ scatW S i j ≤ 4 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h1 : ‖S i j‖ ≤ 1 := entry_norm_bound_of_unitary hS i j
  have h2 : ‖(1 : Matrix ι ι ℂ) i j‖ ≤ 1 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have h3 : ‖(S - 1) i j‖ ≤ 2 := by
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith)
  unfold scatW
  nlinarith [norm_nonneg ((S - 1) i j)]

/-- `Σ_i d_i(W, X⁰) = d(S)` for `W = |S − 1|²`. -/
private theorem ct_sum_rowEn {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    ∑ i, rowEn (scatW S) (siteVec N) i = transEnergy S := by
  unfold rowEn transEnergy scatW
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ct_siteVec_sq]

/-- `d_i(W, X⁰) ≤ Λ α_i` when `e_i = d_i(W, X⁰)/α_i < Λ`. -/
private theorem ct_low_row {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {Λ : ℝ}
    (i : Site N) (h : rowEn (scatW S) (siteVec N) i / scatAlpha S i < Λ) :
    rowEn (scatW S) (siteVec N) i ≤ Λ * scatAlpha S i := by
  rcases (ct_alpha_nonneg S i).eq_or_lt with h0 | hpos
  · have hW : ∀ k, scatW S i k = 0 := fun k =>
      le_antisymm (h0 ▸ ct_W_le_alpha S i k) (sq_nonneg _)
    have : rowEn (scatW S) (siteVec N) i = 0 := by simp [rowEn, hW]
    rw [this, ← h0, mul_zero]
  · rw [div_lt_iff₀ hpos] at h
    exact h.le

end NodeMeas

/-! ### Centre averages of a smoothed comparison -/

section Avg

variable {N : ℕ} [NeZero N]

/-- If `0 ≤ V ≤ c Φa + Φb` almost surely, with `Φa, Φb ≥ 0` jointly measurable and almost surely
bounded, then `∫_y E 1_{𝒜_y} ∫_x G_{n,y} V ≤ c ∫_y E 1_{𝒜_y} ∫_x G_{n,y} Φa + E ∫_x Φb`. -/
private theorem ct_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    {𝒜 : ℝ × ℝ → Set Ω} (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × Ω | p.2 ∈ 𝒜 p.1})
    {V Φa Φb : Ω → ℝ × ℝ → ℝ} {c : ℝ}
    (hΦa : Measurable fun p : Ω × (ℝ × ℝ) => Φa p.1 p.2)
    (hΦb : Measurable fun p : Ω × (ℝ × ℝ) => Φb p.1 p.2) (Bω : Ω → ℝ)
    (hab : ∀ ω x, 0 ≤ Φa ω x ∧ Φa ω x ≤ Bω ω) (hbb : ∀ ω x, 0 ≤ Φb ω x ∧ Φb ω x ≤ Bω ω)
    {B : ℝ} (hB : ∀ᵐ ω ∂μ, Bω ω ≤ B)
    (hV : ∀ᵐ ω ∂μ, ∀ x, 0 ≤ V ω x ∧ V ω x ≤ c * Φa ω x + Φb ω x) :
    ∫ y in torusBox N, ∫ ω, (𝒜 y).indicator
        (fun ω => ∫ x in torusBox N, gKer N n g y x * V ω x) ω ∂μ ≤
      c * (∫ y in torusBox N, ∫ ω, (𝒜 y).indicator
        (fun ω => ∫ x in torusBox N, gKer N n g y x * Φa ω x) ω ∂μ) +
      ∫ ω, (∫ x in torusBox N, Φb ω x) ∂μ := by
  have := ct_box_finite N
  have hae : ∀ Φ : Ω → ℝ × ℝ → ℝ, (∀ ω x, 0 ≤ Φ ω x ∧ Φ ω x ≤ Bω ω) →
      ∀ᵐ ω ∂μ, ∀ x, |Φ ω x| ≤ B := fun Φ hb => hB.mono fun ω hω x => by
    rw [abs_of_nonneg (hb ω x).1]; exact (hb ω x).2.trans hω
  have hsa := ct_smooth (μ := μ) hg n hΦa (hae Φa hab)
  have hsb := ct_smooth (μ := μ) hg n hΦb (hae Φb hbb)
  have hIx : ∀ Φ : Ω → ℝ × ℝ → ℝ, Measurable (fun p : Ω × (ℝ × ℝ) => Φ p.1 p.2) →
      (∀ ω x, 0 ≤ Φ ω x ∧ Φ ω x ≤ Bω ω) → ∀ ω y,
      Integrable (fun x => gKer N n g y x * Φ ω x) (volume.restrict (torusBox N)) := by
    intro Φ hm' hb ω y
    refine Integrable.of_bound (C := C₀ / L ^ 2 * Bω ω)
      (((ct_gKer_meas hg n).comp (measurable_const.prodMk measurable_id)).mul
        (hm'.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 := ct_gKer_bound hg n y x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg (hb ω x).1]
    exact mul_le_mul h1.2 (hb ω x).2 (hb ω x).1 (h1.1.trans h1.2)
  have hsec : ∀ y, MeasurableSet (𝒜 y) := fun y => measurable_prodMk_left h𝒜
  have hGa : Integrable (fun p : (ℝ × ℝ) × Ω => (𝒜 p.1).indicator
      (fun ω => ∫ x in torusBox N, gKer N n g p.1 x * Φa ω x) p.2)
      ((volume.restrict (torusBox N)).prod μ) := by
    have : (fun p : (ℝ × ℝ) × Ω => (𝒜 p.1).indicator
        (fun ω => ∫ x in torusBox N, gKer N n g p.1 x * Φa ω x) p.2) =
        {p : (ℝ × ℝ) × Ω | p.2 ∈ 𝒜 p.1}.indicator
          (fun p => ∫ x in torusBox N, gKer N n g p.1 x * Φa p.2 x) := by
      funext p
      rfl
    rw [this]
    exact hsa.2.1.indicator h𝒜
  have hGay : ∀ y, Integrable (fun ω => (𝒜 y).indicator
      (fun ω => ∫ x in torusBox N, gKer N n g y x * Φa ω x) ω) μ :=
    fun y => (hsa.2.2.1 y).indicator (hsec y)
  have hpt : ∀ y, ∀ᵐ ω ∂μ, 0 ≤ (𝒜 y).indicator
        (fun ω => ∫ x in torusBox N, gKer N n g y x * V ω x) ω ∧
      (𝒜 y).indicator (fun ω => ∫ x in torusBox N, gKer N n g y x * V ω x) ω ≤
        c * (𝒜 y).indicator (fun ω => ∫ x in torusBox N, gKer N n g y x * Φa ω x) ω +
        (∫ x in torusBox N, gKer N n g y x * Φb ω x) := by
    intro y
    filter_upwards [hV] with ω hω
    have hbn : 0 ≤ ∫ x in torusBox N, gKer N n g y x * Φb ω x :=
      integral_nonneg fun x => mul_nonneg (ct_gKer_bound hg n y x).1 (hbb ω x).1
    by_cases hmem : ω ∈ 𝒜 y
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      refine ⟨integral_nonneg fun x => mul_nonneg (ct_gKer_bound hg n y x).1 (hω x).1, ?_⟩
      have hI1 := hIx Φa hΦa hab ω y
      have hI2 := hIx Φb hΦb hbb ω y
      calc ∫ x in torusBox N, gKer N n g y x * V ω x
          ≤ ∫ x in torusBox N, (c * (gKer N n g y x * Φa ω x) + gKer N n g y x * Φb ω x) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
              mul_nonneg (ct_gKer_bound hg n y x).1 (hω x).1)
              ((hI1.const_mul _).add hI2) (Filter.Eventually.of_forall fun x => ?_)
            have h1 := (ct_gKer_bound hg n y x).1
            have h2 := mul_le_mul_of_nonneg_left (hω x).2 h1
            show gKer N n g y x * V ω x ≤ c * (gKer N n g y x * Φa ω x) + gKer N n g y x * Φb ω x
            linarith
        _ = c * (∫ x in torusBox N, gKer N n g y x * Φa ω x) +
              ∫ x in torusBox N, gKer N n g y x * Φb ω x := by
            rw [integral_add (hI1.const_mul _) hI2, integral_const_mul]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
      exact ⟨le_rfl, by linarith⟩
  have hy : ∀ y, ∫ ω, (𝒜 y).indicator
        (fun ω => ∫ x in torusBox N, gKer N n g y x * V ω x) ω ∂μ ≤
      c * (∫ ω, (𝒜 y).indicator
        (fun ω => ∫ x in torusBox N, gKer N n g y x * Φa ω x) ω ∂μ) +
      ∫ ω, (∫ x in torusBox N, gKer N n g y x * Φb ω x) ∂μ := by
    intro y
    rw [← integral_const_mul, ← integral_add ((hGay y).const_mul _) (hsb.2.2.1 y)]
    exact integral_mono_of_nonneg ((hpt y).mono fun ω h => h.1)
      (((hGay y).const_mul _).add (hsb.2.2.1 y)) ((hpt y).mono fun ω h => h.2)
  have hy0 : ∀ y, 0 ≤ ∫ ω, (𝒜 y).indicator
      (fun ω => ∫ x in torusBox N, gKer N n g y x * V ω x) ω ∂μ :=
    fun y => integral_nonneg_of_ae ((hpt y).mono fun ω h => h.1)
  have hIa := hGa.integral_prod_left
  have hIb := hsb.2.1.integral_prod_left
  calc ∫ y in torusBox N, ∫ ω, (𝒜 y).indicator
        (fun ω => ∫ x in torusBox N, gKer N n g y x * V ω x) ω ∂μ
      ≤ ∫ y in torusBox N, (c * (∫ ω, (𝒜 y).indicator
          (fun ω => ∫ x in torusBox N, gKer N n g y x * Φa ω x) ω ∂μ) +
          ∫ ω, (∫ x in torusBox N, gKer N n g y x * Φb ω x) ∂μ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hy0) ((hIa.const_mul _).add hIb)
          (Filter.Eventually.of_forall hy)
    _ = c * (∫ y in torusBox N, ∫ ω, (𝒜 y).indicator
          (fun ω => ∫ x in torusBox N, gKer N n g y x * Φa ω x) ω ∂μ) +
        ∫ ω, (∫ x in torusBox N, Φb ω x) ∂μ := by
        rw [integral_add (hIa.const_mul _) hIb, integral_const_mul, hsb.2.2.2]

end Avg

/-! ### The row sums at one node -/

section NodeRows

open Anderson2D.Clock

/-- The selected centroids `Σ_{e_i ≥ Λ} Z_i(f_{R,x})` of the state at node `k`, `R = 2^m`. -/
def centroidTerms_hi (e : Experiment) {ng : ℕ} (k m : ℕ) (Λk : ℝ) (ω : e.GridΩ ng)
    (x : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter fun i => Λk ≤ e.physE (e.nodeS ω k) i,
    rowZ (scatW (e.nodeS ω k)) (sphereTest e.N (2 ^ m) x) i

/-- The low rows `Σ_{e_i < Λ} K_i d_i(f_{R,x})` of the state at node `k`. -/
def centroidTerms_lo (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ) (r : ℝ → ℝ)
    (k m : ℕ) (Λk : ℝ) (ω : e.GridΩ ng) (x : ℝ × ℝ) : ℝ :=
  ∑ i, if Λk ≤ e.physE (e.nodeS ω k) i then 0 else
    centroidTerms_K (scatW (e.nodeS ω k)) (fun j => e.gridScore gr C₅ r ω k j) i *
      rowEn (scatW (e.nodeS ω k)) (sphereTest e.N (2 ^ m) x) i

/-- All rows `Σ_i d_i(f_{R,x})` of the state at node `k`. -/
def centroidTerms_all (e : Experiment) {ng : ℕ} (k m : ℕ) (ω : e.GridΩ ng) (x : ℝ × ℝ) : ℝ :=
  ∑ i, rowEn (scatW (e.nodeS ω k)) (sphereTest e.N (2 ^ m) x) i

/-- The bound `3 · 64 Σ_{jl} W_jl` of the row sums at node `k`. -/
def centroidTerms_bd (e : Experiment) {ng : ℕ} (k : ℕ) (ω : e.GridΩ ng) : ℝ :=
  ∑ j, ∑ l, scatW (e.nodeS ω k) j l * 64 * 3

/-- The three row sums are jointly measurable in the sample and the sphere centre. -/
private theorem ct_rows_meas (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ)
    (r : ℝ → ℝ) (k m : ℕ) (Λk : ℝ) :
    Measurable (fun p : e.GridΩ ng × (ℝ × ℝ) => centroidTerms_hi e k m Λk p.1 p.2) ∧
    Measurable (fun p : e.GridΩ ng × (ℝ × ℝ) => centroidTerms_lo e gr C₅ r k m Λk p.1 p.2) ∧
    Measurable (fun p : e.GridΩ ng × (ℝ × ℝ) => centroidTerms_all e k m p.1 p.2) := by
  have hWm : ∀ i j, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => scatW (e.nodeS p.1 k) i j :=
    fun i j => (ct_W_meas e k i j).comp measurable_fst
  have hXm : ∀ i, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => sphereTest e.N (2 ^ m) p.2 i :=
    fun i => (ct_sphereTest_cont e.N (2 ^ m) i).measurable.comp measurable_snd
  have hrow := fun j => ct_row_meas hWm hXm j
  have hcond : ∀ i, MeasurableSet {p : e.GridΩ ng × (ℝ × ℝ) |
      Λk ≤ e.physE (e.nodeS p.1 k) i} :=
    fun i => measurableSet_le measurable_const ((ct_E_meas e k i).2.comp measurable_fst)
  have hθm : ∀ l, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => e.gridScore gr C₅ r p.1 k l :=
    fun l => (ct_score_meas e gr C₅ r k l).comp measurable_fst
  have hKm : ∀ i, Measurable fun p : e.GridΩ ng × (ℝ × ℝ) =>
      centroidTerms_K (scatW (e.nodeS p.1 k)) (fun j => e.gridScore gr C₅ r p.1 k j) i := by
    intro i
    unfold centroidTerms_K wAlpha
    exact ((hθm i).add (((Finset.measurable_sum _ fun l _ => (hθm l).mul (hWm i l)).div
      (Finset.measurable_sum _ fun l _ => hWm i l)).const_mul _)).const_mul _
  refine ⟨?_, ?_, ?_⟩
  · have : (fun p : e.GridΩ ng × (ℝ × ℝ) => centroidTerms_hi e k m Λk p.1 p.2) = fun p => ∑ i,
        if Λk ≤ e.physE (e.nodeS p.1 k) i then
          rowZ (scatW (e.nodeS p.1 k)) (sphereTest e.N (2 ^ m) p.2) i else 0 := by
      funext p
      exact Finset.sum_filter _ _
    rw [this]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite (hcond i) (hrow i).2 measurable_const
  · exact Finset.measurable_sum _ fun i _ => Measurable.ite (hcond i) measurable_const
      ((hKm i).mul (hrow i).1)
  · exact Finset.measurable_sum _ fun i _ => (hrow i).1

/-- The three row sums lie in `[0, centroidTerms_bd]`, for `R = 2^m ≤ N` and `C₅ ≥ 0`. -/
private theorem ct_rows_bd (e : Experiment) {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ}
    (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (k : ℕ) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (Λk : ℝ)
    (ω : e.GridΩ ng) (x : ℝ × ℝ) :
    (0 ≤ centroidTerms_hi e k m Λk ω x ∧ centroidTerms_hi e k m Λk ω x ≤ centroidTerms_bd e k ω) ∧
    (0 ≤ centroidTerms_lo e gr C₅ r k m Λk ω x ∧
      centroidTerms_lo e gr C₅ r k m Λk ω x ≤ centroidTerms_bd e k ω) ∧
    (0 ≤ centroidTerms_all e k m ω x ∧ centroidTerms_all e k m ω x ≤ centroidTerms_bd e k ω) := by
  set W := scatW (e.nodeS ω k) with hW
  have hW0 : ∀ i j, 0 ≤ W i j := fun i j => sq_nonneg _
  have hrowb : ∀ j, 0 ≤ rowEn W (sphereTest e.N (2 ^ m) x) j ∧
      rowEn W (sphereTest e.N (2 ^ m) x) j ≤ ∑ l, W j l * 64 := fun j =>
    ct_rowEn_le hm hW0 x j
  have hZ : ∀ j, 0 ≤ rowZ W (sphereTest e.N (2 ^ m) x) j ∧
      rowZ W (sphereTest e.N (2 ^ m) x) j ≤ rowEn W (sphereTest e.N (2 ^ m) x) j :=
    fun j => ct_rowZ_le hW0 _ j
  have hK : ∀ i, 0 ≤ centroidTerms_K W (fun j => e.gridScore gr C₅ r ω k j) i ∧
      centroidTerms_K W (fun j => e.gridScore gr C₅ r ω k j) i ≤ 120 / 49 := fun i =>
    ct_K_mem hW0 (fun j => ct_score_mem e gr hC₅ r ω k j) i
  have h3 : ∀ i, ∑ l, W i l * 64 ≤ ∑ l, W i l * 64 * 3 := fun i =>
    Finset.sum_le_sum fun l _ => by nlinarith [hW0 i l]
  have h0 : ∀ i, 0 ≤ ∑ l, W i l * 64 * 3 := fun i =>
    Finset.sum_nonneg fun l _ => by nlinarith [hW0 i l]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun i _ => (hZ i).1
  · unfold centroidTerms_hi centroidTerms_bd
    rw [← hW]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => (hZ i).1).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (hZ i).2.trans ((hrowb i).2.trans (h3 i))
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hK i).1 (hrowb i).1
  · unfold centroidTerms_lo centroidTerms_bd
    rw [← hW]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact h0 i
    · have h4 : (∑ l, W i l * 64) * 3 = ∑ l, W i l * 64 * 3 := by rw [Finset.sum_mul]
      rw [← h4]
      have := mul_le_mul (le_trans (hK i).2 (by norm_num : (120 / 49 : ℝ) ≤ 3)) (hrowb i).2
        (hrowb i).1 (by norm_num)
      linarith
  · exact Finset.sum_nonneg fun i _ => (hrowb i).1
  · unfold centroidTerms_all centroidTerms_bd
    rw [← hW]
    exact Finset.sum_le_sum fun i _ => (hrowb i).2.trans (h3 i)

/-- `centroidTerms_bd ≤ Σ_{jl} 4 · 64 · 3` at a sample with nonnegative strengths. -/
private theorem ct_bd_good (e : Experiment) (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {ng : ℕ}
    (k : ℕ) (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x) :
    centroidTerms_bd e k ω ≤ ∑ _j : Site e.N, ∑ _l : Site e.N, (4 : ℝ) * 64 * 3 := by
  have hU := ct_state_unit' e hω hτ0 hτ1 (clockRung ω.2 k) (clockY ω.2 k)
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  have := (ct_W_le hU j l).2
  show scatW (e.nodeS ω k) j l * 64 * 3 ≤ 4 * 64 * 3
  unfold Experiment.nodeS
  nlinarith

/-- At a sample with nonnegative strengths:
`0 ≤ V_* ≤ (120/49) centroidTerms_hi + centroidTerms_lo` and
`0 ≤ V₊ ≤ centroidTerms_all` at the sphere test, for `p ≤ 1/32` and `C₅ ≥ 0`. -/
private theorem ct_rows_pt (e : Experiment) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : ∀ (A : Finset (Site e.N × Fin e.ncp)) i, copyP e.τ A i ≤ 1 / 32)
    {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (k m : ℕ) (Λk : ℝ)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x) (Mk : Finset (Site e.N)) (x : ℝ × ℝ) :
    (0 ≤ scoreVstar (activeCopies Mk (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
        (fun a => sphereTest e.N (2 ^ m) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1) ∧
      scoreVstar (activeCopies Mk (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
        (fun a => sphereTest e.N (2 ^ m) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1) ≤
        120 / 49 * centroidTerms_hi e k m Λk ω x + centroidTerms_lo e gr C₅ r k m Λk ω x) ∧
    (0 ≤ scoreVplus (activeCopies Mk (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
        (fun a => sphereTest e.N (2 ^ m) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1) ∧
      scoreVplus (activeCopies Mk (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
        (fun a => sphereTest e.N (2 ^ m) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1) ≤
        centroidTerms_all e k m ω x) := by
  have hU : e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ :=
    ct_state_unit' e hω hτ0 hτ1.le (clockRung ω.2 k) (clockY ω.2 k)
  have hUh := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (e.nodeA ω k) hU
  have hθ1 : ∀ i, 0 ≤ e.gridScore gr C₅ r ω k i ∧ e.gridScore gr C₅ r ω k i ≤ 1 :=
    fun i => ct_score_mem e gr hC₅ r ω k i
  have hW0 : ∀ i j, 0 ≤ scatW (e.nodeS ω k) i j := fun i j => sq_nonneg _
  refine ⟨⟨ct_vstar_nonneg hUh _ _ fun a => (hθ1 a.1).1, ?_⟩,
    ct_vplus_nonneg hUh _ _ fun a => (hθ1 a.1).1,
    ct_vplus_le hU hτ0 hτ1 hncp _ _ hθ1 (sphereTest e.N (2 ^ m) x)⟩
  refine (ct_vstar_le hU hτ0 hτ1 hncp _ (hp _) _ hθ1 (sphereTest e.N (2 ^ m) x)).trans ?_
  unfold centroidTerms_hi centroidTerms_lo
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hz := ct_rowZ_le hW0 (sphereTest e.N (2 ^ m) x) i
  have hk := ct_K_mem hW0 hθ1 i
  split_ifs
  · nlinarith
  · nlinarith

/-- At a sample with nonnegative strengths, `∫_x centroidTerms_lo ≤ (120/49) Λ Σ_i θ_i α_i`
for `Λ ≥ 0`. -/
private theorem ct_lo_int (e : Experiment) (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {ng : ℕ}
    (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (k : ℕ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {Λk : ℝ} (hΛ : 0 ≤ Λk) (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x) :
    ∫ x in torusBox e.N, centroidTerms_lo e gr C₅ r k m Λk ω x ≤
      120 / 49 * Λk * ∑ i, e.gridScore gr C₅ r ω k i * scatAlpha (e.nodeS ω k) i := by
  set S := e.nodeS ω k with hS
  have hW0 : ∀ i j, 0 ≤ scatW S i j := fun i j => sq_nonneg _
  have hθ1 : ∀ i, 0 ≤ e.gridScore gr C₅ r ω k i ∧ e.gridScore gr C₅ r ω k i ≤ 1 :=
    fun i => ct_score_mem e gr hC₅ r ω k i
  have hT : Sᵀ = S := ct_state_symm e hω hτ0 hτ1 (clockRung ω.2 k) (clockY ω.2 k)
  have hK := fun i => ct_K_mem hW0 hθ1 i
  have hint : ∀ i, Integrable (fun x => if Λk ≤ e.physE S i then 0 else
      centroidTerms_K (scatW S) (fun j => e.gridScore gr C₅ r ω k j) i *
        rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i) (volume.restrict (torusBox e.N)) := by
    intro i
    split_ifs
    · exact integrable_zero _ _ _
    · exact (ct_rowEn_int hm hW0 i).1.const_mul _
  unfold centroidTerms_lo
  rw [← hS, integral_finsetSum _ fun i _ => hint i]
  calc ∑ i, ∫ x in torusBox e.N, (if Λk ≤ e.physE S i then 0 else
        centroidTerms_K (scatW S) (fun j => e.gridScore gr C₅ r ω k j) i *
          rowEn (scatW S) (sphereTest e.N (2 ^ m) x) i)
      ≤ ∑ i, centroidTerms_K (scatW S) (fun j => e.gridScore gr C₅ r ω k j) i *
          (Λk * wAlpha (scatW S) i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h
        · simp only [integral_zero]
          exact mul_nonneg (hK i).1 (mul_nonneg hΛ (Finset.sum_nonneg fun l _ => hW0 i l))
        · rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ((ct_rowEn_int hm hW0 i).2.trans ?_) (hK i).1
          exact ct_low_row S i (not_le.1 h)
    _ = Λk * ∑ i, centroidTerms_K (scatW S) (fun j => e.gridScore gr C₅ r ω k j) i *
          wAlpha (scatW S) i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ Λk * (120 / 49 * ∑ i, e.gridScore gr C₅ r ω k i * wAlpha (scatW S) i) :=
        mul_le_mul_of_nonneg_left (ct_K_alpha hW0 (ct_W_symm hT) hθ1) hΛ
    _ = 120 / 49 * Λk * ∑ i, e.gridScore gr C₅ r ω k i * scatAlpha S i := by
        simp only [wAlpha, scatAlpha]
        ring

/-- `∫_x centroidTerms_all ≤ d(S)` for the state `S` at node `k`. -/
private theorem ct_all_int (e : Experiment) {ng : ℕ} (k : ℕ) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N)
    (ω : e.GridΩ ng) :
    ∫ x in torusBox e.N, centroidTerms_all e k m ω x ≤ transEnergy (e.nodeS ω k) := by
  have hW0 : ∀ i j, 0 ≤ scatW (e.nodeS ω k) i j := fun i j => sq_nonneg _
  unfold centroidTerms_all
  rw [integral_finsetSum _ fun i _ => (ct_rowEn_int hm hW0 i).1, ← ct_sum_rowEn]
  exact Finset.sum_le_sum fun i _ => (ct_rowEn_int hm hW0 i).2

end NodeRows

/-! ### One node of (42.19) [eq:FV3] -/

section Node

open Anderson2D.Clock

/-- One node `s_k` of §42.4.3 [step:FV3]: the centre average of `V_*` at the sphere test is at most
`120/49` times the selected centroids above a threshold `Λ ≥ 0` plus `120/49 Λ` times the
expected score aperture `V⁻¹ E Σ_i θ_i α_i`; the centre average of `V₊` is at most `f̄(s_k)`. -/
private theorem ct_node (e : Experiment) (hν : IsProbabilityMeasure e.shift)
    [hfin : IsFiniteMeasure e.law] (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : ∀ (A : Finset (Site e.N × Fin e.ncp)) i, copyP e.τ A i ≤ 1 / 32)
    {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) {Cd L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N Cd L g)
    {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (k : ℕ) {Λk : ℝ}
    (hΛ : 0 ≤ Λk) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) :
    e.cAvg hν gr 𝒜 (fun y ω => testAt e.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
          (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
          (fun a => e.gridScore gr C₅ r ω k a.1)) ≤
      120 / 49 * e.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e.N, g (y - x) *
        testZ (scatW (e.nodeS ω k)) (Finset.univ.filter fun i =>
          Λk ≤ e.physE (e.nodeS ω k) i) m x) +
      120 / 49 * Λk * (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, ∑ i, e.gridScore gr C₅ r ω k i *
        scatAlpha (e.nodeS ω k) i ∂e.gridLaw hν gr) ∧
    0 ≤ e.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e.N, g (y - x) *
        testZ (scatW (e.nodeS ω k)) (Finset.univ.filter fun i =>
          Λk ≤ e.physE (e.nodeS ω k) i) m x) ∧
    e.cAvg hν gr 𝒜 (fun y ω => testAt e.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
          (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
          (fun a => e.gridScore gr C₅ r ω k a.1)) ≤ e.energy (clockTime gr k) := by
  have hprob : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have hμfin : IsFiniteMeasure (e.gridLaw hν gr) := by
    unfold Experiment.gridLaw; infer_instance
  have hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := (ct_law_marks e).mono fun w hw x => by
    rcases hw x with h | h <;> rw [h]
    exact (Real.exp_pos _).le
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ ω.1.2 x :=
    (Measure.quasiMeasurePreserving_fst (μ := e.law)
      (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)).ae hlaw
  obtain ⟨hm1, hm2, hm3⟩ := ct_rows_meas e gr C₅ r k m Λk
  have hb := ct_rows_bd e gr hC₅ r k hm Λk
  have hB : ∀ᵐ ω ∂(e.gridLaw hν gr),
      centroidTerms_bd e k ω ≤ ∑ _j : Site e.N, ∑ _l : Site e.N, (4 : ℝ) * 64 * 3 :=
    hgood.mono fun ω hω => ct_bd_good e hτ0 hτ1.le k ω hω
  have hgZ : ∀ (y : ℝ × ℝ) (ω : e.GridΩ ng), ∫ x in torusBox e.N, g (y - x) *
      testZ (scatW (e.nodeS ω k)) (Finset.univ.filter fun i => Λk ≤ e.physE (e.nodeS ω k) i) m x =
      ∫ x in torusBox e.N, gKer e.N m g y x * centroidTerms_hi e k m Λk ω x := by
    intro y ω
    have hu' := hm1.comp (measurable_prodMk_left (x := ω))
    have hu : Measurable (centroidTerms_hi e k m Λk ω) := hu'
    have h := ct_conv_swap hg m hu (B := centroidTerms_bd e k ω)
      (fun x => by rw [abs_of_nonneg (hb ω x).1.1]; exact (hb ω x).1.2) y
    rw [← h]
    rfl
  have hN : (0 : ℝ) ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hA := ct_avg hg m h𝒜 (μ := e.gridLaw hν gr) (c := 120 / 49)
      (V := fun ω x => scoreVstar (activeCopies (Finset.univ.filter fun x : Site e.N =>
          ω.1.2 x ≠ 0) (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
          (fun a => sphereTest e.N (2 ^ m) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1))
      hm1 hm2 (centroidTerms_bd e k) (fun ω x => (hb ω x).1) (fun ω x => (hb ω x).2.1) hB
      (hgood.mono fun ω hω x => (ct_rows_pt e hτ0 hτ1 hncp hp gr hC₅ r k m Λk ω hω _ x).1)
    have hSm : Measurable fun ω : e.GridΩ ng =>
        ∑ i, e.gridScore gr C₅ r ω k i * scatAlpha (e.nodeS ω k) i :=
      Finset.measurable_sum _ fun i _ => (ct_score_meas e gr C₅ r k i).mul (ct_E_meas e k i).1
    have hSi : Integrable (fun ω : e.GridΩ ng =>
        ∑ i, e.gridScore gr C₅ r ω k i * scatAlpha (e.nodeS ω k) i) (e.gridLaw hν gr) := by
      refine Integrable.of_bound (C := ∑ _i : Site e.N, ∑ _j : Site e.N, (4 : ℝ))
        hSm.aestronglyMeasurable (hgood.mono fun ω hω => ?_)
      have hU := ct_state_unit' e hω hτ0 hτ1.le (clockRung ω.2 k) (clockY ω.2 k)
      have h0 : ∀ i, 0 ≤ e.gridScore gr C₅ r ω k i * scatAlpha (e.nodeS ω k) i := fun i =>
        mul_nonneg (ct_score_mem e gr hC₅ r ω k i).1 (ct_alpha_nonneg _ i)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => h0 i)]
      refine Finset.sum_le_sum fun i _ => ?_
      have hθ := ct_score_mem e gr hC₅ r ω k i
      have hα : scatAlpha (e.nodeS ω k) i ≤ ∑ _j : Site e.N, (4 : ℝ) :=
        Finset.sum_le_sum fun j _ => (ct_W_le hU i j).2
      nlinarith [ct_alpha_nonneg (e.nodeS ω k) i]
    have hL : ∫ ω, (∫ x in torusBox e.N, centroidTerms_lo e gr C₅ r k m Λk ω x) ∂(e.gridLaw hν gr) ≤
        120 / 49 * Λk * ∫ ω, ∑ i, e.gridScore gr C₅ r ω k i *
          scatAlpha (e.nodeS ω k) i ∂e.gridLaw hν gr := by
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
          integral_nonneg fun x => (hb ω x).2.1.1) (hSi.const_mul _)
        (hgood.mono fun ω hω => ct_lo_int e hτ0 hτ1.le gr hC₅ r k hm hΛ ω hω)
    unfold Experiment.cAvg
    simp only [hgZ]
    calc ((e.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox e.N, ∫ ω, (𝒜 y).indicator (fun ω =>
          testAt e.N m g y fun X => scoreVstar (activeCopies (Finset.univ.filter
            fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k))
            (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
            (fun a => e.gridScore gr C₅ r ω k a.1)) ω ∂e.gridLaw hν gr
        ≤ ((e.N : ℝ) ^ 2)⁻¹ * (120 / 49 * (∫ y in torusBox e.N, ∫ ω, (𝒜 y).indicator
            (fun ω => ∫ x in torusBox e.N, gKer e.N m g y x * centroidTerms_hi e k m Λk ω x) ω
            ∂e.gridLaw hν gr) + 120 / 49 * Λk * ∫ ω, ∑ i, e.gridScore gr C₅ r ω k i *
              scatAlpha (e.nodeS ω k) i ∂e.gridLaw hν gr) :=
          mul_le_mul_of_nonneg_left (hA.trans (by linarith)) hN
      _ = _ := by ring
  · unfold Experiment.cAvg
    simp only [hgZ]
    exact mul_nonneg hN (integral_nonneg fun y => integral_nonneg fun ω =>
      Set.indicator_nonneg (fun ω _ => integral_nonneg fun x =>
        mul_nonneg (ct_gKer_bound hg m y x).1 (hb ω x).1.1) _)
  · have hA := ct_avg hg m h𝒜 (μ := e.gridLaw hν gr) (c := 0) (Φa := fun _ _ => 0)
      (V := fun ω x => scoreVplus (activeCopies (Finset.univ.filter fun x : Site e.N =>
          ω.1.2 x ≠ 0) (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
          (fun a => sphereTest e.N (2 ^ m) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1))
      measurable_const hm3 (centroidTerms_bd e k)
      (fun ω x => ⟨le_rfl, (hb ω x).1.1.trans (hb ω x).1.2⟩)
      (fun ω x => (hb ω x).2.2) hB
      (hgood.mono fun ω hω x => by
        have := (ct_rows_pt e hτ0 hτ1 hncp hp gr hC₅ r k m Λk ω hω
          (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) x).2
        simpa using this)
    obtain ⟨hint, -, hnode⟩ := ct_energy_node e hlaw hτ0 hτ1.le gr k
    have hT : ∫ ω, (∫ x in torusBox e.N, centroidTerms_all e k m ω x) ∂(e.gridLaw hν gr) ≤
        ((e.N : ℝ) ^ 2) * e.energy (clockTime gr k) := by
      rw [← hnode, ← integral_prod _ hint]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
        integral_nonneg fun x => (hb ω x).2.2.1) hint
        (Filter.Eventually.of_forall fun ω => ct_all_int e k hm ω)
    have hN2 : ((e.N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne e.N))
    unfold Experiment.cAvg
    calc ((e.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox e.N, ∫ ω, (𝒜 y).indicator (fun ω =>
          testAt e.N m g y fun X => scoreVplus (activeCopies (Finset.univ.filter
            fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k))
            (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
            (fun a => e.gridScore gr C₅ r ω k a.1)) ω ∂e.gridLaw hν gr
        ≤ ((e.N : ℝ) ^ 2)⁻¹ * (((e.N : ℝ) ^ 2) * e.energy (clockTime gr k)) :=
          mul_le_mul_of_nonneg_left (hA.trans (by linarith)) hN
      _ = e.energy (clockTime gr k) := by rw [← mul_assoc, inv_mul_cancel₀ hN2, one_mul]

end Node
/-! ### Summation over the nodes -/

section Sum

/-- The sum over the nodes `k < jt` of the node bounds of (42.19) [eq:FV3]. -/
private theorem ct_sum_arith {jt : ℕ} (h a b q Λ ρ : ℕ → ℝ) {F Ca η' Λ₀ T C η : ℝ}
    (hh : ∀ k, 0 ≤ h k) (hab : ∀ k ∈ Finset.range jt, a k ≤ 120 / 49 * b k + 120 / 49 * Λ k * q k)
    (hb : ∀ k ∈ Finset.range jt, 0 ≤ b k) (hq : ∀ k ∈ Finset.range jt, q k ≤ Ca * F / ρ k + η')
    (hΛ : ∀ k, 0 ≤ Λ k ∧ Λ k ≤ Λ₀) (hρ : ∀ k, 0 < ρ k) (hF : 0 ≤ F) (hη' : 0 ≤ η')
    (hsum : ∑ k ∈ Finset.range jt, h k ≤ T) (hC1 : 120 / 49 ≤ C) (hC2 : 120 / 49 * Ca ≤ C)
    (hη : 120 / 49 * η' * (Λ₀ * T) ≤ η) :
    ∑ k ∈ Finset.range jt, h k * a k ≤
      C * (∑ k ∈ Finset.range jt, h k * b k) +
        C * F * (∑ k ∈ Finset.range jt, h k * Λ k / ρ k) + η := by
  have hk : ∀ k ∈ Finset.range jt, h k * a k ≤ 120 / 49 * (h k * b k) +
      120 / 49 * Ca * F * (h k * Λ k / ρ k) + 120 / 49 * η' * (h k * Λ k) := by
    intro k hk
    have e1 := mul_le_mul_of_nonneg_left (hab k hk) (hh k)
    have e2 := mul_le_mul_of_nonneg_left (hq k hk) (mul_nonneg (hh k) (hΛ k).1)
    have e3 : h k * (120 / 49 * b k + 120 / 49 * Λ k * q k) =
        120 / 49 * (h k * b k) + 120 / 49 * (h k * Λ k * q k) := by ring
    have e4 : h k * Λ k * (Ca * F / ρ k + η') =
        Ca * F * (h k * Λ k / ρ k) + η' * (h k * Λ k) := by ring
    nlinarith
  have hS1 : 0 ≤ ∑ k ∈ Finset.range jt, h k * b k :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hh k) (hb k hk)
  have hS2 : 0 ≤ ∑ k ∈ Finset.range jt, h k * Λ k / ρ k :=
    Finset.sum_nonneg fun k _ => div_nonneg (mul_nonneg (hh k) (hΛ k).1) (hρ k).le
  have hS3 : ∑ k ∈ Finset.range jt, h k * Λ k ≤ Λ₀ * T := by
    calc ∑ k ∈ Finset.range jt, h k * Λ k ≤ ∑ k ∈ Finset.range jt, Λ₀ * h k :=
          Finset.sum_le_sum fun k _ => by nlinarith [(hΛ k).2, hh k]
      _ = Λ₀ * ∑ k ∈ Finset.range jt, h k := by rw [Finset.mul_sum]
      _ ≤ Λ₀ * T := mul_le_mul_of_nonneg_left hsum ((hΛ 0).1.trans (hΛ 0).2)
  calc ∑ k ∈ Finset.range jt, h k * a k
      ≤ ∑ k ∈ Finset.range jt, (120 / 49 * (h k * b k) +
          120 / 49 * Ca * F * (h k * Λ k / ρ k) + 120 / 49 * η' * (h k * Λ k)) :=
        Finset.sum_le_sum hk
    _ = 120 / 49 * (∑ k ∈ Finset.range jt, h k * b k) +
          120 / 49 * Ca * F * (∑ k ∈ Finset.range jt, h k * Λ k / ρ k) +
          120 / 49 * η' * ∑ k ∈ Finset.range jt, h k * Λ k := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ C * (∑ k ∈ Finset.range jt, h k * b k) +
          C * F * (∑ k ∈ Finset.range jt, h k * Λ k / ρ k) + η := by
        have i1 := mul_le_mul_of_nonneg_right hC1 hS1
        have i2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hF) hS2
        have i3 := mul_le_mul_of_nonneg_left hS3 (by positivity : (0 : ℝ) ≤ 120 / 49 * η')
        linarith

end Sum

/-! ### The centroid terms -/

/-- (42.19) with a threshold `Λ(s) ≤ Λ₀`, and the total
`⟨⟨V₊(θ)⟩⟩ ≤ s_{jt} 𝔣`. -/
theorem centroid_terms {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ C₅₀ C : ℝ, 0 < C ∧ ∀ C₅ : ℝ, C₅₀ ≤ C₅ → ∀ (e : Experiment), e.χ = χ →
    e.law Set.univ ≤ 1 → ∀ T : ℝ, 0 < T → 0 < e.τ → e.τ < 1 →
    ∀ (m : ℕ) (L Cd : ℝ), (2 : ℝ) ^ m ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ,
    TorusDensity e.N Cd L g → ∀ Λ₀ : ℝ, 0 ≤ Λ₀ → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r : ℝ → ℝ, (∀ s, 0 < r s) → Monotone r →
      (∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) →
      ∀ Λ : ℝ → ℝ, (∀ s, 0 ≤ Λ s ∧ Λ s ≤ Λ₀) → ∀ (jt : ℕ), jt ≤ ng →
      ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      let 𝒜c := fun (ω : e'.GridΩ ng) (k : ℕ) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω k)
      let Sh := fun (ω : e'.GridΩ ng) (k : ℕ) => copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (a : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k a.1
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N m g y fun X =>
          scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt ≤
        C * e'.cInt hν gr 𝒜 (fun k y ω => ∫ x in torusBox e'.N, g (y - x) *
          testZ (scatW (e'.nodeS ω k)) (Finset.univ.filter fun i =>
            Λ (clockTime gr k) ≤ e'.physE (e'.nodeS ω k) i) m x) jt +
        C * e'.fsup T * (∑ k ∈ Finset.range jt,
          clockStep gr k * Λ (clockTime gr k) / r (clockTime gr k) ^ 2) + η ∧
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N m g y fun X =>
          scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt ≤
        clockTime gr jt * e'.fsup T := by
  obtain ⟨C₅a, Ca, hCa, hsa⟩ := score_aperture hχ C₁ hC₁
  refine ⟨max C₅a 0, 3 * (1 + Ca), by positivity, ?_⟩
  intro C₅ hC₅ e hχe hmass T hT hτ0 hτ1 m L Cd hmL hLN g hg Λ₀ hΛ₀ η hη
  have hη'0 : 0 < η / (1 + 3 * Λ₀ * T) := div_pos hη (by positivity)
  obtain ⟨n₀a, hn₀a⟩ := hsa C₅ ((le_max_left _ _).trans hC₅) e hχe T hT hτ0 hτ1
    (η / (1 + 3 * Λ₀ * T)) hη'0
  refine ⟨max n₀a (⌈32 / e.τ⌉₊ + 1), fun ncp hncp => ?_⟩
  obtain ⟨hν, h₀, hh₀, hb⟩ := hn₀a ncp ((le_max_left _ _).trans hncp)
  refine ⟨hν, h₀, hh₀, ?_⟩
  intro ng gr hfit r hr0 hrm hrg Λ hΛ jt hjt 𝒜 h𝒜
  have hncp0 : 0 < ncp := by
    have := (le_max_right _ _).trans hncp; omega
  have hfin : IsFiniteMeasure (e.withNcp ncp).law :=
    ⟨(hmass : (e.withNcp ncp).law Set.univ ≤ 1).trans_lt ENNReal.one_lt_top⟩
  have hp : ∀ (A : Finset (Site (e.withNcp ncp).N × Fin (e.withNcp ncp).ncp)) i,
      copyP (e.withNcp ncp).τ A i ≤ 1 / 32 := by
    intro A i
    refine (copyP_le (ncp := ncp) hτ0 hτ1.le hncp0 A i).trans ?_
    have h1 : 32 / e.τ ≤ (ncp : ℝ) := by
      have h2 := Nat.le_ceil (32 / e.τ)
      have h3 : ((⌈32 / e.τ⌉₊ + 1 : ℕ) : ℝ) ≤ ncp := by
        exact_mod_cast (le_max_right _ _).trans hncp
      push_cast at h3
      linarith
    have h4 : 32 ≤ (ncp : ℝ) * e.τ := by rwa [div_le_iff₀ hτ0] at h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : (2 : ℝ) ^ m ≤ (e.withNcp ncp).N := hmL.trans hLN
  have hC₅0 : 0 ≤ C₅ := (le_max_right _ _).trans hC₅
  have hlaw : ∀ᵐ w ∂(e.withNcp ncp).law, ∀ x, 0 ≤ w.2 x :=
    (ct_law_marks (e.withNcp ncp)).mono fun w hw x => by
      rcases hw x with h | h <;> rw [h]
      exact (Real.exp_pos _).le
  obtain ⟨hF0, hF⟩ := ct_fsup (e.withNcp ncp) hlaw hτ0 hτ1.le hT.le
  have h0 : clockTime gr 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
  have hsum : ∑ k ∈ Finset.range jt, clockStep gr k = clockTime gr jt := by
    have := ct_sum_step gr (Nat.zero_le jt)
    rw [← Finset.range_eq_Ico, h0, sub_zero] at this
    exact this
  have hjT : clockTime gr jt ≤ T := hfit.2 ▸ ct_time_mono gr hjt
  have hnode := fun k => ct_node (e.withNcp ncp) hν hτ0 hτ1 hncp0 hp hm hg gr hC₅0 r k
    (hΛ (clockTime gr k)).1 𝒜 h𝒜
  refine ⟨?_, ?_⟩
  · unfold Experiment.cInt
    refine ct_sum_arith (fun k => clockStep gr k) _ _
      (fun k => (((e.withNcp ncp).N : ℝ) ^ 2)⁻¹ * ∫ ω, ∑ i,
        (e.withNcp ncp).gridScore gr C₅ r ω k i *
          scatAlpha ((e.withNcp ncp).nodeS ω k) i ∂(e.withNcp ncp).gridLaw hν gr)
      (fun k => Λ (clockTime gr k)) (fun k => r (clockTime gr k) ^ 2) (Ca := Ca)
      (η' := η / (1 + 3 * Λ₀ * T)) (Λ₀ := Λ₀) (T := T) (ct_step_nonneg gr)
      (fun k _ => (hnode k).1) (fun k _ => (hnode k).2.1)
      (fun k hk => hb ng gr hfit r hr0 hrm hrg k
        ((Finset.mem_range.1 hk).le.trans hjt)) (fun k => hΛ (clockTime gr k))
      (fun k => pow_pos (hr0 _) 2) hF0
      hη'0.le (hsum.le.trans hjT) (by linarith) (by linarith) ?_
    have hden : 0 < 1 + 3 * Λ₀ * T := by positivity
    have hq : η / (1 + 3 * Λ₀ * T) * (1 + 3 * Λ₀ * T) = η := div_mul_cancel₀ _ hden.ne'
    nlinarith [mul_nonneg hη'0.le (mul_nonneg hΛ₀ hT.le)]
  · unfold Experiment.cInt
    calc ∑ k ∈ Finset.range jt, clockStep gr k * (e.withNcp ncp).cAvg hν gr 𝒜 _
        ≤ ∑ k ∈ Finset.range jt, clockStep gr k * (e.withNcp ncp).fsup T := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (ct_step_nonneg gr k)
          refine ((hnode k).2.2).trans (hF _ ⟨ct_time_nonneg gr k, ?_⟩)
          exact (ct_time_mono gr ((Finset.mem_range.1 hk).le.trans hjt)).trans (hfit.2 ▸ le_rfl)
      _ = clockTime gr jt * (e.withNcp ncp).fsup T := by rw [← Finset.sum_mul, hsum]


/-! ### The threshold before the cell choice -/

/-- `centroid_terms` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem centroid_terms' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ C₅₀ C : ℝ, 0 < C ∧ ∀ C₅ : ℝ, C₅₀ ≤ C₅ → ∀ (e : Experiment), e.χ = χ →
     ∀ T : ℝ, 0 < T → 0 < e.τ → e.τ < 1 →
    ∀ (m : ℕ) (L Cd : ℝ), (2 : ℝ) ^ m ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ,
    TorusDensity e.N Cd L g → ∀ Λ₀ : ℝ, 0 ≤ Λ₀ → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice
      (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r : ℝ → ℝ, (∀ s, 0 < r s) → Monotone r →
      (∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) →
      ∀ Λ : ℝ → ℝ, (∀ s, 0 ≤ Λ s ∧ Λ s ≤ Λ₀) → ∀ (jt : ℕ), jt ≤ ng →
      ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      let 𝒜c := fun (ω : e'.GridΩ ng) (k : ℕ) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω k)
      let Sh := fun (ω : e'.GridΩ ng) (k : ℕ) => copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (a : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k a.1
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N m g y fun X =>
          scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt ≤
        C * e'.cInt hν gr 𝒜 (fun k y ω => ∫ x in torusBox e'.N, g (y - x) *
          testZ (scatW (e'.nodeS ω k)) (Finset.univ.filter fun i =>
            Λ (clockTime gr k) ≤ e'.physE (e'.nodeS ω k) i) m x) jt +
        C * e'.fsup T * (∑ k ∈ Finset.range jt,
          clockStep gr k * Λ (clockTime gr k) / r (clockTime gr k) ^ 2) + η ∧
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N m g y fun X =>
          scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt ≤
        clockTime gr jt * e'.fsup T := by
  obtain ⟨C₅a, Ca, hCa, hsa⟩ := score_aperture' hχ C₁ hC₁
  refine ⟨max C₅a 0, 3 * (1 + Ca), by positivity, ?_⟩
  intro C₅ hC₅ e hχe T hT hτ0 hτ1 m L Cd hmL hLN g hg Λ₀ hΛ₀ η hη
  have hη'0 : 0 < η / (1 + 3 * Λ₀ * T) := div_pos hη (by positivity)
  obtain ⟨n₀a, hn₀a⟩ := hsa C₅ ((le_max_left _ _).trans hC₅) e hχe T hT hτ0 hτ1
    (η / (1 + 3 * Λ₀ * T)) hη'0
  refine ⟨max n₀a (⌈32 / e.τ⌉₊ + 1), fun cc' hmass ncp hncp => ?_⟩
  intro e'
  obtain ⟨hν, h₀, hh₀, hb⟩ := hn₀a cc' ncp ((le_max_left _ _).trans hncp)
  refine ⟨hν, h₀, hh₀, ?_⟩
  intro ng gr hfit r hr0 hrm hrg Λ hΛ jt hjt 𝒜 h𝒜
  have hncp0 : 0 < ncp := by
    have := (le_max_right _ _).trans hncp; omega
  have hfin : IsFiniteMeasure e'.law :=
    ⟨(hmass : e'.law Set.univ ≤ 1).trans_lt ENNReal.one_lt_top⟩
  have hp : ∀ (A : Finset (Site e'.N × Fin e'.ncp)) i,
      copyP e'.τ A i ≤ 1 / 32 := by
    intro A i
    refine (copyP_le (ncp := ncp) hτ0 hτ1.le hncp0 A i).trans ?_
    have h1 : 32 / e.τ ≤ (ncp : ℝ) := by
      have h2 := Nat.le_ceil (32 / e.τ)
      have h3 : ((⌈32 / e.τ⌉₊ + 1 : ℕ) : ℝ) ≤ ncp := by
        exact_mod_cast (le_max_right _ _).trans hncp
      push_cast at h3
      linarith
    have h4 : 32 ≤ (ncp : ℝ) * e.τ := by rwa [div_le_iff₀ hτ0] at h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : (2 : ℝ) ^ m ≤ e'.N := hmL.trans hLN
  have hC₅0 : 0 ≤ C₅ := (le_max_right _ _).trans hC₅
  have hlaw : ∀ᵐ w ∂e'.law, ∀ x, 0 ≤ w.2 x :=
    (ct_law_marks e').mono fun w hw x => by
      rcases hw x with h | h <;> rw [h]
      exact (Real.exp_pos _).le
  obtain ⟨hF0, hF⟩ := ct_fsup e' hlaw hτ0 hτ1.le hT.le
  have h0 : clockTime gr 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
  have hsum : ∑ k ∈ Finset.range jt, clockStep gr k = clockTime gr jt := by
    have := ct_sum_step gr (Nat.zero_le jt)
    rw [← Finset.range_eq_Ico, h0, sub_zero] at this
    exact this
  have hjT : clockTime gr jt ≤ T := hfit.2 ▸ ct_time_mono gr hjt
  have hnode := fun k => ct_node e' hν hτ0 hτ1 hncp0 hp hm hg gr hC₅0 r k
    (hΛ (clockTime gr k)).1 𝒜 h𝒜
  refine ⟨?_, ?_⟩
  · unfold Experiment.cInt
    refine ct_sum_arith (fun k => clockStep gr k) _ _
      (fun k => ((e'.N : ℝ) ^ 2)⁻¹ * ∫ ω, ∑ i,
        e'.gridScore gr C₅ r ω k i *
          scatAlpha (e'.nodeS ω k) i ∂e'.gridLaw hν gr)
      (fun k => Λ (clockTime gr k)) (fun k => r (clockTime gr k) ^ 2) (Ca := Ca)
      (η' := η / (1 + 3 * Λ₀ * T)) (Λ₀ := Λ₀) (T := T) (ct_step_nonneg gr)
      (fun k _ => (hnode k).1) (fun k _ => (hnode k).2.1)
      (fun k hk => hb ng gr hfit r hr0 hrm hrg k
        ((Finset.mem_range.1 hk).le.trans hjt)) (fun k => hΛ (clockTime gr k))
      (fun k => pow_pos (hr0 _) 2) hF0
      hη'0.le (hsum.le.trans hjT) (by linarith) (by linarith) ?_
    have hden : 0 < 1 + 3 * Λ₀ * T := by positivity
    have hq : η / (1 + 3 * Λ₀ * T) * (1 + 3 * Λ₀ * T) = η := div_mul_cancel₀ _ hden.ne'
    nlinarith [mul_nonneg hη'0.le (mul_nonneg hΛ₀ hT.le)]
  · unfold Experiment.cInt
    calc ∑ k ∈ Finset.range jt, clockStep gr k * e'.cAvg hν gr 𝒜 _
        ≤ ∑ k ∈ Finset.range jt, clockStep gr k * e'.fsup T := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (ct_step_nonneg gr k)
          refine ((hnode k).2.2).trans (hF _ ⟨ct_time_nonneg gr k, ?_⟩)
          exact (ct_time_mono gr ((Finset.mem_range.1 hk).le.trans hjt)).trans (hfit.2 ▸ le_rfl)
      _ = clockTime gr jt * e'.fsup T := by rw [← Finset.sum_mul, hsum]

end Anderson2D.Variation
