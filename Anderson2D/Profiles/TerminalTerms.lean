module

public import Anderson2D.Profiles.TestMartingale
public import Anderson2D.Profiles.Scores
public import Anderson2D.Profiles.Sphere
public import Anderson2D.Variation.FirstVariation
public import Anderson2D.Profiles.PairOrder
public import Anderson2D.Profiles.GridBridge

/-!
# The terminal terms of §42.4.2

The terminal values `⟨V₀(θ(r))(t)⟩ + ⟨V₁^∧(θ(r))(t)⟩` at the sphere test `X'_{m,y}`, bounded by the
terminal comparison `g * B_{m,b_t}(t)` and `C(1 + log N) 𝔣 4^{b_t}/r(t)²`.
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
private theorem tt_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · change Continuous fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.1 / N)
    fun_prop
  · change Continuous fun x : ℝ × ℝ => Real.sin (2 * Real.pi * x.1 / N)
    fun_prop
  · change Continuous fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.2 / N)
    fun_prop
  · change Continuous fun x : ℝ × ℝ => Real.sin (2 * Real.pi * x.2 / N)
    fun_prop

omit [NeZero N] in
/-- `λ_R(x − y)` is jointly continuous for `R > 0`. -/
private theorem tt_lam_cont {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := tt_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

omit [NeZero N] in
/-- `λ_R(x − y) = λ_R(y − x)`. -/
private theorem tt_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
/-- `0 ≤ λ_R ≤ 4c_R²/R²`. -/
private theorem tt_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x − y) = 1`. -/
private theorem tt_lam_int2 {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [tt_lam_symm R x]
  exact sphereLam_integral N hR x

omit [NeZero N] in
private theorem tt_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

omit [NeZero N] in
private theorem tt_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

omit [NeZero N] in
/-- A section of a jointly measurable function in its first variable is measurable. -/
private theorem tt_meas_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β → ℝ} (hf : Measurable fun q : α × β => f q.1 q.2) (b : β) :
    Measurable fun a => f a b :=
  hf.comp (measurable_id.prodMk measurable_const)

omit [NeZero N] in
/-- A section of a jointly measurable function in its second variable is measurable. -/
private theorem tt_meas_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β → ℝ} (hf : Measurable fun q : α × β => f q.1 q.2) (a : α) :
    Measurable fun b => f a b :=
  hf.comp (measurable_const.prodMk measurable_id)

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem tt_kerP (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := tt_box_finite N
  induction n with
  | zero =>
    refine ⟨(tt_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := tt_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using tt_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((tt_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (tt_box_meas N) fun y _ =>
          mul_nonneg (tt_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((tt_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (tt_lam_bound hR x y).1]
              exact (tt_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (tt_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (tt_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((tt_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tt_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (tt_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (tt_lam_bound hR x y).1 (tt_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, tt_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((tt_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tt_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (tt_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (tt_lam_bound hR x r.2).1 (tt_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact tt_lam_int2 hR x

/-- `P_n` has unit mass in its first variable. -/
private theorem tt_kerP_left (n : ℕ) (z : ℝ × ℝ) : ∫ x in torusBox N, kerP N n x z = 1 := by
  have := tt_box_finite N
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    obtain ⟨hm, hb, -⟩ := tt_kerP (N := N) n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hint : Integrable (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
        (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((tt_lam_cont hR).measurable.mul
          (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      · change ‖sphereLam N (2 ^ (n + 1)) r.1 r.2 * kerP N n r.2 z‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tt_lam_bound hR r.1 r.2).1
          (hb r.2 z).1)]
        exact mul_le_mul (tt_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
          (le_trans (tt_lam_bound hR r.1 r.2).1 (tt_lam_bound hR r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

end Kernel

section Dens

variable {N : ℕ} [NeZero N]

/-- The chord coordinates are `N`-periodic in the first coordinate. -/
private theorem tt_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The chord coordinates are `N`-periodic in the second coordinate. -/
private theorem tt_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `P_n(z, ·)` is `N`-periodic in each coordinate of its second variable. -/
private theorem tt_kerP_per (n : ℕ) (z : ℝ × ℝ) (a b : ℝ) :
    kerP N n z (a + N, b) = kerP N n z (a, b) ∧ kerP N n z (a, b + N) = kerP N n z (a, b) := by
  induction n generalizing z with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [kerP, sphereLam, lamRaw, tt_chordVec_add_fst]
    · simp only [kerP, sphereLam, lamRaw, tt_chordVec_add_snd]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a + N, b) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).1]
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b + N) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).2]

/-- Reflected integral of a periodic function over one period. -/
private theorem tt_ico_flip {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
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
private theorem tt_ico_shift {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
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
private theorem tt_integrableOn_box {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : IntegrableOn f (torusBox N) := by
  have := tt_box_finite N
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

omit [NeZero N] in
/-- The integral over `[0, N)²` of `g (y − x)` for `N`-periodic `g` is `∫ g`. -/
private theorem tt_box_flip {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (y - x)) (torusBox N) :=
    tt_integrableOn_box (hm.comp (measurable_const.sub measurable_id)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := tt_integrableOn_box hm hB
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
        exact tt_ico_flip hN (fun b => g (y.1 - a, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        tt_ico_flip hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

omit [NeZero N] in
/-- The integral over `[0, N)²` of `g (x − y)` for `N`-periodic `g` is `∫ g`. -/
private theorem tt_box_shift {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (x - y)) (torusBox N) :=
    tt_integrableOn_box (hm.comp (measurable_id.sub measurable_const)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := tt_integrableOn_box hm hB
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
        exact tt_ico_shift hN (fun b => g (a - y.1, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        tt_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

omit [NeZero N] in
/-- A density of the torus is bounded in absolute value. -/
private theorem tt_dens_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (x : ℝ × ℝ) : |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
/-- The mass of the reflected density. -/
private theorem tt_dens_flip {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = 1 := by
  rw [tt_box_flip hg.meas (tt_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

omit [NeZero N] in
/-- The mass of the shifted density. -/
private theorem tt_dens_shift {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = 1 := by
  rw [tt_box_shift hg.meas (tt_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

/-- The convolved integrand is jointly measurable. -/
private theorem tt_conv_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      g (r.1.1 - r.2) * kerP N n r.2 r.1.2 :=
  (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
    ((tt_kerP (N := N) n).1.comp (measurable_snd.prodMk measurable_fst.snd))

/-- The kernel `G_{n,y}` is a density of the torus with the same sup bound. -/
private theorem tt_gKer_density {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) : TorusDensity N C₀ L (gKer N n g y) := by
  have hfin := tt_box_finite N
  cases n with
  | zero =>
    refine ⟨hg.meas.comp (measurable_const.sub measurable_id), fun x => hg.nonneg _,
      fun x => hg.le _, fun x => ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change g (y - (x + ((N : ℝ), 0))) = g (y - x)
        have := (hg.periodic (y - (x + ((N : ℝ), 0)))).1
        rw [show y - (x + ((N : ℝ), 0)) + ((N : ℝ), 0) = y - x by
          ext <;> simp; ring] at this
        exact this.symm
      · change g (y - (x + (0, (N : ℝ)))) = g (y - x)
        have := (hg.periodic (y - (x + (0, (N : ℝ))))).2
        rw [show y - (x + (0, (N : ℝ))) + (0, (N : ℝ)) = y - x by
          ext <;> simp; ring] at this
        exact this.symm
    · exact tt_dens_flip hg y
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := tt_kerP (N := N) n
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
      tt_integrableOn_box ((hg.meas.comp (measurable_const.sub measurable_id)).mul
        (hkm.comp (measurable_id.prodMk measurable_const)))
        (B := C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4))
        fun z => by rw [abs_of_nonneg (hB z x).1]; exact (hB z x).2
    refine ⟨hmeas, fun x => setIntegral_nonneg (tt_box_meas N) fun z _ => (hB z x).1,
      fun x => ?_, fun x => ?_, ?_⟩
    · change ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
      calc ∫ z in torusBox N, g (y - z) * kerP N n z x
          ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
            refine setIntegral_mono_on (hintz x) ?_ (tt_box_meas N) fun z _ =>
              mul_le_mul_of_nonneg_right (hg.le _) (hkb z x).1
            refine Integrable.const_mul ?_ _
            exact tt_integrableOn_box (hkm.comp (measurable_id.prodMk measurable_const))
              (B := sphereC N 1 ^ 2 * 4) fun z => by
                rw [abs_of_nonneg (hkb z x).1]; exact (hkb z x).2
        _ = C₀ / L ^ 2 := by rw [integral_const_mul, tt_kerP_left, mul_one]
    · refine ⟨?_, ?_⟩
      · change ∫ z in torusBox N, g (y - z) * kerP N n z (x + ((N : ℝ), 0)) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (tt_kerP_per (N := N) n z x.1 x.2).1
        have e : x + ((N : ℝ), 0) = (x.1 + N, x.2) := by ext <;> simp
        rw [e, this]
      · change ∫ z in torusBox N, g (y - z) * kerP N n z (x + (0, (N : ℝ))) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (tt_kerP_per (N := N) n z x.1 x.2).2
        have e : x + (0, (N : ℝ)) = (x.1, x.2 + N) := by ext <;> simp
        rw [e, this]
    · change ∫ x in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
      have hint : Integrable (Function.uncurry fun x z => g (y - z) * kerP N n z x)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4))
          (ae_of_all _ fun r => ?_)
        · exact ((hg.meas.comp (measurable_const.sub measurable_snd)).mul
            (hkm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖g (y - r.2) * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (hB r.2 r.1).1]
          exact (hB r.2 r.1).2
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hk1, mul_one]
      exact tt_dens_flip hg y

/-- `G_{n,y}(x)` is jointly measurable in `(y, x)`. -/
private theorem tt_gKer_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g q.1 q.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    exact ((tt_conv_meas hg n).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `∫_y G_{n,y}(x) dy = 1`. -/
private theorem tt_gKer_marg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (x : ℝ × ℝ) : ∫ y in torusBox N, gKer N n g y x = 1 := by
  have hfin := tt_box_finite N
  cases n with
  | zero => exact tt_dens_shift hg x
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := tt_kerP (N := N) n
    change ∫ y in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
    have hint : Integrable (Function.uncurry fun y z => g (y - z) * kerP N n z x)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4))
        (ae_of_all _ fun r => ?_)
      · exact ((tt_conv_meas hg n).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
      · change ‖g (r.1 - r.2) * kerP N n r.2 x‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg.nonneg _) (hkb r.2 x).1)]
        exact mul_le_mul (hg.le (r.1 - r.2)) (hkb r.2 x).2 (hkb r.2 x).1
          (le_trans (hg.nonneg (r.1 - r.2)) (hg.le (r.1 - r.2)))
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, tt_dens_shift hg, one_mul]
    exact tt_kerP_left n x

end Dens

section MartLayer

open ProbabilityTheory

variable {m n : ℕ}

/-- The seed of a node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem tt_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of a step before node `j` is measurable with respect to the past of node `j`. -/
private theorem tt_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (tt_seed_meas (Nat.succ_le_of_lt h)))

/-- The event `{a ∈ A_i}` with `i ≤ j` belongs to the past of node `j`. -/
private theorem tt_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    tt_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift `y_j(a)` as a sum over the steps before node `j`. -/
private theorem tt_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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
private theorem tt_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => tt_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (tt_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (tt_coin_meas hij a (measurableSet_singleton true)).inter
    (tt_mem_rung_meas hij.le a).compl

/-- The node times are nondecreasing. -/
private theorem tt_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ n
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact g.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ n
    · rw [dite_eq_left hj]; exact g.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

end MartLayer

section StateMeas

/-- A function of the sample and the state at node `k` is measurable on the grid space. -/
private theorem tt_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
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
    (tt_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (tt_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

/-- The weights `W_ij` of the state at node `k` are measurable on the grid space. -/
private theorem tt_W_meas (e : Experiment) {n : ℕ} (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ n => scatW (e.nodeS ω k) i j := by
  have hG : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => scatW (e.state p.1 A p.2) i j :=
    fun A => by
      simp only [scatW, Matrix.sub_apply]
      exact ((e.state_measurable A i j).sub measurable_const).norm.pow_const 2
  exact tt_grid_meas e (G := fun w A y => scatW (e.state w A y) i j) hG k

/-- The mean squared step `e_i` of the state at node `k` is measurable on the grid space. -/
private theorem tt_physE_meas (e : Experiment) {n : ℕ} (k : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ n => e.physE (e.nodeS ω k) i := by
  unfold Experiment.physE rowEn scatAlpha
  exact (Finset.measurable_sum _ fun l _ => (tt_W_meas e k i l).mul_const _).div
    (Finset.measurable_sum _ fun l _ => tt_W_meas e k i l)

/-- The grid score `θ_i(s_j; r)` is measurable on the grid space. -/
private theorem tt_score_meas (e : Experiment) {n : ℕ} (gr : GridNodes n) (C₅ : ℝ)
    (r : ℝ → ℝ) (j : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ n => e.gridScore gr C₅ r ω j i := by
  classical
  have hP : ∀ k, MeasurableSet {ω : e.GridΩ n |
      r (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i} :=
    fun k => measurableSet_le measurable_const (tt_physE_meas e k i)
  have hex : MeasurableSet {ω : e.GridΩ n |
      ∃ k ≤ j, r (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i} := by
    have : {ω : e.GridΩ n | ∃ k ≤ j, r (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i} =
        ⋃ k, ⋃ (_ : k ≤ j), {ω | r (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hP k
  have hfg : Measurable fun ω : e.GridΩ n => Nat.findGreatest
      (fun k => r (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i) j :=
    measurable_findGreatest fun k _ => hP k
  have hval : Measurable fun ω : e.GridΩ n => Real.exp (-(C₅ * (clockTime gr j -
      clockTime gr (Nat.findGreatest
        (fun k => r (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i) j)))) :=
    (measurable_from_nat (f := fun v : ℕ =>
      Real.exp (-(C₅ * (clockTime gr j - clockTime gr v))))).comp hfg
  unfold Experiment.gridScore
  exact Measurable.ite hex hval measurable_const

/-- The grid score lies in `[0, 1]` for `C₅ ≥ 0`. -/
private theorem tt_score_mem (e : Experiment) {n : ℕ} (gr : GridNodes n) {C₅ : ℝ} (hC₅ : 0 ≤ C₅)
    (r : ℝ → ℝ) (ω : e.GridΩ n) (j : ℕ) (i : Site e.N) :
    0 ≤ e.gridScore gr C₅ r ω j i ∧ e.gridScore gr C₅ r ω j i ≤ 1 := by
  classical
  unfold Experiment.gridScore
  split_ifs
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have h1 := tt_time_mono gr (Nat.findGreatest_le (P := fun k =>
      r (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i) j)
    have := mul_nonneg hC₅ (sub_nonneg.2 h1)
    linarith
  · exact ⟨le_rfl, zero_le_one⟩

end StateMeas

section Unitary

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The rows of a unitary matrix are orthonormal. -/
private theorem tt_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    ∑ l, S a l * conj (S c l) = if a = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) a) c
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `Σ_c |S_ac|² = 1`. -/
private theorem tt_row_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    ∑ c, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (tt_row hS a a)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `ϖ_a = Σ_{c ≠ a} |S_ac|²`. -/
private theorem tt_cAp_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    cAp S a = ∑ c ∈ Finset.univ.erase a, ‖S a c‖ ^ 2 := by
  have h := tt_row_norm hS a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [cAp]
  linarith

/-- `0 ≤ ϖ_a`. -/
private theorem tt_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    0 ≤ cAp S a := by
  rw [tt_cAp_row hS]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `0 ≤ ĥ_ac ≤ 1` for unitary `S`. -/
private theorem tt_cH_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    0 ≤ cH S a c ∧ cH S a c ≤ 1 := by
  have hu : 0 ≤ cU S a c :=
    div_nonneg (sq_nonneg _) (mul_nonneg (tt_cAp_nonneg hS a) (tt_cAp_nonneg hS c))
  unfold cH
  refine ⟨div_nonneg hu (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- `W_ij = |(S − 1)_ij|² ≤ 4` for unitary `S`. -/
private theorem tt_scatW_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (i j : κ) :
    scatW S i j ≤ 4 := by
  have h1 : ‖S i j‖ ≤ 1 := by
    have h := tt_row_norm hS i
    have hle : ‖S i j‖ ^ 2 ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (f := fun c => ‖S i c‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    nlinarith [norm_nonneg (S i j)]
  have h2 : ‖(1 : Matrix κ κ ℂ) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have h3 : ‖(S - 1) i j‖ ≤ 2 := by
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith)
  unfold scatW
  nlinarith [norm_nonneg ((S - 1) i j)]

/-- `d_a = Σ_l |S_al|² ‖X_l − X_a‖²` for unitary `S`. -/
private theorem tt_cRowE_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [cRowE, ← (variations_le hS X).1 a, rowEn]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : a = l
  · subst h; simp
  · simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, norm_sub_rev (X a) (X l)]

/-- `d_a = Σ_{l ≠ a} |S_al|² ‖X_l − X_a‖²`. -/
private theorem tt_cRowE_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [tt_cRowE_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

/-- `0 ≤ d_a`. -/
private theorem tt_cRowE_nonneg (S : Matrix κ κ ℂ) (X : κ → F) (a : κ) :
    0 ≤ cRowE S X a :=
  Finset.sum_nonneg fun _ _ => by unfold vecYsq; positivity

/-- `D_a = Σ_l |S_al|² (X_l − X_a)` for unitary `S`. -/
private theorem tt_vecD_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ) :
    vecD S X a = ∑ l, ‖S a l‖ ^ 2 • (X l - X a) := by
  have hre : ∀ l, (S a l * conj (S a l)).re = ‖S a l‖ ^ 2 := fun l => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [vecD, vecY, ite_true, hre, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    tt_row_norm hS a, one_smul]

/-- `D_a = Σ_{l ≠ a} |S_al|² (X_l − X_a)`. -/
private theorem tt_vecD_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : vecD S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 • (X l - X a) := by
  rw [tt_vecD_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

/-- Cauchy–Schwarz for the copy centroid: `|D_a|² ≤ ϖ_a d_a` for unitary `S`. -/
private theorem tt_vecD_sq_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : ‖vecD S X a‖ ^ 2 ≤ cAp S a * cRowE S X a := by
  rw [tt_vecD_erase hS, tt_cAp_row hS, tt_cRowE_erase hS]
  have hn : ‖∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 • (X l - X a)‖ ≤
      ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hcs : (∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖) ^ 2 ≤
      (∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2) *
        ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun l _ => sq_nonneg _)
      (fun l _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun l _ => le_of_eq ?_
    ring
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs

end Unitary

section Sph

variable {N : ℕ} [NeZero N]

/-- Two points of the sphere data are at squared distance at most `64`. -/
private theorem tt_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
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

/-- The chordal identity (42.2) [eq:Y2]: `k_R(x; i, j) = ‖f_{R,x}(i) − f_{R,x}(j)‖²` for
`1 ≤ R ≤ N`. -/
private theorem tt_kSph_eq {R : ℝ} (hR1 : 1 ≤ R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
    kSph N R x i j = ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 := by
  obtain ⟨C, -, h⟩ := sphere_identities
  rw [kSph]
  exact ((h N R hR1 hRN x i j).1).symm

/-- `0 ≤ k_R(x; i, j) ≤ 64` for `1 ≤ R ≤ N`. -/
private theorem tt_kSph_bd {R : ℝ} (hR1 : 1 ≤ R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
    0 ≤ kSph N R x i j ∧ kSph N R x i j ≤ 64 := by
  rw [tt_kSph_eq hR1 hRN]
  exact ⟨sq_nonneg _, tt_sphere_dist (by linarith) hRN x i j⟩

/-- `x ↦ k_R(x; i, j)` is measurable for `R > 0`. -/
private theorem tt_kSph_meas {R : ℝ} (hR : 0 < R) (i j : Site N) :
    Measurable fun x => kSph N R x i j := by
  unfold kSph
  have h1 := tt_meas_left (f := sphereLam N R) (tt_lam_cont hR).measurable (siteEmb i)
  have h2 := tt_meas_left (f := sphereLam N R) (tt_lam_cont hR).measurable (siteEmb j)
  exact measurable_const.mul (h1.mul h2).sqrt

/-- The chord distance of two sites is at most `N`. -/
private theorem tt_siteVec_le (i j : Site N) : ‖siteVec N i - siteVec N j‖ ≤ N := by
  have hsq : ‖siteVec N i - siteVec N j‖ ^ 2 = chordSq N i j := by
    simp only [siteVec, chordVec, siteEmb, chordSq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_four, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hd := chordSq_le_diam i j
  have hpi : 8 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : 8 * (N : ℝ) ^ 2 / Real.pi ^ 2 ≤ (N : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]
  have h2 : ‖siteVec N i - siteVec N j‖ ^ 2 ≤ (N : ℝ) ^ 2 := by rw [hsq]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hN two_ne_zero).1 h2

end Sph

section KerK

variable {N : ℕ} [NeZero N]

/-- `K_{b+k+1,b}` is jointly measurable, takes values in `[0, 4c²/R²]` at `R = 2^{b+1}` and has
unit mass in its first variable. -/
private theorem tt_kerK (b k : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerK N b (k + 1) q.1 q.2) ∧
      (∀ x z, 0 ≤ kerK N b (k + 1) x z ∧
        kerK N b (k + 1) x z ≤ sphereC N (2 ^ (b + 1)) ^ 2 * (4 / (2 ^ (b + 1)) ^ 2)) ∧
      ∀ z, ∫ x in torusBox N, kerK N b (k + 1) x z = 1 := by
  have hfin := tt_box_finite N
  have hR1 : (0 : ℝ) < 2 ^ (b + 1) := by positivity
  set B₀ := sphereC N (2 ^ (b + 1)) ^ 2 * (4 / (2 ^ (b + 1)) ^ 2) with hB₀
  induction k with
  | zero =>
    exact ⟨(tt_lam_cont hR1).measurable, fun x z => tt_lam_bound hR1 x z,
      fun z => sphereLam_integral N hR1 z⟩
  | succ k ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (b + k + 2) := by positivity
    have hK : ∀ x z, kerK N b (k + 1 + 1) x z =
        ∫ y in torusBox N, sphereLam N (2 ^ (b + k + 2)) x y * kerK N b (k + 1) y z :=
      fun x z => by simp only [kerK]
    have hB0 : 0 ≤ B₀ := le_trans (hb 0 0).1 (hb 0 0).2
    have hlamI : ∀ x, IntegrableOn (fun y => sphereLam N (2 ^ (b + k + 2)) x y) (torusBox N) :=
      fun x => tt_integrableOn_box
        (tt_meas_right (f := sphereLam N (2 ^ (b + k + 2))) (tt_lam_cont hR).measurable x)
        (B := sphereC N (2 ^ (b + k + 2)) ^ 2 * (4 / (2 ^ (b + k + 2)) ^ 2)) fun y => by
          rw [abs_of_nonneg (tt_lam_bound hR x y).1]; exact (tt_lam_bound hR x y).2
    have hprodI : ∀ x z, IntegrableOn (fun y => sphereLam N (2 ^ (b + k + 2)) x y *
        kerK N b (k + 1) y z) (torusBox N) := fun x z =>
      tt_integrableOn_box
        ((tt_meas_right (f := sphereLam N (2 ^ (b + k + 2))) (tt_lam_cont hR).measurable x).mul
          (tt_meas_left (f := kerK N b (k + 1)) hm z))
        (B := sphereC N (2 ^ (b + k + 2)) ^ 2 * (4 / (2 ^ (b + k + 2)) ^ 2) * B₀) fun y => by
          rw [abs_of_nonneg (mul_nonneg (tt_lam_bound hR x y).1 (hb y z).1)]
          exact mul_le_mul (tt_lam_bound hR x y).2 (hb y z).2 (hb y z).1
            (le_trans (tt_lam_bound hR x y).1 (tt_lam_bound hR x y).2)
    refine ⟨?_, fun x z => ⟨?_, ?_⟩, fun z => ?_⟩
    · have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
          sphereLam N (2 ^ (b + k + 2)) r.1.1 r.2 * kerK N b (k + 1) r.2 r.1.2 :=
        ((tt_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
          (hm.comp (measurable_snd.prodMk measurable_fst.snd))
      exact (hFm.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (torusBox N))).measurable
    · rw [hK]
      exact setIntegral_nonneg (tt_box_meas N) fun y _ =>
        mul_nonneg (tt_lam_bound hR x y).1 (hb y z).1
    · rw [hK]
      calc ∫ y in torusBox N, sphereLam N (2 ^ (b + k + 2)) x y * kerK N b (k + 1) y z
          ≤ ∫ y in torusBox N, sphereLam N (2 ^ (b + k + 2)) x y * B₀ :=
            setIntegral_mono_on (hprodI x z) ((hlamI x).mul_const _) (tt_box_meas N)
              fun y _ => mul_le_mul_of_nonneg_left (hb y z).2 (tt_lam_bound hR x y).1
        _ = B₀ := by rw [integral_mul_const, tt_lam_int2 hR, one_mul]
    · have hint : Integrable (Function.uncurry fun x y =>
          sphereLam N (2 ^ (b + k + 2)) x y * kerK N b (k + 1) y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (b + k + 2)) ^ 2 *
          (4 / (2 ^ (b + k + 2)) ^ 2) * B₀) (ae_of_all _ fun r => ?_)
        · exact ((tt_lam_cont hR).measurable.mul
            (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (b + k + 2)) r.1 r.2 * kerK N b (k + 1) r.2 z‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tt_lam_bound hR r.1 r.2).1
            (hb r.2 z).1)]
          exact mul_le_mul (tt_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
            (le_trans (tt_lam_bound hR r.1 r.2).1 (tt_lam_bound hR r.1 r.2).2)
      simp only [hK]
      rw [integral_integral_swap hint]
      simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
      exact hi z

end KerK

section Integrals

variable {N : ℕ}

/-- Linearity of a weighted integral over the box in finitely many terms. -/
private theorem tt_int_lin {ι : Type*} (s : Finset ι) (K : ℝ × ℝ → ℝ) (c : ι → ℝ)
    (u : ι → ℝ × ℝ → ℝ) (hi : ∀ p ∈ s, IntegrableOn (fun z => K z * u p z) (torusBox N)) :
    ∫ z in torusBox N, K z * ∑ p ∈ s, c p * u p z =
      ∑ p ∈ s, c p * ∫ z in torusBox N, K z * u p z := by
  have e : ∀ z, K z * ∑ p ∈ s, c p * u p z = ∑ p ∈ s, c p * (K z * u p z) := fun z => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun p hp => (hi p hp).const_mul (c p)]
  exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _

/-- Fubini for a kernel of unit mass in its first variable:
`∫_x ∫_z K(x, z) u(z) = ∫_z u(z)`. -/
private theorem tt_mass_swap {K : ℝ × ℝ → ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ} {B B' : ℝ}
    (hKm : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => K q.1 q.2) (hKb : ∀ x z, |K x z| ≤ B)
    (hK1 : ∀ z, ∫ x in torusBox N, K x z = 1) (hum : Measurable u) (hub : ∀ z, |u z| ≤ B') :
    ∫ x in torusBox N, ∫ z in torusBox N, K x z * u z = ∫ z in torusBox N, u z := by
  have := tt_box_finite N
  have hint : Integrable (Function.uncurry fun x z => K x z * u z)
      ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
    refine Integrable.of_bound (C := B * B')
      (hKm.mul (hum.comp measurable_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    change ‖K q.1 q.2 * u q.2‖ ≤ B * B'
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hKb _ _) (hub _) (abs_nonneg _) ((abs_nonneg _).trans (hKb q.1 q.2))
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change ∫ x in torusBox N, K x z * u z = u z
  rw [integral_mul_const, hK1 z, one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Sections of a jointly measurable function, bounded uniformly in `y` for a.e. `ω`, restricted
to a jointly measurable event: each section is integrable, and so is the centre integrand. -/
private theorem tt_sec_int {𝒜 : ℝ × ℝ → Set Ω}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × Ω | p.2 ∈ 𝒜 p.1}) {H : ℝ × ℝ → Ω → ℝ}
    (hHm : Measurable fun p : (ℝ × ℝ) × Ω => H p.1 p.2) {B : ℝ}
    (hHb : ∀ᵐ ω ∂μ, ∀ y, |H y ω| ≤ B) :
    (∀ y, Integrable (fun ω => (𝒜 y).indicator (H y) ω) μ) ∧
      IntegrableOn (fun y => ∫ ω, (𝒜 y).indicator (H y) ω ∂μ) (torusBox N) := by
  set G : (ℝ × ℝ) × Ω → ℝ := {p : (ℝ × ℝ) × Ω | p.2 ∈ 𝒜 p.1}.indicator
    fun p => H p.1 p.2 with hG
  have hGm : Measurable G := hHm.indicator h𝒜
  have hGe : ∀ y ω, (𝒜 y).indicator (H y) ω = G (y, ω) := fun y ω => by
    by_cases h : ω ∈ 𝒜 y
    · rw [Set.indicator_of_mem h, hG, Set.indicator_of_mem
        (show (y, ω) ∈ {p : (ℝ × ℝ) × Ω | p.2 ∈ 𝒜 p.1} from h)]
    · rw [Set.indicator_of_notMem h, hG, Set.indicator_of_notMem
        (show (y, ω) ∉ {p : (ℝ × ℝ) × Ω | p.2 ∈ 𝒜 p.1} from h)]
  have hGb : ∀ᵐ ω ∂μ, ∀ y, ‖G (y, ω)‖ ≤ max B 0 := by
    filter_upwards [hHb] with ω hω y
    rw [← hGe]
    by_cases h : ω ∈ 𝒜 y
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs]; exact (hω y).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _
  have hfun : ∀ y, (fun ω => (𝒜 y).indicator (H y) ω) = fun ω => G (y, ω) := fun y =>
    funext fun ω => hGe y ω
  refine ⟨fun y => ?_, ?_⟩
  · rw [hfun y]
    exact Integrable.of_bound (hGm.comp measurable_prodMk_left).aestronglyMeasurable (max B 0)
      (by filter_upwards [hGb] with ω hω using hω y)
  · have he : (fun y => ∫ ω, (𝒜 y).indicator (H y) ω ∂μ) = fun y => ∫ ω, G (y, ω) ∂μ :=
      funext fun y => by rw [hfun y]
    rw [he]
    have hm : Measurable fun y => ∫ ω, G (y, ω) ∂μ :=
      (hGm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    refine tt_integrableOn_box hm (B := max B 0 * μ.real Set.univ) fun y => ?_
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (by filter_upwards [hGb] with ω hω using hω y)

/-- The centre integral of a nonnegative function below the sum of two others with bounded
jointly measurable sections is at most the sum of their centre integrals. -/
private theorem tt_split {𝒜 : ℝ × ℝ → Set Ω}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × Ω | p.2 ∈ 𝒜 p.1}) {F G₁ G₂ : ℝ × ℝ → Ω → ℝ}
    (hF : ∀ y, ∀ᵐ ω ∂μ, 0 ≤ F y ω ∧ F y ω ≤ G₁ y ω + G₂ y ω)
    (h1m : Measurable fun p : (ℝ × ℝ) × Ω => G₁ p.1 p.2) {B₁ : ℝ}
    (h1b : ∀ᵐ ω ∂μ, ∀ y, |G₁ y ω| ≤ B₁)
    (h2m : Measurable fun p : (ℝ × ℝ) × Ω => G₂ p.1 p.2) {B₂ : ℝ}
    (h2b : ∀ᵐ ω ∂μ, ∀ y, |G₂ y ω| ≤ B₂) :
    ∫ y in torusBox N, ∫ ω, (𝒜 y).indicator (F y) ω ∂μ ≤
      (∫ y in torusBox N, ∫ ω, (𝒜 y).indicator (G₁ y) ω ∂μ) +
        ∫ y in torusBox N, ∫ ω, (𝒜 y).indicator (G₂ y) ω ∂μ := by
  obtain ⟨i1, o1⟩ := tt_sec_int (N := N) h𝒜 h1m h1b
  obtain ⟨i2, o2⟩ := tt_sec_int (N := N) h𝒜 h2m h2b
  rw [← integral_add o1 o2]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => integral_nonneg_of_ae ?_) (o1.add o2)
    (ae_of_all _ fun y => ?_)
  · filter_upwards [hF y] with ω hω
    by_cases h : ω ∈ 𝒜 y
    · rw [Set.indicator_of_mem h]; exact hω.1
    · rw [Set.indicator_of_notMem h]; exact le_rfl
  · change ∫ ω, (𝒜 y).indicator (F y) ω ∂μ ≤
      (∫ ω, (𝒜 y).indicator (G₁ y) ω ∂μ) + ∫ ω, (𝒜 y).indicator (G₂ y) ω ∂μ
    rw [← integral_add (i1 y) (i2 y)]
    refine integral_mono_of_nonneg ?_ ((i1 y).add (i2 y)) ?_
    · filter_upwards [hF y] with ω hω
      by_cases h : ω ∈ 𝒜 y
      · rw [Set.indicator_of_mem h]; exact hω.1
      · rw [Set.indicator_of_notMem h]; exact le_rfl
    · filter_upwards [hF y] with ω hω
      by_cases h : ω ∈ 𝒜 y
      · simp only [Set.indicator_of_mem h]; exact hω.2
      · simp only [Set.indicator_of_notMem h, add_zero, le_refl]

end Integrals

/-- The pair integral `∫_x G_{m,y}(x) k_{R_m}(x; i, j)`, `R_m = 2^m`, of the test `X'_{m,y}` at
the centre `y` (§42.4.2 [step:FV2]). -/
def terminalTerms_big (N : ℕ) [NeZero N] (m : ℕ) (g : ℝ × ℝ → ℝ) (i j : Site N)
    (y : ℝ × ℝ) : ℝ :=
  ∫ x in torusBox N, gKer N m g y x * kSph N (2 ^ m) x i j

/-- The smaller test of the pair `(i, j)` at `b ≤ m` (§42.4.2 [step:FV2]): the pair kernel at
`R_b` averaged with `g * K_{m,b} * P_{b−1}` for `b < m`, and the pair integral at `b = m`. -/
def terminalTerms_small (N : ℕ) [NeZero N] (m b : ℕ) (g : ℝ × ℝ → ℝ) (i j : Site N)
    (y : ℝ × ℝ) : ℝ :=
  if b < m then
    ∫ x in torusBox N, g (y - x) * ∫ w in torusBox N, kerK N b (m - b) x w *
      convPrev N b (fun z => kSph N (2 ^ b) z i j) w
  else terminalTerms_big N m g i j y

section Pairs

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `1 ≤ R_n ≤ N` for `n ≤ m` and `R_m ≤ N`. -/
private theorem tt_R_le {m n : ℕ} (hm : (2 : ℝ) ^ m ≤ N) (hn : n ≤ m) :
    (1 : ℝ) ≤ 2 ^ n ∧ (2 : ℝ) ^ n ≤ N :=
  ⟨one_le_pow₀ (by norm_num), (pow_le_pow_right₀ (by norm_num) hn).trans hm⟩

/-- Convolution with `P_{n−1}` keeps a measurable function with values in `[0, B]`
measurable with values in `[0, B]`. -/
private theorem tt_conv_bd {u : ℝ × ℝ → ℝ} (hum : Measurable u) {B : ℝ}
    (hub : ∀ z, 0 ≤ u z ∧ u z ≤ B) (n : ℕ) :
    Measurable (convPrev N n u) ∧ ∀ x, 0 ≤ convPrev N n u x ∧ convPrev N n u x ≤ B := by
  cases n with
  | zero => exact ⟨hum, hub⟩
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := tt_kerP (N := N) n
    have hB : 0 ≤ B := (hub 0).1.trans (hub 0).2
    have hF : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2 * u q.2 :=
      hkm.mul (hum.comp measurable_snd)
    refine ⟨(hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable, fun x => ⟨?_, ?_⟩⟩
    · exact setIntegral_nonneg (tt_box_meas N) fun z _ => mul_nonneg (hkb x z).1 (hub z).1
    · change ∫ z in torusBox N, kerP N n x z * u z ≤ B
      have hk : Measurable fun z => kerP N n x z := tt_meas_right (f := kerP N n) hkm x
      calc ∫ z in torusBox N, kerP N n x z * u z ≤ ∫ z in torusBox N, kerP N n x z * B := by
            refine setIntegral_mono_on ?_ ?_ (tt_box_meas N) fun z _ =>
              mul_le_mul_of_nonneg_left (hub z).2 (hkb x z).1
            · refine tt_integrableOn_box (hk.mul hum) (B := sphereC N 1 ^ 2 * 4 * B) fun z => ?_
              rw [abs_of_nonneg (mul_nonneg (hkb x z).1 (hub z).1)]
              exact mul_le_mul (hkb x z).2 (hub z).2 (hub z).1
                ((hkb x z).1.trans (hkb x z).2)
            · refine (tt_integrableOn_box hk (B := sphereC N 1 ^ 2 * 4) fun z => ?_).mul_const B
              rw [abs_of_nonneg (hkb x z).1]; exact (hkb x z).2
        _ = B := by rw [integral_mul_const, hk1 x, one_mul]

/-- `∫_w (P_{n−1} * u)(w) = ∫ u` for a bounded measurable `u`. -/
private theorem tt_conv_int {u : ℝ × ℝ → ℝ} (hum : Measurable u) {B : ℝ}
    (hub : ∀ z, |u z| ≤ B) (n : ℕ) :
    ∫ w in torusBox N, convPrev N n u w = ∫ z in torusBox N, u z := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨hkm, hkb, -⟩ := tt_kerP (N := N) n
    change ∫ w in torusBox N, ∫ z in torusBox N, kerP N n w z * u z = _
    exact tt_mass_swap hkm (B := sphereC N 1 ^ 2 * 4)
      (fun x z => by rw [abs_of_nonneg (hkb x z).1]; exact (hkb x z).2)
      (tt_kerP_left n) hum hub

/-- Convolution with `P_{n−1}` is linear on finite combinations of bounded measurable
functions. -/
private theorem tt_conv_lin {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → ℝ × ℝ → ℝ)
    (hum : ∀ p, Measurable (u p)) {B : ℝ} (hub : ∀ p z, |u p z| ≤ B) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n (fun z => ∑ p ∈ s, c p * u p z) x = ∑ p ∈ s, c p * convPrev N n (u p) x := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨hkm, hkb, -⟩ := tt_kerP (N := N) n
    change ∫ z in torusBox N, kerP N n x z * ∑ p ∈ s, c p * u p z =
      ∑ p ∈ s, c p * ∫ z in torusBox N, kerP N n x z * u p z
    refine tt_int_lin s _ c u fun p _ => ?_
    refine tt_integrableOn_box ((tt_meas_right (f := kerP N n) hkm x).mul (hum p))
      (B := sphereC N 1 ^ 2 * 4 * B) fun z => ?_
    rw [abs_mul, abs_of_nonneg (hkb x z).1]
    exact mul_le_mul (hkb x z).2 (hub p z) (abs_nonneg _) ((hkb x z).1.trans (hkb x z).2)

variable {Cd L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
/-- `y ↦ g(y − x)`-averages of bounded measurable functions are integrable on the box. -/
private theorem tt_gint (hg : TorusDensity N Cd L g) {u : ℝ × ℝ → ℝ} (hum : Measurable u)
    {B : ℝ} (hub : ∀ z, |u z| ≤ B) (y : ℝ × ℝ) :
    IntegrableOn (fun x => g (y - x) * u x) (torusBox N) := by
  refine tt_integrableOn_box ((hg.meas.comp (measurable_const.sub measurable_id)).mul hum)
    (B := Cd / L ^ 2 * B) fun x => ?_
  rw [abs_mul]
  exact mul_le_mul (tt_dens_abs hg _) (hub x) (abs_nonneg _) ((abs_nonneg _).trans
    (tt_dens_abs hg (y - x)))

/-- The pair integral `∫_x G_{m,y}(x) k_{R_m}(x; i, j)`: measurable in `y`, with values in
`[0, 64]`, equal to `∫_x g(y − x) (P_{m−1} * k_{R_m})(x)`, and of total mass `∫_x k_{R_m}`. -/
private theorem tt_big (hg : TorusDensity N Cd L g) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (i j : Site N) :
    Measurable (terminalTerms_big N m g i j) ∧
      (∀ y, 0 ≤ terminalTerms_big N m g i j y ∧ terminalTerms_big N m g i j y ≤ 64) ∧
      (∀ y, terminalTerms_big N m g i j y =
        ∫ x in torusBox N, g (y - x) * convPrev N m (fun z => kSph N (2 ^ m) z i j) x) ∧
      ∫ y in torusBox N, terminalTerms_big N m g i j y =
        ∫ x in torusBox N, kSph N (2 ^ m) x i j := by
  have := tt_box_finite N
  obtain ⟨hR1, hRN⟩ := tt_R_le hm le_rfl
  have hkm := tt_kSph_meas (N := N) (by positivity : (0 : ℝ) < 2 ^ m) i j
  have hkb := fun x => tt_kSph_bd hR1 hRN x i j
  have hGm := tt_gKer_meas hg m
  have hGb := fun y => tt_gKer_density hg m y
  have hGI : ∀ y, IntegrableOn (fun x => gKer N m g y x * kSph N (2 ^ m) x i j) (torusBox N) :=
    fun y => tt_integrableOn_box ((tt_meas_right (f := gKer N m g) hGm y).mul hkm)
      (B := Cd / L ^ 2 * 64) fun x => by
        rw [abs_of_nonneg (mul_nonneg ((hGb y).nonneg x) (hkb x).1)]
        exact mul_le_mul ((hGb y).le x) (hkb x).2 (hkb x).1
          (((hGb y).nonneg x).trans ((hGb y).le x))
  refine ⟨?_, fun y => ⟨?_, ?_⟩, fun y => ?_, ?_⟩
  · exact ((hGm.mul (hkm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable
  · exact setIntegral_nonneg (tt_box_meas N) fun x _ =>
      mul_nonneg ((hGb y).nonneg x) (hkb x).1
  · unfold terminalTerms_big
    calc ∫ x in torusBox N, gKer N m g y x * kSph N (2 ^ m) x i j
        ≤ ∫ x in torusBox N, gKer N m g y x * 64 :=
          setIntegral_mono_on (hGI y) ((tt_integrableOn_box (hGb y).meas (B := Cd / L ^ 2)
            fun x => by rw [abs_of_nonneg ((hGb y).nonneg x)]; exact (hGb y).le x).mul_const _)
            (tt_box_meas N) fun x _ => mul_le_mul_of_nonneg_left (hkb x).2 ((hGb y).nonneg x)
      _ = 64 := by rw [integral_mul_const, (hGb y).mass, one_mul]
  · cases m with
    | zero => rfl
    | succ n =>
      obtain ⟨hPm, hPb, -⟩ := tt_kerP (N := N) n
      have hint : Integrable (Function.uncurry fun x z =>
          g (y - x) * (kerP N n x z * kSph N (2 ^ (n + 1)) z i j))
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound (C := Cd / L ^ 2 * (sphereC N 1 ^ 2 * 4 * 64))
          ((hg.meas.comp (measurable_const.sub measurable_fst)).mul
            (hPm.mul (hkm.comp measurable_snd))).aestronglyMeasurable
          (ae_of_all _ fun q => ?_)
        change ‖g (y - q.1) * (kerP N n q.1 q.2 * kSph N (2 ^ (n + 1)) q.2 i j)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg.nonneg _)
          (mul_nonneg (hPb q.1 q.2).1 (hkb q.2).1))]
        exact mul_le_mul (hg.le _) (mul_le_mul (hPb q.1 q.2).2 (hkb q.2).2 (hkb q.2).1
          (by positivity)) (mul_nonneg (hPb q.1 q.2).1 (hkb q.2).1)
          ((hg.nonneg (y - q.1)).trans (hg.le (y - q.1)))
      change ∫ x in torusBox N, gKer N (n + 1) g y x * kSph N (2 ^ (n + 1)) x i j =
        ∫ x in torusBox N, g (y - x) *
          ∫ z in torusBox N, kerP N n x z * kSph N (2 ^ (n + 1)) z i j
      have e1 : (fun x => g (y - x) *
          ∫ z in torusBox N, kerP N n x z * kSph N (2 ^ (n + 1)) z i j) =
          fun x => ∫ z in torusBox N, g (y - x) * (kerP N n x z * kSph N (2 ^ (n + 1)) z i j) :=
        funext fun x => (integral_const_mul _ _).symm
      rw [e1, integral_integral_swap hint]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change gKer N (n + 1) g y z * kSph N (2 ^ (n + 1)) z i j =
        ∫ x in torusBox N, g (y - x) * (kerP N n x z * kSph N (2 ^ (n + 1)) z i j)
      rw [show gKer N (n + 1) g y z = ∫ x in torusBox N, g (y - x) * kerP N n x z from rfl,
        ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
  · unfold terminalTerms_big
    exact tt_mass_swap hGm (B := Cd / L ^ 2)
      (fun y x => by rw [abs_of_nonneg ((hGb y).nonneg x)]; exact (hGb y).le x)
      (tt_gKer_marg hg m) hkm (B' := 64)
      (fun x => by rw [abs_of_nonneg (hkb x).1]; exact (hkb x).2)

/-- The averaged smaller pair kernel `H(x) = (K_{m,b} * P_{b−1} * k_{R_b})(x; i, j)` for
`b < m`: measurable, `0 ≤ H ≤ P_{m−1} * k_{R_m}` by (42.10) [eq:LL4], of mass `∫ k_{R_b}`. -/
private theorem tt_H {m b : ℕ} (hm : (2 : ℝ) ^ m ≤ N) (hbm : b < m) (i j : Site N) :
    Measurable (fun x => ∫ w in torusBox N, kerK N b (m - b) x w *
        convPrev N b (fun z => kSph N (2 ^ b) z i j) w) ∧
      (∀ x, 0 ≤ ∫ w in torusBox N, kerK N b (m - b) x w *
          convPrev N b (fun z => kSph N (2 ^ b) z i j) w ∧
        ∫ w in torusBox N, kerK N b (m - b) x w *
          convPrev N b (fun z => kSph N (2 ^ b) z i j) w ≤
          convPrev N m (fun z => kSph N (2 ^ m) z i j) x) ∧
      ∫ x in torusBox N, (∫ w in torusBox N, kerK N b (m - b) x w *
          convPrev N b (fun z => kSph N (2 ^ b) z i j) w) =
        ∫ z in torusBox N, kSph N (2 ^ b) z i j := by
  obtain ⟨hR1, hRN⟩ := tt_R_le hm hbm.le
  have hkm := tt_kSph_meas (N := N) (by positivity : (0 : ℝ) < 2 ^ b) i j
  have hkb := fun x => tt_kSph_bd hR1 hRN x i j
  obtain ⟨hCm, hCb⟩ := tt_conv_bd (N := N) hkm hkb b
  obtain ⟨hKm, hKb, hK1⟩ := tt_kerK (N := N) b (m - b - 1)
  have e : m - b - 1 + 1 = m - b := by omega
  rw [e] at hKm hKb hK1
  refine ⟨?_, fun x => ⟨?_, ?_⟩, ?_⟩
  · exact ((hKm.mul (hCm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable
  · exact setIntegral_nonneg (tt_box_meas N) fun w _ => mul_nonneg (hKb x w).1 (hCb w).1
  · exact (pairwise_order i j).2 b m hbm x
  · rw [tt_mass_swap hKm (B := sphereC N (2 ^ (b + 1)) ^ 2 * (4 / (2 ^ (b + 1)) ^ 2))
      (fun x z => by rw [abs_of_nonneg (hKb x z).1]; exact (hKb x z).2) hK1 hCm (B' := 64)
      (fun z => by rw [abs_of_nonneg (hCb z).1]; exact (hCb z).2)]
    exact tt_conv_int hkm (B := 64) (fun z => by rw [abs_of_nonneg (hkb z).1]; exact (hkb z).2) b

/-- The smaller test of the pair at `b ≤ m`: measurable, between `0` and the pair integral,
of total mass `∫_x k_{R_b}(x; i, j)`. -/
private theorem tt_small (hg : TorusDensity N Cd L g) {m b : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (hbm : b ≤ m) (i j : Site N) :
    Measurable (terminalTerms_small N m b g i j) ∧
      (∀ y, 0 ≤ terminalTerms_small N m b g i j y ∧
        terminalTerms_small N m b g i j y ≤ terminalTerms_big N m g i j y) ∧
      ∫ y in torusBox N, terminalTerms_small N m b g i j y =
        ∫ x in torusBox N, kSph N (2 ^ b) x i j := by
  obtain ⟨hBm, hBb, hBe, hBi⟩ := tt_big hg hm i j
  rcases lt_or_eq_of_le hbm with hlt | heq
  · obtain ⟨hHm, hHb, hHi⟩ := tt_H hm hlt i j
    obtain ⟨hR1, hRN⟩ := tt_R_le hm le_rfl
    have hkm := tt_kSph_meas (N := N) (by positivity : (0 : ℝ) < 2 ^ m) i j
    have hkb := fun x => tt_kSph_bd hR1 hRN x i j
    obtain ⟨hCm, hCb⟩ := tt_conv_bd (N := N) hkm hkb m
    have hHab : ∀ x, |∫ w in torusBox N, kerK N b (m - b) x w *
        convPrev N b (fun z => kSph N (2 ^ b) z i j) w| ≤ 64 := fun x => by
      rw [abs_of_nonneg (hHb x).1]; exact (hHb x).2.trans (hCb x).2
    have hs : ∀ y, terminalTerms_small N m b g i j y = ∫ x in torusBox N, g (y - x) *
        ∫ w in torusBox N, kerK N b (m - b) x w *
          convPrev N b (fun z => kSph N (2 ^ b) z i j) w := fun y => by
      rw [terminalTerms_small, ite_eq_left hlt]
    refine ⟨?_, fun y => ⟨?_, ?_⟩, ?_⟩
    · rw [funext hs]
      exact (((hg.meas.comp (measurable_fst.sub measurable_snd)).mul
        (hHm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (torusBox N))).measurable
    · rw [hs]
      exact setIntegral_nonneg (tt_box_meas N) fun x _ => mul_nonneg (hg.nonneg _) (hHb x).1
    · rw [hs, hBe]
      exact setIntegral_mono_on (tt_gint hg hHm hHab y)
        (tt_gint hg hCm (B := 64) (fun x => by rw [abs_of_nonneg (hCb x).1]; exact (hCb x).2) y)
        (tt_box_meas N) fun x _ => mul_le_mul_of_nonneg_left (hHb x).2 (hg.nonneg _)
    · simp only [hs]
      rw [tt_mass_swap (K := fun y x => g (y - x))
        (hg.meas.comp (measurable_fst.sub measurable_snd)) (B := Cd / L ^ 2)
        (fun y x => tt_dens_abs hg (y - x)) (tt_dens_shift hg) hHm hHab]
      exact hHi
  · subst heq
    have hs : ∀ y, terminalTerms_small N b b g i j y = terminalTerms_big N b g i j y :=
      fun y => by rw [terminalTerms_small, ite_eq_right (lt_irrefl b)]
    refine ⟨?_, fun y => ⟨?_, ?_⟩, ?_⟩
    · rw [funext hs]; exact hBm
    · rw [hs]; exact (hBb y).1
    · rw [hs]
    · simp only [hs]; exact hBi

/-- The row energy sum at the sphere test as a sum of pair kernels:
`Σ_i d_i(f_{R,y}) = Σ_{(i,j)} W_ij k_R(y; i, j)` for `1 ≤ R ≤ N`. -/
private theorem tt_rowEn_pairs {R : ℝ} (hR1 : 1 ≤ R) (hRN : R ≤ N)
    (W : Site N → Site N → ℝ) (y : ℝ × ℝ) :
    ∑ i, rowEn W (sphereTest N R y) i = ∑ p : Site N × Site N, W p.1 p.2 * kSph N R y p.1 p.2 := by
  rw [Fintype.sum_prod_type' (fun i j : Site N => W i j * kSph N R y i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowEn]
  refine Finset.sum_congr rfl fun j _ => ?_
  change W i j * ‖sphereTest N R y i - sphereTest N R y j‖ ^ 2 = W i j * kSph N R y i j
  rw [tt_kSph_eq hR1 hRN]

/-- `Q_n = Σ_{(i,j)} W_ij (P_{n−1} * k_{R_n})(·; i, j)` for `R_n ≤ N`. -/
private theorem tt_testQ {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) (W : Site N → Site N → ℝ)
    (x : ℝ × ℝ) :
    testQ W n x = ∑ p : Site N × Site N,
      W p.1 p.2 * convPrev N n (fun z => kSph N (2 ^ n) z p.1 p.2) x := by
  obtain ⟨hR1, hRN⟩ := tt_R_le hn le_rfl
  have hR0 : (0 : ℝ) < 2 ^ n := by positivity
  have hmeas : ∀ p : Site N × Site N, Measurable fun z => kSph N (2 ^ n) z p.1 p.2 :=
    fun p => tt_kSph_meas hR0 p.1 p.2
  have hbd : ∀ (p : Site N × Site N) z, |kSph N (2 ^ n) z p.1 p.2| ≤ 64 := fun p z => by
    rw [abs_of_nonneg (tt_kSph_bd hR1 hRN z p.1 p.2).1]
    exact (tt_kSph_bd hR1 hRN z p.1 p.2).2
  have h := tt_conv_lin (N := N) Finset.univ (fun p : Site N × Site N => W p.1 p.2)
    (fun p z => kSph N (2 ^ n) z p.1 p.2) hmeas hbd n x
  have e : (fun y => ∑ i, rowEn W (sphereTest N (2 ^ n) y) i) =
      fun z => ∑ p ∈ (Finset.univ : Finset (Site N × Site N)),
        W p.1 p.2 * kSph N (2 ^ n) z p.1 p.2 :=
    funext fun y => tt_rowEn_pairs hR1 hRN W y
  rw [testQ, e]
  exact h

/-- `g * B_{m,b}(y) = Σ_{(i,j)} W_ij (big_ij(y) − small_ij(y))` for `b ≤ m`, `R_m ≤ N`. -/
private theorem tt_gB (hg : TorusDensity N Cd L g) {m b : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (hbm : b ≤ m) (W : Site N → Site N → ℝ) (y : ℝ × ℝ) :
    ∫ x in torusBox N, g (y - x) * testB W m b x = ∑ p : Site N × Site N,
      W p.1 p.2 * (terminalTerms_big N m g p.1 p.2 y - terminalTerms_small N m b g p.1 p.2 y) := by
  rcases lt_or_eq_of_le hbm with hlt | heq
  · obtain ⟨hR1, hRN⟩ := tt_R_le hm le_rfl
    obtain ⟨hb1, hbN⟩ := tt_R_le hm hbm
    have hkmm := fun p : Site N × Site N =>
      tt_kSph_meas (N := N) (by positivity : (0 : ℝ) < 2 ^ m) p.1 p.2
    have hkbm := fun (p : Site N × Site N) x => tt_kSph_bd hR1 hRN x p.1 p.2
    have hkmb := fun p : Site N × Site N =>
      tt_kSph_meas (N := N) (by positivity : (0 : ℝ) < 2 ^ b) p.1 p.2
    have hkbb := fun (p : Site N × Site N) x => tt_kSph_bd hb1 hbN x p.1 p.2
    have hCm := fun p => tt_conv_bd (N := N) (hkmm p) (hkbm p) m
    have hCb := fun p => tt_conv_bd (N := N) (hkmb p) (hkbb p) b
    have hH := fun p : Site N × Site N => tt_H hm hlt p.1 p.2
    obtain ⟨hKm, hKb, -⟩ := tt_kerK (N := N) b (m - b - 1)
    have e : m - b - 1 + 1 = m - b := by omega
    rw [e] at hKm hKb
    -- `B_{m,b}` as a sum over pairs
    have hB : ∀ x, testB W m b x = ∑ p : Site N × Site N, W p.1 p.2 *
        (convPrev N m (fun z => kSph N (2 ^ m) z p.1 p.2) x -
          ∫ w in torusBox N, kerK N b (m - b) x w *
            convPrev N b (fun z => kSph N (2 ^ b) z p.1 p.2) w) := fun x => by
      rw [testB, ite_eq_right (not_le.2 hlt), tt_testQ hm]
      have hQb : ∀ w, testQ W b w = ∑ p : Site N × Site N,
          W p.1 p.2 * convPrev N b (fun z => kSph N (2 ^ b) z p.1 p.2) w := tt_testQ hbN W
      simp only [hQb]
      have hlin := tt_int_lin (N := N) Finset.univ (kerK N b (m - b) x)
        (fun p : Site N × Site N => W p.1 p.2)
        (fun p w => convPrev N b (fun z => kSph N (2 ^ b) z p.1 p.2) w) fun p _ => ?_
      · rw [hlin, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      · refine tt_integrableOn_box ((tt_meas_right (f := kerK N b (m - b)) hKm x).mul (hCb p).1)
          (B := sphereC N (2 ^ (b + 1)) ^ 2 * (4 / (2 ^ (b + 1)) ^ 2) * 64) fun w => ?_
        rw [abs_of_nonneg (mul_nonneg (hKb x w).1 ((hCb p).2 w).1)]
        exact mul_le_mul (hKb x w).2 ((hCb p).2 w).2 ((hCb p).2 w).1
          ((hKb x w).1.trans (hKb x w).2)
    simp only [hB]
    have hdiff : ∀ p : Site N × Site N, Measurable fun x =>
        convPrev N m (fun z => kSph N (2 ^ m) z p.1 p.2) x -
          ∫ w in torusBox N, kerK N b (m - b) x w *
            convPrev N b (fun z => kSph N (2 ^ b) z p.1 p.2) w := fun p =>
      (hCm p).1.sub (hH p).1
    have hdb : ∀ (p : Site N × Site N) x, |convPrev N m (fun z => kSph N (2 ^ m) z p.1 p.2) x -
        ∫ w in torusBox N, kerK N b (m - b) x w *
          convPrev N b (fun z => kSph N (2 ^ b) z p.1 p.2) w| ≤ 64 := fun p x => by
      have h1 := ((hCm p).2 x)
      have h2 := ((hH p).2.1 x)
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [tt_int_lin Finset.univ (fun x => g (y - x)) (fun p => W p.1 p.2) _
      fun p _ => tt_gint hg (hdiff p) (hdb p) y]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    have hCa : ∀ x, |convPrev N m (fun z => kSph N (2 ^ m) z p.1 p.2) x| ≤ 64 := fun x => by
      rw [abs_of_nonneg ((hCm p).2 x).1]; exact ((hCm p).2 x).2
    have hHa : ∀ x, |∫ w in torusBox N, kerK N b (m - b) x w *
        convPrev N b (fun z => kSph N (2 ^ b) z p.1 p.2) w| ≤ 64 := fun x => by
      rw [abs_of_nonneg ((hH p).2.1 x).1]
      exact ((hH p).2.1 x).2.trans ((hCm p).2 x).2
    simp only [mul_sub]
    rw [integral_sub (tt_gint hg (hCm p).1 hCa y) (tt_gint hg (hH p).1 hHa y),
      (tt_big hg hm p.1 p.2).2.2.1 y, terminalTerms_small, ite_eq_left hlt]
  · subst heq
    have h0 : ∀ x, testB W b b x = 0 := fun x => by rw [testB, ite_eq_left le_rfl]
    simp only [h0, mul_zero, integral_zero]
    refine (Finset.sum_eq_zero fun p _ => ?_).symm
    rw [terminalTerms_small, ite_eq_right (lt_irrefl b), sub_self, mul_zero]

end Pairs

section CopyBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

/-- `d̂_a = p_i d_i` at an open copy `a = (i, k)` for vector data constant on copies. -/
private theorem tt_copy_rowE {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp} (ha : (i, k) ∉ A) {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (X : ι → EuclideanSpace ℝ (Fin 5)) :
    cRowE (copyMatrix τ A S) (fun a => X a.1) (i, some k) =
      copyP τ A i * rowEn (scatW S) X i := by
  rw [tt_cRowE_eq (copyMatrix_mem_unitaryGroup hτ0 hτ1 hncp A hS)]
  have h := fun l : Fin 5 => copy_rowEnergy hτ0 hτ1 hncp ha S (fun j => X j l)
  simp only [rowEn, scatW, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

omit [Fintype ι] in
/-- `n_i p_i ≤ 1`. -/
private theorem tt_omega_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : (openCount A i : ℝ) * copyP τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hn : (0 : ℝ) ≤ openCount A i := Nat.cast_nonneg _
  have ht : 0 < copyT τ A i := by unfold copyT; positivity
  unfold copyP
  rw [mul_div_assoc', div_le_one ht]
  unfold copyT
  nlinarith

/-- The copy sum `Σ_{a ∈ 𝒜} θ_{a.1} d̂_a` over the active copies is at most `Σ_i θ_i d_i`. -/
private theorem tt_copy_sum {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp)
    (Mk : Finset ι) (A : Finset (ι × Fin ncp)) {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (X : ι → EuclideanSpace ℝ (Fin 5)) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) :
    ∑ a ∈ activeCopies Mk A, θ a.1 * cRowE (copyMatrix τ A S) (fun a => X a.1) a ≤
      ∑ i, θ i * rowEn (scatW S) X i := by
  have hd : ∀ i, 0 ≤ rowEn (scatW S) X i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp : ∀ i, 0 ≤ copyP τ A i := fun i => by
    unfold copyP copyT copyBeta
    have : (0 : ℝ) ≤ (1 - τ) / ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    positivity
  set h : ι → ℝ := fun i => θ i * (copyP τ A i * rowEn (scatW S) X i) with hh
  have hh0 : ∀ i, 0 ≤ h i := fun i => mul_nonneg (hθ i) (mul_nonneg (hp i) (hd i))
  set T := (Finset.univ.filter fun q : ι × Fin ncp => q ∉ A) with hT
  have hsub : activeCopies Mk A ⊆ T.image fun q => (q.1, some q.2) := by
    intro a ha
    obtain ⟨-, k, hk, hkA⟩ := (Finset.mem_filter.1 ha).2
    refine Finset.mem_image.2 ⟨(a.1, k), Finset.mem_filter.2 ⟨Finset.mem_univ _, hkA⟩, ?_⟩
    rw [← hk]
  have hinj : Set.InjOn (fun q : ι × Fin ncp => ((q.1, some q.2) : CopyIdx ι ncp)) T := by
    intro q _ q' _ hq
    simp only [Prod.mk.injEq, Option.some.injEq] at hq
    exact Prod.ext hq.1 hq.2
  calc ∑ a ∈ activeCopies Mk A, θ a.1 * cRowE (copyMatrix τ A S) (fun a => X a.1) a
      = ∑ a ∈ activeCopies Mk A, h a.1 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨-, k, hk, hkA⟩ := (Finset.mem_filter.1 ha).2
        have : a = (a.1, some k) := Prod.ext rfl hk
        rw [this, tt_copy_rowE hτ0 hτ1 hncp hkA hS]
    _ ≤ ∑ a ∈ T.image (fun q => ((q.1, some q.2) : CopyIdx ι ncp)), h a.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hh0 a.1
    _ = ∑ q ∈ T, h q.1 := Finset.sum_image hinj
    _ = ∑ i, (openCount A i : ℝ) * h i := by
        rw [hT, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        change ∑ _a ∈ _, h i = _
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
    _ ≤ ∑ i, θ i * rowEn (scatW S) X i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := tt_omega_le hτ0 hτ1 A i
        have h2 : 0 ≤ θ i * rowEn (scatW S) X i := mul_nonneg (hθ i) (hd i)
        calc (openCount A i : ℝ) * h i = ((openCount A i : ℝ) * copyP τ A i) *
              (θ i * rowEn (scatW S) X i) := by rw [hh]; ring
          _ ≤ 1 * (θ i * rowEn (scatW S) X i) := mul_le_mul_of_nonneg_right h1 h2
          _ = θ i * rowEn (scatW S) X i := one_mul _

/-- `0 ≤ V₀(θ), V₁^∧(θ) ≤ Σ_i θ_i d_i` at the copies, by row summation and (41.16) [eq:SB11],
for scores `θ ∈ [0, 1]` constant on copies. -/
private theorem tt_copy_bound {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp)
    (Mk : Finset ι) (A : Finset (ι × Fin ncp)) {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (X : ι → EuclideanSpace ℝ (Fin 5)) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    (0 ≤ scoreV0 (activeCopies Mk A) (copyMatrix τ A S) (fun a => X a.1) (fun a => θ a.1) ∧
      scoreV0 (activeCopies Mk A) (copyMatrix τ A S) (fun a => X a.1) (fun a => θ a.1) ≤
        ∑ i, θ i * rowEn (scatW S) X i) ∧
    (0 ≤ scoreV1and (activeCopies Mk A) (copyMatrix τ A S) (fun a => X a.1) (fun a => θ a.1) ∧
      scoreV1and (activeCopies Mk A) (copyMatrix τ A S) (fun a => X a.1) (fun a => θ a.1) ≤
        ∑ i, θ i * rowEn (scatW S) X i) := by
  have hU := copyMatrix_mem_unitaryGroup hτ0 hτ1 hncp A hS
  set Sh := copyMatrix τ A S
  set Xh : CopyIdx ι ncp → EuclideanSpace ℝ (Fin 5) := fun a => X a.1
  have hsum := tt_copy_sum hτ0 hτ1 hncp Mk A hS X (fun i => (hθ i).1)
  have hdn : ∀ a, 0 ≤ cRowE Sh Xh a := tt_cRowE_nonneg Sh Xh
  have hY : ∀ a c, 0 ≤ vecYsq Sh Xh a c := fun a c => by unfold vecYsq; positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun a _ =>
      div_nonneg (mul_nonneg (hθ a.1).1 (sq_nonneg _)) (tt_cAp_nonneg hU a)
  · refine le_trans (Finset.sum_le_sum fun a _ => ?_) hsum
    rcases (tt_cAp_nonneg hU a).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; exact mul_nonneg (hθ a.1).1 (hdn a)
    · rw [div_le_iff₀ hpos, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hθ a.1).1
      rw [mul_comm]
      exact tt_vecD_sq_le hU Xh a
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hθ a.1).1 (hθ c.1).1) (tt_cH_mem hU a c).1) (hY a c)
  · refine le_trans (Finset.sum_le_sum fun a _ => ?_) hsum
    calc ∑ c ∈ (activeCopies Mk A).erase a, θ a.1 * θ c.1 * cH Sh a c * vecYsq Sh Xh a c
        ≤ ∑ c ∈ (activeCopies Mk A).erase a, θ a.1 * vecYsq Sh Xh a c := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h1 : θ c.1 * cH Sh a c ≤ 1 :=
            (mul_le_mul (hθ c.1).2 (tt_cH_mem hU a c).2 (tt_cH_mem hU a c).1
              zero_le_one).trans_eq (one_mul 1)
          have h2 : 0 ≤ θ a.1 * vecYsq Sh Xh a c := mul_nonneg (hθ a.1).1 (hY a c)
          calc θ a.1 * θ c.1 * cH Sh a c * vecYsq Sh Xh a c =
              (θ c.1 * cH Sh a c) * (θ a.1 * vecYsq Sh Xh a c) := by ring
            _ ≤ 1 * (θ a.1 * vecYsq Sh Xh a c) := mul_le_mul_of_nonneg_right h1 h2
            _ = θ a.1 * vecYsq Sh Xh a c := one_mul _
      _ ≤ ∑ c, θ a.1 * vecYsq Sh Xh a c :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ =>
            mul_nonneg (hθ a.1).1 (hY a c)
      _ = θ a.1 * cRowE Sh Xh a := by rw [cRowE, Finset.mul_sum]

end CopyBound

section Pointwise

variable {N : ℕ} [NeZero N] {Cd L : ℝ} {g : ℝ × ℝ → ℝ}

/-- `Σ_i θ_i d_i(f_{R,x}) = Σ_{(i,j)} θ_i W_ij k_R(x; i, j)` for `1 ≤ R ≤ N`. -/
private theorem tt_rowEn_pairs' {R : ℝ} (hR1 : 1 ≤ R) (hRN : R ≤ N)
    (W : Site N → Site N → ℝ) (θ : Site N → ℝ) (x : ℝ × ℝ) :
    ∑ i, θ i * rowEn W (sphereTest N R x) i =
      ∑ p : Site N × Site N, θ p.1 * W p.1 p.2 * kSph N R x p.1 p.2 := by
  rw [Fintype.sum_prod_type' (fun i j : Site N => θ i * W i j * kSph N R x i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowEn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tt_kSph_eq hR1 hRN]
  ring

/-- The pointwise terminal bound at one centre `y`: for weights `0 ≤ W ≤ 4`, scores
`θ ∈ [0, 1]` and a functional `0 ≤ Φ ≤ Σ_i θ_i d_i`,
`0 ≤ ∫_x G_{m,y}(x) Φ(f_{R_m,x}) ≤ g * B_{m,b}(y) + Σ_{(i,j)} θ_i W_ij small_ij(y)`. -/
private theorem tt_pointwise (hg : TorusDensity N Cd L g) {m b : ℕ} (hm : (2 : ℝ) ^ m ≤ N)
    (hbm : b ≤ m) {W : Site N → Site N → ℝ} (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 4)
    {θ : Site N → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΦ : ∀ X, 0 ≤ Φ X ∧ Φ X ≤ ∑ i, θ i * rowEn W X i) (y : ℝ × ℝ) :
    0 ≤ testAt N m g y Φ ∧ testAt N m g y Φ ≤
      (∫ x in torusBox N, g (y - x) * testB W m b x) + ∑ p : Site N × Site N,
        θ p.1 * W p.1 p.2 * terminalTerms_small N m b g p.1 p.2 y := by
  obtain ⟨hR1, hRN⟩ := tt_R_le hm le_rfl
  have hGm := tt_gKer_meas hg m
  have hGb := tt_gKer_density hg m y
  have hkm := fun p : Site N × Site N =>
    tt_kSph_meas (N := N) (by positivity : (0 : ℝ) < 2 ^ m) p.1 p.2
  have hkb := fun (p : Site N × Site N) x => tt_kSph_bd hR1 hRN x p.1 p.2
  have hGI : ∀ p : Site N × Site N,
      IntegrableOn (fun x => gKer N m g y x * kSph N (2 ^ m) x p.1 p.2) (torusBox N) :=
    fun p => tt_integrableOn_box ((tt_meas_right (f := gKer N m g) hGm y).mul (hkm p))
      (B := Cd / L ^ 2 * 64) fun x => by
        rw [abs_of_nonneg (mul_nonneg (hGb.nonneg x) (hkb p x).1)]
        exact mul_le_mul (hGb.le x) (hkb p x).2 (hkb p x).1 (hGb.nonneg x |>.trans (hGb.le x))
  have hRHS : (fun x => gKer N m g y x * ∑ i, θ i * rowEn W (sphereTest N (2 ^ m) x) i) =
      fun x => gKer N m g y x * ∑ p ∈ (Finset.univ : Finset (Site N × Site N)),
        (θ p.1 * W p.1 p.2) * kSph N (2 ^ m) x p.1 p.2 :=
    funext fun x => by rw [tt_rowEn_pairs' hR1 hRN W θ x]
  have hInt : IntegrableOn (fun x => gKer N m g y x *
      ∑ i, θ i * rowEn W (sphereTest N (2 ^ m) x) i) (torusBox N) := by
    rw [hRHS]
    have e : (fun x => gKer N m g y x * ∑ p ∈ (Finset.univ : Finset (Site N × Site N)),
        (θ p.1 * W p.1 p.2) * kSph N (2 ^ m) x p.1 p.2) = fun x =>
        ∑ p ∈ (Finset.univ : Finset (Site N × Site N)),
          (θ p.1 * W p.1 p.2) * (gKer N m g y x * kSph N (2 ^ m) x p.1 p.2) :=
      funext fun x => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    exact integrable_finsetSum _ fun p _ => (hGI p).const_mul _
  refine ⟨setIntegral_nonneg (tt_box_meas N) fun x _ =>
    mul_nonneg (hGb.nonneg x) (hΦ _).1, ?_⟩
  calc testAt N m g y Φ
      ≤ ∫ x in torusBox N, gKer N m g y x * ∑ i, θ i * rowEn W (sphereTest N (2 ^ m) x) i := by
        unfold testAt
        refine integral_mono_of_nonneg (ae_of_all _ fun x =>
          mul_nonneg (hGb.nonneg x) (hΦ _).1) hInt (ae_of_all _ fun x => ?_)
        exact mul_le_mul_of_nonneg_left (hΦ _).2 (hGb.nonneg x)
    _ = ∑ p : Site N × Site N, θ p.1 * W p.1 p.2 * terminalTerms_big N m g p.1 p.2 y := by
        rw [hRHS, tt_int_lin _ _ _ _ fun p _ => hGI p]
        rfl
    _ ≤ (∫ x in torusBox N, g (y - x) * testB W m b x) + ∑ p : Site N × Site N,
          θ p.1 * W p.1 p.2 * terminalTerms_small N m b g p.1 p.2 y := by
        rw [tt_gB hg hm hbm W y, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        have hs := (tt_small hg hm hbm p.1 p.2).2.1 y
        have hd : 0 ≤ W p.1 p.2 * (terminalTerms_big N m g p.1 p.2 y -
            terminalTerms_small N m b g p.1 p.2 y) :=
          mul_nonneg (hW p.1 p.2).1 (sub_nonneg.2 hs.2)
        have h1 : θ p.1 * (W p.1 p.2 * (terminalTerms_big N m g p.1 p.2 y -
            terminalTerms_small N m b g p.1 p.2 y)) ≤
            W p.1 p.2 * (terminalTerms_big N m g p.1 p.2 y -
              terminalTerms_small N m b g p.1 p.2 y) :=
          mul_le_of_le_one_left hd (hθ p.1).2
        nlinarith

end Pointwise

section Separable

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {ι : Type*} [Fintype ι]

omit [IsFiniteMeasure μ] in
/-- A finite sum `Σ_p a_p(ω) u_p(y)` of products of bounded measurable factors is jointly
measurable and bounded for a.e. `ω` uniformly in `y`. -/
private theorem tt_sep {a : ι → Ω → ℝ} (ham : ∀ p, Measurable (a p)) {Ba : ℝ}
    (hab : ∀ᵐ ω ∂μ, ∀ p, |a p ω| ≤ Ba) {u : ι → ℝ × ℝ → ℝ} (hum : ∀ p, Measurable (u p))
    {Bu : ℝ} (hub : ∀ p y, |u p y| ≤ Bu) :
    Measurable (fun q : (ℝ × ℝ) × Ω => ∑ p, a p q.2 * u p q.1) ∧
      ∀ᵐ ω ∂μ, ∀ y, |∑ p, a p ω * u p y| ≤ Fintype.card ι * (Ba * Bu) := by
  refine ⟨Finset.measurable_sum _ fun p _ =>
    ((ham p).comp measurable_snd).mul ((hum p).comp measurable_fst), ?_⟩
  filter_upwards [hab] with ω hω y
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : (Fintype.card ι : ℝ) * (Ba * Bu) = ∑ _p : ι, Ba * Bu := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hc]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [abs_mul]
  exact mul_le_mul (hω p) (hub p y) (abs_nonneg _) ((abs_nonneg _).trans (hω p))

/-- Dropping the event and integrating over the centres: for nonnegative factors with
`∫_box u_p ≤ K`, `∫_y E[1_{𝒜_y} Σ_p a_p u_p(y)] ≤ K E[Σ_p a_p]`. -/
private theorem tt_drop {𝒜 : ℝ × ℝ → Set Ω}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × Ω | p.2 ∈ 𝒜 p.1}) {a : ι → Ω → ℝ}
    (ham : ∀ p, Measurable (a p)) {Ba : ℝ} (hab : ∀ᵐ ω ∂μ, ∀ p, 0 ≤ a p ω ∧ a p ω ≤ Ba)
    {u : ι → ℝ × ℝ → ℝ} (hum : ∀ p, Measurable (u p)) {Bu : ℝ}
    (hub : ∀ p y, 0 ≤ u p y ∧ u p y ≤ Bu) {K : ℝ} (hK : ∀ p, ∫ y in torusBox N, u p y ≤ K) :
    ∫ y in torusBox N, ∫ ω, (𝒜 y).indicator (fun ω => ∑ p, a p ω * u p y) ω ∂μ ≤
      K * ∫ ω, ∑ p, a p ω ∂μ := by
  have hab' : ∀ᵐ ω ∂μ, ∀ p, |a p ω| ≤ Ba := by
    filter_upwards [hab] with ω hω p
    rw [abs_of_nonneg (hω p).1]; exact (hω p).2
  have hub' : ∀ p y, |u p y| ≤ Bu := fun p y => by
    rw [abs_of_nonneg (hub p y).1]; exact (hub p y).2
  obtain ⟨hGm, hGb⟩ := tt_sep ham hab' hum hub'
  obtain ⟨hi𝒜, ho𝒜⟩ := tt_sec_int (N := N) (H := fun y ω => ∑ p, a p ω * u p y) h𝒜 hGm hGb
  have haI : ∀ p, Integrable (a p) μ := fun p =>
    Integrable.of_bound (ham p).aestronglyMeasurable Ba
      (by filter_upwards [hab'] with ω hω using (Real.norm_eq_abs _).trans_le (hω p))
  have hGI : ∀ y, Integrable (fun ω => ∑ p, a p ω * u p y) μ := fun y =>
    integrable_finsetSum _ fun p _ => (haI p).mul_const _
  have hGint : ∀ y, ∫ ω, ∑ p, a p ω * u p y ∂μ = ∑ p, (∫ ω, a p ω ∂μ) * u p y := fun y => by
    rw [integral_finsetSum _ fun p _ => (haI p).mul_const _]
    exact Finset.sum_congr rfl fun p _ => integral_mul_const _ _
  have hc0 : ∀ p, 0 ≤ ∫ ω, a p ω ∂μ := fun p =>
    integral_nonneg_of_ae (by filter_upwards [hab] with ω hω using (hω p).1)
  have huI : ∀ p, IntegrableOn (u p) (torusBox N) := fun p =>
    tt_integrableOn_box (hum p) (hub' p)
  have hsumI : IntegrableOn (fun y => ∑ p, (∫ ω, a p ω ∂μ) * u p y) (torusBox N) :=
    integrable_finsetSum _ fun p _ => (huI p).const_mul _
  calc ∫ y in torusBox N, ∫ ω, (𝒜 y).indicator (fun ω => ∑ p, a p ω * u p y) ω ∂μ
      ≤ ∫ y in torusBox N, ∑ p, (∫ ω, a p ω ∂μ) * u p y := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => integral_nonneg_of_ae ?_) hsumI
          (ae_of_all _ fun y => ?_)
        · filter_upwards [hab] with ω hω
          by_cases h : ω ∈ 𝒜 y
          · rw [Set.indicator_of_mem h]
            exact Finset.sum_nonneg fun p _ => mul_nonneg (hω p).1 (hub p y).1
          · rw [Set.indicator_of_notMem h]; exact le_rfl
        · change ∫ ω, (𝒜 y).indicator (fun ω => ∑ p, a p ω * u p y) ω ∂μ ≤
            ∑ p, (∫ ω, a p ω ∂μ) * u p y
          rw [← hGint y]
          refine integral_mono_of_nonneg ?_ (hGI y) ?_
          · filter_upwards [hab] with ω hω
            by_cases h : ω ∈ 𝒜 y
            · rw [Set.indicator_of_mem h]
              exact Finset.sum_nonneg fun p _ => mul_nonneg (hω p).1 (hub p y).1
            · rw [Set.indicator_of_notMem h]; exact le_rfl
          · filter_upwards [hab] with ω hω
            by_cases h : ω ∈ 𝒜 y
            · rw [Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem h]
              exact Finset.sum_nonneg fun p _ => mul_nonneg (hω p).1 (hub p y).1
    _ = ∑ p, (∫ ω, a p ω ∂μ) * ∫ y in torusBox N, u p y := by
        rw [integral_finsetSum _ fun p _ => (huI p).const_mul _]
        exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _
    _ ≤ ∑ p, (∫ ω, a p ω ∂μ) * K :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hK p) (hc0 p)
    _ = K * ∫ ω, ∑ p, a p ω ∂μ := by
        rw [integral_finsetSum _ fun p _ => haI p, ← Finset.sum_mul, mul_comm]

end Separable

/-- `∫_x k_{R_b}(x; i, j) ≤ C R_b² (1 + log N)` from the pair bound (42.3) [eq:Y3]. -/
private theorem tt_kSph_int {C : ℝ} (hC : 0 < C)
    (hpair : ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R → R ≤ N → ∀ i j : Site N,
      ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
        C * R ^ 2 * (1 + Real.posLog (‖siteVec N i - siteVec N j‖ / R)))
    {N : ℕ} [NeZero N] {b : ℕ} (hb : (2 : ℝ) ^ b ≤ N) (i j : Site N) :
    ∫ x in torusBox N, kSph N (2 ^ b) x i j ≤ C * 4 ^ b * (1 + Real.log N) := by
  obtain ⟨hR1, hRN⟩ := tt_R_le hb le_rfl
  have he : (fun x => kSph N (2 ^ b) x i j) =
      fun x => ‖sphereTest N (2 ^ b) x i - sphereTest N (2 ^ b) x j‖ ^ 2 :=
    funext fun x => tt_kSph_eq hR1 hRN x i j
  rw [he]
  refine (hpair N (2 ^ b) hR1 hRN i j).trans ?_
  have hr := tt_siteVec_le i j
  have hr0 := norm_nonneg (siteVec N i - siteVec N j)
  have hq : ‖siteVec N i - siteVec N j‖ / 2 ^ b ≤ N :=
    (div_le_self hr0 hR1).trans hr
  have hlog : Real.posLog (‖siteVec N i - siteVec N j‖ / 2 ^ b) ≤ Real.log N := by
    rw [← Real.log_of_nat_eq_posLog]
    exact Real.posLog_le_posLog (by linarith [div_nonneg hr0 (by positivity :
      (0 : ℝ) ≤ 2 ^ b)]) hq
  have h4 : ((2 : ℝ) ^ b) ^ 2 = 4 ^ b := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]
  have : 0 ≤ C * 4 ^ b := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) this


/-- The terminal terms of §42.4.2: `⟨V₀(θ(r))(t)⟩` and
`⟨V₁^∧(θ(r))(t)⟩` at `X'_{m,y}` against `g * B_{m,b_t}(t)` and `C(1 + log N) 𝔣 4^{b_t}/r(t)²`. -/
theorem terminal_terms {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ C₅₀ C : ℝ, 0 < C ∧ ∀ C₅ : ℝ, C₅₀ ≤ C₅ → ∀ (e : Experiment), e.χ = χ →
    e.law Set.univ ≤ 1 → ∀ T : ℝ, 0 < T → 0 < e.τ → e.τ < 1 →
    ∀ (m : ℕ) (L Cd : ℝ), (2 : ℝ) ^ m ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ,
    TorusDensity e.N Cd L g → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r : ℝ → ℝ, (∀ s, 0 < r s) → Monotone r →
      (∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) →
      ∀ (jt : ℕ), jt ≤ ng → ∀ bt : ℕ, bt ≤ m → ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      let 𝒜c := fun (ω : e'.GridΩ ng) (k : ℕ) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω k)
      let Sh := fun (ω : e'.GridΩ ng) (k : ℕ) => copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (a : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k a.1
      e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
          scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) +
        e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
          scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤
        C * e'.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e'.N, g (y - x) *
          testB (scatW (e'.nodeS ω jt)) m bt x) +
        C * (1 + Real.log e'.N) * e'.fsup T * 4 ^ bt / r (clockTime gr jt) ^ 2 + η := by
  obtain ⟨C₅₀, Ca, hCa, hsa⟩ := score_aperture hχ C₁ hC₁
  obtain ⟨Csp, hCsp, hpair⟩ := sphere_pair
  have hpair' : ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R → R ≤ N → ∀ i j : Site N,
      ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
        Csp * R ^ 2 * (1 + Real.posLog (‖siteVec N i - siteVec N j‖ / R)) :=
    fun N _ R h1 h2 i j => (hpair N R h1 h2 i j).1.trans (min_le_right _ _)
  obtain ⟨Cs, hCsp_le, hCs0, hCsCa⟩ : ∃ Cs : ℝ, Csp ≤ Cs ∧ 0 < Cs ∧ 1 ≤ Cs * Ca :=
    ⟨max Csp (1 / Ca), le_max_left _ _, hCsp.trans_le (le_max_left _ _), by
      calc (1 : ℝ) = (1 / Ca) * Ca := by field_simp
        _ ≤ max Csp (1 / Ca) * Ca := mul_le_mul_of_nonneg_right (le_max_right _ _) hCa.le⟩
  refine ⟨max C₅₀ 0, 2 * Cs * Ca, by positivity, ?_⟩
  intro C₅ hC₅ e hχe hlaw T hT hτ0 hτ1 m L Cd hmL hLN g hg η hη
  have hC₅0 : 0 ≤ C₅ := (le_max_right _ _).trans hC₅
  have hlogN : 0 ≤ Real.log e.N := Real.log_natCast_nonneg _
  have hK₀ : 0 < Cs * 4 ^ m * (1 + Real.log e.N) := by positivity
  obtain ⟨n₀, hn₀⟩ := hsa C₅ ((le_max_left _ _).trans hC₅) e hχe T hT hτ0 hτ1
    (η / (2 * (Cs * 4 ^ m * (1 + Real.log e.N)))) (by positivity)
  refine ⟨n₀ + 1, fun ncp hn => ?_⟩
  intro e'
  have hncp : 0 < e'.ncp := show 0 < ncp by omega
  obtain ⟨hν, h₀, hh₀, hap⟩ := hn₀ ncp (by omega)
  refine ⟨hν, h₀, hh₀, ?_⟩
  intro ng gr hfit r hr hrm hrg jt hjt bt hbt 𝒜 h𝒜 𝒜c Sh th
  have hap' := hap ng gr hfit r hr hrm hrg jt hjt
  have hN' : (2 : ℝ) ^ m ≤ e'.N := hmL.trans hLN
  have hg' : TorusDensity e'.N Cd L g := hg
  have hτ0' : 0 < e'.τ := hτ0
  have hτ1' : e'.τ ≤ 1 := hτ1.le
  have hlog' : Real.log e'.N = Real.log e.N := rfl
  have : IsFiniteMeasure e'.law :=
    ⟨(show e'.law Set.univ ≤ 1 from hlaw).trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (e'.gridLaw hν gr) := by
    unfold Experiment.gridLaw; infer_instance
  -- a.e. the strengths are nonnegative, so the node states are unitary
  have hgood : ∀ᵐ ω ∂(e'.gridLaw hν gr), ∀ x, 0 ≤ ω.1.2 x := by
    have h1 : ∀ᵐ w ∂e'.law, ∀ x, 0 ≤ w.2 x := by
      filter_upwards [e'.law_marks] with w hw x
      rcases hw x with h | h
      · exact le_of_eq h.symm
      · rw [h]; exact (Real.exp_pos _).le
    exact (Measure.quasiMeasurePreserving_fst (μ := e'.law)
      (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e'.m => e'.shift)).ae h1
  have hU : ∀ ω : e'.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) →
      e'.nodeS ω jt ∈ unitaryGroup (Site e'.N) ℂ :=
    fun ω hω => (e'.state_unitary hτ0'.le hτ1' hω _ _).1
  have hθ := fun ω i => tt_score_mem e' gr hC₅0 r ω jt i
  -- the pointwise bound of both terminal terms
  have hF : ∀ y, ∀ᵐ ω ∂(e'.gridLaw hν gr),
      (0 ≤ testAt e'.N m g y (fun X =>
          scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ∧
        testAt e'.N m g y (fun X => scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤
          (∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x) +
          ∑ p : Site e'.N × Site e'.N, e'.gridScore gr C₅ r ω jt p.1 *
            scatW (e'.nodeS ω jt) p.1 p.2 * terminalTerms_small e'.N m bt g p.1 p.2 y) ∧
      (0 ≤ testAt e'.N m g y (fun X =>
          scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ∧
        testAt e'.N m g y (fun X =>
          scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤
          (∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x) +
          ∑ p : Site e'.N × Site e'.N, e'.gridScore gr C₅ r ω jt p.1 *
            scatW (e'.nodeS ω jt) p.1 p.2 * terminalTerms_small e'.N m bt g p.1 p.2 y) := by
    intro y
    filter_upwards [hgood] with ω hω
    have hUω := hU ω hω
    have hWω : ∀ i j, 0 ≤ scatW (e'.nodeS ω jt) i j ∧ scatW (e'.nodeS ω jt) i j ≤ 4 :=
      fun i j => ⟨sq_nonneg _, tt_scatW_le hUω i j⟩
    have hcb := fun X => tt_copy_bound hτ0' hτ1' hncp
      (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt) hUω X (hθ ω)
    exact ⟨tt_pointwise hg' hN' hbt hWω (hθ ω) (fun X => (hcb X).1) y,
      tt_pointwise hg' hN' hbt hWω (hθ ω) (fun X => (hcb X).2) y⟩
  -- the comparison term `g * B_{m,b_t}` as a separable sum
  have hG₁eq : ∀ y (ω : e'.GridΩ ng),
      (∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x) =
        ∑ p : Site e'.N × Site e'.N, scatW (e'.nodeS ω jt) p.1 p.2 *
          (terminalTerms_big e'.N m g p.1 p.2 y - terminalTerms_small e'.N m bt g p.1 p.2 y) :=
    fun y ω => tt_gB hg' hN' hbt _ y
  have hsm := fun p : Site e'.N × Site e'.N => tt_small hg' hN' hbt p.1 p.2
  have hbg := fun p : Site e'.N × Site e'.N => tt_big hg' hN' p.1 p.2
  have hWm := fun p : Site e'.N × Site e'.N => tt_W_meas e' (n := ng) jt p.1 p.2
  have hθm := fun p : Site e'.N × Site e'.N => tt_score_meas e' gr C₅ r jt p.1
  have hab₁ : ∀ᵐ ω ∂(e'.gridLaw hν gr), ∀ p : Site e'.N × Site e'.N,
      |scatW (e'.nodeS ω jt) p.1 p.2| ≤ 4 := by
    filter_upwards [hgood] with ω hω p
    rw [abs_of_nonneg (sq_nonneg _)]
    exact tt_scatW_le (hU ω hω) p.1 p.2
  have hum₁ : ∀ p : Site e'.N × Site e'.N, Measurable fun y =>
      terminalTerms_big e'.N m g p.1 p.2 y - terminalTerms_small e'.N m bt g p.1 p.2 y :=
    fun p => (hbg p).1.sub (hsm p).1
  have hub₁ : ∀ (p : Site e'.N × Site e'.N) y,
      |terminalTerms_big e'.N m g p.1 p.2 y - terminalTerms_small e'.N m bt g p.1 p.2 y| ≤ 64 :=
    fun p y => by
      have h1 := (hsm p).2.1 y
      have h2 := (hbg p).2.1 y
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hS₁ : Measurable (fun q : (ℝ × ℝ) × e'.GridΩ ng => ∑ p : Site e'.N × Site e'.N,
        scatW (e'.nodeS q.2 jt) p.1 p.2 * (terminalTerms_big e'.N m g p.1 p.2 q.1 -
          terminalTerms_small e'.N m bt g p.1 p.2 q.1)) ∧
      ∀ᵐ ω ∂(e'.gridLaw hν gr), ∀ y, |∑ p : Site e'.N × Site e'.N,
        scatW (e'.nodeS ω jt) p.1 p.2 * (terminalTerms_big e'.N m g p.1 p.2 y -
          terminalTerms_small e'.N m bt g p.1 p.2 y)| ≤
        Fintype.card (Site e'.N × Site e'.N) * (4 * 64) := by
    exact tt_sep (ι := Site e'.N × Site e'.N) (μ := e'.gridLaw hν gr)
      (a := fun p ω => scatW (e'.nodeS ω jt) p.1 p.2)
      (u := fun p y => terminalTerms_big e'.N m g p.1 p.2 y -
        terminalTerms_small e'.N m bt g p.1 p.2 y) hWm hab₁ hum₁ hub₁
  have h1m : Measurable fun q : (ℝ × ℝ) × e'.GridΩ ng =>
      ∫ x in torusBox e'.N, g (q.1 - x) * testB (scatW (e'.nodeS q.2 jt)) m bt x := by
    have e1 : (fun q : (ℝ × ℝ) × e'.GridΩ ng =>
        ∫ x in torusBox e'.N, g (q.1 - x) * testB (scatW (e'.nodeS q.2 jt)) m bt x) =
        fun q => ∑ p : Site e'.N × Site e'.N, scatW (e'.nodeS q.2 jt) p.1 p.2 *
          (terminalTerms_big e'.N m g p.1 p.2 q.1 -
            terminalTerms_small e'.N m bt g p.1 p.2 q.1) :=
      funext fun q => hG₁eq q.1 q.2
    rw [e1]; exact hS₁.1
  have h1b : ∀ᵐ ω ∂(e'.gridLaw hν gr), ∀ y,
      |∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x| ≤
        Fintype.card (Site e'.N × Site e'.N) * (4 * 64) := by
    filter_upwards [hS₁.2] with ω hω y
    rw [hG₁eq]; exact hω y
  have hG₁0 : ∀ y (ω : e'.GridΩ ng),
      0 ≤ ∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x :=
    fun y ω => by
      rw [hG₁eq]
      exact Finset.sum_nonneg fun p _ =>
        mul_nonneg (sq_nonneg _) (sub_nonneg.2 ((hsm p).2.1 y).2)
  -- the smaller tests as a separable sum
  have hab₂ : ∀ᵐ ω ∂(e'.gridLaw hν gr), ∀ p : Site e'.N × Site e'.N,
      0 ≤ e'.gridScore gr C₅ r ω jt p.1 * scatW (e'.nodeS ω jt) p.1 p.2 ∧
        e'.gridScore gr C₅ r ω jt p.1 * scatW (e'.nodeS ω jt) p.1 p.2 ≤ 4 := by
    filter_upwards [hgood] with ω hω p
    have hW4 := tt_scatW_le (hU ω hω) p.1 p.2
    have hW0 : 0 ≤ scatW (e'.nodeS ω jt) p.1 p.2 := sq_nonneg _
    exact ⟨mul_nonneg (hθ ω p.1).1 hW0, (mul_le_of_le_one_left hW0 (hθ ω p.1).2).trans hW4⟩
  have hS₂ := tt_sep (ι := Site e'.N × Site e'.N) (μ := e'.gridLaw hν gr)
    (a := fun p ω => e'.gridScore gr C₅ r ω jt p.1 * scatW (e'.nodeS ω jt) p.1 p.2)
    (fun p => (hθm p).mul (hWm p)) (Ba := 4)
    (by filter_upwards [hab₂] with ω hω p
        rw [abs_of_nonneg (hω p).1]; exact (hω p).2)
    (u := fun p y => terminalTerms_small e'.N m bt g p.1 p.2 y) (fun p => (hsm p).1) (Bu := 64)
    (fun p y => by
      rw [abs_of_nonneg ((hsm p).2.1 y).1]
      exact ((hsm p).2.1 y).2.trans ((hbg p).2.1 y).2)
  -- splitting both terminal terms
  have hsp₀ := tt_split (N := e'.N) (μ := e'.gridLaw hν gr) h𝒜
    (F := fun y ω => testAt e'.N m g y fun X =>
      scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt))
    (G₁ := fun y ω => ∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x)
    (G₂ := fun y ω => ∑ p : Site e'.N × Site e'.N, e'.gridScore gr C₅ r ω jt p.1 *
      scatW (e'.nodeS ω jt) p.1 p.2 * terminalTerms_small e'.N m bt g p.1 p.2 y)
    (fun y => (hF y).mono fun ω h => h.1) h1m h1b hS₂.1 hS₂.2
  have hsp₁ := tt_split (N := e'.N) (μ := e'.gridLaw hν gr) h𝒜
    (F := fun y ω => testAt e'.N m g y fun X =>
      scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt))
    (G₁ := fun y ω => ∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x)
    (G₂ := fun y ω => ∑ p : Site e'.N × Site e'.N, e'.gridScore gr C₅ r ω jt p.1 *
      scatW (e'.nodeS ω jt) p.1 p.2 * terminalTerms_small e'.N m bt g p.1 p.2 y)
    (fun y => (hF y).mono fun ω h => h.2) h1m h1b hS₂.1 hS₂.2
  -- dropping the event in the smaller tests: (42.3) [eq:Y3]
  set Kb : ℝ := Cs * 4 ^ bt * (1 + Real.log e'.N) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  have hdrop := tt_drop (N := e'.N) (ι := Site e'.N × Site e'.N) (μ := e'.gridLaw hν gr) h𝒜
    (a := fun p ω => e'.gridScore gr C₅ r ω jt p.1 * scatW (e'.nodeS ω jt) p.1 p.2)
    (fun p => (hθm p).mul (hWm p)) hab₂
    (u := fun p y => terminalTerms_small e'.N m bt g p.1 p.2 y) (fun p => (hsm p).1)
    (Bu := 64) (fun p y => ⟨((hsm p).2.1 y).1, ((hsm p).2.1 y).2.trans ((hbg p).2.1 y).2⟩)
    (K := Kb) (fun p => by
      rw [(hsm p).2.2]
      refine (tt_kSph_int hCsp hpair' (tt_R_le hN' hbt).2 p.1 p.2).trans ?_
      have : 0 ≤ 4 ^ bt * (1 + Real.log e'.N) := by positivity
      rw [hKb, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hCsp_le this)
  have hsumα : ∀ ω : e'.GridΩ ng, ∑ p : Site e'.N × Site e'.N,
      e'.gridScore gr C₅ r ω jt p.1 * scatW (e'.nodeS ω jt) p.1 p.2 =
      ∑ i, e'.gridScore gr C₅ r ω jt i * scatAlpha (e'.nodeS ω jt) i := fun ω => by
    rw [Fintype.sum_prod_type' (fun i j : Site e'.N =>
      e'.gridScore gr C₅ r ω jt i * scatW (e'.nodeS ω jt) i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scatAlpha, Finset.mul_sum]
  simp only [hsumα] at hdrop
  -- the final arithmetic
  set v : ℝ := ((e'.N : ℝ) ^ 2)⁻¹ with hv
  have hv0 : 0 ≤ v := by positivity
  set X₁ := e'.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e'.N, g (y - x) *
    testB (scatW (e'.nodeS ω jt)) m bt x) with hX₁
  have hX₁0 : 0 ≤ X₁ := mul_nonneg hv0 (integral_nonneg fun y => integral_nonneg fun ω =>
    Set.indicator_nonneg (fun ω _ => hG₁0 y ω) ω)
  set J₂ := ∫ y in torusBox e'.N, ∫ ω, (𝒜 y).indicator (fun ω =>
    ∑ p : Site e'.N × Site e'.N, e'.gridScore gr C₅ r ω jt p.1 *
      scatW (e'.nodeS ω jt) p.1 p.2 * terminalTerms_small e'.N m bt g p.1 p.2 y) ω
        ∂e'.gridLaw hν gr with hJ₂
  set A := ∫ ω, ∑ i, e'.gridScore gr C₅ r ω jt i * scatAlpha (e'.nodeS ω jt) i
    ∂e'.gridLaw hν gr with hA
  have k0 : e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
      scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤ X₁ + v * J₂ := by
    have h := mul_le_mul_of_nonneg_left hsp₀ hv0
    rw [mul_add] at h
    exact h
  have k1 : e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
      scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤ X₁ + v * J₂ := by
    have h := mul_le_mul_of_nonneg_left hsp₁ hv0
    rw [mul_add] at h
    exact h
  have k2 : v * J₂ ≤ Kb * (v * A) := by
    have h := mul_le_mul_of_nonneg_left hdrop hv0
    calc v * J₂ ≤ v * (Kb * A) := h
      _ = Kb * (v * A) := by ring
  have k4 : Kb * (v * A) ≤ Kb * (Ca * e'.fsup T / r (clockTime gr jt) ^ 2) +
      Kb * (η / (2 * (Cs * 4 ^ m * (1 + Real.log e.N)))) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hap' hKb0
  have k5 : 2 * X₁ ≤ 2 * Cs * Ca * X₁ := by
    refine mul_le_mul_of_nonneg_right ?_ hX₁0
    linarith
  have k7 : 2 * (Kb * (η / (2 * (Cs * 4 ^ m * (1 + Real.log e.N))))) ≤ η := by
    have h4 : (4 : ℝ) ^ bt ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hbt
    have hKK : Kb ≤ Cs * 4 ^ m * (1 + Real.log e.N) := by
      rw [hKb, hlog']
      have : 0 ≤ 1 + Real.log e.N := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hCs0.le) this
    rw [← mul_div_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have k6 : 2 * (Kb * (Ca * e'.fsup T / r (clockTime gr jt) ^ 2)) =
      2 * Cs * Ca * (1 + Real.log e'.N) * e'.fsup T * 4 ^ bt / r (clockTime gr jt) ^ 2 := by
    rw [hKb]; ring
  linarith


/-! ### The threshold before the cell choice -/

/-- `terminal_terms` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem terminal_terms' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ C₅₀ C : ℝ, 0 < C ∧ ∀ C₅ : ℝ, C₅₀ ≤ C₅ → ∀ (e : Experiment), e.χ = χ →
     ∀ T : ℝ, 0 < T → 0 < e.τ → e.τ < 1 →
    ∀ (m : ℕ) (L Cd : ℝ), (2 : ℝ) ^ m ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ,
    TorusDensity e.N Cd L g → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r : ℝ → ℝ, (∀ s, 0 < r s) → Monotone r →
      (∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) →
      ∀ (jt : ℕ), jt ≤ ng → ∀ bt : ℕ, bt ≤ m → ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      let 𝒜c := fun (ω : e'.GridΩ ng) (k : ℕ) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω k)
      let Sh := fun (ω : e'.GridΩ ng) (k : ℕ) => copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (a : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k a.1
      e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
          scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) +
        e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
          scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤
        C * e'.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e'.N, g (y - x) *
          testB (scatW (e'.nodeS ω jt)) m bt x) +
        C * (1 + Real.log e'.N) * e'.fsup T * 4 ^ bt / r (clockTime gr jt) ^ 2 + η := by
  obtain ⟨C₅₀, Ca, hCa, hsa⟩ := score_aperture' hχ C₁ hC₁
  obtain ⟨Csp, hCsp, hpair⟩ := sphere_pair
  have hpair' : ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R → R ≤ N → ∀ i j : Site N,
      ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
        Csp * R ^ 2 * (1 + Real.posLog (‖siteVec N i - siteVec N j‖ / R)) :=
    fun N _ R h1 h2 i j => (hpair N R h1 h2 i j).1.trans (min_le_right _ _)
  obtain ⟨Cs, hCsp_le, hCs0, hCsCa⟩ : ∃ Cs : ℝ, Csp ≤ Cs ∧ 0 < Cs ∧ 1 ≤ Cs * Ca :=
    ⟨max Csp (1 / Ca), le_max_left _ _, hCsp.trans_le (le_max_left _ _), by
      calc (1 : ℝ) = (1 / Ca) * Ca := by field_simp
        _ ≤ max Csp (1 / Ca) * Ca := mul_le_mul_of_nonneg_right (le_max_right _ _) hCa.le⟩
  refine ⟨max C₅₀ 0, 2 * Cs * Ca, by positivity, ?_⟩
  intro C₅ hC₅ e hχe T hT hτ0 hτ1 m L Cd hmL hLN g hg η hη
  have hC₅0 : 0 ≤ C₅ := (le_max_right _ _).trans hC₅
  have hlogN : 0 ≤ Real.log e.N := Real.log_natCast_nonneg _
  have hK₀ : 0 < Cs * 4 ^ m * (1 + Real.log e.N) := by positivity
  obtain ⟨n₀, hn₀⟩ := hsa C₅ ((le_max_left _ _).trans hC₅) e hχe T hT hτ0 hτ1
    (η / (2 * (Cs * 4 ^ m * (1 + Real.log e.N)))) (by positivity)
  refine ⟨n₀ + 1, fun cc' hlaw ncp hn => ?_⟩
  intro e'
  have hncp : 0 < e'.ncp := show 0 < ncp by omega
  obtain ⟨hν, h₀, hh₀, hap⟩ := hn₀ cc' ncp (by omega)
  refine ⟨hν, h₀, hh₀, ?_⟩
  intro ng gr hfit r hr hrm hrg jt hjt bt hbt 𝒜 h𝒜 𝒜c Sh th
  have hap' := hap ng gr hfit r hr hrm hrg jt hjt
  have hN' : (2 : ℝ) ^ m ≤ e'.N := hmL.trans hLN
  have hg' : TorusDensity e'.N Cd L g := hg
  have hτ0' : 0 < e'.τ := hτ0
  have hτ1' : e'.τ ≤ 1 := hτ1.le
  have hlog' : Real.log e'.N = Real.log e.N := rfl
  have : IsFiniteMeasure e'.law :=
    ⟨(show e'.law Set.univ ≤ 1 from hlaw).trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (e'.gridLaw hν gr) := by
    unfold Experiment.gridLaw; infer_instance
  -- a.e. the strengths are nonnegative, so the node states are unitary
  have hgood : ∀ᵐ ω ∂(e'.gridLaw hν gr), ∀ x, 0 ≤ ω.1.2 x := by
    have h1 : ∀ᵐ w ∂e'.law, ∀ x, 0 ≤ w.2 x := by
      filter_upwards [e'.law_marks] with w hw x
      rcases hw x with h | h
      · exact le_of_eq h.symm
      · rw [h]; exact (Real.exp_pos _).le
    exact (Measure.quasiMeasurePreserving_fst (μ := e'.law)
      (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e'.m => e'.shift)).ae h1
  have hU : ∀ ω : e'.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) →
      e'.nodeS ω jt ∈ unitaryGroup (Site e'.N) ℂ :=
    fun ω hω => (e'.state_unitary hτ0'.le hτ1' hω _ _).1
  have hθ := fun ω i => tt_score_mem e' gr hC₅0 r ω jt i
  -- the pointwise bound of both terminal terms
  have hF : ∀ y, ∀ᵐ ω ∂(e'.gridLaw hν gr),
      (0 ≤ testAt e'.N m g y (fun X =>
          scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ∧
        testAt e'.N m g y (fun X => scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤
          (∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x) +
          ∑ p : Site e'.N × Site e'.N, e'.gridScore gr C₅ r ω jt p.1 *
            scatW (e'.nodeS ω jt) p.1 p.2 * terminalTerms_small e'.N m bt g p.1 p.2 y) ∧
      (0 ≤ testAt e'.N m g y (fun X =>
          scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ∧
        testAt e'.N m g y (fun X =>
          scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤
          (∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x) +
          ∑ p : Site e'.N × Site e'.N, e'.gridScore gr C₅ r ω jt p.1 *
            scatW (e'.nodeS ω jt) p.1 p.2 * terminalTerms_small e'.N m bt g p.1 p.2 y) := by
    intro y
    filter_upwards [hgood] with ω hω
    have hUω := hU ω hω
    have hWω : ∀ i j, 0 ≤ scatW (e'.nodeS ω jt) i j ∧ scatW (e'.nodeS ω jt) i j ≤ 4 :=
      fun i j => ⟨sq_nonneg _, tt_scatW_le hUω i j⟩
    have hcb := fun X => tt_copy_bound hτ0' hτ1' hncp
      (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt) hUω X (hθ ω)
    exact ⟨tt_pointwise hg' hN' hbt hWω (hθ ω) (fun X => (hcb X).1) y,
      tt_pointwise hg' hN' hbt hWω (hθ ω) (fun X => (hcb X).2) y⟩
  -- the comparison term `g * B_{m,b_t}` as a separable sum
  have hG₁eq : ∀ y (ω : e'.GridΩ ng),
      (∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x) =
        ∑ p : Site e'.N × Site e'.N, scatW (e'.nodeS ω jt) p.1 p.2 *
          (terminalTerms_big e'.N m g p.1 p.2 y - terminalTerms_small e'.N m bt g p.1 p.2 y) :=
    fun y ω => tt_gB hg' hN' hbt _ y
  have hsm := fun p : Site e'.N × Site e'.N => tt_small hg' hN' hbt p.1 p.2
  have hbg := fun p : Site e'.N × Site e'.N => tt_big hg' hN' p.1 p.2
  have hWm := fun p : Site e'.N × Site e'.N => tt_W_meas e' (n := ng) jt p.1 p.2
  have hθm := fun p : Site e'.N × Site e'.N => tt_score_meas e' gr C₅ r jt p.1
  have hab₁ : ∀ᵐ ω ∂(e'.gridLaw hν gr), ∀ p : Site e'.N × Site e'.N,
      |scatW (e'.nodeS ω jt) p.1 p.2| ≤ 4 := by
    filter_upwards [hgood] with ω hω p
    rw [abs_of_nonneg (sq_nonneg _)]
    exact tt_scatW_le (hU ω hω) p.1 p.2
  have hum₁ : ∀ p : Site e'.N × Site e'.N, Measurable fun y =>
      terminalTerms_big e'.N m g p.1 p.2 y - terminalTerms_small e'.N m bt g p.1 p.2 y :=
    fun p => (hbg p).1.sub (hsm p).1
  have hub₁ : ∀ (p : Site e'.N × Site e'.N) y,
      |terminalTerms_big e'.N m g p.1 p.2 y - terminalTerms_small e'.N m bt g p.1 p.2 y| ≤ 64 :=
    fun p y => by
      have h1 := (hsm p).2.1 y
      have h2 := (hbg p).2.1 y
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hS₁ : Measurable (fun q : (ℝ × ℝ) × e'.GridΩ ng => ∑ p : Site e'.N × Site e'.N,
        scatW (e'.nodeS q.2 jt) p.1 p.2 * (terminalTerms_big e'.N m g p.1 p.2 q.1 -
          terminalTerms_small e'.N m bt g p.1 p.2 q.1)) ∧
      ∀ᵐ ω ∂(e'.gridLaw hν gr), ∀ y, |∑ p : Site e'.N × Site e'.N,
        scatW (e'.nodeS ω jt) p.1 p.2 * (terminalTerms_big e'.N m g p.1 p.2 y -
          terminalTerms_small e'.N m bt g p.1 p.2 y)| ≤
        Fintype.card (Site e'.N × Site e'.N) * (4 * 64) := by
    exact tt_sep (ι := Site e'.N × Site e'.N) (μ := e'.gridLaw hν gr)
      (a := fun p ω => scatW (e'.nodeS ω jt) p.1 p.2)
      (u := fun p y => terminalTerms_big e'.N m g p.1 p.2 y -
        terminalTerms_small e'.N m bt g p.1 p.2 y) hWm hab₁ hum₁ hub₁
  have h1m : Measurable fun q : (ℝ × ℝ) × e'.GridΩ ng =>
      ∫ x in torusBox e'.N, g (q.1 - x) * testB (scatW (e'.nodeS q.2 jt)) m bt x := by
    have e1 : (fun q : (ℝ × ℝ) × e'.GridΩ ng =>
        ∫ x in torusBox e'.N, g (q.1 - x) * testB (scatW (e'.nodeS q.2 jt)) m bt x) =
        fun q => ∑ p : Site e'.N × Site e'.N, scatW (e'.nodeS q.2 jt) p.1 p.2 *
          (terminalTerms_big e'.N m g p.1 p.2 q.1 -
            terminalTerms_small e'.N m bt g p.1 p.2 q.1) :=
      funext fun q => hG₁eq q.1 q.2
    rw [e1]; exact hS₁.1
  have h1b : ∀ᵐ ω ∂(e'.gridLaw hν gr), ∀ y,
      |∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x| ≤
        Fintype.card (Site e'.N × Site e'.N) * (4 * 64) := by
    filter_upwards [hS₁.2] with ω hω y
    rw [hG₁eq]; exact hω y
  have hG₁0 : ∀ y (ω : e'.GridΩ ng),
      0 ≤ ∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x :=
    fun y ω => by
      rw [hG₁eq]
      exact Finset.sum_nonneg fun p _ =>
        mul_nonneg (sq_nonneg _) (sub_nonneg.2 ((hsm p).2.1 y).2)
  -- the smaller tests as a separable sum
  have hab₂ : ∀ᵐ ω ∂(e'.gridLaw hν gr), ∀ p : Site e'.N × Site e'.N,
      0 ≤ e'.gridScore gr C₅ r ω jt p.1 * scatW (e'.nodeS ω jt) p.1 p.2 ∧
        e'.gridScore gr C₅ r ω jt p.1 * scatW (e'.nodeS ω jt) p.1 p.2 ≤ 4 := by
    filter_upwards [hgood] with ω hω p
    have hW4 := tt_scatW_le (hU ω hω) p.1 p.2
    have hW0 : 0 ≤ scatW (e'.nodeS ω jt) p.1 p.2 := sq_nonneg _
    exact ⟨mul_nonneg (hθ ω p.1).1 hW0, (mul_le_of_le_one_left hW0 (hθ ω p.1).2).trans hW4⟩
  have hS₂ := tt_sep (ι := Site e'.N × Site e'.N) (μ := e'.gridLaw hν gr)
    (a := fun p ω => e'.gridScore gr C₅ r ω jt p.1 * scatW (e'.nodeS ω jt) p.1 p.2)
    (fun p => (hθm p).mul (hWm p)) (Ba := 4)
    (by filter_upwards [hab₂] with ω hω p
        rw [abs_of_nonneg (hω p).1]; exact (hω p).2)
    (u := fun p y => terminalTerms_small e'.N m bt g p.1 p.2 y) (fun p => (hsm p).1) (Bu := 64)
    (fun p y => by
      rw [abs_of_nonneg ((hsm p).2.1 y).1]
      exact ((hsm p).2.1 y).2.trans ((hbg p).2.1 y).2)
  -- splitting both terminal terms
  have hsp₀ := tt_split (N := e'.N) (μ := e'.gridLaw hν gr) h𝒜
    (F := fun y ω => testAt e'.N m g y fun X =>
      scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt))
    (G₁ := fun y ω => ∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x)
    (G₂ := fun y ω => ∑ p : Site e'.N × Site e'.N, e'.gridScore gr C₅ r ω jt p.1 *
      scatW (e'.nodeS ω jt) p.1 p.2 * terminalTerms_small e'.N m bt g p.1 p.2 y)
    (fun y => (hF y).mono fun ω h => h.1) h1m h1b hS₂.1 hS₂.2
  have hsp₁ := tt_split (N := e'.N) (μ := e'.gridLaw hν gr) h𝒜
    (F := fun y ω => testAt e'.N m g y fun X =>
      scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt))
    (G₁ := fun y ω => ∫ x in torusBox e'.N, g (y - x) * testB (scatW (e'.nodeS ω jt)) m bt x)
    (G₂ := fun y ω => ∑ p : Site e'.N × Site e'.N, e'.gridScore gr C₅ r ω jt p.1 *
      scatW (e'.nodeS ω jt) p.1 p.2 * terminalTerms_small e'.N m bt g p.1 p.2 y)
    (fun y => (hF y).mono fun ω h => h.2) h1m h1b hS₂.1 hS₂.2
  -- dropping the event in the smaller tests: (42.3) [eq:Y3]
  set Kb : ℝ := Cs * 4 ^ bt * (1 + Real.log e'.N) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  have hdrop := tt_drop (N := e'.N) (ι := Site e'.N × Site e'.N) (μ := e'.gridLaw hν gr) h𝒜
    (a := fun p ω => e'.gridScore gr C₅ r ω jt p.1 * scatW (e'.nodeS ω jt) p.1 p.2)
    (fun p => (hθm p).mul (hWm p)) hab₂
    (u := fun p y => terminalTerms_small e'.N m bt g p.1 p.2 y) (fun p => (hsm p).1)
    (Bu := 64) (fun p y => ⟨((hsm p).2.1 y).1, ((hsm p).2.1 y).2.trans ((hbg p).2.1 y).2⟩)
    (K := Kb) (fun p => by
      rw [(hsm p).2.2]
      refine (tt_kSph_int hCsp hpair' (tt_R_le hN' hbt).2 p.1 p.2).trans ?_
      have : 0 ≤ 4 ^ bt * (1 + Real.log e'.N) := by positivity
      rw [hKb, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hCsp_le this)
  have hsumα : ∀ ω : e'.GridΩ ng, ∑ p : Site e'.N × Site e'.N,
      e'.gridScore gr C₅ r ω jt p.1 * scatW (e'.nodeS ω jt) p.1 p.2 =
      ∑ i, e'.gridScore gr C₅ r ω jt i * scatAlpha (e'.nodeS ω jt) i := fun ω => by
    rw [Fintype.sum_prod_type' (fun i j : Site e'.N =>
      e'.gridScore gr C₅ r ω jt i * scatW (e'.nodeS ω jt) i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scatAlpha, Finset.mul_sum]
  simp only [hsumα] at hdrop
  -- the final arithmetic
  set v : ℝ := ((e'.N : ℝ) ^ 2)⁻¹ with hv
  have hv0 : 0 ≤ v := by positivity
  set X₁ := e'.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e'.N, g (y - x) *
    testB (scatW (e'.nodeS ω jt)) m bt x) with hX₁
  have hX₁0 : 0 ≤ X₁ := mul_nonneg hv0 (integral_nonneg fun y => integral_nonneg fun ω =>
    Set.indicator_nonneg (fun ω _ => hG₁0 y ω) ω)
  set J₂ := ∫ y in torusBox e'.N, ∫ ω, (𝒜 y).indicator (fun ω =>
    ∑ p : Site e'.N × Site e'.N, e'.gridScore gr C₅ r ω jt p.1 *
      scatW (e'.nodeS ω jt) p.1 p.2 * terminalTerms_small e'.N m bt g p.1 p.2 y) ω
        ∂e'.gridLaw hν gr with hJ₂
  set A := ∫ ω, ∑ i, e'.gridScore gr C₅ r ω jt i * scatAlpha (e'.nodeS ω jt) i
    ∂e'.gridLaw hν gr with hA
  have k0 : e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
      scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤ X₁ + v * J₂ := by
    have h := mul_le_mul_of_nonneg_left hsp₀ hv0
    rw [mul_add] at h
    exact h
  have k1 : e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
      scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤ X₁ + v * J₂ := by
    have h := mul_le_mul_of_nonneg_left hsp₁ hv0
    rw [mul_add] at h
    exact h
  have k2 : v * J₂ ≤ Kb * (v * A) := by
    have h := mul_le_mul_of_nonneg_left hdrop hv0
    calc v * J₂ ≤ v * (Kb * A) := h
      _ = Kb * (v * A) := by ring
  have k4 : Kb * (v * A) ≤ Kb * (Ca * e'.fsup T / r (clockTime gr jt) ^ 2) +
      Kb * (η / (2 * (Cs * 4 ^ m * (1 + Real.log e.N)))) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hap' hKb0
  have k5 : 2 * X₁ ≤ 2 * Cs * Ca * X₁ := by
    refine mul_le_mul_of_nonneg_right ?_ hX₁0
    linarith
  have k7 : 2 * (Kb * (η / (2 * (Cs * 4 ^ m * (1 + Real.log e.N))))) ≤ η := by
    have h4 : (4 : ℝ) ^ bt ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hbt
    have hKK : Kb ≤ Cs * 4 ^ m * (1 + Real.log e.N) := by
      rw [hKb, hlog']
      have : 0 ≤ 1 + Real.log e.N := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hCs0.le) this
    rw [← mul_div_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have k6 : 2 * (Kb * (Ca * e'.fsup T / r (clockTime gr jt) ^ 2)) =
      2 * Cs * Ca * (1 + Real.log e'.N) * e'.fsup T * 4 ^ bt / r (clockTime gr jt) ^ 2 := by
    rw [hKb]; ring
  linarith

end Anderson2D.Variation
