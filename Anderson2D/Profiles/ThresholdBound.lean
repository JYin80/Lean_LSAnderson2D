module

public import Anderson2D.Profiles.GridLines
public import Anderson2D.Profiles.TerminalTerms
public import Anderson2D.Profiles.CentroidTerms
public import Anderson2D.Profiles.MiddleRows
public import Anderson2D.Profiles.MovingThreshold
public import Anderson2D.Profiles.ScoreErrors

/-!
# The moving threshold, (42.18)

The ladder of thresholds `r_k = 2^{h_v} 2^{b(s)} ℬ^{-D_v k}` of §42.4.3 and the bound (42.18) with
its extension: the selected aggregate variations at the sphere test `X'_{m,y}`, integrated against
events on the clock grid, are bounded by the terminal comparison, the selected centroids,
`ℬ^{-P_err}` and `o_{n_cp}(1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- The ladder `r_k(s) = 2^{h_v} 2^{b(s)} ℬ^{−D_v k}` of §42.4.3. -/
def ladderCurve (C₄ K Dv : ℝ) (b : ℝ → ℕ) (k : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ threshIdx C₄ K * 2 ^ b s * boxScale K ^ (-(Dv * k))

section Kernel

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The chord coordinates are continuous. -/
private theorem tb_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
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
private theorem tb_lam_cont {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := tb_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

omit [NeZero N] in
/-- `λ_R(x − y) = λ_R(y − x)`. -/
private theorem tb_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
/-- `0 ≤ λ_R ≤ 4c_R²/R²`. -/
private theorem tb_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x − y) = 1`. -/
private theorem tb_lam_int2 {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [tb_lam_symm R x]
  exact sphereLam_integral N hR x

omit [NeZero N] in
private theorem tb_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

omit [NeZero N] in
private theorem tb_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem tb_kerP (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := tb_box_finite N
  induction n with
  | zero =>
    refine ⟨(tb_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := tb_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using tb_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((tb_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (tb_box_meas N) fun y _ =>
          mul_nonneg (tb_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((tb_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (tb_lam_bound hR x y).1]
              exact (tb_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (tb_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (tb_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((tb_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tb_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (tb_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (tb_lam_bound hR x y).1 (tb_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, tb_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((tb_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tb_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (tb_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (tb_lam_bound hR x r.2).1 (tb_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact tb_lam_int2 hR x

/-- `P_n` has unit mass in its first variable. -/
private theorem tb_kerP_left (n : ℕ) (z : ℝ × ℝ) : ∫ x in torusBox N, kerP N n x z = 1 := by
  have := tb_box_finite N
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    obtain ⟨hm, hb, -⟩ := tb_kerP (N := N) n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hint : Integrable (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
        (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((tb_lam_cont hR).measurable.mul
          (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      · change ‖sphereLam N (2 ^ (n + 1)) r.1 r.2 * kerP N n r.2 z‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tb_lam_bound hR r.1 r.2).1
          (hb r.2 z).1)]
        exact mul_le_mul (tb_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
          (le_trans (tb_lam_bound hR r.1 r.2).1 (tb_lam_bound hR r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

end Kernel

section Dens

variable {N : ℕ} [NeZero N]

/-- The chord coordinates are `N`-periodic in the first coordinate. -/
private theorem tb_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The chord coordinates are `N`-periodic in the second coordinate. -/
private theorem tb_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `P_n(z, ·)` is `N`-periodic in each coordinate of its second variable. -/
private theorem tb_kerP_per (n : ℕ) (z : ℝ × ℝ) (a b : ℝ) :
    kerP N n z (a + N, b) = kerP N n z (a, b) ∧ kerP N n z (a, b + N) = kerP N n z (a, b) := by
  induction n generalizing z with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [kerP, sphereLam, lamRaw, tb_chordVec_add_fst]
    · simp only [kerP, sphereLam, lamRaw, tb_chordVec_add_snd]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a + N, b) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).1]
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b + N) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).2]

/-- Reflected integral of a periodic function over one period. -/
private theorem tb_ico_flip {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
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
private theorem tb_integrableOn_box {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : IntegrableOn f (torusBox N) := by
  have := tb_box_finite N
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

omit [NeZero N] in
/-- The integral over `[0, N)²` of `g (y − x)` for `N`-periodic `g` is `∫ g`. -/
private theorem tb_box_flip {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (y - x)) (torusBox N) :=
    tb_integrableOn_box (hm.comp (measurable_const.sub measurable_id)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := tb_integrableOn_box hm hB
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
        exact tb_ico_flip hN (fun b => g (y.1 - a, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        tb_ico_flip hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

omit [NeZero N] in
/-- A density of the torus is bounded in absolute value. -/
private theorem tb_dens_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) :
    |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
/-- The mass of the reflected density. -/
private theorem tb_dens_flip {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = 1 := by
  rw [tb_box_flip hg.meas (tb_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

/-- The convolved integrand is jointly measurable. -/
private theorem tb_conv_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      g (r.1.1 - r.2) * kerP N n r.2 r.1.2 :=
  (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
    ((tb_kerP (N := N) n).1.comp (measurable_snd.prodMk measurable_fst.snd))

/-- The kernel `G_{n,y}` is a density of the torus with the same sup bound. -/
private theorem tb_gKer_density {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) : TorusDensity N C₀ L (gKer N n g y) := by
  have hfin := tb_box_finite N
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
    · exact tb_dens_flip hg y
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := tb_kerP (N := N) n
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
      tb_integrableOn_box ((hg.meas.comp (measurable_const.sub measurable_id)).mul
        (hkm.comp (measurable_id.prodMk measurable_const)))
        (B := C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4))
        fun z => by rw [abs_of_nonneg (hB z x).1]; exact (hB z x).2
    refine ⟨hmeas, fun x => setIntegral_nonneg (tb_box_meas N) fun z _ => (hB z x).1, fun x => ?_,
      fun x => ?_, ?_⟩
    · show ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
      calc ∫ z in torusBox N, g (y - z) * kerP N n z x
          ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
            refine setIntegral_mono_on (hintz x) ?_ (tb_box_meas N) fun z _ =>
              mul_le_mul_of_nonneg_right (hg.le _) (hkb z x).1
            refine Integrable.const_mul ?_ _
            exact tb_integrableOn_box (hkm.comp (measurable_id.prodMk measurable_const))
              (B := sphereC N 1 ^ 2 * 4) fun z => by
                rw [abs_of_nonneg (hkb z x).1]; exact (hkb z x).2
        _ = C₀ / L ^ 2 := by rw [integral_const_mul, tb_kerP_left, mul_one]
    · refine ⟨?_, ?_⟩
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + ((N : ℝ), 0)) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (tb_kerP_per (N := N) n z x.1 x.2).1
        have e : x + ((N : ℝ), 0) = (x.1 + N, x.2) := by ext <;> simp
        rw [e, this]
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + (0, (N : ℝ))) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (tb_kerP_per (N := N) n z x.1 x.2).2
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
      exact tb_dens_flip hg y

/-- `G_{n,y}(x)` is jointly measurable in `(y, x)`. -/
private theorem tb_gKer_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g q.1 q.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    exact ((tb_conv_meas hg n).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

end Dens

section MartLayer

open Anderson2D.Clock ProbabilityTheory

variable {m n : ℕ}

/-- The seed of a node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem tb_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of a step before node `j` is measurable with respect to the past of node `j`. -/
private theorem tb_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (tb_seed_meas (Nat.succ_le_of_lt h)))

/-- The event `{a ∈ A_i}` with `i ≤ j` belongs to the past of node `j`. -/
private theorem tb_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    tb_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift `y_j(a)` as a sum over the steps before node `j`. -/
private theorem tb_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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
private theorem tb_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => tb_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (tb_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (tb_coin_meas hij a (measurableSet_singleton true)).inter
    (tb_mem_rung_meas hij.le a).compl

/-- The node times are nondecreasing. -/
private theorem tb_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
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
private theorem tb_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (tb_time_mono g (Nat.le_succ k))

end MartLayer

section Unitary

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The rows of a unitary matrix are orthonormal. -/
private theorem tb_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    ∑ l, S a l * conj (S c l) = if a = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) a) c
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The columns of a unitary matrix are orthonormal. -/
private theorem tb_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (l m : κ) :
    ∑ k, conj (S k l) * S k m = if l = m then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) l) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `Σ_c |S_ac|² = 1`. -/
private theorem tb_row_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    ∑ c, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (tb_row hS a a)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `Σ_a |S_ac|² = 1`. -/
private theorem tb_col_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    ∑ a, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (tb_col hS c c)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `ϖ_a = Σ_{c ≠ a} |S_ac|²`. -/
private theorem tb_cAp_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    cAp S a = ∑ c ∈ Finset.univ.erase a, ‖S a c‖ ^ 2 := by
  have h := tb_row_norm hS a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [cAp]
  linarith

/-- `ϖ_c = Σ_{a ≠ c} |S_ac|²`. -/
private theorem tb_cAp_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    cAp S c = ∑ a ∈ Finset.univ.erase c, ‖S a c‖ ^ 2 := by
  have h := tb_col_norm hS c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
  rw [cAp]
  linarith

/-- `0 ≤ ϖ_a`. -/
private theorem tb_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    0 ≤ cAp S a := by
  rw [tb_cAp_row hS]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype κ] [DecidableEq κ] in
/-- `ϖ_a ≤ 1`. -/
private theorem tb_cAp_le_one (S : Matrix κ κ ℂ) (a : κ) : cAp S a ≤ 1 := by
  rw [cAp]
  nlinarith [sq_nonneg ‖S a a‖]

/-- `|S_ac|² ≤ ϖ_a` for `c ≠ a`. -/
private theorem tb_sq_le_cAp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S a c‖ ^ 2 ≤ cAp S a := by
  rw [tb_cAp_row hS]
  exact Finset.single_le_sum (f := fun c => ‖S a c‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

/-- `|S_ca|² ≤ ϖ_a` for `c ≠ a`. -/
private theorem tb_sq_le_cAp' {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S c a‖ ^ 2 ≤ cAp S a := by
  rw [tb_cAp_col hS]
  exact Finset.single_le_sum (f := fun c => ‖S c a‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

end Unitary

section PhysState

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- `t_x ≥ τ`. -/
private theorem tb_copyT_ge {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (Site N × Fin ncp))
    (x : Site N) : τ ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- The state is unitary and symmetric when the argument is invertible and `σ ≥ 0`. -/
private theorem tb_state_unitary {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {y : Site N × Fin ncp → ℝ} {E : ℝ}
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState H σ τ A y E)ᵀ = physCopyState H σ τ A y E := by
  have hH' : (physHam H σ A y)ᵀ = physHam H σ A y := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (hτ0.le.trans (tb_copyT_ge hτ1 A x))
  exact ⟨scatMatrix_mem_unitaryGroup hH' ha E hinv, scatMatrix_transpose hH' _ E 0⟩

end PhysState

section Func

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `d_a = Σ_l |S_al|² ‖X_l − X_a‖²` for unitary `S`. -/
private theorem tb_cRowE_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [cRowE, ← (variations_le hS X).1 a, rowEn]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : a = l
  · subst h; simp
  · simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, norm_sub_rev (X a) (X l)]

/-- `d_a = Σ_{l ≠ a} |S_al|² ‖X_l − X_a‖²`. -/
private theorem tb_cRowE_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [tb_cRowE_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

/-- `0 ≤ d_a`. -/
private theorem tb_cRowE_nonneg (S : Matrix κ κ ℂ) (X : κ → F) (a : κ) : 0 ≤ cRowE S X a :=
  Finset.sum_nonneg fun _ _ => by unfold vecYsq; positivity

/-- `D_a = Σ_l |S_al|² (X_l − X_a)` for unitary `S`. -/
private theorem tb_vecD_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ) :
    vecD S X a = ∑ l, ‖S a l‖ ^ 2 • (X l - X a) := by
  have hre : ∀ l, (S a l * conj (S a l)).re = ‖S a l‖ ^ 2 := fun l => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [vecD, vecY, ite_true, hre, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    tb_row_norm hS a, one_smul]

/-- `D_a = Σ_{l ≠ a} |S_al|² (X_l − X_a)`. -/
private theorem tb_vecD_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : vecD S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 • (X l - X a) := by
  rw [tb_vecD_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

omit [Fintype κ] [DecidableEq κ] [InnerProductSpace ℝ F] in
/-- `‖X_l − X_a‖ ≤ √B` from `‖X_l − X_a‖² ≤ B`. -/
private theorem tb_norm_le_sqrt {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B)
    (l a : κ) : ‖X l - X a‖ ≤ Real.sqrt B := by
  have := Real.abs_le_sqrt (hB l a)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- `|D_a| ≤ √B ϖ_a` when all pairwise squared distances are at most `B`. -/
private theorem tb_vecD_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : ‖vecD S X a‖ ≤ Real.sqrt B * cAp S a := by
  rw [tb_vecD_erase hS, tb_cAp_row hS, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (tb_norm_le_sqrt hB l a) (sq_nonneg _)

/-- `d_a ≤ B ϖ_a` when all pairwise squared distances are at most `B`. -/
private theorem tb_cRowE_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : cRowE S X a ≤ B * cAp S a := by
  rw [tb_cRowE_erase hS, tb_cAp_row hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB l a) (sq_nonneg _)

/-- `Σ_a d̂_a ≤ |κ| B` for unitary `S` when all pairwise squared distances are at most `B`. -/
private theorem tb_bound_dg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) : 0 ≤ ∑ a, cRowE S X a ∧
      ∑ a, cRowE S X a ≤ Fintype.card κ * B := by
  refine ⟨Finset.sum_nonneg fun a _ => tb_cRowE_nonneg S X a, ?_⟩
  calc ∑ a, cRowE S X a ≤ ∑ _a : κ, B := Finset.sum_le_sum fun a _ => by
        have h0 : 0 ≤ B := by have := hB a a; simpa using this
        have := tb_cRowE_le hS hB a
        have h1 := tb_cAp_le_one S a
        nlinarith [tb_cAp_nonneg hS a]
    _ = _ := by simp

/-- `0 ≤ V₀(θ) ≤ |κ| B` for unitary `S`, `θ ∈ [0, 1]`. -/
private theorem tb_bound_V0 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV0 𝒜 S X θ ∧ scoreV0 𝒜 S X θ ≤ Fintype.card κ * B := by
  have hterm : ∀ a, 0 ≤ θ a * ‖vecD S X a‖ ^ 2 / cAp S a ∧
      θ a * ‖vecD S X a‖ ^ 2 / cAp S a ≤ B := by
    intro a
    have hB0 : 0 ≤ B := by have := hB a a; simpa using this
    have hap := tb_cAp_nonneg hS a
    refine ⟨div_nonneg (mul_nonneg (hθ a).1 (sq_nonneg _)) hap, ?_⟩
    rcases hap.eq_or_lt with h | h
    · rw [← h, div_zero]; exact hB0
    · rw [div_le_iff₀ h]
      have hD := tb_vecD_le hS hB a
      have h2 : ‖vecD S X a‖ ^ 2 ≤ B * cAp S a ^ 2 := by
        calc ‖vecD S X a‖ ^ 2 ≤ (Real.sqrt B * cAp S a) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hD 2
          _ = B * cAp S a ^ 2 := by rw [mul_pow, Real.sq_sqrt hB0]
      have h1 := tb_cAp_le_one S a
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
private theorem tb_cH_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    0 ≤ cH S a c ∧ cH S a c ≤ 1 := by
  have hu : 0 ≤ cU S a c :=
    div_nonneg (sq_nonneg _) (mul_nonneg (tb_cAp_nonneg hS a) (tb_cAp_nonneg hS c))
  unfold cH
  refine ⟨div_nonneg hu (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- `0 ≤ V₁^∧(θ) ≤ |κ| B` for unitary `S`, `θ ∈ [0, 1]`. -/
private theorem tb_bound_V1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV1and 𝒜 S X θ ∧ scoreV1and 𝒜 S X θ ≤ Fintype.card κ * B := by
  have hY : ∀ a c, 0 ≤ vecYsq S X a c := fun a c => by unfold vecYsq; positivity
  have hterm : ∀ a c, 0 ≤ θ a * θ c * cH S a c * vecYsq S X a c ∧
      θ a * θ c * cH S a c * vecYsq S X a c ≤ vecYsq S X a c := fun a c => by
    have h1 := tb_cH_mem hS a c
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
    _ ≤ _ := (tb_bound_dg hS hB).2

end Func

section Meas

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Q : Type*} [MeasurableSpace Q]

private theorem tb_vecY1_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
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

private theorem tb_vecY2_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => (vecY (S p) (X p) i k).2 := by
  have h2 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).im :=
    fun l => Complex.measurable_im.comp
      ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  exact Finset.measurable_sum _ fun l _ => (h2 l).smul (hX l)

private theorem tb_vecYsq_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => vecYsq (S p) (X p) i k :=
  ((tb_vecY1_meas hS hX i k).norm.pow_const 2).add ((tb_vecY2_meas hS hX i k).norm.pow_const 2)

private theorem tb_cAp_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a : κ) : Measurable fun p => cAp (S p) a :=
  measurable_const.sub ((hS a a).norm.pow_const 2)

private theorem tb_cH_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a c : κ) : Measurable fun p => cH (S p) a c := by
  have hU : Measurable fun p => cU (S p) a c :=
    ((hS a c).norm.pow_const 2).div ((tb_cAp_meas hS a).mul (tb_cAp_meas hS c))
  unfold cH
  exact hU.div (measurable_const.add hU)

private theorem tb_V0_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => scoreV0 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV0
  refine Finset.measurable_sum _ fun a _ => ?_
  have hD : Measurable fun p => ‖vecD (S p) (X p) a‖ := (tb_vecY1_meas hS hX a a).norm
  exact ((hθ a).mul (hD.pow_const 2)).div (tb_cAp_meas hS a)

end Meas

section Sph

/-- `x ↦ f_{R,x}(i)` is continuous. -/
private theorem tb_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := tb_chordVec_cont N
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
private theorem tb_state_cases {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det ∧
      physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ) ∨
      physCopyState H σ τ A y E = 1 := by
  by_cases hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det
  · exact Or.inl ⟨hinv, (tb_state_unitary hH hσ hτ0 hτ1 hinv).1⟩
  · refine Or.inr ?_
    rw [physCopyState, scatMatrix, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hinv]
    simp

end Dich

section Avg

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The torus box is measurable. -/
private theorem tb_torusBox_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- Two points of the sphere data are at squared distance at most `64`. -/
private theorem tb_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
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
private theorem tb_bumpLaw_fin (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := by
    by_cases hw : w = 0
    · simp only [hw, div_zero]; exact integrable_zero _ _ _
    · exact (hi.comp_div hw).div_const w
  exact isFiniteMeasure_withDensity_ofReal hi'.2

/-- The cell law of Lemma 24 is a finite measure. -/
private theorem tb_cell_fin (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) :
    IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have hb : ∀ w, IsFiniteMeasure (bumpLaw w) := tb_bumpLaw_fin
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
private theorem tb_law_marks (e : Experiment) :
    ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := by
  have := tb_cell_fin e.χ e.M e.D₁ e.D₂ e.Db e.cc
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
private theorem tb_arg_cont (e : Experiment) (A : Finset (Fin e.m)) {X : Type*}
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
private theorem tb_state_meas (e : Experiment) (A : Finset (Fin e.m)) (i k : Site e.N)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → e.Sample} {g : X → Fin e.m → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Measurable fun p : X => e.state (f p) A (g p) i k := by
  have hM := tb_arg_cont e A hf hg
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
private theorem tb_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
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
    (tb_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (tb_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

/-- The functions of the entries used for the scores are measurable. -/
private theorem tb_entry_meas {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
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
private theorem tb_copyMatrix_meas {Q : Type*} [MeasurableSpace Q] {ι : Type*} [Fintype ι]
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
private theorem tb_torusHam_symm (N : ℕ) [NeZero N] (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  have h := physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)
  simpa [physHam] using h
end WY

section WY2

open Anderson2D.Clock

/-- The state of every closure pattern is unitary when the strengths are nonnegative. -/
private theorem tb_state_unit (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    e.state w A y' ∈ unitaryGroup (Site e.N) ℂ := by
  rcases tb_state_cases (tb_torusHam_symm e.N w.1) hσ hτ0 hτ1.le (E := e.cc.E)
    (e.closed A) (y' ∘ e.lab) with ⟨-, h⟩ | h
  · exact h
  · show physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (y' ∘ e.lab) e.cc.E ∈ _
    rw [h]; exact one_mem _

end WY2

section Scores

open scoped Classical in
/-- The grid scores lie in `[0, 1]` for `C₅ ≥ 0`. -/
private theorem tb_score_mem (e : Experiment) {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ}
    (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (ω : e.GridΩ ng) (k : ℕ) (i : Site e.N) :
    0 ≤ e.gridScore gr C₅ r ω k i ∧ e.gridScore gr C₅ r ω k i ≤ 1 := by
  unfold Experiment.gridScore
  split_ifs with h
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have hle : Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.nodeS ω k') i) k ≤ k := Nat.findGreatest_le k
    have := mul_nonneg hC₅ (sub_nonneg.2 (tb_time_mono gr hle))
    linarith
  · exact ⟨le_rfl, zero_le_one⟩

/-- The physical mean squared step `e_i` at node `k` is measurable on the grid space. -/
private theorem tb_physE_meas (e : Experiment) {ng : ℕ} (k : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.physE (e.nodeS ω k) i := by
  refine tb_grid_meas e (n := ng) (G := fun w A y' => e.physE (e.state w A y') i)
    (fun A => ?_) k
  have hS : ∀ a c, Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 a c :=
    fun a c => tb_state_meas e A a c (f := Prod.fst) (g := Prod.snd) continuous_fst
      continuous_snd
  have := tb_entry_meas hS
  unfold Experiment.physE
  exact (this.2.1 i).div (this.1 i)

open scoped Classical in
/-- The grid scores at node `k` are measurable on the grid space. -/
private theorem tb_score_meas (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ)
    (r : ℝ → ℝ) (k : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.gridScore gr C₅ r ω k i := by
  have hB : ∀ k' ≤ k, MeasurableSet {ω : e.GridΩ ng | r (clockTime gr k') ^ 2 ≤
      e.physE (e.nodeS ω k') i} := fun k' _ =>
    measurableSet_le measurable_const (tb_physE_meas e k' i)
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

section GridMeas

/-- A function selected by a finite set with measurable membership events is measurable. -/
private theorem tb_select {Q : Type*} [MeasurableSpace Q] {α : Type*} [Finite α]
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
private theorem tb_active_meas (e : Experiment) {ng : ℕ} (k : ℕ) (a : CopyIdx (Site e.N) e.ncp) :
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
      measurable_snd (gridPast_le k _ (tb_mem_rung_meas (n := ng) (m := e.m) le_rfl
        (e.lab (x, k₀))))
    have : {ω : e.GridΩ ng | (x, some k₀) ∈ activeCopies
        (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k)} =
        {ω | ω.1.2 x ≠ 0} ∩ {ω | e.lab (x, k₀) ∈ clockRung ω.2 k}ᶜ := by
      ext ω
      simp [activeCopies, Experiment.nodeA, Experiment.closed]
    rw [this]
    exact h1.inter h2.compl

/-- The entries of the copy matrix at node `k` are measurable on the grid space. -/
private theorem tb_Sh_meas (e : Experiment) {ng : ℕ} (k : ℕ) (a c : CopyIdx (Site e.N) e.ncp) :
    Measurable fun ω : e.GridΩ ng => copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k) a c :=
  tb_grid_meas e (n := ng) (G := fun w A y' => copyMatrix e.τ (e.closed A) (e.state w A y') a c)
    (fun A => tb_copyMatrix_meas e.τ (e.closed A) (fun i k => tb_state_meas e A i k
      (f := Prod.fst) (g := Prod.snd) continuous_fst continuous_snd) a c) k

end GridMeas

section Integrate

/-- Almost every grid sample has nonnegative strengths. -/
private theorem tb_ae_nonneg (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ x, 0 ≤ ω.1.2 x := by
  have hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := (tb_law_marks e).mono fun w hw x => by
    rcases hw x with h | h <;> rw [h]
    exact (Real.exp_pos _).le
  have hgl : e.gridLaw hν gr =
      e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
  rw [hgl]
  exact Measure.quasiMeasurePreserving_fst.ae hlaw

/-- The grid law is finite when the law of the sample is. -/
private theorem tb_gridLaw_fin (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [IsFiniteMeasure e.law] {ng : ℕ} (gr : GridNodes ng) : IsFiniteMeasure (e.gridLaw hν gr) := by
  have hgl : e.gridLaw hν gr =
      e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
  rw [hgl]
  infer_instance

/-- The grid law is s-finite when the law of the sample is finite. -/
private theorem tb_gridLaw_sfin (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [IsFiniteMeasure e.law] {ng : ℕ} (gr : GridNodes ng) : SFinite (e.gridLaw hν gr) := by
  have := tb_gridLaw_fin e gr
  exact @instSFiniteOfSigmaFinite _ _ _ (IsFiniteMeasure.toSigmaFinite _)

/-- A measurable function on the box times the grid space that is bounded at the samples with
nonnegative strengths is integrable. -/
private theorem tb_P_int (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [IsFiniteMeasure e.law] {ng : ℕ} (gr : GridNodes ng)
    {f : (ℝ × ℝ) × e.GridΩ ng → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ y, |f (y, ω)| ≤ C) :
    Integrable f ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  haveI := tb_box_finite e.N
  haveI := tb_gridLaw_fin e gr
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
    (ν := e.gridLaw hν gr)).ae (tb_ae_nonneg e gr)] with p hp
  rw [Real.norm_eq_abs]
  exact hb p.2 hp p.1

/-- The restriction to a measurable family of events is measurable. -/
private theorem tb_ind_meas {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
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
private theorem tb_ind_abs {Y : Type*} (s : Set Y) (H : Y → ℝ) (ω : Y) :
    |s.indicator H ω| ≤ |H ω| := by
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω, abs_zero]; exact abs_nonneg _

/-- The centre average as an integral over the box times the grid space. -/
private theorem tb_cAvg_eq (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    [IsFiniteMeasure e.law] {ng : ℕ}
    (gr : GridNodes ng) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)} {H : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hI : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator (H p.1) p.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    e.cAvg hν gr 𝒜 H = ((e.N : ℝ) ^ 2)⁻¹ *
      ∫ p, (𝒜 p.1).indicator (H p.1) p.2
        ∂(volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr) := by
  haveI := tb_gridLaw_sfin e gr
  unfold Experiment.cAvg
  rw [integral_prod _ hI]

end Integrate

section ScoreMeas

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {Q : Type*} [MeasurableSpace Q]

/-- `P̂_ba` is measurable in a parameter on which the entries depend measurably. -/
private theorem tb_cP_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (b a : κ) : Measurable fun p => cP (S p) b a :=
  ((hS b a).norm.pow_const 2).div (tb_cAp_meas hS b)

/-- `û_ab` is measurable in a parameter on which the entries depend measurably. -/
private theorem tb_cU_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a b : κ) : Measurable fun p => cU (S p) a b :=
  ((hS a b).norm.pow_const 2).div ((tb_cAp_meas hS a).mul (tb_cAp_meas hS b))

/-- `V_*(θ)` is measurable in the parameter. -/
private theorem tb_Vst_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a) (𝒜 : Finset κ) :
    Measurable fun p => scoreVstar 𝒜 (S p) (X p) (θ p) := by
  unfold scoreVstar
  refine (tb_V0_meas hS hX hθ 𝒜).add
    (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_)
  have hD : Measurable fun p => ‖vecD (S p) (X p) b‖ := (tb_vecY1_meas hS hX b b).norm
  exact (((hθ a).mul (tb_cP_meas hS b a)).mul (hD.pow_const 2)).div (tb_cAp_meas hS b)

/-- `V₁^∨(θ)` is measurable in the parameter. -/
private theorem tb_V1o_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a) (𝒜 : Finset κ) :
    Measurable fun p => scoreV1or 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV1or
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
    ((hθ a).mul (tb_cH_meas hS a c)).mul (tb_vecYsq_meas hS hX a c)

/-- `V₊(θ)` is measurable in the parameter. -/
private theorem tb_Vp_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a) (𝒜 : Finset κ) :
    Measurable fun p => scoreVplus 𝒜 (S p) (X p) (θ p) := by
  unfold scoreVplus
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    Finset.measurable_sum _ fun c _ => ?_
  have hu := tb_cU_meas hS a b
  have hv := tb_cU_meas hS b c
  exact ((((hθ a).mul (hθ c)).mul (tb_cAp_meas hS b)).mul
    ((hu.mul hv).div ((measurable_const.add hu).add hv))).mul (tb_vecYsq_meas hS hX a c)

end ScoreMeas

section ScoreBounds

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [DecidableEq κ] in
/-- A sum of terms in `[0, B]` over a set of labels lies in `[0, |κ| B]`. -/
private theorem tb_sum_bd {s : Finset κ} {t : κ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ x ∈ s, 0 ≤ t x ∧ t x ≤ B) :
    0 ≤ ∑ x ∈ s, t x ∧ ∑ x ∈ s, t x ≤ Fintype.card κ * B := by
  refine ⟨Finset.sum_nonneg fun x hx => (ht x hx).1, ?_⟩
  calc ∑ x ∈ s, t x ≤ ∑ _x ∈ s, B := Finset.sum_le_sum fun x hx => (ht x hx).2
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card κ * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hB

/-- `0 ≤ P̂_ba ≤ 1` for `a ≠ b` at unitary `S`. -/
private theorem tb_cP_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a b : κ} (h : a ≠ b) :
    0 ≤ cP S b a ∧ cP S b a ≤ 1 := by
  have hap := tb_cAp_nonneg hS b
  refine ⟨div_nonneg (sq_nonneg _) hap, ?_⟩
  rcases hap.eq_or_lt with h0 | h0
  · rw [cP, ← h0, div_zero]; exact zero_le_one
  · rw [cP, div_le_one h0]; exact tb_sq_le_cAp hS h

/-- `0 ≤ |D̂_b|²/ϖ_b ≤ B` at unitary `S` when all pairwise squared distances are at most `B`. -/
private theorem tb_D_ratio {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (b : κ) :
    0 ≤ ‖vecD S X b‖ ^ 2 / cAp S b ∧ ‖vecD S X b‖ ^ 2 / cAp S b ≤ B := by
  have hB0 : 0 ≤ B := by have := hB b b; simpa using this
  have hap := tb_cAp_nonneg hS b
  refine ⟨div_nonneg (sq_nonneg _) hap, ?_⟩
  rcases hap.eq_or_lt with h | h
  · rw [← h, div_zero]; exact hB0
  · rw [div_le_iff₀ h]
    have hD := tb_vecD_le hS hB b
    have h2 : ‖vecD S X b‖ ^ 2 ≤ B * cAp S b ^ 2 := by
      calc ‖vecD S X b‖ ^ 2 ≤ (Real.sqrt B * cAp S b) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hD 2
        _ = B * cAp S b ^ 2 := by rw [mul_pow, Real.sq_sqrt hB0]
    have h1 := tb_cAp_le_one S b
    nlinarith [mul_nonneg hB0 h.le]

/-- `0 ≤ |Ŷ_ac|² ≤ B` at unitary `S`. -/
private theorem tb_Ysq_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a c : κ) :
    0 ≤ vecYsq S X a c ∧ vecYsq S X a c ≤ B := by
  have hY : ∀ c, 0 ≤ vecYsq S X a c := fun c => by unfold vecYsq; positivity
  refine ⟨hY c, ?_⟩
  have h1 : vecYsq S X a c ≤ cRowE S X a :=
    Finset.single_le_sum (f := fun c => vecYsq S X a c) (fun c _ => hY c) (Finset.mem_univ c)
  have h2 := tb_cRowE_le hS hB a
  have hB0 : 0 ≤ B := by have := hB a a; simpa using this
  nlinarith [tb_cAp_le_one S a]

/-- `0 ≤ V_*(θ) ≤ |κ| B + |κ|² B` at unitary `S`, `θ ∈ [0, 1]`. -/
private theorem tb_bound_Vst {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (𝒜 : Finset κ) :
    0 ≤ scoreVstar 𝒜 S X θ ∧
      scoreVstar 𝒜 S X θ ≤ Fintype.card κ * B + Fintype.card κ * (Fintype.card κ * B) := by
  have h0 := tb_bound_V0 hS hB hθ 𝒜
  have hin : ∀ a ∈ 𝒜, 0 ≤ ∑ b ∈ 𝒜.erase a, θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b ∧
      ∑ b ∈ 𝒜.erase a, θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b ≤
        Fintype.card κ * B := fun a _ => by
    refine tb_sum_bd hB0 fun b hb => ?_
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have hP := tb_cP_mem hS hab
    have hD := tb_D_ratio hS hB b
    have ha := hθ a
    rw [mul_div_assoc]
    have hp : 0 ≤ θ a * cP S b a := mul_nonneg ha.1 hP.1
    have hp1 : θ a * cP S b a ≤ 1 := by nlinarith
    exact ⟨mul_nonneg hp hD.1, by nlinarith⟩
  have h2 := tb_sum_bd (mul_nonneg (Nat.cast_nonneg _) hB0) hin
  unfold scoreVstar
  exact ⟨add_nonneg h0.1 h2.1, add_le_add h0.2 h2.2⟩

/-- `0 ≤ V₁^∨(θ) ≤ |κ|² B` at unitary `S`, `θ ∈ [0, 1]`. -/
private theorem tb_bound_V1o {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (𝒜 : Finset κ) :
    0 ≤ scoreV1or 𝒜 S X θ ∧ scoreV1or 𝒜 S X θ ≤ Fintype.card κ * (Fintype.card κ * B) := by
  unfold scoreV1or
  refine tb_sum_bd (mul_nonneg (Nat.cast_nonneg _) hB0) fun a _ =>
    tb_sum_bd hB0 fun c _ => ?_
  have hH := tb_cH_mem hS a c
  have hY := tb_Ysq_le hS hB a c
  have ha := hθ a
  have hp : 0 ≤ θ a * cH S a c := mul_nonneg ha.1 hH.1
  have hp1 : θ a * cH S a c ≤ 1 := by nlinarith
  exact ⟨mul_nonneg hp hY.1, by nlinarith⟩

/-- `0 ≤ ϖ_b û_ab û_bc/(1 + û_ab + û_bc) ≤ 1` for `b ≠ c` at unitary `S`. -/
private theorem tb_tri_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a b c : κ}
    (hbc : b ≠ c) :
    0 ≤ cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) ∧
      cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) ≤ 1 := by
  have hu : 0 ≤ cU S a b :=
    div_nonneg (sq_nonneg _) (mul_nonneg (tb_cAp_nonneg hS a) (tb_cAp_nonneg hS b))
  have hv : 0 ≤ cU S b c :=
    div_nonneg (sq_nonneg _) (mul_nonneg (tb_cAp_nonneg hS b) (tb_cAp_nonneg hS c))
  have hb := tb_cAp_nonneg hS b
  have hden : 0 < 1 + cU S a b + cU S b c := by linarith
  have hq : 0 ≤ cU S a b * cU S b c / (1 + cU S a b + cU S b c) :=
    div_nonneg (mul_nonneg hu hv) hden.le
  have hqv : cU S a b * cU S b c / (1 + cU S a b + cU S b c) ≤ cU S b c := by
    rw [div_le_iff₀ hden]; nlinarith
  have hbv : cAp S b * cU S b c ≤ 1 := by
    have hc := tb_cAp_nonneg hS c
    unfold cU
    rcases (mul_nonneg hb hc).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, mul_zero]; exact zero_le_one
    · have hb' : 0 < cAp S b := by
        rcases hb.eq_or_lt with h | h
        · rw [← h, zero_mul] at h0; exact absurd h0 (lt_irrefl 0)
        · exact h
      have hc' : 0 < cAp S c := by
        rcases hc.eq_or_lt with h | h
        · rw [← h, mul_zero] at h0; exact absurd h0 (lt_irrefl 0)
        · exact h
      have hsq := tb_sq_le_cAp' hS hbc
      rw [mul_div_assoc', div_le_one h0]
      nlinarith
  exact ⟨mul_nonneg hb hq, (mul_le_mul_of_nonneg_left hqv hb).trans hbv⟩

/-- `0 ≤ V₊(θ) ≤ |κ|³ B` at unitary `S`, `θ ∈ [0, 1]`. -/
private theorem tb_bound_Vp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (𝒜 : Finset κ) :
    0 ≤ scoreVplus 𝒜 S X θ ∧
      scoreVplus 𝒜 S X θ ≤ Fintype.card κ * (Fintype.card κ * (Fintype.card κ * B)) := by
  have hcB : 0 ≤ (Fintype.card κ : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
  unfold scoreVplus
  refine tb_sum_bd (mul_nonneg (Nat.cast_nonneg _) hcB) fun a _ =>
    tb_sum_bd hcB fun b _ => tb_sum_bd hB0 fun c hc => ?_
  have hbc : b ≠ c := (Finset.ne_of_mem_erase hc).symm
  have hT := tb_tri_mem hS (a := a) hbc
  have hY := tb_Ysq_le hS hB a c
  have ha := hθ a
  have hc' := hθ c
  have e1 : θ a * θ c * cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) *
      vecYsq S X a c = (θ a * θ c) * (cAp S b * (cU S a b * cU S b c /
        (1 + cU S a b + cU S b c))) * vecYsq S X a c := by ring
  rw [e1]
  have hp : 0 ≤ θ a * θ c := mul_nonneg ha.1 hc'.1
  have hp1 : θ a * θ c ≤ 1 := by nlinarith
  have hq : 0 ≤ θ a * θ c * (cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c))) :=
    mul_nonneg hp hT.1
  have hq1 : θ a * θ c * (cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c))) ≤ 1 := by
    nlinarith [hT.1, hT.2]
  exact ⟨mul_nonneg hq hY.1, by nlinarith⟩

/-- `V₀(θ) ≤ V_*(θ)` at unitary `S`, `θ ≥ 0`. -/
private theorem tb_V0_le_Vst {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a) (𝒜 : Finset κ) : scoreV0 𝒜 S X θ ≤ scoreVstar 𝒜 S X θ := by
  unfold scoreVstar
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b hb => ?_)
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  exact div_nonneg (mul_nonneg (mul_nonneg (hθ a) (tb_cP_mem hS hab).1) (sq_nonneg _))
    (tb_cAp_nonneg hS b)

end ScoreBounds


section TestAt

variable {N : ℕ} [NeZero N]

/-- A bounded measurable function times a density of the torus is integrable over the box. -/
private theorem tb_tI_int {C₀ L : ℝ} {G : ℝ × ℝ → ℝ} (hG : TorusDensity N C₀ L G)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) :
    Integrable (fun x => G x * f x) (volume.restrict (torusBox N)) := by
  haveI := tb_box_finite N
  refine Integrable.of_bound (hG.meas.mul hf).aestronglyMeasurable (C₀ / L ^ 2 * K)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.nonneg x)]
  exact mul_le_mul (hG.le x) (hK x) (abs_nonneg _) ((hG.nonneg x).trans (hG.le x))

/-- A nonnegative combination of bounded measurable functions has a nonnegative average against
a density of the torus. -/
private theorem tb_tA_comb {C₀ L : ℝ} {G : ℝ × ℝ → ℝ} (hG : TorusDensity N C₀ L G) {m : ℕ}
    (f : Fin m → ℝ × ℝ → ℝ) (hf : ∀ i, Measurable (f i)) (K : Fin m → ℝ)
    (hK : ∀ i x, |f i x| ≤ K i) (a : Fin m → ℝ) (hle : ∀ x, 0 ≤ ∑ i, a i * f i x) :
    0 ≤ ∑ i, a i * ∫ x in torusBox N, G x * f i x := by
  have hI : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun x => a i * (G x * f i x)) (volume.restrict (torusBox N)) :=
    fun i _ => (tb_tI_int hG (hf i) (hK i)).const_mul (a i)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hI]
  refine setIntegral_nonneg (tb_torusBox_meas N) fun x _ => ?_
  have e1 : ∑ i, a i * (G x * f i x) = G x * ∑ i, a i * f i x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  exact mul_nonneg (hG.nonneg x) (hle x)

/-- `|X'_{n,y}Φ| ≤ K` when `|Φ(f_{2^n,x})| ≤ K` for every centre `x`. -/
private theorem tb_testAt_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} {K : ℝ}
    (hb : ∀ x, |Φ (sphereTest N (2 ^ n) x)| ≤ K) : |testAt N n g y Φ| ≤ K := by
  have hG := tb_gKer_density hg n y
  have hint : Integrable (gKer N n g y) (volume.restrict (torusBox N)) := by
    by_contra hni
    have := integral_undef hni
    rw [hG.mass] at this
    norm_num at this
  unfold testAt
  have h1 : ‖∫ x in torusBox N, gKer N n g y x * Φ (sphereTest N (2 ^ n) x)‖ ≤
      ∫ x in torusBox N, gKer N n g y x * K :=
    norm_integral_le_of_norm_le (hint.mul_const K) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.nonneg x)]
      exact mul_le_mul_of_nonneg_left (hb x) (hG.nonneg x))
  rw [integral_mul_const, hG.mass, one_mul, Real.norm_eq_abs] at h1
  exact h1

end TestAt

section Node

variable (e : Experiment) {ng : ℕ} (gr : GridNodes ng)

/-- The functionals of the active copies, the copy matrix, the sphere data and the scores at
node `k` are measurable in the grid sample and the centre `x`, when they are measurable in
parameters for each fixed set of active copies. -/
private theorem tb_node_meas (C₅ : ℝ) (r r' : ℝ → ℝ) (n k : ℕ)
    {Ψ : Finset (CopyIdx (Site e.N) e.ncp) →
      Matrix (CopyIdx (Site e.N) e.ncp) (CopyIdx (Site e.N) e.ncp) ℂ →
      (CopyIdx (Site e.N) e.ncp → EuclideanSpace ℝ (Fin 5)) →
      (CopyIdx (Site e.N) e.ncp → ℝ) → (CopyIdx (Site e.N) e.ncp → ℝ) → ℝ}
    (hΨ : ∀ (𝒜 : Finset (CopyIdx (Site e.N) e.ncp))
      (S : e.GridΩ ng × (ℝ × ℝ) → Matrix (CopyIdx (Site e.N) e.ncp) (CopyIdx (Site e.N) e.ncp) ℂ),
      (∀ a c, Measurable fun q => S q a c) →
      ∀ (X : e.GridΩ ng × (ℝ × ℝ) → CopyIdx (Site e.N) e.ncp → EuclideanSpace ℝ (Fin 5)),
      (∀ l, Measurable fun q => X q l) →
      ∀ (θ θp : e.GridΩ ng × (ℝ × ℝ) → CopyIdx (Site e.N) e.ncp → ℝ),
      (∀ a, Measurable fun q => θ q a) → (∀ a, Measurable fun q => θp q a) →
      Measurable fun q => Ψ 𝒜 (S q) (X q) (θ q) (θp q)) :
    Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
      Ψ (activeCopies (Finset.univ.filter fun x : Site e.N => q.1.1.2 x ≠ 0) (e.nodeA q.1 k))
        (copyMatrix e.τ (e.nodeA q.1 k) (e.nodeS q.1 k))
        (fun a => sphereTest e.N (2 ^ n) q.2 a.1) (fun a => e.gridScore gr C₅ r q.1 k a.1)
        (fun a => e.gridScore gr C₅ r' q.1 k a.1) := by
  refine tb_select (h := fun q : e.GridΩ ng × (ℝ × ℝ) =>
    activeCopies (Finset.univ.filter fun x : Site e.N => q.1.1.2 x ≠ 0) (e.nodeA q.1 k))
    (fun a => measurable_fst (tb_active_meas e k a))
    (F := fun 𝒜 q => Ψ 𝒜 (copyMatrix e.τ (e.nodeA q.1 k) (e.nodeS q.1 k))
      (fun a => sphereTest e.N (2 ^ n) q.2 a.1) (fun a => e.gridScore gr C₅ r q.1 k a.1)
      (fun a => e.gridScore gr C₅ r' q.1 k a.1)) fun 𝒜 => ?_
  exact hΨ 𝒜 (fun q => copyMatrix e.τ (e.nodeA q.1 k) (e.nodeS q.1 k))
    (fun a c => (tb_Sh_meas e k a c).comp measurable_fst)
    (fun q a => sphereTest e.N (2 ^ n) q.2 a.1)
    (fun l => (tb_sphereTest_cont e.N _ l.1).measurable.comp measurable_snd)
    (fun q a => e.gridScore gr C₅ r q.1 k a.1) (fun q a => e.gridScore gr C₅ r' q.1 k a.1)
    (fun a => (tb_score_meas e gr C₅ r k a.1).comp measurable_fst)
    (fun a => (tb_score_meas e gr C₅ r' k a.1).comp measurable_fst)

/-- The functionals of node `k` are bounded at the samples with nonnegative strengths, when they
are bounded at unitary matrices for data within squared distance `64` and scores in
`[0, 1]`. -/
private theorem tb_node_bd (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {C₅ : ℝ}
    (hC₅ : 0 ≤ C₅) (r r' : ℝ → ℝ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N) (k : ℕ)
    {Ψ : Finset (CopyIdx (Site e.N) e.ncp) →
      Matrix (CopyIdx (Site e.N) e.ncp) (CopyIdx (Site e.N) e.ncp) ℂ →
      (CopyIdx (Site e.N) e.ncp → EuclideanSpace ℝ (Fin 5)) →
      (CopyIdx (Site e.N) e.ncp → ℝ) → (CopyIdx (Site e.N) e.ncp → ℝ) → ℝ} {K : ℝ}
    (hΨ : ∀ 𝒜 S X θ θp, S ∈ unitaryGroup (CopyIdx (Site e.N) e.ncp) ℂ →
      (∀ l a, ‖X l - X a‖ ^ 2 ≤ 64) → (∀ a, 0 ≤ θ a ∧ θ a ≤ 1) → (∀ a, 0 ≤ θp a ∧ θp a ≤ 1) →
      |Ψ 𝒜 S X θ θp| ≤ K)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x) (x : ℝ × ℝ) :
    |Ψ (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k))
        (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
        (fun a => sphereTest e.N (2 ^ n) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1)
        (fun a => e.gridScore gr C₅ r' ω k a.1)| ≤ K :=
  hΨ _ _ _ _ _ (copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp _ (tb_state_unit e hω hτ0 hτ1 _ _))
    (fun l a => tb_sphere_dist (by positivity) hn x l.1 a.1)
    (fun a => tb_score_mem e gr hC₅ r ω k a.1) (fun a => tb_score_mem e gr hC₅ r' ω k a.1)

end Node

section Comb

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)

/-- The restriction to the events of the test average of a functional that is jointly
measurable and bounded at the samples with nonnegative strengths is integrable over the box
times the grid space. -/
private theorem tb_good (hmass : e.law Set.univ ≤ 1) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (n : ℕ) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {Φ : e.GridΩ ng → (Site e.N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hm : Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ q.1 (sphereTest e.N (2 ^ n) q.2))
    {K : ℝ} (hb : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ x,
      |Φ ω (sphereTest e.N (2 ^ n) x)| ≤ K) :
    Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      (𝒜 p.1).indicator (fun ω => testAt e.N n g p.1 (Φ ω)) p.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  haveI : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hK : Measurable fun q : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) => gKer e.N n g q.1.1 q.2 :=
    (tb_gKer_meas hg n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable fun q : ((ℝ × ℝ) × e.GridΩ ng) × (ℝ × ℝ) =>
      Φ q.1.2 (sphereTest e.N (2 ^ n) q.2) :=
    hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hT : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => testAt e.N n g p.1 (Φ p.2) := by
    unfold testAt
    exact ((hK.mul hF).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox e.N))).measurable
  exact tb_P_int e gr (tb_ind_meas (H := fun y ω => testAt e.N n g y (Φ ω)) h𝒜 hT) (C := K)
    fun ω hω y =>
    (tb_ind_abs _ _ _).trans (tb_testAt_abs hg n y (hb ω hω))

/-- A combination of the time integrals `⟨⟨X'_{n,y}Φ_i⟩⟩` with coefficients `a_i` is
nonnegative when the combination of the functionals is nonnegative at almost every grid sample,
at every node before `jt` and every centre. -/
private theorem tb_comb (hmass : e.law Set.univ ≤ 1) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (n : ℕ) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt : ℕ) {m : ℕ}
    (Φ : Fin m → ℕ → e.GridΩ ng → (Site e.N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hm : ∀ i k, Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
      Φ i k q.1 (sphereTest e.N (2 ^ n) q.2))
    (K : Fin m → ℝ) (hb : ∀ i k (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) → ∀ x,
      |Φ i k ω (sphereTest e.N (2 ^ n) x)| ≤ K i)
    (a : Fin m → ℝ) (hle : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ k < jt, ∀ x,
      0 ≤ ∑ i, a i * Φ i k ω (sphereTest e.N (2 ^ n) x)) :
    0 ≤ ∑ i, a i * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ i k ω)) jt := by
  haveI : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  haveI := tb_box_finite e.N
  haveI := tb_gridLaw_fin e gr
  set P := (volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr) with hP
  have hgood : ∀ i k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      (𝒜 p.1).indicator (fun ω => testAt e.N n g p.1 (Φ i k ω)) p.2) P := fun i k =>
    tb_good e gr hmass hg n h𝒜 (hm i k) (hb i k)
  have hpt : ∀ k < jt, ∀ᵐ p ∂P, 0 ≤ ∑ i, a i *
      (𝒜 p.1).indicator (fun ω => testAt e.N n g p.1 (Φ i k ω)) p.2 := by
    intro k hk
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
      (ν := e.gridLaw hν gr)).ae (hle.and (tb_ae_nonneg e gr))] with p hp
    by_cases hin : p.2 ∈ 𝒜 p.1
    · simp only [Set.indicator_of_mem hin]
      have hG := tb_gKer_density hg n p.1
      exact tb_tA_comb hG (fun i x => Φ i k p.2 (sphereTest e.N (2 ^ n) x))
        (fun i => (hm i k).comp (measurable_const.prodMk measurable_id)) K
        (fun i x => hb i k p.2 hp.2 x) a (fun x => hp.1 k hk x)
    · simp only [Set.indicator_of_notMem hin, mul_zero, Finset.sum_const_zero, le_refl]
  unfold Experiment.cInt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k hk => ?_
  have hI : ∀ i ∈ (Finset.univ : Finset (Fin m)), Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      a i * (𝒜 p.1).indicator (fun ω => testAt e.N n g p.1 (Φ i k ω)) p.2) P :=
    fun i _ => (hgood i k).const_mul (a i)
  have e1 : ∑ i, a i * (clockStep gr k * e.cAvg hν gr 𝒜 (fun y ω => testAt e.N n g y (Φ i k ω))) =
      clockStep gr k * ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, ∑ i, a i *
        (𝒜 p.1).indicator (fun ω => testAt e.N n g p.1 (Φ i k ω)) p.2 ∂P := by
    rw [integral_finsetSum _ hI, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tb_cAvg_eq e gr (hgood i k), integral_const_mul]
    ring
  rw [e1]
  exact mul_nonneg (mul_nonneg (tb_step_nonneg gr k) (by positivity))
    (integral_nonneg_of_ae (hpt k (Finset.mem_range.1 hk)))

end Comb
section Ladder

/-- Iterating `P_k ≤ P_{k+1}/2 + Q` from `P_K ≤ X` gives `P_0 ≤ 2Q + X/2^K`. -/
private theorem tb_iter (P : ℕ → ℝ) {Q X : ℝ} (hQ : 0 ≤ Q) (K : ℕ)
    (hP : ∀ k < K, P k ≤ P (k + 1) / 2 + Q) (hK : P K ≤ X) : P 0 ≤ 2 * Q + X / 2 ^ K := by
  have key : ∀ j ≤ K, P (K - j) ≤ 2 * Q + X / 2 ^ j := by
    intro j
    induction j with
    | zero => intro _; simp only [Nat.sub_zero, pow_zero, div_one]; linarith
    | succ j ih =>
      intro hj
      have h1 := hP (K - (j + 1)) (by omega)
      have h2 : K - (j + 1) + 1 = K - j := by omega
      rw [h2] at h1
      have h3 := ih (by omega)
      have h4 : X / 2 ^ (j + 1) = X / 2 ^ j / 2 := by rw [pow_succ, div_div]
      rw [h4]
      linarith
  simpa using key K le_rfl

/-- The ladder of §42.4.3: the first line bounds `A_k`, the second line bounds `P_k` by
`P_{k+1}/2`, and with the bounds of the terminal, centroid, mark and gap terms and `P_K ≤ X`
the sum `S_0 + A_0 + P_0` is bounded. -/
private theorem tb_ladder {c CL Cη C₅ ηg η' : ℝ} (hc : 0 < c) (hCL : 0 ≤ CL) (hCη : 0 ≤ Cη)
    (hC₅ : 0 ≤ C₅) (hηg : ηg ≤ c / 2) (hη' : 0 ≤ η') (K : ℕ)
    (T0 T1 S A P Lk : ℕ → ℝ) {HR Mt xB xS xH xL xM X : ℝ}
    (hT0 : ∀ k, 0 ≤ T0 k) (hT1 : ∀ k, 0 ≤ T1 k) (hS0 : ∀ k, 0 ≤ S k)
    (hP0 : ∀ k, 0 ≤ P k) (hxH : 0 ≤ xH) (hxM : 0 ≤ xM) (hxL : 0 ≤ xL)
    (hT : ∀ k ≤ K, T0 k + T1 k ≤ xB) (hS : ∀ k ≤ K, S k ≤ xS) (hH : HR ≤ xH)
    (hL : ∀ k < K, Lk k ≤ xL) (hM : Mt ≤ xM)
    (hA : ∀ k ≤ K, c * A k ≤ T0 k + (CL + C₅) * S k + CL * HR + Mt + η')
    (hP : ∀ k < K, c * P k ≤ T1 k + ηg * P (k + 1) + (Cη + 2 * C₅) * A k +
      Cη * (S k + HR + Lk k) + Mt + η')
    (hend : P K ≤ X) :
    S 0 + A 0 + P 0 ≤ (3 / c + 2 * (Cη + 2 * C₅) / c / c) * xB +
      (1 + (CL + C₅) / c + 2 * ((Cη + 2 * C₅) * (CL + C₅) / c + Cη) / c) * xS +
      (CL / c + 2 * ((Cη + 2 * C₅) * CL / c + Cη) / c + 2 * Cη / c +
        (1 / c + 2 * ((Cη + 2 * C₅) / c + 1) / c)) * (xH + xL + xM + η') + X / 2 ^ K := by
  have hxB : 0 ≤ xB := by linarith [hT 0 (Nat.zero_le _), hT0 0, hT1 0]
  have hxS : 0 ≤ xS := by linarith [hS 0 (Nat.zero_le _), hS0 0]
  set Ab := (xB + (CL + C₅) * xS + CL * xH + xM + η') / c with hAb
  have hAk : ∀ k ≤ K, A k ≤ Ab := by
    intro k hk
    rw [hAb, le_div_iff₀ hc]
    have h1 := hA k hk
    have h2 : T0 k ≤ xB := by linarith [hT k hk, hT1 k]
    have h3 : (CL + C₅) * S k ≤ (CL + C₅) * xS :=
      mul_le_mul_of_nonneg_left (hS k hk) (by linarith)
    have h4 : CL * HR ≤ CL * xH := mul_le_mul_of_nonneg_left hH hCL
    linarith
  have hAb0 : 0 ≤ Ab := by positivity
  set Qb := (xB + (Cη + 2 * C₅) * Ab + Cη * (xS + xH + xL) + xM + η') / c with hQb
  have hQb0 : 0 ≤ Qb := by positivity
  have hPk : ∀ k < K, P k ≤ P (k + 1) / 2 + Qb := by
    intro k hk
    have h1 := hP k hk
    have h2 : T1 k ≤ xB := by linarith [hT k hk.le, hT0 k]
    have h3 : ηg * P (k + 1) ≤ c / 2 * P (k + 1) := mul_le_mul_of_nonneg_right hηg (hP0 _)
    have h4 : (Cη + 2 * C₅) * A k ≤ (Cη + 2 * C₅) * Ab :=
      mul_le_mul_of_nonneg_left (hAk k hk.le) (by linarith)
    have h5 : Cη * (S k + HR + Lk k) ≤ Cη * (xS + xH + xL) :=
      mul_le_mul_of_nonneg_left (by linarith [hS k hk.le, hL k hk]) hCη
    have h6 : c * P k ≤ c * (P (k + 1) / 2 + Qb) := by
      rw [hQb, mul_add, mul_div_cancel₀ _ hc.ne']
      linarith
    exact le_of_mul_le_mul_left h6 hc
  have hP0' := tb_iter P hQb0 K hPk hend
  have hS00 := hS 0 (Nat.zero_le _)
  have hA00 := hAk 0 (Nat.zero_le _)
  have hslack : 0 ≤ (2 * Cη / c + (1 / c + 2 * ((Cη + 2 * C₅) / c + 1) / c)) * xH +
      (CL / c + 2 * ((Cη + 2 * C₅) * CL / c + Cη) / c +
        (1 / c + 2 * ((Cη + 2 * C₅) / c + 1) / c)) * xL +
      (CL / c + 2 * ((Cη + 2 * C₅) * CL / c + Cη) / c + 2 * Cη / c) * (xM + η') := by
    positivity
  have hid : xS + Ab + 2 * Qb = (3 / c + 2 * (Cη + 2 * C₅) / c / c) * xB +
      (1 + (CL + C₅) / c + 2 * ((Cη + 2 * C₅) * (CL + C₅) / c + Cη) / c) * xS +
      (CL / c + 2 * ((Cη + 2 * C₅) * CL / c + Cη) / c) * xH + 2 * Cη / c * xL +
      (1 / c + 2 * ((Cη + 2 * C₅) / c + 1) / c) * (xM + η') := by
    rw [hQb, hAb]; ring
  nlinarith [hid, hslack, hP0', hS00, hA00]

/-- `2^n = exp(n log 2)`. -/
private theorem tb_two_pow (n : ℕ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [Real.exp_natCast_mul, Real.exp_log two_pos]

/-- `ℬ^y = exp((log K)^4 y)`. -/
private theorem tb_box_rpow (K y : ℝ) : boxScale K ^ y = Real.exp (Real.log K ^ 4 * y) := by
  unfold boxScale; rw [Real.exp_mul]

/-- The ladder in exponential form, `r_k(s) = exp(h_v log 2 + b(s) log 2 − D_v k (log K)^4)`. -/
private theorem tb_ladder_exp (C₄ K Dv : ℝ) (b : ℝ → ℕ) (k : ℕ) (s : ℝ) :
    ladderCurve C₄ K Dv b k s = Real.exp ((threshIdx C₄ K : ℝ) * Real.log 2 +
      (b s : ℝ) * Real.log 2 - Dv * k * Real.log K ^ 4) := by
  unfold ladderCurve
  rw [tb_two_pow, tb_two_pow, tb_box_rpow, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- The threshold index makes `2 D_v k (log ℬ) + C₃ log ℬ − 2 h_v log 2 ≤ −(2C₀ + P_err + 1) log ℬ`
for every rung `k ≤ D_v log ℬ / log 2 + 1`, when `C₄ ≥ D_v²/(log 2)² + 1` and `log ℬ` is large. -/
private theorem tb_hv {Dv C₀ C₃ Perr C₄ lb : ℝ} (hDv : 0 < Dv) (hC₀ : 0 ≤ C₀) (hC₃ : 0 ≤ C₃)
    (hPerr : 0 < Perr) (hC₄ : Dv ^ 2 / Real.log 2 ^ 2 + 1 ≤ C₄)
    (hlb : 2 * Dv + C₃ + 2 * C₀ + Perr + 1 ≤ lb) {h : ℕ} (hh : C₄ * lb ^ 2 ≤ h) {k : ℕ}
    (hk : (k : ℝ) ≤ Dv * lb / Real.log 2 + 1) :
    2 * Dv * k * lb + C₃ * lb - 2 * h * Real.log 2 ≤ -((2 * C₀ + Perr + 1) * lb) := by
  have hL : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hL0 : 0 < Real.log 2 := by linarith
  have hlb0 : 0 ≤ lb := by linarith
  set L := Real.log 2 with hLdef
  have e1 : 2 * C₄ * lb ^ 2 * L ≤ 2 * h * L := by
    have := mul_le_mul_of_nonneg_right hh hL0.le
    linarith
  have e2 : Dv ^ 2 / L + L ≤ C₄ * L := by
    have := mul_le_mul_of_nonneg_right hC₄ hL0.le
    have h3 : (Dv ^ 2 / L ^ 2 + 1) * L = Dv ^ 2 / L + L := by field_simp
    linarith
  have e3 : 2 * Dv * k * lb ≤ 2 * Dv * lb * (Dv * lb / L + 1) := by
    have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 2 * Dv * lb)
    linarith
  have e4 : 2 * Dv * lb * (Dv * lb / L + 1) = 2 * lb ^ 2 * (Dv ^ 2 / L) + 2 * Dv * lb := by
    field_simp
  have e5 : 2 * lb ^ 2 * (Dv ^ 2 / L + L) ≤ 2 * C₄ * lb ^ 2 * L := by
    have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * lb ^ 2)
    linarith
  have e6 : lb * (2 * Dv + C₃ + 2 * C₀ + Perr + 1) ≤ 2 * lb ^ 2 * L := by
    have h1 : lb * (2 * Dv + C₃ + 2 * C₀ + Perr + 1) ≤ lb * lb :=
      mul_le_mul_of_nonneg_left hlb hlb0
    nlinarith
  nlinarith

end Ladder

section Count

/-- `(i, k)` is a closed copy label of `A` exactly when its clock index lies in `A`. -/
private theorem tb_mem_closed (e : Experiment) (A : Finset (Fin e.m)) (c : e.Lab) :
    c ∈ e.closed A ↔ e.lab c ∈ A := by
  simp only [Experiment.closed, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨_, h, by simp⟩

/-- The clock labels of the copies of `i` outside `A` are as many as the open ordinary copies
of `i`. -/
private theorem tb_open_card (e : Experiment) (A : Finset (Fin e.m)) (i : Site e.N) :
    ((Finset.univ.filter fun a : Fin e.m => (e.lab.symm a).1 = i) \ A).card =
      openCount (e.closed A) i := by
  unfold openCount
  symm
  refine Finset.card_bij (fun k _ => e.lab (i, k)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tb_mem_closed] at hk
    exact Finset.mem_sdiff.2 ⟨by simp, hk⟩
  · intro k₁ _ k₂ _ h
    have := e.lab.injective h
    simpa using this
  · intro a ha
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hid : e.lab (i, (e.lab.symm a).2) = a := by
      rw [← ha.1]; simp
    refine ⟨(e.lab.symm a).2, ?_, hid⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tb_mem_closed, hid]
    exact ha.2

/-- Each site carries `n_cp` clock labels. -/
private theorem tb_labs_card (e : Experiment) (i : Site e.N) :
    (Finset.univ.filter fun a : Fin e.m => (e.lab.symm a).1 = i).card = e.ncp := by
  have h := tb_open_card e ∅ i
  rw [Finset.sdiff_empty] at h
  rw [h]
  unfold openCount
  simp [tb_mem_closed]

/-- `n_i = Σ_k 1{(i, k) open}`. -/
private theorem tb_openCount_eq (e : Experiment) (A : Finset (Fin e.m)) (i : Site e.N) :
    (openCount (e.closed A) i : ℝ) = ∑ k : Fin e.ncp, if e.lab (i, k) ∈ A then (0 : ℝ) else 1 := by
  unfold openCount
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : e.lab (i, k) ∈ A
  · rw [ite_eq_left_iff.2 (fun h' => absurd h h'),
      ite_eq_right_iff.2 (fun h' => absurd ((tb_mem_closed e A _).2 h) h')]
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h),
      ite_eq_left_iff.2 (fun h' => absurd ((tb_mem_closed e A _).1 (not_not.1 h')) h)]

/-- The rung sets increase along the nodes. -/
private theorem tb_rung_mono {n m : ℕ} (ω : ClockSpace (Fin 1) n m) {k j : ℕ} (h : k ≤ j) :
    clockRung ω k ⊆ clockRung ω j := by
  intro a ha
  simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  obtain ⟨i, hi, hc⟩ := ha
  exact ⟨i, lt_of_lt_of_le hi h, hc⟩

/-- The open counts decrease along the nodes. -/
private theorem tb_open_mono (e : Experiment) {A B : Finset (Fin e.m)} (h : A ⊆ B)
    (i : Site e.N) : openCount (e.closed B) i ≤ openCount (e.closed A) i := by
  unfold openCount
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tb_mem_closed] at hk ⊢
  exact fun h' => hk (h h')

/-- The event that some site has at most `n_cp e^{−s_j}/2` open copies at node `j` is
measurable. -/
private theorem tb_bad_meas (e : Experiment) {ng : ℕ} (j : ℕ) (c : ℝ) :
    MeasurableSet {ω : e.GridΩ ng | ∃ i, (openCount (e.nodeA ω j) i : ℝ) ≤ c} := by
  have : {ω : e.GridΩ ng | ∃ i, (openCount (e.nodeA ω j) i : ℝ) ≤ c} =
      ⋃ i, {ω : e.GridΩ ng | (openCount (e.closed (clockRung ω.2 j)) i : ℝ) ≤ c} := by
    ext ω; simp [Experiment.nodeA]
  rw [this]
  refine MeasurableSet.iUnion fun i => measurableSet_le ?_ measurable_const
  simp_rw [tb_openCount_eq]
  refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurable_snd (gridPast_le j _ (tb_mem_rung_meas (n := ng) (m := e.m) le_rfl
    (e.lab (i, k))))

/-- The large-count event of §41.2.5 fails at node `j` with probability at most
`N² exp(−n_cp e^{−s_j}/8)`: `clock_count_tail` for the copies of each site, and a union over the
sites. -/
private theorem tb_bad_le (e : Experiment) [hν : IsProbabilityMeasure e.shift]
    (hmass : e.law Set.univ ≤ 1) {ng : ℕ} (gr : GridNodes ng) (j : ℕ) :
    e.gridLaw hν gr {ω | ∃ i, (openCount (e.nodeA ω j) i : ℝ) ≤
        e.ncp * Real.exp (-clockTime gr j) / 2} ≤
      ENNReal.ofReal (Fintype.card (Site e.N) *
        Real.exp (-(e.ncp * Real.exp (-clockTime gr j) / 8))) := by
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  set B : Set (ClockSpace (Fin 1) ng e.m) := ⋃ i : Site e.N, {ω₂ |
    (((Finset.univ.filter fun a : Fin e.m => (e.lab.symm a).1 = i) \ clockRung ω₂ j).card : ℝ) ≤
      e.ncp * Real.exp (-clockTime gr j) / 2} with hB
  have hset : {ω : e.GridΩ ng | ∃ i, (openCount (e.nodeA ω j) i : ℝ) ≤
      e.ncp * Real.exp (-clockTime gr j) / 2} = Set.univ ×ˢ B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, hB, Set.mem_iUnion,
      tb_open_card]
    rfl
  rw [hset]
  have hgl : e.gridLaw hν gr =
      e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
  rw [hgl, Measure.prod_prod]
  calc e.law Set.univ * clockMeasure (ι := Fin 1) gr (fun _ : Fin e.m => e.shift) B
      ≤ 1 * clockMeasure (ι := Fin 1) gr (fun _ : Fin e.m => e.shift) B := by gcongr
    _ = clockMeasure (ι := Fin 1) gr (fun _ : Fin e.m => e.shift) B := one_mul _
    _ ≤ ∑ i : Site e.N, clockMeasure (ι := Fin 1) gr (fun _ : Fin e.m => e.shift) {ω₂ |
          (((Finset.univ.filter fun a : Fin e.m => (e.lab.symm a).1 = i) \
            clockRung ω₂ j).card : ℝ) ≤
          e.ncp * Real.exp (-clockTime gr j) / 2} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Site e.N, ENNReal.ofReal (Real.exp (-(e.ncp * Real.exp (-clockTime gr j) / 8))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := clock_count_tail (ι := Fin 1) gr (fun _ : Fin e.m => e.shift)
          (Finset.univ.filter fun a : Fin e.m => (e.lab.symm a).1 = i) j
        rwa [tb_labs_card] at h
    _ = ENNReal.ofReal (Fintype.card (Site e.N) *
          Real.exp (-(e.ncp * Real.exp (-clockTime gr j) / 8))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Count

section SiteBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype ι] in
/-- `W_ij ≥ 0`. -/
private theorem tb_W_nonneg (S : Matrix ι ι ℂ) (i j : ι) : 0 ≤ scatW S i j := by
  unfold scatW; positivity

/-- `α_i ≥ 0`. -/
private theorem tb_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun j _ => tb_W_nonneg S i j

/-- `u_ij ≥ 0`. -/
private theorem tb_wQ_nonneg (S : Matrix ι ι ℂ) (i j : ι) : 0 ≤ wQ (scatW S) i j :=
  div_nonneg (tb_W_nonneg S i j) (mul_nonneg (tb_alpha_nonneg S i) (tb_alpha_nonneg S j))

/-- `W_ij ≤ 4` for unitary `S`. -/
private theorem tb_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i j : ι) :
    scatW S i j ≤ 4 := by
  have h1 := entry_norm_bound_of_unitary hS i j
  have h2 : ‖(1 : Matrix ι ι ℂ) i j‖ ≤ 1 := by
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  have h3 : ‖(S - 1) i j‖ ≤ 2 := by
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith)
  unfold scatW
  nlinarith [norm_nonneg ((S - 1) i j)]

omit [InnerProductSpace ℝ F] in
/-- `d_i ≤ B α_i` for data within squared distance `B`. -/
private theorem tb_rowEn_le (S : Matrix ι ι ℂ) {X : ι → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (i : ι) : rowEn (scatW S) X i ≤ B * scatAlpha S i := by
  unfold rowEn scatAlpha
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    nlinarith [tb_W_nonneg S i k, hB i k]

omit [InnerProductSpace ℝ F] in
/-- `d_i ≥ 0`. -/
private theorem tb_rowEn_nonneg (S : Matrix ι ι ℂ) (X : ι → F) (i : ι) :
    0 ≤ rowEn (scatW S) X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (tb_W_nonneg S i k) (sq_nonneg _)

/-- The selected aggregate variations lie in `[0, 3|ι|²·4B]` for unitary `S` and data within
squared distance `B`. -/
private theorem tb_Zsel_bd {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {X : ι → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (s0 : Finset ι) (s1 : Finset (ι × ι))
    (s2 : Finset (ι × ι × ι)) :
    0 ≤ varZ0 s0 S X + varZ1 s1 S X + varZplus s2 S X ∧
      varZ0 s0 S X + varZ1 s1 S X + varZplus s2 S X ≤
        3 * (Fintype.card ι * (Fintype.card ι * (4 * B))) := by
  have hY : ∀ i k, 0 ≤ vecYsq S X i k := fun i k => by unfold vecYsq; positivity
  have t0 : ∀ i, 0 ≤ ‖vecD S X i‖ ^ 2 / scatAlpha S i := fun i =>
    div_nonneg (sq_nonneg _) (tb_alpha_nonneg S i)
  have t1 : ∀ p : ι × ι, 0 ≤ wH (scatW S) p.1 p.2 * vecYsq S X p.1 p.2 := fun p => by
    have := tb_wQ_nonneg S p.1 p.2
    exact mul_nonneg (div_nonneg this (by linarith)) (hY _ _)
  have t2 : ∀ t : ι × ι × ι, 0 ≤ scatAlpha S t.2.1 * tripleW (scatW S) t.1 t.2.1 t.2.2 *
      vecYsq S X t.1 t.2.2 := fun t => by
    have h1 := tb_wQ_nonneg S t.1 t.2.1
    have h2 := tb_wQ_nonneg S t.2.1 t.2.2
    unfold tripleW
    exact mul_nonneg (mul_nonneg (tb_alpha_nonneg S _)
      (div_nonneg (mul_nonneg h1 h2) (by linarith))) (hY _ _)
  have hv := variations_le hS X
  have hsum : ∑ i, rowEn (scatW S) X i ≤ Fintype.card ι * (Fintype.card ι * (4 * B)) := by
    have : ∀ i, rowEn (scatW S) X i ≤ Fintype.card ι * (4 * B) := fun i => by
      unfold rowEn
      calc ∑ k, scatW S i k * ‖X i - X k‖ ^ 2 ≤ ∑ _k : ι, 4 * B :=
            Finset.sum_le_sum fun k _ => mul_le_mul (tb_W_le hS i k) (hB i k) (sq_nonneg _)
              (by norm_num)
        _ = Fintype.card ι * (4 * B) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ∑ i, rowEn (scatW S) X i ≤ ∑ _i : ι, (Fintype.card ι * (4 * B) : ℝ) :=
          Finset.sum_le_sum fun i _ => this i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e0 : varZ0 s0 S X ≤ varZ0 Finset.univ S X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => t0 i
  have e1 : varZ1 s1 S X ≤ varZ1 Finset.univ S X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => t1 p
  have e2 : varZplus s2 S X ≤ varZplus Finset.univ S X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => t2 t
  have n0 : 0 ≤ varZ0 s0 S X := Finset.sum_nonneg fun i _ => t0 i
  have n1 : 0 ≤ varZ1 s1 S X := Finset.sum_nonneg fun p _ => t1 p
  have n2 : 0 ≤ varZplus s2 S X := Finset.sum_nonneg fun t _ => t2 t
  refine ⟨by linarith, ?_⟩
  linarith [hv.2.1, hv.2.2.1, hv.2.2.2]

/-- The middle rows `Σ_{j ∈ J} Σ_{i ∈ Lo} (W_ji + W_ij)/α_i · d_i` lie in `[0, |ι|²·8B]` for
unitary `S` and data within squared distance `B`. -/
private theorem tb_mid_bd {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {X : ι → F} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (J Lo : Finset ι) :
    0 ≤ ∑ j ∈ J, ∑ i ∈ Lo, (scatW S j i + scatW S i j) / scatAlpha S i * rowEn (scatW S) X i ∧
      ∑ j ∈ J, ∑ i ∈ Lo, (scatW S j i + scatW S i j) / scatAlpha S i * rowEn (scatW S) X i ≤
        Fintype.card ι * (Fintype.card ι * (8 * B)) := by
  have hterm : ∀ j i, 0 ≤ (scatW S j i + scatW S i j) / scatAlpha S i * rowEn (scatW S) X i ∧
      (scatW S j i + scatW S i j) / scatAlpha S i * rowEn (scatW S) X i ≤ 8 * B := by
    intro j i
    have hw := add_nonneg (tb_W_nonneg S j i) (tb_W_nonneg S i j)
    have hα := tb_alpha_nonneg S i
    have hd := tb_rowEn_nonneg S X i
    refine ⟨mul_nonneg (div_nonneg hw hα) hd, ?_⟩
    rcases hα.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, zero_mul]; linarith
    · calc (scatW S j i + scatW S i j) / scatAlpha S i * rowEn (scatW S) X i
          ≤ (scatW S j i + scatW S i j) / scatAlpha S i * (B * scatAlpha S i) :=
            mul_le_mul_of_nonneg_left (tb_rowEn_le S hB i) (div_nonneg hw hα)
        _ = (scatW S j i + scatW S i j) * B := by field_simp
        _ ≤ 8 * B := by nlinarith [tb_W_le hS j i, tb_W_le hS i j]
  have hrow : ∀ j, 0 ≤ ∑ i ∈ Lo, (scatW S j i + scatW S i j) / scatAlpha S i *
      rowEn (scatW S) X i ∧ ∑ i ∈ Lo, (scatW S j i + scatW S i j) / scatAlpha S i *
      rowEn (scatW S) X i ≤ Fintype.card ι * (8 * B) := by
    intro j
    refine ⟨Finset.sum_nonneg fun i _ => (hterm j i).1, ?_⟩
    calc _ ≤ ∑ _i ∈ Lo, 8 * B := Finset.sum_le_sum fun i _ => (hterm j i).2
      _ = Lo.card * (8 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card ι * (8 * B) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_univ Lo) (by positivity)
  refine ⟨Finset.sum_nonneg fun j _ => (hrow j).1, ?_⟩
  calc _ ≤ ∑ _j ∈ J, (Fintype.card ι * (8 * B) : ℝ) := Finset.sum_le_sum fun j _ => (hrow j).2
    _ = J.card * (Fintype.card ι * (8 * B)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ J)
        (by positivity)

end SiteBounds

section SiteMeas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Q : Type*} [MeasurableSpace Q]

omit [Fintype ι] in
/-- `W_ij` is measurable in a parameter on which the entries depend measurably. -/
private theorem tb_W_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i j : ι) : Measurable fun p => scatW (S p) i j := by
  unfold scatW
  simp only [Matrix.sub_apply]
  exact ((hS i j).sub measurable_const).norm.pow_const 2

/-- `α_i` is measurable in the parameter. -/
private theorem tb_alpha_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i : ι) : Measurable fun p => scatAlpha (S p) i :=
  Finset.measurable_sum _ fun k _ => tb_W_meas hS i k

/-- `u_ij` is measurable in the parameter. -/
private theorem tb_wQ_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (i j : ι) : Measurable fun p => wQ (scatW (S p)) i j :=
  (tb_W_meas hS i j).div ((tb_alpha_meas hS i).mul (tb_alpha_meas hS j))

/-- The selected aggregate variations are measurable in the parameter when the entries, the data
and the membership events of the selections are. -/
private theorem tb_Zsel_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → ι → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {s0 : Q → Finset ι} {s1 : Q → Finset (ι × ι)} {s2 : Q → Finset (ι × ι × ι)}
    (h0 : ∀ a, MeasurableSet {p | a ∈ s0 p}) (h1 : ∀ a, MeasurableSet {p | a ∈ s1 p})
    (h2 : ∀ a, MeasurableSet {p | a ∈ s2 p}) :
    Measurable fun p => varZ0 (s0 p) (S p) (X p) + varZ1 (s1 p) (S p) (X p) +
      varZplus (s2 p) (S p) (X p) := by
  refine ((tb_select h0 (F := fun s p => varZ0 s (S p) (X p)) fun s => ?_).add
    (tb_select h1 (F := fun s p => varZ1 s (S p) (X p)) fun s => ?_)).add
    (tb_select h2 (F := fun s p => varZplus s (S p) (X p)) fun s => ?_)
  · exact Finset.measurable_sum _ fun i _ =>
      ((tb_vecY1_meas hS hX i i).norm.pow_const 2).div (tb_alpha_meas hS i)
  · refine Finset.measurable_sum _ fun q _ => Measurable.mul ?_ (tb_vecYsq_meas hS hX _ _)
    unfold wH
    exact (tb_wQ_meas hS _ _).div (measurable_const.add (tb_wQ_meas hS _ _))
  · refine Finset.measurable_sum _ fun t _ => Measurable.mul ?_ (tb_vecYsq_meas hS hX _ _)
    unfold tripleW
    exact (tb_alpha_meas hS _).mul (((tb_wQ_meas hS _ _).mul (tb_wQ_meas hS _ _)).div
      ((measurable_const.add (tb_wQ_meas hS _ _)).add (tb_wQ_meas hS _ _)))

/-- The middle rows are measurable in the parameter when the entries, the data and the
membership events of `J` and `Lo` are. -/
private theorem tb_mid_meas {S : Q → Matrix ι ι ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → ι → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {J Lo : Q → Finset ι} (hJ : ∀ a, MeasurableSet {p | a ∈ J p})
    (hLo : ∀ a, MeasurableSet {p | a ∈ Lo p}) :
    Measurable fun p => ∑ j ∈ J p, ∑ i ∈ Lo p, (scatW (S p) j i + scatW (S p) i j) /
      scatAlpha (S p) i * rowEn (scatW (S p)) (X p) i := by
  have hE : ∀ i, Measurable fun p => rowEn (scatW (S p)) (X p) i := fun i =>
    Finset.measurable_sum _ fun k _ => (tb_W_meas hS i k).mul
      (((hX i).sub (hX k)).norm.pow_const 2)
  refine tb_select hJ (F := fun s p => ∑ j ∈ s, ∑ i ∈ Lo p, (scatW (S p) j i +
    scatW (S p) i j) / scatAlpha (S p) i * rowEn (scatW (S p)) (X p) i) fun s => ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  refine tb_select hLo (F := fun t p => ∑ i ∈ t, (scatW (S p) j i + scatW (S p) i j) /
    scatAlpha (S p) i * rowEn (scatW (S p)) (X p) i) fun t => ?_
  exact Finset.measurable_sum _ fun i _ =>
    (((tb_W_meas hS j i).add (tb_W_meas hS i j)).div (tb_alpha_meas hS i)).mul (hE i)

end SiteMeas

section NodeFacts

/-- A row of `S − 1` at an unmarked site vanishes. -/
private theorem tb_row_unmarked (e : Experiment) (w : e.Sample) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) {i : Site e.N} (hi : w.2 i = 0) (j : Site e.N) :
    (e.state w A y - 1) i j = 0 := by
  unfold Experiment.state physCopyState scatMatrix
  rw [add_sub_cancel_left]
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, physAbsorb, hi]

/-- The mean squared step `e_i` of an unmarked site is `0`. -/
private theorem tb_physE_unmarked (e : Experiment) (w : e.Sample) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) {i : Site e.N} (hi : w.2 i = 0) : e.physE (e.state w A y) i = 0 := by
  have hW : ∀ k, scatW (e.state w A y) i k = 0 := fun k => by
    unfold scatW; rw [tb_row_unmarked e w A y hi k]; simp
  unfold Experiment.physE rowEn
  simp [hW]

/-- The aggregate matrix is symmetric. -/
private theorem tb_state_symm (e : Experiment) (w : e.Sample) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) : (e.state w A y)ᵀ = e.state w A y := by
  unfold Experiment.state physCopyState
  refine scatMatrix_transpose ?_ _ _ _
  simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, tb_torusHam_symm]

open scoped Classical in
/-- The grid score is `1` at a node where the row is selected. -/
private theorem tb_score_one (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ)
    (r : ℝ → ℝ) (ω : e.GridΩ ng) (k : ℕ) (i : Site e.N)
    (h : r (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i) : e.gridScore gr C₅ r ω k i = 1 := by
  unfold Experiment.gridScore
  rw [ite_eq_left ⟨k, le_rfl, h⟩, Nat.findGreatest_eq h, sub_self, mul_zero, neg_zero,
      Real.exp_zero]

end NodeFacts

section Count2

variable {N : ℕ} [NeZero N]

/-- The test average of a constant is the constant. -/
private theorem tb_testAt_const {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) (c : ℝ) : testAt N n g y (fun _ => c) = c := by
  unfold testAt
  rw [integral_mul_const, (tb_gKer_density hg n y).mass, one_mul]

omit [NeZero N] in
/-- The box `[0, N)²` has area `N²`. -/
private theorem tb_box_vol (N : ℕ) : volume.real (torusBox N) = (N : ℝ) ^ 2 := by
  rw [torusBox, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    sub_zero, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.toReal_ofReal (by positivity)]
  ring

end Count2

section Err

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)

/-- The time integral of `B 1_G` against the events is at most `s_{jt} B P(G)`. -/
private theorem tb_err (hmass : e.law Set.univ ≤ 1) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (n : ℕ) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    {G : Set (e.GridΩ ng)} (hG : MeasurableSet G) {Bd : ℝ} (hBd : 0 ≤ Bd) (jt : ℕ) :
    e.cInt hν gr 𝒜 (fun _ y ω => testAt e.N n g y fun _ => G.indicator (fun _ => Bd) ω) jt ≤
      clockTime gr jt * (Bd * (e.gridLaw hν gr).real G) := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have := tb_gridLaw_fin e gr
  have := tb_box_finite e.N
  have hP0 : 0 ≤ (e.gridLaw hν gr).real G := measureReal_nonneg
  have hav : e.cAvg hν gr 𝒜 (fun y ω => testAt e.N n g y fun _ => G.indicator (fun _ => Bd) ω) ≤
      Bd * (e.gridLaw hν gr).real G := by
    unfold Experiment.cAvg
    simp_rw [tb_testAt_const hg]
    have hin : ∀ y, ∫ ω, (𝒜 y).indicator (fun ω => G.indicator (fun _ => Bd) ω) ω
        ∂e.gridLaw hν gr ≤ Bd * (e.gridLaw hν gr).real G := by
      intro y
      have hI : Integrable (G.indicator fun _ => Bd) (e.gridLaw hν gr) :=
        (integrable_const Bd).indicator hG
      calc ∫ ω, (𝒜 y).indicator (fun ω => G.indicator (fun _ => Bd) ω) ω ∂e.gridLaw hν gr
          ≤ ∫ ω, G.indicator (fun _ => Bd) ω ∂e.gridLaw hν gr := by
            refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) hI (ae_of_all _ fun ω => ?_)
            · exact Set.indicator_nonneg (fun ω _ => Set.indicator_nonneg (fun _ _ => hBd) ω) ω
            · by_cases h : ω ∈ 𝒜 y
              · rw [Set.indicator_of_mem h]
              · rw [Set.indicator_of_notMem h]
                exact Set.indicator_nonneg (fun _ _ => hBd) ω
        _ = Bd * (e.gridLaw hν gr).real G := by
            rw [integral_indicator_const Bd hG, smul_eq_mul, mul_comm]
    have hout : ∫ y in torusBox e.N, ∫ ω, (𝒜 y).indicator (fun ω => G.indicator (fun _ => Bd) ω)
        ω ∂e.gridLaw hν gr ≤ (e.N : ℝ) ^ 2 * (Bd * (e.gridLaw hν gr).real G) := by
      calc _ ≤ ∫ _y in torusBox e.N, Bd * (e.gridLaw hν gr).real G := by
            refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) (integrable_const _)
              (ae_of_all _ hin)
            exact integral_nonneg fun ω =>
              Set.indicator_nonneg (fun ω _ => Set.indicator_nonneg (fun _ _ => hBd) ω) ω
        _ = _ := by rw [setIntegral_const, tb_box_vol, smul_eq_mul]
    have hN : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
      have : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e.N)
      positivity
    calc ((e.N : ℝ) ^ 2)⁻¹ * _ ≤ ((e.N : ℝ) ^ 2)⁻¹ * ((e.N : ℝ) ^ 2 *
          (Bd * (e.gridLaw hν gr).real G)) :=
          mul_le_mul_of_nonneg_left hout (inv_nonneg.2 hN.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  unfold Experiment.cInt
  calc ∑ k ∈ Finset.range jt, clockStep gr k * e.cAvg hν gr 𝒜 (fun y ω => testAt e.N n g y
        fun _ => G.indicator (fun _ => Bd) ω)
      ≤ ∑ k ∈ Finset.range jt, clockStep gr k * (Bd * (e.gridLaw hν gr).real G) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left hav (tb_step_nonneg gr k)
    _ = (clockTime gr jt - clockTime gr 0) * (Bd * (e.gridLaw hν gr).real G) := by
        rw [← Finset.sum_mul]
        congr 1
        exact Finset.sum_range_sub (fun j => clockTime gr j) jt
    _ = _ := by
        have h0 : clockTime gr 0 = 0 := by
          simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
        rw [h0, sub_zero]

end Err

section Point

/-- §41.2.5 at the scores of (42.18): on the large-count event, at a sample with nonnegative
strengths, the selected aggregate variations with the middle-row extension are at most
`c₁⁻¹ (V_* + V₁^∨ + V₊)(θ)` plus the middle rows, where `θ` is the grid score at the threshold
`ρ`. -/
private theorem tb_point (e : Experiment) {ng : ℕ} (gr : GridNodes ng) {C₅ T c₁ Q : ℝ}
    (hC₅ : 0 ≤ C₅) (hc₁ : 0 < c₁) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hMP : ∀ (S : Matrix (Site e.N) (Site e.N) ℂ), S ∈ unitaryGroup (Site e.N) ℂ → Sᵀ = S →
      ∀ (A : Finset (Site e.N × Fin e.ncp)) (Mk sel : Finset (Site e.N)), sel ⊆ Mk →
      (∀ i ∉ Mk, ∀ k, (S - 1) i k = 0) → (∀ i, copyP e.τ A i ≤ 1 / 32) →
      (∀ i ∈ Mk, (e.ncp : ℝ) * Real.exp (-T) / 2 ≤ openCount A i ∧ 4 ≤ openCount A i) →
      ∀ θ : Site e.N → ℝ, (∀ i, 0 ≤ θ i) → (∀ i ∈ sel, 1 ≤ θ i) →
      ∀ X : Site e.N → EuclideanSpace ℝ (Fin 5),
      c₁ * (varZ0 sel S X +
        varZ1 (Finset.univ.filter fun p : Site e.N × Site e.N => p.1 ∈ sel ∨ p.2 ∈ sel) S X +
        varZplus (Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
          t.1 ∈ sel ∧ t.2.2 ∈ sel) S X) ≤
      scoreV0 (activeCopies Mk A) (copyMatrix e.τ A S) (fun c => X c.1) (fun c => θ c.1) +
        scoreV1or (activeCopies Mk A) (copyMatrix e.τ A S) (fun c => X c.1) (fun c => θ c.1) +
        scoreVplus (activeCopies Mk A) (copyMatrix e.τ A S) (fun c => X c.1) (fun c => θ c.1))
    (hp : ∀ (A : Finset (Site e.N × Fin e.ncp)) i, copyP e.τ A i ≤ 1 / 32)
    (r ρ : ℝ → ℝ) (hr : ∀ s, r s = ρ s) (hρ : ∀ s, 0 < ρ s) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) (k : ℕ)
    (hcount : ∀ i, (e.ncp : ℝ) * Real.exp (-T) / 2 ≤ openCount (e.nodeA ω k) i ∧
      4 ≤ openCount (e.nodeA ω k) i)
    (X : Site e.N → EuclideanSpace ℝ (Fin 5)) :
    varZ0 (Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i)
        (e.nodeS ω k) X +
      varZ1 (Finset.univ.filter fun p : Site e.N × Site e.N =>
        ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) p.1 ∨
          ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) p.2) (e.nodeS ω k) X +
      varZplus (Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
        (ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.1 ∧
          ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.2.2) ∨
        Q * ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.2.1) (e.nodeS ω k) X ≤
    c₁⁻¹ * (scoreVstar (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
          (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
          (fun a => e.gridScore gr C₅ r ω k a.1) +
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
          (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
          (fun a => e.gridScore gr C₅ r ω k a.1) +
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
          (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
          (fun a => e.gridScore gr C₅ r ω k a.1)) +
      ∑ j ∈ Finset.univ.filter (fun j => Q * ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) j),
        ∑ i ∈ (Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤
          e.physE (e.nodeS ω k) i)ᶜ,
          (scatW (e.nodeS ω k) j i + scatW (e.nodeS ω k) i j) / scatAlpha (e.nodeS ω k) i *
            rowEn (scatW (e.nodeS ω k)) X i := by
  set S := e.nodeS ω k with hSdef
  have hS : S ∈ unitaryGroup (Site e.N) ℂ := tb_state_unit e hω hτ0 hτ1 _ _
  have hsym : Sᵀ = S := tb_state_symm e _ _ _
  set sel := Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤ e.physE S i with hsel
  set J := Finset.univ.filter fun j => Q * ρ (clockTime gr k) ^ 2 ≤ e.physE S j with hJ
  set Mk := Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0 with hMk
  have hselMk : sel ⊆ Mk := by
    intro i hi
    simp only [hsel, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [hMk, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    have h1 : e.physE S i = 0 := tb_physE_unmarked e _ _ _ h0
    have h2 := hρ (clockTime gr k)
    nlinarith
  have hoff : ∀ i ∉ Mk, ∀ j, (S - 1) i j = 0 := by
    intro i hi j
    simp only [hMk, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact tb_row_unmarked e _ _ _ hi j
  have hθ0 : ∀ i, 0 ≤ e.gridScore gr C₅ r ω k i := fun i => (tb_score_mem e gr hC₅ r ω k i).1
  have hθ1 : ∀ i ∈ sel, 1 ≤ e.gridScore gr C₅ r ω k i := by
    intro i hi
    simp only [hsel, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [tb_score_one e gr C₅ r ω k i (by rw [hr]; exact hi)]
  have hmp := hMP S hS hsym (e.nodeA ω k) Mk sel hselMk hoff (hp _) (fun i _ => hcount i)
    (fun i => e.gridScore gr C₅ r ω k i) hθ0 hθ1 X
  have hsl := movingThreshold_select hS X sel J
  have hSh := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (e.nodeA ω k) hS
  have hV0 := tb_V0_le_Vst hSh (fun a => X a.1) (θ := fun a => e.gridScore gr C₅ r ω k a.1)
    (fun a => hθ0 a.1) (activeCopies Mk (e.nodeA ω k))
  have f1 : (Finset.univ.filter fun p : Site e.N × Site e.N =>
      ρ (clockTime gr k) ^ 2 ≤ e.physE S p.1 ∨ ρ (clockTime gr k) ^ 2 ≤ e.physE S p.2) =
      Finset.univ.filter fun p : Site e.N × Site e.N => p.1 ∈ sel ∨ p.2 ∈ sel := by
    ext p; simp [hsel]
  have f2 : (Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
      (ρ (clockTime gr k) ^ 2 ≤ e.physE S t.1 ∧ ρ (clockTime gr k) ^ 2 ≤ e.physE S t.2.2) ∨
        Q * ρ (clockTime gr k) ^ 2 ≤ e.physE S t.2.1) =
      Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
        (t.1 ∈ sel ∧ t.2.2 ∈ sel) ∨ t.2.1 ∈ J := by
    ext t; simp [hsel, hJ]
  rw [f1, f2]
  have hinv : c₁⁻¹ * (c₁ * (varZ0 sel S X +
      varZ1 (Finset.univ.filter fun p : Site e.N × Site e.N => p.1 ∈ sel ∨ p.2 ∈ sel) S X +
      varZplus (Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
        t.1 ∈ sel ∧ t.2.2 ∈ sel) S X)) = varZ0 sel S X +
      varZ1 (Finset.univ.filter fun p : Site e.N × Site e.N => p.1 ∈ sel ∨ p.2 ∈ sel) S X +
      varZplus (Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
        t.1 ∈ sel ∧ t.2.2 ∈ sel) S X := by
    rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
  have hmp' := mul_le_mul_of_nonneg_left hmp (inv_nonneg.2 hc₁.le)
  rw [hinv] at hmp'
  have hV0' := mul_le_mul_of_nonneg_left hV0 (inv_nonneg.2 hc₁.le)
  nlinarith [hmp', hsl, hV0']

end Point

section Comb6

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)

/-- `tb_comb` for six functionals. -/
private theorem tb_comb6 (hmass : e.law Set.univ ≤ 1) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (n : ℕ) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt : ℕ)
    (Φ₀ Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ : ℕ → e.GridΩ ng → (Site e.N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hm : ∀ k, (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
        Φ₀ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₁ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₂ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₃ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₄ k q.1 (sphereTest e.N (2 ^ n) q.2)) ∧
      (Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => Φ₅ k q.1 (sphereTest e.N (2 ^ n) q.2)))
    (K₀ K₁ K₂ K₃ K₄ K₅ : ℝ)
    (hb : ∀ k (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) → ∀ x,
      |Φ₀ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₀ ∧ |Φ₁ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₁ ∧
      |Φ₂ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₂ ∧ |Φ₃ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₃ ∧
      |Φ₄ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₄ ∧ |Φ₅ k ω (sphereTest e.N (2 ^ n) x)| ≤ K₅)
    (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) (hle : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ k < jt, ∀ x,
      0 ≤ a₀ * Φ₀ k ω (sphereTest e.N (2 ^ n) x) + a₁ * Φ₁ k ω (sphereTest e.N (2 ^ n) x) +
        a₂ * Φ₂ k ω (sphereTest e.N (2 ^ n) x) + a₃ * Φ₃ k ω (sphereTest e.N (2 ^ n) x) +
        a₄ * Φ₄ k ω (sphereTest e.N (2 ^ n) x) + a₅ * Φ₅ k ω (sphereTest e.N (2 ^ n) x)) :
    0 ≤ a₀ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₀ k ω)) jt +
      a₁ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₁ k ω)) jt +
      a₂ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₂ k ω)) jt +
      a₃ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₃ k ω)) jt +
      a₄ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₄ k ω)) jt +
      a₅ * e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ₅ k ω)) jt := by
  have h := tb_comb e gr hmass hg n h𝒜 jt ![Φ₀, Φ₁, Φ₂, Φ₃, Φ₄, Φ₅]
    (fun i k => by
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hm k
      fin_cases i
      exacts [h0, h1, h2, h3, h4, h5])
    ![K₀, K₁, K₂, K₃, K₄, K₅]
    (fun i k ω hω x => by
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb k ω hω x
      fin_cases i
      exacts [h0, h1, h2, h3, h4, h5])
    ![a₀, a₁, a₂, a₃, a₄, a₅]
    (hle.mono fun ω h k hk x => by simpa [Fin.sum_univ_six] using h k hk x)
  simpa [Fin.sum_univ_six] using h

end Comb6

section Nonneg

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)

omit hν in
/-- The test average of a functional that is nonnegative on the sphere data is nonnegative. -/
private theorem tb_testAt_nonneg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (n : ℕ) (y : ℝ × ℝ) {Φ : (Site e.N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (h : ∀ x, 0 ≤ Φ (sphereTest e.N (2 ^ n) x)) : 0 ≤ testAt e.N n g y Φ :=
  integral_nonneg fun x => mul_nonneg ((tb_gKer_density hg n y).nonneg x) (h x)

/-- A centre average of test averages of functionals that are nonnegative at almost every grid
sample is nonnegative. -/
private theorem tb_cAvg_nonneg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (n : ℕ) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    {Φ : e.GridΩ ng → (Site e.N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (h : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ x, 0 ≤ Φ ω (sphereTest e.N (2 ^ n) x)) :
    0 ≤ e.cAvg hν gr 𝒜 (fun y ω => testAt e.N n g y (Φ ω)) := by
  unfold Experiment.cAvg
  refine mul_nonneg (by positivity) (integral_nonneg fun y => integral_nonneg_of_ae ?_)
  filter_upwards [h] with ω hω
  by_cases hy : ω ∈ 𝒜 y
  · rw [Set.indicator_of_mem hy]; exact tb_testAt_nonneg e hg n y hω
  · rw [Set.indicator_of_notMem hy]; simp

/-- The time integral version of `tb_cAvg_nonneg`. -/
private theorem tb_cInt_nonneg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (n : ℕ) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (jt : ℕ)
    {Φ : ℕ → e.GridΩ ng → (Site e.N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (h : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ k x, 0 ≤ Φ k ω (sphereTest e.N (2 ^ n) x)) :
    0 ≤ e.cInt hν gr 𝒜 (fun k y ω => testAt e.N n g y (Φ k ω)) jt :=
  Finset.sum_nonneg fun k _ => mul_nonneg (tb_step_nonneg gr k)
    (tb_cAvg_nonneg e gr hg n 𝒜 (h.mono fun _ hω x => hω k x))

end Nonneg

section Ratios

/-- `4^{b(t)}/r_k(t)² = exp(2 D_v k (log K)^4 − 2 h_v log 2)`. -/
private theorem tb_ratio_T (C₄ K Dv : ℝ) (b : ℝ → ℕ) (k : ℕ) (t : ℝ) :
    (4 : ℝ) ^ b t / ladderCurve C₄ K Dv b k t ^ 2 =
      Real.exp (2 * Dv * k * Real.log K ^ 4 - 2 * threshIdx C₄ K * Real.log 2) := by
  have h4 : (4 : ℝ) ^ b t = ((2 : ℝ) ^ b t) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4, tb_two_pow, tb_ladder_exp, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1; ring

/-- `ℬ^{C₃} 4^{b(s)}/r_k(s)² = exp(C₃ (log K)^4 + 2 D_v k (log K)^4 − 2 h_v log 2)`. -/
private theorem tb_ratio_Z (C₃ C₄ K Dv : ℝ) (b : ℝ → ℕ) (k : ℕ) (s : ℝ) :
    boxScale K ^ C₃ * (2 : ℝ) ^ (2 * b s) / ladderCurve C₄ K Dv b k s ^ 2 =
      Real.exp (C₃ * Real.log K ^ 4 + 2 * Dv * k * Real.log K ^ 4 -
        2 * threshIdx C₄ K * Real.log 2) := by
  have h4 : (2 : ℝ) ^ (2 * b s) = ((2 : ℝ) ^ b s) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h4, tb_two_pow, tb_ladder_exp, tb_box_rpow, sq, sq, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_sub]
  congr 1; ring

/-- `(r_{k+1}/r_k)² = exp(−2 D_v (log K)^4)`. -/
private theorem tb_ratio_L (C₄ K Dv : ℝ) (b : ℝ → ℕ) (k : ℕ) (s : ℝ) :
    (ladderCurve C₄ K Dv b (k + 1) s / ladderCurve C₄ K Dv b k s) ^ 2 =
      Real.exp (-(2 * Dv * Real.log K ^ 4)) := by
  rw [tb_ladder_exp, tb_ladder_exp, ← Real.exp_sub, sq, ← Real.exp_add]
  congr 1; push_cast; ring

end Ratios

section Final

/-- The collection of §42.4.3: with the ladder bound for `S_0 + A_0 + P_0`, the terminal and
centroid inputs scaled by `λ, μ ≥ 1`, and the error rows, `⟨⟨Z_sel⟩⟩ ≤ C⟨B⟩ + C⟨⟨Z⟩⟩ +
ℬ^{−P_err} + η`. -/
private theorem tb_final {c₁ CT CZ CSE Dm γ1 γ2 Γ : ℝ} (hc₁ : 0 < c₁) (hCT : 0 < CT)
    (hCZ : 0 < CZ) (hCSE : 0 ≤ CSE) (hDm : 0 ≤ Dm) (hγ1 : 0 < γ1) (hγ2 : 0 < γ2) (hΓ : 0 ≤ Γ)
    {Zs SAP Mid Err Bv Zv e₀ η' η ℬp xB xS xE Xd : ℝ} (he₀ : 0 ≤ e₀) (hη' : 0 ≤ η')
    (hZ : Zs ≤ c₁⁻¹ * SAP + Mid + Err)
    (hSAP : SAP ≤ γ1 * xB + γ2 * xS + Γ * xE + Xd)
    (hxB : xB = (CT * γ1 + CZ * γ2) / (CT * γ1) * (CT * Bv + 2 * CT * e₀ + η'))
    (hxS : xS = (CT * γ1 + CZ * γ2) / (CZ * γ2) * (CZ * Zv + CZ * e₀ + η'))
    (hxE : xE ≤ (2 * CSE + Dm) * e₀ + 3 * η') (hXd : Xd ≤ e₀) (hMid : Mid ≤ 2 * e₀)
    (hErr : Err ≤ η / 2)
    (hKe : (c₁⁻¹ * (3 * (CT * γ1 + CZ * γ2) + Γ * (2 * CSE + Dm) + 1 +
      (CT * γ1 + CZ * γ2) / CT + (CT * γ1 + CZ * γ2) / CZ + 3 * Γ) + 2) * e₀ ≤ ℬp)
    (hKη : (c₁⁻¹ * (3 * (CT * γ1 + CZ * γ2) + Γ * (2 * CSE + Dm) + 1 +
      (CT * γ1 + CZ * γ2) / CT + (CT * γ1 + CZ * γ2) / CZ + 3 * Γ) + 2) * η' ≤ η / 2) :
    Zs ≤ c₁⁻¹ * (CT * γ1 + CZ * γ2) * Bv + c₁⁻¹ * (CT * γ1 + CZ * γ2) * Zv + ℬp + η := by
  set C' := CT * γ1 + CZ * γ2 with hC'
  have h1 : γ1 * xB = C' * Bv + 2 * C' * e₀ + C' / CT * η' := by
    rw [hxB]; field_simp
  have h2 : γ2 * xS = C' * Zv + C' * e₀ + C' / CZ * η' := by
    rw [hxS]; field_simp
  have h3 : Γ * xE ≤ Γ * ((2 * CSE + Dm) * e₀ + 3 * η') := mul_le_mul_of_nonneg_left hxE hΓ
  have hC'0 : 0 < C' := by positivity
  have hS1 : SAP ≤ C' * Bv + C' * Zv + (3 * C' + Γ * (2 * CSE + Dm) + 1) * e₀ +
      (C' / CT + C' / CZ + 3 * Γ) * η' := by nlinarith
  have hS2 := mul_le_mul_of_nonneg_left hS1 (inv_nonneg.2 hc₁.le)
  have hq1 : 0 ≤ C' / CT := by positivity
  have hq2 : 0 ≤ C' / CZ := by positivity
  have hk1 : c₁⁻¹ * ((3 * C' + Γ * (2 * CSE + Dm) + 1) * e₀) ≤ c₁⁻¹ * (3 * C' +
      Γ * (2 * CSE + Dm) + 1 + C' / CT + C' / CZ + 3 * Γ) * e₀ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (inv_nonneg.2 hc₁.le)) he₀
  have hk2 : c₁⁻¹ * ((C' / CT + C' / CZ + 3 * Γ) * η') ≤ c₁⁻¹ * (3 * C' +
      Γ * (2 * CSE + Dm) + 1 + C' / CT + C' / CZ + 3 * Γ) * η' := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.2 hc₁.le)) hη'
    have : 0 ≤ Γ * (2 * CSE + Dm) + 3 * C' + 1 := by
      have := mul_nonneg hΓ (show 0 ≤ 2 * CSE + Dm by positivity)
      linarith
    linarith
  nlinarith [hS2, hk1, hk2, hKe, hKη]

end Final

/-- `|x| ≤ K` from `0 ≤ x ≤ K`. -/
private theorem tb_abs_le {x K : ℝ} (h : 0 ≤ x ∧ x ≤ K) : |x| ≤ K := by
  rw [abs_of_nonneg h.1]; exact h.2

section Sel

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)

omit hν in
/-- The entries of the state at node `k` are measurable on the grid space. -/
private theorem tb_nodeS_meas (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.nodeS ω k i j :=
  tb_grid_meas e (n := ng) (G := fun w A y' => e.state w A y' i j)
    (fun A => tb_state_meas e A i j (f := Prod.fst) (g := Prod.snd) continuous_fst
      continuous_snd) k

/-- (42.18) with the extension of §42.4.3, integrated: off the small-count event `G` the
selected aggregate variations are bounded by `c₁⁻¹ (V_* + V₁^∨ + V₊)` at the threshold `ρ`
plus the middle rows; on `G` they are bounded by `B_d`. -/
private theorem tb_sel (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) {Cd L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N Cd L g) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt : ℕ)
    {C₅ T c₁ Q : ℝ} (hC₅ : 0 ≤ C₅) (hc₁ : 0 < c₁)
    (hMP : ∀ (S : Matrix (Site e.N) (Site e.N) ℂ), S ∈ unitaryGroup (Site e.N) ℂ → Sᵀ = S →
      ∀ (A : Finset (Site e.N × Fin e.ncp)) (Mk sel : Finset (Site e.N)), sel ⊆ Mk →
      (∀ i ∉ Mk, ∀ k, (S - 1) i k = 0) → (∀ i, copyP e.τ A i ≤ 1 / 32) →
      (∀ i ∈ Mk, (e.ncp : ℝ) * Real.exp (-T) / 2 ≤ openCount A i ∧ 4 ≤ openCount A i) →
      ∀ θ : Site e.N → ℝ, (∀ i, 0 ≤ θ i) → (∀ i ∈ sel, 1 ≤ θ i) →
      ∀ X : Site e.N → EuclideanSpace ℝ (Fin 5),
      c₁ * (varZ0 sel S X +
        varZ1 (Finset.univ.filter fun p : Site e.N × Site e.N => p.1 ∈ sel ∨ p.2 ∈ sel) S X +
        varZplus (Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
          t.1 ∈ sel ∧ t.2.2 ∈ sel) S X) ≤
      scoreV0 (activeCopies Mk A) (copyMatrix e.τ A S) (fun c => X c.1) (fun c => θ c.1) +
        scoreV1or (activeCopies Mk A) (copyMatrix e.τ A S) (fun c => X c.1) (fun c => θ c.1) +
        scoreVplus (activeCopies Mk A) (copyMatrix e.τ A S) (fun c => X c.1) (fun c => θ c.1))
    (hp : ∀ (A : Finset (Site e.N × Fin e.ncp)) i, copyP e.τ A i ≤ 1 / 32)
    (r ρ : ℝ → ℝ) (hr : ∀ s, r s = ρ s) (hρ : ∀ s, 0 < ρ s) {G : Set (e.GridΩ ng)}
    (hG : MeasurableSet G) (hcount : ∀ ω ∉ G, ∀ k < jt, ∀ i,
      (e.ncp : ℝ) * Real.exp (-T) / 2 ≤ openCount (e.nodeA ω k) i ∧
        4 ≤ openCount (e.nodeA ω k) i) :
    e.cInt hν gr 𝒜 (fun k y ω => testAt e.N m g y fun X =>
        varZ0 (Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i)
          (e.nodeS ω k) X +
        varZ1 (Finset.univ.filter fun p : Site e.N × Site e.N =>
          ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) p.1 ∨
            ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) p.2) (e.nodeS ω k) X +
        varZplus (Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
          (ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.1 ∧
            ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.2.2) ∨
          Q * ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.2.1) (e.nodeS ω k) X) jt ≤
      c₁⁻¹ * (e.cInt hν gr 𝒜 (fun k y ω => testAt e.N m g y fun X =>
          scoreVstar (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
            (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
            (fun a => e.gridScore gr C₅ r ω k a.1)) jt +
        e.cInt hν gr 𝒜 (fun k y ω => testAt e.N m g y fun X =>
          scoreV1or (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
            (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
            (fun a => e.gridScore gr C₅ r ω k a.1)) jt +
        e.cInt hν gr 𝒜 (fun k y ω => testAt e.N m g y fun X =>
          scoreVplus (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
            (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
            (fun a => e.gridScore gr C₅ r ω k a.1)) jt) +
      e.cInt hν gr 𝒜 (fun k y ω => testAt e.N m g y fun X =>
        ∑ j ∈ Finset.univ.filter (fun j => Q * ρ (clockTime gr k) ^ 2 ≤
            e.physE (e.nodeS ω k) j),
          ∑ i ∈ (Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤
            e.physE (e.nodeS ω k) i)ᶜ,
            (scatW (e.nodeS ω k) j i + scatW (e.nodeS ω k) i j) / scatAlpha (e.nodeS ω k) i *
              rowEn (scatW (e.nodeS ω k)) X i) jt +
      e.cInt hν gr 𝒜 (fun _ y ω => testAt e.N m g y fun _ =>
        G.indicator (fun _ => 3 * (Fintype.card (Site e.N) * (Fintype.card (Site e.N) *
          (4 * 64)))) ω) jt := by
  set Bd : ℝ := 3 * (Fintype.card (Site e.N) * (Fintype.card (Site e.N) * (4 * 64))) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hncp' : 0 < e.ncp := hncp
  have hS : ∀ k i j, Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => e.nodeS q.1 k i j :=
    fun k i j => (tb_nodeS_meas e k i j).comp measurable_fst
  have hX : ∀ l, Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => sphereTest e.N (2 ^ m) q.2 l :=
    fun l => (tb_sphereTest_cont e.N _ l).measurable.comp measurable_snd
  have hE : ∀ k a, Measurable fun q : e.GridΩ ng × (ℝ × ℝ) => e.physE (e.nodeS q.1 k) a :=
    fun k a => (tb_physE_meas e k a).comp measurable_fst
  have hsel : ∀ k a, MeasurableSet {q : e.GridΩ ng × (ℝ × ℝ) |
      ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS q.1 k) a} :=
    fun k a => measurableSet_le measurable_const (hE k a)
  have hJ : ∀ k a, MeasurableSet {q : e.GridΩ ng × (ℝ × ℝ) |
      Q * ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS q.1 k) a} :=
    fun k a => measurableSet_le measurable_const (hE k a)
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hdist : ∀ x (l a : Site e.N), ‖sphereTest e.N (2 ^ m) x l - sphereTest e.N (2 ^ m) x a‖ ^ 2
      ≤ 64 := fun x l a => tb_sphere_dist h2m hm x l a
  have m1 : ∀ k, Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
      varZ0 (Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS q.1 k) i)
          (e.nodeS q.1 k) (sphereTest e.N (2 ^ m) q.2) +
        varZ1 (Finset.univ.filter fun p : Site e.N × Site e.N =>
          ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS q.1 k) p.1 ∨
            ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS q.1 k) p.2) (e.nodeS q.1 k)
              (sphereTest e.N (2 ^ m) q.2) +
        varZplus (Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
          (ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS q.1 k) t.1 ∧
            ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS q.1 k) t.2.2) ∨
          Q * ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS q.1 k) t.2.1) (e.nodeS q.1 k)
            (sphereTest e.N (2 ^ m) q.2) := fun k =>
    tb_Zsel_meas (hS k) hX
      (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsel k a)
      (fun a => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hsel k a.1).union (hsel k a.2))
      (fun a => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((hsel k a.1).inter (hsel k a.2.2)).union (hJ k a.2.1))
  have m4 : ∀ k, Measurable fun q : e.GridΩ ng × (ℝ × ℝ) =>
      ∑ j ∈ Finset.univ.filter (fun j => Q * ρ (clockTime gr k) ^ 2 ≤
        e.physE (e.nodeS q.1 k) j),
      ∑ i ∈ (Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS q.1 k) i)ᶜ,
        (scatW (e.nodeS q.1 k) j i + scatW (e.nodeS q.1 k) i j) / scatAlpha (e.nodeS q.1 k) i *
          rowEn (scatW (e.nodeS q.1 k)) (sphereTest e.N (2 ^ m) q.2) i := fun k =>
    tb_mid_meas (hS k) hX
      (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hJ k a)
      (fun a => by
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hsel k a).compl)
  have h := tb_comb6 e gr hmass hg m h𝒜 jt
    (fun k ω X => varZ0 (Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤
        e.physE (e.nodeS ω k) i) (e.nodeS ω k) X +
      varZ1 (Finset.univ.filter fun p : Site e.N × Site e.N =>
        ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) p.1 ∨
          ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) p.2) (e.nodeS ω k) X +
      varZplus (Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
        (ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.1 ∧
          ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.2.2) ∨
        Q * ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.2.1) (e.nodeS ω k) X)
    (fun k ω X => scoreVstar (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
      (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
      (fun a => e.gridScore gr C₅ r ω k a.1))
    (fun k ω X => scoreV1or (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
      (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
      (fun a => e.gridScore gr C₅ r ω k a.1))
    (fun k ω X => scoreVplus (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
      (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k)) (fun a => X a.1)
      (fun a => e.gridScore gr C₅ r ω k a.1))
    (fun k ω X => ∑ j ∈ Finset.univ.filter (fun j => Q * ρ (clockTime gr k) ^ 2 ≤
        e.physE (e.nodeS ω k) j),
      ∑ i ∈ (Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i)ᶜ,
        (scatW (e.nodeS ω k) j i + scatW (e.nodeS ω k) i j) / scatAlpha (e.nodeS ω k) i *
          rowEn (scatW (e.nodeS ω k)) X i)
    (fun _ ω _ => G.indicator (fun _ => Bd) ω)
    (fun k => ⟨m1 k,
      tb_node_meas e gr C₅ r r m k (Ψ := fun 𝒜 S X θ _ => scoreVstar 𝒜 S X θ)
        (fun 𝒜 _ hS _ hX _ _ hθ _ => tb_Vst_meas hS hX hθ 𝒜),
      tb_node_meas e gr C₅ r r m k (Ψ := fun 𝒜 S X θ _ => scoreV1or 𝒜 S X θ)
        (fun 𝒜 _ hS _ hX _ _ hθ _ => tb_V1o_meas hS hX hθ 𝒜),
      tb_node_meas e gr C₅ r r m k (Ψ := fun 𝒜 S X θ _ => scoreVplus 𝒜 S X θ)
        (fun 𝒜 _ hS _ hX _ _ hθ _ => tb_Vp_meas hS hX hθ 𝒜),
      m4 k,
      (measurable_const.indicator hG).comp measurable_fst⟩)
    Bd (Fintype.card (CopyIdx (Site e.N) e.ncp) * 64 +
        Fintype.card (CopyIdx (Site e.N) e.ncp) * (Fintype.card (CopyIdx (Site e.N) e.ncp) * 64))
      (Fintype.card (CopyIdx (Site e.N) e.ncp) * (Fintype.card (CopyIdx (Site e.N) e.ncp) * 64))
      (Fintype.card (CopyIdx (Site e.N) e.ncp) * (Fintype.card (CopyIdx (Site e.N) e.ncp) *
        (Fintype.card (CopyIdx (Site e.N) e.ncp) * 64)))
      (Fintype.card (Site e.N) * (Fintype.card (Site e.N) * (8 * 64))) Bd
    (fun k ω hω x => ⟨tb_abs_le (tb_Zsel_bd (tb_state_unit e hω hτ0 hτ1 _ _) (hdist x) _ _ _),
      tb_node_bd e gr hτ0 hτ1 hncp' hC₅ r r hm k (Ψ := fun 𝒜 S X θ _ => scoreVstar 𝒜 S X θ)
        (fun 𝒜 _ _ _ _ hS hX hθ _ => tb_abs_le (tb_bound_Vst hS (by norm_num) hX hθ 𝒜)) ω hω x,
      tb_node_bd e gr hτ0 hτ1 hncp' hC₅ r r hm k (Ψ := fun 𝒜 S X θ _ => scoreV1or 𝒜 S X θ)
        (fun 𝒜 _ _ _ _ hS hX hθ _ => tb_abs_le (tb_bound_V1o hS (by norm_num) hX hθ 𝒜)) ω hω x,
      tb_node_bd e gr hτ0 hτ1 hncp' hC₅ r r hm k (Ψ := fun 𝒜 S X θ _ => scoreVplus 𝒜 S X θ)
        (fun 𝒜 _ _ _ _ hS hX hθ _ => tb_abs_le (tb_bound_Vp hS (by norm_num) hX hθ 𝒜)) ω hω x,
      tb_abs_le (tb_mid_bd (tb_state_unit e hω hτ0 hτ1 _ _) (by norm_num) (hdist x) _ _),
      by
        by_cases hωG : ω ∈ G
        · rw [Set.indicator_of_mem hωG, abs_of_nonneg hBd0]
        · rw [Set.indicator_of_notMem hωG, abs_zero]; exact hBd0⟩)
    (-1) c₁⁻¹ c₁⁻¹ c₁⁻¹ 1 1
    ((tb_ae_nonneg e gr).mono fun ω hω k hk x => by
      have hSu : e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ :=
        tb_state_unit e hω hτ0 hτ1 (clockRung ω.2 k) (clockY ω.2 k)
      have hSh := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (e.nodeA ω k) hSu
      have hθ := fun a : CopyIdx (Site e.N) e.ncp => tb_score_mem e gr hC₅ r ω k a.1
      have hXc : ∀ l a : CopyIdx (Site e.N) e.ncp,
          ‖sphereTest e.N (2 ^ m) x l.1 - sphereTest e.N (2 ^ m) x a.1‖ ^ 2 ≤ 64 :=
        fun l a => hdist x l.1 a.1
      have v1 := (tb_bound_Vst hSh (by norm_num) hXc hθ
        (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k))).1
      have v2 := (tb_bound_V1o hSh (by norm_num) hXc hθ
        (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k))).1
      have v3 := (tb_bound_Vp hSh (by norm_num) hXc hθ
        (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0) (e.nodeA ω k))).1
      have hci : 0 ≤ c₁⁻¹ := inv_nonneg.2 hc₁.le
      have hmid := (tb_mid_bd hSu (by norm_num) (hdist x)
        (Finset.univ.filter (fun j => Q * ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) j))
        (Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i)ᶜ).1
      by_cases hωG : ω ∉ G
      · rw [Set.indicator_of_notMem hωG]
        have hpt := tb_point e gr hC₅ hc₁ hτ0 hτ1 hncp hMP hp r ρ hr hρ ω hω k
          (hcount ω hωG k hk) (Q := Q) (sphereTest e.N (2 ^ m) x)
        have := mul_nonneg hci (add_nonneg (add_nonneg v1 v2) v3)
        nlinarith
      · rw [Set.indicator_of_mem (not_not.1 hωG)]
        have hz := (tb_Zsel_bd hSu (hdist x)
          (Finset.univ.filter fun i => ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i)
          (Finset.univ.filter fun p : Site e.N × Site e.N =>
            ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) p.1 ∨
              ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) p.2)
          (Finset.univ.filter fun t : Site e.N × Site e.N × Site e.N =>
            (ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.1 ∧
              ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.2.2) ∨
            Q * ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) t.2.1)).2
        have h1 := mul_nonneg hci v1
        have h2 := mul_nonneg hci v2
        have h3 := mul_nonneg hci v3
        linarith)
  linarith

end Sel

section Scale

/-- `ℬ^{C₀} ≥ 1`. -/
private theorem tb_E_ge {lb C₀ : ℝ} (hlb : 0 ≤ lb) (hC₀ : 0 ≤ C₀) : 1 ≤ Real.exp (lb * C₀) :=
  Real.one_le_exp (mul_nonneg hlb hC₀)

/-- `exp(a) exp(b) = exp(a + b)` in the form used for the error rows. -/
private theorem tb_E_sq_mul {lb C₀ Perr : ℝ} :
    Real.exp (lb * C₀) * Real.exp (lb * C₀) * Real.exp (-((2 * C₀ + Perr + 1) * lb)) =
      Real.exp (-((Perr + 1) * lb)) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- The terminal error row: `a f q ≤ 2 ℬ^{−(P_err+1)}` for `0 ≤ a ≤ 1 + ℬ^{C₀}`, `f ≤ ℬ^{C₀}` and
`0 ≤ q ≤ ℬ^{−(2C₀+P_err+1)}`. -/
private theorem tb_e_term {a f q lb C₀ Perr : ℝ} (hlb : 0 ≤ lb) (hC₀ : 0 ≤ C₀) (ha0 : 0 ≤ a)
    (ha : a ≤ 1 + Real.exp (lb * C₀)) (hf : f ≤ Real.exp (lb * C₀)) (hq0 : 0 ≤ q)
    (hq : q ≤ Real.exp (-((2 * C₀ + Perr + 1) * lb))) :
    a * f * q ≤ 2 * Real.exp (-((Perr + 1) * lb)) := by
  have hE := tb_E_ge hlb hC₀
  set E := Real.exp (lb * C₀)
  have h1 : a * f * q ≤ a * E * q := by nlinarith [mul_nonneg ha0 hq0]
  have h2 : a * E * q ≤ 2 * E * E * q := by
    have : a ≤ 2 * E := by linarith
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ E) hq0
    nlinarith
  have h3 : E * E * q ≤ E * E * Real.exp (-((2 * C₀ + Perr + 1) * lb)) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  rw [tb_E_sq_mul] at h3
  linarith

/-- The centroid, gap and middle error rows: `f (t q) ≤ ℬ^{−(P_err+1)}` for `0 ≤ t ≤ ℬ^{C₀}`,
`f ≤ ℬ^{C₀}` and `0 ≤ q ≤ ℬ^{−(2C₀+P_err+1)}`. -/
private theorem tb_e_cent {t f q lb C₀ Perr : ℝ} (hlb : 0 ≤ lb) (hC₀ : 0 ≤ C₀) (ht0 : 0 ≤ t)
    (ht : t ≤ Real.exp (lb * C₀)) (hf : f ≤ Real.exp (lb * C₀)) (hq0 : 0 ≤ q)
    (hq : q ≤ Real.exp (-((2 * C₀ + Perr + 1) * lb))) :
    f * (t * q) ≤ Real.exp (-((Perr + 1) * lb)) := by
  have hE := tb_E_ge hlb hC₀
  set E := Real.exp (lb * C₀)
  have h1 : f * (t * q) ≤ E * (t * q) := mul_le_mul_of_nonneg_right hf (mul_nonneg ht0 hq0)
  have h2 : E * (t * q) ≤ E * E * q := by
    have := mul_le_mul_of_nonneg_right ht hq0
    nlinarith
  have h3 : E * E * q ≤ E * E * Real.exp (-((2 * C₀ + Perr + 1) * lb)) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  rw [tb_E_sq_mul] at h3
  linarith

/-- `ℬ^{−a} ≤ ℬ^{−b}` for `b ≤ a`. -/
private theorem tb_exp_neg_le {lb a b : ℝ} (hlb : 0 ≤ lb) (h : b ≤ a) :
    Real.exp (-(a * lb)) ≤ Real.exp (-(b * lb)) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- The last rung: `t f ≤ ℬ^{2C₀}` and `ℬ^{2C₀}/2^K ≤ ℬ^{−(P_err+1)}` when `2^K ≥ ℬ^{D_v}`. -/
private theorem tb_e_end {t f lb C₀ Perr Dv : ℝ} {K : ℕ} (hlb : 0 ≤ lb) (hC₀ : 0 ≤ C₀)
    (ht0 : 0 ≤ t) (ht : t ≤ Real.exp (lb * C₀)) (hf : f ≤ Real.exp (lb * C₀))
    (hK : Dv * lb ≤ K * Real.log 2) (hDv : 2 * C₀ + Perr + 1 ≤ Dv) :
    t * f ≤ Real.exp (lb * C₀) * Real.exp (lb * C₀) ∧
      Real.exp (lb * C₀) * Real.exp (lb * C₀) / 2 ^ K ≤ Real.exp (-((Perr + 1) * lb)) := by
  have hE := tb_E_ge hlb hC₀
  refine ⟨?_, ?_⟩
  · have h1 : t * f ≤ t * Real.exp (lb * C₀) := mul_le_mul_of_nonneg_left hf ht0
    have h2 : t * Real.exp (lb * C₀) ≤ Real.exp (lb * C₀) * Real.exp (lb * C₀) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    linarith
  · rw [tb_two_pow, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    nlinarith

/-- The martingale row: `(1 + 6C₅T) C_m (R/L) √((1 + log(L/R)) T f) ≤ 2 C_m (1 + 6C₅)
ℬ^{−(P_err+1)}` for `1 ≤ R`, `ℬ^{C₂} R ≤ L ≤ N`, `log N, T, f ≤ ℬ^{C₀}` and
`C₂ ≥ P_err + 4C₀ + 1`. -/
private theorem tb_e_mart {Cm C₅ T f R L N lb C₀ C₂ Perr : ℝ} (hCm : 0 < Cm) (hC₅ : 0 ≤ C₅)
    (hlb : 0 ≤ lb) (hC₀ : 0 ≤ C₀) (hR : 1 ≤ R) (hRL : Real.exp (lb * C₂) * R ≤ L) (hLN : L ≤ N)
    (hN : Real.log N ≤ Real.exp (lb * C₀)) (hT0 : 0 < T) (hT : T ≤ Real.exp (lb * C₀))
    (hf : f ≤ Real.exp (lb * C₀)) (hPerr : 0 ≤ Perr) (hC₂ : Perr + 4 * C₀ + 1 ≤ C₂) :
    (1 + 6 * C₅ * T) * (Cm * (R / L) * Real.sqrt ((1 + Real.log (L / R)) * T * f)) ≤
      2 * Cm * (1 + 6 * C₅) * Real.exp (-((Perr + 1) * lb)) := by
  have hE := tb_E_ge hlb hC₀
  set E := Real.exp (lb * C₀) with hEdef
  have hR0 : 0 < R := by linarith
  have hB2 : 0 < Real.exp (lb * C₂) := Real.exp_pos _
  have hB21 : 1 ≤ Real.exp (lb * C₂) := Real.one_le_exp (mul_nonneg hlb (by linarith))
  have hRL' : R ≤ L := by nlinarith
  have hL : 0 < L := hR0.trans_le hRL'
  have hlog0 : 0 ≤ Real.log (L / R) := Real.log_nonneg ((one_le_div hR0).2 hRL')
  have hlogN : Real.log (L / R) ≤ E := by
    have h1 : L / R ≤ L := div_le_self hL.le hR
    have h2 := Real.log_le_log (div_pos hL hR0) h1
    have h3 := Real.log_le_log hL hLN
    linarith
  have hy : (1 + Real.log (L / R)) * T * f ≤ (1 + E) * E * E := by
    have h1 : (1 + Real.log (L / R)) * T * f ≤ (1 + Real.log (L / R)) * T * E :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    have h2 : (1 + Real.log (L / R)) * T ≤ (1 + E) * E :=
      mul_le_mul (by linarith) hT hT0.le (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ E)
    linarith
  have hs : Real.sqrt ((1 + Real.log (L / R)) * T * f) ≤ 2 * E ^ 3 := by
    refine (Real.sqrt_le_sqrt hy).trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : (1 + E) * E * E ≤ 2 * E ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hE (sq_nonneg E)]
    have h2 : 2 * E ^ 3 ≤ (2 * E ^ 3) ^ 2 := by nlinarith [pow_le_pow_left₀ zero_le_one hE 3]
    linarith
  have hq : R / L ≤ Real.exp (-(lb * C₂)) := by
    rw [div_le_iff₀ hL]
    have := mul_le_mul_of_nonneg_left hRL (Real.exp_pos (-(lb * C₂))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  have hc : 1 + 6 * C₅ * T ≤ (1 + 6 * C₅) * E := by nlinarith
  calc (1 + 6 * C₅ * T) * (Cm * (R / L) * Real.sqrt ((1 + Real.log (L / R)) * T * f))
      ≤ ((1 + 6 * C₅) * E) * (Cm * Real.exp (-(lb * C₂)) * (2 * E ^ 3)) :=
        mul_le_mul hc (mul_le_mul (mul_le_mul_of_nonneg_left hq hCm.le) hs (Real.sqrt_nonneg _)
          (by positivity)) (by positivity) (by positivity)
    _ = 2 * Cm * (1 + 6 * C₅) * (E ^ 4 * Real.exp (-(lb * C₂))) := by ring
    _ ≤ 2 * Cm * (1 + 6 * C₅) * Real.exp (-((Perr + 1) * lb)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hEdef, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
        push_cast
        nlinarith

/-- The small-count row: `t B_d P ≤ η/2` for `0 ≤ t ≤ T`, `P ≤ |Λ| e^{−n_cp e^{−T}/8}` and
`n_cp ≥ 16 T B_d |Λ| e^T/η`. -/
private theorem tb_err_small {T Bd cd η ncp P t : ℝ} (hT : 0 ≤ T) (hBd : 0 ≤ Bd) (hcd : 0 ≤ cd)
    (hη : 0 < η) (hncp : 0 ≤ ncp) (ht : t ≤ T) (hP0 : 0 ≤ P)
    (hP : P ≤ cd * Real.exp (-(ncp * Real.exp (-T) / 8)))
    (hNE : 16 * T * Bd * cd * Real.exp T / η ≤ ncp) : t * (Bd * P) ≤ η / 2 := by
  set x := ncp * Real.exp (-T) / 8 with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx1 : Real.exp (-x) * (1 + x) ≤ 1 := by
    have := Real.add_one_le_exp x
    have h := mul_le_mul_of_nonneg_left this (Real.exp_pos (-x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  have hY0 : 0 ≤ T * Bd * cd := by positivity
  have hηx : 2 * (T * Bd * cd) ≤ η * x := by
    have h3 := mul_le_mul_of_nonneg_right hNE (Real.exp_pos (-T)).le
    rw [div_mul_eq_mul_div, mul_assoc _ (Real.exp T), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one, div_le_iff₀ hη] at h3
    rw [hxdef]; linarith
  have h4 : t * (Bd * P) ≤ T * Bd * cd * Real.exp (-x) := by
    calc t * (Bd * P) ≤ T * (Bd * (cd * Real.exp (-x))) :=
          mul_le_mul ht (mul_le_mul_of_nonneg_left hP hBd) (mul_nonneg hBd hP0) hT
      _ = _ := by ring
  have h5 : T * Bd * cd * Real.exp (-x) ≤ η / 2 := by
    have hpos : 0 < 1 + x := by linarith
    refine le_of_mul_le_mul_right ?_ hpos
    have := mul_le_mul_of_nonneg_left hx1 hY0
    nlinarith
  linarith

end Scale

section Grid

/-- `s_0 = 0`. -/
private theorem tb_time_zero {n : ℕ} (gr : GridNodes n) : clockTime gr 0 = 0 := by
  simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero

/-- `s_j ≥ 0`. -/
private theorem tb_time_nonneg {n : ℕ} (gr : GridNodes n) (j : ℕ) : 0 ≤ clockTime gr j :=
  (tb_time_zero gr).symm.le.trans (tb_time_mono gr (Nat.zero_le j))

/-- `s_j ≤ T` for `j ≤ n` on a grid that ends at `T`. -/
private theorem tb_time_le {n : ℕ} {gr : GridNodes n} {h₀ T : ℝ} (hfit : GridFits gr h₀ T)
    {j : ℕ} (hj : j ≤ n) : clockTime gr j ≤ T :=
  hfit.2 ▸ tb_time_mono gr hj

/-- `Σ_{k<j} (s_{k+1} − s_k) = s_j`. -/
private theorem tb_sum_step {n : ℕ} (gr : GridNodes n) (j : ℕ) :
    ∑ k ∈ Finset.range j, clockStep gr k = clockTime gr j := by
  have := Finset.sum_range_sub (fun i => clockTime gr i) j
  rw [tb_time_zero, sub_zero] at this
  rw [← this]; rfl

/-- A grid of mesh at most `h₀` has mesh at most `h₁ ≥ h₀`. -/
private theorem tb_fit_mono {n : ℕ} {gr : GridNodes n} {h₀ h₁ T : ℝ} (hfit : GridFits gr h₀ T)
    (h : h₀ ≤ h₁) : GridFits gr h₁ T :=
  ⟨fun k hk => (hfit.1 k hk).trans h, hfit.2⟩

/-- A density with `‖g‖_∞ ≤ C_g L⁻²` has `‖g‖_∞ ≤ L′⁻²` at `L′ = L/(1 + C_g)`. -/
private theorem tb_dens_one {N : ℕ} {Cg L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N Cg L g)
    (hL : 0 < L) (hCg : 0 ≤ Cg) : TorusDensity N 1 (L / (1 + Cg)) g := by
  refine ⟨hg.meas, hg.nonneg, fun x => ?_, hg.periodic, hg.mass⟩
  have h1 := hg.le x
  have h2 : Cg / L ^ 2 ≤ 1 / (L / (1 + Cg)) ^ 2 := by
    rw [div_pow, one_div_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  linarith

end Grid

section Curves

variable {C₄ K Dv : ℝ} {b : ℝ → ℕ}

/-- `r_k > 0`. -/
private theorem tb_rk_pos (k : ℕ) (s : ℝ) : 0 < ladderCurve C₄ K Dv b k s := by
  rw [tb_ladder_exp]; exact Real.exp_pos _

/-- `r_k` is nondecreasing when `b` is. -/
private theorem tb_rk_mono (hb : Monotone b) (k : ℕ) : Monotone (ladderCurve C₄ K Dv b k) := by
  intro v s hvs
  rw [tb_ladder_exp, tb_ladder_exp, Real.exp_le_exp]
  have : (b v : ℝ) ≤ b s := by exact_mod_cast hb hvs
  nlinarith [Real.log_pos one_lt_two]

/-- `r_k(s)/r_k(v) ≤ 2^{C₁(1+s−v)}` when `b(s) − b(v) ≤ C₁(1+s−v)`. -/
private theorem tb_rk_growth {C₁ : ℝ}
    (hb : ∀ v s, 0 ≤ v → v ≤ s → ((b s : ℝ) - b v) ≤ C₁ * (1 + s - v)) (k : ℕ) :
    ∀ v s, 0 ≤ v → v ≤ s →
      ladderCurve C₄ K Dv b k s / ladderCurve C₄ K Dv b k v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v)) := by
  intro v s hv hvs
  rw [tb_ladder_exp, tb_ladder_exp, ← Real.exp_sub, Real.rpow_def_of_pos two_pos,
    Real.exp_le_exp]
  have := hb v s hv hvs
  nlinarith [Real.log_pos one_lt_two]

/-- `r_{k+1} ≤ r_k`. -/
private theorem tb_rk_succ (hDv : 0 ≤ Dv) (k : ℕ) (s : ℝ) :
    ladderCurve C₄ K Dv b (k + 1) s ≤ ladderCurve C₄ K Dv b k s := by
  rw [tb_ladder_exp, tb_ladder_exp, Real.exp_le_exp]
  push_cast
  nlinarith [pow_two_nonneg (Real.log K ^ 2), mul_nonneg hDv (pow_two_nonneg (Real.log K ^ 2))]

/-- `r_0(s) = 2^{h_v} 2^{b(s)}`. -/
private theorem tb_rk_zero (s : ℝ) :
    ladderCurve C₄ K Dv b 0 s = (2 : ℝ) ^ threshIdx C₄ K * 2 ^ b s := by
  simp [ladderCurve]

end Curves

section NodeNonneg

variable (e : Experiment) {ng : ℕ} (gr : GridNodes ng)

/-- At a sample with nonnegative strengths the score functionals `V₀, V₁^∧, V_*, V₊` of
node `k` at the sphere test of radius `2^n ≤ N` are nonnegative. -/
private theorem tb_node_nonneg (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {C₅ : ℝ}
    (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N) (k : ℕ) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) (x : ℝ × ℝ) :
    0 ≤ scoreV0 (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
        (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
        (fun a => sphereTest e.N (2 ^ n) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1) ∧
    0 ≤ scoreV1and (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
        (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
        (fun a => sphereTest e.N (2 ^ n) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1) ∧
    0 ≤ scoreVstar (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
        (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
        (fun a => sphereTest e.N (2 ^ n) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1) ∧
    0 ≤ scoreVplus (activeCopies (Finset.univ.filter fun x : Site e.N => ω.1.2 x ≠ 0)
        (e.nodeA ω k)) (copyMatrix e.τ (e.nodeA ω k) (e.nodeS ω k))
        (fun a => sphereTest e.N (2 ^ n) x a.1) (fun a => e.gridScore gr C₅ r ω k a.1) := by
  have hSh := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (e.nodeA ω k)
    (tb_state_unit e hω hτ0 hτ1 (clockRung ω.2 k) (clockY ω.2 k))
  have hX : ∀ l a : CopyIdx (Site e.N) e.ncp,
      ‖sphereTest e.N (2 ^ n) x l.1 - sphereTest e.N (2 ^ n) x a.1‖ ^ 2 ≤ 64 :=
    fun l a => tb_sphere_dist (by positivity) hn x l.1 a.1
  have hθ := fun a : CopyIdx (Site e.N) e.ncp => tb_score_mem e gr hC₅ r ω k a.1
  exact ⟨(tb_bound_V0 hSh hX hθ _).1, (tb_bound_V1 hSh hX hθ _).1,
    (tb_bound_Vst hSh (by norm_num) hX hθ _).1, (tb_bound_Vp hSh (by norm_num) hX hθ _).1⟩

end NodeNonneg

set_option maxHeartbeats 1000000 in
-- the proof instantiates the seven inputs at every rung of the ladder
/-- (42.18) with its extension in §42.4.3. -/
theorem moving_threshold {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ C₀ C₃ Perr Cg : ℝ, 0 ≤ C₀ → 0 ≤ C₃ → 0 < Perr → 0 < Cg →
    ∃ C₂₀ C₄₀ : ℝ, ∀ C₂ C₄ : ℝ, C₂₀ ≤ C₂ → C₄₀ ≤ C₄ → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    let ℬ := boxScale K
    let Dv := Perr + 3 * C₀ + 11
    ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, 2 < T → Real.log 8 ≤ T → 0 < q → 0 < e.τ →
      e.τ ≤ Real.exp (-(2 * T)) → T ≤ ℬ ^ C₀ → Real.log e.N ≤ ℬ ^ C₀ →
      (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T ∧
        (e.withNcp ncp).fsup T ≤ ℬ ^ C₀ ∧
        ε * (1 + T) * (e.withNcp ncp).fsup T ≤ ℬ ^ (-(Perr + 3))) →
    ∀ (m : ℕ), (2 : ℝ) ^ m ≤ e.N → ∀ L : ℝ, ℬ ^ C₂ * 2 ^ m ≤ L → L ≤ e.N →
    ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N Cg L g →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (jt : ℕ), jt ≤ ng →
      ∀ b : ℝ → ℕ, Monotone b → (∀ s, b s ≤ m) →
      (∀ v s, 0 ≤ v → v ≤ s → ((b s : ℝ) - b v) ≤ C₁ * (1 + s - v)) →
      ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      let rst := fun s => (2 : ℝ) ^ threshIdx C₄ K * 2 ^ b s
      let hi := fun (ω : e'.GridΩ ng) (k : ℕ) (i : Site e'.N) =>
        rst (clockTime gr k) ^ 2 ≤ e'.physE (e'.nodeS ω k) i
      let Zsel := fun (k : ℕ) (y : ℝ × ℝ) (ω : e'.GridΩ ng) => testAt e'.N m g y fun X =>
        varZ0 (Finset.univ.filter (hi ω k)) (e'.nodeS ω k) X +
        varZ1 (Finset.univ.filter fun p => hi ω k p.1 ∨ hi ω k p.2) (e'.nodeS ω k) X +
        varZplus (Finset.univ.filter fun t => (hi ω k t.1 ∧ hi ω k t.2.2) ∨
          ℬ ^ (2 * Dv) * rst (clockTime gr k) ^ 2 ≤ e'.physE (e'.nodeS ω k) t.2.1)
          (e'.nodeS ω k) X
      let gB := fun (y : ℝ × ℝ) (ω : e'.GridΩ ng) => ∫ x in torusBox e'.N, g (y - x) *
        testB (scatW (e'.nodeS ω jt)) m (b (clockTime gr jt)) x
      let gZ := fun (k : ℕ) (y : ℝ × ℝ) (ω : e'.GridΩ ng) => ∫ x in torusBox e'.N, g (y - x) *
        testZ (scatW (e'.nodeS ω k)) (Finset.univ.filter fun i =>
          ℬ ^ C₃ * (2 : ℝ) ^ (2 * b (clockTime gr k)) ≤ e'.physE (e'.nodeS ω k) i) m x
      e'.cInt hν gr 𝒜 Zsel jt ≤
        C * e'.cAvg hν gr 𝒜 gB + C * e'.cInt hν gr 𝒜 gZ jt + ℬ ^ (-Perr) + η := by
  obtain ⟨ξG, hξG, hGL⟩ := grid_lines hχ
  obtain ⟨ξS, hξS, hSE⟩ := score_errors hχ C₁ 1 hC₁ one_pos
  obtain ⟨c, CL, hc, hCL, hGL1⟩ := hGL (min ξG ξS) (lt_min hξG hξS) (min_le_left _ _)
  obtain ⟨Cη, hCη, hGL2⟩ := hGL1 (min (c / 2) (1 / 2)) (lt_min (by positivity) (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨C5T, CT, hCT, hTT⟩ := terminal_terms hχ C₁ hC₁
  obtain ⟨C5Z, CZ, hCZ, hCZT⟩ := centroid_terms hχ C₁ hC₁
  obtain ⟨C5S, CSE, hCSE, hSE1⟩ := hSE (min ξG ξS) (lt_min hξG hξS) (min_le_right _ _)
  obtain ⟨c₁, hc₁, hMPa⟩ := movingThreshold_passage.{0, 0}
  obtain ⟨C₅, hC₅def⟩ : ∃ C₅ : ℝ, C₅ = max 0 (max C5S (max C5T C5Z)) := ⟨_, rfl⟩
  have hC₅0 : 0 ≤ C₅ := hC₅def ▸ le_max_left _ _
  have hC₅S : C5S ≤ C₅ := hC₅def ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC₅T : C5T ≤ C₅ :=
    hC₅def ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₅Z : C5Z ≤ C₅ :=
    hC₅def ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨γ1, hγ1def⟩ : ∃ γ1 : ℝ, γ1 = 3 / c + 2 * (Cη + 2 * C₅) / c / c := ⟨_, rfl⟩
  obtain ⟨γ2, hγ2def⟩ : ∃ γ2 : ℝ,
      γ2 = 1 + (CL + C₅) / c + 2 * ((Cη + 2 * C₅) * (CL + C₅) / c + Cη) / c := ⟨_, rfl⟩
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ, Γ = CL / c + 2 * ((Cη + 2 * C₅) * CL / c + Cη) / c +
      2 * Cη / c + (1 / c + 2 * ((Cη + 2 * C₅) / c + 1) / c) := ⟨_, rfl⟩
  have hγ1 : 0 < γ1 := by rw [hγ1def]; positivity
  have hγ2 : 0 < γ2 := by rw [hγ2def]; positivity
  have hΓ : 0 ≤ Γ := by rw [hΓdef]; positivity
  refine ⟨c₁⁻¹ * (CT * γ1 + CZ * γ2), by positivity, ?_⟩
  intro C₀ C₃ Perr Cg hC₀ hC₃ hPerr hCg
  refine ⟨Perr + 4 * C₀ + 1, (Perr + 3 * C₀ + 11) ^ 2 / Real.log 2 ^ 2 + 1, ?_⟩
  intro C₂ C₄ hC₂ hC₄
  obtain ⟨Cm, hCm, hGL3⟩ := hGL2 Cg hCg
  obtain ⟨Kδ, hKδdef⟩ : ∃ Kδ : ℝ, Kδ = c₁⁻¹ * (3 * (CT * γ1 + CZ * γ2) +
      Γ * (2 * CSE + 2 * Cm * (1 + 6 * C₅)) + 1 + (CT * γ1 + CZ * γ2) / CT +
      (CT * γ1 + CZ * γ2) / CZ + 3 * Γ) + 2 := ⟨_, rfl⟩
  have hKδ : 2 ≤ Kδ := by
    rw [hKδdef]
    have : 0 ≤ c₁⁻¹ * (3 * (CT * γ1 + CZ * γ2) + Γ * (2 * CSE + 2 * Cm * (1 + 6 * C₅)) + 1 +
      (CT * γ1 + CZ * γ2) / CT + (CT * γ1 + CZ * γ2) / CZ + 3 * Γ) := by positivity
    linarith
  refine ⟨max (Real.exp (2 * (Perr + 3 * C₀ + 11) + C₃ + 2 * C₀ + Perr + 1))
    (max (1 + Cg) Kδ), ?_⟩
  intro K hK ℬ Dv e hχe hM hmass T κc q ε hT2 hT8 hq hτ0 hτexp hTB hNB hInc m hm L hL1 hL2 g hg
    η hη
  -- the scale `ℬ = e^{lb}`, `lb = (log K)^4`
  have hB : ∀ y, ℬ ^ y = Real.exp (Real.log K ^ 4 * y) := fun y => tb_box_rpow K y
  obtain ⟨lb, hlbdef⟩ : ∃ lb : ℝ, lb = Real.log K ^ 4 := ⟨_, rfl⟩
  rw [← hlbdef] at hB
  have hDvdef : Dv = Perr + 3 * C₀ + 11 := rfl
  have hDv0 : 0 ≤ Dv := by rw [hDvdef]; linarith
  have hKexp : Real.exp (2 * Dv + C₃ + 2 * C₀ + Perr + 1) ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := (Real.exp_pos _).trans_le hKexp
  have hlogK : 2 * Dv + C₃ + 2 * C₀ + Perr + 1 ≤ Real.log K := by
    rw [Real.le_log_iff_exp_le hK0]; exact hKexp
  have hlogK1 : 1 ≤ Real.log K := by linarith
  have hlb : 2 * Dv + C₃ + 2 * C₀ + Perr + 1 ≤ lb := by
    rw [hlbdef]; exact hlogK.trans (le_self_pow₀ hlogK1 (by norm_num))
  have hlb0 : 0 ≤ lb := by linarith
  have hKB : K ≤ Real.exp lb := by
    calc K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
      _ ≤ Real.exp lb := Real.exp_le_exp.2 (by rw [hlbdef]; exact le_self_pow₀ hlogK1 (by norm_num))
  have hKδB : Kδ ≤ Real.exp lb := ((le_max_right _ _).trans (le_max_right _ _)).trans (hK.trans hKB)
  have hCgB : 1 + Cg ≤ Real.exp lb := ((le_max_left _ _).trans (le_max_right _ _)).trans (hK.trans
      hKB)
  rw [hB] at hTB hNB hL1
  have hInc' : ∀ ncp, 0 < ncp → (e.withNcp ncp).fsup T ≤ Real.exp (lb * C₀) ∧
      ε * (1 + T) * (e.withNcp ncp).fsup T ≤ Real.exp (-((Perr + 1) * lb)) := fun ncp h => by
    obtain ⟨-, h1, h2⟩ := hInc ncp h
    rw [hB] at h1 h2
    exact ⟨h1, h2.trans (Real.exp_le_exp.2 (by nlinarith))⟩
  -- the threshold index and the number of rungs
  have hh : C₄ * lb ^ 2 ≤ threshIdx C₄ K := by
    unfold threshIdx boxScale; rw [Real.log_exp, ← hlbdef]; exact Nat.le_ceil _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Kk, hKkdef⟩ : ∃ Kk : ℕ, Kk = ⌈Dv * lb / Real.log 2⌉₊ := ⟨_, rfl⟩
  have hKk1 : Dv * lb ≤ Kk * Real.log 2 := by
    rw [← div_le_iff₀ hlog2, hKkdef]; exact Nat.le_ceil _
  have hvk : ∀ k ≤ Kk, 2 * Dv * k * lb + C₃ * lb - 2 * threshIdx C₄ K * Real.log 2 ≤
      -((2 * C₀ + Perr + 1) * lb) := fun k hk =>
    tb_hv (by linarith) hC₀ hC₃ hPerr hC₄ hlb hh (by
      have h1 : (k : ℝ) ≤ Kk := by exact_mod_cast hk
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ Dv * lb / Real.log 2 by positivity)
      rw [← hKkdef] at h2
      linarith)
  -- the density at `L′ = L/(1 + C_g)` with constant `1`
  have hm1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hBC₂ : Real.exp lb ≤ Real.exp (lb * C₂) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_right hlb0 (by linarith))
  have hB1 : 1 ≤ Real.exp (lb * C₂) := (Real.one_le_exp hlb0).trans hBC₂
  have hmL : (2 : ℝ) ^ m ≤ L :=
    (le_mul_of_one_le_left (by positivity) hB1).trans hL1
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hmL
  have hmL' : (2 : ℝ) ^ m ≤ L / (1 + Cg) := by
    rw [le_div_iff₀ (by linarith)]
    calc (2 : ℝ) ^ m * (1 + Cg) ≤ 2 ^ m * Real.exp (lb * C₂) :=
          mul_le_mul_of_nonneg_left (hCgB.trans hBC₂) (by positivity)
      _ = Real.exp (lb * C₂) * 2 ^ m := mul_comm _ _
      _ ≤ L := hL1
  have hL'N : L / (1 + Cg) ≤ e.N :=
    (div_le_self hL0.le (by linarith)).trans hL2
  have hg1 := tb_dens_one hg hL0 hCg.le
  have hτ1 : e.τ < 1 := hτexp.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  -- the inputs
  obtain ⟨η', hη'def⟩ : ∃ η' : ℝ, η' = η / (2 * Kδ) := ⟨_, rfl⟩
  have hη' : 0 < η' := by rw [hη'def]; positivity
  obtain ⟨nG, hnG⟩ := hGL3 e hχe hM hmass T (by linarith) hτ0 hτ1 m L hmL hL2 g hg C₅ hC₅0 η' hη'
  obtain ⟨nT, hnT⟩ := hTT C₅ hC₅T e hχe hmass T (by linarith) hτ0 hτ1 m L Cg hmL hL2 g hg η' hη'
  obtain ⟨nZ, hnZ⟩ := hCZT C₅ hC₅Z e hχe hmass T (by linarith) hτ0 hτ1 m L Cg hmL hL2 g hg
    (ℬ ^ C₃ * 2 ^ (2 * m)) (by rw [hB]; positivity) η' hη'
  obtain ⟨nS, hnS⟩ := hSE1 C₅ hC₅S e hχe hM T κc q ε hT2 hq hτ0 hτexp (fun ncp h => (hInc ncp h).1)
    m (L / (1 + Cg)) hmL' hL'N g hg1 η' hη'
  -- the count event and the number of copies
  obtain ⟨Bd, hBddef⟩ : ∃ Bd : ℝ,
      Bd = 3 * (Fintype.card (Site e.N) * (Fintype.card (Site e.N) * (4 * 64))) := ⟨_, rfl⟩
  have hBd0 : 0 ≤ Bd := by rw [hBddef]; positivity
  obtain ⟨nC, hnCdef⟩ : ∃ nC : ℕ, nC = ⌈32 / e.τ⌉₊ + ⌈8 * Real.exp T⌉₊ +
      ⌈16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨max (max nG nT) (max (max nZ nS) nC), fun ncp hn => ?_⟩
  intro e'
  have hnG' : nG ≤ ncp := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnT' : nT ≤ ncp := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnZ' : nZ ≤ ncp := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hn
  have hnS' : nS ≤ ncp := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hn
  have hnC' : nC ≤ ncp := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hncp : 0 < ncp := by omega
  have hncpR : (⌈32 / e.τ⌉₊ : ℝ) + ⌈8 * Real.exp T⌉₊ +
      ⌈16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η⌉₊ ≤ ncp := by
    have : ⌈32 / e.τ⌉₊ + ⌈8 * Real.exp T⌉₊ +
        ⌈16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η⌉₊ ≤ ncp := by omega
    exact_mod_cast this
  have hc1 := Nat.le_ceil (32 / e.τ)
  have hc2 := Nat.le_ceil (8 * Real.exp T)
  have hc3 := Nat.le_ceil (16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η)
  have hc0 : (0 : ℝ) ≤ ⌈32 / e.τ⌉₊ := Nat.cast_nonneg _
  have hc0' : (0 : ℝ) ≤ ⌈8 * Real.exp T⌉₊ := Nat.cast_nonneg _
  have hc0'' : (0 : ℝ) ≤ ⌈16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η⌉₊ :=
    Nat.cast_nonneg _
  have hN32 : 32 ≤ (ncp : ℝ) * e.τ := by
    rw [← div_le_iff₀ hτ0]; linarith
  have hN8 : 8 * Real.exp T ≤ ncp := by linarith
  have hNE : 16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η ≤ ncp := by linarith
  obtain ⟨hν, h₀G, hh₀G, HG⟩ := hnG ncp hnG'
  obtain ⟨_hνT, h₀T, hh₀T, HT⟩ := hnT ncp hnT'
  obtain ⟨_hνZ, h₀Z, hh₀Z, HZ⟩ := hnZ ncp hnZ'
  obtain ⟨_hνS, h₀S, hh₀S, HS⟩ := hnS ncp hnS'
  refine ⟨hν, min (min h₀G h₀T) (min h₀Z h₀S), lt_min (lt_min hh₀G hh₀T) (lt_min hh₀Z hh₀S), ?_⟩
  intro ng gr hfit jt hjt b hbm hbm' hbg 𝒜 h𝒜 rst hi Zsel gB gZ
  have fG : GridFits gr h₀G T := tb_fit_mono hfit ((min_le_left _ _).trans (min_le_left _ _))
  have fT : GridFits gr h₀T T := tb_fit_mono hfit ((min_le_left _ _).trans (min_le_right _ _))
  have fZ : GridFits gr h₀Z T := tb_fit_mono hfit ((min_le_right _ _).trans (min_le_left _ _))
  have fS : GridFits gr h₀S T := tb_fit_mono hfit ((min_le_right _ _).trans (min_le_right _ _))
  have hτ1' : e'.τ < 1 := hτ1
  have HGk : ∀ k : ℕ, (c * (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) +
      (CL + C₅) * (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) + CL * (e'.cInt hν gr 𝒜 (fun j y ω =>
                  testAt e'.N m g y fun X =>
        markHH (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M) X +
        markRR (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M)
          (copyOmega e'.τ (e'.nodeA ω j)) X) jt) + (1 + 3 * C₅ * T) * (Cm * (2 ^ m / L) * Real.sqrt
              ((1 + Real.log (L / 2 ^ m)) * T * e'.fsup T)) + η') ∧
      c * (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) + min (c / 2) (1 / 2) * (e'.cInt hν gr 𝒜
                  (fun j y ω => testAt e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b (k + 1)) ω j a.1)) jt) +
      (Cη + 2 * C₅) * (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) + Cη * ((e'.cInt hν gr 𝒜 (fun j y ω =>
                  testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt
                  e'.N m g y fun X =>
        markHH (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M) X +
        markRR (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M)
          (copyOmega e'.τ (e'.nodeA ω j)) X) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y
              fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)
          (fun a => e'.gridScore gr C₅ (ladderCurve C₄ K Dv b (k + 1)) ω j a.1)) jt)) +
      (1 + 6 * C₅ * T) * (Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * e'.fsup
          T)) + η' := fun k =>
    HG ng gr fG (ladderCurve C₄ K Dv b k) (ladderCurve C₄ K Dv b (k + 1)) (fun s => ⟨tb_rk_pos _ _,
        tb_rk_succ hDv0 k s⟩)
      𝒜 h𝒜 jt hjt
  have HTk : ∀ k : ℕ, (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) + (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) ≤
      CT * e'.cAvg hν gr 𝒜 gB + CT * (1 + Real.log e'.N) * e'.fsup T * 4 ^ b (clockTime gr jt) /
        ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2 + η' := fun k =>
    HT ng gr fT (ladderCurve C₄ K Dv b k) (fun s => tb_rk_pos k s) (tb_rk_mono hbm k) (tb_rk_growth
        hbg k) jt
      hjt (b (clockTime gr jt)) (hbm' _) 𝒜 h𝒜
  have hΛ : ∀ s, 0 ≤ ℬ ^ C₃ * (2 : ℝ) ^ (2 * b s) ∧
      ℬ ^ C₃ * (2 : ℝ) ^ (2 * b s) ≤ ℬ ^ C₃ * 2 ^ (2 * m) := fun s => by
    rw [hB]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (by have := hbm' s; omega)) (Real.exp_pos _).le⟩
  have HZk : ∀ k : ℕ, (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤
      CZ * e'.cInt hν gr 𝒜 gZ jt + CZ * e'.fsup T * (∑ j ∈ Finset.range jt,
        clockStep gr j * (ℬ ^ C₃ * (2 : ℝ) ^ (2 * b (clockTime gr j))) /
          ladderCurve C₄ K Dv b k (clockTime gr j) ^ 2) + η' ∧
      (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ clockTime gr jt * e'.fsup T := fun k
                  =>
    HZ ng gr fZ (ladderCurve C₄ K Dv b k) (fun s => tb_rk_pos k s) (tb_rk_mono hbm k) (tb_rk_growth
        hbg k)
      (fun s => ℬ ^ C₃ * (2 : ℝ) ^ (2 * b s)) hΛ jt hjt 𝒜 h𝒜
  have HSk : ∀ k : ℕ, (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        markHH (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M) X +
        markRR (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M)
          (copyOmega e'.τ (e'.nodeA ω j)) X) jt) ≤ CSE * ε * (1 + T) * e'.fsup T + η' ∧
      (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)
          (fun a => e'.gridScore gr C₅ (ladderCurve C₄ K Dv b (k + 1)) ω j a.1)) jt) ≤ CSE * T *
              e'.fsup T * sSup ((fun s => (ladderCurve C₄ K Dv b (k + 1) s / ladderCurve C₄ K Dv b
                  k s) ^ 2) ''
        Set.Icc 0 (clockTime gr jt)) + η' := fun k =>
    HS ng gr fS (ladderCurve C₄ K Dv b k) (ladderCurve C₄ K Dv b (k + 1)) (fun s => ⟨tb_rk_pos _ _,
        tb_rk_succ hDv0 k s⟩)
      (tb_rk_mono hbm k) (tb_rk_mono hbm (k + 1))
      (fun v s hv hvs => ⟨tb_rk_growth hbg k v s hv hvs, tb_rk_growth hbg (k + 1) v s hv hvs⟩)
      𝒜 jt hjt
  clear HT HZ HS _hνT _hνZ _hνS
  -- the middle rows, the selection and the small-count event
  have HM : e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        ∑ j' ∈ Finset.univ.filter (fun j' => ℬ ^ (2 * Dv) * rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) j'),
          ∑ i ∈ (Finset.univ.filter fun i => rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) i)ᶜ,
            (scatW (e'.nodeS ω j) j' i + scatW (e'.nodeS ω j) i j') / scatAlpha (e'.nodeS ω j) i *
              rowEn (scatW (e'.nodeS ω j)) X i) jt ≤ 2 / ℬ ^ (2 * Dv) * clockTime gr jt * e'.fsup T
                  :=
    middle_rows_int e' hν hmass hτ0 hτ1' m hm hg hfit jt hjt 𝒜 h𝒜 rst (by rw [hB]; positivity)
  have hcnt4 : (4 : ℝ) ≤ (e'.ncp : ℝ) * Real.exp (-T) / 2 := by
    change (4 : ℝ) ≤ (ncp : ℝ) * Real.exp (-T) / 2
    have h1 := mul_le_mul_of_nonneg_right hN8 (Real.exp_pos (-T)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
    linarith
  have hGm : MeasurableSet {ω : e'.GridΩ ng | ∃ i, (openCount (e'.nodeA ω ng) i : ℝ) ≤
        e'.ncp * Real.exp (-clockTime gr ng) / 2} := tb_bad_meas e' ng _
  have HSel : e'.cInt hν gr 𝒜 Zsel jt ≤ c₁⁻¹ * ((e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y
      fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt
                  e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt
                  e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt)) +
      e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        ∑ j' ∈ Finset.univ.filter (fun j' => ℬ ^ (2 * Dv) * rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) j'),
          ∑ i ∈ (Finset.univ.filter fun i => rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) i)ᶜ,
            (scatW (e'.nodeS ω j) j' i + scatW (e'.nodeS ω j) i j') / scatAlpha (e'.nodeS ω j) i *
              rowEn (scatW (e'.nodeS ω j)) X i) jt + e'.cInt hν gr 𝒜 (fun _ y ω => testAt e'.N m g
                  y fun _ =>
        Set.indicator {ω : e'.GridΩ ng | ∃ i, (openCount (e'.nodeA ω ng) i : ℝ) ≤
        e'.ncp * Real.exp (-clockTime gr ng) / 2} (fun _ => Bd) ω) jt := by
    rw [hBddef]
    exact tb_sel e' gr hmass hτ0 hτ1' hncp hg hm h𝒜 jt (T := T) (Q := ℬ ^ (2 * Dv)) hC₅0 hc₁
      (fun S hS hsym A Mk sel hsub hoff hp hcnt θ hθ0 hθ1 X =>
        hMPa hS hsym hτ0 hτexp hT8 hncp A Mk sel hsub hoff hp hcnt θ hθ0 hθ1 X)
      (fun A i => (copyP_le hτ0 hτ1'.le hncp A i).trans (one_div_le_one_div_of_le (by norm_num)
          hN32))
      (ladderCurve C₄ K Dv b 0) rst (fun s => tb_rk_zero s) (fun s => by positivity) hGm
      (fun ω hω k hk i => by
        simp only [Set.mem_ofPred_eq, not_exists, not_le] at hω
        have h1 := hω i
        rw [hfit.2] at h1
        have h2 : (openCount (e'.nodeA ω ng) i : ℝ) ≤ openCount (e'.nodeA ω k) i := by
          exact_mod_cast tb_open_mono e' (tb_rung_mono ω.2 (by omega : k ≤ ng)) i
        refine ⟨by linarith, ?_⟩
        have h3 : (4 : ℝ) ≤ openCount (e'.nodeA ω k) i := by linarith
        exact_mod_cast h3)
  have HErr : e'.cInt hν gr 𝒜 (fun _ y ω => testAt e'.N m g y fun _ =>
        Set.indicator {ω : e'.GridΩ ng | ∃ i, (openCount (e'.nodeA ω ng) i : ℝ) ≤
        e'.ncp * Real.exp (-clockTime gr ng) / 2} (fun _ => Bd) ω) jt ≤ η / 2 := by
    have h1 := tb_err e' (hν := hν) gr hmass hg m 𝒜 hGm hBd0 jt
    have h2 : (e'.gridLaw hν gr).real {ω : e'.GridΩ ng | ∃ i, (openCount (e'.nodeA ω ng) i : ℝ) ≤
        e'.ncp * Real.exp (-clockTime gr ng) / 2} ≤
        Fintype.card (Site e.N) * Real.exp (-(ncp * Real.exp (-T) / 8)) := by
      have h := tb_bad_le e' (hν := hν) hmass gr ng
      rw [hfit.2] at h ⊢
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
    exact h1.trans (tb_err_small (by linarith) hBd0 (Nat.cast_nonneg _) hη (Nat.cast_nonneg _)
      (tb_time_le hfit hjt) measureReal_nonneg h2 hNE)
  -- the error rows
  have hfs : e'.fsup T ≤ Real.exp (lb * C₀) := (hInc' ncp hncp).1
  have hεf : ε * (1 + T) * e'.fsup T ≤ Real.exp (-((Perr + 1) * lb)) := (hInc' ncp hncp).2
  have ht0 : 0 ≤ clockTime gr jt := tb_time_nonneg gr jt
  have htE : clockTime gr jt ≤ Real.exp (lb * C₀) := (tb_time_le hfit hjt).trans hTB
  have hTE : T ≤ Real.exp (lb * C₀) := hTB
  have hTpos : 0 < T := by linarith
  have hlogN : 0 ≤ 1 + Real.log e'.N := by
    have := Real.log_natCast_nonneg e'.N; linarith
  have hlogN' : 1 + Real.log e'.N ≤ 1 + Real.exp (lb * C₀) := by
    have : Real.log e'.N ≤ Real.exp (lb * C₀) := hNB
    linarith
  have hDvP : 2 * C₀ + Perr + 1 ≤ Dv := by rw [hDvdef]; linarith
  have hDvP2 : 2 * C₀ + Perr + 1 ≤ 2 * Dv := by linarith
  have hC₃lb : 0 ≤ C₃ * lb := mul_nonneg hC₃ hlb0
  have hTerm : ∀ k ≤ Kk, CT * (1 + Real.log e'.N) * e'.fsup T * 4 ^ b (clockTime gr jt) /
      ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2 ≤ CT * (2 * Real.exp (-((Perr + 1) * lb))) :=
          fun k hk => by
    have hq : (4 : ℝ) ^ b (clockTime gr jt) / ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2 ≤
        Real.exp (-((2 * C₀ + Perr + 1) * lb)) := by
      rw [tb_ratio_T, ← hlbdef]
      exact Real.exp_le_exp.2 (by linarith [hvk k hk])
    have hq0 : (0 : ℝ) ≤ 4 ^ b (clockTime gr jt) / ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2 :=
        by
      positivity
    calc CT * (1 + Real.log e'.N) * e'.fsup T * 4 ^ b (clockTime gr jt) /
          ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2 = CT * ((1 + Real.log e'.N) * e'.fsup T *
          (4 ^ b (clockTime gr jt) / ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2)) := by ring
      _ ≤ CT * (2 * Real.exp (-((Perr + 1) * lb))) :=
        mul_le_mul_of_nonneg_left (tb_e_term hlb0 hC₀ hlogN hlogN' hfs hq0 hq) hCT.le
  have hCent : ∀ k ≤ Kk, CZ * e'.fsup T * (∑ j ∈ Finset.range jt,
      clockStep gr j * (ℬ ^ C₃ * (2 : ℝ) ^ (2 * b (clockTime gr j))) /
        ladderCurve C₄ K Dv b k (clockTime gr j) ^ 2) ≤ CZ * Real.exp (-((Perr + 1) * lb)) := fun k
            hk => by
    have hsum : (∑ j ∈ Finset.range jt,
        clockStep gr j * (ℬ ^ C₃ * (2 : ℝ) ^ (2 * b (clockTime gr j))) /
          ladderCurve C₄ K Dv b k (clockTime gr j) ^ 2) = clockTime gr jt *
        Real.exp (C₃ * lb + 2 * Dv * k * lb - 2 * threshIdx C₄ K * Real.log 2) := by
      rw [← tb_sum_step, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc]
      congr 1
      rw [hlbdef]
      exact tb_ratio_Z C₃ C₄ K Dv b k _
    rw [hsum, mul_assoc]
    refine mul_le_mul_of_nonneg_left (tb_e_cent hlb0 hC₀ ht0 htE hfs (Real.exp_pos _).le
      (Real.exp_le_exp.2 (by linarith [hvk k hk]))) hCZ.le
  have hLst : ∀ k, CSE * T * e'.fsup T * sSup ((fun s => (ladderCurve C₄ K Dv b (k + 1) s /
      ladderCurve C₄ K Dv b k s) ^ 2) ''
      Set.Icc 0 (clockTime gr jt)) ≤ CSE * Real.exp (-((Perr + 1) * lb)) := fun k => by
    have hfun : (fun s => (ladderCurve C₄ K Dv b (k + 1) s / ladderCurve C₄ K Dv b k s) ^ 2) =
        fun _ => Real.exp (-(2 * Dv * lb)) := funext fun s => by
      rw [tb_ratio_L, hlbdef]
    rw [hfun, Set.Nonempty.image_const ⟨0, Set.left_mem_Icc.2 ht0⟩, csSup_singleton,
      mul_assoc, mul_assoc, ← mul_assoc T, mul_comm T, mul_assoc]
    exact mul_le_mul_of_nonneg_left (tb_e_cent hlb0 hC₀ (by linarith) hTE hfs
      (Real.exp_pos _).le (tb_exp_neg_le hlb0 hDvP2)) hCSE.le
  have hHR : (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        markHH (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M) X +
        markRR (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M)
          (copyOmega e'.τ (e'.nodeA ω j)) X) jt) ≤ (CSE * Real.exp (-((Perr + 1) * lb)) + η') := by
    have h1 := (HSk 0).1
    have h2 : CSE * ε * (1 + T) * e'.fsup T ≤ CSE * Real.exp (-((Perr + 1) * lb)) := by
      rw [mul_assoc, mul_assoc, ← mul_assoc ε]
      exact mul_le_mul_of_nonneg_left hεf hCSE.le
    exact h1.trans (add_le_add h2 le_rfl)
  have hmart0 : 0 ≤ (Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * e'.fsup T)) :=
    mul_nonneg (mul_nonneg hCm.le (div_nonneg (by positivity) hL0.le)) (Real.sqrt_nonneg _)
  have hMt : ((1 + 6 * C₅ * T) * (Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T *
      e'.fsup T))) ≤ ((2 * Cm * (1 + 6 * C₅)) * Real.exp (-((Perr + 1) * lb))) :=
    tb_e_mart (Cm := Cm) (C₅ := C₅) (T := T) (f := e'.fsup T) (R := 2 ^ m) (L := L)
      (N := (e.N : ℝ)) (lb := lb) (C₀ := C₀) (C₂ := C₂) (Perr := Perr) hCm hC₅0 hlb0 hC₀ hm1 hL1
      hL2 hNB hTpos hTE hfs hPerr.le hC₂
  have hEnd := tb_e_end (K := Kk) hlb0 hC₀ ht0 htE hfs hKk1 hDvP
  have hqM : Real.exp (-(lb * (2 * Dv))) ≤ Real.exp (-((2 * C₀ + Perr + 1) * lb)) := by
    rw [show lb * (2 * Dv) = 2 * Dv * lb by ring]; exact tb_exp_neg_le hlb0 hDvP2
  have hMid : e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        ∑ j' ∈ Finset.univ.filter (fun j' => ℬ ^ (2 * Dv) * rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) j'),
          ∑ i ∈ (Finset.univ.filter fun i => rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) i)ᶜ,
            (scatW (e'.nodeS ω j) j' i + scatW (e'.nodeS ω j) i j') / scatAlpha (e'.nodeS ω j) i *
              rowEn (scatW (e'.nodeS ω j)) X i) jt ≤ 2 * Real.exp (-((Perr + 1) * lb)) :=
    calc e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        ∑ j' ∈ Finset.univ.filter (fun j' => ℬ ^ (2 * Dv) * rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) j'),
          ∑ i ∈ (Finset.univ.filter fun i => rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) i)ᶜ,
            (scatW (e'.nodeS ω j) j' i + scatW (e'.nodeS ω j) i j') / scatAlpha (e'.nodeS ω j) i *
              rowEn (scatW (e'.nodeS ω j)) X i) jt ≤ 2 / ℬ ^ (2 * Dv) * clockTime gr jt * e'.fsup T
                  := HM
      _ = 2 * (e'.fsup T * (clockTime gr jt * Real.exp (-(lb * (2 * Dv))))) := by
          rw [hB, Real.exp_neg]; ring
      _ ≤ 2 * Real.exp (-((Perr + 1) * lb)) := mul_le_mul_of_nonneg_left
          (tb_e_cent hlb0 hC₀ ht0 htE hfs (Real.exp_pos _).le hqM) (by norm_num)
  -- the ladder
  have hT0 : ∀ k : ℕ, 0 ≤ (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) := fun k =>
    tb_cAvg_nonneg e' gr hg m 𝒜 ((tb_ae_nonneg e' gr).mono fun ω hω x =>
      (tb_node_nonneg e' gr hτ0 hτ1' hncp hC₅0 (ladderCurve C₄ K Dv b k) hm jt ω hω x).1)
  have hT1 : ∀ k : ℕ, 0 ≤ (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) := fun k =>
    tb_cAvg_nonneg e' gr hg m 𝒜 ((tb_ae_nonneg e' gr).mono fun ω hω x =>
      (tb_node_nonneg e' gr hτ0 hτ1' hncp hC₅0 (ladderCurve C₄ K Dv b k) hm jt ω hω x).2.1)
  have hS0 : ∀ k : ℕ, 0 ≤ (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) := fun k =>
    tb_cInt_nonneg e' gr hg m 𝒜 jt ((tb_ae_nonneg e' gr).mono fun ω hω j x =>
      (tb_node_nonneg e' gr hτ0 hτ1' hncp hC₅0 (ladderCurve C₄ K Dv b k) hm j ω hω x).2.2.1)
  have hP0 : ∀ k : ℕ, 0 ≤ (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) := fun k =>
    tb_cInt_nonneg e' gr hg m 𝒜 jt ((tb_ae_nonneg e' gr).mono fun ω hω j x =>
      (tb_node_nonneg e' gr hτ0 hτ1' hncp hC₅0 (ladderCurve C₄ K Dv b k) hm j ω hω x).2.2.2)
  have hCTγ : 0 < CT * γ1 := mul_pos hCT hγ1
  have hCZγ : 0 < CZ * γ2 := mul_pos hCZ hγ2
  have hlam1 : 1 ≤ (CT * γ1 + CZ * γ2) / (CT * γ1) := (one_le_div hCTγ).2 (by linarith only [hCZγ])
  have hlam2 : 1 ≤ (CT * γ1 + CZ * γ2) / (CZ * γ2) := (one_le_div hCZγ).2 (by linarith only [hCTγ])
  have hT : ∀ k ≤ Kk, (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) + (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) ≤ ((CT * γ1 + CZ * γ2) / (CT * γ1) * (CT
                  * e'.cAvg hν gr 𝒜 gB + 2 * CT * Real.exp (-((Perr + 1) * lb)) + η')) := fun k hk
                      => by
    have h1 := HTk k
    have h2 := hTerm k hk
    have hY : (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) + (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) ≤ CT * e'.cAvg hν gr 𝒜 gB + 2 * CT *
                  Real.exp (-((Perr + 1) * lb)) + η' := by
      linarith only [h1, h2]
    exact hY.trans (le_mul_of_one_le_left ((add_nonneg (hT0 k) (hT1 k)).trans hY) hlam1)
  have hS : ∀ k ≤ Kk, (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ ((CT * γ1 + CZ * γ2) / (CZ * γ2) *
                  (CZ * e'.cInt hν gr 𝒜 gZ jt + CZ * Real.exp (-((Perr + 1) * lb)) + η')) := fun k
                      hk => by
    have h1 := (HZk k).1
    have h2 := hCent k hk
    have hY : (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ CZ * e'.cInt hν gr 𝒜 gZ jt + CZ *
                  Real.exp (-((Perr + 1) * lb)) + η' := by linarith only [h1, h2]
    exact hY.trans (le_mul_of_one_le_left ((hS0 k).trans hY) hlam2)
  have hL : ∀ k < Kk, (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)
          (fun a => e'.gridScore gr C₅ (ladderCurve C₄ K Dv b (k + 1)) ω j a.1)) jt) ≤ (CSE *
              Real.exp (-((Perr + 1) * lb)) + η') := fun k _ => by
    have h1 := (HSk k).2
    have h2 := hLst k
    linarith only [h1, h2]
  have hA : ∀ k ≤ Kk, c * (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) + (CL + C₅) * (e'.cInt hν gr 𝒜 (fun j y ω
                  => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) + CL * (e'.cInt hν gr 𝒜 (fun j y ω =>
                  testAt e'.N m g y fun X =>
        markHH (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M) X +
        markRR (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M)
          (copyOmega e'.τ (e'.nodeA ω j)) X) jt) + ((1 + 6 * C₅ * T) * (Cm * (2 ^ m / L) *
              Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * e'.fsup T))) +
      η' := fun k _ => by
    have h1 := (HGk k).1
    have h2 : (1 + 3 * C₅ * T) * (Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T *
        e'.fsup T)) ≤ ((1 + 6 * C₅ * T) * (Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m))
            * T * e'.fsup T))) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hC₅0, hTpos]) hmart0
    linarith only [h1, h2]
  have hxH : 0 ≤ (CSE * Real.exp (-((Perr + 1) * lb)) + η') := add_nonneg (mul_nonneg hCSE.le
      (Real.exp_pos _).le) hη'.le
  have hxM : 0 ≤ ((2 * Cm * (1 + 6 * C₅)) * Real.exp (-((Perr + 1) * lb))) := mul_nonneg (by
      positivity) (Real.exp_pos _).le
  have key : (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt
                  e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt
                  e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt) ≤ γ1 * ((CT * γ1 + CZ * γ2) / (CT * γ1)
                  * (CT * e'.cAvg hν gr 𝒜 gB + 2 * CT * Real.exp (-((Perr + 1) * lb)) + η')) + γ2 *
                      ((CT * γ1 + CZ * γ2) / (CZ * γ2) * (CZ * e'.cInt hν gr 𝒜 gZ jt + CZ *
                          Real.exp (-((Perr + 1) * lb)) + η')) +
      Γ * ((CSE * Real.exp (-((Perr + 1) * lb)) + η') + (CSE * Real.exp (-((Perr + 1) * lb)) + η')
          + ((2 * Cm * (1 + 6 * C₅)) * Real.exp (-((Perr + 1) * lb))) + η') + Real.exp (lb * C₀) *
              Real.exp (lb * C₀) / 2 ^ Kk := by
    have := tb_ladder hc hCL.le hCη.le hC₅0 (min_le_left _ _) hη'.le Kk
      (fun k => (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1)))) (fun k => (e'.cAvg hν gr 𝒜 (fun y ω =>
                  testAt e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1)))) (fun k => (e'.cInt hν gr 𝒜 (fun j y ω =>
                  testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt)) (fun k => (e'.cInt hν gr 𝒜 (fun j y ω
                  => testAt e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt))
      (fun k => (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt)) (fun k => (e'.cInt hν gr 𝒜 (fun j y ω
                  => testAt e'.N m g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)
          (fun a => e'.gridScore gr C₅ (ladderCurve C₄ K Dv b (k + 1)) ω j a.1)) jt)) hT0 hT1 hS0
              hP0 hxH hxM hxH hT hS hHR hL hMt hA
      (fun k _ => (HGk k).2) ((HZk Kk).2.trans hEnd.1)
    rw [← hγ1def, ← hγ2def, ← hΓdef] at this
    exact this
  -- the collection
  have hKδ0 : Kδ ≠ 0 := by linarith only [hKδ]
  refine tb_final (Dm := (2 * Cm * (1 + 6 * C₅))) (Zs := e'.cInt hν gr 𝒜 Zsel jt) hc₁ hCT hCZ
      hCSE.le
    (by positivity) hγ1 hγ2 hΓ (Real.exp_pos _).le hη'.le HSel key rfl rfl
    (le_of_eq (by ring)) hEnd.2 hMid HErr ?_ ?_
  · rw [← hKδdef, hB]
    calc Kδ * Real.exp (-((Perr + 1) * lb)) ≤ Real.exp lb * Real.exp (-((Perr + 1) * lb)) :=
        mul_le_mul_of_nonneg_right hKδB (Real.exp_pos _).le
      _ = Real.exp (lb * -Perr) := by rw [← Real.exp_add]; congr 1; ring
  · rw [← hKδdef, hη'def]
    exact le_of_eq (by field_simp)

set_option maxHeartbeats 1000000 in
-- the proof instantiates the seven inputs at every rung of the ladder
/-- `moving_threshold` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem moving_threshold' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ C₀ C₃ Perr Cg : ℝ, 0 ≤ C₀ → 0 ≤ C₃ → 0 < Perr → 0 < Cg →
    ∃ C₂₀ C₄₀ : ℝ, ∀ C₂ C₄ : ℝ, C₂₀ ≤ C₂ → C₄₀ ≤ C₄ → ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    let ℬ := boxScale K
    let Dv := Perr + 3 * C₀ + 11
    ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, 2 < T → Real.log 8 ≤ T → 0 < q → 0 < e.τ →
      e.τ ≤ Real.exp (-(2 * T)) → T ≤ ℬ ^ C₀ → Real.log e.N ≤ ℬ ^ C₀ →
    ∀ (m : ℕ), (2 : ℝ) ^ m ≤ e.N → ∀ L : ℝ, ℬ ^ C₂ * 2 ^ m ≤ L → L ≤ e.N →
    ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N Cg L g →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T ∧ ((e.withCell
        cc').withNcp ncp).fsup T ≤ ℬ ^ C₀ ∧ ε * (1 + T) * ((e.withCell cc').withNcp ncp).fsup T ≤ ℬ
        ^ (-(Perr + 3))) →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (jt : ℕ), jt ≤ ng →
      ∀ b : ℝ → ℕ, Monotone b → (∀ s, b s ≤ m) →
      (∀ v s, 0 ≤ v → v ≤ s → ((b s : ℝ) - b v) ≤ C₁ * (1 + s - v)) →
      ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      let rst := fun s => (2 : ℝ) ^ threshIdx C₄ K * 2 ^ b s
      let hi := fun (ω : e'.GridΩ ng) (k : ℕ) (i : Site e'.N) =>
        rst (clockTime gr k) ^ 2 ≤ e'.physE (e'.nodeS ω k) i
      let Zsel := fun (k : ℕ) (y : ℝ × ℝ) (ω : e'.GridΩ ng) => testAt e'.N m g y fun X =>
        varZ0 (Finset.univ.filter (hi ω k)) (e'.nodeS ω k) X +
        varZ1 (Finset.univ.filter fun p => hi ω k p.1 ∨ hi ω k p.2) (e'.nodeS ω k) X +
        varZplus (Finset.univ.filter fun t => (hi ω k t.1 ∧ hi ω k t.2.2) ∨
          ℬ ^ (2 * Dv) * rst (clockTime gr k) ^ 2 ≤ e'.physE (e'.nodeS ω k) t.2.1)
          (e'.nodeS ω k) X
      let gB := fun (y : ℝ × ℝ) (ω : e'.GridΩ ng) => ∫ x in torusBox e'.N, g (y - x) *
        testB (scatW (e'.nodeS ω jt)) m (b (clockTime gr jt)) x
      let gZ := fun (k : ℕ) (y : ℝ × ℝ) (ω : e'.GridΩ ng) => ∫ x in torusBox e'.N, g (y - x) *
        testZ (scatW (e'.nodeS ω k)) (Finset.univ.filter fun i =>
          ℬ ^ C₃ * (2 : ℝ) ^ (2 * b (clockTime gr k)) ≤ e'.physE (e'.nodeS ω k) i) m x
      e'.cInt hν gr 𝒜 Zsel jt ≤
        C * e'.cAvg hν gr 𝒜 gB + C * e'.cInt hν gr 𝒜 gZ jt + ℬ ^ (-Perr) + η := by
  obtain ⟨ξG, hξG, hGL⟩ := grid_lines' hχ
  obtain ⟨ξS, hξS, hSE⟩ := score_errors' hχ C₁ 1 hC₁ one_pos
  obtain ⟨c, CL, hc, hCL, hGL1⟩ := hGL (min ξG ξS) (lt_min hξG hξS) (min_le_left _ _)
  obtain ⟨Cη, hCη, hGL2⟩ := hGL1 (min (c / 2) (1 / 2)) (lt_min (by positivity) (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨C5T, CT, hCT, hTT⟩ := terminal_terms' hχ C₁ hC₁
  obtain ⟨C5Z, CZ, hCZ, hCZT⟩ := centroid_terms' hχ C₁ hC₁
  obtain ⟨C5S, CSE, hCSE, hSE1⟩ := hSE (min ξG ξS) (lt_min hξG hξS) (min_le_right _ _)
  obtain ⟨c₁, hc₁, hMPa⟩ := movingThreshold_passage.{0, 0}
  obtain ⟨C₅, hC₅def⟩ : ∃ C₅ : ℝ, C₅ = max 0 (max C5S (max C5T C5Z)) := ⟨_, rfl⟩
  have hC₅0 : 0 ≤ C₅ := hC₅def ▸ le_max_left _ _
  have hC₅S : C5S ≤ C₅ := hC₅def ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC₅T : C5T ≤ C₅ :=
    hC₅def ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₅Z : C5Z ≤ C₅ :=
    hC₅def ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨γ1, hγ1def⟩ : ∃ γ1 : ℝ, γ1 = 3 / c + 2 * (Cη + 2 * C₅) / c / c := ⟨_, rfl⟩
  obtain ⟨γ2, hγ2def⟩ : ∃ γ2 : ℝ,
      γ2 = 1 + (CL + C₅) / c + 2 * ((Cη + 2 * C₅) * (CL + C₅) / c + Cη) / c := ⟨_, rfl⟩
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ, Γ = CL / c + 2 * ((Cη + 2 * C₅) * CL / c + Cη) / c +
      2 * Cη / c + (1 / c + 2 * ((Cη + 2 * C₅) / c + 1) / c) := ⟨_, rfl⟩
  have hγ1 : 0 < γ1 := by rw [hγ1def]; positivity
  have hγ2 : 0 < γ2 := by rw [hγ2def]; positivity
  have hΓ : 0 ≤ Γ := by rw [hΓdef]; positivity
  refine ⟨c₁⁻¹ * (CT * γ1 + CZ * γ2), by positivity, ?_⟩
  intro C₀ C₃ Perr Cg hC₀ hC₃ hPerr hCg
  refine ⟨Perr + 4 * C₀ + 1, (Perr + 3 * C₀ + 11) ^ 2 / Real.log 2 ^ 2 + 1, ?_⟩
  intro C₂ C₄ hC₂ hC₄
  obtain ⟨Cm, hCm, hGL3⟩ := hGL2 Cg hCg
  obtain ⟨Kδ, hKδdef⟩ : ∃ Kδ : ℝ, Kδ = c₁⁻¹ * (3 * (CT * γ1 + CZ * γ2) +
      Γ * (2 * CSE + 2 * Cm * (1 + 6 * C₅)) + 1 + (CT * γ1 + CZ * γ2) / CT +
      (CT * γ1 + CZ * γ2) / CZ + 3 * Γ) + 2 := ⟨_, rfl⟩
  have hKδ : 2 ≤ Kδ := by
    rw [hKδdef]
    have : 0 ≤ c₁⁻¹ * (3 * (CT * γ1 + CZ * γ2) + Γ * (2 * CSE + 2 * Cm * (1 + 6 * C₅)) + 1 +
      (CT * γ1 + CZ * γ2) / CT + (CT * γ1 + CZ * γ2) / CZ + 3 * Γ) := by positivity
    linarith
  refine ⟨max (Real.exp (2 * (Perr + 3 * C₀ + 11) + C₃ + 2 * C₀ + Perr + 1))
    (max (1 + Cg) Kδ), ?_⟩
  intro K hK ℬ Dv e hχe hM T κc q ε hT2 hT8 hq hτ0 hτexp hTB hNB m hm L hL1 hL2 g hg
    η hη
  -- the scale `ℬ = e^{lb}`, `lb = (log K)^4`
  have hB : ∀ y, ℬ ^ y = Real.exp (Real.log K ^ 4 * y) := fun y => tb_box_rpow K y
  obtain ⟨lb, hlbdef⟩ : ∃ lb : ℝ, lb = Real.log K ^ 4 := ⟨_, rfl⟩
  rw [← hlbdef] at hB
  have hDvdef : Dv = Perr + 3 * C₀ + 11 := rfl
  have hDv0 : 0 ≤ Dv := by rw [hDvdef]; linarith
  have hKexp : Real.exp (2 * Dv + C₃ + 2 * C₀ + Perr + 1) ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := (Real.exp_pos _).trans_le hKexp
  have hlogK : 2 * Dv + C₃ + 2 * C₀ + Perr + 1 ≤ Real.log K := by
    rw [Real.le_log_iff_exp_le hK0]; exact hKexp
  have hlogK1 : 1 ≤ Real.log K := by linarith
  have hlb : 2 * Dv + C₃ + 2 * C₀ + Perr + 1 ≤ lb := by
    rw [hlbdef]; exact hlogK.trans (le_self_pow₀ hlogK1 (by norm_num))
  have hlb0 : 0 ≤ lb := by linarith
  have hKB : K ≤ Real.exp lb := by
    calc K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
      _ ≤ Real.exp lb := Real.exp_le_exp.2 (by rw [hlbdef]; exact le_self_pow₀ hlogK1 (by norm_num))
  have hKδB : Kδ ≤ Real.exp lb := ((le_max_right _ _).trans (le_max_right _ _)).trans (hK.trans hKB)
  have hCgB : 1 + Cg ≤ Real.exp lb := ((le_max_left _ _).trans (le_max_right _ _)).trans (hK.trans
      hKB)
  rw [hB] at hTB hNB hL1
  -- the threshold index and the number of rungs
  have hh : C₄ * lb ^ 2 ≤ threshIdx C₄ K := by
    unfold threshIdx boxScale; rw [Real.log_exp, ← hlbdef]; exact Nat.le_ceil _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Kk, hKkdef⟩ : ∃ Kk : ℕ, Kk = ⌈Dv * lb / Real.log 2⌉₊ := ⟨_, rfl⟩
  have hKk1 : Dv * lb ≤ Kk * Real.log 2 := by
    rw [← div_le_iff₀ hlog2, hKkdef]; exact Nat.le_ceil _
  have hvk : ∀ k ≤ Kk, 2 * Dv * k * lb + C₃ * lb - 2 * threshIdx C₄ K * Real.log 2 ≤
      -((2 * C₀ + Perr + 1) * lb) := fun k hk =>
    tb_hv (by linarith) hC₀ hC₃ hPerr hC₄ hlb hh (by
      have h1 : (k : ℝ) ≤ Kk := by exact_mod_cast hk
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ Dv * lb / Real.log 2 by positivity)
      rw [← hKkdef] at h2
      linarith)
  -- the density at `L′ = L/(1 + C_g)` with constant `1`
  have hm1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hBC₂ : Real.exp lb ≤ Real.exp (lb * C₂) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_right hlb0 (by linarith))
  have hB1 : 1 ≤ Real.exp (lb * C₂) := (Real.one_le_exp hlb0).trans hBC₂
  have hmL : (2 : ℝ) ^ m ≤ L :=
    (le_mul_of_one_le_left (by positivity) hB1).trans hL1
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hmL
  have hmL' : (2 : ℝ) ^ m ≤ L / (1 + Cg) := by
    rw [le_div_iff₀ (by linarith)]
    calc (2 : ℝ) ^ m * (1 + Cg) ≤ 2 ^ m * Real.exp (lb * C₂) :=
          mul_le_mul_of_nonneg_left (hCgB.trans hBC₂) (by positivity)
      _ = Real.exp (lb * C₂) * 2 ^ m := mul_comm _ _
      _ ≤ L := hL1
  have hL'N : L / (1 + Cg) ≤ e.N :=
    (div_le_self hL0.le (by linarith)).trans hL2
  have hg1 := tb_dens_one hg hL0 hCg.le
  have hτ1 : e.τ < 1 := hτexp.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  -- the inputs
  obtain ⟨η', hη'def⟩ : ∃ η' : ℝ, η' = η / (2 * Kδ) := ⟨_, rfl⟩
  have hη' : 0 < η' := by rw [hη'def]; positivity
  obtain ⟨nG, hnG⟩ := hGL3 e hχe hM T (by linarith) hτ0 hτ1 m L hmL hL2 g hg C₅ hC₅0 η' hη'
  obtain ⟨nT, hnT⟩ := hTT C₅ hC₅T e hχe T (by linarith) hτ0 hτ1 m L Cg hmL hL2 g hg η' hη'
  obtain ⟨nZ, hnZ⟩ := hCZT C₅ hC₅Z e hχe T (by linarith) hτ0 hτ1 m L Cg hmL hL2 g hg
    (ℬ ^ C₃ * 2 ^ (2 * m)) (by rw [hB]; positivity) η' hη'
  obtain ⟨nS, hnS⟩ := hSE1 C₅ hC₅S e hχe hM T κc q ε hT2 hq hτ0 hτexp
    m (L / (1 + Cg)) hmL' hL'N g hg1 η' hη'
  -- the count event and the number of copies
  obtain ⟨Bd, hBddef⟩ : ∃ Bd : ℝ,
      Bd = 3 * (Fintype.card (Site e.N) * (Fintype.card (Site e.N) * (4 * 64))) := ⟨_, rfl⟩
  have hBd0 : 0 ≤ Bd := by rw [hBddef]; positivity
  obtain ⟨nC, hnCdef⟩ : ∃ nC : ℕ, nC = ⌈32 / e.τ⌉₊ + ⌈8 * Real.exp T⌉₊ +
      ⌈16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨max (max nG nT) (max (max nZ nS) nC), fun cc' hmass hInc ncp hn => ?_⟩
  intro e'
  have hInc' : ∀ ncp, 0 < ncp → ((e.withCell cc').withNcp ncp).fsup T ≤ Real.exp (lb * C₀) ∧
      ε * (1 + T) * ((e.withCell cc').withNcp ncp).fsup T ≤
        Real.exp (-((Perr + 1) * lb)) := fun ncp h => by
    obtain ⟨-, h1, h2⟩ := hInc ncp h
    rw [hB] at h1 h2
    exact ⟨h1, h2.trans (Real.exp_le_exp.2 (by nlinarith))⟩
  have hnG' : nG ≤ ncp := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnT' : nT ≤ ncp := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnZ' : nZ ≤ ncp := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hn
  have hnS' : nS ≤ ncp := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hn
  have hnC' : nC ≤ ncp := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hncp : 0 < ncp := by omega
  have hncpR : (⌈32 / e.τ⌉₊ : ℝ) + ⌈8 * Real.exp T⌉₊ +
      ⌈16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η⌉₊ ≤ ncp := by
    have : ⌈32 / e.τ⌉₊ + ⌈8 * Real.exp T⌉₊ +
        ⌈16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η⌉₊ ≤ ncp := by omega
    exact_mod_cast this
  have hc1 := Nat.le_ceil (32 / e.τ)
  have hc2 := Nat.le_ceil (8 * Real.exp T)
  have hc3 := Nat.le_ceil (16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η)
  have hc0 : (0 : ℝ) ≤ ⌈32 / e.τ⌉₊ := Nat.cast_nonneg _
  have hc0' : (0 : ℝ) ≤ ⌈8 * Real.exp T⌉₊ := Nat.cast_nonneg _
  have hc0'' : (0 : ℝ) ≤ ⌈16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η⌉₊ :=
    Nat.cast_nonneg _
  have hN32 : 32 ≤ (ncp : ℝ) * e.τ := by
    rw [← div_le_iff₀ hτ0]; linarith
  have hN8 : 8 * Real.exp T ≤ ncp := by linarith
  have hNE : 16 * T * Bd * Fintype.card (Site e.N) * Real.exp T / η ≤ ncp := by linarith
  obtain ⟨hν, h₀G, hh₀G, HG⟩ := hnG cc' hmass ncp hnG'
  obtain ⟨_hνT, h₀T, hh₀T, HT⟩ := hnT cc' hmass ncp hnT'
  obtain ⟨_hνZ, h₀Z, hh₀Z, HZ⟩ := hnZ cc' hmass ncp hnZ'
  obtain ⟨_hνS, h₀S, hh₀S, HS⟩ := hnS cc' (fun ncp h => (hInc ncp h).1) ncp hnS'
  refine ⟨hν, min (min h₀G h₀T) (min h₀Z h₀S), lt_min (lt_min hh₀G hh₀T) (lt_min hh₀Z hh₀S), ?_⟩
  intro ng gr hfit jt hjt b hbm hbm' hbg 𝒜 h𝒜 rst hi Zsel gB gZ
  have fG : GridFits gr h₀G T := tb_fit_mono hfit ((min_le_left _ _).trans (min_le_left _ _))
  have fT : GridFits gr h₀T T := tb_fit_mono hfit ((min_le_left _ _).trans (min_le_right _ _))
  have fZ : GridFits gr h₀Z T := tb_fit_mono hfit ((min_le_right _ _).trans (min_le_left _ _))
  have fS : GridFits gr h₀S T := tb_fit_mono hfit ((min_le_right _ _).trans (min_le_right _ _))
  have hτ1' : e'.τ < 1 := hτ1
  have HGk : ∀ k : ℕ, (c * (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) +
      (CL + C₅) * (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) + CL * (e'.cInt hν gr 𝒜 (fun j y ω =>
                  testAt e'.N m g y fun X =>
        markHH (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M) X +
        markRR (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M)
          (copyOmega e'.τ (e'.nodeA ω j)) X) jt) + (1 + 3 * C₅ * T) * (Cm * (2 ^ m / L) * Real.sqrt
              ((1 + Real.log (L / 2 ^ m)) * T * e'.fsup T)) + η') ∧
      c * (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) + min (c / 2) (1 / 2) * (e'.cInt hν gr 𝒜
                  (fun j y ω => testAt e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b (k + 1)) ω j a.1)) jt) +
      (Cη + 2 * C₅) * (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) + Cη * ((e'.cInt hν gr 𝒜 (fun j y ω =>
                  testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt
                  e'.N m g y fun X =>
        markHH (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M) X +
        markRR (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M)
          (copyOmega e'.τ (e'.nodeA ω j)) X) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y
              fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)
          (fun a => e'.gridScore gr C₅ (ladderCurve C₄ K Dv b (k + 1)) ω j a.1)) jt)) +
      (1 + 6 * C₅ * T) * (Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * e'.fsup
          T)) + η' := fun k =>
    HG ng gr fG (ladderCurve C₄ K Dv b k) (ladderCurve C₄ K Dv b (k + 1)) (fun s => ⟨tb_rk_pos _ _,
        tb_rk_succ hDv0 k s⟩)
      𝒜 h𝒜 jt hjt
  have HTk : ∀ k : ℕ, (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) + (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) ≤
      CT * e'.cAvg hν gr 𝒜 gB + CT * (1 + Real.log e'.N) * e'.fsup T * 4 ^ b (clockTime gr jt) /
        ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2 + η' := fun k =>
    HT ng gr fT (ladderCurve C₄ K Dv b k) (fun s => tb_rk_pos k s) (tb_rk_mono hbm k) (tb_rk_growth
        hbg k) jt
      hjt (b (clockTime gr jt)) (hbm' _) 𝒜 h𝒜
  have hΛ : ∀ s, 0 ≤ ℬ ^ C₃ * (2 : ℝ) ^ (2 * b s) ∧
      ℬ ^ C₃ * (2 : ℝ) ^ (2 * b s) ≤ ℬ ^ C₃ * 2 ^ (2 * m) := fun s => by
    rw [hB]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (by have := hbm' s; omega)) (Real.exp_pos _).le⟩
  have HZk : ∀ k : ℕ, (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤
      CZ * e'.cInt hν gr 𝒜 gZ jt + CZ * e'.fsup T * (∑ j ∈ Finset.range jt,
        clockStep gr j * (ℬ ^ C₃ * (2 : ℝ) ^ (2 * b (clockTime gr j))) /
          ladderCurve C₄ K Dv b k (clockTime gr j) ^ 2) + η' ∧
      (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ clockTime gr jt * e'.fsup T := fun k
                  =>
    HZ ng gr fZ (ladderCurve C₄ K Dv b k) (fun s => tb_rk_pos k s) (tb_rk_mono hbm k) (tb_rk_growth
        hbg k)
      (fun s => ℬ ^ C₃ * (2 : ℝ) ^ (2 * b s)) hΛ jt hjt 𝒜 h𝒜
  have HSk : ∀ k : ℕ, (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        markHH (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M) X +
        markRR (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M)
          (copyOmega e'.τ (e'.nodeA ω j)) X) jt) ≤ CSE * ε * (1 + T) * e'.fsup T + η' ∧
      (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)
          (fun a => e'.gridScore gr C₅ (ladderCurve C₄ K Dv b (k + 1)) ω j a.1)) jt) ≤ CSE * T *
              e'.fsup T * sSup ((fun s => (ladderCurve C₄ K Dv b (k + 1) s / ladderCurve C₄ K Dv b
                  k s) ^ 2) ''
        Set.Icc 0 (clockTime gr jt)) + η' := fun k =>
    HS ng gr fS (ladderCurve C₄ K Dv b k) (ladderCurve C₄ K Dv b (k + 1)) (fun s => ⟨tb_rk_pos _ _,
        tb_rk_succ hDv0 k s⟩)
      (tb_rk_mono hbm k) (tb_rk_mono hbm (k + 1))
      (fun v s hv hvs => ⟨tb_rk_growth hbg k v s hv hvs, tb_rk_growth hbg (k + 1) v s hv hvs⟩)
      𝒜 jt hjt
  clear HT HZ HS _hνT _hνZ _hνS
  -- the middle rows, the selection and the small-count event
  have HM : e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        ∑ j' ∈ Finset.univ.filter (fun j' => ℬ ^ (2 * Dv) * rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) j'),
          ∑ i ∈ (Finset.univ.filter fun i => rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) i)ᶜ,
            (scatW (e'.nodeS ω j) j' i + scatW (e'.nodeS ω j) i j') / scatAlpha (e'.nodeS ω j) i *
              rowEn (scatW (e'.nodeS ω j)) X i) jt ≤ 2 / ℬ ^ (2 * Dv) * clockTime gr jt * e'.fsup T
                  :=
    middle_rows_int e' hν hmass hτ0 hτ1' m hm hg hfit jt hjt 𝒜 h𝒜 rst (by rw [hB]; positivity)
  have hcnt4 : (4 : ℝ) ≤ (e'.ncp : ℝ) * Real.exp (-T) / 2 := by
    change (4 : ℝ) ≤ (ncp : ℝ) * Real.exp (-T) / 2
    have h1 := mul_le_mul_of_nonneg_right hN8 (Real.exp_pos (-T)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
    linarith
  have hGm : MeasurableSet {ω : e'.GridΩ ng | ∃ i, (openCount (e'.nodeA ω ng) i : ℝ) ≤
        e'.ncp * Real.exp (-clockTime gr ng) / 2} := tb_bad_meas e' ng _
  have HSel : e'.cInt hν gr 𝒜 Zsel jt ≤ c₁⁻¹ * ((e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y
      fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt
                  e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt
                  e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt)) +
      e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        ∑ j' ∈ Finset.univ.filter (fun j' => ℬ ^ (2 * Dv) * rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) j'),
          ∑ i ∈ (Finset.univ.filter fun i => rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) i)ᶜ,
            (scatW (e'.nodeS ω j) j' i + scatW (e'.nodeS ω j) i j') / scatAlpha (e'.nodeS ω j) i *
              rowEn (scatW (e'.nodeS ω j)) X i) jt + e'.cInt hν gr 𝒜 (fun _ y ω => testAt e'.N m g
                  y fun _ =>
        Set.indicator {ω : e'.GridΩ ng | ∃ i, (openCount (e'.nodeA ω ng) i : ℝ) ≤
        e'.ncp * Real.exp (-clockTime gr ng) / 2} (fun _ => Bd) ω) jt := by
    rw [hBddef]
    exact tb_sel e' gr hmass hτ0 hτ1' hncp hg hm h𝒜 jt (T := T) (Q := ℬ ^ (2 * Dv)) hC₅0 hc₁
      (fun S hS hsym A Mk sel hsub hoff hp hcnt θ hθ0 hθ1 X =>
        hMPa hS hsym hτ0 hτexp hT8 hncp A Mk sel hsub hoff hp hcnt θ hθ0 hθ1 X)
      (fun A i => (copyP_le hτ0 hτ1'.le hncp A i).trans (one_div_le_one_div_of_le (by norm_num)
          hN32))
      (ladderCurve C₄ K Dv b 0) rst (fun s => tb_rk_zero s) (fun s => by positivity) hGm
      (fun ω hω k hk i => by
        simp only [Set.mem_ofPred_eq, not_exists, not_le] at hω
        have h1 := hω i
        rw [hfit.2] at h1
        have h2 : (openCount (e'.nodeA ω ng) i : ℝ) ≤ openCount (e'.nodeA ω k) i := by
          exact_mod_cast tb_open_mono e' (tb_rung_mono ω.2 (by omega : k ≤ ng)) i
        refine ⟨by linarith, ?_⟩
        have h3 : (4 : ℝ) ≤ openCount (e'.nodeA ω k) i := by linarith
        exact_mod_cast h3)
  have HErr : e'.cInt hν gr 𝒜 (fun _ y ω => testAt e'.N m g y fun _ =>
        Set.indicator {ω : e'.GridΩ ng | ∃ i, (openCount (e'.nodeA ω ng) i : ℝ) ≤
        e'.ncp * Real.exp (-clockTime gr ng) / 2} (fun _ => Bd) ω) jt ≤ η / 2 := by
    have h1 := tb_err e' (hν := hν) gr hmass hg m 𝒜 hGm hBd0 jt
    have h2 : (e'.gridLaw hν gr).real {ω : e'.GridΩ ng | ∃ i, (openCount (e'.nodeA ω ng) i : ℝ) ≤
        e'.ncp * Real.exp (-clockTime gr ng) / 2} ≤
        Fintype.card (Site e.N) * Real.exp (-(ncp * Real.exp (-T) / 8)) := by
      have h := tb_bad_le e' (hν := hν) hmass gr ng
      rw [hfit.2] at h ⊢
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
    exact h1.trans (tb_err_small (by linarith) hBd0 (Nat.cast_nonneg _) hη (Nat.cast_nonneg _)
      (tb_time_le hfit hjt) measureReal_nonneg h2 hNE)
  -- the error rows
  have hfs : e'.fsup T ≤ Real.exp (lb * C₀) := (hInc' ncp hncp).1
  have hεf : ε * (1 + T) * e'.fsup T ≤ Real.exp (-((Perr + 1) * lb)) := (hInc' ncp hncp).2
  have ht0 : 0 ≤ clockTime gr jt := tb_time_nonneg gr jt
  have htE : clockTime gr jt ≤ Real.exp (lb * C₀) := (tb_time_le hfit hjt).trans hTB
  have hTE : T ≤ Real.exp (lb * C₀) := hTB
  have hTpos : 0 < T := by linarith
  have hlogN : 0 ≤ 1 + Real.log e'.N := by
    have := Real.log_natCast_nonneg e'.N; linarith
  have hlogN' : 1 + Real.log e'.N ≤ 1 + Real.exp (lb * C₀) := by
    have : Real.log e'.N ≤ Real.exp (lb * C₀) := hNB
    linarith
  have hDvP : 2 * C₀ + Perr + 1 ≤ Dv := by rw [hDvdef]; linarith
  have hDvP2 : 2 * C₀ + Perr + 1 ≤ 2 * Dv := by linarith
  have hC₃lb : 0 ≤ C₃ * lb := mul_nonneg hC₃ hlb0
  have hTerm : ∀ k ≤ Kk, CT * (1 + Real.log e'.N) * e'.fsup T * 4 ^ b (clockTime gr jt) /
      ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2 ≤ CT * (2 * Real.exp (-((Perr + 1) * lb))) :=
          fun k hk => by
    have hq : (4 : ℝ) ^ b (clockTime gr jt) / ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2 ≤
        Real.exp (-((2 * C₀ + Perr + 1) * lb)) := by
      rw [tb_ratio_T, ← hlbdef]
      exact Real.exp_le_exp.2 (by linarith [hvk k hk])
    have hq0 : (0 : ℝ) ≤ 4 ^ b (clockTime gr jt) / ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2 :=
        by
      positivity
    calc CT * (1 + Real.log e'.N) * e'.fsup T * 4 ^ b (clockTime gr jt) /
          ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2 = CT * ((1 + Real.log e'.N) * e'.fsup T *
          (4 ^ b (clockTime gr jt) / ladderCurve C₄ K Dv b k (clockTime gr jt) ^ 2)) := by ring
      _ ≤ CT * (2 * Real.exp (-((Perr + 1) * lb))) :=
        mul_le_mul_of_nonneg_left (tb_e_term hlb0 hC₀ hlogN hlogN' hfs hq0 hq) hCT.le
  have hCent : ∀ k ≤ Kk, CZ * e'.fsup T * (∑ j ∈ Finset.range jt,
      clockStep gr j * (ℬ ^ C₃ * (2 : ℝ) ^ (2 * b (clockTime gr j))) /
        ladderCurve C₄ K Dv b k (clockTime gr j) ^ 2) ≤ CZ * Real.exp (-((Perr + 1) * lb)) := fun k
            hk => by
    have hsum : (∑ j ∈ Finset.range jt,
        clockStep gr j * (ℬ ^ C₃ * (2 : ℝ) ^ (2 * b (clockTime gr j))) /
          ladderCurve C₄ K Dv b k (clockTime gr j) ^ 2) = clockTime gr jt *
        Real.exp (C₃ * lb + 2 * Dv * k * lb - 2 * threshIdx C₄ K * Real.log 2) := by
      rw [← tb_sum_step, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc]
      congr 1
      rw [hlbdef]
      exact tb_ratio_Z C₃ C₄ K Dv b k _
    rw [hsum, mul_assoc]
    refine mul_le_mul_of_nonneg_left (tb_e_cent hlb0 hC₀ ht0 htE hfs (Real.exp_pos _).le
      (Real.exp_le_exp.2 (by linarith [hvk k hk]))) hCZ.le
  have hLst : ∀ k, CSE * T * e'.fsup T * sSup ((fun s => (ladderCurve C₄ K Dv b (k + 1) s /
      ladderCurve C₄ K Dv b k s) ^ 2) ''
      Set.Icc 0 (clockTime gr jt)) ≤ CSE * Real.exp (-((Perr + 1) * lb)) := fun k => by
    have hfun : (fun s => (ladderCurve C₄ K Dv b (k + 1) s / ladderCurve C₄ K Dv b k s) ^ 2) =
        fun _ => Real.exp (-(2 * Dv * lb)) := funext fun s => by
      rw [tb_ratio_L, hlbdef]
    rw [hfun, Set.Nonempty.image_const ⟨0, Set.left_mem_Icc.2 ht0⟩, csSup_singleton,
      mul_assoc, mul_assoc, ← mul_assoc T, mul_comm T, mul_assoc]
    exact mul_le_mul_of_nonneg_left (tb_e_cent hlb0 hC₀ (by linarith) hTE hfs
      (Real.exp_pos _).le (tb_exp_neg_le hlb0 hDvP2)) hCSE.le
  have hHR : (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        markHH (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M) X +
        markRR (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M)
          (copyOmega e'.τ (e'.nodeA ω j)) X) jt) ≤ (CSE * Real.exp (-((Perr + 1) * lb)) + η') := by
    have h1 := (HSk 0).1
    have h2 : CSE * ε * (1 + T) * e'.fsup T ≤ CSE * Real.exp (-((Perr + 1) * lb)) := by
      rw [mul_assoc, mul_assoc, ← mul_assoc ε]
      exact mul_le_mul_of_nonneg_left hεf hCSE.le
    exact h1.trans (add_le_add h2 le_rfl)
  have hmart0 : 0 ≤ (Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * e'.fsup T)) :=
    mul_nonneg (mul_nonneg hCm.le (div_nonneg (by positivity) hL0.le)) (Real.sqrt_nonneg _)
  have hMt : ((1 + 6 * C₅ * T) * (Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T *
      e'.fsup T))) ≤ ((2 * Cm * (1 + 6 * C₅)) * Real.exp (-((Perr + 1) * lb))) :=
    tb_e_mart (Cm := Cm) (C₅ := C₅) (T := T) (f := e'.fsup T) (R := 2 ^ m) (L := L)
      (N := (e.N : ℝ)) (lb := lb) (C₀ := C₀) (C₂ := C₂) (Perr := Perr) hCm hC₅0 hlb0 hC₀ hm1 hL1
      hL2 hNB hTpos hTE hfs hPerr.le hC₂
  have hEnd := tb_e_end (K := Kk) hlb0 hC₀ ht0 htE hfs hKk1 hDvP
  have hqM : Real.exp (-(lb * (2 * Dv))) ≤ Real.exp (-((2 * C₀ + Perr + 1) * lb)) := by
    rw [show lb * (2 * Dv) = 2 * Dv * lb by ring]; exact tb_exp_neg_le hlb0 hDvP2
  have hMid : e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        ∑ j' ∈ Finset.univ.filter (fun j' => ℬ ^ (2 * Dv) * rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) j'),
          ∑ i ∈ (Finset.univ.filter fun i => rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) i)ᶜ,
            (scatW (e'.nodeS ω j) j' i + scatW (e'.nodeS ω j) i j') / scatAlpha (e'.nodeS ω j) i *
              rowEn (scatW (e'.nodeS ω j)) X i) jt ≤ 2 * Real.exp (-((Perr + 1) * lb)) :=
    calc e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        ∑ j' ∈ Finset.univ.filter (fun j' => ℬ ^ (2 * Dv) * rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) j'),
          ∑ i ∈ (Finset.univ.filter fun i => rst (clockTime gr j) ^ 2 ≤
            e'.physE (e'.nodeS ω j) i)ᶜ,
            (scatW (e'.nodeS ω j) j' i + scatW (e'.nodeS ω j) i j') / scatAlpha (e'.nodeS ω j) i *
              rowEn (scatW (e'.nodeS ω j)) X i) jt ≤ 2 / ℬ ^ (2 * Dv) * clockTime gr jt * e'.fsup T
                  := HM
      _ = 2 * (e'.fsup T * (clockTime gr jt * Real.exp (-(lb * (2 * Dv))))) := by
          rw [hB, Real.exp_neg]; ring
      _ ≤ 2 * Real.exp (-((Perr + 1) * lb)) := mul_le_mul_of_nonneg_left
          (tb_e_cent hlb0 hC₀ ht0 htE hfs (Real.exp_pos _).le hqM) (by norm_num)
  -- the ladder
  have hT0 : ∀ k : ℕ, 0 ≤ (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) := fun k =>
    tb_cAvg_nonneg e' gr hg m 𝒜 ((tb_ae_nonneg e' gr).mono fun ω hω x =>
      (tb_node_nonneg e' gr hτ0 hτ1' hncp hC₅0 (ladderCurve C₄ K Dv b k) hm jt ω hω x).1)
  have hT1 : ∀ k : ℕ, 0 ≤ (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) := fun k =>
    tb_cAvg_nonneg e' gr hg m 𝒜 ((tb_ae_nonneg e' gr).mono fun ω hω x =>
      (tb_node_nonneg e' gr hτ0 hτ1' hncp hC₅0 (ladderCurve C₄ K Dv b k) hm jt ω hω x).2.1)
  have hS0 : ∀ k : ℕ, 0 ≤ (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) := fun k =>
    tb_cInt_nonneg e' gr hg m 𝒜 jt ((tb_ae_nonneg e' gr).mono fun ω hω j x =>
      (tb_node_nonneg e' gr hτ0 hτ1' hncp hC₅0 (ladderCurve C₄ K Dv b k) hm j ω hω x).2.2.1)
  have hP0 : ∀ k : ℕ, 0 ≤ (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) := fun k =>
    tb_cInt_nonneg e' gr hg m 𝒜 jt ((tb_ae_nonneg e' gr).mono fun ω hω j x =>
      (tb_node_nonneg e' gr hτ0 hτ1' hncp hC₅0 (ladderCurve C₄ K Dv b k) hm j ω hω x).2.2.2)
  have hCTγ : 0 < CT * γ1 := mul_pos hCT hγ1
  have hCZγ : 0 < CZ * γ2 := mul_pos hCZ hγ2
  have hlam1 : 1 ≤ (CT * γ1 + CZ * γ2) / (CT * γ1) := (one_le_div hCTγ).2 (by linarith only [hCZγ])
  have hlam2 : 1 ≤ (CT * γ1 + CZ * γ2) / (CZ * γ2) := (one_le_div hCZγ).2 (by linarith only [hCTγ])
  have hT : ∀ k ≤ Kk, (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) + (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) ≤ ((CT * γ1 + CZ * γ2) / (CT * γ1) * (CT
                  * e'.cAvg hν gr 𝒜 gB + 2 * CT * Real.exp (-((Perr + 1) * lb)) + η')) := fun k hk
                      => by
    have h1 := HTk k
    have h2 := hTerm k hk
    have hY : (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) + (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) ≤ CT * e'.cAvg hν gr 𝒜 gB + 2 * CT *
                  Real.exp (-((Perr + 1) * lb)) + η' := by
      linarith only [h1, h2]
    exact hY.trans (le_mul_of_one_le_left ((add_nonneg (hT0 k) (hT1 k)).trans hY) hlam1)
  have hS : ∀ k ≤ Kk, (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ ((CT * γ1 + CZ * γ2) / (CZ * γ2) *
                  (CZ * e'.cInt hν gr 𝒜 gZ jt + CZ * Real.exp (-((Perr + 1) * lb)) + η')) := fun k
                      hk => by
    have h1 := (HZk k).1
    have h2 := hCent k hk
    have hY : (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ CZ * e'.cInt hν gr 𝒜 gZ jt + CZ *
                  Real.exp (-((Perr + 1) * lb)) + η' := by linarith only [h1, h2]
    exact hY.trans (le_mul_of_one_le_left ((hS0 k).trans hY) hlam2)
  have hL : ∀ k < Kk, (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)
          (fun a => e'.gridScore gr C₅ (ladderCurve C₄ K Dv b (k + 1)) ω j a.1)) jt) ≤ (CSE *
              Real.exp (-((Perr + 1) * lb)) + η') := fun k _ => by
    have h1 := (HSk k).2
    have h2 := hLst k
    linarith only [h1, h2]
  have hA : ∀ k ≤ Kk, c * (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) ≤ (e'.cAvg hν gr 𝒜 (fun y ω => testAt
                  e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1))) + (CL + C₅) * (e'.cInt hν gr 𝒜 (fun j y ω
                  => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt) + CL * (e'.cInt hν gr 𝒜 (fun j y ω =>
                  testAt e'.N m g y fun X =>
        markHH (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M) X +
        markRR (e'.nodeS ω j) (e'.absorb ω.1 (clockRung ω.2 j)) (min ξG ξS * shiftCut e'.M)
          (copyOmega e'.τ (e'.nodeA ω j)) X) jt) + ((1 + 6 * C₅ * T) * (Cm * (2 ^ m / L) *
              Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * e'.fsup T))) +
      η' := fun k _ => by
    have h1 := (HGk k).1
    have h2 : (1 + 3 * C₅ * T) * (Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T *
        e'.fsup T)) ≤ ((1 + 6 * C₅ * T) * (Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m))
            * T * e'.fsup T))) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hC₅0, hTpos]) hmart0
    linarith only [h1, h2]
  have hxH : 0 ≤ (CSE * Real.exp (-((Perr + 1) * lb)) + η') := add_nonneg (mul_nonneg hCSE.le
      (Real.exp_pos _).le) hη'.le
  have hxM : 0 ≤ ((2 * Cm * (1 + 6 * C₅)) * Real.exp (-((Perr + 1) * lb))) := mul_nonneg (by
      positivity) (Real.exp_pos _).le
  have key : (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt
                  e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt) + (e'.cInt hν gr 𝒜 (fun j y ω => testAt
                  e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b 0) ω j a.1)) jt) ≤ γ1 * ((CT * γ1 + CZ * γ2) / (CT * γ1)
                  * (CT * e'.cAvg hν gr 𝒜 gB + 2 * CT * Real.exp (-((Perr + 1) * lb)) + η')) + γ2 *
                      ((CT * γ1 + CZ * γ2) / (CZ * γ2) * (CZ * e'.cInt hν gr 𝒜 gZ jt + CZ *
                          Real.exp (-((Perr + 1) * lb)) + η')) +
      Γ * ((CSE * Real.exp (-((Perr + 1) * lb)) + η') + (CSE * Real.exp (-((Perr + 1) * lb)) + η')
          + ((2 * Cm * (1 + 6 * C₅)) * Real.exp (-((Perr + 1) * lb))) + η') + Real.exp (lb * C₀) *
              Real.exp (lb * C₀) / 2 ^ Kk := by
    have := tb_ladder hc hCL.le hCη.le hC₅0 (min_le_left _ _) hη'.le Kk
      (fun k => (e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
        scoreV0 (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1)))) (fun k => (e'.cAvg hν gr 𝒜 (fun y ω =>
                  testAt e'.N m g y fun X =>
        scoreV1and (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            jt))
          (copyMatrix e'.τ (e'.nodeA ω jt) (e'.nodeS ω jt)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω jt a.1)))) (fun k => (e'.cInt hν gr 𝒜 (fun j y ω =>
                  testAt e'.N m g y fun X =>
        scoreVstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt)) (fun k => (e'.cInt hν gr 𝒜 (fun j y ω
                  => testAt e'.N m g y fun X =>
        scoreV1or (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt))
      (fun k => (e'.cInt hν gr 𝒜 (fun j y ω => testAt e'.N m g y fun X =>
        scoreVplus (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)) jt)) (fun k => (e'.cInt hν gr 𝒜 (fun j y ω
                  => testAt e'.N m g y fun X =>
        scoreLstar (activeCopies (Finset.univ.filter fun x : Site e'.N => ω.1.2 x ≠ 0) (e'.nodeA ω
            j))
          (copyMatrix e'.τ (e'.nodeA ω j) (e'.nodeS ω j)) (fun a => X a.1) (fun a => e'.gridScore
              gr C₅ (ladderCurve C₄ K Dv b k) ω j a.1)
          (fun a => e'.gridScore gr C₅ (ladderCurve C₄ K Dv b (k + 1)) ω j a.1)) jt)) hT0 hT1 hS0
              hP0 hxH hxM hxH hT hS hHR hL hMt hA
      (fun k _ => (HGk k).2) ((HZk Kk).2.trans hEnd.1)
    rw [← hγ1def, ← hγ2def, ← hΓdef] at this
    exact this
  -- the collection
  have hKδ0 : Kδ ≠ 0 := by linarith only [hKδ]
  refine tb_final (Dm := (2 * Cm * (1 + 6 * C₅))) (Zs := e'.cInt hν gr 𝒜 Zsel jt) hc₁ hCT hCZ
      hCSE.le
    (by positivity) hγ1 hγ2 hΓ (Real.exp_pos _).le hη'.le HSel key rfl rfl
    (le_of_eq (by ring)) hEnd.2 hMid HErr ?_ ?_
  · rw [← hKδdef, hB]
    calc Kδ * Real.exp (-((Perr + 1) * lb)) ≤ Real.exp lb * Real.exp (-((Perr + 1) * lb)) :=
        mul_le_mul_of_nonneg_right hKδB (Real.exp_pos _).le
      _ = Real.exp (lb * -Perr) := by rw [← Real.exp_add]; congr 1; ring
  · rw [← hKδdef, hη'def]
    exact le_of_eq (by field_simp)

end Anderson2D.Variation
