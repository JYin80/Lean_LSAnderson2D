module

public import Anderson2D.Profiles.KernelShift
public import Anderson2D.Profiles.MovingWeights
public import Anderson2D.Profiles.MovingCentroid
public import Anderson2D.Profiles.InitialSelected
public import Anderson2D.Profiles.StageAssembly
public import Anderson2D.Profiles.SpatialLower
public import Anderson2D.Profiles.ClipWeak
public import Anderson2D.Profiles.ApertureActive
public import Anderson2D.Profiles.ThresholdBound
public import Anderson2D.Profiles.PadBound
public import Anderson2D.Profiles.ReverseBound

/-!
# The moving energy: the smoothed densities and the grid inequality

The densities `g ∗ K_{m,l}`, the pathwise form of (45.23) [eq:FL14] along a grid path and its
integrated form (Σ) of §45.2.5 [step:FL5] at a fixed number of copies, with the initial value,
the angular terms and the compensated processes kept on the right side.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The torus and the kernels `K_{m,k}` -/

section Torus

private theorem me_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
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

private theorem me_lam_cont (N : ℕ) {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := me_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

private theorem me_lam_meas_right (N : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    Measurable fun y => sphereLam N R x y := by
  unfold sphereLam lamRaw
  have := me_chordVec_cont N
  refine (continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)).measurable
  have : 0 < 1 + ‖chordVec N x - chordVec N q‖ ^ 2 / R ^ 2 := by positivity
  positivity

private theorem me_lam_bound (N : ℕ) {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

private theorem me_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem me_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

private theorem me_intOn (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : IntegrableOn f (torusBox N) := by
  have := me_box_finite N
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

private theorem me_int2 (N : ℕ) {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) :
    Integrable f ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
  have := me_box_finite N
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

private theorem me_ico_shift {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, f (t - c) = ∫ t in Set.Ico 0 T, f t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hf.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

/-- The integral over `[0, N)²` of a bounded measurable function, `N`-periodic in each
coordinate, is translation invariant. -/
private theorem me_box_shift (N : ℕ) {f : ℝ × ℝ → ℝ} (hm : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (h1 : ∀ x, f (x + ((N : ℝ), 0)) = f x)
    (h2 : ∀ x, f (x + (0, (N : ℝ))) = f x) (y : ℝ × ℝ) :
    ∫ x in torusBox N, f (x - y) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (x - y)) (torusBox N) :=
    me_intOn N (hm.comp (measurable_id.sub measurable_const)) (fun x => hB _)
  have i2 : IntegrableOn f (torusBox N) := me_intOn N hm hB
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  have p1 : ∀ a b, f (a + N, b) = f (a, b) := fun a b => by
    simpa using h1 (a, b)
  have p2 : ∀ a b, f (a, b + N) = f (a, b) := fun a b => by
    simpa using h2 (a, b)
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a - y.1, b) := by
        congr 1
        funext a
        exact me_ico_shift hN (fun b => f (a - y.1, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) :=
        me_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b))
          (fun a => by simp only [p1]) y.1

private theorem me_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

private theorem me_chordVec_sub_sq (N : ℕ) (x y : ℝ × ℝ) :
    ‖chordVec N x - chordVec N y‖ ^ 2 = ‖chordVec N (x - y) - chordVec N 0‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
    Prod.snd_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : 2 * Real.pi * (x.1 - y.1) / N = 2 * Real.pi * x.1 / N - 2 * Real.pi * y.1 / N := by
    ring
  have h2 : 2 * Real.pi * (x.2 - y.2) / N = 2 * Real.pi * x.2 / N - 2 * Real.pi * y.2 / N := by
    ring
  rw [h1, h2]
  have e1 := me_chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := me_chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

private theorem me_chordVec_per1 (N : ℕ) [NeZero N] (x : ℝ × ℝ) :
    chordVec N (x + ((N : ℝ), 0)) = chordVec N x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (x.1 + N) / N = 2 * Real.pi * x.1 / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, Prod.fst_add, Prod.snd_add, add_zero, h, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

private theorem me_chordVec_per2 (N : ℕ) [NeZero N] (x : ℝ × ℝ) :
    chordVec N (x + (0, (N : ℝ))) = chordVec N x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (x.2 + N) / N = 2 * Real.pi * x.2 / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, Prod.fst_add, Prod.snd_add, add_zero, h, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

private theorem me_lam_trans (N : ℕ) (R : ℝ) (a b t : ℝ × ℝ) :
    sphereLam N R (a + t) (b + t) = sphereLam N R a b := by
  unfold sphereLam lamRaw
  rw [me_chordVec_sub_sq N (a + t) (b + t), me_chordVec_sub_sq N a b, add_sub_add_right_eq_sub]

private theorem me_lam_per (N : ℕ) [NeZero N] (R : ℝ) (a b : ℝ × ℝ) :
    sphereLam N R (a + ((N : ℝ), 0)) b = sphereLam N R a b ∧
      sphereLam N R (a + (0, (N : ℝ))) b = sphereLam N R a b ∧
      sphereLam N R a (b + ((N : ℝ), 0)) = sphereLam N R a b ∧
      sphereLam N R a (b + (0, (N : ℝ))) = sphereLam N R a b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [sphereLam, lamRaw, me_chordVec_per1, me_chordVec_per2]

variable {N : ℕ} [NeZero N]

/-- `K_{m,k}` (`d ≥ 1` steps) is jointly measurable, nonnegative and bounded. -/
private theorem me_kerK (k d : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerK N k (d + 1) q.1 q.2) ∧
      ∀ x z, 0 ≤ kerK N k (d + 1) x z ∧
        kerK N k (d + 1) x z ≤ sphereC N (2 ^ (k + d + 1)) ^ 2 * (4 / (2 ^ (k + d + 1)) ^ 2) := by
  induction d with
  | zero =>
    have hR : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    refine ⟨(me_lam_cont N hR).measurable, fun x z => ?_⟩
    simpa [kerK] using me_lam_bound N hR x z
  | succ d ih =>
    obtain ⟨hm, hb⟩ := ih
    have := me_box_finite N
    have hR : (0 : ℝ) < 2 ^ (k + d + 2) := by positivity
    have hK : ∀ x z, kerK N k (d + 1 + 1) x z =
        ∫ y in torusBox N, sphereLam N (2 ^ (k + d + 2)) x y * kerK N k (d + 1) y z :=
      fun x z => rfl
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (k + d + 2)) r.1.1 r.2 * kerK N k (d + 1) r.2 r.1.2 :=
      ((me_lam_cont N hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hE : (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerK N k (d + 1 + 1) q.1 q.2) =
        fun q => ∫ y in torusBox N, sphereLam N (2 ^ (k + d + 2)) q.1 y *
          kerK N k (d + 1) y q.2 := funext fun q => hK q.1 q.2
    refine ⟨?_, fun x z => ?_⟩
    · rw [hE]
      exact (hFm.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (torusBox N))).measurable
    · have hBK0 : 0 ≤ sphereC N (2 ^ (k + d + 1)) ^ 2 * (4 / (2 ^ (k + d + 1)) ^ 2) :=
        (hb x z).1.trans (hb x z).2
      have hL0 : 0 ≤ sphereC N (2 ^ (k + d + 2)) ^ 2 * (4 / (2 ^ (k + d + 2)) ^ 2) :=
        (me_lam_bound N hR x x).1.trans (me_lam_bound N hR x x).2
      have hlm : Measurable fun y => sphereLam N (2 ^ (k + d + 2)) x y :=
        me_lam_meas_right N hR x
      have hkm : Measurable fun y => kerK N k (d + 1) y z :=
        hm.comp (measurable_id.prodMk measurable_const)
      have hint : IntegrableOn (fun y => sphereLam N (2 ^ (k + d + 2)) x y *
          kerK N k (d + 1) y z) (torusBox N) :=
        me_intOn N (hlm.mul hkm) (B := sphereC N (2 ^ (k + d + 2)) ^ 2 *
          (4 / (2 ^ (k + d + 2)) ^ 2) * (sphereC N (2 ^ (k + d + 1)) ^ 2 *
            (4 / (2 ^ (k + d + 1)) ^ 2))) fun y => by
          rw [abs_of_nonneg (mul_nonneg (me_lam_bound N hR x y).1 (hb y z).1)]
          exact mul_le_mul (me_lam_bound N hR x y).2 (hb y z).2 (hb y z).1 hL0
      have hint2 : IntegrableOn (fun y => sphereC N (2 ^ (k + d + 2)) ^ 2 *
          (4 / (2 ^ (k + d + 2)) ^ 2) * kerK N k (d + 1) y z) (torusBox N) :=
        me_intOn N (measurable_const.mul hkm) (B := sphereC N (2 ^ (k + d + 2)) ^ 2 *
          (4 / (2 ^ (k + d + 2)) ^ 2) * (sphereC N (2 ^ (k + d + 1)) ^ 2 *
            (4 / (2 ^ (k + d + 1)) ^ 2))) fun y => by
          rw [abs_of_nonneg (mul_nonneg hL0 (hb y z).1)]
          exact mul_le_mul_of_nonneg_left (hb y z).2 hL0
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (me_box_meas N) fun y _ =>
          mul_nonneg (me_lam_bound N hR x y).1 (hb y z).1
      · rw [hK]
        calc ∫ y in torusBox N, sphereLam N (2 ^ (k + d + 2)) x y * kerK N k (d + 1) y z
            ≤ ∫ y in torusBox N, sphereC N (2 ^ (k + d + 2)) ^ 2 *
                (4 / (2 ^ (k + d + 2)) ^ 2) * kerK N k (d + 1) y z :=
              setIntegral_mono_on hint hint2 (me_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_right (me_lam_bound N hR x y).2 (hb y z).1
          _ = sphereC N (2 ^ (k + (d + 1) + 1)) ^ 2 *
                (4 / (2 ^ (k + (d + 1) + 1)) ^ 2) := by
              rw [integral_const_mul, ((kerK_mass N).1 k (d + 1) (Nat.succ_pos d) x z).2.1,
                mul_one, show k + (d + 1) + 1 = k + d + 2 by omega]

/-- `K_{m,k}` is `N`-periodic in each coordinate of its first argument. -/
private theorem me_kerK_per (k d : ℕ) (a z : ℝ × ℝ) :
    kerK N k (d + 1) (a + ((N : ℝ), 0)) z = kerK N k (d + 1) a z ∧
      kerK N k (d + 1) (a + (0, (N : ℝ))) z = kerK N k (d + 1) a z := by
  cases d with
  | zero => exact ⟨(me_lam_per N _ a z).1, (me_lam_per N _ a z).2.1⟩
  | succ d =>
    refine ⟨?_, ?_⟩
    · change ∫ y in torusBox N, sphereLam N (2 ^ (k + d + 2)) (a + ((N : ℝ), 0)) y *
          kerK N k (d + 1) y z = ∫ y in torusBox N, sphereLam N (2 ^ (k + d + 2)) a y *
          kerK N k (d + 1) y z
      simp only [(me_lam_per N _ a _).1]
    · change ∫ y in torusBox N, sphereLam N (2 ^ (k + d + 2)) (a + (0, (N : ℝ))) y *
          kerK N k (d + 1) y z = ∫ y in torusBox N, sphereLam N (2 ^ (k + d + 2)) a y *
          kerK N k (d + 1) y z
      simp only [(me_lam_per N _ a _).2.1]

/-- `K_{m,k}` depends only on the difference of its arguments. -/
private theorem me_kerK_trans (k : ℕ) : ∀ (d : ℕ) (a b t : ℝ × ℝ),
    kerK N k (d + 1) (a + t) (b + t) = kerK N k (d + 1) a b
  | 0, a, b, t => me_lam_trans N _ a b t
  | d + 1, a, b, t => by
    obtain ⟨hm, hb⟩ := me_kerK (N := N) k d
    have hR : (0 : ℝ) < 2 ^ (k + d + 2) := by positivity
    change ∫ y in torusBox N, sphereLam N (2 ^ (k + d + 2)) (a + t) y *
        kerK N k (d + 1) y (b + t) = ∫ y in torusBox N, sphereLam N (2 ^ (k + d + 2)) a y *
        kerK N k (d + 1) y b
    set f : ℝ × ℝ → ℝ := fun y => sphereLam N (2 ^ (k + d + 2)) (a + t) y *
      kerK N k (d + 1) y (b + t) with hf
    have hfm : Measurable f :=
      (me_lam_meas_right N hR (a + t)).mul (hm.comp (measurable_id.prodMk measurable_const))
    have hfb : ∀ y, |f y| ≤ sphereC N (2 ^ (k + d + 2)) ^ 2 * (4 / (2 ^ (k + d + 2)) ^ 2) *
        (sphereC N (2 ^ (k + d + 1)) ^ 2 * (4 / (2 ^ (k + d + 1)) ^ 2)) := fun y => by
      rw [hf, abs_of_nonneg (mul_nonneg (me_lam_bound N hR (a + t) y).1 (hb y (b + t)).1)]
      exact mul_le_mul (me_lam_bound N hR (a + t) y).2 (hb y (b + t)).2 (hb y (b + t)).1
        ((me_lam_bound N hR (a + t) y).1.trans (me_lam_bound N hR (a + t) y).2)
    have h := me_box_shift N hfm hfb
      (fun y => by simp only [hf, (me_lam_per N _ _ y).2.2.1, (me_kerK_per k d y _).1])
      (fun y => by simp only [hf, (me_lam_per N _ _ y).2.2.2, (me_kerK_per k d y _).2]) (-t)
    rw [← h]
    refine setIntegral_congr_fun (me_box_meas N) fun y _ => ?_
    simp only [hf, sub_neg_eq_add, me_lam_trans, me_kerK_trans k d y b t]

end Torus

/-! ### The smoothed densities `g ∗ K_{m,l}` -/

/-- `g̃_l(v) = ∫ g(v − x) K_{m,l}(x, 0) dx` for `l < m` and `g̃_m = g`: the density of
`Q_l^y = (g ∗ K_{m,l} ∗ Q_l)(y)` of (45.14) [eq:FL5]. -/
def movingEnergy_dens (N : ℕ) (g : ℝ × ℝ → ℝ) (m l : ℕ) (v : ℝ × ℝ) : ℝ :=
  if l < m then ∫ x in torusBox N, g (v - x) * kerK N l (m - l) x 0 else g v

section Dens

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem me_dens_sub {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (v : ℝ × ℝ) : g (v - ((N : ℝ), 0)) = g v ∧ g (v - (0, (N : ℝ))) = g v := by
  refine ⟨?_, ?_⟩
  · have := (hg.periodic (v - ((N : ℝ), 0))).1
    rw [sub_add_cancel] at this
    exact this.symm
  · have := (hg.periodic (v - (0, (N : ℝ)))).2
    rw [sub_add_cancel] at this
    exact this.symm

omit [NeZero N] in
private theorem me_dens_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (x : ℝ × ℝ) : |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
private theorem me_dens_mass {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = 1 := by
  rw [me_box_shift N hg.meas (me_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

/-- `g̃_l` is a torus density with the sup bound of `g` (§45.2.5). -/
theorem movingEnergy_dens_density {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (m l : ℕ) : TorusDensity N C₀ L (movingEnergy_dens N g m l) := by
  by_cases hl : l < m
  swap
  · have e : movingEnergy_dens N g m l = g := by
      funext v; simp [movingEnergy_dens, hl]
    rw [e]; exact hg
  obtain ⟨d, hd⟩ : ∃ d, m - l = d + 1 := ⟨m - l - 1, by omega⟩
  have e : movingEnergy_dens N g m l = fun v => ∫ x in torusBox N, g (v - x) *
      kerK N l (d + 1) x 0 := by
    funext v; simp [movingEnergy_dens, hl, hd]
  rw [e]
  obtain ⟨hKm, hKb⟩ := me_kerK (N := N) l d
  have := me_box_finite N
  set BK := sphereC N (2 ^ (l + d + 1)) ^ 2 * (4 / (2 ^ (l + d + 1)) ^ 2) with hBK
  have hBg : 0 ≤ C₀ / L ^ 2 := (hg.nonneg 0).trans (hg.le 0)
  have hK0m : Measurable fun x : ℝ × ℝ => kerK N l (d + 1) x 0 :=
    hKm.comp (measurable_id.prodMk measurable_const)
  have hKint : IntegrableOn (fun x => kerK N l (d + 1) x 0) (torusBox N) :=
    me_intOn N hK0m (B := BK) fun x => by
      rw [abs_of_nonneg (hKb x 0).1]; exact (hKb x 0).2
  have hKmass : ∫ x in torusBox N, kerK N l (d + 1) x 0 = 1 :=
    ((kerK_mass N).1 l (d + 1) (Nat.succ_pos d) 0 0).2.1
  have hFm : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => g (q.1 - q.2) * kerK N l (d + 1) q.2 0 :=
    (hg.meas.comp (measurable_fst.sub measurable_snd)).mul (hK0m.comp measurable_snd)
  have hFb : ∀ q : (ℝ × ℝ) × (ℝ × ℝ), |g (q.1 - q.2) * kerK N l (d + 1) q.2 0| ≤
      C₀ / L ^ 2 * BK := fun q => by
    rw [abs_mul]
    exact mul_le_mul (me_dens_abs hg _) (by rw [abs_of_nonneg (hKb _ 0).1]; exact (hKb _ 0).2)
      (abs_nonneg _) hBg
  have hint1 : ∀ v, IntegrableOn (fun x => g (v - x) * kerK N l (d + 1) x 0) (torusBox N) :=
    fun v => me_intOn N (hFm.comp (measurable_const.prodMk measurable_id)) fun x => hFb (v, x)
  refine ⟨?_, fun v => ?_, fun v => ?_, fun v => ⟨?_, ?_⟩, ?_⟩
  · exact (hFm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable
  · exact setIntegral_nonneg (me_box_meas N) fun x _ => mul_nonneg (hg.nonneg _) (hKb x 0).1
  · calc ∫ x in torusBox N, g (v - x) * kerK N l (d + 1) x 0
        ≤ ∫ x in torusBox N, C₀ / L ^ 2 * kerK N l (d + 1) x 0 :=
          setIntegral_mono_on (hint1 v) (hKint.const_mul _) (me_box_meas N) fun x _ =>
            mul_le_mul_of_nonneg_right (hg.le _) (hKb x 0).1
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, hKmass, mul_one]
  · refine setIntegral_congr_fun (me_box_meas N) fun x _ => ?_
    rw [show v + ((N : ℝ), 0) - x = (v - x) + ((N : ℝ), 0) by abel, (hg.periodic _).1]
  · refine setIntegral_congr_fun (me_box_meas N) fun x _ => ?_
    rw [show v + (0, (N : ℝ)) - x = (v - x) + (0, (N : ℝ)) by abel, (hg.periodic _).2]
  · have hint : Integrable (Function.uncurry fun v x => g (v - x) * kerK N l (d + 1) x 0)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) :=
      me_int2 N hFm hFb
    rw [integral_integral_swap hint]
    have h1 : ∀ x, ∫ v in torusBox N, g (v - x) * kerK N l (d + 1) x 0 =
        kerK N l (d + 1) x 0 := fun x => by
      rw [integral_mul_const, me_dens_mass hg x, one_mul]
    simp only [h1]
    exact hKmass

/-- `(g ∗ K_{m,l} ∗ U)(y) = ∫ g̃_l(y − x) U(x) dx` for a bounded measurable `U` (§45.2.5). -/
theorem movingEnergy_smooth_eq {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (m l : ℕ) {U : ℝ × ℝ → ℝ} (hU : Measurable U) {B : ℝ} (hUb : ∀ x, |U x| ≤ B)
    (y : ℝ × ℝ) :
    moveSmooth N g m l U y = ∫ x in torusBox N, movingEnergy_dens N g m l (y - x) * U x := by
  unfold moveSmooth
  by_cases hl : l < m
  swap
  · simp [movingEnergy_dens, hl]
  simp only [hl, ↓reduceIte, movingEnergy_dens]
  obtain ⟨d, hd⟩ : ∃ d, m - l = d + 1 := ⟨m - l - 1, by omega⟩
  rw [hd]
  obtain ⟨hKm, hKb⟩ := me_kerK (N := N) l d
  have := me_box_finite N
  set BK := sphereC N (2 ^ (l + d + 1)) ^ 2 * (4 / (2 ^ (l + d + 1)) ^ 2) with hBK
  have hBg : 0 ≤ C₀ / L ^ 2 := (hg.nonneg 0).trans (hg.le 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hUb 0)
  have hFm : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      g (y - q.1) * kerK N l (d + 1) q.1 q.2 * U q.2 :=
    ((hg.meas.comp (measurable_const.sub measurable_fst)).mul hKm).mul (hU.comp measurable_snd)
  have hFb : ∀ q : (ℝ × ℝ) × (ℝ × ℝ), |g (y - q.1) * kerK N l (d + 1) q.1 q.2 * U q.2| ≤
      C₀ / L ^ 2 * BK * B := fun q => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (me_dens_abs hg _)
      (by rw [abs_of_nonneg (hKb _ _).1]; exact (hKb _ _).2) (abs_nonneg _) hBg) (hUb _)
      (abs_nonneg _) (mul_nonneg hBg ((hKb 0 0).1.trans (hKb 0 0).2))
  have h1 : ∀ x, g (y - x) * ∫ z in torusBox N, kerK N l (d + 1) x z * U z =
      ∫ z in torusBox N, g (y - x) * kerK N l (d + 1) x z * U z := fun x => by
    rw [← integral_const_mul]
    simp only [mul_assoc]
  simp only [h1]
  have hI : Integrable (Function.uncurry fun x z => g (y - x) * kerK N l (d + 1) x z * U z)
      ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := me_int2 N hFm hFb
  rw [integral_integral_swap hI]
  refine setIntegral_congr_fun (me_box_meas N) fun z _ => ?_
  rw [integral_mul_const]
  congr 1
  set f : ℝ × ℝ → ℝ := fun x => g (y - x) * kerK N l (d + 1) x z with hf
  have hfm : Measurable f :=
    (hg.meas.comp (measurable_const.sub measurable_id)).mul
      (hKm.comp (measurable_id.prodMk measurable_const))
  have hfb : ∀ x, |f x| ≤ C₀ / L ^ 2 * BK := fun x => by
    rw [hf, abs_mul]
    exact mul_le_mul (me_dens_abs hg _)
      (by rw [abs_of_nonneg (hKb _ _).1]; exact (hKb _ _).2) (abs_nonneg _) hBg
  have h := me_box_shift N hfm hfb
    (fun x => by
      simp only [hf, (me_kerK_per l d x z).1]
      rw [show y - (x + ((N : ℝ), 0)) = (y - x) - ((N : ℝ), 0) by abel, (me_dens_sub hg _).1])
    (fun x => by
      simp only [hf, (me_kerK_per l d x z).2]
      rw [show y - (x + (0, (N : ℝ))) = (y - x) - (0, (N : ℝ)) by abel, (me_dens_sub hg _).2])
    (-z)
  rw [← h]
  refine setIntegral_congr_fun (me_box_meas N) fun x _ => ?_
  simp only [hf, sub_neg_eq_add]
  have := me_kerK_trans (N := N) l d x 0 z
  rw [zero_add] at this
  rw [this, show y - (x + z) = y - z - x by abel]

end Dens

/-! ### The weights `ω_b` in `b` -/

section Weights

private theorem me_hasDerivAt_expl (β u : ℝ) :
    HasDerivAt (fun u => Real.exp (β * u) / 2) (β / 2 * Real.exp (β * u)) u := by
  have := (((hasDerivAt_id' u).const_mul β).exp).div_const 2
  convert this using 1
  ring

private theorem me_hasDerivAt_expr (β u : ℝ) :
    HasDerivAt (fun u => 1 - Real.exp (-(β * u)) / 2) (β / 2 * Real.exp (-(β * u))) u := by
  have h1 := ((hasDerivAt_id' u).const_mul (-β)).exp
  have h2 := (h1.div_const 2).const_sub 1
  have e : (fun u => 1 - Real.exp (-(β * u)) / 2) = fun x => 1 - Real.exp (-β * x) / 2 := by
    funext x
    rw [neg_mul]
  rw [e]
  convert h2 using 1
  rw [neg_mul]
  ring

/-- `Ψ' = ψ` at every real point (§45.2.2). -/
private theorem me_hasDerivAt_cdf (β v : ℝ) : HasDerivAt (moveCdf β) (movePsi β v) v := by
  rcases lt_trichotomy v 0 with hv | hv | hv
  · have hev : (fun u => Real.exp (β * u) / 2) =ᶠ[𝓝 v] moveCdf β := by
      filter_upwards [Iio_mem_nhds hv] with u hu
      simp [moveCdf, le_of_lt (Set.mem_Iio.mp hu)]
    have h := (me_hasDerivAt_expl β v).congr_of_eventuallyEq hev.symm
    convert h using 1
    simp [movePsi, abs_of_neg hv]
  · subst hv
    have h1 : HasDerivWithinAt (moveCdf β) (β / 2) (Set.Iic 0) 0 := by
      have := (me_hasDerivAt_expl β 0).hasDerivWithinAt (s := Set.Iic 0)
      simp only [mul_zero, Real.exp_zero, mul_one] at this
      refine this.congr (fun u hu => ?_) (by simp [moveCdf])
      simp [moveCdf, Set.mem_Iic.mp hu]
    have h2 : HasDerivWithinAt (moveCdf β) (β / 2) (Set.Ici 0) 0 := by
      have := (me_hasDerivAt_expr β 0).hasDerivWithinAt (s := Set.Ici 0)
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
      refine this.congr (fun u hu => ?_) (by simp [moveCdf]; norm_num)
      rcases (Set.mem_Ici.mp hu).eq_or_lt with h | h
      · subst h
        simp [moveCdf]
        norm_num
      · simp [moveCdf, not_le.mpr h]
    have h3 := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
    simpa [movePsi] using h3
  · have hev : (fun u => 1 - Real.exp (-(β * u)) / 2) =ᶠ[𝓝 v] moveCdf β := by
      filter_upwards [Ioi_mem_nhds hv] with u hu
      simp [moveCdf, not_le.mpr (Set.mem_Ioi.mp hu)]
    have h := (me_hasDerivAt_expr β v).congr_of_eventuallyEq hev.symm
    convert h using 1
    simp [movePsi, abs_of_pos hv]

/-- A function with derivative bounded by `C` everywhere is `C`-Lipschitz. -/
private theorem me_lip_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) {C : ℝ}
    (hC : ∀ x, |f' x| ≤ C) (u v : ℝ) : |f u - f v| ≤ C * |u - v| := by
  have key : ∀ a b : ℝ, a < b → |f b - f a| ≤ C * |b - a| := fun a b hab => by
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
    have hba : 0 < b - a := sub_pos.2 hab
    have e : f b - f a = f' c * (b - a) := by rw [hc]; field_simp
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC c) (abs_nonneg _)
  rcases lt_trichotomy u v with h | h | h
  · rw [abs_sub_comm, abs_sub_comm u]; exact key u v h
  · subst h; simp
  · exact key v u h

private theorem me_exp_lip {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have key : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := fun a b hab hb => by
    have h1 := Real.add_one_le_exp (a - b)
    have h2 : Real.exp b ≤ 1 := Real.exp_le_one_iff.2 hb
    have h3 : Real.exp a = Real.exp b * Real.exp (a - b) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : 0 ≤ 1 - Real.exp (a - b) := by
      have := Real.exp_le_one_iff.2 (sub_nonpos.2 hab); linarith
    rw [h3]
    nlinarith [Real.exp_pos b]
  rcases le_total a b with h | h
  · rw [abs_sub_comm (Real.exp a), abs_sub_comm a,
      abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key a b h hb
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key b a h ha

/-- `ψ` is `β²/2`-Lipschitz for `β ≥ 0`. -/
private theorem me_psi_lip {β : ℝ} (hβ : 0 ≤ β) (u v : ℝ) :
    |movePsi β u - movePsi β v| ≤ β ^ 2 / 2 * |u - v| := by
  unfold movePsi
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β / 2)]
  have h1 := me_exp_lip (a := -(β * |u|)) (b := -(β * |v|)) (by
    have := mul_nonneg hβ (abs_nonneg u); linarith) (by
    have := mul_nonneg hβ (abs_nonneg v); linarith)
  have h2 : |-(β * |u|) - -(β * |v|)| ≤ β * |u - v| := by
    rw [show -(β * |u|) - -(β * |v|) = β * (|v| - |u|) by ring, abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub v u).trans
      (by rw [abs_sub_comm])) hβ
  calc β / 2 * |Real.exp (-(β * |u|)) - Real.exp (-(β * |v|))|
      ≤ β / 2 * (β * |u - v|) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = β ^ 2 / 2 * |u - v| := by ring

private theorem me_psi_le {β : ℝ} (hβ : 0 ≤ β) (v : ℝ) : |movePsi β v| ≤ β / 2 := by
  unfold movePsi
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β / 2),
    abs_of_nonneg (Real.exp_pos _).le]
  have : Real.exp (-(β * |v|)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := mul_nonneg hβ (abs_nonneg v); linarith)
  nlinarith

private theorem me_cdfAt_lip {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (b b' : ℝ) (j : ℕ) :
    |moveCdfAt β m b j - moveCdfAt β m b' j| ≤ β / 2 * |b - b'| := by
  unfold moveCdfAt
  split_ifs
  · simp only [sub_self, abs_zero]; positivity
  · have := me_lip_of_deriv (me_hasDerivAt_cdf β) (me_psi_le hβ) ((j : ℝ) - b) ((j : ℝ) - b')
    rwa [show (j : ℝ) - b - ((j : ℝ) - b') = b' - b by ring, abs_sub_comm b'] at this
  · simp only [sub_self, abs_zero]; positivity

/-- `ω_b(k)` is `β`-Lipschitz in `b` (§45.2.2). -/
theorem movingEnergy_moveW_lip {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (b b' : ℝ) (k : ℕ) :
    |moveW β m b k - moveW β m b' k| ≤ β * |b - b'| := by
  unfold moveW
  have h1 := me_cdfAt_lip hβ m b b' (k + 1)
  have h2 := me_cdfAt_lip hβ m b b' k
  calc |moveCdfAt β m b (k + 1) - moveCdfAt β m b k -
        (moveCdfAt β m b' (k + 1) - moveCdfAt β m b' k)|
      = |(moveCdfAt β m b (k + 1) - moveCdfAt β m b' (k + 1)) -
          (moveCdfAt β m b k - moveCdfAt β m b' k)| := by ring_nf
    _ ≤ |moveCdfAt β m b (k + 1) - moveCdfAt β m b' (k + 1)| +
          |moveCdfAt β m b k - moveCdfAt β m b' k| := abs_sub _ _
    _ ≤ β * |b - b'| := by linarith

/-- The time increment of `Σ_k ω_b(k) Q_k^y` along `b ≤ b'`: the derivative at `b` up to the
second-order term (§45.2.5, from the derivative identity of §45.2.2). -/
theorem movingEnergy_taylor (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 ≤ β) (g : ℝ × ℝ → ℝ)
    (W : Site N → Site N → ℝ) (m : ℕ) (y : ℝ × ℝ) {b b' : ℝ} (hbb : b ≤ b') :
    moveDer N β g W m b y * (b' - b) - β ^ 2 / 2 *
        (∑ k ∈ Finset.Icc 1 m, |moveQ N g W m k y - moveQ N g W m (k - 1) y|) * (b' - b) ^ 2 ≤
      (∑ k ∈ Finset.range (m + 1), moveW β m b' k * moveQ N g W m k y) -
        ∑ k ∈ Finset.range (m + 1), moveW β m b k * moveQ N g W m k y := by
  set F : ℝ → ℝ := fun b' => ∑ k ∈ Finset.range (m + 1), moveW β m b' k * moveQ N g W m k y
    with hF
  set Λ : ℝ := ∑ k ∈ Finset.Icc 1 m, |moveQ N g W m k y - moveQ N g W m (k - 1) y| with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change moveDer N β g W m b y * (b' - b) - β ^ 2 / 2 * Λ * (b' - b) ^ 2 ≤ F b' - F b
  rcases hbb.eq_or_lt with h | h
  · subst h; simp
  have hd : ∀ x, HasDerivAt F (moveDer N β g W m x y) x := fun x => move_deriv N β g W m y x
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope F (fun x => moveDer N β g W m x y) h
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hpos : 0 < b' - b := sub_pos.2 h
  have e : F b' - F b = moveDer N β g W m c y * (b' - b) := by rw [hcs]; field_simp
  have hdiff : moveDer N β g W m b y - moveDer N β g W m c y ≤ β ^ 2 / 2 * Λ * (b' - b) := by
    unfold moveDer
    rw [← Finset.sum_sub_distrib, hΛ, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← sub_mul]
    have hl := me_psi_lip hβ ((k : ℝ) - b) ((k : ℝ) - c)
    rw [show (k : ℝ) - b - ((k : ℝ) - c) = c - b by ring,
      abs_of_nonneg (sub_nonneg.2 hc.1.le)] at hl
    have hcb : c - b ≤ b' - b := by linarith [hc.2]
    calc (movePsi β ((k : ℝ) - b) - movePsi β ((k : ℝ) - c)) *
          (moveQ N g W m k y - moveQ N g W m (k - 1) y)
        ≤ |movePsi β ((k : ℝ) - b) - movePsi β ((k : ℝ) - c)| *
            |moveQ N g W m k y - moveQ N g W m (k - 1) y| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ β ^ 2 / 2 * (b' - b) * |moveQ N g W m k y - moveQ N g W m (k - 1) y| :=
          mul_le_mul_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_left hcb (by positivity)))
            (abs_nonneg _)
      _ = β ^ 2 / 2 * |moveQ N g W m k y - moveQ N g W m (k - 1) y| * (b' - b) := by ring
  rw [e]
  nlinarith

end Weights

/-! ### The broad rows -/

section Broad

variable {N : ℕ} [NeZero N]

private theorem me_fsQ_eq (β b r : ℝ) : fsQ β b r = profU (movePsi β) b r := by
  unfold fsQ fsPsi profU movePsi
  split_ifs <;> simp

private theorem me_alpha_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem me_fsQ_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r := by
  unfold fsQ fsPsi
  split_ifs <;> positivity

private theorem me_P_nonneg (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ scatP S i k :=
  div_nonneg (sq_nonneg _) (me_alpha_nonneg S i)

private theorem me_P_sum_le (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  change scatAlpha S i / scatAlpha S i ≤ 1
  exact div_self_le_one _

private theorem me_fsE_nonneg {β : ℝ} (hβ : 0 ≤ β) (S : Matrix (Site N) (Site N) ℂ) (b : ℝ)
    (i : Site N) : 0 ≤ fsE S β b i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (me_P_nonneg S i k) (me_fsQ_nonneg hβ b _)

/-- `l_i^ψ ≤ √(e_i^ψ)` (Cauchy–Schwarz, `Σ_k P_{ik} ≤ 1`). -/
private theorem me_fsL_le {β : ℝ} (hβ : 0 ≤ β) (S : Matrix (Site N) (Site N) ℂ) (b : ℝ)
    (i : Site N) : fsL S β b i ≤ Real.sqrt (fsE S β b i) := by
  unfold fsL
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ (f := fun k => scatP S i k)
    (g := fun k => scatP S i k * fsQ β b ‖siteVec N i - siteVec N k‖)
    (fun k => me_P_nonneg S i k)
    (fun k => mul_nonneg (me_P_nonneg S i k) (me_fsQ_nonneg hβ b _))
  have e : ∀ k, Real.sqrt (scatP S i k) *
      Real.sqrt (scatP S i k * fsQ β b ‖siteVec N i - siteVec N k‖) =
      scatP S i k * Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) := fun k => by
    rw [Real.sqrt_mul (me_P_nonneg S i k), ← mul_assoc,
      Real.mul_self_sqrt (me_P_nonneg S i k)]
  simp only [e] at h
  refine h.trans ?_
  have h1 : Real.sqrt (∑ k, scatP S i k) ≤ 1 :=
    Real.sqrt_le_one.mpr (me_P_sum_le S i)
  calc Real.sqrt (∑ k, scatP S i k) *
        Real.sqrt (∑ k, scatP S i k * fsQ β b ‖siteVec N i - siteVec N k‖)
      ≤ 1 * Real.sqrt (∑ k, scatP S i k * fsQ β b ‖siteVec N i - siteVec N k‖) :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = Real.sqrt (fsE S β b i) := by rw [one_mul]; rfl

/-- `α_i e_i^ψ = Σ_k W_{ik} Q(r_{ik})`. -/
private theorem me_alpha_fsE {β : ℝ} (S : Matrix (Site N) (Site N) ℂ) (b : ℝ) (i : Site N) :
    scatAlpha S i * fsE S β b i =
      ∑ k, scatW S i k * profU (movePsi β) b ‖siteVec N i - siteVec N k‖ := by
  unfold fsE scatP
  by_cases h : scatAlpha S i = 0
  · have hW : ∀ k, scatW S i k = 0 := fun k => by
      have hs : ∑ k, scatW S i k = 0 := h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 hs k (Finset.mem_univ k)
    simp [h, hW]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [me_fsQ_eq]
    field_simp

private theorem me_moveG_nonneg {g : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z) (m : ℕ) (y : ℝ × ℝ)
    (i : Site N) : 0 ≤ moveG N g m y i :=
  setIntegral_nonneg (me_box_meas N) fun z _ =>
    mul_nonneg (hg _) ((kerK_mass N).2 m z (siteEmb i)).1

/-- `d_b^ψ(y) = Σ_j G(y − j) α_j e_j^ψ`. -/
theorem movingEnergy_energy_eq (β : ℝ) (g : ℝ × ℝ → ℝ) (S : Matrix (Site N) (Site N) ℂ)
    (m : ℕ) (b : ℝ) (y : ℝ × ℝ) :
    moveEnergy N β g S m b y = ∑ j, moveG N g m y j * scatAlpha S j * fsE S β b j := by
  unfold moveEnergy wEnergy
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, me_alpha_fsE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The `c_*` absorption of (45.23) [eq:FL14]: the rows with `ξ_j^ψ < c_*` cost at most
`c_*^{1/2} d_b^ψ`. -/
theorem movingEnergy_broad {β : ℝ} (hβ : 0 ≤ β) {g : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b cs : ℝ) (y : ℝ × ℝ) :
    moveXiMass N β g S m b y ≤
      moveBroad N β g S m b cs y + Real.sqrt cs * moveEnergy N β g S m b y := by
  classical
  rw [movingEnergy_energy_eq, moveBroad, fsBroadMass, moveXiMass, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  set A := moveG N g m y j * scatAlpha S j * fsE S β b j with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (me_moveG_nonneg hg m y j) (me_alpha_nonneg S j))
    (me_fsE_nonneg hβ S b j)
  have hξ1 : fsL S β b j / Real.sqrt (fsE S β b j) ≤ 1 := by
    rcases (Real.sqrt_nonneg (fsE S β b j)).eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]; exact me_fsL_le hβ S b j
  split_ifs with hbr
  · have : Real.sqrt (fsL S β b j / Real.sqrt (fsE S β b j)) ≤ 1 :=
      Real.sqrt_le_one.mpr hξ1
    have h2 := mul_le_mul_of_nonneg_left this hA0
    have h3 : 0 ≤ Real.sqrt cs * A := mul_nonneg (Real.sqrt_nonneg _) hA0
    nlinarith
  · simp only [IsBroad, not_and, not_le] at hbr
    rcases (me_fsE_nonneg hβ S b j).eq_or_lt with h0 | h0
    · rw [hA, ← h0]; simp
    · have hlt := hbr h0
      have hs : 0 < Real.sqrt (fsE S β b j) := Real.sqrt_pos.2 h0
      have hξ : fsL S β b j / Real.sqrt (fsE S β b j) ≤ cs := by
        rw [div_le_iff₀ hs]; exact hlt.le
      have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hξ) hA0
      linarith

end Broad

/-! ### Abel summation and the pathwise identity -/

section Path

private theorem me_abel (c M : ℕ → ℝ) (hM : M 0 = 0) : ∀ J : ℕ,
    ∑ k ∈ Finset.range J, c (k + 1) * (M (k + 1) - M k) =
      c J * M J - ∑ k ∈ Finset.range J, (c (k + 1) - c k) * M k
  | 0 => by simp [hM]
  | J + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, me_abel c M hM J]
    ring

open Finset in
/-- The pathwise form of the proof of (45.23) [eq:FL14] on the grid: the telescoped
increments of `𝒟_b` split into the time increment, the generator, and the martingale summed by
parts, with the drift `|𝓛Q_l + 2Z_l| ≤ C E_l` and weights `ω_b` moving by at most `δ h_k`. -/
theorem movingEnergy_path (m J : ℕ) (h : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (P Z E G M : ℕ → ℕ → ℝ)
    (Der Err : ℕ → ℝ) (Cd δ Gb : ℝ)
    (hc0 : ∀ k l, 0 ≤ c k l) (hc1 : ∀ k, ∑ l ∈ range (m + 1), c k l = 1)
    (hcl : ∀ k < J, ∀ l, |c (k + 1) l - c k l| ≤ δ * h k) (hh : ∀ k, 0 ≤ h k)
    (hM0 : ∀ l, M l 0 = 0)
    (hM : ∀ l j, M l (j + 1) = M l j + (P l (j + 1) - P l j - h j * G l j))
    (hG : ∀ l ≤ m, ∀ k < J, |G l k + 2 * Z l k| ≤ Cd * E l k)
    (hGb : ∀ l ≤ m, ∀ k < J, |G l k| ≤ Gb)
    (hTI : ∀ k < J, Der k - Err k ≤
      (∑ l ∈ range (m + 1), c (k + 1) l * P l k) - ∑ l ∈ range (m + 1), c k l * P l k) :
    (∑ l ∈ range (m + 1), c J l * (P m J - P l J)) + ∑ k ∈ range J, Der k ≤
      (∑ l ∈ range (m + 1), c 0 l * (P m 0 - P l 0)) +
        (∑ k ∈ range J, h k * (2 * ∑ l ∈ range (m + 1), c k l * (Z l k - Z m k))) +
        Cd * (∑ k ∈ range J, h k * (E m k + ∑ l ∈ range (m + 1), E l k)) +
        (∑ k ∈ range J, (h k * ((m + 1) * (δ * h k) * Gb) + Err k)) +
        (|M m J| + ∑ l ∈ range (m + 1),
          (|M l J| + ∑ k ∈ range J, δ * h k * |M l k|)) := by
  have hcle : ∀ k l, l ∈ range (m + 1) → c k l ≤ 1 := fun k l hl => by
    have := single_le_sum (fun l _ => hc0 k l) hl (f := c k)
    rw [hc1 k] at this; exact this
  set F : ℕ → ℝ := fun k => P m k - ∑ l ∈ range (m + 1), c k l * P l k with hF
  have hFe : ∀ k, ∑ l ∈ range (m + 1), c k l * (P m k - P l k) = F k := fun k => by
    simp only [hF, mul_sub, sum_sub_distrib, ← sum_mul, hc1 k, one_mul]
  rw [hFe, hFe]
  -- the increments
  set gen : ℕ → ℝ := fun k => h k * (G m k - ∑ l ∈ range (m + 1), c (k + 1) l * G l k)
    with hgen
  set mar : ℕ → ℝ := fun k => (M m (k + 1) - M m k) -
    ∑ l ∈ range (m + 1), c (k + 1) l * (M l (k + 1) - M l k) with hmar
  set ti : ℕ → ℝ := fun k => (∑ l ∈ range (m + 1), c (k + 1) l * P l k) -
    ∑ l ∈ range (m + 1), c k l * P l k with hti
  have hstep : ∀ k, F (k + 1) - F k = gen k + mar k - ti k := fun k => by
    have e1 : ∀ l, M l (k + 1) - M l k = P l (k + 1) - P l k - h k * G l k := fun l => by
      rw [hM l k]; ring
    have e3 : ∑ l ∈ range (m + 1), c (k + 1) l * (M l (k + 1) - M l k) =
        (∑ l ∈ range (m + 1), c (k + 1) l * P l (k + 1)) -
          (∑ l ∈ range (m + 1), c (k + 1) l * P l k) -
          h k * ∑ l ∈ range (m + 1), c (k + 1) l * G l k := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by rw [e1 l]; ring
    simp only [hF, hgen, hmar, hti]
    rw [e3, e1 m]
    ring
  have htel : F J - F 0 = ∑ k ∈ range J, (gen k + mar k - ti k) := by
    rw [← sum_range_sub F J]
    exact sum_congr rfl fun k _ => hstep k
  -- the generator
  have hgen_le : ∀ k ∈ range J, gen k ≤
      h k * (2 * ∑ l ∈ range (m + 1), c k l * (Z l k - Z m k)) +
        Cd * (h k * (E m k + ∑ l ∈ range (m + 1), E l k)) +
        h k * ((m + 1) * (δ * h k) * Gb) := fun k hk => by
    have hkJ : k < J := mem_range.1 hk
    have hmm : m ≤ m := le_rfl
    have g1 : G m k ≤ -2 * Z m k + Cd * E m k := by
      have := (abs_le.1 (hG m hmm k hkJ)).2; linarith
    have g2 : -∑ l ∈ range (m + 1), c k l * G l k ≤
        ∑ l ∈ range (m + 1), c k l * (2 * Z l k + Cd * E l k) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun l hl => ?_
      have hlm : l ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hl)
      have := (abs_le.1 (hG l hlm k hkJ)).1
      have := mul_le_mul_of_nonneg_left (show -G l k ≤ 2 * Z l k + Cd * E l k by linarith)
        (hc0 k l)
      linarith
    have g3 : ∑ l ∈ range (m + 1), c k l * (Cd * E l k) ≤
        Cd * ∑ l ∈ range (m + 1), E l k := by
      rw [mul_sum]
      refine sum_le_sum fun l hl => ?_
      have hlm : l ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hl)
      have hCE : 0 ≤ Cd * E l k := (abs_nonneg _).trans (hG l hlm k hkJ)
      calc c k l * (Cd * E l k) ≤ 1 * (Cd * E l k) :=
            mul_le_mul_of_nonneg_right (hcle k l hl) hCE
        _ = Cd * E l k := one_mul _
    have g4 : -∑ l ∈ range (m + 1), (c (k + 1) l - c k l) * G l k ≤
        (m + 1) * (δ * h k) * Gb := by
      have hb : ∀ l ∈ range (m + 1), -((c (k + 1) l - c k l) * G l k) ≤ δ * h k * Gb :=
        fun l hl => by
          have hlm : l ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hl)
          have h1 := hcl k hkJ l
          have h2 := hGb l hlm k hkJ
          have h3 : |(c (k + 1) l - c k l) * G l k| ≤ δ * h k * Gb := by
            rw [abs_mul]
            exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
          linarith [neg_abs_le ((c (k + 1) l - c k l) * G l k)]
      rw [← sum_neg_distrib]
      refine (sum_le_sum hb).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    have hz : 2 * ∑ l ∈ range (m + 1), c k l * (Z l k - Z m k) =
        2 * (∑ l ∈ range (m + 1), c k l * Z l k) - 2 * Z m k := by
      rw [show ∑ l ∈ range (m + 1), c k l * (Z l k - Z m k) =
          (∑ l ∈ range (m + 1), c k l * Z l k) - (∑ l ∈ range (m + 1), c k l) * Z m k by
        rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring, hc1 k]
      ring
    have hsplit : ∑ l ∈ range (m + 1), c (k + 1) l * G l k =
        (∑ l ∈ range (m + 1), c k l * G l k) +
          ∑ l ∈ range (m + 1), (c (k + 1) l - c k l) * G l k := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    have hsum2 : ∑ l ∈ range (m + 1), c k l * (2 * Z l k + Cd * E l k) =
        2 * (∑ l ∈ range (m + 1), c k l * Z l k) + ∑ l ∈ range (m + 1), c k l * (Cd * E l k) := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    have hk0 := hh k
    simp only [hgen]
    rw [hsplit, hz]
    have key : G m k - ((∑ l ∈ range (m + 1), c k l * G l k) +
        ∑ l ∈ range (m + 1), (c (k + 1) l - c k l) * G l k) ≤
        2 * (∑ l ∈ range (m + 1), c k l * Z l k) - 2 * Z m k +
          Cd * (E m k + ∑ l ∈ range (m + 1), E l k) + (m + 1) * (δ * h k) * Gb := by
      nlinarith
    calc h k * (G m k - ((∑ l ∈ range (m + 1), c k l * G l k) +
          ∑ l ∈ range (m + 1), (c (k + 1) l - c k l) * G l k))
        ≤ h k * (2 * (∑ l ∈ range (m + 1), c k l * Z l k) - 2 * Z m k +
          Cd * (E m k + ∑ l ∈ range (m + 1), E l k) + (m + 1) * (δ * h k) * Gb) :=
          mul_le_mul_of_nonneg_left key hk0
      _ = _ := by ring
  -- the martingale
  have hmar_eq : ∑ k ∈ range J, mar k = M m J -
      ∑ l ∈ range (m + 1), (c J l * M l J -
        ∑ k ∈ range J, (c (k + 1) l - c k l) * M l k) := by
    simp only [hmar]
    rw [sum_sub_distrib, sum_range_sub (M m) J, hM0, sub_zero, sum_comm]
    congr 1
    exact sum_congr rfl fun l _ => me_abel (fun k => c k l) (M l) (hM0 l) J
  have hmar_le : ∑ k ∈ range J, mar k ≤ |M m J| + ∑ l ∈ range (m + 1),
      (|M l J| + ∑ k ∈ range J, δ * h k * |M l k|) := by
    rw [hmar_eq, sub_eq_add_neg, ← sum_neg_distrib]
    refine add_le_add (le_abs_self _) (sum_le_sum fun l hl => ?_)
    have h1 : -(c J l * M l J) ≤ |M l J| := by
      have : |c J l * M l J| ≤ |M l J| := by
        rw [abs_mul, abs_of_nonneg (hc0 J l)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hcle J l hl)
      linarith [neg_abs_le (c J l * M l J)]
    have h2 : ∑ k ∈ range J, (c (k + 1) l - c k l) * M l k ≤
        ∑ k ∈ range J, δ * h k * |M l k| := sum_le_sum fun k hk => by
      have := hcl k (mem_range.1 hk) l
      calc (c (k + 1) l - c k l) * M l k ≤ |(c (k + 1) l - c k l) * M l k| := le_abs_self _
        _ = |c (k + 1) l - c k l| * |M l k| := abs_mul _ _
        _ ≤ δ * h k * |M l k| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
    linarith
  -- the time increment
  have hti_le : ∀ k ∈ range J, -ti k ≤ Err k - Der k := fun k hk => by
    have := hTI k (mem_range.1 hk); simp only [hti]; linarith
  have hS1 := sum_le_sum hgen_le
  have hS2 := sum_le_sum hti_le
  rw [sum_add_distrib, sum_add_distrib] at hS1
  rw [sum_sub_distrib] at hS2
  have hsplit2 : ∑ k ∈ range J, (gen k + mar k - ti k) =
      (∑ k ∈ range J, gen k) + (∑ k ∈ range J, mar k) + ∑ k ∈ range J, -ti k := by
    rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  have hCd : Cd * ∑ k ∈ range J, h k * (E m k + ∑ l ∈ range (m + 1), E l k) =
      ∑ k ∈ range J, Cd * (h k * (E m k + ∑ l ∈ range (m + 1), E l k)) := by rw [mul_sum]
  have hErr : ∑ k ∈ range J, (h k * ((m + 1) * (δ * h k) * Gb) + Err k) =
      (∑ k ∈ range J, h k * ((m + 1) * (δ * h k) * Gb)) + ∑ k ∈ range J, Err k :=
    sum_add_distrib
  rw [hsplit2] at htel
  rw [hCd, hErr]
  linarith

end Path

/-! ### The generator of a smoothed sphere test -/

section Gen

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift]

/-- The generator of `∫ g(y₀ − x) Q_l(x) dx` is the `g`-average of the generator of `Q_l(x)`. -/
private theorem me_gen_eq {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {l : ℕ}
    (hl : (2 : ℝ) ^ l ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    IntegrableOn (fun x => g (y0 - x) * clockGen (fun _ => e.shift)
      (fun A' y' _ => testQ (scatW (e.state w A' y')) l x) A y 0) (torusBox e.N) ∧
    clockGen (fun _ => e.shift) (fun A' y' _ => initial_phi e g l y0 w A' y') A y 0 =
      ∫ x in torusBox e.N, g (y0 - x) * clockGen (fun _ => e.shift)
        (fun A' y' _ => testQ (scatW (e.state w A' y')) l x) A y 0 := by
  classical
  have hfin : IsFiniteMeasure (volume.restrict (torusBox e.N)) := is_tm_box_finite e.N
  set μ : Measure (ℝ × ℝ) := volume.restrict (torusBox e.N) with hμ
  set Bq : ℝ := 256 * (e.N : ℝ) ^ 2 with hBq
  set Bg : ℝ := C₀ / L ^ 2 with hBg
  have hU : ∀ A' y', e.state w A' y' ∈ unitaryGroup (Site e.N) ℂ := fun A' y' =>
    is_tm_state_unit' e hw hτ0 hτ1.le A' y'
  have hQ : ∀ A' y' x, 0 ≤ testQ (scatW (e.state w A' y')) l x ∧
      testQ (scatW (e.state w A' y')) l x ≤ Bq := fun A' y' x => is_Q_bound (hU A' y') hl x
  have hgnn : ∀ x, 0 ≤ g (y0 - x) := fun x => hg.nonneg _
  have hgle : ∀ x, g (y0 - x) ≤ Bg := fun x => hg.le _
  have hBg0 : 0 ≤ Bg := le_trans (hg.nonneg 0) (hg.le 0)
  have hgm : Measurable fun x : ℝ × ℝ => g (y0 - x) :=
    hg.meas.comp (measurable_const.sub measurable_id)
  have hQm : ∀ A' y', Measurable fun x => testQ (scatW (e.state w A' y')) l x := fun A' y' =>
    (is_Q_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A' y')
      (fun i k => measurable_const) l).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  have hint1 : ∀ A' y', IntegrableOn (fun x => g (y0 - x) * testQ (scatW (e.state w A' y')) l x)
      (torusBox e.N) := fun A' y' =>
    is_tm_integrableOn_box (hgm.mul (hQm A' y')) (B := Bg * Bq) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hgnn x) (hQ A' y' x).1)]
      exact mul_le_mul (hgle x) (hQ A' y' x).2 (hQ A' y' x).1 hBg0
  have hF : ∀ a : Fin e.m, Measurable fun q : ℝ × (ℝ × ℝ) =>
      g (y0 - q.2) * (testQ (scatW (e.state w (insert a A) (Function.update y a q.1))) l q.2 -
        testQ (scatW (e.state w A y)) l q.2) := fun a => by
    have hupd0 : Measurable fun z : ℝ => Function.update y a z := measurable_update y
    have hupd : Measurable fun z : ℝ => (w, Function.update y a z) :=
      measurable_const.prodMk hupd0
    have hS : ∀ i k, Measurable fun z : ℝ =>
        e.state w (insert a A) (Function.update y a z) i k := fun i k => by
      have h := (is_sd_state_meas e (insert a A) i k).comp hupd
      exact h
    have h1 := is_Q_meas (X := ℝ) (N := e.N)
      (S := fun z => e.state w (insert a A) (Function.update y a z)) hS l
    exact (hgm.comp measurable_snd).mul (h1.sub ((hQm A y).comp measurable_snd))
  have hFi : ∀ a : Fin e.m, Integrable (fun q : ℝ × (ℝ × ℝ) =>
      g (y0 - q.2) * (testQ (scatW (e.state w (insert a A) (Function.update y a q.1))) l q.2 -
        testQ (scatW (e.state w A y)) l q.2)) (e.shift.prod μ) := fun a =>
    Integrable.of_bound (hF a).aestronglyMeasurable (Bg * Bq) (ae_of_all _ fun q => by
      have h1 := hQ (insert a A) (Function.update y a q.1) q.2
      have h2 := hQ A y q.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgnn q.2)]
      exact mul_le_mul (hgle q.2) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hBg0)
  have hstep : ∀ a : Fin e.m, ∫ z, (initial_phi e g l y0 w (insert a A) (Function.update y a z) -
        initial_phi e g l y0 w A y) ∂e.shift =
      ∫ x in torusBox e.N, g (y0 - x) * ∫ z, (testQ (scatW (e.state w (insert a A)
        (Function.update y a z))) l x - testQ (scatW (e.state w A y)) l x) ∂e.shift :=
    fun a => by
    have h1 : ∀ z, initial_phi e g l y0 w (insert a A) (Function.update y a z) -
        initial_phi e g l y0 w A y = ∫ x, g (y0 - x) * (testQ (scatW (e.state w (insert a A)
          (Function.update y a z))) l x - testQ (scatW (e.state w A y)) l x) ∂μ := fun z => by
      unfold initial_phi
      rw [← integral_sub (hint1 _ _) (hint1 _ _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [mul_sub]
    simp_rw [h1]
    rw [integral_integral_swap (hFi a)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ∫ z, g (y0 - x) * _ ∂e.shift = _
    rw [integral_const_mul]
  have hstepI : ∀ a : Fin e.m, Integrable (fun x => g (y0 - x) * ∫ z, (testQ (scatW (e.state w
      (insert a A) (Function.update y a z))) l x - testQ (scatW (e.state w A y)) l x)
        ∂e.shift) μ := fun a => by
    refine (hFi a).integral_prod_right.congr (ae_of_all _ fun x => ?_)
    change ∫ z, g (y0 - x) * _ ∂e.shift = _
    rw [integral_const_mul]
  refine ⟨?_, ?_⟩
  · unfold clockGen
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => hstepI a
  · unfold clockGen
    simp_rw [hstep, Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => hstepI a]

/-- The two-sided drift (42.5) for the `g`-averaged sphere test: `|𝓛Q̄ + 2Z̄| ≤ C Ē`. -/
private theorem me_gen_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ)
    {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {l : ℕ}
    (hl : (2 : ℝ) ^ l ≤ e.N) {Cd : ℝ} (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ)
    (hdr : ∀ x : ℝ × ℝ, |clockGen (fun _ => e.shift)
        (fun A' y' _ => testQ (scatW (e.state w A' y')) l x) A y 0 +
          2 * testZ (scatW (e.state w A y)) Finset.univ l x| ≤
        Cd * testE (scatW (e.state w A y)) (initial_eta e w A y) l x) :
    |clockGen (fun _ => e.shift) (fun A' y' _ => initial_phi e g l y0 w A' y') A y 0 +
        2 * initial_zbar e g l y0 w A y| ≤ Cd * initial_ebar e g l y0 w A y := by
  obtain ⟨hGi, hGe⟩ := me_gen_eq e hg hτ0 hτ1 hw hl A y y0
  have hU := is_tm_state_unit' e hw hτ0 hτ1.le A y
  have hgm : Measurable fun x : ℝ × ℝ => g (y0 - x) :=
    hg.meas.comp (measurable_const.sub measurable_id)
  have hBg0 : 0 ≤ C₀ / L ^ 2 := le_trans (hg.nonneg 0) (hg.le 0)
  have hZm : Measurable fun x => testZ (scatW (e.state w A y)) Finset.univ l x :=
    (is_Z_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) l).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  have hZi : IntegrableOn (fun x => g (y0 - x) * testZ (scatW (e.state w A y)) Finset.univ l x)
      (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul hZm) (B := C₀ / L ^ 2 * (256 * (e.N : ℝ) ^ 2)) fun x => by
      have := is_Z_bound hU hl x
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) this.1)]
      exact mul_le_mul (hg.le _) this.2 this.1 hBg0
  have hη0 : ∀ i, 0 ≤ initial_eta e w A y i := fun i => is_eta_nonneg e hτ0 hτ1 w A y i
  have hEm : Measurable fun x => testE (scatW (e.state w A y)) (initial_eta e w A y) l x :=
    (is_E_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) (η := fun _ => initial_eta e w A y)
      (fun i => measurable_const) l).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  have hEi : IntegrableOn (fun x => g (y0 - x) *
      testE (scatW (e.state w A y)) (initial_eta e w A y) l x) (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul hEm)
      (B := C₀ / L ^ 2 * (64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8))))
      fun x => by
        have := is_E_pt e hτ0 hτ1 hncp hp hw hl A y x
        rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) this.1)]
        exact mul_le_mul (hg.le _) this.2 this.1 hBg0
  unfold initial_zbar initial_ebar
  have e1 : 2 * ∫ x in torusBox e.N, g (y0 - x) * testZ (scatW (e.state w A y)) Finset.univ l x =
      ∫ x in torusBox e.N, 2 * (g (y0 - x) * testZ (scatW (e.state w A y)) Finset.univ l x) :=
    (integral_const_mul _ _).symm
  have e2 : Cd * ∫ x in torusBox e.N, g (y0 - x) *
      testE (scatW (e.state w A y)) (initial_eta e w A y) l x =
      ∫ x in torusBox e.N, Cd * (g (y0 - x) *
        testE (scatW (e.state w A y)) (initial_eta e w A y) l x) :=
    (integral_const_mul _ _).symm
  rw [hGe, e1, e2, ← integral_add hGi (hZi.const_mul 2)]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono (hGi.add (hZi.const_mul 2)).abs (hEi.const_mul Cd) fun x => ?_)
  have key : ∀ a G Z E : ℝ, 0 ≤ a → |G + 2 * Z| ≤ Cd * E →
      |a * G + 2 * (a * Z)| ≤ Cd * (a * E) := fun a G Z E ha h => by
    rw [show a * G + 2 * (a * Z) = a * (G + 2 * Z) by ring, abs_mul, abs_of_nonneg ha]
    nlinarith [abs_nonneg (G + 2 * Z)]
  exact key _ _ _ _ (hg.nonneg _) (hdr x)

end Gen

/-! ### Measurability and bounds of the moving functionals -/

section Funcs

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

private theorem me_moveG_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ) (i : Site N) :
    Measurable fun y => moveG N g m y i := by
  have hF : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => g (q.1 - q.2) * kerP N m q.2 (siteEmb i) :=
    (hg.comp (measurable_fst.sub measurable_snd)).mul
      ((is_tm_kerP (N := N) m).1.comp (measurable_snd.prodMk measurable_const))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

private theorem me_moveG_bd {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (m : ℕ)
    (y : ℝ × ℝ) (i : Site N) : 0 ≤ moveG N g m y i ∧ moveG N g m y i ≤ C₀ / L ^ 2 := by
  have hfin := is_tm_box_finite N
  have hk := fun z => (kerK_mass N).2 m z (siteEmb i)
  have hBg : 0 ≤ C₀ / L ^ 2 := (hg.nonneg 0).trans (hg.le 0)
  have hkm : Measurable fun z => kerP N m z (siteEmb i) :=
    (is_tm_kerP (N := N) m).1.comp (measurable_id.prodMk measurable_const)
  have hkb := (is_tm_kerP (N := N) m).2.1
  have hint : IntegrableOn (fun z => kerP N m z (siteEmb i)) (torusBox N) :=
    is_tm_integrableOn_box hkm (B := sphereC N 1 ^ 2 * 4) fun z => by
      rw [abs_of_nonneg (hkb z _).1]; exact (hkb z _).2
  have hint2 : IntegrableOn (fun z => g (y - z) * kerP N m z (siteEmb i)) (torusBox N) :=
    is_tm_integrableOn_box ((hg.meas.comp (measurable_const.sub measurable_id)).mul hkm)
      (B := C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4)) fun z => by
      rw [abs_mul, abs_of_nonneg (hg.nonneg _), abs_of_nonneg (hkb z _).1]
      exact mul_le_mul (hg.le _) (hkb z _).2 (hkb z _).1 hBg
  change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb i) ∧
    ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb i) ≤ C₀ / L ^ 2
  refine ⟨setIntegral_nonneg (is_tm_box_meas N) fun z _ => mul_nonneg (hg.nonneg _) (hk z).1, ?_⟩
  calc ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb i)
      ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N m z (siteEmb i) :=
        setIntegral_mono_on hint2 (hint.const_mul _) (is_tm_box_meas N) fun z _ =>
          mul_le_mul_of_nonneg_right (hg.le _) (hk z).1
    _ = C₀ / L ^ 2 := by rw [integral_const_mul, (hk 0).2.1, mul_one]

private theorem me_moveG_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (m : ℕ)
    (i : Site N) : IntegrableOn (fun y => moveG N g m y i) (torusBox N) :=
  is_tm_integrableOn_box (me_moveG_meas hg.meas m i) (B := C₀ / L ^ 2) fun y => by
    rw [abs_of_nonneg (me_moveG_bd hg m y i).1]; exact (me_moveG_bd hg m y i).2

private theorem me_En_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (β : ℝ)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b : ℝ) :
    IntegrableOn (fun y => moveEnergy N β g S m b y) (torusBox N) := by
  have e : (fun y => moveEnergy N β g S m b y) =
      fun y => ∑ j, moveG N g m y j * scatAlpha S j * fsE S β b j :=
    funext fun y => movingEnergy_energy_eq β g S m b y
  rw [e]
  exact integrable_finsetSum _ fun j _ => ((me_moveG_int hg m j).mul_const _).mul_const _

private theorem me_Xi_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (β : ℝ)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b : ℝ) :
    IntegrableOn (fun y => moveXiMass N β g S m b y) (torusBox N) :=
  integrable_finsetSum _ fun j _ =>
    (((me_moveG_int hg m j).mul_const _).mul_const _).mul_const _

private theorem me_Br_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (β : ℝ)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b cs : ℝ) :
    IntegrableOn (fun y => moveBroad N β g S m b cs y) (torusBox N) := by
  classical
  refine integrable_finsetSum _ fun j _ => ?_
  by_cases hb : IsBroad S β b cs j
  · simp only [hb, ↓reduceIte]
    exact ((me_moveG_int hg m j).mul_const _).mul_const _
  · simp only [hb, ↓reduceIte]
    exact integrable_zero _ _ _

private theorem me_alpha_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (i : Site N) :
    Measurable fun a => scatAlpha (S a) i :=
  Finset.measurable_sum _ fun k _ => is_W_meas hS i k

private theorem me_fsE_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (β b : ℝ) (i : Site N) :
    Measurable fun a => fsE (S a) β b i :=
  Finset.measurable_sum _ fun k _ => ((is_W_meas hS i k).div (me_alpha_meas hS i)).mul_const _

private theorem me_fsL_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (β b : ℝ) (i : Site N) :
    Measurable fun a => fsL (S a) β b i :=
  Finset.measurable_sum _ fun k _ => ((is_W_meas hS i k).div (me_alpha_meas hS i)).mul_const _

private theorem me_En_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (β : ℝ) (m : ℕ) (b : ℝ) :
    Measurable fun p : (ℝ × ℝ) × X => moveEnergy N β g (S p.2) m b p.1 := by
  have e : (fun p : (ℝ × ℝ) × X => moveEnergy N β g (S p.2) m b p.1) =
      fun p => ∑ j, moveG N g m p.1 j * scatAlpha (S p.2) j * fsE (S p.2) β b j :=
    funext fun p => movingEnergy_energy_eq β g (S p.2) m b p.1
  rw [e]
  exact Finset.measurable_sum _ fun j _ => (((me_moveG_meas hg m j).comp measurable_fst).mul
    ((me_alpha_meas hS j).comp measurable_snd)).mul ((me_fsE_meas hS β b j).comp measurable_snd)

private theorem me_Br_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (β : ℝ) (m : ℕ) (b cs : ℝ) :
    Measurable fun p : (ℝ × ℝ) × X => moveBroad N β g (S p.2) m b cs p.1 := by
  classical
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · have h1 : Measurable fun p : (ℝ × ℝ) × X => fsE (S p.2) β b i :=
      (me_fsE_meas hS β b i).comp measurable_snd
    have h2 : Measurable fun p : (ℝ × ℝ) × X => fsL (S p.2) β b i :=
      (me_fsL_meas hS β b i).comp measurable_snd
    exact (measurableSet_lt measurable_const h1).inter
      (measurableSet_le (measurable_const.mul h1.sqrt) h2)
  · exact (((me_moveG_meas hg m i).comp measurable_fst).mul
      ((me_alpha_meas hS i).comp measurable_snd)).mul ((me_fsE_meas hS β b i).comp measurable_snd)

private theorem me_Zsel_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (Bs : ℝ) (m : ℕ) (b : ℝ) :
    Measurable fun p : X × (ℝ × ℝ) => testZ (scatW (S p.1))
      (Finset.univ.filter fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N (S p.1) j)
      m p.2 := by
  classical
  have hrow : ∀ j, Measurable fun a => moveRowE N (S a) j := fun j =>
    (Finset.measurable_sum _ fun k _ => (is_W_meas hS j k).mul_const _).div (me_alpha_meas hS j)
  have hu : Measurable fun p : X × (ℝ × ℝ) => ∑ i ∈ Finset.univ.filter
      (fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N (S p.1) j),
      rowZ (scatW (S p.1)) (sphereTest N (2 ^ m) p.2) i := by
    simp_rw [Finset.sum_filter]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_le measurable_const ((hrow i).comp measurable_fst)) (is_rowZ_meas hS _ i)
      measurable_const
  exact is_conv_meas (N := N) m (u := fun a y => ∑ i ∈ Finset.univ.filter
    (fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N (S a) j),
    rowZ (scatW (S a)) (sphereTest N (2 ^ m) y) i) hu

private theorem me_Cen_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (Bs : ℝ) (m : ℕ) (b : ℝ) :
    Measurable fun p : (ℝ × ℝ) × X => moveCen N Bs g (S p.2) m b p.1 :=
  is_gint_meas (N := N) hg (F := fun a x => testZ (scatW (S a))
    (Finset.univ.filter fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N (S a) j) m x)
    (me_Zsel_meas hS Bs m b)

/-- `0 ≤ d_b^ψ ≤ C(N, β, b, g)` at a unitary state. -/
private theorem me_En_bd {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) {β : ℝ}
    (hβ : 0 ≤ β) {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (m : ℕ)
    (b : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveEnergy N β g S m b y ∧ moveEnergy N β g S m b y ≤
      ∑ j : Site N, C₀ / L ^ 2 * 4 * ∑ k : Site N, fsQ β b ‖siteVec N j - siteVec N k‖ := by
  rw [movingEnergy_energy_eq]
  have hBg : 0 ≤ C₀ / L ^ 2 := (hg.nonneg 0).trans (hg.le 0)
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (me_moveG_bd hg m y j).1
    (me_alpha_nonneg S j)) (me_fsE_nonneg hβ S b j), Finset.sum_le_sum fun j _ => ?_⟩
  have hE : fsE S β b j ≤ ∑ k : Site N, fsQ β b ‖siteVec N j - siteVec N k‖ :=
    Finset.sum_le_sum fun k _ => by
      have hP : scatP S j k ≤ 1 := div_le_one_of_le₀
        (Finset.single_le_sum (fun k _ => sq_nonneg ‖(S - 1) j k‖) (Finset.mem_univ k))
        (me_alpha_nonneg S j)
      exact mul_le_of_le_one_left (me_fsQ_nonneg hβ b _) hP
  exact mul_le_mul (mul_le_mul (me_moveG_bd hg m y j).2 (is_se_alpha_le hS j)
    (me_alpha_nonneg S j) hBg) hE (me_fsE_nonneg hβ S b j) (by positivity)

private theorem me_Br_bd {β : ℝ} (hβ : 0 ≤ β) {g : ℝ × ℝ → ℝ} (hg : ∀ z, 0 ≤ g z)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b cs : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveBroad N β g S m b cs y ∧ moveBroad N β g S m b cs y ≤ moveEnergy N β g S m b y := by
  classical
  rw [movingEnergy_energy_eq]
  have h0 : ∀ j, 0 ≤ moveG N g m y j * scatAlpha S j * fsE S β b j := fun j =>
    mul_nonneg (mul_nonneg (me_moveG_nonneg hg m y j) (me_alpha_nonneg S j))
      (me_fsE_nonneg hβ S b j)
  refine ⟨Finset.sum_nonneg fun j _ => ?_, Finset.sum_le_sum fun j _ => ?_⟩
  · split_ifs
    · exact h0 j
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact h0 j

end Funcs

/-! ### The moving functionals at the grid nodes -/

section Nodes

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ}

omit hν in
private theorem me_nodeS_meas (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.nodeS ω k i j :=
  is_tm_grid_meas e (G := fun w A y => e.state w A y i j) (fun A => is_sd_state_meas e A i j) k

omit hν in
/-- `Q_l^y` at node `k` is the `g̃_l`-average of `Q_l` at the node state. -/
private theorem me_Q_eq {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (m : ℕ) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) (k : ℕ) (y : ℝ × ℝ) :
    moveQ e.N g (scatW (e.nodeS ω k)) m l y =
      initial_nodePhi e (movingEnergy_dens e.N g m l) l k (y, ω) := by
  have hU := is_tm_state_unit' e hω hτ0 hτ1.le (clockRung ω.2 k) (clockY ω.2 k)
  have hQm : Measurable fun x => testQ (scatW (e.nodeS ω k)) l x :=
    (is_Q_meas (X := Unit) (N := e.N) (S := fun _ => e.nodeS ω k)
      (fun i k => measurable_const) l).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  unfold moveQ
  rw [movingEnergy_smooth_eq hg m l hQm (B := 256 * (e.N : ℝ) ^ 2) (fun x => by
    have hb := is_Q_bound (S := e.nodeS ω k) hU hl x
    rw [abs_of_nonneg hb.1]; exact hb.2) y]
  rfl

omit hν in
/-- `Z_l^y` at node `k` is the `g̃_l`-average of `Z_l` at the node state. -/
private theorem me_Z_eq {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (m : ℕ) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) (k : ℕ) (y : ℝ × ℝ) :
    moveZ e.N g (scatW (e.nodeS ω k)) m l y =
      initial_nodeZ e (movingEnergy_dens e.N g m l) l k (y, ω) := by
  have hU := is_tm_state_unit' e hω hτ0 hτ1.le (clockRung ω.2 k) (clockY ω.2 k)
  have hZm : Measurable fun x => testZ (scatW (e.nodeS ω k)) Finset.univ l x :=
    (is_Z_meas (X := Unit) (N := e.N) (S := fun _ => e.nodeS ω k)
      (fun i k => measurable_const) l).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
  unfold moveZ
  rw [movingEnergy_smooth_eq hg m l hZm (B := 256 * (e.N : ℝ) ^ 2) (fun x => by
    have hb := is_Z_bound (S := e.nodeS ω k) hU hl x
    rw [abs_of_nonneg hb.1]; exact hb.2) y]
  rfl

private theorem me_phi_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) (k : ℕ) :
    IntegrableOn (fun y => initial_nodePhi e g l k (y, ω)) (torusBox e.N) :=
  is_tm_integrableOn_box ((is_node_Phi_meas e hg.meas l k).comp
    (measurable_id.prodMk measurable_const)) (B := 256 * (e.N : ℝ) ^ 2) fun y => by
    have := is_Phi_bound e hg hτ0 hτ1 hω hl (clockRung ω.2 k) (clockY ω.2 k) y
    change |initial_phi e g l y ω.1 (clockRung ω.2 k) (clockY ω.2 k)| ≤ _
    rw [abs_of_nonneg this.1]; exact this.2

private theorem me_zbar_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) (k : ℕ) :
    IntegrableOn (fun y => initial_nodeZ e g l k (y, ω)) (torusBox e.N) :=
  is_tm_integrableOn_box ((is_node_Zbar_meas e hg.meas l k).comp
    (measurable_id.prodMk measurable_const)) (B := 256 * (e.N : ℝ) ^ 2) fun y => by
    have := is_Zbar_bound e hg hτ0 hτ1 hω hl (clockRung ω.2 k) (clockY ω.2 k) y
    change |initial_zbar e g l y ω.1 (clockRung ω.2 k) (clockY ω.2 k)| ≤ _
    rw [abs_of_nonneg this.1]; exact this.2

end Nodes

/-! ### The pathwise inequality along a grid path -/

section Omega

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)

/-- The compensated process of `Q_l^y` along the grid nodes (§45.2.5 [step:FL5]). -/
def movingEnergy_mart (g : ℝ × ℝ → ℝ) (m l j : ℕ) (p : (ℝ × ℝ) × e.GridΩ ng) : ℝ :=
  e.gridMart gr (fun _ ω A y' => initial_phi e (movingEnergy_dens e.N g m l) l p.1 ω.1 A y') j
    p.2

/-- The right side of the pathwise form of (45.23) [eq:FL14]: the initial value, the angular
terms, the discretization error and the compensated processes summed by parts. -/
def movingEnergy_rhs (g : ℝ × ℝ → ℝ) (m J : ℕ) (β ν Cd Gb Λb : ℝ) (b : ℕ → ℝ)
    (p : (ℝ × ℝ) × e.GridΩ ng) : ℝ :=
  (∑ l ∈ Finset.range (m + 1), moveW β m (b 0) l *
      (initial_nodePhi e (movingEnergy_dens e.N g m m) m 0 p -
        initial_nodePhi e (movingEnergy_dens e.N g m l) l 0 p)) +
    Cd * (∑ k ∈ Finset.range J, clockStep gr k *
      (initial_nodeE e (movingEnergy_dens e.N g m m) m k p +
        ∑ l ∈ Finset.range (m + 1), initial_nodeE e (movingEnergy_dens e.N g m l) l k p)) +
    (∑ k ∈ Finset.range J, (clockStep gr k * ((m + 1) * (β * ν * clockStep gr k) * Gb) +
      β ^ 2 / 2 * Λb * (ν * clockStep gr k) ^ 2)) +
    (|movingEnergy_mart e gr g m m J p| + ∑ l ∈ Finset.range (m + 1),
      (|movingEnergy_mart e gr g m l J p| +
        ∑ k ∈ Finset.range J, β * ν * clockStep gr k * |movingEnergy_mart e gr g m l k p|))

omit hν in
private theorem me_ebar_nonneg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (l k : ℕ) (p : (ℝ × ℝ) × e.GridΩ ng) :
    0 ≤ initial_nodeE e g l k p :=
  setIntegral_nonneg (is_tm_box_meas _) fun x _ => mul_nonneg (hg.nonneg _)
    (is_E_nonneg (fun i => is_eta_nonneg e hτ0 hτ1 _ _ _ i) l x)

/-- The pathwise inequality behind (45.23) [eq:FL14] at a sample with nonnegative strengths and
the two-sided drift at the nodes, for a weight `0 ≤ φ ≤ 1`. -/
private theorem me_pt {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {β ν Cd : ℝ} (hβ : 0 < β)
    (hν0 : 0 ≤ ν) (hCd : 0 ≤ Cd) {J : ℕ} {b : ℕ → ℝ}
    (hb : ∀ k < J, b (k + 1) - b k = ν * clockStep gr k)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x)
    (hdr : ∀ l ≤ m, ∀ k < J, ∀ x : ℝ × ℝ,
      |clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state ω.1 A y)) l x)
          (clockRung ω.2 k) (clockY ω.2 k) 0 + 2 * testZ (scatW (e.nodeS ω k)) Finset.univ l x| ≤
        Cd * testE (scatW (e.nodeS ω k)) (initial_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k))
          l x)
    (y : ℝ × ℝ) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    φ * moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y +
        ν * ∑ k ∈ Finset.range J, clockStep gr k *
          (φ * moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y) ≤
      movingEnergy_rhs e gr g m J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
        (m * (256 * (e.N : ℝ) ^ 2)) b
          (y, ω) +
        2 * ∑ k ∈ Finset.range J, clockStep gr k * (φ * ∑ l ∈ Finset.range (m + 1),
          moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
            moveZ e.N g (scatW (e.nodeS ω k)) m m y)) := by
  classical
  set Gd : ℕ → ℝ × ℝ → ℝ := movingEnergy_dens e.N g m with hGd
  have hGdd : ∀ l, TorusDensity e.N C₀ L (Gd l) := fun l => movingEnergy_dens_density hg m l
  have hlN : ∀ l ≤ m, (2 : ℝ) ^ l ≤ e.N := fun l hl =>
    (pow_le_pow_right₀ (by norm_num) hl).trans hm
  set P : ℕ → ℕ → ℝ := fun l k => initial_nodePhi e (Gd l) l k (y, ω) with hP
  set Z : ℕ → ℕ → ℝ := fun l k => initial_nodeZ e (Gd l) l k (y, ω) with hZ
  set E : ℕ → ℕ → ℝ := fun l k => initial_nodeE e (Gd l) l k (y, ω) with hE
  set G : ℕ → ℕ → ℝ := fun l k => clockGen (fun _ => e.shift)
    (fun A' y' _ => initial_phi e (Gd l) l y ω.1 A' y') (clockRung ω.2 k) (clockY ω.2 k) 0
    with hG
  set M : ℕ → ℕ → ℝ := fun l j => movingEnergy_mart e gr g m l j (y, ω) with hM
  set c : ℕ → ℕ → ℝ := fun k l => moveW β m (b k) l with hc
  have hQ : ∀ l ≤ m, ∀ k, moveQ e.N g (scatW (e.nodeS ω k)) m l y = P l k := fun l hl k =>
    me_Q_eq e hg hτ0 hτ1 m (hlN l hl) ω hω k y
  have hZe : ∀ l ≤ m, ∀ k, moveZ e.N g (scatW (e.nodeS ω k)) m l y = Z l k := fun l hl k =>
    me_Z_eq e hg hτ0 hτ1 m (hlN l hl) ω hω k y
  have hPb : ∀ l ≤ m, ∀ k, 0 ≤ P l k ∧ P l k ≤ 256 * (e.N : ℝ) ^ 2 := fun l hl k =>
    is_Phi_bound e (hGdd l) hτ0 hτ1 hω (hlN l hl) _ _ y
  have hc0 : ∀ k l, 0 ≤ c k l := fun k l => (moveW_prob hβ m (b k)).1 l
  have hc1 : ∀ k, ∑ l ∈ Finset.range (m + 1), c k l = 1 := fun k => (moveW_prob hβ m (b k)).2
  have hh : ∀ k, 0 ≤ clockStep gr k := is_tm_step_nonneg gr
  have hcl : ∀ k < J, ∀ l, |c (k + 1) l - c k l| ≤ β * ν * clockStep gr k := fun k hk l => by
    have := movingEnergy_moveW_lip hβ.le m (b (k + 1)) (b k) l
    rw [hb k hk, abs_of_nonneg (mul_nonneg hν0 (hh k))] at this
    simp only [hc]; linarith
  have hM0 : ∀ l, M l 0 = 0 := fun l => by simp [hM, movingEnergy_mart, Experiment.gridMart]
  have hMs : ∀ l j, M l (j + 1) = M l j + (P l (j + 1) - P l j - clockStep gr j * G l j) :=
    fun l j => by
      simp only [hM, movingEnergy_mart, Experiment.gridMart, Finset.sum_range_succ]
      rfl
  have hGa : ∀ l ≤ m, ∀ k < J, |G l k + 2 * Z l k| ≤ Cd * E l k := fun l hl k hk =>
    me_gen_abs e (hGdd l) hτ0 hτ1 hncp hp hω (hlN l hl) (clockRung ω.2 k) (clockY ω.2 k) y
      (hdr l hl k hk)
  have hGb : ∀ l ≤ m, ∀ k < J, |G l k| ≤ e.m * (2 * (256 * (e.N : ℝ) ^ 2)) := fun l hl k _ =>
    is_clockGen_bound e (F := fun A y' => initial_phi e (Gd l) l y ω.1 A y') (fun A y' => by
      have := is_Phi_bound e (hGdd l) hτ0 hτ1 hω (hlN l hl) A y' y
      rw [abs_of_nonneg this.1]; exact this.2) _ _
  set Λ : ℕ → ℝ := fun k => ∑ l ∈ Finset.Icc 1 m, |moveQ e.N g (scatW (e.nodeS ω k)) m l y -
    moveQ e.N g (scatW (e.nodeS ω k)) m (l - 1) y| with hΛ
  have hΛb : ∀ k, Λ k ≤ m * (256 * (e.N : ℝ) ^ 2) := fun k => by
    have : ∀ l ∈ Finset.Icc 1 m, |moveQ e.N g (scatW (e.nodeS ω k)) m l y -
        moveQ e.N g (scatW (e.nodeS ω k)) m (l - 1) y| ≤ 256 * (e.N : ℝ) ^ 2 := fun l hl => by
      have hl' := (Finset.mem_Icc.1 hl).2
      rw [hQ l hl' k, hQ (l - 1) (by omega) k]
      have h1 := hPb l hl' k
      have h2 := hPb (l - 1) (by omega) k
      rw [abs_le]; constructor <;> linarith
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  have hTI : ∀ k < J, moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y * (b (k + 1) - b k) -
      β ^ 2 / 2 * Λ k * (b (k + 1) - b k) ^ 2 ≤
      (∑ l ∈ Finset.range (m + 1), c (k + 1) l * P l k) -
        ∑ l ∈ Finset.range (m + 1), c k l * P l k := fun k hk => by
    have hbb : b k ≤ b (k + 1) := by
      have := hb k hk; have := mul_nonneg hν0 (hh k); linarith
    have := movingEnergy_taylor e.N hβ.le g (scatW (e.nodeS ω k)) m y hbb
    have e1 : ∀ b', ∑ l ∈ Finset.range (m + 1),
        moveW β m b' l * moveQ e.N g (scatW (e.nodeS ω k)) m l y =
        ∑ l ∈ Finset.range (m + 1), moveW β m b' l * P l k := fun b' =>
      Finset.sum_congr rfl fun l hl => by
        rw [hQ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) k]
    rw [e1, e1] at this
    exact this
  have key := movingEnergy_path m J (clockStep gr) c P Z E G M
    (fun k => moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y * (b (k + 1) - b k))
    (fun k => β ^ 2 / 2 * Λ k * (b (k + 1) - b k) ^ 2) Cd (β * ν)
    (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) hc0 hc1 hcl hh hM0 hMs hGa hGb hTI
  have hDJ : ∑ l ∈ Finset.range (m + 1), c J l * (P m J - P l J) =
      moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y := by
    unfold moveD
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hQ m le_rfl J, hQ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) J]
  have hD0 : ∑ l ∈ Finset.range (m + 1), c 0 l * (P m 0 - P l 0) =
      moveD e.N β g (scatW (e.nodeS ω 0)) m (b 0) y := by
    unfold moveD
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hQ m le_rfl 0, hQ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) 0]
  have hDer : ∑ k ∈ Finset.range J,
      moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y * (b (k + 1) - b k) =
      ν * ∑ k ∈ Finset.range J, clockStep gr k *
        moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hb k (Finset.mem_range.1 hk)]; ring
  have hZc : ∑ k ∈ Finset.range J, clockStep gr k *
      (2 * ∑ l ∈ Finset.range (m + 1), c k l * (Z l k - Z m k)) =
      2 * ∑ k ∈ Finset.range J, clockStep gr k * ∑ l ∈ Finset.range (m + 1),
        moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
          moveZ e.N g (scatW (e.nodeS ω k)) m m y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ l ∈ Finset.range (m + 1), c k l * (Z l k - Z m k) =
        ∑ l ∈ Finset.range (m + 1), moveW β m (b k) l *
          (moveZ e.N g (scatW (e.nodeS ω k)) m l y - moveZ e.N g (scatW (e.nodeS ω k)) m m y) :=
      Finset.sum_congr rfl fun l hl => by
        rw [hZe m le_rfl k, hZe l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) k]
    rw [this]; ring
  have hErr : ∑ k ∈ Finset.range J, (clockStep gr k * ((m + 1) * (β * ν * clockStep gr k) *
      (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))) + β ^ 2 / 2 * Λ k * (b (k + 1) - b k) ^ 2) ≤
      ∑ k ∈ Finset.range J, (clockStep gr k * ((m + 1) * (β * ν * clockStep gr k) *
        (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))) +
        β ^ 2 / 2 * (m * (256 * (e.N : ℝ) ^ 2)) * (ν * clockStep gr k) ^ 2) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hb k (Finset.mem_range.1 hk)]
    have := hΛb k
    have : 0 ≤ β ^ 2 / 2 * (ν * clockStep gr k) ^ 2 := by positivity
    nlinarith
  have hmain : moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y +
      ν * ∑ k ∈ Finset.range J, clockStep gr k *
        moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y ≤
      movingEnergy_rhs e gr g m J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
        (m * (256 * (e.N : ℝ) ^ 2)) b
          (y, ω) +
        2 * ∑ k ∈ Finset.range J, clockStep gr k * ∑ l ∈ Finset.range (m + 1),
          moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
            moveZ e.N g (scatW (e.nodeS ω k)) m m y) := by
    rw [hDJ, hDer, hZc] at key
    unfold movingEnergy_rhs
    simp only [hM] at key
    linarith
  have hU0 := Experiment.state_unitary e hτ0.le hτ1.le hω (clockRung ω.2 0) (clockY ω.2 0)
  have hD0n : 0 ≤ moveD e.N β g (scatW (e.nodeS ω 0)) m (b 0) y :=
    (move_nonneg e.N hβ g hg m hm (e.nodeS ω 0) hU0.1 hU0.2 (b 0) y).2
  have hR0 : 0 ≤ movingEnergy_rhs e gr g m J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
      (m * (256 * (e.N : ℝ) ^ 2)) b (y, ω) := by
    unfold movingEnergy_rhs
    have h1 : 0 ≤ ∑ l ∈ Finset.range (m + 1), moveW β m (b 0) l *
        (initial_nodePhi e (movingEnergy_dens e.N g m m) m 0 (y, ω) -
          initial_nodePhi e (movingEnergy_dens e.N g m l) l 0 (y, ω)) := by
      have h := hD0; simp only [hc, hP, hGd] at h; rw [h]; exact hD0n
    have h2 : 0 ≤ Cd * ∑ k ∈ Finset.range J, clockStep gr k *
        (initial_nodeE e (movingEnergy_dens e.N g m m) m k (y, ω) +
          ∑ l ∈ Finset.range (m + 1), initial_nodeE e (movingEnergy_dens e.N g m l) l k (y, ω)) :=
      mul_nonneg hCd (Finset.sum_nonneg fun k _ => mul_nonneg (hh k)
        (add_nonneg (me_ebar_nonneg e (hGdd m) hτ0 hτ1 m k _)
          (Finset.sum_nonneg fun l _ => me_ebar_nonneg e (hGdd l) hτ0 hτ1 l k _)))
    have h3 : 0 ≤ ∑ k ∈ Finset.range J, (clockStep gr k * ((m + 1) * (β * ν * clockStep gr k) *
        (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))) +
        β ^ 2 / 2 * (m * (256 * (e.N : ℝ) ^ 2)) * (ν * clockStep gr k) ^ 2) :=
      Finset.sum_nonneg fun k _ => by have := hh k; positivity
    have h4 : 0 ≤ |movingEnergy_mart e gr g m m J (y, ω)| + ∑ l ∈ Finset.range (m + 1),
        (|movingEnergy_mart e gr g m l J (y, ω)| + ∑ k ∈ Finset.range J,
          β * ν * clockStep gr k * |movingEnergy_mart e gr g m l k (y, ω)|) :=
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun l _ => add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun k _ => by have := hh k; positivity))
    linarith
  have e1 : φ * moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y +
      ν * ∑ k ∈ Finset.range J, clockStep gr k *
        (φ * moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y) =
      φ * (moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y + ν * ∑ k ∈ Finset.range J,
        clockStep gr k * moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : 2 * ∑ k ∈ Finset.range J, clockStep gr k * (φ * ∑ l ∈ Finset.range (m + 1),
      moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
        moveZ e.N g (scatW (e.nodeS ω k)) m m y)) =
      φ * (2 * ∑ k ∈ Finset.range J, clockStep gr k * ∑ l ∈ Finset.range (m + 1),
        moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
          moveZ e.N g (scatW (e.nodeS ω k)) m m y)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hmain hφ0, mul_le_mul_of_nonneg_right hφ1 hR0]

end Omega

/-! ### The per-sample inequality integrated over the box -/

section PerSample

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {ng : ℕ}
  (gr : GridNodes ng)

omit hν [IsFiniteMeasure e.law] in
private theorem me_yint {F : (ℝ × ℝ) × e.GridΩ ng → ℝ} (hF : Measurable F) (ω : e.GridΩ ng)
    {B : ℝ} (hb : ∀ y, |F (y, ω)| ≤ B) :
    IntegrableOn (fun y => F (y, ω)) (torusBox e.N) :=
  is_tm_integrableOn_box (hF.comp (measurable_id.prodMk measurable_const)) hb

omit hν [IsFiniteMeasure e.law] in
private theorem me_wint {φ X : ℝ × ℝ → ℝ} (hφ : Measurable φ) (hφb : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hX : IntegrableOn X (torusBox e.N)) :
    IntegrableOn (fun y => φ y * X y) (torusBox e.N) :=
  Integrable.bdd_mul (c := 1) hX hφ.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφb y).1]; exact (hφb y).2)

omit [IsFiniteMeasure e.law] in
private theorem me_ebar_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {l : ℕ}
    (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x) (k : ℕ) :
    IntegrableOn (fun y => initial_nodeE e g l k (y, ω)) (torusBox e.N) :=
  me_yint e (is_node_Ebar_meas e hg.meas l k) ω fun y => by
    have := is_Ebar_bound e hg hτ0 hτ1 hncp hp hω hl (clockRung ω.2 k) (clockY ω.2 k) y
    change |initial_ebar e g l y ω.1 (clockRung ω.2 k) (clockY ω.2 k)| ≤ _
    rw [abs_of_nonneg this.1]; exact this.2

private theorem movingEnergy_mart_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {m l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) (j : ℕ) :
    IntegrableOn (fun y => |movingEnergy_mart e gr g m l j (y, ω)|) (torusBox e.N) :=
  me_yint e (is_mart_meas' e gr (movingEnergy_dens_density hg m l).meas l j) ω fun y => by
    rw [abs_abs]
    exact is_mart_bound e (movingEnergy_dens_density hg m l) hτ0 hτ1 hω hl gr j ω.2 y

private theorem me_R_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (J : ℕ) (β ν Cd Gb Λb : ℝ) (b : ℕ → ℝ) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) :
    IntegrableOn (fun y => movingEnergy_rhs e gr g m J β ν Cd Gb Λb b (y, ω)) (torusBox e.N) := by
  have hfin := is_tm_box_finite e.N
  have hGd := fun l => movingEnergy_dens_density (l := l) hg m
  have hlN : ∀ l ∈ Finset.range (m + 1), (2 : ℝ) ^ l ≤ e.N := fun l hl =>
    (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))).trans hm
  unfold movingEnergy_rhs
  refine (((integrable_finsetSum _ fun l hl => ?_).add ?_).add (integrable_const _)).add
    ((movingEnergy_mart_int e gr hg hτ0 hτ1 hm ω hω J).add (integrable_finsetSum _ fun l hl =>
      (movingEnergy_mart_int e gr hg hτ0 hτ1 (hlN l hl) ω hω J).add
        (integrable_finsetSum _ fun k _ =>
        (movingEnergy_mart_int e gr hg hτ0 hτ1 (hlN l hl) ω hω k).const_mul _)))
  · exact ((me_phi_int e (hGd m) hτ0 hτ1 hm ω hω 0).sub
      (me_phi_int e (hGd l) hτ0 hτ1 (hlN l hl) ω hω 0)).const_mul _
  · exact (integrable_finsetSum _ fun k _ => ((me_ebar_int e (hGd m) hτ0 hτ1 hncp hp hm ω hω k).add
      (integrable_finsetSum _ fun l hl =>
        me_ebar_int e (hGd l) hτ0 hτ1 hncp hp (hlN l hl) ω hω k)).const_mul _).const_mul _

omit [IsFiniteMeasure e.law] in
private theorem me_Qy_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {m l : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (hl : l ≤ m)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x) (k : ℕ) :
    IntegrableOn (fun y => moveQ e.N g (scatW (e.nodeS ω k)) m l y) (torusBox e.N) := by
  have hlN : (2 : ℝ) ^ l ≤ e.N := (pow_le_pow_right₀ (by norm_num) hl).trans hm
  have e1 : (fun y => moveQ e.N g (scatW (e.nodeS ω k)) m l y) =
      fun y => initial_nodePhi e (movingEnergy_dens e.N g m l) l k (y, ω) :=
    funext fun y => me_Q_eq e hg hτ0 hτ1 m hlN ω hω k y
  rw [e1]
  exact me_phi_int e (movingEnergy_dens_density hg m l) hτ0 hτ1 hlN ω hω k

omit [IsFiniteMeasure e.law] in
private theorem me_Zy_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {m l : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (hl : l ≤ m)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x) (k : ℕ) :
    IntegrableOn (fun y => moveZ e.N g (scatW (e.nodeS ω k)) m l y) (torusBox e.N) := by
  have hlN : (2 : ℝ) ^ l ≤ e.N := (pow_le_pow_right₀ (by norm_num) hl).trans hm
  have e1 : (fun y => moveZ e.N g (scatW (e.nodeS ω k)) m l y) =
      fun y => initial_nodeZ e (movingEnergy_dens e.N g m l) l k (y, ω) :=
    funext fun y => me_Z_eq e hg hτ0 hτ1 m hlN ω hω k y
  rw [e1]
  exact me_zbar_int e (movingEnergy_dens_density hg m l) hτ0 hτ1 hlN ω hω k

omit [IsFiniteMeasure e.law] in
private theorem me_Cen_bd {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    {S : Matrix (Site e.N) (Site e.N) ℂ} (hS : S ∈ unitaryGroup (Site e.N) ℂ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (Bs b : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveCen e.N Bs g S m b y ∧ moveCen e.N Bs g S m b y ≤ 256 * (e.N : ℝ) ^ 2 := by
  classical
  set sel := Finset.univ.filter fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE e.N S j
  have hm' : Measurable fun x => testZ (scatW S) sel m x := by
    have := (me_Zsel_meas (N := e.N) (X := Unit) (S := fun _ => S) (fun i k => measurable_const)
      Bs m b)
    exact this.comp (f := fun x : ℝ × ℝ => ((), x)) (measurable_const.prodMk measurable_id)
  have hc : ∀ s : Finset (Site e.N), Continuous fun x : ℝ × ℝ => ∑ i ∈ s,
      rowZ (scatW S) (sphereTest e.N (2 ^ m) x) i := fun s =>
    continuous_finsetSum _ fun i _ => (is_sd_rowCent_cont (scatW S) _ i).div_const _
  have hle : ∀ x, testZ (scatW S) sel m x ≤ testZ (scatW S) Finset.univ m x := fun x =>
    is_se_convPrev_mono e.N (hc sel) (hc Finset.univ)
      (fun z => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun i _ _ => (is_rowZ_nonneg_le (S := S) _ z i).1) m x
  have h0 : ∀ x, 0 ≤ testZ (scatW S) sel m x := fun x =>
    is_se_convPrev_nonneg e.N (fun z => Finset.sum_nonneg fun i _ =>
      (is_rowZ_nonneg_le (S := S) _ z i).1) m x
  exact is_gaverage_le e hg hm' h0 (fun x => (hle x).trans (is_Z_bound hS hm x).2) y

end PerSample

section PerSample2

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {ng : ℕ}
  (gr : GridNodes ng)

/-- The per-sample form of (45.23) [eq:FL14]: the pathwise inequality integrated over the box
against a weight `0 ≤ φ ≤ 1`, with (45.15) [eq:FL6] and (45.22) [eq:FL13] at each node and the
absorption of `Ξ` into the broad rows. -/
private theorem me_om {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {β ν Cd ca c₁ C₁ cs Bs : ℝ} (hβ : 0 < β) (hν0 : 0 ≤ ν)
    (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hcs : 2 * C₁ * Real.sqrt cs ≤ ν * ca / 2) {J : ℕ}
    {b : ℕ → ℝ} (hb : ∀ k < J, b (k + 1) - b k = ν * clockStep gr k)
    (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x)
    (hdr : ∀ l ≤ m, ∀ k < J, ∀ x : ℝ × ℝ,
      |clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state ω.1 A y)) l x)
          (clockRung ω.2 k) (clockY ω.2 k) 0 + 2 * testZ (scatW (e.nodeS ω k)) Finset.univ l x| ≤
        Cd * testE (scatW (e.nodeS ω k)) (initial_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k))
          l x)
    {φ : ℝ × ℝ → ℝ} (hφm : Measurable φ) (hφ : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hlow : ∀ k < J, ca * ∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y ≤
      (∫ y in torusBox e.N, φ y * moveDer e.N β g (scatW (e.nodeS ω k)) m (b k) y) +
        Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j)
    (hcen : ∀ k < J, ∫ y in torusBox e.N, φ y * ∑ l ∈ Finset.range (m + 1),
        moveW β m (b k) l * (moveZ e.N g (scatW (e.nodeS ω k)) m l y -
          moveZ e.N g (scatW (e.nodeS ω k)) m m y) ≤
      -(c₁ * ∫ y in torusBox e.N, φ y * moveCen e.N Bs g (e.nodeS ω k) m (b k) y) +
        C₁ * (∫ y in torusBox e.N, φ y * moveXiMass e.N β g (e.nodeS ω k) m (b k) y) +
        Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j) :
    (∫ y in torusBox e.N, φ y * moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (ν * ca / 2 * (∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y) +
            2 * c₁ * ∫ y in torusBox e.N, φ y * moveCen e.N Bs g (e.nodeS ω k) m (b k) y) ≤
      (∫ y in torusBox e.N, movingEnergy_rhs e gr g m J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
          (m * (256 * (e.N : ℝ) ^ 2)) b (y, ω)) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (2 * C₁ * (∫ y in torusBox e.N, φ y * moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
            (ν + 2) * (Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j)) := by
  classical
  have hfin := is_tm_box_finite e.N
  have hh : ∀ k, 0 ≤ clockStep gr k := is_tm_step_nonneg gr
  have hU : ∀ k, e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ := fun k =>
    is_tm_state_unit' e hω hτ0 hτ1.le _ _
  have hgn : ∀ z, 0 ≤ g z := hg.nonneg
  set W : ℕ → Site e.N → Site e.N → ℝ := fun k => scatW (e.nodeS ω k) with hW
  have iQ : ∀ l ≤ m, ∀ k, IntegrableOn (fun y => moveQ e.N g (W k) m l y) (torusBox e.N) :=
    fun l hl k => me_Qy_int e hg hτ0 hτ1 hm hl ω hω k
  have iZ : ∀ l ≤ m, ∀ k, IntegrableOn (fun y => moveZ e.N g (W k) m l y) (torusBox e.N) :=
    fun l hl k => me_Zy_int e hg hτ0 hτ1 hm hl ω hω k
  have iD : IntegrableOn (fun y => moveD e.N β g (W J) m (b J) y) (torusBox e.N) :=
    integrable_finsetSum _ fun l hl => ((iQ m le_rfl J).sub
      (iQ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) J)).const_mul _
  have iDer : ∀ k, IntegrableOn (fun y => moveDer e.N β g (W k) m (b k) y) (torusBox e.N) :=
    fun k => integrable_finsetSum _ fun l hl => ((iQ l (Finset.mem_Icc.1 hl).2 k).sub
      (iQ (l - 1) (by have := (Finset.mem_Icc.1 hl).2; omega) k)).const_mul _
  have iZc : ∀ k, IntegrableOn (fun y => ∑ l ∈ Finset.range (m + 1), moveW β m (b k) l *
      (moveZ e.N g (W k) m l y - moveZ e.N g (W k) m m y)) (torusBox e.N) :=
    fun k => integrable_finsetSum _ fun l hl => ((iZ l (Nat.lt_succ_iff.1
      (Finset.mem_range.1 hl)) k).sub (iZ m le_rfl k)).const_mul _
  have iR := me_R_int e gr hg hτ0 hτ1 hncp hp hm J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
    (m * (256 * (e.N : ℝ) ^ 2)) b ω hω
  have iEn : ∀ k, IntegrableOn (fun y => φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y)
      (torusBox e.N) := fun k => me_wint e hφm hφ (me_En_int hg β _ m _)
  have iBr : ∀ k, IntegrableOn (fun y => φ y * moveBroad e.N β g (e.nodeS ω k) m (b k) cs y)
      (torusBox e.N) := fun k => me_wint e hφm hφ (me_Br_int hg β _ m _ cs)
  have iXi : ∀ k, IntegrableOn (fun y => φ y * moveXiMass e.N β g (e.nodeS ω k) m (b k) y)
      (torusBox e.N) := fun k => me_wint e hφm hφ (me_Xi_int hg β _ m _)
  -- the box integral of the pathwise inequality
  have hP : ∫ y in torusBox e.N, (φ y * moveD e.N β g (W J) m (b J) y +
        ν * ∑ k ∈ Finset.range J, clockStep gr k * (φ y * moveDer e.N β g (W k) m (b k) y)) ≤
      ∫ y in torusBox e.N, (movingEnergy_rhs e gr g m J β ν Cd (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))
          (m * (256 * (e.N : ℝ) ^ 2)) b (y, ω) +
        2 * ∑ k ∈ Finset.range J, clockStep gr k * (φ y * ∑ l ∈ Finset.range (m + 1),
          moveW β m (b k) l * (moveZ e.N g (W k) m l y - moveZ e.N g (W k) m m y))) :=
    setIntegral_mono ((me_wint e hφm hφ iD).add ((integrable_finsetSum _ fun k _ =>
        (me_wint e hφm hφ (iDer k)).const_mul _).const_mul _))
      (iR.add ((integrable_finsetSum _ fun k _ =>
        (me_wint e hφm hφ (iZc k)).const_mul _).const_mul _))
      fun y => me_pt e gr hg hτ0 hτ1 hncp hp hm hβ hν0 hCd hb ω hω hdr y (hφ y).1 (hφ y).2
  rw [integral_add (me_wint e hφm hφ iD) ((integrable_finsetSum _ fun k _ =>
        (me_wint e hφm hφ (iDer k)).const_mul _).const_mul _),
      integral_add iR ((integrable_finsetSum _ fun k _ =>
        (me_wint e hφm hφ (iZc k)).const_mul _).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ => (me_wint e hφm hφ (iDer k)).const_mul _,
      integral_finsetSum _ fun k _ => (me_wint e hφm hφ (iZc k)).const_mul _] at hP
  simp only [integral_const_mul] at hP
  -- per node
  have hk : ∀ k ∈ Finset.range J, clockStep gr k *
        (ν * ca / 2 * (∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y) +
          2 * c₁ * ∫ y in torusBox e.N, φ y * moveCen e.N Bs g (e.nodeS ω k) m (b k) y) ≤
      ν * (clockStep gr k * ∫ y in torusBox e.N, φ y * moveDer e.N β g (W k) m (b k) y) -
        2 * (clockStep gr k * ∫ y in torusBox e.N, φ y * ∑ l ∈ Finset.range (m + 1),
          moveW β m (b k) l * (moveZ e.N g (W k) m l y - moveZ e.N g (W k) m m y)) +
        clockStep gr k *
          (2 * C₁ * (∫ y in torusBox e.N, φ y * moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
            (ν + 2) * (Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j)) := by
    intro k hk
    have hkJ := Finset.mem_range.1 hk
    have h1 := hlow k hkJ
    have h2 := hcen k hkJ
    have h3 : ∫ y in torusBox e.N, φ y * moveXiMass e.N β g (e.nodeS ω k) m (b k) y ≤
        (∫ y in torusBox e.N, φ y * moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
          Real.sqrt cs * ∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y := by
      rw [← integral_const_mul, ← integral_add (iBr k) ((iEn k).const_mul _)]
      refine setIntegral_mono (iXi k) ((iBr k).add ((iEn k).const_mul _)) fun y => ?_
      have := movingEnergy_broad hβ.le hgn (e.nodeS ω k) m (b k) cs y
      have h0 := (hφ y).1
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    have hE0 : 0 ≤ ∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y :=
      setIntegral_nonneg (is_tm_box_meas _) fun y _ =>
        mul_nonneg (hφ y).1 ((me_Br_bd hβ.le hgn (e.nodeS ω k) m (b k) cs y).1.trans
          (me_Br_bd hβ.le hgn (e.nodeS ω k) m (b k) cs y).2)
    have hhk := hh k
    have hsq := Real.sqrt_nonneg cs
    have a1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hν0 hhk)
    have a2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hhk)
    have a3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      hC₁) hhk)
    have a4 := mul_nonneg (mul_nonneg hhk hE0) (sub_nonneg.2 hcs)
    simp only [hW]
    nlinarith
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [hW] at hP hsum ⊢
  linarith

end PerSample2

/-! ### The grid inequality -/

section Grid

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {ng : ℕ}
  (gr : GridNodes ng)

private theorem me_fub {F : (ℝ × ℝ) × e.GridΩ ng → ℝ}
    (hF : Integrable F ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    Integrable (fun ω => ∫ y in torusBox e.N, F (y, ω)) (e.gridLaw hν gr) ∧
      ∫ ω, (∫ y in torusBox e.N, F (y, ω)) ∂(e.gridLaw hν gr) =
        ∫ p, F p ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) :=
  haveI := is_tm_box_finite e.N
  ⟨hF.integral_prod_right, (integral_prod_symm F hF).symm⟩

omit [IsFiniteMeasure e.law] in
private theorem me_cAvg_congr {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)} {F F' : ℝ × ℝ → e.GridΩ ng → ℝ}
    (h : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, F y ω = F' y ω) :
    e.cAvg hν gr 𝒜 F = e.cAvg hν gr 𝒜 F' := by
  unfold Experiment.cAvg
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  refine integral_congr_ae (h.mono fun ω hω => ?_)
  by_cases hA : ω ∈ 𝒜 y
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, hω y]
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA]

omit hν [IsFiniteMeasure e.law] in
private theorem me_rowEn_trans (S : Matrix (Site e.N) (Site e.N) ℂ) :
    ∑ j, rowEn (scatW S) (siteVec e.N) j = transEnergy S := by
  unfold rowEn transEnergy scatW
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [is_tm_siteVec_sq]

/-- The grid inequality: (45.23) [eq:FL14] in the integrated form (Σ) of §45.2.5 [step:FL5] at a
fixed number of copies, with the initial value, the angular terms and the compensated processes
kept in `movingEnergy_rhs`. The hypotheses `hdr`, `hlow`, `hcen` are (42.5), (45.15) [eq:FL6] and
(45.22) [eq:FL13] at the nodes. -/
theorem movingEnergy_grid {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {β ν Cd ca c₁ C₁ cs Bs : ℝ} (hβ : 0 < β) (hν0 : 0 ≤ ν)
    (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hcs : 2 * C₁ * Real.sqrt cs ≤ ν * ca / 2) {J : ℕ}
    {b : ℕ → ℝ} (hb : ∀ k < J, b (k + 1) - b k = ν * clockStep gr k)
    (hdr : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ l ≤ m, ∀ k < J, ∀ x : ℝ × ℝ,
      |clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state ω.1 A y)) l x)
          (clockRung ω.2 k) (clockY ω.2 k) 0 + 2 * testZ (scatW (e.nodeS ω k)) Finset.univ l x| ≤
        Cd * testE (scatW (e.nodeS ω k)) (initial_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k))
          l x)
    (hlow : ∀ k < J, ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ →
      Sᵀ = S → ∀ φ : ℝ × ℝ → ℝ, Measurable φ → (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
      ca * ∫ y in torusBox e.N, φ y * moveEnergy e.N β g S m (b k) y ≤
        (∫ y in torusBox e.N, φ y * moveDer e.N β g (scatW S) m (b k) y) +
          Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW S) (siteVec e.N) j)
    (hcen : ∀ k < J, ∀ S : Matrix (Site e.N) (Site e.N) ℂ, S ∈ unitaryGroup (Site e.N) ℂ →
      Sᵀ = S → ∀ φ : ℝ × ℝ → ℝ, Measurable φ → (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
      ∫ y in torusBox e.N, φ y * ∑ l ∈ Finset.range (m + 1),
          moveW β m (b k) l * (moveZ e.N g (scatW S) m l y - moveZ e.N g (scatW S) m m y) ≤
        -(c₁ * ∫ y in torusBox e.N, φ y * moveCen e.N Bs g S m (b k) y) +
          C₁ * (∫ y in torusBox e.N, φ y * moveXiMass e.N β g S m (b k) y) +
          Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW S) (siteVec e.N) j)
    {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (hS : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) :
    e.cAvg hν gr 𝒜 (fun y ω => moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (ν * ca / 2 * e.cAvg hν gr 𝒜 (fun y ω => moveEnergy e.N β g (e.nodeS ω k) m (b k) y) +
            2 * c₁ * e.cAvg hν gr 𝒜 (fun y ω => moveCen e.N Bs g (e.nodeS ω k) m (b k) y)) ≤
      ((e.N : ℝ) ^ 2)⁻¹ * (∫ p, movingEnergy_rhs e gr g m J β ν Cd
          (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) (m * (256 * (e.N : ℝ) ^ 2)) b p
          ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (2 * C₁ * e.cAvg hν gr 𝒜 (fun y ω => moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
            (ν + 2) * (Bs ^ (-20 : ℝ) * (((e.N : ℝ) ^ 2)⁻¹ *
              e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k)))) := by
  classical
  have hfin := is_tm_box_finite e.N
  have hVpos : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  set Λ : Measure ((ℝ × ℝ) × e.GridΩ ng) :=
    (volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr) with hΛ
  set S : Set ((ℝ × ℝ) × e.GridΩ ng) := {p | p.2 ∈ 𝒜 p.1} with hSdef
  set Gd : ℕ → ℝ × ℝ → ℝ := movingEnergy_dens e.N g m with hGd
  have hGdd : ∀ l, TorusDensity e.N C₀ L (Gd l) := fun l => movingEnergy_dens_density hg m l
  have hlN : ∀ l ≤ m, (2 : ℝ) ^ l ≤ e.N := fun l hl =>
    (pow_le_pow_right₀ (by norm_num) hl).trans hm
  have hh : ∀ k, 0 ≤ clockStep gr k := is_tm_step_nonneg gr
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, ω.1.2 x = 0 ∨ ω.1.2 x = markProb e.M :=
    is_ae_law e gr (is_law_marks e)
  have hgood' : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ ω.1.2 x :=
    hgood.mono fun ω hω => is_marks_nonneg e hω
  have hind : ∀ (X : (ℝ × ℝ) × e.GridΩ ng → ℝ) p, S.indicator 1 p * X p = S.indicator X p :=
    fun X p => by by_cases hp : p ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp]
  -- the integrands on the box × grid law
  set FD : (ℝ × ℝ) × e.GridΩ ng → ℝ := fun p => ∑ l ∈ Finset.range (m + 1),
    moveW β m (b J) l * (initial_nodePhi e (Gd m) m J p - initial_nodePhi e (Gd l) l J p)
    with hFD
  set FE : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun k p =>
    moveEnergy e.N β g (e.nodeS p.2 k) m (b k) p.1 with hFE
  set FC : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun k p =>
    moveCen e.N Bs g (e.nodeS p.2 k) m (b k) p.1 with hFC
  set FB : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun k p =>
    moveBroad e.N β g (e.nodeS p.2 k) m (b k) cs p.1 with hFB
  set FR : (ℝ × ℝ) × e.GridΩ ng → ℝ := movingEnergy_rhs e gr g m J β ν Cd
    (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) (m * (256 * (e.N : ℝ) ^ 2)) b with hFR
  set dk : ℕ → e.GridΩ ng → ℝ := fun k ω => ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j
    with hdk
  have hnS := fun k => me_nodeS_meas (ng := ng) e k
  have mFD : Measurable FD := Finset.measurable_sum _ fun l _ => measurable_const.mul
    ((is_nodePhi_meas e (hGdd m).meas m J).sub (is_nodePhi_meas e (hGdd l).meas l J))
  have mFE : ∀ k, Measurable (FE k) := fun k =>
    me_En_meas hg.meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) (hnS k) β m (b k)
  have mFC : ∀ k, Measurable (FC k) := fun k =>
    me_Cen_meas hg.meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) (hnS k) Bs m (b k)
  have mFB : ∀ k, Measurable (FB k) := fun k =>
    me_Br_meas hg.meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) (hnS k) β m (b k) cs
  have hUω : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k,
      e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ ∧ (e.nodeS ω k)ᵀ = e.nodeS ω k := fun ω hω k =>
    Experiment.state_unitary e hτ0.le hτ1.le hω _ _
  have bFD : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |FD (y, ω)| ≤ 256 * (e.N : ℝ) ^ 2 := by
    filter_upwards [hgood'] with ω hω y
    have hP : ∀ l ≤ m, 0 ≤ initial_nodePhi e (Gd l) l J (y, ω) ∧
        initial_nodePhi e (Gd l) l J (y, ω) ≤ 256 * (e.N : ℝ) ^ 2 := fun l hl =>
      is_Phi_bound e (hGdd l) hτ0 hτ1 hω (hlN l hl) _ _ y
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l ∈ Finset.range (m + 1), |moveW β m (b J) l *
          (initial_nodePhi e (Gd m) m J (y, ω) - initial_nodePhi e (Gd l) l J (y, ω))|
        ≤ ∑ l ∈ Finset.range (m + 1), moveW β m (b J) l * (256 * (e.N : ℝ) ^ 2) :=
          Finset.sum_le_sum fun l hl => by
            have h1 := hP m le_rfl
            have h2 := hP l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
            rw [abs_mul, abs_of_nonneg ((moveW_prob hβ m (b J)).1 l)]
            exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩)
              ((moveW_prob hβ m (b J)).1 l)
      _ = 256 * (e.N : ℝ) ^ 2 := by rw [← Finset.sum_mul, (moveW_prob hβ m (b J)).2, one_mul]
  set BE : ℕ → ℝ := fun k => ∑ j : Site e.N, C₀ / L ^ 2 * 4 *
    ∑ i : Site e.N, fsQ β (b k) ‖siteVec e.N j - siteVec e.N i‖ with hBE
  have bFE : ∀ k, ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |FE k (y, ω)| ≤ BE k := fun k => by
    filter_upwards [hgood'] with ω hω y
    have := me_En_bd hg hβ.le (hUω ω hω k).1 m (b k) y
    rw [abs_of_nonneg this.1]; exact this.2
  have bFB : ∀ k, ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |FB k (y, ω)| ≤ BE k := fun k => by
    filter_upwards [hgood'] with ω hω y
    have h1 := me_En_bd hg hβ.le (hUω ω hω k).1 m (b k) y
    have h2 := me_Br_bd hβ.le hg.nonneg (e.nodeS ω k) m (b k) cs y
    rw [abs_of_nonneg h2.1]; exact h2.2.trans h1.2
  have bFC : ∀ k, ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |FC k (y, ω)| ≤ 256 * (e.N : ℝ) ^ 2 :=
    fun k => by
      filter_upwards [hgood'] with ω hω y
      have := me_Cen_bd e hg (hUω ω hω k).1 hm Bs (b k) y
      rw [abs_of_nonneg this.1]; exact this.2
  have iD : Integrable (S.indicator FD) Λ := is_ind_integrable e gr hS mFD bFD
  have iE : ∀ k, Integrable (S.indicator (FE k)) Λ := fun k =>
    is_ind_integrable e gr hS (mFE k) (bFE k)
  have iC : ∀ k, Integrable (S.indicator (FC k)) Λ := fun k =>
    is_ind_integrable e gr hS (mFC k) (bFC k)
  have iB : ∀ k, Integrable (S.indicator (FB k)) Λ := fun k =>
    is_ind_integrable e gr hS (mFB k) (bFB k)
  -- the right side on the box × grid law
  have iM : ∀ l ≤ m, ∀ j, Integrable (fun p => |movingEnergy_mart e gr g m l j p|) Λ :=
    fun l hl j => is_integrable_Λ e gr (is_mart_meas' e gr (hGdd l).meas l j)
      (B := ∑ k ∈ Finset.range j, (2 * (256 * (e.N : ℝ) ^ 2) +
        clockStep gr k * (e.m * (2 * (256 * (e.N : ℝ) ^ 2))))) (hgood'.mono fun ω hω y => by
        rw [abs_abs]
        exact is_mart_bound e (hGdd l) hτ0 hτ1 hω (hlN l hl) gr j ω.2 y)
  have iP : ∀ l ≤ m, ∀ k, Integrable (initial_nodePhi e (Gd l) l k) Λ := fun l hl k =>
    is_integrable_Λ e gr (is_nodePhi_meas e (hGdd l).meas l k)
      (is_nodePhi_ae e gr (hGdd l) hτ0 hτ1 (hlN l hl) k)
  have iEb : ∀ l ≤ m, ∀ k, Integrable (initial_nodeE e (Gd l) l k) Λ := fun l hl k =>
    is_integrable_Λ e gr (is_nodeE_meas' e (hGdd l).meas l k)
      (is_nodeE_ae e gr (hGdd l) hτ0 hτ1 hncp hp (hlN l hl) k)
  have iR : Integrable FR Λ := by
    have hr : ∀ l ∈ Finset.range (m + 1), l ≤ m := fun l hl =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    refine (((integrable_finsetSum _ fun l hl => ((iP m le_rfl 0).sub
      (iP l (hr l hl) 0)).const_mul _).add ((integrable_finsetSum _ fun k _ =>
        ((iEb m le_rfl k).add (integrable_finsetSum _ fun l hl =>
          iEb l (hr l hl) k)).const_mul _).const_mul _)).add (integrable_const _)).add
      ((iM m le_rfl J).add (integrable_finsetSum _ fun l hl => (iM l (hr l hl) J).add
        (integrable_finsetSum _ fun k _ => (iM l (hr l hl) k).const_mul _)))
  have idk : ∀ k, Integrable (dk k) (e.gridLaw hν gr) ∧ ∫ ω, dk k ω ∂(e.gridLaw hν gr) =
      e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k) := fun k => by
    have e1 : dk k = fun ω => transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) :=
      funext fun ω => me_rowEn_trans e _
    rw [e1]
    exact is_node_mean e gr (fun A => is_sd_trans_meas e A) (is_D_bound e hτ0 hτ1) k
  -- the per-sample inequality
  set LΩ : e.GridΩ ng → ℝ := fun ω => (∫ y in torusBox e.N, S.indicator FD (y, ω)) +
    ∑ k ∈ Finset.range J, clockStep gr k * (ν * ca / 2 * (∫ y in torusBox e.N,
      S.indicator (FE k) (y, ω)) + 2 * c₁ * ∫ y in torusBox e.N, S.indicator (FC k) (y, ω))
    with hLΩ
  set RΩ : e.GridΩ ng → ℝ := fun ω => (∫ y in torusBox e.N, FR (y, ω)) +
    ∑ k ∈ Finset.range J, clockStep gr k * (2 * C₁ * (∫ y in torusBox e.N,
      S.indicator (FB k) (y, ω)) + (ν + 2) * (Bs ^ (-20 : ℝ) * dk k ω)) with hRΩ
  have hpt : ∀ᵐ ω ∂(e.gridLaw hν gr), LΩ ω ≤ RΩ ω := by
    filter_upwards [hgood', hdr] with ω hω hdrω
    set φ : ℝ × ℝ → ℝ := fun y => S.indicator 1 (y, ω) with hφdef
    have hφm : Measurable φ :=
      (measurable_one.indicator hS).comp (measurable_id.prodMk measurable_const)
    have hφ : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y => by
      simp only [hφdef, Set.indicator_apply]
      split_ifs <;> norm_num
    have key := me_om e gr hg hτ0 hτ1 hncp hp hm hβ hν0 hCd hC₁ hcs hb ω hω hdrω hφm hφ
      (fun k hk => hlow k hk _ (hUω ω hω k).1 (hUω ω hω k).2 φ hφm hφ)
      (fun k hk => hcen k hk _ (hUω ω hω k).1 (hUω ω hω k).2 φ hφm hφ)
    have eD : ∫ y in torusBox e.N, φ y * moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y =
        ∫ y in torusBox e.N, S.indicator FD (y, ω) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [← hind FD (y, ω)]
      change φ y * _ = φ y * _
      congr 1
      simp only [hFD]
      unfold moveD
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [me_Q_eq e hg hτ0 hτ1 m hm ω hω J y,
        me_Q_eq e hg hτ0 hτ1 m (hlN l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) ω hω J y]
    have eX : ∀ X : (ℝ × ℝ) × e.GridΩ ng → ℝ, ∫ y in torusBox e.N, φ y * X (y, ω) =
        ∫ y in torusBox e.N, S.indicator X (y, ω) := fun X =>
      integral_congr_ae (ae_of_all _ fun y => hind X (y, ω))
    have hL : LΩ ω = (∫ y in torusBox e.N, φ y * moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (ν * ca / 2 * (∫ y in torusBox e.N, φ y * moveEnergy e.N β g (e.nodeS ω k) m (b k) y) +
            2 * c₁ * ∫ y in torusBox e.N, φ y * moveCen e.N Bs g (e.nodeS ω k) m (b k) y) := by
      rw [eD]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [eX (FE k), eX (FC k)])
    have hR : RΩ ω = (∫ y in torusBox e.N, movingEnergy_rhs e gr g m J β ν Cd
          (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) (m * (256 * (e.N : ℝ) ^ 2)) b (y, ω)) +
        ∑ k ∈ Finset.range J, clockStep gr k *
          (2 * C₁ * (∫ y in torusBox e.N, φ y * moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) +
            (ν + 2) * (Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) j)) :=
      congrArg _ (Finset.sum_congr rfl fun k _ => by rw [eX (FB k)])
    rw [hL, hR]
    exact key
  -- integration over the grid law
  have fD := me_fub e gr iD
  have fE := fun k => me_fub e gr (iE k)
  have fC := fun k => me_fub e gr (iC k)
  have fB := fun k => me_fub e gr (iB k)
  have fR := me_fub e gr iR
  have iLk : ∀ k, Integrable (fun ω => clockStep gr k * (ν * ca / 2 * (∫ y in torusBox e.N,
      S.indicator (FE k) (y, ω)) + 2 * c₁ * ∫ y in torusBox e.N, S.indicator (FC k) (y, ω)))
      (e.gridLaw hν gr) := fun k =>
    (((fE k).1.const_mul _).add ((fC k).1.const_mul _)).const_mul _
  have iRk : ∀ k, Integrable (fun ω => clockStep gr k * (2 * C₁ * (∫ y in torusBox e.N,
      S.indicator (FB k) (y, ω)) + (ν + 2) * (Bs ^ (-20 : ℝ) * dk k ω))) (e.gridLaw hν gr) :=
    fun k => (((fB k).1.const_mul _).add (((idk k).1.const_mul _).const_mul _)).const_mul _
  have hmono := integral_mono_ae (fD.1.add (integrable_finsetSum _ fun k _ => iLk k))
    (fR.1.add (integrable_finsetSum _ fun k _ => iRk k)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add fD.1 (integrable_finsetSum _ fun k _ => iLk k),
    integral_add fR.1 (integrable_finsetSum _ fun k _ => iRk k),
    integral_finsetSum _ fun k _ => iLk k, integral_finsetSum _ fun k _ => iRk k, fD.2, fR.2]
    at hmono
  have eL : ∀ k, ∫ ω, clockStep gr k * (ν * ca / 2 * (∫ y in torusBox e.N,
      S.indicator (FE k) (y, ω)) + 2 * c₁ * ∫ y in torusBox e.N, S.indicator (FC k) (y, ω))
        ∂(e.gridLaw hν gr) =
      clockStep gr k * (ν * ca / 2 * ∫ p, S.indicator (FE k) p ∂Λ +
        2 * c₁ * ∫ p, S.indicator (FC k) p ∂Λ) := fun k => by
    rw [integral_const_mul, integral_add ((fE k).1.const_mul _) ((fC k).1.const_mul _),
      integral_const_mul, integral_const_mul, (fE k).2, (fC k).2]
  have eR : ∀ k, ∫ ω, clockStep gr k * (2 * C₁ * (∫ y in torusBox e.N,
      S.indicator (FB k) (y, ω)) + (ν + 2) * (Bs ^ (-20 : ℝ) * dk k ω)) ∂(e.gridLaw hν gr) =
      clockStep gr k * (2 * C₁ * ∫ p, S.indicator (FB k) p ∂Λ + (ν + 2) * (Bs ^ (-20 : ℝ) *
        e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k))) := fun k => by
    rw [integral_const_mul, integral_add ((fB k).1.const_mul _)
      (((idk k).1.const_mul _).const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, (fB k).2, (idk k).2]
  simp only [eL, eR] at hmono
  -- the averages
  have aD : e.cAvg hν gr 𝒜 (fun y ω => moveD e.N β g (scatW (e.nodeS ω J)) m (b J) y) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator FD p ∂Λ := by
    rw [me_cAvg_congr e gr (F' := fun y ω => FD (y, ω)) (hgood'.mono fun ω hω y => by
      unfold moveD
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [me_Q_eq e hg hτ0 hτ1 m hm ω hω J y,
        me_Q_eq e hg hτ0 hτ1 m (hlN l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) ω hω J y])]
    exact is_cAvg_eq e gr hS (F := fun y ω => FD (y, ω)) mFD bFD
  have aE : ∀ k, e.cAvg hν gr 𝒜 (fun y ω => moveEnergy e.N β g (e.nodeS ω k) m (b k) y) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FE k) p ∂Λ := fun k =>
    is_cAvg_eq e gr hS (F := fun y ω => FE k (y, ω)) (mFE k) (bFE k)
  have aC : ∀ k, e.cAvg hν gr 𝒜 (fun y ω => moveCen e.N Bs g (e.nodeS ω k) m (b k) y) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FC k) p ∂Λ := fun k =>
    is_cAvg_eq e gr hS (F := fun y ω => FC k (y, ω)) (mFC k) (bFC k)
  have aB : ∀ k, e.cAvg hν gr 𝒜 (fun y ω => moveBroad e.N β g (e.nodeS ω k) m (b k) cs y) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FB k) p ∂Λ := fun k =>
    is_cAvg_eq e gr hS (F := fun y ω => FB k (y, ω)) (mFB k) (bFB k)
  rw [aD]
  simp only [aE, aC, aB]
  have hVi : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  have h2 := mul_le_mul_of_nonneg_left hmono hVi
  have eL' : ((e.N : ℝ) ^ 2)⁻¹ * (∫ p, S.indicator FD p ∂Λ + ∑ k ∈ Finset.range J,
      clockStep gr k * (ν * ca / 2 * ∫ p, S.indicator (FE k) p ∂Λ +
        2 * c₁ * ∫ p, S.indicator (FC k) p ∂Λ)) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator FD p ∂Λ + ∑ k ∈ Finset.range J, clockStep gr k *
        (ν * ca / 2 * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FE k) p ∂Λ) +
          2 * c₁ * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FC k) p ∂Λ)) := by
    rw [mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  have eR' : ((e.N : ℝ) ^ 2)⁻¹ * (∫ p, FR p ∂Λ + ∑ k ∈ Finset.range J,
      clockStep gr k * (2 * C₁ * ∫ p, S.indicator (FB k) p ∂Λ + (ν + 2) * (Bs ^ (-20 : ℝ) *
        e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k)))) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, FR p ∂Λ + ∑ k ∈ Finset.range J, clockStep gr k *
        (2 * C₁ * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator (FB k) p ∂Λ) +
          (ν + 2) * (Bs ^ (-20 : ℝ) * (((e.N : ℝ) ^ 2)⁻¹ *
            e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr k)))) := by
    rw [mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  rw [eL', eR'] at h2
  exact h2

end Grid

end Anderson2D.Variation
