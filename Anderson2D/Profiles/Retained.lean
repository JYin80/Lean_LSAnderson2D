module

public import Anderson2D.Profiles.GridBridge
public import Anderson2D.Profiles.LinkWeights
public import Anderson2D.Profiles.Sphere
public import Anderson2D.Profiles.SphereEnds
public import Anderson2D.Profiles.SphereDrift
public import Anderson2D.Profiles.InitialSelected
public import Anderson2D.Profiles.LocalAperture
public import Anderson2D.Variation.LogWeights
public import Anderson2D.Variation.Incident
public import Anderson2D.Sampling.Fourth
public import Anderson2D.Clock.Martingale
public import Anderson2D.Profiles.JumpVariance

/-!
# The retained quantities and the stage interface of §45

The retained quantities of (45.3) and (45.4) as node quantities of the grid process of the
experiment, the stage observables and families, the stage predicates of §45 and the inputs of
§45.1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Auxiliary facts on chord data and the kernels `P_n` -/

section Aux

/-- `(cos a − cos b)² + (sin a − sin b)² = (cos (a − b) − 1)² + sin² (a − b)`. -/
private theorem rt_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

/-- `‖X_x − X_y‖² = ‖X_{x−y} − X_0‖²`. -/
private theorem rt_chordVec_sub_sq (N : ℕ) (x y : ℝ × ℝ) :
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
  have e1 := rt_chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := rt_chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

/-- `X_x` is `N`-periodic in the first coordinate. -/
private theorem rt_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `X_x` is `N`-periodic in the second coordinate. -/
private theorem rt_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `x ↦ X_x` is continuous. -/
private theorem rt_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

/-- The fundamental domain is measurable. -/
private theorem rt_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- The restriction of the volume to the fundamental domain is finite. -/
private theorem rt_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- The fundamental domain has area `N²`. -/
private theorem rt_volume_box (N : ℕ) : volume.real (torusBox N) = (N : ℝ) ^ 2 := by
  rw [torusBox, Measure.volume_eq_prod, Measure.real, Measure.prod_prod, Real.volume_Ico]
  simp only [sub_zero]
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `λ_R` is jointly continuous for `R > 0`. -/
private theorem rt_lam_cont {N : ℕ} {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := rt_continuous_chordVec N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

/-- `λ_R` is symmetric. -/
private theorem rt_lam_symm {N : ℕ} (R : ℝ) (x y : ℝ × ℝ) :
    sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

/-- `0 ≤ λ_R ≤ c_R² · 4/R²`. -/
private theorem rt_lam_bound {N : ℕ} {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x, y) = 1` on the fundamental domain. -/
private theorem rt_lam_int2 {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [rt_lam_symm R x]
  exact sphereLam_integral N hR x

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem rt_kerP (N : ℕ) [NeZero N] (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := rt_box_finite N
  induction n with
  | zero =>
    refine ⟨(rt_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := rt_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using rt_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((rt_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (rt_box_meas N) fun y _ =>
          mul_nonneg (rt_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((rt_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (rt_lam_bound hR x y).1]
              exact (rt_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (rt_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (rt_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((rt_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rt_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (rt_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (rt_lam_bound hR x y).1 (rt_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, rt_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((rt_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rt_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (rt_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (rt_lam_bound hR x r.2).1 (rt_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact rt_lam_int2 hR x

end Aux

/-- The displacement density `g_n(z) = λ_R(z)` of (45.4). -/
def stageG (N : ℕ) (R : ℝ) (z : ℝ × ℝ) : ℝ := sphereLam N R z 0

namespace Experiment

variable (e : Experiment)

/-- `F_l^*` of §43.1.1 at the state `S`: the sphere variation `Z_l` over the rows with
`e_i ≥ 𝓑^{−100} R_l²`, `R_l = 2^l` ((45.3)). -/
def retainF (Bs : ℝ) (l : ℕ) (S : Matrix (Site e.N) (Site e.N) ℂ) (x : ℝ × ℝ) : ℝ :=
  testZ (scatW S) (Finset.univ.filter fun i => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ l) ^ 2 ≤ e.physE S i)
    l x

/-- `J_l^*(s_j) = ∫_0^{s_j} F_l^*` of (45.3) on the grid prefix `[0, s_j]`. -/
def retainJ {ng : ℕ} (gr : GridNodes ng) (Bs : ℝ) (l : ℕ) (ω : e.GridΩ ng) (j : ℕ)
    (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range j, clockStep gr k * e.retainF Bs l (e.nodeS ω k) x

/-- `A_n(s_j, y) = (g_n * J_n^*(s_j))(y)` of (45.4), `g_n = λ_{𝓑^{G₀} R_n}`. -/
def retainA {ng : ℕ} (gr : GridNodes ng) (Bs G₀ : ℝ) (n : ℕ) (ω : e.GridΩ ng) (j : ℕ)
    (y : ℝ × ℝ) : ℝ :=
  ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) * e.retainJ gr Bs n ω j x

/-- `⟨(A_n(s_j) − H)_+⟩` of §45.1. -/
def retainExcess (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng) (Bs G₀ : ℝ)
    (n j : ℕ) (H : ℝ) : ℝ :=
  e.cAvg hν gr (fun _ => Set.univ) fun y ω => max 0 (e.retainA gr Bs G₀ n ω j y - H)

/-- `⟨A_n(s_j)⟩` of §45.1. -/
def retainMean (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng) (Bs G₀ : ℝ)
    (n j : ℕ) : ℝ :=
  e.cAvg hν gr (fun _ => Set.univ) fun y ω => e.retainA gr Bs G₀ n ω j y

end Experiment

open Classical in
/-- The last node at or before the time `s`. -/
def gridIdx {ng : ℕ} (gr : GridNodes ng) (s : ℝ) : ℕ :=
  Nat.findGreatest (fun j => clockTime gr j ≤ s) ng

/-- A grid of mesh at most `h₀` ending at `T` that contains every time `16i ≤ T`, hence every
stage time `min(T, 16(k − a))` of (45.11). -/
def StageGrid {ng : ℕ} (gr : GridNodes ng) (h₀ T : ℝ) : Prop :=
  GridFits gr h₀ T ∧ ∀ i : ℕ, 16 * (i : ℝ) ≤ T → ∃ j ≤ ng, clockTime gr j = 16 * i

/-- The observables of the experiment of Proposition 27 at one input, one copy
count and one grid: `f̄`, the box excess at time zero, `⟨(A_k(s) − H)_+⟩` and `⟨A_k(s)⟩`. -/
structure StageObs where
  /-- `f̄(s)`. -/
  fbar : ℝ → ℝ
  /-- The box excess at threshold `C` and side `l` at time zero. -/
  box : ℝ → ℕ → ℝ
  /-- `⟨(A_k(s) − H)_+⟩`. -/
  excess : ℕ → ℝ → ℝ → ℝ
  /-- `⟨A_k(s)⟩`. -/
  meanA : ℕ → ℝ → ℝ

/-- The stage observables as a function of `M`, `C_T`, `C_N`, the input, the copy count and
the grid. -/
abbrev StageFamily (In : ℝ → ℝ → Type*) :=
  (M CT CN : ℝ) → In M CN → ℕ → (ng : ℕ) → GridNodes ng → StageObs

open Classical in
/-- The observables of the experiment `e` on the grid `gr`, with `𝓑 = boxScale K` and the
smoothing exponent `G₀`; the excess and the mean are read at the last node before `s`. -/
def toStageObs (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (K G₀ : ℝ) : StageObs where
  fbar := e.energy
  box C l := ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N,
    ∫ w, max (boxAvg e.N l (siteEnergy (e.initial w)) z - C) 0 ∂e.law
  excess k s H := if hν : IsProbabilityMeasure e.shift then
    e.retainExcess hν gr (boxScale K) G₀ k (gridIdx gr s) H else 0
  meanA k s := if hν : IsProbabilityMeasure e.shift then
    e.retainMean hν gr (boxScale K) G₀ k (gridIdx gr s) else 0

/-- The stage family of a family of experiments `Xof` with energy scale `Kof`. -/
def realStage {In : ℝ → ℝ → Type*} (Xof : (M CT CN : ℝ) → In M CN → Experiment)
    (Kof : (M CN : ℝ) → In M CN → ℝ) (G₀ : ℝ) : StageFamily In :=
  fun M CT CN x ncp _ gr => toStageObs ((Xof M CT CN x).withNcp ncp) gr (Kof M CN x) G₀

/-- (36.2) at the input, `A₀ = 201`, `Λ = log M`, `l₀ = ⌈e^K⌉`. -/
def realBudget {In : ℝ → ℝ → Type*} (Xof : (M CT CN : ℝ) → In M CN → Experiment)
    (Kof : (M CN : ℝ) → In M CN → ℝ) (Cin Cbox : ℝ) (M CT CN : ℝ) (x : In M CN) : Prop :=
  BudgetHyp (Xof M CT CN x).law (Xof M CT CN x).initial Cin Cbox (Kof M CN x) 201 (Real.log M)
    ⌈Real.exp (Kof M CN x)⌉₊

/-- `λ_R(y − x) = g(y − x)`: the sphere kernel is a displacement density. -/
theorem sphereLam_eq_stageG (N : ℕ) (R : ℝ) (y x : ℝ × ℝ) :
    sphereLam N R y x = stageG N R (y - x) := by
  unfold stageG sphereLam lamRaw
  rw [rt_chordVec_sub_sq N y x]

/-- `g_n` is a torus density with `‖g_n‖_∞ ≤ 64 R⁻²` for `0 < R ≤ N` ((42.1)). -/
theorem stageG_density (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) :
    TorusDensity N 64 R (stageG N R) := by
  have hpos : ∀ z, 0 < stageG N R z := fun z => sphereLam_pos N hR z 0
  refine ⟨?_, fun z => (hpos z).le, fun z => ?_, fun z => ?_, ?_⟩
  · unfold stageG sphereLam lamRaw
    have := rt_continuous_chordVec N
    refine measurable_const.mul (Continuous.measurable (continuous_const.div ?_ fun x => ?_))
    · fun_prop
    · have : 0 < 1 + ‖chordVec N x - chordVec N 0‖ ^ 2 / R ^ 2 := by positivity
      positivity
  · have hc := sphere_c_sq_le N hR hRN
    unfold stageG sphereLam lamRaw
    have h1 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N z - chordVec N 0‖ ^ 2 / R ^ 2) ^ 2 :=
      le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    have h2 : 4 / (R ^ 2 * (1 + ‖chordVec N z - chordVec N 0‖ ^ 2 / R ^ 2) ^ 2) ≤ 4 / R ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
    calc sphereC N R ^ 2 * (4 / (R ^ 2 * (1 + ‖chordVec N z - chordVec N 0‖ ^ 2 / R ^ 2) ^ 2))
        ≤ 16 * (4 / R ^ 2) := mul_le_mul hc h2 (by positivity) (by norm_num)
      _ = 64 / R ^ 2 := by ring
  · obtain ⟨a, b⟩ := z
    refine ⟨?_, ?_⟩
    · have : (a, b) + ((N : ℝ), (0 : ℝ)) = (a + (N : ℝ), b) := by simp
      simp only [stageG, sphereLam, lamRaw, this, rt_chordVec_add_fst]
    · have : (a, b) + ((0 : ℝ), (N : ℝ)) = (a, b + (N : ℝ)) := by simp
      simp only [stageG, sphereLam, lamRaw, this, rt_chordVec_add_snd]
  · exact sphereLam_integral N hR 0

/-! ### Auxiliary facts on the sphere tests and the rows -/

section Rows

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `‖Σ_k W_{ik}(X_k − X_i)‖² ≤ α_i d_i`. -/
private theorem rt_cent_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
    ‖rowCent W X i‖ ^ 2 ≤ wAlpha W i * rowEn W X i := by
  unfold rowCent wAlpha rowEn
  have h1 : ‖∑ k, W i k • (X k - X i)‖ ≤ ∑ k, W i k * ‖X i - X k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW i k), norm_sub_rev]
  have h2 : (∑ k, W i k * ‖X i - X k‖) ^ 2 ≤
      (∑ k, Real.sqrt (W i k) ^ 2) * ∑ k, (Real.sqrt (W i k) * ‖X i - X k‖) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (W i k))
      (fun k => Real.sqrt (W i k) * ‖X i - X k‖)
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hW i k)]
  have h3 : ∀ k, Real.sqrt (W i k) ^ 2 = W i k := fun k => Real.sq_sqrt (hW i k)
  simp only [h3, mul_pow] at h2
  calc ‖∑ k, W i k • (X k - X i)‖ ^ 2 ≤ (∑ k, W i k * ‖X i - X k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

omit [InnerProductSpace ℝ F] in
/-- `d_i ≥ 0` for nonnegative weights. -/
private theorem rt_rowEn_nonneg {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
    0 ≤ rowEn W X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

omit [InnerProductSpace ℝ F] in
/-- `d_i ≤ B α_i` when all squared distances are at most `B`. -/
private theorem rt_rowEn_le_alpha {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) {X : ι → F} {B : ℝ}
    (hX : ∀ j k, ‖X j - X k‖ ^ 2 ≤ B) (i : ι) : rowEn W X i ≤ B * wAlpha W i := by
  unfold rowEn wAlpha
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hX i k) (hW i k)

end Rows

section Sphere

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `x ↦ f_{R,x}(i)` is continuous. -/
private theorem rt_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := rt_continuous_chordVec N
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

/-- Two sphere tests at one centre are at squared distance at most `64` for `R ≤ N`. -/
private theorem rt_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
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

/-- `0 ≤ Z_i ≤ d_i` for the sphere test at nonnegative weights. -/
private theorem rt_rowZ_le {S : Matrix (Site N) (Site N) ℂ} (R : ℝ) (y : ℝ × ℝ) (i : Site N) :
    0 ≤ rowZ (scatW S) (sphereTest N R y) i ∧
      rowZ (scatW S) (sphereTest N R y) i ≤ rowEn (scatW S) (sphereTest N R y) i := by
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hα : 0 ≤ wAlpha (scatW S) i := Finset.sum_nonneg fun k _ => hW i k
  have hE := rt_rowEn_nonneg hW (sphereTest N R y) i
  unfold rowZ
  refine ⟨div_nonneg (sq_nonneg _) hα, ?_⟩
  rcases hα.eq_or_lt with h | h
  · rw [← h, div_zero]; exact hE
  · rw [div_le_iff₀ h]
    have := rt_cent_le hW (sphereTest N R y) i
    linarith

/-- `d_i ≤ 64 α_i` for the sphere test at `0 < R ≤ N`. -/
private theorem rt_rowEn_le {S : Matrix (Site N) (Site N) ℂ} {R : ℝ} (hR : 0 < R) (hRN : R ≤ N)
    (y : ℝ × ℝ) (i : Site N) : rowEn (scatW S) (sphereTest N R y) i ≤ 64 * scatAlpha S i :=
  rt_rowEn_le_alpha (fun _ _ => sq_nonneg _) (fun j k => rt_sphere_dist hR hRN y j k) i

end Sphere

section Scatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each row of a unitary matrix has `Σ_j |S_{ij}|² = 1`. -/
private theorem rt_unitary_row {S : Matrix ι ι ℂ} (hS : S ∈ Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- `α_i ≤ 4` for a unitary matrix. -/
private theorem rt_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ Matrix.unitaryGroup ι ℂ) (x : ι) :
    scatAlpha S x ≤ 4 := by
  unfold scatAlpha scatW
  have h1 : ∀ j, ‖(S - 1) x j‖ ^ 2 ≤ 2 * ‖S x j‖ ^ 2 + 2 * ‖(1 : Matrix ι ι ℂ) x j‖ ^ 2 :=
    fun j => by
      rw [Matrix.sub_apply]
      have := norm_sub_le (S x j) ((1 : Matrix ι ι ℂ) x j)
      nlinarith [norm_nonneg (S x j), norm_nonneg ((1 : Matrix ι ι ℂ) x j),
        norm_nonneg (S x j - (1 : Matrix ι ι ℂ) x j),
        sq_nonneg (‖S x j‖ - ‖(1 : Matrix ι ι ℂ) x j‖)]
  have h2 : ∑ j, ‖(1 : Matrix ι ι ℂ) x j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  calc ∑ j, ‖(S - 1) x j‖ ^ 2
      ≤ ∑ j, (2 * ‖S x j‖ ^ 2 + 2 * ‖(1 : Matrix ι ι ℂ) x j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = 2 * 1 + 2 * 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, rt_unitary_row hS x, h2]
    _ = 4 := by norm_num

end Scatter

section Conv

variable {N : ℕ} [NeZero N]

/-- `Σ_x α_x ≤ 4N²` for a unitary matrix on the torus of side `N`. -/
private theorem rt_alphaSum_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) : ∑ x, scatAlpha S x ≤ 4 * (N : ℝ) ^ 2 := by
  calc ∑ x, scatAlpha S x ≤ ∑ _x : Site N, (4 : ℝ) :=
        Finset.sum_le_sum fun x _ => rt_alpha_le hS x
    _ = 4 * (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

/-- Convolution with `P_{n−1}` preserves nonnegativity. -/
private theorem rt_convPrev_nonneg {u : ℝ × ℝ → ℝ} (hu : ∀ y, 0 ≤ u y) (n : ℕ) (x : ℝ × ℝ) :
    0 ≤ convPrev N n u x := by
  cases n with
  | zero => exact hu x
  | succ k =>
    exact setIntegral_nonneg (rt_box_meas N) fun y _ =>
      mul_nonneg ((rt_kerP N k).2.1 x y).1 (hu y)

/-- Convolution with `P_{n−1}` preserves a pointwise upper bound. -/
private theorem rt_convPrev_le {u : ℝ × ℝ → ℝ} {B : ℝ} (hu : ∀ y, 0 ≤ u y) (hB : ∀ y, u y ≤ B)
    (n : ℕ) (x : ℝ × ℝ) : convPrev N n u x ≤ B := by
  cases n with
  | zero => exact hB x
  | succ k =>
    obtain ⟨-, hb, hint⟩ := rt_kerP N k
    have := rt_box_finite N
    have hi1 : Integrable (fun y => kerP N k x y) (volume.restrict (torusBox N)) :=
      Integrable.of_integral_ne_zero (by rw [hint x]; exact one_ne_zero)
    calc convPrev N (k + 1) u x = ∫ y in torusBox N, kerP N k x y * u y := rfl
      _ ≤ ∫ y in torusBox N, kerP N k x y * B :=
          integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hb x y).1 (hu y))
            (hi1.mul_const B) (ae_of_all _ fun y => mul_le_mul_of_nonneg_left (hB y) (hb x y).1)
      _ = B := by rw [integral_mul_const, hint x, one_mul]

/-- `0 ≤ Z_n ≤ 256 N²` for the sphere variation of a unitary matrix over any row set. -/
private theorem rt_testZ_bounds {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (sel : Finset (Site N)) (x : ℝ × ℝ) :
    0 ≤ testZ (scatW S) sel n x ∧ testZ (scatW S) sel n x ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hu0 : ∀ y, 0 ≤ ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i := fun y =>
    Finset.sum_nonneg fun i _ => (rt_rowZ_le (S := S) _ y i).1
  refine ⟨rt_convPrev_nonneg hu0 n x, ?_⟩
  have hb : ∀ y, ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 :=
    fun y => by
      calc ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i
          ≤ ∑ i, rowZ (scatW S) (sphereTest N (2 ^ n) y) i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ => (rt_rowZ_le (S := S) _ y i).1
        _ ≤ ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
            Finset.sum_le_sum fun i _ => (rt_rowZ_le (S := S) _ y i).2
        _ ≤ ∑ i, 64 * scatAlpha S i := Finset.sum_le_sum fun i _ => rt_rowEn_le hR hn y i
        _ = 64 * ∑ i, scatAlpha S i := by rw [Finset.mul_sum]
        _ ≤ 64 * (4 * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (rt_alphaSum_le hS) (by norm_num)
        _ = 256 * (N : ℝ) ^ 2 := by ring
  exact rt_convPrev_le hu0 hb n x

/-- `0 ≤ Z_n` for the sphere variation over any row set, with no condition on the matrix. -/
private theorem rt_testZ_nonneg (S : Matrix (Site N) (Site N) ℂ) (n : ℕ)
    (sel : Finset (Site N)) (x : ℝ × ℝ) : 0 ≤ testZ (scatW S) sel n x :=
  rt_convPrev_nonneg (fun y => Finset.sum_nonneg fun i _ => (rt_rowZ_le (S := S) _ y i).1) n x

end Conv

/-! ### Auxiliary facts on the grid sample and the retained quantities -/

section ClockAux

variable {m n : ℕ}

/-- The seed of node `k` is measurable for the past of every node `j ≥ k`. -/
private theorem rt_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of copy `a` on step `i` is measurable for the past of every node `j > i`. -/
private theorem rt_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (rt_seed_meas (Nat.succ_le_of_lt h)))

/-- Membership of copy `a` in the rung set at node `i` is an event of the past of every node
`j ≥ i`. -/
private theorem rt_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    rt_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift of copy `a` at node `j` is the sum over the earlier steps of the shift drawn at its
closure. -/
private theorem rt_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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

/-- The shifts of the rung copies at node `j` are measurable for the past of node `j`. -/
private theorem rt_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => rt_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (rt_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (rt_coin_meas hij a (measurableSet_singleton true)).inter
    (rt_mem_rung_meas hij.le a).compl

/-- The node times are nondecreasing in the node index. -/
private theorem rt_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ n
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact g.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ n
    · rw [dite_eq_left hj]; exact g.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

/-- The steps of a grid are nonnegative. -/
private theorem rt_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (rt_time_mono g (Nat.le_succ k))

/-- The first node time is `0`. -/
private theorem rt_time_zero (g : GridNodes n) : clockTime g 0 = 0 := by
  simpa [clockTime] using g.time_zero

/-- The steps up to node `j` add up to the node time. -/
private theorem rt_sum_step (g : GridNodes n) (j : ℕ) :
    ∑ k ∈ Finset.range j, clockStep g k = clockTime g j := by
  have := Finset.sum_range_sub (clockTime g) j
  rw [rt_time_zero, sub_zero] at this
  exact this

/-- A state function that is jointly measurable in the sample and the shifts for every closed
set is measurable on the grid sample at every node. -/
private theorem rt_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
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
    (rt_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (rt_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

end ClockAux

section RetainedAux

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

/-- Convolution with `P_{n−1}` is jointly measurable in a parameter and the point. -/
private theorem rt_conv_meas (n : ℕ) {u : X → ℝ × ℝ → ℝ}
    (hu : Measurable fun p : X × (ℝ × ℝ) => u p.1 p.2) :
    Measurable fun p : X × (ℝ × ℝ) => convPrev N n (u p.1) p.2 := by
  cases n with
  | zero => exact hu
  | succ n =>
    have hF : Measurable fun r : (X × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n r.1.2 r.2 * u r.1.1 r.2 :=
      ((rt_kerP N n).1.comp (measurable_fst.snd.prodMk measurable_snd)).mul
        (hu.comp (measurable_fst.fst.prodMk measurable_snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

omit [NeZero N] in
/-- The weights `W_{ik}` of a family of matrices with measurable entries are measurable. -/
private theorem rt_W_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (i k : Site N) :
    Measurable fun a => scatW (S a) i k := by
  simp only [scatW, Matrix.sub_apply]
  exact ((hS i k).sub measurable_const).norm.pow_const 2

/-- The row quantity `Z_i` of the sphere test is jointly measurable in the matrix parameter and
the point. -/
private theorem rt_rowZ_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (R : ℝ) (i : Site N) :
    Measurable fun p : X × (ℝ × ℝ) => rowZ (scatW (S p.1)) (sphereTest N R p.2) i := by
  unfold rowZ
  refine Measurable.div ?_ ?_
  · unfold rowCent
    refine (Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2
    exact ((rt_W_meas hS i k).comp measurable_fst).smul
      (((rt_sphereTest_cont N R k).sub (rt_sphereTest_cont N R i)).measurable.comp
        measurable_snd)
  · unfold wAlpha
    exact Finset.measurable_sum _ fun k _ => (rt_W_meas hS i k).comp measurable_fst

omit [NeZero N] in
/-- `∫_{x ∈ box} g(y₀ − x) F(a, x)` is measurable in `(y₀, a)`. -/
private theorem rt_gint_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) {F : X → ℝ × ℝ → ℝ}
    (hF : Measurable fun p : X × (ℝ × ℝ) => F p.1 p.2) :
    Measurable fun q : (ℝ × ℝ) × X => ∫ x in torusBox N, g (q.1 - x) * F q.2 x := by
  have hG : Measurable fun r : ((ℝ × ℝ) × X) × (ℝ × ℝ) => g (r.1.1 - r.2) * F r.1.2 r.2 :=
    (hg.comp (measurable_fst.fst.sub measurable_snd)).mul
      (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (hG.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (torusBox N))).measurable

end RetainedAux

section ExpAux

variable (e : Experiment) {ng : ℕ}

/-- The entries of the aggregate matrix at node `k` are measurable on the grid sample. -/
private theorem rt_nodeS_meas (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.nodeS ω k i j :=
  rt_grid_meas e (G := fun w A y => e.state w A y i j) (fun A => e.state_measurable A i j) k

/-- The physical mean squared step at node `k` is measurable on the grid sample. -/
private theorem rt_physE_meas (k : ℕ) (i : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.physE (e.nodeS ω k) i := by
  have hS : ∀ i j, Measurable fun ω : e.GridΩ ng => e.nodeS ω k i j := fun i j =>
    rt_nodeS_meas e k i j
  unfold Experiment.physE rowEn scatAlpha
  refine Measurable.div (Finset.measurable_sum _ fun l _ => ?_)
    (Finset.measurable_sum _ fun l _ => rt_W_meas hS i l)
  exact (rt_W_meas hS i l).mul_const _

/-- `F_l^*` at the nodes is jointly measurable in the grid sample and the point. -/
private theorem rt_retainF_meas (Bs : ℝ) (l k : ℕ) :
    Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => e.retainF Bs l (e.nodeS p.1 k) p.2 := by
  have hS : ∀ i j, Measurable fun ω : e.GridΩ ng => e.nodeS ω k i j := fun i j =>
    rt_nodeS_meas e k i j
  have heq : (fun p : e.GridΩ ng × (ℝ × ℝ) => e.retainF Bs l (e.nodeS p.1 k) p.2) =
      fun p => convPrev e.N l (fun y => ∑ i, if Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ l) ^ 2 ≤
        e.physE (e.nodeS p.1 k) i then
          rowZ (scatW (e.nodeS p.1 k)) (sphereTest e.N (2 ^ l) y) i else 0) p.2 := by
    funext p
    simp only [Experiment.retainF, testZ, Finset.sum_filter]
  rw [heq]
  refine rt_conv_meas l (u := fun ω y => ∑ i, if Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ l) ^ 2 ≤
      e.physE (e.nodeS ω k) i then
        rowZ (scatW (e.nodeS ω k)) (sphereTest e.N (2 ^ l) y) i else 0) ?_
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_
    (rt_rowZ_meas (S := fun ω : e.GridΩ ng => e.nodeS ω k) hS _ i) measurable_const
  exact measurableSet_le measurable_const ((rt_physE_meas e k i).comp measurable_fst)

/-- `J_l^*(s_j)` is jointly measurable in the grid sample and the point. -/
private theorem rt_retainJ_meas (gr : GridNodes ng) (Bs : ℝ) (l j : ℕ) :
    Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => e.retainJ gr Bs l p.1 j p.2 := by
  unfold Experiment.retainJ
  exact Finset.measurable_sum _ fun k _ => (rt_retainF_meas e Bs l k).const_mul _

/-- `g_n` is measurable for every `R`. -/
private theorem rt_stageG_meas (N : ℕ) (R : ℝ) : Measurable (stageG N R) := by
  unfold stageG sphereLam lamRaw
  have := rt_continuous_chordVec N
  refine measurable_const.mul (measurable_const.div ?_)
  have h : Measurable fun x : ℝ × ℝ => ‖chordVec N x - chordVec N 0‖ :=
    (Continuous.measurable (by fun_prop))
  fun_prop

end ExpAux

/-- `A_n(s_j, y)` is jointly measurable in the centre and the grid sample. -/
theorem Experiment.retainA_measurable (e : Experiment) {ng : ℕ} (gr : GridNodes ng)
    (Bs G₀ : ℝ) (n j : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => e.retainA gr Bs G₀ n p.2 j p.1 := by
  unfold Experiment.retainA
  exact rt_gint_meas (rt_stageG_meas e.N _) (F := fun ω x => e.retainJ gr Bs n ω j x)
    (rt_retainJ_meas e gr Bs n j)

/-! ### Auxiliary facts on the bounds of the retained quantities -/

/-- `g_n` is nonnegative for every `R`. -/
private theorem rt_stageG_nonneg (N : ℕ) (R : ℝ) (z : ℝ × ℝ) : 0 ≤ stageG N R z := by
  unfold stageG sphereLam lamRaw
  positivity

/-- `∫_{x ∈ box} g(y − x) = 1` for `R > 0`. -/
private theorem rt_g_mass (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (y : ℝ × ℝ) :
    ∫ x in torusBox N, stageG N R (y - x) = 1 := by
  have h : ∀ x, stageG N R (y - x) = sphereLam N R x y := fun x => by
    rw [← sphereLam_eq_stageG, rt_lam_symm]
  simp only [h]
  exact sphereLam_integral N hR y

section Bounds

variable (e : Experiment) {ng : ℕ}

/-- `0 ≤ J_l^*(s_j)`, with no condition on the sample. -/
private theorem rt_retainJ_nonneg (gr : GridNodes ng) (Bs : ℝ) (l : ℕ) (ω : e.GridΩ ng) (j : ℕ)
    (x : ℝ × ℝ) : 0 ≤ e.retainJ gr Bs l ω j x := by
  unfold Experiment.retainJ
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (rt_step_nonneg gr k) (rt_testZ_nonneg _ l _ x)

/-- `J_l^*(s_j)` is nondecreasing in the node. -/
private theorem rt_retainJ_mono (gr : GridNodes ng) (Bs : ℝ) (l : ℕ) (ω : e.GridΩ ng) (j : ℕ)
    (x : ℝ × ℝ) : e.retainJ gr Bs l ω j x ≤ e.retainJ gr Bs l ω (j + 1) x := by
  unfold Experiment.retainJ
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (mul_nonneg (rt_step_nonneg gr j) (rt_testZ_nonneg _ l _ x))

/-- `J_l^*(s_j) ≤ 256 V s_j` at nonnegative strengths and `R_l ≤ N`. -/
private theorem rt_retainJ_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (gr : GridNodes ng) (Bs : ℝ)
    {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (j : ℕ)
    (x : ℝ × ℝ) : e.retainJ gr Bs l ω j x ≤ 256 * (e.N : ℝ) ^ 2 * clockTime gr j := by
  have hF : ∀ k, e.retainF Bs l (e.nodeS ω k) x ≤ 256 * (e.N : ℝ) ^ 2 := fun k =>
    (rt_testZ_bounds (e.state_unitary hτ0 hτ1 hω (clockRung ω.2 k) (clockY ω.2 k)).1 hl _ x).2
  unfold Experiment.retainJ
  calc ∑ k ∈ Finset.range j, clockStep gr k * e.retainF Bs l (e.nodeS ω k) x
      ≤ ∑ k ∈ Finset.range j, clockStep gr k * (256 * (e.N : ℝ) ^ 2) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hF k) (rt_step_nonneg gr k)
    _ = 256 * (e.N : ℝ) ^ 2 * clockTime gr j := by
        rw [← Finset.sum_mul, rt_sum_step]; ring

/-- `0 ≤ A_n(s_j, y)`, with no condition on the sample. -/
private theorem rt_retainA_nonneg (gr : GridNodes ng) (Bs G₀ : ℝ) (n : ℕ) (ω : e.GridΩ ng)
    (j : ℕ) (y : ℝ × ℝ) : 0 ≤ e.retainA gr Bs G₀ n ω j y :=
  setIntegral_nonneg (rt_box_meas e.N) fun x _ =>
    mul_nonneg (rt_stageG_nonneg _ _ _) (rt_retainJ_nonneg e gr Bs n ω j x)

end Bounds

section BoundsA

variable (e : Experiment) {ng : ℕ}

/-- `J_l^*(s_j)` is measurable in the point at a fixed sample. -/
private theorem rt_retainJ_meas_x (gr : GridNodes ng) (Bs : ℝ) (l j : ℕ) (ω : e.GridΩ ng) :
    Measurable fun x : ℝ × ℝ => e.retainJ gr Bs l ω j x := by
  have h2 : Measurable fun x : ℝ × ℝ => (ω, x) := measurable_const.prodMk measurable_id
  have h1 := rt_retainJ_meas e gr Bs l j
  have h3 := h1.comp h2
  exact h3

/-- `A_n(s_j, y) ≤ 256 V s_j`. -/
private theorem rt_retainA_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (gr : GridNodes ng) {Bs G₀ : ℝ}
    {n : ℕ} (hR : 0 < Bs ^ G₀ * 2 ^ n) (hn : (2 : ℝ) ^ n ≤ e.N) {ω : e.GridΩ ng}
    (hω : ∀ x, 0 ≤ ω.1.2 x) (j : ℕ) (y : ℝ × ℝ) :
    e.retainA gr Bs G₀ n ω j y ≤ 256 * (e.N : ℝ) ^ 2 * clockTime gr j := by
  have hmass := rt_g_mass e.N hR y
  have hbox := rt_box_finite e.N
  have hgi : Integrable (fun x => stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x))
      (volume.restrict (torusBox e.N)) :=
    Integrable.of_integral_ne_zero (by rw [hmass]; exact one_ne_zero)
  have hg0 : ∀ x, 0 ≤ stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) := fun x => rt_stageG_nonneg _ _ _
  unfold Experiment.retainA
  calc ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) * e.retainJ gr Bs n ω j x
      ≤ ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) *
          (256 * (e.N : ℝ) ^ 2 * clockTime gr j) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun x => mul_nonneg (hg0 x) (rt_retainJ_nonneg e gr Bs n ω j x))
          (hgi.mul_const _)
          (ae_of_all _ fun x => mul_le_mul_of_nonneg_left
            (rt_retainJ_le e hτ0 hτ1 gr Bs hn hω j x) (hg0 x))
    _ = 256 * (e.N : ℝ) ^ 2 * clockTime gr j := by rw [integral_mul_const, hmass, one_mul]

/-- `A_n(s_j, y) ≤ A_n(s_{j+1}, y)`. -/
private theorem rt_retainA_mono (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (gr : GridNodes ng)
    {Bs G₀ : ℝ} {n : ℕ} (hR : 0 < Bs ^ G₀ * 2 ^ n) (hn : (2 : ℝ) ^ n ≤ e.N)
    {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (j : ℕ) (y : ℝ × ℝ) :
    e.retainA gr Bs G₀ n ω j y ≤ e.retainA gr Bs G₀ n ω (j + 1) y := by
  have hmass := rt_g_mass e.N hR y
  have hbox := rt_box_finite e.N
  have hgi : Integrable (fun x => stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x))
      (volume.restrict (torusBox e.N)) :=
    Integrable.of_integral_ne_zero (by rw [hmass]; exact one_ne_zero)
  have hg0 : ∀ x, 0 ≤ stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) := fun x => rt_stageG_nonneg _ _ _
  have hJm := rt_retainJ_meas_x e gr Bs n (j + 1) ω
  have hgm : Measurable fun x : ℝ × ℝ => stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) := by
    have h2 : Measurable fun x : ℝ × ℝ => y - x := measurable_const.sub measurable_id
    exact (rt_stageG_meas _ _).comp h2
  have hint : Integrable (fun x => stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) *
      e.retainJ gr Bs n ω (j + 1) x) (volume.restrict (torusBox e.N)) := by
    refine Integrable.mono' (hgi.mul_const (256 * (e.N : ℝ) ^ 2 * clockTime gr (j + 1)))
      (hgm.mul hJm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 x) (rt_retainJ_nonneg e gr Bs n ω _ x))]
    exact mul_le_mul_of_nonneg_left (rt_retainJ_le e hτ0 hτ1 gr Bs hn hω _ x) (hg0 x)
  unfold Experiment.retainA
  exact integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (hg0 x) (rt_retainJ_nonneg e gr Bs n ω j x)) hint
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (rt_retainJ_mono e gr Bs n ω j x) (hg0 x))

end BoundsA

/-- `0 ≤ A_n(s_j) ≤ 256 V s_j`, and `A_n` is nondecreasing along the nodes, at nonnegative
strengths. -/
theorem Experiment.retainA_bounds (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {ng : ℕ} (gr : GridNodes ng) {Bs : ℝ} (hBs : 0 < Bs) (G₀ : ℝ) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ e.N) {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (j : ℕ) (y : ℝ × ℝ) :
    0 ≤ e.retainA gr Bs G₀ n ω j y ∧
      e.retainA gr Bs G₀ n ω j y ≤ 256 * (e.N : ℝ) ^ 2 * clockTime gr j ∧
      e.retainA gr Bs G₀ n ω j y ≤ e.retainA gr Bs G₀ n ω (j + 1) y := by
  have hR : 0 < Bs ^ G₀ * 2 ^ n := mul_pos (Real.rpow_pos_of_pos hBs G₀) (by positivity)
  exact ⟨rt_retainA_nonneg e gr Bs G₀ n ω j y, rt_retainA_le e hτ0 hτ1 gr hR hn hω j y,
    rt_retainA_mono e hτ0 hτ1 gr hR hn hω j y⟩

section MeanAux

variable (e : Experiment) {ng : ℕ}

/-- The grid law of a sub-probability exposed law is finite with total mass at most one. -/
private theorem rt_gridLaw_mass (hmass : e.law Set.univ ≤ 1) (hν : IsProbabilityMeasure e.shift)
    (gr : GridNodes ng) :
    IsFiniteMeasure (e.gridLaw hν gr) ∧ (e.gridLaw hν gr).real Set.univ ≤ 1 := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have hgl : e.gridLaw hν gr =
      e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
  rw [hgl]
  refine ⟨inferInstance, ?_⟩
  rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift), mul_one]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hmass).trans_eq ENNReal.toReal_one

/-- `∫ A ≤ H + ∫ (A − H)_+` for a nonnegative measurable `A` on a finite measure of mass at most
one, and `∫ (A − H)_+ ≤ ∫ A`. -/
private theorem rt_fiber {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ.real Set.univ ≤ 1) {A : Ω → ℝ} (hm : Measurable A) (h0 : ∀ ω, 0 ≤ A ω) {H : ℝ}
    (hH : 0 ≤ H) :
    ∫ ω, A ω ∂μ ≤ H + ∫ ω, max 0 (A ω - H) ∂μ ∧
      ∫ ω, max 0 (A ω - H) ∂μ ≤ ∫ ω, A ω ∂μ := by
  have hexm : Measurable fun ω => max 0 (A ω - H) := measurable_const.max (hm.sub_const H)
  by_cases hint : Integrable A μ
  · have hex : Integrable (fun ω => max 0 (A ω - H)) μ :=
      Integrable.mono' hint hexm.aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (h0 ω) (by linarith [h0 ω]))
    refine ⟨?_, integral_mono hex hint fun ω => max_le (h0 ω) (by linarith [h0 ω])⟩
    calc ∫ ω, A ω ∂μ ≤ ∫ ω, (H + max 0 (A ω - H)) ∂μ :=
          integral_mono hint ((integrable_const H).add hex) fun ω => by
            have := le_max_right 0 (A ω - H)
            linarith
      _ = μ.real Set.univ * H + ∫ ω, max 0 (A ω - H) ∂μ := by
          rw [integral_add (integrable_const H) hex, integral_const, smul_eq_mul]
      _ ≤ H + ∫ ω, max 0 (A ω - H) ∂μ := by
          have := mul_le_of_le_one_left hH hμ
          linarith
  · have hnint : ¬ Integrable (fun ω => max 0 (A ω - H)) μ := by
      intro hex
      refine hint (Integrable.mono' ((integrable_const H).add hex) hm.aestronglyMeasurable
        (ae_of_all _ fun ω => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
      have := le_max_right 0 (A ω - H)
      change A ω ≤ H + max 0 (A ω - H)
      linarith
    rw [integral_undef hint, integral_undef hnint]
    exact ⟨by linarith [integral_nonneg (μ := μ) fun ω => le_max_left 0 (A ω - H)], le_rfl⟩

/-- The averages over a finite measure of mass at most one: `⟨A_n(s_j)⟩ ≤ H + ⟨(A_n(s_j) − H)_+⟩`
for `H ≥ 0`. -/
private theorem rt_mean_le_aux (μ : Measure (e.GridΩ ng)) [IsFiniteMeasure μ]
    (hμ1 : μ.real Set.univ ≤ 1) (gr : GridNodes ng) (Bs G₀ : ℝ) (n j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ((e.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox e.N, ∫ ω, e.retainA gr Bs G₀ n ω j y ∂μ ≤
      H + ((e.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox e.N,
        ∫ ω, max 0 (e.retainA gr Bs G₀ n ω j y - H) ∂μ := by
  have hbox := rt_box_finite e.N
  have hsf : SFinite μ := instSFiniteOfSigmaFinite
  have hAm : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => e.retainA gr Bs G₀ n p.2 j p.1 :=
    Experiment.retainA_measurable e gr Bs G₀ n j
  have hAy : ∀ y : ℝ × ℝ, Measurable fun ω : e.GridΩ ng => e.retainA gr Bs G₀ n ω j y :=
    fun y => by
      have h2 : Measurable fun ω : e.GridΩ ng => (y, ω) := measurable_const.prodMk measurable_id
      have h3 := hAm.comp h2
      exact h3
  have hfib := fun y : ℝ × ℝ =>
    rt_fiber hμ1 (hAy y) (fun ω => rt_retainA_nonneg e gr Bs G₀ n ω j y) hH
  have hψm : Measurable fun y : ℝ × ℝ => ∫ ω, max 0 (e.retainA gr Bs G₀ n ω j y - H) ∂μ :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun q : (ℝ × ℝ) × e.GridΩ ng => max 0 (e.retainA gr Bs G₀ n q.2 j q.1 - H))
      (measurable_const.max (hAm.sub_const H)).stronglyMeasurable).measurable
  have hψ0 : ∀ y : ℝ × ℝ, 0 ≤ ∫ ω, max 0 (e.retainA gr Bs G₀ n ω j y - H) ∂μ := fun y =>
    integral_nonneg fun ω => le_max_left _ _
  have hNpos : (0 : ℝ) < e.N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne e.N))
  have hV : 0 < ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  by_cases hφ : Integrable (fun y => ∫ ω, e.retainA gr Bs G₀ n ω j y ∂μ)
      (volume.restrict (torusBox e.N))
  · have hψ : Integrable (fun y => ∫ ω, max 0 (e.retainA gr Bs G₀ n ω j y - H) ∂μ)
        (volume.restrict (torusBox e.N)) :=
      Integrable.mono' hφ hψm.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 y)]
        exact (hfib y).2)
    have hle : ∫ y in torusBox e.N, ∫ ω, e.retainA gr Bs G₀ n ω j y ∂μ ≤
        ∫ y in torusBox e.N, (H + ∫ ω, max 0 (e.retainA gr Bs G₀ n ω j y - H) ∂μ) :=
      integral_mono hφ ((integrable_const H).add hψ) fun y => (hfib y).1
    rw [integral_add (integrable_const H) hψ, setIntegral_const, rt_volume_box,
      smul_eq_mul] at hle
    have hN : ((e.N : ℝ) ^ 2)⁻¹ * (e.N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hNpos.ne')
    calc ((e.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox e.N, ∫ ω, e.retainA gr Bs G₀ n ω j y ∂μ
        ≤ ((e.N : ℝ) ^ 2)⁻¹ * ((e.N : ℝ) ^ 2 * H +
            ∫ y in torusBox e.N, ∫ ω, max 0 (e.retainA gr Bs G₀ n ω j y - H) ∂μ) :=
          mul_le_mul_of_nonneg_left hle hV.le
      _ = H + ((e.N : ℝ) ^ 2)⁻¹ *
            ∫ y in torusBox e.N, ∫ ω, max 0 (e.retainA gr Bs G₀ n ω j y - H) ∂μ := by
          rw [mul_add, ← mul_assoc, hN, one_mul]
  · rw [integral_undef hφ, mul_zero]
    have h1 : 0 ≤ ∫ y in torusBox e.N, ∫ ω, max 0 (e.retainA gr Bs G₀ n ω j y - H) ∂μ :=
      setIntegral_nonneg (rt_box_meas e.N) fun y _ => hψ0 y
    have h2 := mul_nonneg hV.le h1
    linarith

/-- `⟨A_n(s_j)⟩ ≤ H + ⟨(A_n(s_j) − H)_+⟩` for `H ≥ 0` and a law of mass at most one. -/
private theorem rt_mean_le (hmass : e.law Set.univ ≤ 1) (hν : IsProbabilityMeasure e.shift)
    (gr : GridNodes ng) (Bs G₀ : ℝ) (n j : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    e.retainMean hν gr Bs G₀ n j ≤ H + e.retainExcess hν gr Bs G₀ n j H := by
  obtain ⟨hfin, hμ1⟩ := rt_gridLaw_mass e hmass hν gr
  have := hfin
  unfold Experiment.retainMean Experiment.retainExcess Experiment.cAvg
  simp only [Set.indicator_univ]
  exact rt_mean_le_aux e (e.gridLaw hν gr) hμ1 gr Bs G₀ n j hH

end MeanAux

/-- `⟨A⟩ ≤ H + ⟨(A − H)_+⟩` for `H ≥ 0` and a law of mass at most one. -/
theorem meanA_le (e : Experiment) (hmass : e.law Set.univ ≤ 1) {ng : ℕ} (gr : GridNodes ng)
    (K G₀ : ℝ) (k : ℕ) (s H : ℝ) (hH : 0 ≤ H) :
    (toStageObs e gr K G₀).meanA k s ≤ H + (toStageObs e gr K G₀).excess k s H := by
  by_cases hν : IsProbabilityMeasure e.shift
  · simp only [toStageObs, hν, dite_true]
    exact rt_mean_le e hmass hν gr (boxScale K) G₀ k (gridIdx gr s) hH
  · simp only [toStageObs, hν, dite_false]
    linarith

/-- The last node at or before a node time is that node. -/
theorem gridIdx_clockTime {ng : ℕ} (gr : GridNodes ng) {j : ℕ} (hj : j ≤ ng) :
    gridIdx gr (clockTime gr j) = j := by
  classical
  unfold gridIdx
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hj, fun _ => le_rfl, fun k hjk hkn => ?_⟩
  have hlt : clockTime gr j < clockTime gr k := by
    unfold clockTime
    rw [dite_eq_left hj, dite_eq_left hkn]
    exact gr.strictMono (Fin.mk_lt_mk.2 hjk)
  exact not_le.2 hlt

/-- Stage grids exist at every mesh bound. -/
theorem exists_stageGrid {T h₀ : ℝ} (hT : 0 < T) (hh₀ : 0 < h₀) :
    ∃ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ T := by
  set F : Finset ℝ := (Finset.range (⌊T / 16⌋₊ + 1)).image fun i : ℕ => 16 * (i : ℝ) with hF
  have hFmem : ∀ t ∈ F, t ∈ Set.Icc 0 T := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    have hi' : i ≤ ⌊T / 16⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : (i : ℝ) ≤ T / 16 := (Nat.cast_le.2 hi').trans (Nat.floor_le (by positivity))
    exact ⟨by positivity, by linarith⟩
  obtain ⟨ng, gr, hfit, hnode⟩ := exists_gridFits hT hh₀ F hFmem
  refine ⟨ng, gr, hfit, fun i hi => ?_⟩
  have hi' : i ≤ ⌊T / 16⌋₊ := Nat.le_floor (by linarith)
  exact hnode (16 * (i : ℝ))
    (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi'), rfl⟩)

/-- The stage-grid condition is monotone in the mesh bound. -/
theorem stageGrid_mono {ng : ℕ} {gr : GridNodes ng} {h₀ h₁ T : ℝ} (h : StageGrid gr h₀ T)
    (hle : h₀ ≤ h₁) : StageGrid gr h₁ T :=
  ⟨gridFits_mono h.1 hle, h.2⟩

/-- `ℬ^s = exp ((log K)^4 s)`. -/
private theorem rt_boxScale_rpow (K s : ℝ) : boxScale K ^ s = Real.exp (Real.log K ^ 4 * s) := by
  unfold boxScale
  rw [← Real.exp_mul]

/-- `log ℬ = (log K)^4`. -/
private theorem rt_log_boxScale (K : ℝ) : Real.log (boxScale K) = Real.log K ^ 4 := by
  unfold boxScale
  exact Real.log_exp _

/-- The first scale row: `e^K max(⌈e^K⌉, e^K) ≤ 2^{n_in}` for `K ≥ 15`. -/
private theorem rt_scale_row1 {K : ℝ} (hK : 15 ≤ K) :
    Real.exp K * max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) ≤ (2 : ℝ) ^ startIndex K := by
  have hK0 : 0 ≤ K := by linarith
  have he1 : 1 ≤ Real.exp K := Real.one_le_exp hK0
  rw [max_eq_left (Nat.le_ceil _)]
  have hc : (⌈Real.exp K⌉₊ : ℝ) ≤ Real.exp K + 1 := (Nat.ceil_lt_add_one (Real.exp_pos K).le).le
  have h1 : Real.exp K * (⌈Real.exp K⌉₊ : ℝ) ≤ 2 * Real.exp (2 * K) := by
    have : Real.exp (2 * K) = Real.exp K * Real.exp K := by rw [two_mul, Real.exp_add]
    rw [this]
    nlinarith [Real.exp_pos K]
  have h2 : (2 : ℝ) ^ (3 * K) ≤ (2 : ℝ) ^ startIndex K := by
    have : (2 : ℝ) ^ startIndex K = (2 : ℝ) ^ ((startIndex K : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    rw [this]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    unfold startIndex
    exact Nat.le_ceil _
  have h3 : 2 * Real.exp (2 * K) ≤ (2 : ℝ) ^ (3 * K) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hl := Real.log_two_gt_d9
    have hb : (0 : ℝ) ≤ 3 * K - 1 := by linarith
    have hm := mul_nonneg (sub_nonneg.2 hl.le) hb
    calc 2 * Real.exp (2 * K) = Real.exp (Real.log 2) * Real.exp (2 * K) := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 2 + 2 * K) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log 2 * (3 * K)) := Real.exp_le_exp.2 (by nlinarith [hm])
  exact h1.trans (h3.trans h2)

/-- The second scale row: `16h² + ⌈2G₀ log₂ ℬ⌉ ≤ 2h³`, `h = log ℬ`, for large `K`. -/
private theorem rt_scale_row2 (G₀ : ℝ) {K : ℝ}
    (hK : Real.exp (17 + |2 * G₀ / Real.log 2|) ≤ K) :
    16 * Real.log (boxScale K) ^ 2 + (⌈2 * G₀ * Real.logb 2 (boxScale K)⌉₊ : ℝ) ≤
      2 * Real.log (boxScale K) ^ 3 := by
  set a := |2 * G₀ / Real.log 2| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have hL : 17 + a ≤ Real.log K := by
    calc 17 + a = Real.log (Real.exp (17 + a)) := (Real.log_exp _).symm
      _ ≤ Real.log K := Real.log_le_log (Real.exp_pos _) hK
  have hL1 : 1 ≤ Real.log K := by linarith
  have hh1 : 17 + a ≤ Real.log K ^ 4 := by
    have h2 : Real.log K ≤ Real.log K ^ 2 := by nlinarith
    have h3 : Real.log K ^ 2 ≤ Real.log K ^ 4 := by nlinarith [sq_nonneg (Real.log K)]
    linarith
  rw [rt_log_boxScale]
  have hlogb : Real.logb 2 (boxScale K) = Real.log K ^ 4 / Real.log 2 := by
    rw [Real.logb, rt_log_boxScale]
  rw [hlogb]
  set h := Real.log K ^ 4 with hh
  have hceil : (⌈2 * G₀ * (h / Real.log 2)⌉₊ : ℝ) ≤ a * h + 1 := by
    have h0 : 2 * G₀ * (h / Real.log 2) ≤ a * h := by
      have : 2 * G₀ * (h / Real.log 2) = (2 * G₀ / Real.log 2) * h := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h1 : (⌈2 * G₀ * (h / Real.log 2)⌉₊ : ℝ) ≤ (⌈a * h⌉₊ : ℝ) := by
      exact_mod_cast Nat.ceil_mono h0
    exact h1.trans (Nat.ceil_lt_add_one (by positivity)).le
  have hh0 : 0 ≤ h := by linarith
  nlinarith [mul_nonneg hh0 (sub_nonneg.2 hh1), mul_nonneg ha0 hh0]

/-- The fourth scale row: `2C_in T K e^{−T} ≤ ℬ^{−10}` for large `K`, `T = C_T K`. -/
private theorem rt_scale_row4 (CT Cin : ℝ) (hCT : 0 < CT) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      2 * Cin * (CT * K) * K * Real.exp (-(CT * K)) ≤ boxScale K ^ (-(10 : ℝ)) := by
  set c := |2 * Cin * CT| with hc
  have hc0 : 0 ≤ c := abs_nonneg _
  have hev : ∀ᶠ K : ℝ in atTop, Real.log K ^ 4 ≤ CT / 24 * K := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound (c := CT / 24) (by positivity)
    filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with K hK hK0
    have := (Real.le_norm_self (Real.log K ^ 4)).trans hK
    simpa [abs_of_pos hK0] using this
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hev
  refine ⟨max (max K₁ (Real.exp 1)) (2 * c / CT), fun K hK => ?_⟩
  have hK1 : K₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hKe : Real.exp 1 ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have hKc : 2 * c / CT ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := lt_of_lt_of_le (Real.exp_pos 1) hKe
  have hL1 : 1 ≤ Real.log K := by
    rw [Real.le_log_iff_exp_le hK0]
    exact hKe
  have hL4 : Real.log K ≤ Real.log K ^ 4 := by
    have h2 : Real.log K ≤ Real.log K ^ 2 := by nlinarith
    have h3 : Real.log K ^ 2 ≤ Real.log K ^ 4 := by nlinarith [sq_nonneg (Real.log K)]
    linarith
  have hmain := hK₁ K hK1
  have hlhs : 2 * Cin * (CT * K) * K * Real.exp (-(CT * K)) ≤
      c * K ^ 2 * Real.exp (-(CT * K)) := by
    have h1 : 2 * Cin * (CT * K) * K = (2 * Cin * CT) * K ^ 2 := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg K)) (Real.exp_pos _).le
  have hK2 : K ^ 2 = Real.exp (2 * Real.log K) := by
    rw [show (2 : ℝ) * Real.log K = ((2 : ℕ) : ℝ) * Real.log K by norm_num, Real.exp_natCast_mul,
      Real.exp_log hK0]
  have hcexp : c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
  have hmid : c * K ^ 2 * Real.exp (-(CT * K)) ≤
      Real.exp (c + 2 * Real.log K + -(CT * K)) := by
    rw [Real.exp_add, Real.exp_add, ← hK2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcexp (sq_nonneg K))
      (Real.exp_pos _).le
  refine hlhs.trans (hmid.trans ?_)
  rw [rt_boxScale_rpow]
  refine Real.exp_le_exp.2 ?_
  have h2c : 2 * c ≤ K * CT := (div_le_iff₀ hCT).1 hKc
  nlinarith

/-- The scale rows of §45.1 and §45.2.7 for large `K` (`h = log 𝓑`,
`T = C_T K`): `e^K max(⌈e^K⌉, e^K) ≤ 2^{n_in}`, `16h² + ⌈2G₀ log₂ 𝓑⌉ ≤ 2h³`, `log 8 ≤ T` and
`2C_in T K e^{−T} ≤ 𝓑^{−10}`. -/
theorem stage_scales_eventually (CT G₀ Cin : ℝ) (hCT : 0 < CT) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      Real.exp K * max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) ≤ (2 : ℝ) ^ startIndex K ∧
      16 * Real.log (boxScale K) ^ 2 + (⌈2 * G₀ * Real.logb 2 (boxScale K)⌉₊ : ℝ) ≤
        2 * Real.log (boxScale K) ^ 3 ∧
      Real.log 8 ≤ CT * K ∧
      2 * Cin * (CT * K) * K * Real.exp (-(CT * K)) ≤ boxScale K ^ (-(10 : ℝ)) := by
  obtain ⟨K₄, h4⟩ := rt_scale_row4 CT Cin hCT
  refine ⟨max (max 15 (Real.exp (17 + |2 * G₀ / Real.log 2|)))
    (max (Real.log 8 / CT) K₄), fun K hK => ?_⟩
  have hK15 : 15 ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hK2 : Real.exp (17 + |2 * G₀ / Real.log 2|) ≤ K :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have hK3 : Real.log 8 / CT ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hK4 : K₄ ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  refine ⟨rt_scale_row1 hK15, rt_scale_row2 G₀ hK2, ?_, h4 K hK4⟩
  have := (div_le_iff₀ hCT).1 hK3
  linarith

/-! ### The stage predicates -/

section Stages

variable {In : ℝ → ℝ → Type*}

/-- The energy scale grows: `c_κ M/log M ≤ K ≤ C_κ M` for admissible inputs. -/
def ScaleBand (Kof : (M CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
    (cK CK : ℝ) : Prop :=
  ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ CN : ℝ, ∀ x : In M CN, Adm M CN x →
    cK * M / Real.log M ≤ Kof M CN x ∧ Kof M CN x ≤ CK * M

/-- (45.8) at `H₀ = 2C_pad K`, for `n_in ≤ k ≤ n_top` and every node of every stage
grid, at every admissible input with the budget `Bud`. -/
def PadBound (X : StageFamily In) (Kof : (M CN : ℝ) → In M CN → ℝ)
    (Adm : (M CN : ℝ) → In M CN → Prop) (Bud : (M CT CN : ℝ) → In M CN → Prop)
    (Cpad : ℝ) : Prop :=
  ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x → Bud M CT CN x → ∀ η : ℝ, 0 < η →
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      StageGrid gr h₀ (CT * Kof M CN x) →
      ∀ k : ℕ, startIndex (Kof M CN x) ≤ k → k ≤ topIndex (CT * Kof M CN x) →
      ∀ j ≤ ng, (X M CT CN x ncp ng gr).excess k (clockTime gr j) (2 * Cpad * Kof M CN x) ≤
        (boxScale (Kof M CN x))⁻¹ ^ 10 + η

/-- (45.9) at `n = n_top`, for `C_T ≥ 3`. -/
def ReverseBound (X : StageFamily In) (Kof : (M CN : ℝ) → In M CN → ℝ)
    (Adm : (M CN : ℝ) → In M CN → Prop) (Bud : (M CT CN : ℝ) → In M CN → Prop) : Prop :=
  ∀ CT CN : ℝ, 3 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x → Bud M CT CN x → ∀ η : ℝ, 0 < η →
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      StageGrid gr h₀ (CT * Kof M CN x) →
      (X M CT CN x ncp ng gr).fbar (CT * Kof M CN x) - (boxScale (Kof M CN x))⁻¹ ^ 10 - η ≤
        2 * (X M CT CN x ncp ng gr).meanA (topIndex (CT * Kof M CN x)) (CT * Kof M CN x)

/-- (45.13) at the floor `H_fin`, for every `a ≥ n_in` and `H_fin ≤ H ≤ 2C_pad K`,
with `ℛ` of (45.11) read on every stage grid. -/
def HalvingStep (X : StageFamily In) (Kof : (M CN : ℝ) → In M CN → ℝ)
    (Adm : (M CN : ℝ) → In M CN → Prop) (Bud : (M CT CN : ℝ) → In M CN → Prop)
    (Cpad Hfin Cw U : ℝ) : Prop :=
  ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x → Bud M CT CN x →
    ∀ a : ℕ, startIndex (Kof M CN x) ≤ a → ∀ H ∈ Set.Icc Hfin (2 * Cpad * Kof M CN x),
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      StageGrid gr h₀ (CT * Kof M CN x) →
      let K := Kof M CN x
      let T := CT * K
      let O := X M CT CN x ncp ng gr
      stageExcess O.excess (topIndex T) T (a + stageWidth Cw U K H) (H / 2) ≤
        K ^ 10 * stageExcess O.excess (topIndex T) T a H + (boxScale K)⁻¹

/-- Proposition 27 with (41.1) at accuracy `ε₀` for a stage family. -/
def SmallTerminal (X : StageFamily In) (Kof : (M CN : ℝ) → In M CN → ℝ)
    (Adm : (M CN : ℝ) → In M CN → Prop) (Bud : (M CT CN : ℝ) → In M CN → Prop)
    (ε₀ : ℝ) : Prop :=
  ∃ CT : ℝ, 1 ≤ CT ∧ ∃ CN₀ : ℝ, 100 * (4 + CT) ≤ CN₀ ∧ 1 + 1 ≤ CN₀ ∧
    ∀ CN : ℝ, CN₀ ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ x : In M CN, Adm M CN x →
      Bud M CT CN x → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ (CT * Kof M CN x) →
        (X M CT CN x ncp ng gr).fbar (CT * Kof M CN x) ≤ ε₀

end Stages

/-! ### The inputs of §45.1.1 -/

/-- The inputs of §45.1.1 for a family of experiments, for large `M` and admissible
inputs: the cutoff, `0 < M`, mass at most one, `0 < τ ≤ e^{−2T}`, the side, (41.9)
at accuracy `ε` for every copy count, `ε ≤ 𝓑^{−P}`, the fourth moment of (45.1) and
(40.18) at time `T`. -/
structure ExpInputs {In : ℝ → ℝ → Type*} (χ : ℝ → ℝ)
    (Xof : (M CT CN : ℝ) → In M CN → Experiment) (Kof : (M CN : ℝ) → In M CN → ℝ)
    (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
    (CHG κc q : ℝ) : Prop where
  /-- The cutoff and `0 < M`. -/
  chi : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    (Xof M CT CN x).χ = χ ∧ 0 < (Xof M CT CN x).M
  /-- The exposed law has mass at most one. -/
  mass : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    (Xof M CT CN x).law Set.univ ≤ 1
  /-- `0 < τ ≤ e^{−2T}`, `T = C_T K` ((37.2)). -/
  clock : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    0 < (Xof M CT CN x).τ ∧ (Xof M CT CN x).τ ≤ Real.exp (-(2 * (CT * Kof M CN x)))
  /-- `e^{C_N K} ≤ N ≤ 2e^{C_N K}`. -/
  side : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    Real.exp (CN * Kof M CN x) ≤ (Xof M CT CN x).N ∧
      ((Xof M CT CN x).N : ℝ) ≤ 2 * Real.exp (CN * Kof M CN x)
  /-- (41.9) at accuracy `ε` on `[0, T]` for every copy count, with `q > 0`. -/
  incident : 0 < q ∧ ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    ∀ ncp : ℕ, 0 < ncp →
      IncidentHyp ((Xof M CT CN x).withNcp ncp) κc q (eps M CT CN x) (CT * Kof M CN x)
  /-- `0 ≤ ε ≤ 𝓑^{−P}` for every `P`. -/
  accuracy : ∀ P CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    0 ≤ eps M CT CN x ∧ eps M CT CN x ≤ boxScale (Kof M CN x) ^ (-P)
  /-- The fourth moment of (45.1): `V⁻¹ E F⁽⁴⁾(0) ≤ e^K`. -/
  fourth : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    (((Xof M CT CN x).N : ℝ) ^ 2)⁻¹ *
        ∫ w, fourthEnergy ((Xof M CT CN x).initial w) ∂(Xof M CT CN x).law ≤
      Real.exp (Kof M CN x)
  /-- (40.18) at time `T`: `V⁻¹ E Σ_i α_i(T) ≤ C_HG (e^{−T} + τ)`. -/
  terminal : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    ∀ ncp : ℕ, 0 < ncp →
      ((((Xof M CT CN x).withNcp ncp).N : ℝ) ^ 2)⁻¹ * ((Xof M CT CN x).withNcp ncp).mean
          (fun w A y => ∑ i, scatAlpha (((Xof M CT CN x).withNcp ncp).state w A y) i)
          (CT * Kof M CN x) ≤
        CHG * (Real.exp (-(CT * Kof M CN x)) + (Xof M CT CN x).τ)

end Anderson2D.Variation

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The inputs of §45.1.1 with an input-dependent threshold -/

/-- (41.9) depends on `(κ_c, q)` only through `κ_c/q` when `q > 0`. -/
theorem incidentHyp_div {e : Experiment} {κc q ε T : ℝ} (hq : 0 < q)
    (h : IncidentHyp e κc q ε T) : IncidentHyp e (κc / q) 1 ε T := by
  have key : ∀ x : ℝ, κc / q * x ≤ 1 ↔ κc * x ≤ q := fun x => by
    rw [div_mul_eq_mul_div, div_le_one hq]
  unfold IncidentHyp at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [one_mul, div_div]
    exact h1
  · simp_rw [key]
    exact h2

/-- (41.9) at the experiment of §41 with the threshold `κ_c = ε_c` and `q = 1`, where
`ε_c = shellResp` at the cell of the input. -/
theorem incident_power_unit {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ Db C₀' C₁ : ℝ)
    (L₁ : ℕ) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hDb : 4 ≤ Db) (h₁ : 5 * Db + 3 ≤ C₀') (h₂ : 2 * C₀ + D₁ + 4 ≤ C₀')
    (hpath : ShellPathHyp (1 / 100) C₀' (κ / 4) 6 C₁ L₁) :
    ∃ D₂₀ : ℝ, 2 * C₀ + 5 ≤ D₂₀ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ c' : ℝ, 0 < c' ∧ ∃ M₀ : ℝ,
    ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
    ∀ (N : ℕ) [NeZero N], candPeriod M ∣ N → ∀ (c₀ : Site N) (ncp : ℕ) (τ T : ℝ),
      0 < ncp → 0 < τ → τ < 1 → 0 ≤ T →
      IncidentHyp (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ)
        (shellResp (cellSide M) cc.v₀ cc.E) 1
        (Real.exp (-(c' * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) T := by
  obtain ⟨D₂₀, hD₂₀, H⟩ := incident_power hχ κ C₀ C c D₁ Db C₀' C₁ L₁ hκ hC₀ hC hc hD₁ hDb
    h₁ h₂ hpath
  refine ⟨D₂₀, hD₂₀, fun D₂ hD₂ => ?_⟩
  obtain ⟨c', hc', M₀, hM⟩ := H D₂ hD₂
  refine ⟨c', hc', M₀, fun M hM₀ cc hadm N _ hPN c₀ ncp τ T hncp hτ0 hτ1 hT => ?_⟩
  have hε : 0 < shellResp (cellSide M) cc.v₀ cc.E :=
    lt_of_lt_of_le (Real.exp_pos _) hadm.resp_lower
  have hdiv : shellResp (cellSide M) cc.v₀ cc.E ^ 2 / shellResp (cellSide M) cc.v₀ cc.E =
      shellResp (cellSide M) cc.v₀ cc.E := by
    field_simp
  have h := incidentHyp_div hε (hM M hM₀ cc hadm N hPN c₀ ncp τ T hncp hτ0 hτ1 hT)
  rwa [hdiv] at h

/-- The inputs of §45.1.1 for a family of experiments with the threshold `κ_c` depending on the
input and `q = 1`, as (41.9) depends on the input: for large `M` and
admissible inputs: the cutoff, `0 < M`, mass at most one, `0 < τ ≤ e^{−2T}`, the side, (41.9)
at accuracy `ε` for every copy count, `ε ≤ 𝓑^{−P}`, the fourth moment of (45.1) and
(40.18) at time `T`. -/
structure ExpInputs' {In : ℝ → ℝ → Type*} (χ : ℝ → ℝ)
    (Xof : (M CT CN : ℝ) → In M CN → Experiment) (Kof : (M CN : ℝ) → In M CN → ℝ)
    (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
    (CHG : ℝ) (κc : (M CN : ℝ) → In M CN → ℝ) : Prop where
  /-- The cutoff and `0 < M`. -/
  chi : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    (Xof M CT CN x).χ = χ ∧ 0 < (Xof M CT CN x).M
  /-- The exposed law has mass at most one. -/
  mass : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    (Xof M CT CN x).law Set.univ ≤ 1
  /-- `0 < τ ≤ e^{−2T}`, `T = C_T K` ((37.2)). -/
  clock : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    0 < (Xof M CT CN x).τ ∧ (Xof M CT CN x).τ ≤ Real.exp (-(2 * (CT * Kof M CN x)))
  /-- `e^{C_N K} ≤ N ≤ 2e^{C_N K}`. -/
  side : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    Real.exp (CN * Kof M CN x) ≤ (Xof M CT CN x).N ∧
      ((Xof M CT CN x).N : ℝ) ≤ 2 * Real.exp (CN * Kof M CN x)
  /-- (41.9) at accuracy `ε` on `[0, T]` for every copy count, with the input-dependent `κ_c`
  and `q = 1`. -/
  incident : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    ∀ ncp : ℕ, 0 < ncp →
      IncidentHyp ((Xof M CT CN x).withNcp ncp) (κc M CN x) 1 (eps M CT CN x)
        (CT * Kof M CN x)
  /-- `0 ≤ ε ≤ 𝓑^{−P}` for every `P`. -/
  accuracy : ∀ P CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    0 ≤ eps M CT CN x ∧ eps M CT CN x ≤ boxScale (Kof M CN x) ^ (-P)
  /-- The fourth moment of (45.1): `V⁻¹ E F⁽⁴⁾(0) ≤ e^K`. -/
  fourth : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    (((Xof M CT CN x).N : ℝ) ^ 2)⁻¹ *
        ∫ w, fourthEnergy ((Xof M CT CN x).initial w) ∂(Xof M CT CN x).law ≤
      Real.exp (Kof M CN x)
  /-- (40.18) at time `T`: `V⁻¹ E Σ_i α_i(T) ≤ C_HG (e^{−T} + τ)`. -/
  terminal : ∀ CT CN : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ x : In M CN, Adm M CN x →
    ∀ ncp : ℕ, 0 < ncp →
      ((((Xof M CT CN x).withNcp ncp).N : ℝ) ^ 2)⁻¹ * ((Xof M CT CN x).withNcp ncp).mean
          (fun w A y => ∑ i, scatAlpha (((Xof M CT CN x).withNcp ncp).state w A y) i)
          (CT * Kof M CN x) ≤
        CHG * (Real.exp (-(CT * Kof M CN x)) + (Xof M CT CN x).τ)

end Anderson2D.Variation
