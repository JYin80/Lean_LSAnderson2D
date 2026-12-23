module

public import Anderson2D.Profiles.SphereDrift
public import Anderson2D.Profiles.SphereEnds
public import Anderson2D.Profiles.TestMartingale

/-!
# The initial bound for selected centres, (42.20)

On the experiment run on a clock grid, under the incident power estimate, the selected sphere
test at time `t` and twice the selected time integral of the centroid test are bounded by the
initial box excess, the selection probability, the angular cost and the martingale term.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Clock Anderson2D.Grid

section SEInfra
open Filter Topology

open Anderson2D.Transmission
open Filter Topology

private theorem is_se_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

private theorem is_se_chordVec_sub_sq (N : ℕ) (x y : ℝ × ℝ) :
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
  have e1 := is_se_chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := is_se_chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

private theorem is_se_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem is_se_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem is_se_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem is_se_ico_reflect {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (c - t) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_left]
  have h := hg.intervalIntegral_add_eq (c - T) 0
  rw [zero_add] at h
  rw [show c - 0 = c - T + T by ring]
  exact h

private theorem is_se_integrableOn (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem is_se_box_reflect (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h1 : ∀ a b, f (a + N, b) = f (a, b)) (h2 : ∀ a b, f (a, b + N) = f (a, b))
    (c : ℝ × ℝ) : ∫ x in torusBox N, f (c - x) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (c - x)) (torusBox N) :=
    is_se_integrableOn N (by fun_prop)
  have i2 := is_se_integrableOn N hf
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (c - (a, b))
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (c.1 - a, b) := by
        congr 1
        funext a
        exact is_se_ico_reflect hN (fun b => f (c.1 - a, b)) (fun b => h2 _ b) c.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) :=
        is_se_ico_reflect hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b))
          (fun a => by simp only [h1]) c.1

private theorem is_se_box_ae (N : ℕ) :
    torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
  rw [torusBox, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

private theorem is_se_continuous_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (N : ℕ) {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set (is_se_box_ae N)
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_Icc)

private theorem is_se_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : IsCompact ((Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) ×ˢ
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  exact (hF.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))

private theorem is_se_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have hc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 :=
    ((((is_se_continuous_chordVec N).comp continuous_fst).sub
      ((is_se_continuous_chordVec N).comp continuous_snd)).norm).pow 2
  have hden : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 :=
    continuous_const.mul ((continuous_const.add (hc.div_const _)).pow 2)
  have hne : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 ≠ 0 := fun p => by
    positivity
  exact continuous_const.mul (continuous_const.div hden hne)

private theorem is_se_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (is_se_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem is_se_lam_left (N : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ × ℝ) :
    Continuous fun y => sphereLam N s x y :=
  is_se_lam_cont' N hs continuous_const continuous_id

private theorem is_se_lam_right (N : ℕ) {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) :
    Continuous fun y => sphereLam N s y z :=
  is_se_lam_cont' N hs continuous_id continuous_const

private theorem is_se_lam_congr (N : ℕ) (s : ℝ) {x y x' y' : ℝ × ℝ}
    (h : ‖chordVec N x - chordVec N y‖ ^ 2 = ‖chordVec N x' - chordVec N y'‖ ^ 2) :
    sphereLam N s x y = sphereLam N s x' y' := by
  simp only [sphereLam, lamRaw, h]

private theorem is_se_measurableSet_box (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem is_se_kernel_comm (N : ℕ) [NeZero N] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x z : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N a x y * sphereLam N b y z =
      ∫ y in torusBox N, sphereLam N b x y * sphereLam N a y z := by
  have hf : Continuous fun y => sphereLam N a x y * sphereLam N b y z :=
    (is_se_lam_left N ha x).mul (is_se_lam_right N hb z)
  have hr := is_se_box_reflect N hf
    (fun c d => by simp only [sphereLam, lamRaw, is_se_chordVec_add_fst])
    (fun c d => by simp only [sphereLam, lamRaw, is_se_chordVec_add_snd]) (x + z)
  rw [← hr]
  refine setIntegral_congr_fun (is_se_measurableSet_box N) fun y _ => ?_
  rw [mul_comm]
  congr 1
  · apply is_se_lam_congr
    rw [is_se_chordVec_sub_sq N (x + z - y) z, is_se_chordVec_sub_sq N x y]
    congr 4
    abel
  · apply is_se_lam_congr
    rw [is_se_chordVec_sub_sq N x (x + z - y), is_se_chordVec_sub_sq N y z]
    congr 4
    abel

private theorem is_se_fubini (N : ℕ) {ψ u : ℝ × ℝ → ℝ} {K : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hψ : Continuous ψ) (hu : Continuous u) (hK : Continuous (Function.uncurry K)) :
    ∫ y in torusBox N, (∫ w in torusBox N, ψ w * K w y) * u y =
      ∫ w in torusBox N, ψ w * ∫ y in torusBox N, K w y * u y := by
  have h1 : ∀ y, (∫ w in torusBox N, ψ w * K w y) * u y =
      ∫ w in torusBox N, ψ w * (K w y * u y) := by
    intro y
    rw [← integral_mul_const]
    congr 1
    funext w
    ring
  have h2 : ∀ w, ψ w * ∫ y in torusBox N, K w y * u y =
      ∫ y in torusBox N, ψ w * (K w y * u y) := fun w => (integral_const_mul _ _).symm
  simp_rw [h1, h2]
  exact (is_se_swap N (F := fun w y => ψ w * (K w y * u y))
    ((hψ.comp continuous_fst).mul (hK.mul (hu.comp continuous_snd)))).symm

private theorem is_se_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact is_se_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine is_se_continuous_param N 
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      is_se_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop)
        (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem is_se_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) : 0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (is_se_measurableSet_box N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

private theorem is_se_kerP_comm (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (k : ℕ) (x z : ℝ × ℝ) :
    ∫ y in torusBox N, kerP N k x y * sphereLam N s y z =
      ∫ y in torusBox N, sphereLam N s x y * kerP N k y z := by
  induction k generalizing x z with
  | zero =>
    have := is_se_kernel_comm N (one_pos : (0 : ℝ) < 1) hs x z
    simpa only [kerP] using this
  | succ k ih =>
    have ha : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hPc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N k p.1 p.2 := is_se_kerP_cont N k
    have hu1 : Continuous fun y => sphereLam N s y z := is_se_lam_right N hs z
    have hu2 : Continuous fun y => kerP N k y z := hPc.comp (continuous_id.prodMk continuous_const)
    change ∫ y in torusBox N, (∫ w in torusBox N, sphereLam N (2 ^ (k + 1)) x w * kerP N k w y) *
        sphereLam N s y z =
      ∫ w in torusBox N, sphereLam N s x w *
        ∫ y in torusBox N, sphereLam N (2 ^ (k + 1)) w y * kerP N k y z
    generalize (2 : ℝ) ^ (k + 1) = a at ha ⊢
    rw [is_se_fubini N (is_se_lam_left N ha x) hu1 hPc]
    simp_rw [ih]
    have h1 := is_se_fubini N (ψ := fun w => sphereLam N a x w) (u := fun y => kerP N k y z)
      (K := fun w y => sphereLam N s w y) (is_se_lam_left N ha x) hu2 (is_se_lam_cont N hs)
    have h2 := is_se_fubini N (ψ := fun w => sphereLam N s x w) (u := fun y => kerP N k y z)
      (K := fun w y => sphereLam N a w y) (is_se_lam_left N hs x) hu2 (is_se_lam_cont N ha)
    rw [← h1]
    simp_rw [is_se_kernel_comm N ha hs x]
    exact h2

theorem is_se_convPrev_nonneg (N : ℕ) [NeZero N] {u : ℝ × ℝ → ℝ} (hu : ∀ y, 0 ≤ u y) (n : ℕ)
    (x : ℝ × ℝ) : 0 ≤ convPrev N n u x := by
  cases n with
  | zero => exact hu x
  | succ k =>
    exact setIntegral_nonneg (is_se_measurableSet_box N) fun y _ =>
      mul_nonneg (is_se_kerP_nonneg N k x y) (hu y)

theorem is_se_convPrev_mono (N : ℕ) [NeZero N] {u v : ℝ × ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (h : ∀ y, u y ≤ v y) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n u x ≤ convPrev N n v x := by
  cases n with
  | zero => exact h x
  | succ k =>
    have hl : Continuous fun y => kerP N k x y :=
      (is_se_kerP_cont N k).comp (continuous_const.prodMk continuous_id)
    exact setIntegral_mono (is_se_integrableOn N (hl.mul hu)) (is_se_integrableOn N (hl.mul hv))
      fun y => mul_le_mul_of_nonneg_left (h y) (is_se_kerP_nonneg N k x y)

section Meas

variable {α : Type*} [MeasurableSpace α]

private theorem is_se_meas_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) : Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul measurable_const ?_
  exact Finset.measurable_prod _ fun i _ => hM _ _

private theorem is_se_meas_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) : Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine Measurable.mul (is_se_meas_det M hM).inv ?_
  simp only [Matrix.adjugate_apply]
  refine is_se_meas_det _ fun a b => ?_
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a b

variable {N : ℕ} [NeZero N]

private theorem is_se_meas_scatMatrix (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
    (E : ℝ) (hH : ∀ i j, Measurable fun t => H t i j) (ha : ∀ x, Measurable fun t => a t x)
    (i j : Site N) : Measurable fun t => scatMatrix (H t) (a t) E 0 i j := by
  have hA : ∀ i j, Measurable fun t => scatArg (H t) (a t) E 0 i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
      have := hH i i
      have := ha i
      fun_prop
    · simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      have := hH i j
      fun_prop
  have hG := is_se_meas_inv _ hA
  simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, Matrix.one_apply]
  have hs : ∀ x, Measurable fun t => (((Real.sqrt (a t x) : ℝ)) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (ha x))
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    exact measurable_const.add (measurable_const.mul (((hs i).mul (hG i i)).mul (hs i)))
  · simp only [h, ite_false]
    exact measurable_const.add (measurable_const.mul (((hs i).mul (hG i j)).mul (hs j)))

end Meas

section Exp

open Anderson2D.Sampling Anderson2D.Clock Anderson2D.Grid

private theorem is_se_initial_meas (e : Experiment) (i j : Site e.N) :
    Measurable fun w : e.Sample => e.initial w i j :=
  is_se_meas_scatMatrix (fun w : e.Sample => torusHam e.N w.1) (fun w => w.2) e.cc.E
    (fun i j => by
      simp only [torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h
        simp only [ite_true]
        exact measurable_const.add ((measurable_pi_apply i).comp measurable_fst)
      · simp only [h, ite_false]
        exact measurable_const)
    (fun x => (measurable_pi_apply x).comp measurable_snd) i j

private theorem is_se_unitary_row {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ Matrix.unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

theorem is_se_alpha_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ Matrix.unitaryGroup ι ℂ) (x : ι) : scatAlpha S x ≤ 4 := by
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
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, is_se_unitary_row hS x, h2]
    _ = 4 := by norm_num

private theorem is_se_scat_unitary {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) :
    scatMatrix H a E 0 ∈ Matrix.unitaryGroup (Site N) ℂ := by
  by_cases hinv : IsUnit (scatArg H a E 0).det
  · exact scatMatrix_mem_unitaryGroup hH ha E hinv
  · have h0 : scatResolvent H a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hinv
    have : scatMatrix H a E 0 = 1 := by simp [scatMatrix, h0]
    rw [this]
    exact one_mem _

end Exp

section Exp2

open Anderson2D.Sampling Anderson2D.Clock Anderson2D.Grid

private theorem is_se_hopping_symm {N : ℕ} [NeZero N] :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

private theorem is_se_torusHam_symm {N : ℕ} [NeZero N] (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, is_se_hopping_symm, Matrix.diagonal_transpose]

private theorem is_se_initial_unitary (e : Experiment) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) :
    e.initial w ∈ Matrix.unitaryGroup (Site e.N) ℂ :=
  is_se_scat_unitary (is_se_torusHam_symm _) hw e.cc.E

private theorem is_se_alphaSum_le {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) : ∑ x, scatAlpha S x ≤ 4 * (N : ℝ) ^ 2 := by
  calc ∑ x, scatAlpha S x ≤ ∑ _x : Site N, (4 : ℝ) :=
        Finset.sum_le_sum fun x _ => is_se_alpha_le hS x
    _ = 4 * (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

end Exp2

end SEInfra

section TMInfra

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Grid

section Kernel

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem is_tm_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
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
private theorem is_tm_lam_cont {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := is_tm_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

omit [NeZero N] in
private theorem is_tm_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
private theorem is_tm_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

private theorem is_tm_lam_int2 {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [is_tm_lam_symm R x]
  exact sphereLam_integral N hR x

omit [NeZero N] in
theorem is_tm_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

omit [NeZero N] in
theorem is_tm_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

theorem is_tm_kerP (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := is_tm_box_finite N
  induction n with
  | zero =>
    refine ⟨(is_tm_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := is_tm_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using is_tm_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((is_tm_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (is_tm_box_meas N) fun y _ =>
          mul_nonneg (is_tm_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((is_tm_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (is_tm_lam_bound hR x y).1]
              exact (is_tm_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (is_tm_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (is_tm_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((is_tm_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (is_tm_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (is_tm_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (is_tm_lam_bound hR x y).1 (is_tm_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, is_tm_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((is_tm_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (is_tm_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (is_tm_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (is_tm_lam_bound hR x r.2).1 (is_tm_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact is_tm_lam_int2 hR x

theorem is_tm_kerP_left (n : ℕ) (z : ℝ × ℝ) : ∫ x in torusBox N, kerP N n x z = 1 := by
  have := is_tm_box_finite N
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    obtain ⟨hm, hb, -⟩ := is_tm_kerP (N := N) n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hint : Integrable (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
        (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((is_tm_lam_cont hR).measurable.mul
          (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      · change ‖sphereLam N (2 ^ (n + 1)) r.1 r.2 * kerP N n r.2 z‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (is_tm_lam_bound hR r.1 r.2).1
          (hb r.2 z).1)]
        exact mul_le_mul (is_tm_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
          (le_trans (is_tm_lam_bound hR r.1 r.2).1 (is_tm_lam_bound hR r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

end Kernel

section Dens

variable {N : ℕ} [NeZero N]

private theorem is_tm_ico_flip {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, f (c - t) = ∫ t in Set.Ico 0 T, f t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_left]
  have h := hf.intervalIntegral_add_eq (c - T) 0
  rw [zero_add] at h
  rw [sub_zero, show c = (c - T) + T by ring]
  rw [show c - T + T - T = c - T by ring]
  exact h

private theorem is_tm_ico_shift {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, f (t - c) = ∫ t in Set.Ico 0 T, f t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hf.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

omit [NeZero N] in
theorem is_tm_integrableOn_box {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : IntegrableOn f (torusBox N) := by
  have := is_tm_box_finite N
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

omit [NeZero N] in
theorem is_tm_box_flip {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (y - x)) (torusBox N) :=
    is_tm_integrableOn_box (hm.comp (measurable_const.sub measurable_id)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := is_tm_integrableOn_box hm hB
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
        exact is_tm_ico_flip hN (fun b => g (y.1 - a, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        is_tm_ico_flip hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

omit [NeZero N] in
theorem is_tm_box_shift {g : ℝ × ℝ → ℝ} (hm : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B)
    (h1 : ∀ x, g (x + ((N : ℝ), 0)) = g x) (h2 : ∀ x, g (x + (0, (N : ℝ))) = g x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = ∫ x in torusBox N, g x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => g (x - y)) (torusBox N) :=
    is_tm_integrableOn_box (hm.comp (measurable_id.sub measurable_const)) (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := is_tm_integrableOn_box hm hB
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
        exact is_tm_ico_shift hN (fun b => g (a - y.1, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        is_tm_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

omit [NeZero N] in
theorem is_tm_dens_abs {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) :
    |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
theorem is_tm_dens_flip {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (y - x) = 1 := by
  rw [is_tm_box_flip hg.meas (is_tm_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

omit [NeZero N] in
theorem is_tm_dens_shift {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = 1 := by
  rw [is_tm_box_shift hg.meas (is_tm_dens_abs hg) (fun x => (hg.periodic x).1)
    (fun x => (hg.periodic x).2) y]
  exact hg.mass

end Dens

section MartLayer

open Anderson2D.Clock ProbabilityTheory

variable {m n : ℕ}

private theorem is_tm_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

private theorem is_tm_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (is_tm_seed_meas (Nat.succ_le_of_lt h)))

private theorem is_tm_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    is_tm_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

private theorem is_tm_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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

private theorem is_tm_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => is_tm_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (is_tm_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (is_tm_coin_meas hij a (measurableSet_singleton true)).inter
    (is_tm_mem_rung_meas hij.le a).compl

theorem is_tm_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ n
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact g.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ n
    · rw [dite_eq_left hj]; exact g.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

theorem is_tm_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (is_tm_time_mono g (Nat.le_succ k))

private theorem is_tm_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, clockStep g k = clockTime g b - clockTime g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, clockStep]; ring

end MartLayer

section PhysState

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
private theorem is_tm_copyT_ge {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (Site N × Fin ncp))
    (x : Site N) : τ ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

private theorem is_tm_state_unitary {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {y : Site N × Fin ncp → ℝ} {E : ℝ}
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState H σ τ A y E)ᵀ = physCopyState H σ τ A y E := by
  have hH' : (physHam H σ A y)ᵀ = physHam H σ A y := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (hτ0.le.trans (is_tm_copyT_ge hτ1 A x))
  exact ⟨scatMatrix_mem_unitaryGroup hH' ha E hinv, scatMatrix_transpose hH' _ E 0⟩

end PhysState

section Func

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem is_tm_cRowE_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [cRowE, ← (variations_le hS X).1 a, rowEn]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : a = l
  · subst h; simp
  · simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, norm_sub_rev (X a) (X l)]

end Func

section Sph

private theorem is_tm_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := is_tm_chordVec_cont N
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

private theorem is_tm_state_cases {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det ∧
      physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ) ∨
      physCopyState H σ τ A y E = 1 := by
  by_cases hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det
  · exact Or.inl ⟨hinv, (is_tm_state_unitary hH hσ hτ0 hτ1 hinv).1⟩
  · refine Or.inr ?_
    rw [physCopyState, scatMatrix, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hinv]
    simp

end Dich

section Avg

variable {N : ℕ} [NeZero N] {ncp : ℕ}

private theorem is_tm_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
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

private theorem is_tm_bumpLaw_fin (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, -, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := by
    by_cases hw : w = 0
    · simp only [hw, div_zero]; exact integrable_zero _ _ _
    · exact (hi.comp_div hw).div_const w
  exact isFiniteMeasure_withDensity_ofReal hi'.2

private theorem is_tm_cell_fin (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) :
    IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have hb : ∀ w, IsFiniteMeasure (bumpLaw w) := is_tm_bumpLaw_fin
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

theorem is_tm_law_marks (e : Experiment) :
    ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := by
  have := is_tm_cell_fin e.χ e.M e.D₁ e.D₂ e.Db e.cc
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

theorem is_tm_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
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
    (is_tm_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (is_tm_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

end StateMeas

section WY

open Anderson2D.Clock

private theorem is_tm_torusHam_symm (N : ℕ) [NeZero N] (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  have h := physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)
  simpa [physHam] using h

end WY

section Joint

open Anderson2D.Clock

theorem is_tm_grid_meas2 (e : Experiment) {n : ℕ} {Z : Type*} [MeasurableSpace Z]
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
    (is_tm_y_meas k).mono (gridPast_le k) le_rfl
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
  have hm := gridPast_le k _ (is_tm_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

end Joint

section Energy

variable {N : ℕ} [NeZero N] {ncp : ℕ}

private theorem is_tm_sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

private theorem is_tm_copy_energy {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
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
    rw [is_tm_cRowE_eq hU]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [norm_sub_rev, hk, Finset.mul_sum]
  have h2 : ∑ a : CopyIdx (Site N) ncp, cRowE (copyMatrix τ A S)
      (fun c : CopyIdx (Site N) ncp => X c.1) a =
      ∑ k : Fin 5, dataEnergy (copyMatrix τ A S) (fun c : CopyIdx (Site N) ncp => X c.1 k) := by
    rw [Finset.sum_congr rfl fun a _ => h1 a, is_tm_sum_comm3]
    rfl
  have h3 : ∑ i, ∑ j, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 =
      ∑ k : Fin 5, dataEnergy S (fun i : Site N => X i k) := by
    unfold dataEnergy
    have : ∀ i j : Site N, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 =
        ∑ k : Fin 5, ‖S i j‖ ^ 2 * (X i k - X j k) ^ 2 := fun i j => by
      rw [hk, Finset.mul_sum]
    simp only [this]
    exact is_tm_sum_comm3 (fun i j k => ‖S i j‖ ^ 2 * (X i k - X j k) ^ 2)
  rw [h2, h3]
  exact Finset.sum_congr rfl fun k _ => dataEnergy_copyMatrix hτ0 hτ1.le hncp A S (fun i : Site N => X i k)

end Energy

section Energy2

variable {N : ℕ} [NeZero N] {ncp : ℕ}

theorem is_tm_siteVec_sq (N : ℕ) [NeZero N] (i k : Site N) :
    ‖siteVec N i - siteVec N k‖ ^ 2 = chordSq N i k := by
  simp only [siteVec, chordVec, siteEmb, chordSq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

end Energy2

section EnergyNode

open Anderson2D.Clock

theorem is_tm_state_unit' (e : Experiment) {w : e.Sample} (hσ : ∀ x, 0 ≤ w.2 x)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    e.state w A y' ∈ unitaryGroup (Site e.N) ℂ := by
  rcases is_tm_state_cases (is_tm_torusHam_symm e.N w.1) hσ hτ0 hτ1 (E := e.cc.E)
    (e.closed A) (y' ∘ e.lab) with ⟨-, h⟩ | h
  · exact h
  · show physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (y' ∘ e.lab) e.cc.E ∈ _
    rw [h]; exact one_mem _

end EnergyNode

section Final

open Anderson2D.Clock

theorem is_tm_steps_le {ng : ℕ} (gr : GridNodes ng) {T : ℝ} (hfit : clockTime gr ng = T)
    {j : ℕ} (hj : j ≤ ng) : ∑ k ∈ Finset.range j, clockStep gr k ≤ T := by
  have h0 : clockTime gr 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
  have := is_tm_sum_step gr (Nat.zero_le j)
  rw [← Finset.range_eq_Ico, h0, sub_zero] at this
  rw [this]
  exact hfit ▸ is_tm_time_mono gr hj

end Final

end TMInfra

section SDInfra

open Anderson2D.Transmission Anderson2D.Sampling

section Basic

open Anderson2D.Boundary Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable {N : ℕ} [NeZero N]

private theorem is_sd_scat_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (x y : Site N) :
    (scatMatrix H a E 0 - 1) x y = 2 * Complex.I * ((Real.sqrt (a x) : ℝ) : ℂ) *
      scatResolvent H a E 0 x y * ((Real.sqrt (a y) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

private theorem is_sd_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

private theorem is_sd_chordSq_nonneg (x y : Site N) : 0 ≤ chordSq N x y :=
  le_trans (by positivity) (chordSq_ge_torusDist x y)

private theorem is_sd_site_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ siteEnergy S i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (is_sd_chordSq_nonneg i j)

private theorem is_sd_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

private theorem is_sd_alpha_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖(S - 1) i j‖ ^ 2 = 2 * (1 - (S i i).re) := by
  have hrow := is_sd_row_sum hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) + (if i = j then 1 else 0) := by
    intro j
    rw [Matrix.sub_apply, Matrix.one_apply, Complex.sq_norm, Complex.sq_norm]
    by_cases h : i = j
    · simp only [h, ite_true, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    · simp [h]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
  ring

private theorem is_sd_site_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) :
    siteEnergy S i ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
  have hsum := is_sd_alpha_eq hS i
  have hdiam : ∀ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j ≤
      ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
    fun j => mul_le_mul_of_nonneg_left (chordSq_le_diam i j) (sq_nonneg _)
  calc siteEnergy S i ≤ ∑ j, ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
        Finset.sum_le_sum fun j _ => hdiam j
    _ = 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
        rw [← Finset.sum_mul, hsum]; ring

private theorem is_sd_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ‖S i i‖ ≤ 1 := by
  have hrow := is_sd_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

private theorem is_sd_closeMean_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ}
    (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) : ‖closeMean ν β b‖ ≤ 1 / (1 - ‖b‖) := by
  have hb' : ¬ ‖b‖ = 1 := hb.ne
  simp only [closeMean, hb', ↓reduceIte]
  have hpt : ∀ y, ‖closeGamma b (closePhase β y)‖ ≤ 1 / (1 - ‖b‖) := by
    intro y
    have hz := norm_closePhase hβ y
    have hden : 1 - ‖b‖ ≤ ‖1 - b * closePhase β y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (b * closePhase β y)
      rw [norm_one, norm_mul, hz, mul_one] at this
      linarith
    have hpos : 0 < 1 - ‖b‖ := by linarith
    rw [closeGamma, norm_div, hz]
    exact one_div_le_one_div_of_le hpos hden
  have := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hpt)
  rwa [probReal_univ, mul_one] at this

end Basic

section CopyFrac

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

private theorem is_sd_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) :
    openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem is_sd_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

private theorem is_sd_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyT τ A i :=
  add_nonneg hτ0 (mul_nonneg (is_sd_beta_nonneg hτ1) (Nat.cast_nonneg _))

private theorem is_sd_copyP_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (is_sd_beta_nonneg hτ1) (is_sd_copyT_nonneg hτ0 hτ1 A i)

private theorem is_sd_copyOmega_mem {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := is_sd_beta_nonneg hτ1
  have hn := Nat.cast_nonneg (α := ℝ) (openCount A i)
  have ht : 0 < copyT τ A i := by
    have := mul_nonneg hβ hn
    unfold copyT; linarith
  refine ⟨mul_nonneg hn (div_nonneg hβ ht.le), ?_⟩
  unfold copyOmega copyP
  rw [mul_div_assoc', div_le_one ht]
  unfold copyT
  linarith

private theorem is_sd_copyP_bounds (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have htβ : τ + copyBeta τ ncp ≤ copyT τ A i := by
    unfold copyT
    nlinarith
  have ht0 : 0 < copyT τ A i := by linarith
  refine ⟨div_pos hβ ht0, ?_⟩
  rw [copyP, div_lt_one ht0]; linarith

end CopyFrac

section Kernel

variable {N : ℕ} [NeZero N]

private theorem is_sd_conv_int (n : ℕ) {u : ℝ × ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, |u x| ≤ B) : ∫ x in torusBox N, convPrev N n u x = ∫ x in torusBox N, u x := by
  cases n with
  | zero => rfl
  | succ m =>
    have := is_tm_box_finite N
    obtain ⟨hm, hb, -⟩ := is_tm_kerP (N := N) m
    have hint : Integrable (Function.uncurry fun x y => kerP N m x y * u y)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N 1 ^ 2 * 4 * B) (ae_of_all _ fun r => ?_)
      · exact (hm.mul (hu.comp measurable_snd)).aestronglyMeasurable
      · change ‖kerP N m r.1 r.2 * u r.2‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb r.1 r.2).1]
        exact mul_le_mul (hb r.1 r.2).2 (hB r.2) (abs_nonneg _)
          ((hb r.1 r.2).1.trans (hb r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N, kerP N m x y * u y = _
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, is_tm_kerP_left, one_mul]

private theorem is_sd_conv_nonneg (n : ℕ) {u : ℝ × ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ × ℝ) :
    0 ≤ convPrev N n u x := by
  cases n with
  | zero => exact hu x
  | succ m =>
    exact setIntegral_nonneg (is_tm_box_meas N) fun y _ =>
      mul_nonneg ((is_tm_kerP (N := N) m).2.1 x y).1 (hu y)

end Kernel

section RowData

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem is_sd_cent_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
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
theorem is_sd_rowEn_nonneg {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
    0 ≤ rowEn W X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

omit [InnerProductSpace ℝ F] in
private theorem is_sd_rowEn_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) {X : ι → F} {B : ℝ}
    (hX : ∀ j k, ‖X j - X k‖ ^ 2 ≤ B) (i : ι) : rowEn W X i ≤ B * wAlpha W i := by
  unfold rowEn wAlpha
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hX i k) (hW i k)

end RowData

section SphereData

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem is_sd_test_cont (R : ℝ) (i : Site N) :
    Continuous fun x' => sphereTest N R x' i := by
  unfold sphereTest stereo
  have hc := is_tm_chordVec_cont N
  refine Continuous.smul (?_ : Continuous fun x' : ℝ × ℝ =>
    sphereC N R / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x')‖ ^ 2))
    ((PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp (continuous_pi fun k => ?_))
  · exact continuous_const.div (by fun_prop) fun _ => by positivity
  · split_ifs with hk
    · exact continuous_const.mul ((continuous_apply (⟨k, hk⟩ : Fin 4)).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)).comp (by fun_prop)))
    · fun_prop

private theorem is_sd_test_diff {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x' : ℝ × ℝ) (i j : Site N) :
    ‖sphereTest N R x' i - sphereTest N R x' j‖ ^ 2 ≤ 64 := by
  have hc := sphere_c_sq_le N hR hRN
  have h1 : ‖sphereTest N R x' i - sphereTest N R x' j‖ ≤ 2 * |sphereC N R| := by
    refine (norm_sub_le _ _).trans ?_
    unfold sphereTest
    rw [sphere_norm_stereo, sphere_norm_stereo]
    ring_nf
    exact le_rfl
  have h2 : (2 * |sphereC N R|) ^ 2 ≤ 64 := by
    rw [mul_pow, sq_abs]; linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

end SphereData

section Step

variable {N : ℕ} [NeZero N] {ncp : ℕ}

theorem is_sd_rowEn_cont (W : Site N → Site N → ℝ) (R : ℝ) (i : Site N) :
    Continuous fun x' => rowEn W (sphereTest N R x') i := by
  unfold rowEn
  have := fun j => is_sd_test_cont (N := N) R j
  fun_prop

theorem is_sd_rowCent_cont (W : Site N → Site N → ℝ) (R : ℝ) (i : Site N) :
    Continuous fun x' => ‖rowCent W (sphereTest N R x') i‖ ^ 2 := by
  unfold rowCent
  have := fun j => is_sd_test_cont (N := N) R j
  fun_prop

end Step

section Cost

variable {N : ℕ} [NeZero N]

private theorem is_sd_siteVec_dist (i j : Site N) :
    ‖siteVec N i - siteVec N j‖ ^ 2 = chordSq N i j := by
  simp only [siteVec, chordVec, siteEmb, chordSq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

omit [NeZero N] in
private theorem is_sd_intOn {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem is_sd_GL_le (S : Matrix (Site N) (Site N) ℂ) {η : Site N → ℝ}
    (hη : ∀ i, 0 ≤ η i) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) :
    cNorm1 N (testE (scatW S) η n) ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i, η i * siteEnergy S i := by
  obtain ⟨Cp, -, hpair⟩ := sphere_pair
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hu0 : ∀ x', 0 ≤ ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) x') i := fun x' =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hη i) (is_sd_rowEn_nonneg hW _ i)
  have huc : Continuous fun x' => ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) x') i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (is_sd_rowEn_cont _ _ i)
  have huB : ∀ x', |∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) x') i| ≤
      ∑ i, η i * (64 * wAlpha (scatW S) i) := fun x' => by
    rw [abs_of_nonneg (hu0 x')]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (is_sd_rowEn_le hW (is_sd_test_diff hR hn x') i) (hη i)
  unfold cNorm1
  have habs : ∀ x, |testE (scatW S) η n x| =
      convPrev N n (fun x' => ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) x') i) x :=
    fun x => abs_of_nonneg (is_sd_conv_nonneg n hu0 x)
  simp only [habs]
  rw [is_sd_conv_int n huc.measurable huB]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpc : ∀ i k, Continuous fun x' =>
      ‖sphereTest N (2 ^ n) x' i - sphereTest N (2 ^ n) x' k‖ ^ 2 := fun i k =>
    ((is_sd_test_cont _ i).sub (is_sd_test_cont _ k)).norm.pow 2
  rw [integral_finsetSum _ fun i _ => is_sd_intOn (f := fun x' =>
    η i * rowEn (scatW S) (sphereTest N (2 ^ n) x') i) (continuous_const.mul
      (is_sd_rowEn_cont _ _ i))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hη i)
  unfold rowEn siteEnergy
  rw [integral_finsetSum _ fun k _ => is_sd_intOn (f := fun x' => scatW S i k *
    ‖sphereTest N (2 ^ n) x' i - sphereTest N (2 ^ n) x' k‖ ^ 2) (continuous_const.mul (hpc i k))]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hW i k)
  have h := hpair N (2 ^ n) hR1 hn i k
  dsimp only at h
  rw [← is_sd_siteVec_dist]
  exact h.1.trans (min_le_left _ _)

end Cost

section Finite

open ProbabilityTheory Anderson2D.Boundary Anderson2D.Clock Anderson2D.Grid
  Anderson2D.Transmission.Resonant

private theorem is_sd_cond_finite {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    IsFiniteMeasure (ProbabilityTheory.cond μ s) := by
  refine ⟨?_⟩
  unfold ProbabilityTheory.cond
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ s) ⊤ with ht | ht
  · simp [ht]
  · rw [ENNReal.inv_mul_cancel h0 ht]
    exact ENNReal.one_lt_top

private theorem is_sd_bumpLaw_finite (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  have hint : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have : Integrable (fun y : ℝ => bumpF (y / w) / w) := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (hint.comp_div hw).div_const w
  unfold bumpLaw
  exact isFiniteMeasure_withDensity_ofReal this.hasFiniteIntegral

private theorem is_sd_gaussDens_integrable {ι : Type*} [Fintype ι] (M : ℝ) :
    Integrable (gaussDens (ι := ι) M) := by
  have := Integrable.fintype_prod (ι := ι) (μ := fun _ => (volume : Measure ℝ))
    (f := fun _ => gaussianPDFReal 0 (Real.toNNReal M⁻¹))
    (fun _ => integrable_gaussianPDFReal 0 _)
  exact this

private theorem is_sd_rnDeriv_integrable {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne

private theorem is_sd_stdCellLaw_finite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) : IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => is_sd_cond_finite _ _
  have : ∀ w, IsFiniteMeasure (bumpLaw w) := is_sd_bumpLaw_finite
  have hm : IsFiniteMeasure (cellMarked (cellSide M) D₁ D₂ Db cc) := by
    unfold cellMarked markedLaw markedPrior boundaryLaw
    infer_instance
  have hc : IsFiniteMeasure (cellCompleted (cellSide M) χ M D₁ D₂ Db cc) := by
    unfold cellCompleted totalShiftLaw
    have := is_sd_cond_finite ((Measure.pi fun k => shiftLaw χ (shiftCut M) (cc.b k)).map
      fun y => ∑ k, y k) {d | |d| ≤ totalCut M}
    infer_instance
  have h1 : Integrable (fun y => markProb M * markedDens (cellSide M) D₁ D₂ Db cc y) :=
    (is_sd_rnDeriv_integrable (cellMarked (cellSide M) D₁ D₂ Db cc) volume).const_mul _
  have h2 : Integrable (fun y => gaussDens M y - markProb M *
      completedDens (cellSide M) χ M D₁ D₂ Db cc y) :=
    (is_sd_gaussDens_integrable M).sub
      ((is_sd_rnDeriv_integrable (cellCompleted (cellSide M) χ M D₁ D₂ Db cc) volume).const_mul _)
  have := isFiniteMeasure_withDensity_ofReal h1.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal h2.hasFiniteIntegral
  unfold stdCellLaw cellLaw
  infer_instance

private theorem is_sd_law_finite (e : Experiment) : IsFiniteMeasure e.law := by
  have := is_sd_stdCellLaw_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  unfold Experiment.law stdExposed exposedLaw cellStateLaw
  infer_instance

end Finite

section Meas

variable {α : Type*} [MeasurableSpace α]

variable {N : ℕ} [NeZero N]

private theorem is_sd_meas_res (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
    (E : ℝ) (hH : ∀ i j, Measurable fun t => H t i j) (ha : ∀ x, Measurable fun t => a t x)
    (i j : Site N) : Measurable fun t => scatResolvent (H t) (a t) E 0 i j := by
  have hA : ∀ i j, Measurable fun t => scatArg (H t) (a t) E 0 i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
      have := hH i i
      have := ha i
      fun_prop
    · simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      have := hH i j
      fun_prop
  simp only [scatResolvent_eq]
  exact is_se_meas_inv _ hA i j

private theorem is_sd_meas_scat (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
    (E : ℝ) (hH : ∀ i j, Measurable fun t => H t i j) (ha : ∀ x, Measurable fun t => a t x)
    (i j : Site N) : Measurable fun t => scatMatrix (H t) (a t) E 0 i j := by
  have hG := is_sd_meas_res H a E hH ha
  have hs : ∀ x, Measurable fun t => (((Real.sqrt (a t x) : ℝ)) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (ha x))
  have e : ∀ t, scatMatrix (H t) (a t) E 0 i j = (1 : Matrix (Site N) (Site N) ℂ) i j +
      2 * Complex.I * ((Real.sqrt (a t i) : ℝ) : ℂ) * scatResolvent (H t) (a t) E 0 i j *
        ((Real.sqrt (a t j) : ℝ) : ℂ) := fun t => by
    rw [← is_sd_scat_sub_one, Matrix.sub_apply]; ring
  simp only [e]
  exact measurable_const.add (((measurable_const.mul (hs i)).mul (hG i j)).mul (hs j))

end Meas

section ExpMeas

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Experiment)

private theorem is_sd_ham_meas (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      physHam (torusHam e.N p.1.1) p.1.2 (e.closed A) (p.2 ∘ e.lab) i j := by
  simp only [physHam, torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    refine (measurable_const.add ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_fst))).add (Finset.measurable_sum _ fun k _ => ?_)
    simp only [Function.comp_apply]
    by_cases hc : (i, k) ∈ e.closed A
    · simp only [hc, ite_true]
      exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_pi_apply (e.lab (i, k))).comp measurable_snd)
    · simp only [hc, ite_false]
      exact measurable_const
  · simp only [h, ite_false]
    exact measurable_const

private theorem is_sd_abs_meas (A : Finset (Fin e.m)) (x : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => physAbsorb p.1.2 e.τ (e.closed A) x := by
  simp only [physAbsorb]
  exact ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul measurable_const

theorem is_sd_state_meas (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 i j :=
  is_sd_meas_scat _ _ e.cc.E (is_sd_ham_meas e A) (is_sd_abs_meas e A) i j

private theorem is_sd_site_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => siteEnergy (e.state p.1 A p.2) i := by
  unfold siteEnergy scatW
  simp only [Matrix.sub_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (((is_sd_state_meas e A i j).sub measurable_const).norm.pow_const 2).mul measurable_const

theorem is_sd_trans_meas (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) := by
  simp only [transEnergy_eq_sum_siteEnergy]
  exact Finset.measurable_sum _ fun i _ => is_sd_site_meas e A i

end ExpMeas

section Means

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Experiment) [IsProbabilityMeasure e.shift]

private theorem is_sd_cw_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have h1 : 0 ≤ 1 - Real.exp (-s) := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  positivity

private theorem is_sd_stateLaw_prob (A : Finset (Fin e.m)) :
    IsProbabilityMeasure (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  unfold stateLaw
  have : ∀ a : Fin e.m, IsProbabilityMeasure
      (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
    fun a => by split_ifs <;> infer_instance
  infer_instance

private theorem is_sd_meas_w {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) (A : Finset (Fin e.m)) :
    Measurable fun w => ∫ y, G w y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := is_sd_stateLaw_prob e A
  exact (StronglyMeasurable.integral_prod_right (f := fun w y => G w y)
    hm.stronglyMeasurable).measurable

omit [IsProbabilityMeasure e.shift] in
theorem is_sd_mean_nonneg {s : ℝ} (hs : 0 ≤ s)
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hG : ∀ w A y, 0 ≤ G w A y) :
    0 ≤ e.mean G s :=
  integral_nonneg fun w => Finset.sum_nonneg fun A _ =>
    mul_nonneg (is_sd_cw_nonneg e.m hs A) (integral_nonneg fun y => hG w A y)

private theorem is_sd_mean_sum (s : ℝ) {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    e.mean G s = ∑ A, clockWeight e.m s A *
      ∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law := by
  have := is_sd_law_finite e
  unfold Experiment.mean clockMix
  have hi : ∀ A, Integrable (fun w => ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A))
      e.law := fun A => by
    refine Integrable.of_bound (is_sd_meas_w e (hm A) A).aestronglyMeasurable B ?_
    filter_upwards [hb] with w hw
    have := is_sd_stateLaw_prob e A
    have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
      (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
    rwa [probReal_univ, mul_one] at h
  rw [integral_finsetSum _ fun A _ => (hi A).const_mul _]
  exact Finset.sum_congr rfl fun A _ => integral_const_mul _ _

private theorem is_sd_mean_cont {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) : Continuous fun s => e.mean G s := by
  simp only [is_sd_mean_sum e _ hm hb]
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ continuous_const
  unfold clockWeight
  fun_prop

end Means

section ExpPt

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Experiment)

private theorem is_sd_pp_ge {ι : Type*} [DecidableEq ι] {ncp : ℕ} (hncp : 0 < ncp) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast is_sd_openCount_le A i
  set t := copyT τ A i with htdef
  have hte : t = τ + copyBeta τ ncp * openCount A i := rfl
  have ht1 : t ≤ 1 := by
    rw [hte]; nlinarith
  have htβ : τ ≤ t - copyBeta τ ncp := by rw [hte]; nlinarith
  have ht0 : 0 < t := by linarith
  have hpe : copyP τ A i * (1 - copyP τ A i) = copyBeta τ ncp * (t - copyBeta τ ncp) / t ^ 2 := by
    unfold copyP
    rw [← htdef]
    field_simp
  rw [hpe, le_div_iff₀ (by positivity)]
  have h1 : t ^ 2 ≤ 1 := by nlinarith
  have h2 : copyBeta τ ncp * τ ≤ copyBeta τ ncp * (t - copyBeta τ ncp) :=
    mul_le_mul_of_nonneg_left htβ hβ.le
  nlinarith [mul_pos hβ hτ0]

end ExpPt

end SDInfra

section TRInfra

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section ExpScat

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem is_trx_scatArg_split (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) :
    scatArg H a E 0 = (H - E • (1 : Matrix (Site N) (Site N) ℝ)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ))) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [scatArg]; ring
  · simp [scatArg, h]

private theorem is_trx_realForm_im {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (hR : Rᵀ = R)
    (v : ι → ℂ) : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
  have h1 : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im =
      ∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2 : ∀ i j, (star (v j) * v i).im = -(star (v i) * v j).im := by
    intro i j; simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have h3 : ∑ i, ∑ j, R i j * (star (v i) * v j).im =
      -∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hR i) j; rw [Matrix.transpose_apply] at this; rw [h2, ← this]; ring
  rw [h1]; linarith

private theorem is_trx_diag_form_im {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (v : ι → ℂ) : (star v ⬝ᵥ (Matrix.diagonal d *ᵥ v)).im = ∑ x, (d x).im * ‖v x‖ ^ 2 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show star (v x) * (d x * v x) = d x * (star (v x) * v x) by ring, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add]

private theorem is_trx_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ∃ v : Site N → ℂ, v ≠ 0 ∧ scatArg H a E 0 *ᵥ v = 0 ∧ ∀ x, 0 < a x → v x = 0 := by
  rw [isUnit_iff_ne_zero, not_not] at h; obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, hMv, fun x hx => ?_⟩
  have hR : (H - E • (1 : Matrix (Site N) (Site N) ℝ))ᵀ = H - E • 1 := by
    rw [Matrix.transpose_sub, hH, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (star v ⬝ᵥ (scatArg H a E 0 *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [is_trx_scatArg_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    is_trx_realForm_im _ hR, is_trx_diag_form_im, zero_add] at h1
  have him : ∀ x, (-(Complex.I * (a x : ℂ))).im = -a x := fun x => by simp
  simp only [him] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset (Site N)), -a x * ‖v x‖ ^ 2 ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ha x)) (sq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1 x (Finset.mem_univ x)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · simpa using h

end ExpScat

section ExpBounds

variable {N : ℕ} [NeZero N]

private lemma is_tr_dich {ncp : ℕ} {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ' : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ' x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (E : ℝ)
    {A' : Finset (Site N × Fin ncp)} {y' : Site N × Fin ncp → ℝ}
    (h : ¬ IsUnit (scatArg (physHam H σ' A' y') (physAbsorb σ' τ A') E 0).det)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    ¬ IsUnit (scatArg (physHam H σ' A y) (physAbsorb σ' τ A) E 0).det := by
  have hpt : (physHam H σ' A' y')ᵀ = physHam H σ' A' y' := by
    simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have ha : ∀ x, 0 ≤ physAbsorb σ' τ A' x := fun x =>
    mul_nonneg (hσ x) (is_sd_copyT_nonneg hτ0.le hτ1 A' x)
  obtain ⟨v, hv, hMv, hva⟩ := is_trx_kernel hpt ha E h
  have hv0 : ∀ x, σ' x ≠ 0 → v x = 0 := by
    intro x hx
    have ht : 0 < copyT τ A' x := by
      have := mul_nonneg (is_sd_beta_nonneg (ncp := ncp) hτ1)
        (Nat.cast_nonneg (α := ℝ) (openCount A' x))
      unfold copyT; linarith
    exact hva x (mul_pos (lt_of_le_of_ne (hσ x) (Ne.symm hx)) ht)
  have hent : ∀ x x', scatArg (physHam H σ' A y) (physAbsorb σ' τ A) E 0 x x' * v x' =
      scatArg (physHam H σ' A' y') (physAbsorb σ' τ A') E 0 x x' * v x' := by
    intro x x'
    by_cases hxx : x = x'
    · subst hxx
      by_cases hx : σ' x = 0
      · simp [scatArg, physHam, physAbsorb, hx]
      · rw [hv0 x hx, mul_zero, mul_zero]
    · simp [scatArg, physHam, hxx]
  rw [isUnit_iff_ne_zero, not_not]; refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  funext x
  have := congrFun hMv x; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
  rw [← this]
  exact Finset.sum_congr rfl fun x' _ => hent x x'

end ExpBounds

section ExpGen

variable (e : Experiment)

private lemma is_tr_relabel (ν : Measure ℝ)
    (G : Finset e.Lab → (e.Lab → ℝ) → ℝ) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    ∑ a ∈ Aᶜ, ∫ z, (G (e.closed (insert a A)) ((Function.update y a z) ∘ e.lab) -
        G (e.closed A) (y ∘ e.lab)) ∂ν =
      physGen ν G (e.closed A) (y ∘ e.lab) := by
  unfold physGen
  refine Finset.sum_equiv e.lab.symm (fun a => ?_) (fun a _ => ?_)
  · simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and, Experiment.closed,
      Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  · simp only [Experiment.closed, Finset.map_insert, Equiv.coe_toEmbedding,
      Function.update_comp_equiv]

end ExpGen

end TRInfra

section Harnack

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Harnack inequality of `λ_R` in its second variable. -/
private theorem is_lam_harnack {R : ℝ} (hR : 0 < R) (y u v : ℝ × ℝ)
    (h : ‖chordVec N u - chordVec N v‖ ^ 2 ≤ 8 * R ^ 2) :
    sphereLam N R y u ≤ 289 * sphereLam N R y v := by
  unfold sphereLam lamRaw
  set a := ‖chordVec N y - chordVec N u‖ with ha
  set b := ‖chordVec N y - chordVec N v‖ with hb
  set c := ‖chordVec N u - chordVec N v‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have htri : b ≤ a + c := by
    have : chordVec N y - chordVec N v =
        (chordVec N y - chordVec N u) + (chordVec N u - chordVec N v) := by abel
    rw [hb, this]; exact norm_add_le _ _
  have hb0 : 0 ≤ b := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb2 : b ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (a - c)]
  have hR2 : 0 < R ^ 2 := by positivity
  set Pa := 1 + a ^ 2 / R ^ 2 with hPa
  set Pb := 1 + b ^ 2 / R ^ 2 with hPb
  have hPa1 : 1 ≤ Pa := le_add_of_nonneg_right (by positivity)
  have hPb1 : 1 ≤ Pb := le_add_of_nonneg_right (by positivity)
  have hPb17 : Pb ≤ 17 * Pa := by
    have h1 : b ^ 2 / R ^ 2 ≤ 2 * (a ^ 2 / R ^ 2) + 16 := by
      rw [div_le_iff₀ hR2]
      have : (2 * (a ^ 2 / R ^ 2) + 16) * R ^ 2 = 2 * a ^ 2 + 16 * R ^ 2 := by
        field_simp
      rw [this]; nlinarith
    have h2 : 0 ≤ a ^ 2 / R ^ 2 := by positivity
    rw [hPb, hPa]; nlinarith
  have hq : 0 ≤ Pb / Pa := by positivity
  have hq17 : Pb / Pa ≤ 17 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hsq : (Pb / Pa) ^ 2 ≤ 289 := by nlinarith
  have heq : 4 / (R ^ 2 * Pa ^ 2) = (Pb / Pa) ^ 2 * (4 / (R ^ 2 * Pb ^ 2)) := by
    field_simp
  have hpos : 0 ≤ 4 / (R ^ 2 * Pb ^ 2) := by positivity
  have h3 : 4 / (R ^ 2 * Pa ^ 2) ≤ 289 * (4 / (R ^ 2 * Pb ^ 2)) := by
    rw [heq]; exact mul_le_mul_of_nonneg_right hsq hpos
  calc sphereC N R ^ 2 * (4 / (R ^ 2 * Pa ^ 2)) ≤ sphereC N R ^ 2 * (289 * (4 / (R ^ 2 * Pb ^ 2))) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = 289 * (sphereC N R ^ 2 * (4 / (R ^ 2 * Pb ^ 2))) := by ring

/-- Harnack inequality of the kernels `P_n` in the second variable. -/
private theorem is_kerP_harnack (n : ℕ) (x u v : ℝ × ℝ)
    (h : ‖chordVec N u - chordVec N v‖ ^ 2 ≤ 8 * ((2 : ℝ) ^ n) ^ 2) :
    kerP N n x u ≤ 289 * kerP N n x v := by
  cases n with
  | zero =>
    have h' : ‖chordVec N u - chordVec N v‖ ^ 2 ≤ 8 * (1 : ℝ) ^ 2 := by simpa using h
    exact is_lam_harnack one_pos x u v h'
  | succ n =>
    have hs : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hK : ∀ z, kerP N (n + 1) x z =
        ∫ y in torusBox N, kerP N n x y * sphereLam N (2 ^ (n + 1)) y z := fun z => by
      rw [is_se_kerP_comm N hs n x z]; rfl
    rw [hK u, hK v, ← integral_const_mul]
    have hc1 : ∀ z, Continuous fun y => kerP N n x y * sphereLam N (2 ^ (n + 1)) y z := fun z =>
      ((is_se_kerP_cont N n).comp (continuous_const.prodMk continuous_id)).mul
        (is_se_lam_right N hs z)
    refine setIntegral_mono_on ?_ ?_ (is_se_measurableSet_box N) fun y _ => ?_
    · exact is_se_integrableOn N (hc1 u)
    · exact is_se_integrableOn N ((hc1 v).const_mul 289)
    · have hk := is_se_kerP_nonneg N n x y
      have h2 := is_lam_harnack hs y u v h
      calc kerP N n x y * sphereLam N (2 ^ (n + 1)) y u
          ≤ kerP N n x y * (289 * sphereLam N (2 ^ (n + 1)) y v) :=
            mul_le_mul_of_nonneg_left h2 hk
        _ = 289 * (kerP N n x y * sphereLam N (2 ^ (n + 1)) y v) := by ring

end Harnack

section Lattice

variable {N : ℕ} [NeZero N]

/-- The chord coordinates of two points at coordinate distance at most `1` are within `√8`. -/
private theorem is_cell_chord {u v : ℝ × ℝ} (h1 : |u.1 - v.1| ≤ 1) (h2 : |u.2 - v.2| ≤ 1) :
    ‖chordVec N u - chordVec N v‖ ^ 2 ≤ 8 := by
  have key : ∀ a b : ℝ, (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 ≤
      (a - b) ^ 2 := by
    intro a b
    rw [is_se_chord_pair]
    have := Real.one_sub_sq_div_two_le_cos (x := a - b)
    nlinarith [Real.sin_sq_add_cos_sq (a - b)]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpi := Real.pi_pos
  have k1 := key (2 * Real.pi * u.1 / N) (2 * Real.pi * v.1 / N)
  have k2 := key (2 * Real.pi * u.2 / N) (2 * Real.pi * v.2 / N)
  have e1 : (2 * Real.pi * u.1 / N - 2 * Real.pi * v.1 / N) ^ 2 =
      (2 * Real.pi / N) ^ 2 * (u.1 - v.1) ^ 2 := by ring
  have e2 : (2 * Real.pi * u.2 / N - 2 * Real.pi * v.2 / N) ^ 2 =
      (2 * Real.pi / N) ^ 2 * (u.2 - v.2) ^ 2 := by ring
  rw [e1] at k1
  rw [e2] at k2
  have s1 : (u.1 - v.1) ^ 2 ≤ 1 := by
    have := sq_abs (u.1 - v.1)
    nlinarith [abs_nonneg (u.1 - v.1)]
  have s2 : (u.2 - v.2) ^ 2 ≤ 1 := by
    have := sq_abs (u.2 - v.2)
    nlinarith [abs_nonneg (u.2 - v.2)]
  have hc : (N / Real.pi) ^ 2 * (2 * Real.pi / N) ^ 2 = 4 := by
    field_simp; norm_num
  have hexp : ‖chordVec N u - chordVec N v‖ ^ 2 = (N / Real.pi) ^ 2 *
      (((Real.cos (2 * Real.pi * u.1 / N) - Real.cos (2 * Real.pi * v.1 / N)) ^ 2 +
        (Real.sin (2 * Real.pi * u.1 / N) - Real.sin (2 * Real.pi * v.1 / N)) ^ 2) +
      ((Real.cos (2 * Real.pi * u.2 / N) - Real.cos (2 * Real.pi * v.2 / N)) ^ 2 +
        (Real.sin (2 * Real.pi * u.2 / N) - Real.sin (2 * Real.pi * v.2 / N)) ^ 2)) := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hexp]
  have hle := mul_le_mul_of_nonneg_left (add_le_add k1 k2) (sq_nonneg ((N : ℝ) / Real.pi))
  have hfin : (N / Real.pi) ^ 2 * ((2 * Real.pi / N) ^ 2 * (u.1 - v.1) ^ 2 +
      (2 * Real.pi / N) ^ 2 * (u.2 - v.2) ^ 2) = 4 * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
    rw [← hc]; ring
  rw [hfin] at hle
  linarith

/-- The unit cell `[a, a + 1) × [b, b + 1)` of a site `(a, b)`. -/
def initial_cell (N : ℕ) [NeZero N] (z : Site N) : Set (ℝ × ℝ) :=
  Set.Ico (z.1.val : ℝ) (z.1.val + 1) ×ˢ Set.Ico (z.2.val : ℝ) (z.2.val + 1)

private theorem is_cell_meas (z : Site N) : MeasurableSet (initial_cell N z) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem is_cell_vol (z : Site N) : volume.real (initial_cell N z) = 1 := by
  unfold initial_cell
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

private theorem is_cell_disj {z z' : Site N} (h : z ≠ z') : Disjoint (initial_cell N z) (initial_cell N z') := by
  rw [Set.disjoint_left]
  intro u hu hu'
  apply h
  have hv : ∀ a b : ZMod N, u.1 ∈ Set.Ico (a.val : ℝ) (a.val + 1) →
      u.1 ∈ Set.Ico (b.val : ℝ) (b.val + 1) → a = b := by
    intro a b ha hb
    have h1 : a.val = b.val := by
      have e1 : ⌊u.1⌋₊ = a.val := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) ha.1)]
        exact ⟨ha.1, ha.2⟩
      have e2 : ⌊u.1⌋₊ = b.val := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hb.1)]
        exact ⟨hb.1, hb.2⟩
      rw [← e1, e2]
    exact ZMod.val_injective N h1
  have hw : ∀ a b : ZMod N, u.2 ∈ Set.Ico (a.val : ℝ) (a.val + 1) →
      u.2 ∈ Set.Ico (b.val : ℝ) (b.val + 1) → a = b := by
    intro a b ha hb
    have h1 : a.val = b.val := by
      have e1 : ⌊u.2⌋₊ = a.val := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) ha.1)]
        exact ⟨ha.1, ha.2⟩
      have e2 : ⌊u.2⌋₊ = b.val := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hb.1)]
        exact ⟨hb.1, hb.2⟩
      rw [← e1, e2]
    exact ZMod.val_injective N h1
  exact Prod.ext (hv _ _ hu.1 hu'.1) (hw _ _ hu.2 hu'.2)

private theorem is_cell_union : (⋃ z ∈ (Finset.univ : Finset (Site N)), initial_cell N z) = torusBox N := by
  ext u
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, torusBox, Set.mem_prod,
    Set.mem_Ico]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have a1 : z.1.val < N := ZMod.val_lt _
    have a2 : z.2.val < N := ZMod.val_lt _
    have b1 : (z.1.val : ℝ) + 1 ≤ N := by exact_mod_cast a1
    have b2 : (z.2.val : ℝ) + 1 ≤ N := by exact_mod_cast a2
    exact ⟨⟨le_trans (Nat.cast_nonneg _) h1, lt_of_lt_of_le h2 b1⟩,
      ⟨le_trans (Nat.cast_nonneg _) h3, lt_of_lt_of_le h4 b2⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have a1 : ⌊u.1⌋₊ < N := (Nat.floor_lt h1).2 h2
    have a2 : ⌊u.2⌋₊ < N := (Nat.floor_lt h3).2 h4
    refine ⟨((⌊u.1⌋₊ : ℕ) , (⌊u.2⌋₊ : ℕ)), ?_⟩
    have v1 : ((⌊u.1⌋₊ : ZMod N)).val = ⌊u.1⌋₊ := ZMod.val_natCast_of_lt a1
    have v2 : ((⌊u.2⌋₊ : ZMod N)).val = ⌊u.2⌋₊ := ZMod.val_natCast_of_lt a2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show ((((⌊u.1⌋₊ : ℕ) : ZMod N)).val : ℝ) ≤ u.1
      rw [v1]; exact Nat.floor_le h1
    · show u.1 < ((((⌊u.1⌋₊ : ℕ) : ZMod N)).val : ℝ) + 1
      rw [v1]; exact Nat.lt_floor_add_one _
    · show ((((⌊u.2⌋₊ : ℕ) : ZMod N)).val : ℝ) ≤ u.2
      rw [v2]; exact Nat.floor_le h3
    · show u.2 < ((((⌊u.2⌋₊ : ℕ) : ZMod N)).val : ℝ) + 1
      rw [v2]; exact Nat.lt_floor_add_one _

/-- The mass of `P_n(x, ·)` over the sites is at most `289`, by comparison with the unit cells. -/
private theorem is_sum_kerP (n : ℕ) (x : ℝ × ℝ) : ∑ z : Site N, kerP N n x (siteEmb z) ≤ 289 := by
  have hcont : Continuous fun u => kerP N n x u :=
    (is_se_kerP_cont N n).comp (continuous_const.prodMk continuous_id)
  have hint : ∀ z : Site N, IntegrableOn (fun u => kerP N n x u) (initial_cell N z) := fun z => by
    refine (is_se_integrableOn N hcont).mono_set ?_
    intro u hu
    have := is_cell_union (N := N)
    rw [← this]
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨z, hu⟩
  have hcell : ∀ z : Site N, kerP N n x (siteEmb z) ≤ 289 * ∫ u in initial_cell N z, kerP N n x u := by
    intro z
    have h1 : ∫ u in initial_cell N z, kerP N n x (siteEmb z) = kerP N n x (siteEmb z) := by
      rw [setIntegral_const, is_cell_vol]; simp
    rw [← h1, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_const (by simp [initial_cell, Measure.volume_eq_prod,
      Measure.prod_prod])) ((hint z).const_mul 289) (is_cell_meas z) fun u hu => ?_
    refine is_kerP_harnack n x (siteEmb z) u ?_
    have hc := is_cell_chord (N := N) (u := siteEmb z) (v := u) (by
      simp only [siteEmb]
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.1.1])]
      linarith [hu.1.2]) (by
      simp only [siteEmb]
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2.1])]
      linarith [hu.2.2])
    have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    nlinarith
  calc ∑ z : Site N, kerP N n x (siteEmb z)
      ≤ ∑ z : Site N, 289 * ∫ u in initial_cell N z, kerP N n x u := Finset.sum_le_sum fun z _ => hcell z
    _ = 289 * ∑ z : Site N, ∫ u in initial_cell N z, kerP N n x u := by rw [Finset.mul_sum]
    _ = 289 * ∫ u in torusBox N, kerP N n x u := by
        rw [← is_cell_union (N := N), integral_biUnion_finset Finset.univ (fun z _ => is_cell_meas z)
          (fun z _ z' _ h => is_cell_disj h) fun z _ => hint z]
    _ = 289 := by rw [(is_tm_kerP (N := N) n).2.2 x, mul_one]

end Lattice

section Boxes

variable {N : ℕ} [NeZero N]

/-- Each site lies in exactly `l²` lattice squares of side `l ≤ N`. -/
private theorem is_box_count {l : ℕ} (hl : l ≤ N) (f : Site N → ℝ) :
    ∑ z : Site N, ∑ j ∈ boxSq N l z, f j = (l : ℝ) ^ 2 * ∑ j, f j := by
  have hinj : ∀ z : Site N, Set.InjOn
      (fun p : ℕ × ℕ => (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)))
      (↑(Finset.range l ×ˢ Finset.range l)) := by
    intro z p hp q hq hpq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
    have h1 : (p.1 : ZMod N) = (q.1 : ZMod N) := add_left_cancel (Prod.ext_iff.1 hpq).1
    have h2 : (p.2 : ZMod N) = (q.2 : ZMod N) := add_left_cancel (Prod.ext_iff.1 hpq).2
    have e1 : p.1 = q.1 := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (hp.1.trans_le hl),
        ZMod.val_natCast_of_lt (hq.1.trans_le hl)] at this
    have e2 : p.2 = q.2 := by
      have := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (hp.2.trans_le hl),
        ZMod.val_natCast_of_lt (hq.2.trans_le hl)] at this
    exact Prod.ext e1 e2
  have h1 : ∀ z : Site N, ∑ j ∈ boxSq N l z, f j =
      ∑ p ∈ Finset.range l ×ˢ Finset.range l, f (z + ((p.1 : ZMod N), (p.2 : ZMod N))) := by
    intro z
    unfold boxSq
    rw [Finset.sum_image (hinj z)]
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p : ℕ × ℕ, ∑ z : Site N, f (z + ((p.1 : ZMod N), (p.2 : ZMod N))) = ∑ j, f j :=
    fun p => Fintype.sum_equiv (Equiv.addRight ((p.1 : ZMod N), (p.2 : ZMod N))) _ _
      (fun z => rfl)
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- A site of the square of side `l` at `z` is within torus distance `l − 1` of `z`. -/
private theorem is_box_dist {l : ℕ} {z j : Site N} (hj : j ∈ boxSq N l z) :
    (torusDist j z : ℝ) ≤ l - 1 := by
  unfold boxSq at hj
  rw [Finset.mem_image] at hj
  obtain ⟨p, hp, rfl⟩ := hj
  simp only [Finset.mem_product, Finset.mem_range] at hp
  have hc : ∀ (a : ZMod N) (q : ℕ), q < l → (cyclicDist (a + (q : ZMod N)) a : ℝ) ≤ l - 1 := by
    intro a q hq
    unfold cyclicDist
    have h1 : (min ((a + (q : ZMod N)) - a).val (a - (a + (q : ZMod N))).val : ℕ) ≤ q := by
      refine (min_le_left _ _).trans ?_
      rw [add_sub_cancel_left, ZMod.val_natCast]
      exact Nat.mod_le _ _
    have h2 : ((min ((a + (q : ZMod N)) - a).val (a - (a + (q : ZMod N))).val : ℕ) : ℝ) ≤ q :=
      by exact_mod_cast h1
    have h3 : (q : ℝ) ≤ l - 1 := by
      have : q + 1 ≤ l := hq
      have : (q : ℝ) + 1 ≤ l := by exact_mod_cast this
      linarith
    linarith
  unfold torusDist
  have e1 := hc z.1 p.1 hp.1
  have e2 := hc z.2 p.2 hp.2
  simp only [Nat.cast_max]
  exact max_le e1 e2

/-- Harnack inequality of `P_n(x, ·)` on a lattice square of side `l ≤ 2^n`. -/
private theorem is_box_harnack {l n : ℕ} (hl1 : 1 ≤ l) (hln : (l : ℝ) ≤ 2 ^ n) (x : ℝ × ℝ)
    {z j : Site N} (hj : j ∈ boxSq N l z) :
    kerP N n x (siteEmb j) ≤ 289 * kerP N n x (siteEmb z) := by
  refine is_kerP_harnack n x _ _ ?_
  have h1 := is_box_dist hj
  have h0 : (0 : ℝ) ≤ torusDist j z := Nat.cast_nonneg _
  have h2 := chordSq_le_torusDist (N := N) j z
  have h3 : ‖chordVec N (siteEmb j) - chordVec N (siteEmb z)‖ ^ 2 = chordSq N j z :=
    is_tm_siteVec_sq N j z
  rw [h3]
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have h4 : (torusDist j z : ℝ) ≤ 2 ^ n := by linarith
  have h5 : (torusDist j z : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ h0 h4 2
  linarith

/-- The kernel-weighted site sum is dominated by the kernel-weighted box averages. -/
private theorem is_init_sum {l n : ℕ} (hl1 : 1 ≤ l) (hlN : l ≤ N) (hln : (l : ℝ) ≤ 2 ^ n)
    (d : Site N → ℝ) (hd : ∀ j, 0 ≤ d j) (x : ℝ × ℝ) :
    ∑ j, kerP N n x (siteEmb j) * d j ≤
      289 * ∑ z, kerP N n x (siteEmb z) * boxAvg N l d z := by
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    positivity
  have hc := is_box_count hlN (fun j => kerP N n x (siteEmb j) * d j)
  have h1 : ∑ z : Site N, ∑ j ∈ boxSq N l z, kerP N n x (siteEmb j) * d j ≤
      ∑ z : Site N, ∑ j ∈ boxSq N l z, 289 * kerP N n x (siteEmb z) * d j :=
    Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (is_box_harnack hl1 hln x hj) (hd j)
  have h2 : ∑ z : Site N, ∑ j ∈ boxSq N l z, 289 * kerP N n x (siteEmb z) * d j =
      (l : ℝ) ^ 2 * (289 * ∑ z, kerP N n x (siteEmb z) * boxAvg N l d z) := by
    unfold boxAvg
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
    field_simp
  rw [hc, h2] at h1
  exact le_of_mul_le_mul_left h1 hl

/-- The initial bound of the sphere test at a unitary symmetric state, pointwise in `x`. -/
private theorem is_Q_upper {S : Matrix (Site N) (Site N) ℂ} (hsym : Sᵀ = S) {l n : ℕ} (hl1 : 1 ≤ l)
    (hlN : l ≤ N) (hln : (l : ℝ) ≤ 2 ^ n) {c : ℝ} (hc : 0 ≤ c) (x : ℝ × ℝ) :
    testQ (scatW S) n x ≤ 289 * 289 * c + 289 * ∑ z, kerP N n x (siteEmb z) *
      max (boxAvg N l (siteEnergy S) z - c) 0 := by
  have hW : ∀ i k, 0 ≤ scatW S i k := fun i k => by unfold scatW; positivity
  have hWs : ∀ i k, scatW S i k = scatW S k i := fun i k => by
    unfold scatW
    have := congrFun (congrFun hsym k) i
    simp only [Matrix.transpose_apply] at this
    simp only [Matrix.sub_apply, Matrix.one_apply]
    rw [show (if i = k then (1 : ℂ) else 0) = if k = i then 1 else 0 by simp [eq_comm]]
    rw [← this]
  have hup := (sphere_upper (scatW S) hW hWs n x).2
  have hd : ∀ j, 0 ≤ siteEnergy S j := fun j => by
    unfold siteEnergy
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (by rw [← is_tm_siteVec_sq]; positivity)
  have h1 : ∑ j, kerP N n x (siteEmb j) * rowEn (scatW S) (siteVec N) j =
      ∑ j, kerP N n x (siteEmb j) * siteEnergy S j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [siteEnergy_eq_rowEn]
  rw [h1] at hup
  have h2 := is_init_sum hl1 hlN hln (siteEnergy S) hd x
  have hP : ∀ z : Site N, 0 ≤ kerP N n x (siteEmb z) := fun z => is_se_kerP_nonneg N n x _
  have h3 : ∑ z : Site N, kerP N n x (siteEmb z) * boxAvg N l (siteEnergy S) z ≤
      c * (∑ z : Site N, kerP N n x (siteEmb z)) +
        ∑ z : Site N, kerP N n x (siteEmb z) * max (boxAvg N l (siteEnergy S) z - c) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z (_ : z ∈ (Finset.univ : Finset (Site N))) => ?_
    have := le_max_left (boxAvg N l (siteEnergy S) z - c) 0
    nlinarith [hP z]
  have h4 := is_sum_kerP (N := N) n x
  have h5 : c * ∑ z : Site N, kerP N n x (siteEmb z) ≤ c * 289 := mul_le_mul_of_nonneg_left h4 hc
  nlinarith

end Boxes

section Meas

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

theorem is_conv_meas (n : ℕ) {u : X → ℝ × ℝ → ℝ}
    (hu : Measurable fun p : X × (ℝ × ℝ) => u p.1 p.2) :
    Measurable fun p : X × (ℝ × ℝ) => convPrev N n (u p.1) p.2 := by
  cases n with
  | zero => exact hu
  | succ n =>
    have hF : Measurable fun r : (X × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n r.1.2 r.2 * u r.1.1 r.2 :=
      ((is_tm_kerP (N := N) n).1.comp (measurable_fst.snd.prodMk measurable_snd)).mul
        (hu.comp (measurable_fst.fst.prodMk measurable_snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

theorem is_W_meas {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k)
    (i k : Site N) : Measurable fun a => scatW (S a) i k := by
  simp only [scatW, Matrix.sub_apply]
  exact ((hS i k).sub measurable_const).norm.pow_const 2

theorem is_rowEn_meas {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k)
    (R : ℝ) (i : Site N) :
    Measurable fun p : X × (ℝ × ℝ) => rowEn (scatW (S p.1)) (sphereTest N R p.2) i := by
  unfold rowEn
  refine Finset.measurable_sum _ fun k _ => ?_
  have hc : Continuous fun y : ℝ × ℝ => ‖sphereTest N R y i - sphereTest N R y k‖ ^ 2 :=
    ((is_tm_sphereTest_cont N R i).sub (is_tm_sphereTest_cont N R k)).norm.pow 2
  exact ((is_W_meas hS i k).comp measurable_fst).mul (hc.measurable.comp measurable_snd)

theorem is_rowZ_meas {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k)
    (R : ℝ) (i : Site N) :
    Measurable fun p : X × (ℝ × ℝ) => rowZ (scatW (S p.1)) (sphereTest N R p.2) i := by
  unfold rowZ
  refine Measurable.div ?_ ?_
  · unfold rowCent
    refine (Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2
    exact ((is_W_meas hS i k).comp measurable_fst).smul
      (((is_tm_sphereTest_cont N R k).sub (is_tm_sphereTest_cont N R i)).measurable.comp measurable_snd)
  · unfold wAlpha
    exact Finset.measurable_sum _ fun k _ => (is_W_meas hS i k).comp measurable_fst

theorem is_Q_meas {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k)
    (n : ℕ) : Measurable fun p : X × (ℝ × ℝ) => testQ (scatW (S p.1)) n p.2 :=
  is_conv_meas n (u := fun a y => ∑ i, rowEn (scatW (S a)) (sphereTest N (2 ^ n) y) i)
    (Finset.measurable_sum _ fun i _ => is_rowEn_meas hS _ i)

theorem is_Z_meas {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k)
    (n : ℕ) :
    Measurable fun p : X × (ℝ × ℝ) => testZ (scatW (S p.1)) Finset.univ n p.2 :=
  is_conv_meas n (u := fun a y => ∑ i ∈ Finset.univ, rowZ (scatW (S a)) (sphereTest N (2 ^ n) y) i)
    (Finset.measurable_sum _ fun i _ => is_rowZ_meas hS _ i)

theorem is_E_meas {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k)
    {η : X → Site N → ℝ} (hη : ∀ i, Measurable fun a => η a i) (n : ℕ) :
    Measurable fun p : X × (ℝ × ℝ) => testE (scatW (S p.1)) (η p.1) n p.2 :=
  is_conv_meas n (u := fun a y => ∑ i, η a i * rowEn (scatW (S a)) (sphereTest N (2 ^ n) y) i)
    (Finset.measurable_sum _ fun i _ => ((hη i).comp measurable_fst).mul (is_rowEn_meas hS _ i))

/-- `∫_{x ∈ box} g(y₀ − x) F(a, x)` is measurable in `(y₀, a)`. -/
theorem is_gint_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) {F : X → ℝ × ℝ → ℝ}
    (hF : Measurable fun p : X × (ℝ × ℝ) => F p.1 p.2) :
    Measurable fun q : (ℝ × ℝ) × X => ∫ x in torusBox N, g (q.1 - x) * F q.2 x := by
  have hG : Measurable fun r : ((ℝ × ℝ) × X) × (ℝ × ℝ) => g (r.1.1 - r.2) * F r.1.2 r.2 :=
    (hg.comp (measurable_fst.fst.sub measurable_snd)).mul
      (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (hG.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (torusBox N))).measurable

private theorem is_cNorm1_meas {F : X → ℝ × ℝ → ℝ} (hF : Measurable fun p : X × (ℝ × ℝ) => F p.1 p.2) :
    Measurable fun a : X => cNorm1 N (F a) := by
  unfold cNorm1
  refine measurable_const.mul ?_
  have hG : Measurable fun r : X × (ℝ × ℝ) => |F r.1 r.2| := continuous_abs.measurable.comp hF
  exact (hG.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (torusBox N))).measurable

omit [NeZero N] in
theorem is_convPrev_const (n : ℕ) [NeZero N] (c : ℝ) (x : ℝ × ℝ) :
    convPrev N n (fun _ => c) x = c := by
  cases n with
  | zero => rfl
  | succ n =>
    change ∫ y in torusBox N, kerP N n x y * c = c
    rw [integral_mul_const, (is_tm_kerP (N := N) n).2.2 x, one_mul]

theorem is_rowEn_le {S : Matrix (Site N) (Site N) ℂ} {R : ℝ} (hR : 0 < R) (hRN : R ≤ N)
    (y : ℝ × ℝ) (i : Site N) :
    rowEn (scatW S) (sphereTest N R y) i ≤ 64 * scatAlpha S i :=
  is_sd_rowEn_le (fun j k => sq_nonneg _) (fun j k => is_tm_sphere_dist hR hRN y j k) i

theorem is_rowZ_nonneg_le {S : Matrix (Site N) (Site N) ℂ} (R : ℝ) (y : ℝ × ℝ) (i : Site N) :
    0 ≤ rowZ (scatW S) (sphereTest N R y) i ∧
      rowZ (scatW S) (sphereTest N R y) i ≤ rowEn (scatW S) (sphereTest N R y) i := by
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hα : 0 ≤ wAlpha (scatW S) i := Finset.sum_nonneg fun k _ => hW i k
  have hE := is_sd_rowEn_nonneg hW (sphereTest N R y) i
  unfold rowZ
  refine ⟨div_nonneg (sq_nonneg _) hα, ?_⟩
  rcases hα.eq_or_lt with h | h
  · rw [← h, div_zero]; exact hE
  · rw [div_le_iff₀ h]
    have := is_sd_cent_le hW (sphereTest N R y) i
    linarith

theorem is_Q_bound {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ N) (x : ℝ × ℝ) :
    0 ≤ testQ (scatW S) n x ∧ testQ (scatW S) n x ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hu0 : ∀ y, 0 ≤ ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i := fun y =>
    Finset.sum_nonneg fun i _ => is_sd_rowEn_nonneg hW _ i
  refine ⟨is_se_convPrev_nonneg N hu0 n x, ?_⟩
  have hb : ∀ y, ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 := fun y => by
    calc ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤ ∑ i, 64 * scatAlpha S i :=
          Finset.sum_le_sum fun i _ => is_rowEn_le hR hn y i
      _ = 64 * ∑ i, scatAlpha S i := by rw [Finset.mul_sum]
      _ ≤ 64 * (4 * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (is_se_alphaSum_le hS) (by norm_num)
      _ = 256 * (N : ℝ) ^ 2 := by ring
  have huc : Continuous fun y => ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
    continuous_finsetSum _ fun i _ => is_sd_rowEn_cont _ _ i
  have := is_se_convPrev_mono N huc continuous_const hb n x
  rwa [is_convPrev_const] at this

theorem is_Z_bound {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ N) (x : ℝ × ℝ) :
    0 ≤ testZ (scatW S) Finset.univ n x ∧ testZ (scatW S) Finset.univ n x ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hu0 : ∀ y, 0 ≤ ∑ i ∈ Finset.univ, rowZ (scatW S) (sphereTest N (2 ^ n) y) i := fun y =>
    Finset.sum_nonneg fun i _ => (is_rowZ_nonneg_le _ y i).1
  refine ⟨is_se_convPrev_nonneg N hu0 n x, ?_⟩
  have hb : ∀ y, ∑ i ∈ Finset.univ, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ≤
      256 * (N : ℝ) ^ 2 := fun y => by
    calc ∑ i ∈ Finset.univ, rowZ (scatW S) (sphereTest N (2 ^ n) y) i
        ≤ ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
          Finset.sum_le_sum fun i _ => (is_rowZ_nonneg_le _ y i).2
      _ ≤ ∑ i, 64 * scatAlpha S i := Finset.sum_le_sum fun i _ => is_rowEn_le hR hn y i
      _ = 64 * ∑ i, scatAlpha S i := by rw [Finset.mul_sum]
      _ ≤ 64 * (4 * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (is_se_alphaSum_le hS) (by norm_num)
      _ = 256 * (N : ℝ) ^ 2 := by ring
  have huc : Continuous fun y => ∑ i ∈ Finset.univ, rowZ (scatW S) (sphereTest N (2 ^ n) y) i := by
    refine continuous_finsetSum _ fun i _ => ?_
    unfold rowZ
    exact (is_sd_rowCent_cont (scatW S) _ i).div_const _
  have := is_se_convPrev_mono N huc continuous_const hb n x
  rwa [is_convPrev_const] at this

theorem is_E_nonneg {S : Matrix (Site N) (Site N) ℂ} {η : Site N → ℝ} (hη : ∀ i, 0 ≤ η i)
    (n : ℕ) (x : ℝ × ℝ) : 0 ≤ testE (scatW S) η n x :=
  is_se_convPrev_nonneg N (fun y => Finset.sum_nonneg fun i _ =>
    mul_nonneg (hη i) (is_sd_rowEn_nonneg (fun j k => sq_nonneg _) _ i)) n x

end Meas

section ExpLevel

variable (e : Experiment)

private theorem is_copyMean_meas [SFinite e.shift] (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
  unfold Experiment.copyMean
  split_ifs
  · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
    exact measurable_const.add (measurable_const.mul
      ((is_sd_state_meas e A i i).sub measurable_const))
  · exact measurable_const

/-- The angular weights `η_i = |μ_i| + 1 − ω_i + p_i` of (42.6) at a state of the experiment. -/
def initial_eta (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (i : Site e.N) : ℝ :=
  ‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i

theorem is_eta_meas [SFinite e.shift] (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => initial_eta e p.1 A p.2 i :=
  (((is_copyMean_meas e A i).norm.add measurable_const).sub measurable_const).add
    measurable_const

theorem is_eta_nonneg (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (w : e.Sample) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) (i : Site e.N) : 0 ≤ initial_eta e w A y i := by
  have h1 := (is_sd_copyOmega_mem hτ0 hτ1.le (e.closed A) i).2
  have h2 := is_sd_copyP_nonneg hτ0.le hτ1.le (e.closed A) i
  unfold initial_eta
  have := norm_nonneg (e.copyMean w A y i)
  linarith

/-- The law of the state at node `k`: its mean is the mixture of the experiment at `s_k`. -/
theorem is_node_mean [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {n : ℕ}
    (gr : GridNodes n) {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hGm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) (k : ℕ) :
    Integrable (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k))
      (e.gridLaw hν gr) ∧
    ∫ ω, G ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂(e.gridLaw hν gr) =
      e.mean G (clockTime gr k) := by
  have hmeas : Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) :=
    is_tm_grid_meas e hGm k
  have hb' : ∀ᵐ w ∂e.law, ∀ ω' : ClockSpace (Fin 1) n e.m,
      ‖G w (clockRung ω' k) (clockY ω' k)‖ ≤ B := by
    filter_upwards [hb] with w hw ω'
    rw [Real.norm_eq_abs]; exact hw _ _
  have hae : ∀ᵐ ω ∂(e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)),
      ‖G ω.1 (clockRung ω.2 k) (clockY ω.2 k)‖ ≤ B := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := e.law)
      (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)).ae hb'] with ω hω
    exact hω ω.2
  have hint : Integrable (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k))
      (e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) :=
    ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded hae⟩
  refine ⟨hint, ?_⟩
  show ∫ ω, G ω.1 (clockRung ω.2 k) (clockY ω.2 k)
      ∂(e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) = _
  rw [integral_prod _ hint]
  have hw : ∀ᵐ w ∂e.law, ∫ ω, G w (clockRung ω k) (clockY ω k)
      ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) =
      clockMix (fun _ => e.shift) (G w) (clockTime gr k) := by
    filter_upwards [hb] with w hw
    exact clockMix_node (ι := Fin 1) gr (fun _ => e.shift) (G := G w) (Gb := B)
      (fun A => (hGm A).comp (measurable_const.prodMk measurable_id)) hw k
  rw [integral_congr_ae hw]
  rfl

end ExpLevel

section Drift

variable (e : Experiment)

private theorem is_scatW_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    scatW (1 : Matrix ι ι ℂ) = fun _ _ => (0 : ℝ) := by
  funext i j; simp [scatW]

private theorem is_tests_zero {N : ℕ} [NeZero N] (n : ℕ) (x : ℝ × ℝ) (η : Site N → ℝ) :
    testQ (fun _ _ : Site N => (0 : ℝ)) n x = 0 ∧
      testZ (fun _ _ : Site N => (0 : ℝ)) Finset.univ n x = 0 ∧
      testE (fun _ _ : Site N => (0 : ℝ)) η n x = 0 := by
  have h0 : ∀ (X : Site N → EuclideanSpace ℝ (Fin 5)) i,
      rowEn (fun _ _ : Site N => (0 : ℝ)) X i = 0 := fun X i => by simp [rowEn]
  have h1 : ∀ (X : Site N → EuclideanSpace ℝ (Fin 5)) i,
      rowZ (fun _ _ : Site N => (0 : ℝ)) X i = 0 := fun X i => by
    simp [rowZ, rowCent, wAlpha]
  refine ⟨?_, ?_, ?_⟩
  · unfold testQ
    simp only [h0, Finset.sum_const_zero]
    exact is_convPrev_const n 0 x
  · unfold testZ
    simp only [h1, Finset.sum_const_zero]
    exact is_convPrev_const n 0 x
  · unfold testE
    simp only [h0, mul_zero, Finset.sum_const_zero]
    exact is_convPrev_const n 0 x

/-- The pointwise drift inequality (42.5) of the sphere test at a state of the experiment. -/
theorem is_drift {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ Cd : ℝ, 0 < c₀ ∧ 0 < Cd ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M → 0 < e.τ → e.τ < 1 →
      ⌈32 / e.τ⌉₊ + ⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1 ≤ e.ncp →
      ∀ {w : e.Sample}, (∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M) → ∀ (m : ℕ),
      (2 : ℝ) ^ m ≤ e.N → ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (x : ℝ × ℝ),
      clockGen (fun _ => e.shift) (fun A' y' _ => testQ (scatW (e.state w A' y')) m x) A y 0 +
          2 * testZ (scatW (e.state w A y)) Finset.univ m x ≤
        Cd * testE (scatW (e.state w A y)) (initial_eta e w A y) m x := by
  obtain ⟨c₀, Cd, hc₀, hCd, hsd⟩ := sphere_drift hχ
  refine ⟨c₀, Cd, hc₀, hCd, fun e heχ hM hτ0 hτ1 hn₀ w hw m hm A y x => ?_⟩
  have hncp : 0 < e.ncp := by omega
  have hncpR : (0 : ℝ) < e.ncp := by exact_mod_cast hncp
  have hσ : 0 < markProb e.M := Real.exp_pos _
  have hA : 0 < shiftCut e.M := Real.rpow_pos_of_pos hM _
  have hσ' : ∀ x, 0 ≤ w.2 x := fun x => by
    rcases hw x with h | h <;> rw [h]
    exact hσ.le
  have hΛ : 0 < shiftCut e.M / markProb e.M := div_pos hA hσ
  have hsh : e.shift = shiftLaw χ (shiftCut e.M / markProb e.M)
      (copyBeta e.τ e.ncp).toNNReal := by rw [Experiment.shift, heχ]
  by_cases hinv : ∀ (A' : Finset e.Lab) (y' : e.Lab → ℝ),
      IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 A' y') (physAbsorb w.2 e.τ A') e.cc.E 0).det
  · have hp : ∀ (A' : Finset e.Lab) (i : Site e.N), copyP e.τ A' i ≤ 1 / 32 := by
      intro A' i
      refine (copyP_le hτ0 hτ1.le hncp A' i).trans ?_
      have h1 : 32 / e.τ ≤ e.ncp := by
        have := Nat.le_ceil (32 / e.τ)
        have h2 : (⌈32 / e.τ⌉₊ : ℝ) ≤ e.ncp := by exact_mod_cast (by omega : _ ≤ e.ncp)
        linarith
      rw [div_le_iff₀ hτ0] at h1
      exact one_div_le_one_div_of_le (by norm_num) h1
    have hrat : copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₀ := by
      rw [div_le_iff₀ hΛ]
      have h1 : 1 / (c₀ * (shiftCut e.M / markProb e.M)) ≤ e.ncp := by
        have := Nat.le_ceil (1 / (c₀ * (shiftCut e.M / markProb e.M)))
        have h2 : (⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ : ℝ) ≤ e.ncp := by
          exact_mod_cast (by omega : _ ≤ e.ncp)
        linarith
      have hcΛ : 0 < c₀ * (shiftCut e.M / markProb e.M) := mul_pos hc₀ hΛ
      rw [div_le_iff₀ hcΛ] at h1
      unfold copyBeta
      rw [div_le_iff₀ hncpR]
      nlinarith
    have hP : PhysAdm c₀ w.1 w.2 (markProb e.M) e.τ e.cc.E (shiftCut e.M) (e.closed A) :=
      ⟨hncp, hτ0, hτ1, hσ, hA, hw, hrat, fun i => hp _ i, hinv⟩
    obtain ⟨h1, -, -⟩ := hsd e.N e.ncp w.1 w.2 (markProb e.M) e.τ e.cc.E (shiftCut e.M)
      (e.closed A) (y ∘ e.lab) hP m hm x
    have hrel := is_tr_relabel e e.shift
      (fun A'' y'' => testQ (scatW (physCopyState (torusHam e.N w.1) w.2 e.τ A'' y'' e.cc.E)) m x)
      A y
    have hη : etaPhys e.shift e.τ (e.closed A) (e.state w A y) = initial_eta e w A y := by
      funext i
      unfold etaPhys initial_eta Experiment.copyMean
      split_ifs <;> simp [Experiment.state]
    rw [← hsh] at h1
    have h2 : physGen e.shift (fun A'' y'' => testQ (scatW (physCopyState (torusHam e.N w.1) w.2
          e.τ A'' y'' e.cc.E)) m x) (e.closed A) (y ∘ e.lab) +
        2 * testZ (scatW (e.state w A y)) Finset.univ m x ≤
        Cd * testE (scatW (e.state w A y))
          (etaPhys e.shift e.τ (e.closed A) (e.state w A y)) m x := (abs_le.1 h1).2
    rw [hη] at h2
    have h3 : clockGen (fun _ => e.shift)
        (fun A' y' _ => testQ (scatW (e.state w A' y')) m x) A y 0 =
        physGen e.shift (fun A'' y'' => testQ (scatW (physCopyState (torusHam e.N w.1) w.2 e.τ
          A'' y'' e.cc.E)) m x) (e.closed A) (y ∘ e.lab) := hrel
    rw [h3]
    exact h2
  · push Not at hinv
    obtain ⟨A', y', h'⟩ := hinv
    have hT : (torusHam e.N w.1)ᵀ = torusHam e.N w.1 := is_tm_torusHam_symm e.N w.1
    have hsing : ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ), e.state w A y = 1 := fun A y =>
      is_sd_scat_singular _ _ _ (is_tr_dich hT hσ' hτ0 hτ1.le e.cc.E h' (e.closed A) (y ∘ e.lab))
    simp only [hsing, is_scatW_one]
    obtain ⟨z1, z2, z3⟩ := is_tests_zero (N := e.N) m x (initial_eta e w A y)
    rw [z2, z3]
    have : clockGen (fun _ => e.shift) (fun _ _ _ => testQ (fun _ _ : Site e.N => (0 : ℝ)) m x)
        A y 0 = 0 := by
      unfold clockGen
      simp
    rw [this]
    simp

end Drift

section GenAvg

variable (e : Experiment)

/-- The `g`-average of the sphere test `Q_m` at the state `(A, y)`. -/
def initial_phi (g : ℝ × ℝ → ℝ) (m : ℕ) (y0 : ℝ × ℝ) (w : e.Sample) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) : ℝ :=
  ∫ x in torusBox e.N, g (y0 - x) * testQ (scatW (e.state w A y)) m x

/-- The `g`-average of the centroid test `Z_m` at the state `(A, y)`. -/
def initial_zbar (g : ℝ × ℝ → ℝ) (m : ℕ) (y0 : ℝ × ℝ) (w : e.Sample) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) : ℝ :=
  ∫ x in torusBox e.N, g (y0 - x) * testZ (scatW (e.state w A y)) Finset.univ m x

/-- The `g`-average of the angular test `E_m` at the state `(A, y)`. -/
def initial_ebar (g : ℝ × ℝ → ℝ) (m : ℕ) (y0 : ℝ × ℝ) (w : e.Sample) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) : ℝ :=
  ∫ x in torusBox e.N, g (y0 - x) * testE (scatW (e.state w A y)) (initial_eta e w A y) m x

private theorem is_E_le {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ} {η : Site N → ℝ}
    (hη : ∀ i, 0 ≤ η i) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) (x : ℝ × ℝ) :
    0 ≤ testE (scatW S) η n x ∧
      testE (scatW S) η n x ≤ 64 * ∑ i, η i * scatAlpha S i := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨is_E_nonneg hη n x, ?_⟩
  have hb : ∀ y, ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤
      64 * ∑ i, η i * scatAlpha S i := fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (is_rowEn_le (S := S) hR hn y i) (hη i)
    linarith
  have huc : Continuous fun y => ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (is_sd_rowEn_cont _ _ i)
  have := is_se_convPrev_mono N huc continuous_const hb n x
  unfold testE
  rwa [is_convPrev_const] at this

variable [hν : IsProbabilityMeasure e.shift]

theorem is_gen_avg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N)
    {Cd : ℝ} (hCd : 0 ≤ Cd) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ)
    (hdrift : ∀ x : ℝ × ℝ,
      clockGen (fun _ => e.shift) (fun A' y' _ => testQ (scatW (e.state w A' y')) m x) A y 0 +
          2 * testZ (scatW (e.state w A y)) Finset.univ m x ≤
        Cd * testE (scatW (e.state w A y)) (initial_eta e w A y) m x) :
    clockGen (fun _ => e.shift) (fun A' y' _ => initial_phi e g m y0 w A' y') A y 0 +
        2 * initial_zbar e g m y0 w A y ≤ Cd * initial_ebar e g m y0 w A y := by
  classical
  have hfin : IsFiniteMeasure (volume.restrict (torusBox e.N)) := is_tm_box_finite e.N
  set μ : Measure (ℝ × ℝ) := volume.restrict (torusBox e.N) with hμ
  set Bq : ℝ := 256 * (e.N : ℝ) ^ 2 with hBq
  set Bg : ℝ := C₀ / L ^ 2 with hBg
  have hU : ∀ A' y', e.state w A' y' ∈ unitaryGroup (Site e.N) ℂ := fun A' y' =>
    is_tm_state_unit' e hw hτ0 hτ1.le A' y'
  have hQ : ∀ A' y' x, 0 ≤ testQ (scatW (e.state w A' y')) m x ∧
      testQ (scatW (e.state w A' y')) m x ≤ Bq := fun A' y' x => is_Q_bound (hU A' y') hm x
  have hgnn : ∀ x, 0 ≤ g (y0 - x) := fun x => hg.nonneg _
  have hgle : ∀ x, g (y0 - x) ≤ Bg := fun x => hg.le _
  have hBg0 : 0 ≤ Bg := le_trans (hg.nonneg 0) (hg.le 0)
  have hgm : Measurable fun x : ℝ × ℝ => g (y0 - x) :=
    hg.meas.comp (measurable_const.sub measurable_id)
  have hQm : ∀ A' y', Measurable fun x => testQ (scatW (e.state w A' y')) m x := fun A' y' =>
    (is_Q_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A' y') (fun i k => measurable_const)
      m).comp (f := fun x : ℝ × ℝ => ((), x)) (measurable_const.prodMk measurable_id)
  have hint1 : ∀ A' y', IntegrableOn (fun x => g (y0 - x) * testQ (scatW (e.state w A' y')) m x)
      (torusBox e.N) := fun A' y' =>
    is_tm_integrableOn_box (hgm.mul (hQm A' y')) (B := Bg * Bq) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hgnn x) (hQ A' y' x).1)]
      exact mul_le_mul (hgle x) (hQ A' y' x).2 (hQ A' y' x).1 hBg0
  -- the pair integrand of one closure
  have hF : ∀ a : Fin e.m, Measurable fun q : ℝ × (ℝ × ℝ) =>
      g (y0 - q.2) * (testQ (scatW (e.state w (insert a A) (Function.update y a q.1))) m q.2 -
        testQ (scatW (e.state w A y)) m q.2) := fun a => by
    have hupd0 : Measurable fun z : ℝ => Function.update y a z := measurable_update y
    have hupd : Measurable fun z : ℝ => (w, Function.update y a z) :=
      measurable_const.prodMk hupd0
    have hS : ∀ i k, Measurable fun z : ℝ =>
        e.state w (insert a A) (Function.update y a z) i k := fun i k => by
      have h := (is_sd_state_meas e (insert a A) i k).comp hupd
      exact h
    have h1 := is_Q_meas (X := ℝ) (N := e.N)
      (S := fun z => e.state w (insert a A) (Function.update y a z)) hS m
    exact (hgm.comp measurable_snd).mul (h1.sub ((hQm A y).comp measurable_snd))
  have hFi : ∀ a : Fin e.m, Integrable (fun q : ℝ × (ℝ × ℝ) =>
      g (y0 - q.2) * (testQ (scatW (e.state w (insert a A) (Function.update y a q.1))) m q.2 -
        testQ (scatW (e.state w A y)) m q.2)) (e.shift.prod μ) := fun a =>
    Integrable.of_bound (hF a).aestronglyMeasurable (Bg * Bq) (ae_of_all _ fun q => by
      have h1 := hQ (insert a A) (Function.update y a q.1) q.2
      have h2 := hQ A y q.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgnn q.2)]
      refine mul_le_mul (hgle q.2) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hBg0)
  have hstep : ∀ a : Fin e.m, ∫ z, (initial_phi e g m y0 w (insert a A) (Function.update y a z) -
        initial_phi e g m y0 w A y) ∂e.shift =
      ∫ x in torusBox e.N, g (y0 - x) * ∫ z, (testQ (scatW (e.state w (insert a A)
        (Function.update y a z))) m x - testQ (scatW (e.state w A y)) m x) ∂e.shift := fun a => by
    have h1 : ∀ z, initial_phi e g m y0 w (insert a A) (Function.update y a z) -
        initial_phi e g m y0 w A y = ∫ x, g (y0 - x) * (testQ (scatW (e.state w (insert a A)
          (Function.update y a z))) m x - testQ (scatW (e.state w A y)) m x) ∂μ := fun z => by
      unfold initial_phi
      rw [← integral_sub (hint1 _ _) (hint1 _ _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [mul_sub]
    simp_rw [h1]
    rw [integral_integral_swap (hFi a)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∫ z, g (y0 - x) * _ ∂e.shift = _
    rw [integral_const_mul]
  have hstepI : ∀ a : Fin e.m, Integrable (fun x => g (y0 - x) * ∫ z, (testQ (scatW (e.state w
      (insert a A) (Function.update y a z))) m x - testQ (scatW (e.state w A y)) m x)
        ∂e.shift) μ := fun a => by
    have := (hFi a).integral_prod_right
    refine this.congr (ae_of_all _ fun x => ?_)
    show ∫ z, g (y0 - x) * _ ∂e.shift = _
    rw [integral_const_mul]
  have key : clockGen (fun _ => e.shift) (fun A' y' _ => initial_phi e g m y0 w A' y') A y 0 =
      ∫ x, g (y0 - x) * clockGen (fun _ => e.shift)
        (fun A' y' _ => testQ (scatW (e.state w A' y')) m x) A y 0 ∂μ := by
    unfold clockGen
    simp_rw [hstep, Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => hstepI a]
  have hGi : Integrable (fun x => g (y0 - x) * clockGen (fun _ => e.shift)
      (fun A' y' _ => testQ (scatW (e.state w A' y')) m x) A y 0) μ := by
    unfold clockGen
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => hstepI a
  have hZm : Measurable fun x => testZ (scatW (e.state w A y)) Finset.univ m x :=
    (is_Z_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y) (fun i k => measurable_const)
      m).comp (f := fun x : ℝ × ℝ => ((), x)) (measurable_const.prodMk measurable_id)
  have hZi : Integrable (fun x => g (y0 - x) * testZ (scatW (e.state w A y)) Finset.univ m x) μ :=
    is_tm_integrableOn_box (hgm.mul hZm) (B := Bg * Bq) fun x => by
      have := is_Z_bound (hU A y) hm x
      rw [abs_of_nonneg (mul_nonneg (hgnn x) this.1)]
      exact mul_le_mul (hgle x) this.2 this.1 hBg0
  have hη0 : ∀ i, 0 ≤ initial_eta e w A y i := fun i => is_eta_nonneg e hτ0 hτ1 w A y i
  have hEm : Measurable fun x => testE (scatW (e.state w A y)) (initial_eta e w A y) m x :=
    (is_E_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) (η := fun _ => initial_eta e w A y) (fun i => measurable_const)
      m).comp (f := fun x : ℝ × ℝ => ((), x)) (measurable_const.prodMk measurable_id)
  have hEi : Integrable (fun x => g (y0 - x) *
      testE (scatW (e.state w A y)) (initial_eta e w A y) m x) μ :=
    is_tm_integrableOn_box (hgm.mul hEm)
      (B := Bg * (64 * ∑ i, initial_eta e w A y i * scatAlpha (e.state w A y) i)) fun x => by
      have := is_E_le (S := e.state w A y) hη0 hm x
      rw [abs_of_nonneg (mul_nonneg (hgnn x) this.1)]
      exact mul_le_mul (hgle x) this.2 this.1 hBg0
  rw [key]
  unfold initial_zbar initial_ebar
  have e1 : 2 * ∫ x in torusBox e.N, g (y0 - x) * testZ (scatW (e.state w A y)) Finset.univ m x =
      ∫ x, 2 * (g (y0 - x) * testZ (scatW (e.state w A y)) Finset.univ m x) ∂μ :=
    (integral_const_mul _ _).symm
  have e2 : Cd * ∫ x in torusBox e.N, g (y0 - x) *
      testE (scatW (e.state w A y)) (initial_eta e w A y) m x =
      ∫ x, Cd * (g (y0 - x) * testE (scatW (e.state w A y)) (initial_eta e w A y) m x) ∂μ :=
    (integral_const_mul _ _).symm
  rw [e1, e2, ← integral_add hGi (hZi.const_mul 2)]
  refine integral_mono (hGi.add (hZi.const_mul 2)) (hEi.const_mul Cd) fun x => ?_
  have := mul_le_mul_of_nonneg_left (hdrift x) (hgnn x)
  nlinarith

end GenAvg

section Bridge

variable {N : ℕ} [NeZero N]

/-- The kernel `G_{n,y}` against a bounded measurable function is the `g`-average of `P_{n-1} * u`. -/
private theorem is_gKer_eq {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) :
    ∫ x in torusBox N, gKer N n g y x * u x =
      ∫ z in torusBox N, g (y - z) * convPrev N n u z := by
  have hfin := is_tm_box_finite N
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := is_tm_kerP (N := N) n
    change ∫ x in torusBox N, (∫ z in torusBox N, g (y - z) * kerP N n z x) * u x =
      ∫ z in torusBox N, g (y - z) * ∫ x in torusBox N, kerP N n z x * u x
    have hint : Integrable (Function.uncurry fun x z => g (y - z) * kerP N n z x * u x)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4) * B) (ae_of_all _ fun r => ?_)
      · exact (((hg.meas.comp (measurable_const.sub measurable_snd)).mul
          (hkm.comp (measurable_snd.prodMk measurable_fst))).mul
          (hu.comp measurable_fst)).aestronglyMeasurable
      · change ‖g (y - r.2) * kerP N n r.2 r.1 * u r.1‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hg.nonneg _) (hkb r.2 r.1).1)]
        have hg0 : 0 ≤ g (y - r.2) := hg.nonneg _
        have hg1 : 0 ≤ C₀ / L ^ 2 := le_trans hg0 (hg.le _)
        refine mul_le_mul (mul_le_mul (hg.le _) (hkb r.2 r.1).2 (hkb r.2 r.1).1 hg1) (hB _)
          (abs_nonneg _) ?_
        exact mul_nonneg hg1 (mul_nonneg (sq_nonneg _) (by norm_num))
    have h1 : ∀ x, (∫ z in torusBox N, g (y - z) * kerP N n z x) * u x =
        ∫ z in torusBox N, g (y - z) * kerP N n z x * u x := fun x => by
      rw [← integral_mul_const]
    simp_rw [h1]
    rw [integral_integral_swap hint]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show ∫ x in torusBox N, g (y - z) * kerP N n z x * u x = _
    simp_rw [mul_assoc]
    rw [integral_const_mul]

private theorem is_rowEn_sum_eq (S : Matrix (Site N) (Site N) ℂ) (X : Site N → EuclideanSpace ℝ (Fin 5)) :
    ∑ i, rowEn (scatW S) X i = ∑ i, ∑ j, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 := by
  unfold rowEn
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · unfold scatW
    simp [Matrix.sub_apply, Matrix.one_apply, h]

end Bridge

section Bridge2

variable (e : Experiment)

theorem is_bridge {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    initial_phi e g m y0 w A y = testAt e.N m g y0 fun X => ∑ a, cRowE
      (copyMatrix e.τ (e.closed A) (e.state w A y)) (fun c : CopyIdx (Site e.N) e.ncp => X c.1) a := by
  have hU := is_tm_state_unit' e hw hτ0 hτ1.le A y
  have hR : (0 : ℝ) < 2 ^ m := by positivity
  have hen : ∀ x, ∑ a, cRowE (copyMatrix e.τ (e.closed A) (e.state w A y))
      (fun c : CopyIdx (Site e.N) e.ncp => sphereTest e.N (2 ^ m) x c.1) a =
      ∑ i, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ m) x) i := fun x => by
    rw [is_tm_copy_energy hτ0 hτ1 hncp (e.closed A) hU, is_rowEn_sum_eq]
  unfold testAt initial_phi
  simp_rw [hen]
  have hum : Measurable fun x => ∑ i, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ m) x) i :=
    (continuous_finsetSum _ fun i _ => is_sd_rowEn_cont _ _ i).measurable
  have hub : ∀ x, |∑ i, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ m) x) i| ≤
      256 * (e.N : ℝ) ^ 2 := fun x => by
    have hnn : 0 ≤ ∑ i, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ m) x) i :=
      Finset.sum_nonneg fun i _ => is_sd_rowEn_nonneg (fun j k => sq_nonneg _) _ i
    rw [abs_of_nonneg hnn]
    calc ∑ i, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ m) x) i
        ≤ ∑ i, 64 * scatAlpha (e.state w A y) i :=
          Finset.sum_le_sum fun i _ => is_rowEn_le hR hm x i
      _ = 64 * ∑ i, scatAlpha (e.state w A y) i := by rw [Finset.mul_sum]
      _ ≤ 64 * (4 * (e.N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (is_se_alphaSum_le hU) (by norm_num)
      _ = 256 * (e.N : ℝ) ^ 2 := by ring
  rw [is_gKer_eq hg m y0 hum hub]
  rfl

end Bridge2

section Lambda

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {ng : ℕ}
  (gr : GridNodes ng)

/-- The grid law of an experiment with a law of finite mass is a finite measure. -/
instance initial_gridLaw_fin : IsFiniteMeasure (e.gridLaw hν gr) := by
  unfold Experiment.gridLaw
  infer_instance

/-- A jointly measurable function that is almost surely bounded is integrable against the
product of the box and the grid law. -/
theorem is_integrable_Λ {G : (ℝ × ℝ) × e.GridΩ ng → ℝ} (hG : Measurable G) {B : ℝ}
    (hb : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |G (y, ω)| ≤ B) :
    Integrable G ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  have := is_tm_box_finite e.N
  refine Integrable.of_bound hG.aestronglyMeasurable B ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict (torusBox e.N)) (ν := e.gridLaw hν gr)).ae hb] with p hp
  rw [Real.norm_eq_abs]
  exact hp p.1

/-- The centre average is `V⁻¹` times the integral over the box and the grid law, for an
integrable selected integrand. -/
theorem is_cAvg_eq' {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)} {F : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hint : Integrable ({p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator
      (fun p => F p.1 p.2)) ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    e.cAvg hν gr 𝒜 F = ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator
      (fun p => F p.1 p.2) p ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  unfold Experiment.cAvg
  congr 1
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Set.indicator, Set.mem_setOf_eq]
  rfl

/-- The centre average is `V⁻¹` times the integral over the box and the grid law. -/
theorem is_cAvg_eq {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (hS : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {F : ℝ × ℝ → e.GridΩ ng → ℝ} (hF : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => F p.1 p.2)
    {B : ℝ} (hb : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y, |F y ω| ≤ B) :
    e.cAvg hν gr 𝒜 F = ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator
      (fun p => F p.1 p.2) p ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  have hG : Measurable ({p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator
      (fun p => F p.1 p.2)) := hF.indicator hS
  refine is_cAvg_eq' e gr (is_integrable_Λ e gr hG (B := B) ?_)
  filter_upwards [hb] with ω hω y
  by_cases h : ω ∈ 𝒜 y
  · simpa [Set.indicator_of_mem, h] using hω y
  · simp only [Set.indicator, Set.mem_setOf_eq, h, if_false, abs_zero]
    exact (abs_nonneg _).trans (hω y)

/-- The average over all events: no selection. -/
theorem is_cAvg_univ {F : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hint : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => F p.1 p.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    e.cAvg hν gr (fun _ => Set.univ) F = ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, F p.1 p.2
      ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  have hset : {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ (fun _ : ℝ × ℝ => (Set.univ : Set (e.GridΩ ng))) p.1}
      = Set.univ := by
    ext p; simp
  have h1 : ({p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ (fun _ : ℝ × ℝ => (Set.univ : Set (e.GridΩ ng))) p.1}.indicator
      (fun p => F p.1 p.2)) = fun p => F p.1 p.2 := by
    rw [hset]; exact Set.indicator_univ _
  rw [is_cAvg_eq' e gr (by rw [h1]; exact hint), h1]

end Lambda

section NodeMeas

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift]

theorem is_Phi_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ) (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ)) => initial_phi e g m q.1 q.2.1 A q.2.2 := by
  have h := is_gint_meas (N := e.N) (X := e.Sample × (Fin e.m → ℝ)) hg
    (F := fun a x => testQ (scatW (e.state a.1 A a.2)) m x)
    (is_Q_meas (N := e.N) (X := e.Sample × (Fin e.m → ℝ))
      (S := fun a => e.state a.1 A a.2) (fun i k => is_sd_state_meas e A i k) m)
  exact h

private theorem is_Zbar_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ) (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ)) => initial_zbar e g m q.1 q.2.1 A q.2.2 := by
  have h := is_gint_meas (N := e.N) (X := e.Sample × (Fin e.m → ℝ)) hg
    (F := fun a x => testZ (scatW (e.state a.1 A a.2)) Finset.univ m x)
    (is_Z_meas (N := e.N) (X := e.Sample × (Fin e.m → ℝ))
      (S := fun a => e.state a.1 A a.2) (fun i k => is_sd_state_meas e A i k) m)
  exact h

private theorem is_Ebar_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ) (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ)) => initial_ebar e g m q.1 q.2.1 A q.2.2 := by
  have h := is_gint_meas (N := e.N) (X := e.Sample × (Fin e.m → ℝ)) hg
    (F := fun a x => testE (scatW (e.state a.1 A a.2)) (initial_eta e a.1 A a.2) m x)
    (is_E_meas (N := e.N) (X := e.Sample × (Fin e.m → ℝ))
      (S := fun a => e.state a.1 A a.2) (fun i k => is_sd_state_meas e A i k)
      (η := fun a => initial_eta e a.1 A a.2) (fun i => is_eta_meas e A i) m)
  exact h

theorem is_gen_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m : ℕ) (A : Finset (Fin e.m)) :
    Measurable fun q : (ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ)) =>
      clockGen (fun _ => e.shift) (fun A' y'' _ => initial_phi e g m q.1 q.2.1 A' y'') A q.2.2 0 := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have hup : Measurable fun r : ((ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ))) × ℝ =>
      (r.1.1, (r.1.2.1, Function.update r.1.2.2 a r.2)) := by
    have h1 : Measurable fun r : ((ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ))) × ℝ =>
        Function.update r.1.2.2 a r.2 :=
      (measurable_update' (a := a)).comp (measurable_fst.snd.snd.prodMk measurable_snd)
    exact measurable_fst.fst.prodMk ((measurable_fst.snd.fst).prodMk h1)
  have hF : Measurable fun r : ((ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ))) × ℝ =>
      initial_phi e g m r.1.1 r.1.2.1 (insert a A) (Function.update r.1.2.2 a r.2) -
        initial_phi e g m r.1.1 r.1.2.1 A r.1.2.2 := by
    have h1 := (is_Phi_meas e hg m (insert a A)).comp hup
    have hfst : Measurable fun r : ((ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ))) × ℝ => r.1 :=
      measurable_fst
    have h2 := (is_Phi_meas e hg m A).comp hfst
    exact h1.sub h2
  have := (hF.stronglyMeasurable.integral_prod_right' (ν := e.shift)).measurable
  exact this

end NodeMeas

section NodeBound

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)

theorem is_node_Phi_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      initial_phi e g m p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) :=
  is_tm_grid_meas2 e (G := fun y0 w A y' => initial_phi e g m y0 w A y') (is_Phi_meas e hg m) k

theorem is_node_Zbar_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      initial_zbar e g m p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) :=
  is_tm_grid_meas2 e (G := fun y0 w A y' => initial_zbar e g m y0 w A y') (is_Zbar_meas e hg m) k

theorem is_node_Ebar_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      initial_ebar e g m p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) :=
  is_tm_grid_meas2 e (G := fun y0 w A y' => initial_ebar e g m y0 w A y') (is_Ebar_meas e hg m) k

theorem is_node_gen_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      clockGen (fun _ => e.shift) (fun A' y'' _ => initial_phi e g m p.1 p.2.1 A' y'')
        (clockRung p.2.2 k) (clockY p.2.2 k) 0 :=
  is_tm_grid_meas2 e (G := fun y0 w A y' =>
    clockGen (fun _ => e.shift) (fun A' y'' _ => initial_phi e g m y0 w A' y'') A y' 0)
    (is_gen_meas e hg m) k

theorem is_mart_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m jt : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      e.gridMart gr (fun _ ω A y' => initial_phi e g m p.1 ω.1 A y') jt p.2 := by
  unfold Experiment.gridMart
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (((is_node_Phi_meas e hg m (k + 1)).sub (is_node_Phi_meas e hg m k)).sub
    (measurable_const.mul (is_node_gen_meas e hg m k)))

/-- The generator of a bounded functional is bounded. -/
theorem is_clockGen_bound {F : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {B : ℝ}
    (hF : ∀ A y, |F A y| ≤ B) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |clockGen (fun _ => e.shift) (fun A y _ => F A y) A y 0| ≤ e.m * (2 * B) := by
  unfold clockGen
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ a ∈ Aᶜ, |∫ z, (F (insert a A) (Function.update y a z) - F A y) ∂e.shift| ≤ 2 * B :=
    fun a _ => by
      have := norm_integral_le_of_norm_le_const (μ := e.shift)
        (f := fun z => F (insert a A) (Function.update y a z) - F A y) (C := 2 * B)
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]
          calc |F (insert a A) (Function.update y a z) - F A y|
              ≤ |F (insert a A) (Function.update y a z)| + |F A y| := abs_sub _ _
            _ ≤ B + B := add_le_add (hF _ _) (hF _ _)
            _ = 2 * B := by ring)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (le_trans (abs_nonneg _) ((hF A y).trans' (le_refl _)) |> fun h => by
    have := (abs_nonneg (F A y)).trans (hF A y)
    linarith)
  have : (Aᶜ).card ≤ e.m := by
    calc (Aᶜ).card ≤ (Finset.univ : Finset (Fin e.m)).card := Finset.card_le_univ _
      _ = e.m := by simp
  exact_mod_cast this

end NodeBound

section PhiBounds

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift]

theorem is_gaverage_le {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) (y0 : ℝ × ℝ) :
    0 ≤ ∫ x in torusBox e.N, g (y0 - x) * f x ∧
      ∫ x in torusBox e.N, g (y0 - x) * f x ≤ B := by
  have hfin := is_tm_box_finite e.N
  have hB : 0 ≤ B := (hf0 0).trans (hfB 0)
  have hgm : Measurable fun x : ℝ × ℝ => g (y0 - x) :=
    hg.meas.comp (measurable_const.sub measurable_id)
  have hBg : 0 ≤ C₀ / L ^ 2 := le_trans (hg.nonneg 0) (hg.le 0)
  refine ⟨setIntegral_nonneg (is_tm_box_meas e.N) fun x _ => mul_nonneg (hg.nonneg _) (hf0 x), ?_⟩
  have hi : IntegrableOn (fun x => g (y0 - x) * f x) (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul hf) (B := C₀ / L ^ 2 * B) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) (hf0 x))]
      exact mul_le_mul (hg.le _) (hfB x) (hf0 x) hBg
  have hi2 : IntegrableOn (fun x => g (y0 - x) * B) (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul measurable_const) (B := C₀ / L ^ 2 * B) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) hB)]
      exact mul_le_mul_of_nonneg_right (hg.le _) hB
  calc ∫ x in torusBox e.N, g (y0 - x) * f x ≤ ∫ x in torusBox e.N, g (y0 - x) * B :=
        setIntegral_mono_on hi hi2 (is_tm_box_meas e.N) fun x _ =>
          mul_le_mul_of_nonneg_left (hfB x) (hg.nonneg _)
    _ = B := by rw [integral_mul_const, is_tm_dens_flip hg y0, one_mul]

theorem is_Phi_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    0 ≤ initial_phi e g m y0 w A y ∧ initial_phi e g m y0 w A y ≤ 256 * (e.N : ℝ) ^ 2 := by
  have hU := is_tm_state_unit' e hw hτ0 hτ1.le A y
  have hQm : Measurable fun x => testQ (scatW (e.state w A y)) m x := by
    have h := (is_Q_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) m).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
    exact h
  exact is_gaverage_le e hg hQm (fun x => (is_Q_bound hU hm x).1)
    (fun x => (is_Q_bound hU hm x).2) y0

theorem is_Zbar_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    0 ≤ initial_zbar e g m y0 w A y ∧ initial_zbar e g m y0 w A y ≤ 256 * (e.N : ℝ) ^ 2 := by
  have hU := is_tm_state_unit' e hw hτ0 hτ1.le A y
  have hZm : Measurable fun x => testZ (scatW (e.state w A y)) Finset.univ m x := by
    have h := (is_Z_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) m).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
    exact h
  exact is_gaverage_le e hg hZm (fun x => (is_Z_bound hU hm x).1)
    (fun x => (is_Z_bound hU hm x).2) y0

/-- The compensator of the `g`-averaged sphere test is bounded at a good sample. -/
theorem is_mart_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N)
    {ng : ℕ} (gr : GridNodes ng) (jt : ℕ) (c : ClockSpace (Fin 1) ng e.m) (y0 : ℝ × ℝ) :
    |e.gridMart gr (fun _ ω A y' => initial_phi e g m y0 ω.1 A y') jt (w, c)| ≤
      ∑ k ∈ Finset.range jt, (2 * (256 * (e.N : ℝ) ^ 2) +
        clockStep gr k * (e.m * (2 * (256 * (e.N : ℝ) ^ 2)))) := by
  unfold Experiment.gridMart
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hb : ∀ A y, |initial_phi e g m y0 w A y| ≤ 256 * (e.N : ℝ) ^ 2 := fun A y => by
    have := is_Phi_bound e hg hτ0 hτ1 hw hm A y y0
    rw [abs_of_nonneg this.1]; exact this.2
  have hgen := is_clockGen_bound e (F := fun A y => initial_phi e g m y0 w A y) hb
    (clockRung c k) (clockY c k)
  have hh := is_tm_step_nonneg gr k
  have h1 := hb (clockRung c (k + 1)) (clockY c (k + 1))
  have h2 := hb (clockRung c k) (clockY c k)
  calc |initial_phi e g m y0 (w, c).1 (clockRung (w, c).2 (k + 1)) (clockY (w, c).2 (k + 1)) -
        initial_phi e g m y0 (w, c).1 (clockRung (w, c).2 k) (clockY (w, c).2 k) -
        clockStep gr k * clockGen (fun _ => e.shift) (fun A y _ => initial_phi e g m y0 (w, c).1 A y)
          (clockRung (w, c).2 k) (clockY (w, c).2 k) 0|
      ≤ |initial_phi e g m y0 w (clockRung c (k + 1)) (clockY c (k + 1))| +
        |initial_phi e g m y0 w (clockRung c k) (clockY c k)| +
        clockStep gr k * |clockGen (fun _ => e.shift) (fun A y _ => initial_phi e g m y0 w A y)
          (clockRung c k) (clockY c k) 0| := by
        refine (abs_sub _ _).trans ?_
        refine add_le_add ((abs_sub _ _).trans le_rfl) ?_
        rw [abs_mul, abs_of_nonneg hh]
    _ ≤ 256 * (e.N : ℝ) ^ 2 + 256 * (e.N : ℝ) ^ 2 + clockStep gr k *
        (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) := by
        refine add_le_add (add_le_add h1 h2) (mul_le_mul_of_nonneg_left hgen hh)
    _ = _ := by ring

end PhiBounds

section Path

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift]

/-- The pathwise Doob identity combined with the averaged generator inequality. -/
private theorem is_path {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdrift : ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (x : ℝ × ℝ),
      clockGen (fun _ => e.shift) (fun A' y' _ => testQ (scatW (e.state w A' y')) m x) A y 0 +
          2 * testZ (scatW (e.state w A y)) Finset.univ m x ≤
        Cd * testE (scatW (e.state w A y)) (initial_eta e w A y) m x)
    {ng : ℕ} (gr : GridNodes ng) (jt : ℕ) (c : ClockSpace (Fin 1) ng e.m) (y0 : ℝ × ℝ) :
    initial_phi e g m y0 w (clockRung c jt) (clockY c jt) +
        2 * ∑ k ∈ Finset.range jt, clockStep gr k *
          initial_zbar e g m y0 w (clockRung c k) (clockY c k) ≤
      initial_phi e g m y0 w (clockRung c 0) (clockY c 0) +
        Cd * (∑ k ∈ Finset.range jt, clockStep gr k *
          initial_ebar e g m y0 w (clockRung c k) (clockY c k)) +
        e.gridMart gr (fun _ ω A y' => testAt e.N m g y0 fun X => ∑ a, cRowE
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
          (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt (w, c) := by
  have hbr : ∀ A y', testAt e.N m g y0 (fun X => ∑ a, cRowE
      (copyMatrix e.τ (e.closed A) (e.state w A y'))
      (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) = initial_phi e g m y0 w A y' := fun A y' =>
    (is_bridge e hg hτ0 hτ1 hncp hw hm A y' y0).symm
  have hM : e.gridMart gr (fun _ ω A y' => testAt e.N m g y0 fun X => ∑ a, cRowE
      (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
      (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt (w, c) =
      e.gridMart gr (fun _ ω A y' => initial_phi e g m y0 ω.1 A y') jt (w, c) := by
    unfold Experiment.gridMart
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hbr]
  rw [hM]
  have htel : e.gridMart gr (fun _ ω A y' => initial_phi e g m y0 ω.1 A y') jt (w, c) =
      initial_phi e g m y0 w (clockRung c jt) (clockY c jt) -
        initial_phi e g m y0 w (clockRung c 0) (clockY c 0) -
        ∑ k ∈ Finset.range jt, clockStep gr k * clockGen (fun _ => e.shift)
          (fun A y _ => initial_phi e g m y0 w A y) (clockRung c k) (clockY c k) 0 := by
    unfold Experiment.gridMart
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun k => initial_phi e g m y0 w (clockRung c k) (clockY c k)) jt
    simp only [Finset.sum_sub_distrib] at this
    simp only
    linarith
  have hk : ∀ k ∈ Finset.range jt, clockStep gr k * clockGen (fun _ => e.shift)
        (fun A y _ => initial_phi e g m y0 w A y) (clockRung c k) (clockY c k) 0 +
      2 * (clockStep gr k * initial_zbar e g m y0 w (clockRung c k) (clockY c k)) ≤
      Cd * (clockStep gr k * initial_ebar e g m y0 w (clockRung c k) (clockY c k)) := fun k _ => by
    have h := is_gen_avg e hg hτ0 hτ1 hw hm hCd (clockRung c k) (clockY c k) y0
      (hdrift (clockRung c k) (clockY c k))
    have hh := is_tm_step_nonneg gr k
    nlinarith
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [htel]
  linarith

end Path

section Init

variable (e : Experiment)

private theorem is_rung_zero {ng : ℕ} (c : ClockSpace (Fin 1) ng e.m) : clockRung c 0 = ∅ := by
  simp [clockRung]

private theorem is_Y_zero {ng : ℕ} (c : ClockSpace (Fin 1) ng e.m) : clockY c 0 = 0 := by
  funext a
  simp [clockY, is_rung_zero]

private theorem is_copyT_empty (hncp : 0 < e.ncp) (x : Site e.N) : copyT e.τ (∅ : Finset e.Lab) x = 1 := by
  have hn : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
  have hc : openCount (∅ : Finset e.Lab) x = e.ncp := by
    unfold openCount
    simp
  unfold copyT copyBeta
  rw [hc]
  field_simp
  ring

private theorem is_state_init (hncp : 0 < e.ncp) (w : e.Sample) : e.state w ∅ 0 = e.initial w := by
  unfold Experiment.state Experiment.initial physCopyState
  have h1 : e.closed ∅ = ∅ := by simp [Experiment.closed]
  rw [h1]
  have h2 : physAbsorb w.2 e.τ (∅ : Finset e.Lab) = w.2 := by
    funext x
    unfold physAbsorb
    rw [is_copyT_empty e hncp x, mul_one]
  have h3 : ∀ y : e.Lab → ℝ, physHam (torusHam e.N w.1) w.2 (∅ : Finset e.Lab) y =
      torusHam e.N w.1 := fun y => by
    simp [physHam]
  rw [h2, h3]

end Init

section InitPt

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift]

/-- The excess of the box averages of the site energies of the initial state, weighted by the
kernel `P_m(x, ·)` on the sites. -/
def initial_exc (m l₀ : ℕ) (c : ℝ) (w : e.Sample) (x : ℝ × ℝ) : ℝ :=
  ∑ z : Site e.N, kerP e.N m x (siteEmb z) *
    max (boxAvg e.N l₀ (siteEnergy (e.initial w)) z - c) 0

private theorem is_exc1_meas (l₀ : ℕ) (c : ℝ) (z : Site e.N) :
    Measurable fun w : e.Sample => max (boxAvg e.N l₀ (siteEnergy (e.initial w)) z - c) 0 := by
  have hd : ∀ j : Site e.N, Measurable fun w : e.Sample => siteEnergy (e.initial w) j := fun j =>
    Finset.measurable_sum _ fun k _ =>
      (is_W_meas (S := fun w : e.Sample => e.initial w) (fun i k => is_se_initial_meas e i k) j k).mul
        measurable_const
  have hb : Measurable fun w : e.Sample => boxAvg e.N l₀ (siteEnergy (e.initial w)) z :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ => hd j)
  exact (hb.sub measurable_const).max measurable_const

private theorem is_exc_meas (m l₀ : ℕ) (c : ℝ) :
    Measurable fun q : e.Sample × (ℝ × ℝ) => initial_exc e m l₀ c q.1 q.2 := by
  unfold initial_exc
  refine Finset.measurable_sum _ fun z _ => ?_
  exact ((is_tm_kerP (N := e.N) m).1.comp (measurable_snd.prodMk measurable_const)).mul
    ((is_exc1_meas e l₀ c z).comp measurable_fst)

private theorem is_exc_nonneg (m l₀ : ℕ) (c : ℝ) (w : e.Sample) (x : ℝ × ℝ) : 0 ≤ initial_exc e m l₀ c w x :=
  Finset.sum_nonneg fun z _ => mul_nonneg (is_se_kerP_nonneg e.N m x _) (le_max_right _ _)

private theorem is_init_pointwise {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) {l₀ : ℕ} (hl1 : 1 ≤ l₀) (hlN : l₀ ≤ e.N)
    (hln : (l₀ : ℝ) ≤ 2 ^ m) {c : ℝ} (hc : 0 ≤ c) (y0 : ℝ × ℝ) :
    initial_phi e g m y0 w ∅ 0 ≤ 289 * 289 * c +
      289 * ∫ x in torusBox e.N, g (y0 - x) * initial_exc e m l₀ c w x := by
  classical
  have hfin := is_tm_box_finite e.N
  set μ : Measure (ℝ × ℝ) := volume.restrict (torusBox e.N) with hμ
  have hsym : (e.initial w)ᵀ = e.initial w :=
    scatMatrix_transpose (is_tm_torusHam_symm e.N w.1) _ _ _
  have hgm : Measurable fun x : ℝ × ℝ => g (y0 - x) :=
    hg.meas.comp (measurable_const.sub measurable_id)
  have hBg : 0 ≤ C₀ / L ^ 2 := le_trans (hg.nonneg 0) (hg.le 0)
  have hU := is_tm_state_unit' e hw hτ0 hτ1.le ∅ 0
  have hQm : Measurable fun x => testQ (scatW (e.state w ∅ 0)) m x := by
    have h := (is_Q_meas (X := Unit) (N := e.N) (S := fun _ => e.state w ∅ 0)
      (fun i k => measurable_const) m).comp (f := fun x : ℝ × ℝ => ((), x))
      (measurable_const.prodMk measurable_id)
    exact h
  have hRm : Measurable fun x => initial_exc e m l₀ c w x :=
    (is_exc_meas e m l₀ c).comp (measurable_const.prodMk measurable_id)
  have hRb : ∀ x, initial_exc e m l₀ c w x ≤ ∑ z : Site e.N,
      (sphereC e.N 1 ^ 2 * 4) * max (boxAvg e.N l₀ (siteEnergy (e.initial w)) z - c) 0 := fun x =>
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
      ((is_tm_kerP (N := e.N) m).2.1 x _).2 (le_max_right _ _)
  set BR := ∑ z : Site e.N, (sphereC e.N 1 ^ 2 * 4) *
    max (boxAvg e.N l₀ (siteEnergy (e.initial w)) z - c) 0 with hBR
  have hBR0 : 0 ≤ BR := (is_exc_nonneg e m l₀ c w 0).trans (hRb 0)
  have hi1 : IntegrableOn (fun x => g (y0 - x) * testQ (scatW (e.state w ∅ 0)) m x)
      (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul hQm) (B := C₀ / L ^ 2 * (256 * (e.N : ℝ) ^ 2)) fun x => by
      have := is_Q_bound hU hm x
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) this.1)]
      exact mul_le_mul (hg.le _) this.2 this.1 hBg
  have hi2 : IntegrableOn (fun x => g (y0 - x) * initial_exc e m l₀ c w x) (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul hRm) (B := C₀ / L ^ 2 * BR) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) (is_exc_nonneg e m l₀ c w x))]
      exact mul_le_mul (hg.le _) (hRb x) (is_exc_nonneg e m l₀ c w x) hBg
  have hi3 : IntegrableOn (fun x => g (y0 - x) * (289 * 289 * c)) (torusBox e.N) :=
    is_tm_integrableOn_box (hgm.mul measurable_const) (B := C₀ / L ^ 2 * (289 * 289 * c)) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hg.nonneg _) (by positivity))]
      exact mul_le_mul_of_nonneg_right (hg.le _) (by positivity)
  unfold initial_phi
  rw [is_state_init e hncp w]
  calc ∫ x in torusBox e.N, g (y0 - x) * testQ (scatW (e.initial w)) m x
      ≤ ∫ x in torusBox e.N, (g (y0 - x) * (289 * 289 * c) +
          289 * (g (y0 - x) * initial_exc e m l₀ c w x)) := by
        refine setIntegral_mono_on (by rw [← is_state_init e hncp w]; exact hi1)
          (hi3.add (hi2.const_mul 289)) (is_tm_box_meas e.N) fun x _ => ?_
        have := is_Q_upper (N := e.N) hsym hl1 hlN hln hc (n := m) x
        have h2 := mul_le_mul_of_nonneg_left this (hg.nonneg (y0 - x))
        unfold initial_exc
        nlinarith
    _ = 289 * 289 * c + 289 * ∫ x in torusBox e.N, g (y0 - x) * initial_exc e m l₀ c w x := by
        rw [integral_add hi3 (hi2.const_mul 289), integral_const_mul, integral_mul_const,
          is_tm_dens_flip hg y0, one_mul]

end InitPt

section EtaBound

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem is_alpha_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : scatAlpha S i = 2 * (1 - (S i i).re) := by
  unfold scatAlpha scatW
  exact is_sd_alpha_eq hS i

/-- `‖μ‖ α_i ≤ 2/(p(1 − p))` for the copy reflection `1 + p(S_ii − 1)` of a unitary `S`. -/
private theorem is_mean_alpha_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * scatAlpha S i ≤ 2 / (p * (1 - p)) := by
  have hd := is_alpha_eq hS i
  have hs := is_sd_diag_le hS i
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hR : 0 < 2 / (p * (1 - p)) := by positivity
  have hα0 : 0 ≤ scatAlpha S i := Finset.sum_nonneg fun j _ => sq_nonneg _
  set s := S i i with hsdef
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have : scatAlpha S i = 0 := by rw [hd, heq]; ring
    rw [this, mul_zero]
    exact hR.le
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hb : b = (1 - p : ℝ) + (p : ℂ) * s := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq, ← hsdef]
    push_cast; ring
  have hbsq : 2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖b‖ ^ 2 := by
    have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    rw [hb, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith [mul_nonneg hp0.le hp0.le]
  have h1s : 0 < 1 - s.re := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by positivity) hbsq
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b
    nlinarith
  have hμ := is_sd_closeMean_le (ν := ν) hβ hb1
  have h2 : 1 / (1 - ‖b‖) ≤ 2 / (1 - ‖b‖ ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [norm_nonneg b]
  have h3 : 2 / (1 - ‖b‖ ^ 2) ≤ 2 / (2 * p * (1 - p) * (1 - s.re)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hbsq
  calc ‖closeMean ν β b‖ * scatAlpha S i
      ≤ (2 / (2 * p * (1 - p) * (1 - s.re))) * (2 * (1 - s.re)) := by
        rw [hd]
        exact mul_le_mul (hμ.trans (h2.trans h3)) le_rfl (by linarith) (by positivity)
    _ = 2 / (p * (1 - p)) := by
        field_simp

end EtaBound

section EtaPt

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift]

/-- `η_i α_i` is bounded at a sample with nonnegative strengths when `n_cp τ ≥ 1`. -/
theorem is_eta_alpha_le (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (i : Site e.N) :
    initial_eta e w A y i * scatAlpha (e.state w A y) i ≤
      2 / (copyBeta e.τ e.ncp * e.τ) + 8 := by
  have hS := is_tm_state_unit' e hw hτ0 hτ1.le A y
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hω := is_sd_copyOmega_mem (ncp := e.ncp) hτ0 hτ1.le (e.closed A) i
  have hp0 := is_sd_copyP_nonneg (ncp := e.ncp) hτ0.le hτ1.le (e.closed A) i
  have hp1 : copyP e.τ (e.closed A) i ≤ 1 := by
    refine (copyP_le hτ0 hτ1.le hncp (e.closed A) i).trans ?_
    rw [div_le_one (by positivity)]
    exact hp
  have hα0 : 0 ≤ scatAlpha (e.state w A y) i := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hα4 := is_se_alpha_le hS i
  have hB0 : 0 ≤ 2 / (copyBeta e.τ e.ncp * e.τ) := by
    have := mul_pos hβ hτ0
    positivity
  have hmu : ‖e.copyMean w A y i‖ * scatAlpha (e.state w A y) i ≤
      2 / (copyBeta e.τ e.ncp * e.τ) := by
    unfold Experiment.copyMean
    split_ifs with hn
    · obtain ⟨hq0, hq1⟩ := is_sd_copyP_bounds hncp hτ0 hτ1 (e.closed A) i hn
      have hpp := is_sd_pp_ge hncp hτ0 hτ1 (e.closed A) i hn
      refine (is_mean_alpha_le hS i hq0 hq1 e.shift hβ).trans ?_
      have := mul_pos hβ hτ0
      exact div_le_div_of_nonneg_left (by norm_num) this hpp
    · simp only [norm_zero, zero_mul]; exact hB0
  have h2 : 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i ≤ 2 := by
    linarith [hω.1]
  have h2' : (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) *
      scatAlpha (e.state w A y) i ≤ 2 * 4 :=
    mul_le_mul h2 hα4 hα0 (by norm_num)
  unfold initial_eta
  nlinarith

/-- A pointwise bound for the angular test `E_m` at a sample with nonnegative strengths. -/
theorem is_E_pt (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (x : ℝ × ℝ) :
    0 ≤ testE (scatW (e.state w A y)) (initial_eta e w A y) m x ∧
      testE (scatW (e.state w A y)) (initial_eta e w A y) m x ≤
        64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
  have h := is_E_le (S := e.state w A y) (η := initial_eta e w A y)
    (fun i => is_eta_nonneg e hτ0 hτ1 w A y i) hm x
  refine ⟨h.1, h.2.trans ?_⟩
  have hsum : ∑ i, initial_eta e w A y i * scatAlpha (e.state w A y) i ≤
      ∑ _i : Site e.N, (2 / (copyBeta e.τ e.ncp * e.τ) + 8) :=
    Finset.sum_le_sum fun i _ => is_eta_alpha_le e hτ0 hτ1 hncp hp hw A y i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul] at hsum
  push_cast at hsum
  nlinarith

end EtaPt

section GAvg

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

/-- The `g`-average over the centre `y` of the box average of a function of the sample is the
box integral of that function. -/
theorem is_gavg_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (μ : Measure X)
    [IsFiniteMeasure μ] {F : X → ℝ × ℝ → ℝ}
    (hF : Measurable fun p : X × (ℝ × ℝ) => F p.1 p.2) {B : ℝ}
    (hb : ∀ᵐ a ∂μ, ∀ x, |F a x| ≤ B) :
    ∫ q, (∫ x in torusBox N, g (q.1 - x) * F q.2 x)
        ∂((volume.restrict (torusBox N)).prod μ) =
      ∫ a, (∫ x in torusBox N, F a x) ∂μ := by
  have hfin := is_tm_box_finite N
  set ν : Measure (ℝ × ℝ) := volume.restrict (torusBox N) with hν
  have hBg : 0 ≤ C₀ / L ^ 2 := le_trans (hg.nonneg 0) (hg.le 0)
  have hGm := is_gint_meas (N := N) (X := X) hg.meas hF
  have hbpt : ∀ a, (∀ x, |F a x| ≤ B) → ∀ y,
      |∫ x in torusBox N, g (y - x) * F a x| ≤ C₀ / L ^ 2 * B * ν.real Set.univ := by
    intro a ha y
    have hB : 0 ≤ B := (abs_nonneg _).trans (ha 0)
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => g (y - x) * F a x)
      (C := C₀ / L ^ 2 * B) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg _)]
        exact mul_le_mul (hg.le _) (ha x) (abs_nonneg _) hBg)
    rw [Real.norm_eq_abs] at this
    exact this
  have hint : Integrable (fun q : (ℝ × ℝ) × X => ∫ x in torusBox N, g (q.1 - x) * F q.2 x)
      (ν.prod μ) := by
    refine Integrable.of_bound hGm.aestronglyMeasurable (C₀ / L ^ 2 * B * ν.real Set.univ) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hb] with q hq
    rw [Real.norm_eq_abs]
    exact hbpt q.2 hq q.1
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hb] with a ha
  have hAm : Measurable fun x : ℝ × ℝ => F a x :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hjoint : Integrable (Function.uncurry fun (y x : ℝ × ℝ) => g (y - x) * F a x) (ν.prod ν) := by
    have hm : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => g (r.1 - r.2) * F a r.2 :=
      (hg.meas.comp (measurable_fst.sub measurable_snd)).mul (hAm.comp measurable_snd)
    have hB : 0 ≤ B := (abs_nonneg _).trans (ha 0)
    refine Integrable.of_bound hm.aestronglyMeasurable (C₀ / L ^ 2 * B) ?_
    exact ae_of_all _ fun r => by
      show ‖g (r.1 - r.2) * F a r.2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg _)]
      exact mul_le_mul (hg.le _) (ha r.2) (abs_nonneg _) hBg
  rw [integral_integral_swap hjoint]
  have : ∀ x : ℝ × ℝ, ∫ y, g (y - x) * F a x ∂ν = F a x := fun x => by
    rw [integral_mul_const, is_tm_dens_shift hg x, one_mul]
  simp only [this]

end GAvg

section Bounds2

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift]

theorem is_Ebar_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) (y0 : ℝ × ℝ) :
    0 ≤ initial_ebar e g m y0 w A y ∧
      initial_ebar e g m y0 w A y ≤ 64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
  have hEm : Measurable fun x => testE (scatW (e.state w A y)) (initial_eta e w A y) m x := by
    have h := (is_E_meas (X := Unit) (N := e.N) (S := fun _ => e.state w A y)
      (fun i k => measurable_const) (η := fun _ => initial_eta e w A y) (fun i => measurable_const)
      m).comp (f := fun x : ℝ × ℝ => ((), x)) (measurable_const.prodMk measurable_id)
    exact h
  exact is_gaverage_le e hg hEm (fun x => (is_E_pt e hτ0 hτ1 hncp hp hw hm A y x).1)
    (fun x => (is_E_pt e hτ0 hτ1 hncp hp hw hm A y x).2) y0

private theorem is_initial_sum_le {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) :
    ∑ j, siteEnergy (e.initial w) j ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have := transEnergy_le (is_se_initial_unitary e hw)
  rwa [transEnergy_eq_sum_siteEnergy] at this

private theorem is_boxAvg_le {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {l : ℕ} (hl1 : 1 ≤ l) (z : Site e.N) :
    boxAvg e.N l (siteEnergy (e.initial w)) z ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have hl : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    nlinarith
  have hd : ∀ j, 0 ≤ siteEnergy (e.initial w) j := fun j => is_sd_site_nonneg _ j
  unfold boxAvg
  have h1 : ∑ x ∈ boxSq e.N l z, siteEnergy (e.initial w) x ≤ ∑ j, siteEnergy (e.initial w) j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hd j
  have h2 : 0 ≤ ∑ x ∈ boxSq e.N l z, siteEnergy (e.initial w) x :=
    Finset.sum_nonneg fun j _ => hd j
  calc ((l : ℝ) ^ 2)⁻¹ * ∑ x ∈ boxSq e.N l z, siteEnergy (e.initial w) x
      ≤ 1 * ∑ x ∈ boxSq e.N l z, siteEnergy (e.initial w) x :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hl) h2
    _ ≤ _ := by rw [one_mul]; exact h1.trans (is_initial_sum_le e hw)

private theorem is_exc_le {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {l : ℕ} (hl1 : 1 ≤ l) {c : ℝ}
    (hc : 0 ≤ c) {m : ℕ} (x : ℝ × ℝ) :
    initial_exc e m l c w x ≤ (e.N : ℝ) ^ 2 * (sphereC e.N 1 ^ 2 * 4 *
      ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2))) := by
  unfold initial_exc
  have : ∀ z : Site e.N, kerP e.N m x (siteEmb z) *
      max (boxAvg e.N l (siteEnergy (e.initial w)) z - c) 0 ≤
      sphereC e.N 1 ^ 2 * 4 * ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)) := fun z => by
    have hk := (is_tm_kerP (N := e.N) m).2.1 x (siteEmb z)
    have hmx : max (boxAvg e.N l (siteEnergy (e.initial w)) z - c) 0 ≤
        (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) :=
      max_le (by linarith [is_boxAvg_le e hw hl1 z]) (by positivity)
    exact mul_le_mul hk.2 hmx (le_max_right _ _) (by positivity)
  calc _ ≤ ∑ _z : Site e.N, sphereC e.N 1 ^ 2 * 4 *
      ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)) := Finset.sum_le_sum fun z _ => this z
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast; ring

private theorem is_R_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) {l : ℕ} (hl1 : 1 ≤ l) {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (y0 : ℝ × ℝ) :
    0 ≤ ∫ x in torusBox e.N, g (y0 - x) * initial_exc e m l c w x ∧
      ∫ x in torusBox e.N, g (y0 - x) * initial_exc e m l c w x ≤
        (e.N : ℝ) ^ 2 * (sphereC e.N 1 ^ 2 * 4 *
          ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2))) := by
  have hRm : Measurable fun x => initial_exc e m l c w x :=
    (is_exc_meas e m l c).comp (measurable_const.prodMk measurable_id)
  exact is_gaverage_le e hg hRm (fun x => is_exc_nonneg e m l c w x)
    (fun x => is_exc_le e hw hl1 hc x) y0

end Bounds2

section FCont

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift]

theorem is_marks_nonneg {w : e.Sample} (hw : ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M) :
    ∀ x, 0 ≤ w.2 x := fun x => by
  rcases hw x with h | h <;> rw [h]
  exact (Real.exp_pos _).le

theorem is_cNorm1_pt (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m) ∧
      cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m) ≤
        8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8) := by
  have hS := is_tm_state_unit' e hw hτ0 hτ1.le A y
  have hN : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
  refine ⟨mul_nonneg (by positivity) (integral_nonneg fun x => abs_nonneg _), ?_⟩
  refine (is_sd_GL_le (e.state w A y) (fun i => is_eta_nonneg e hτ0 hτ1 w A y i) hm).trans ?_
  have hsite : ∀ i, initial_eta e w A y i * siteEnergy (e.state w A y) i ≤
      8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8) := fun i => by
    have hd := is_sd_site_le hS i
    have hα := is_alpha_eq hS i
    have hη := is_eta_nonneg e hτ0 hτ1 w A y i
    have hb := is_eta_alpha_le e hτ0 hτ1 hncp hp hw A y i
    have h1 : siteEnergy (e.state w A y) i ≤
        8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * scatAlpha (e.state w A y) i := by
      rw [hα]
      have : 16 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (e.state w A y i i).re) =
          8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * (2 * (1 - (e.state w A y i i).re)) := by ring
      linarith
    calc initial_eta e w A y i * siteEnergy (e.state w A y) i
        ≤ initial_eta e w A y i * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 *
          scatAlpha (e.state w A y) i) := mul_le_mul_of_nonneg_left h1 hη
      _ = 8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * (initial_eta e w A y i * scatAlpha (e.state w A y) i) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsite i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul] at hsum
  push_cast at hsum
  have : ((e.N : ℝ) ^ 2)⁻¹ * ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 *
      (2 / (copyBeta e.τ e.ncp * e.τ) + 8))) =
      8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8) := by
    field_simp
  calc ((e.N : ℝ) ^ 2)⁻¹ * ∑ i, initial_eta e w A y i * siteEnergy (e.state w A y) i
      ≤ ((e.N : ℝ) ^ 2)⁻¹ * ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 *
        (2 / (copyBeta e.τ e.ncp * e.τ) + 8))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := this

theorem is_f_meas (m : ℕ) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      cNorm1 e.N (testE (scatW (e.state p.1 A p.2)) (initial_eta e p.1 A p.2) m) :=
  is_cNorm1_meas (N := e.N) (X := e.Sample × (Fin e.m → ℝ))
    (F := fun a x => testE (scatW (e.state a.1 A a.2)) (initial_eta e a.1 A a.2) m x)
    (is_E_meas (N := e.N) (X := e.Sample × (Fin e.m → ℝ))
      (S := fun a => e.state a.1 A a.2) (fun i k => is_sd_state_meas e A i k)
      (η := fun a => initial_eta e a.1 A a.2) (fun i => is_eta_meas e A i) m)

variable [IsFiniteMeasure e.law]

theorem is_law_marks : ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := is_tm_law_marks e

theorem is_f_bound (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) :
    ∀ᵐ w ∂e.law, ∀ A y, |cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m)| ≤
      8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8) := by
  filter_upwards [is_law_marks e] with w hw A y
  have := is_cNorm1_pt e hτ0 hτ1 hncp hp (is_marks_nonneg e hw) hm A y
  rw [abs_of_nonneg this.1]
  exact this.2

theorem is_f_cont (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) :
    Continuous fun s => e.mean (fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m)) s :=
  is_sd_mean_cont e (G := fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m))
    (is_f_meas e m) (is_f_bound e hτ0 hτ1 hncp hp hm)

theorem is_f_nonneg (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ e.mean (fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m)) s :=
  is_sd_mean_nonneg e hs fun w A y => by
    exact mul_nonneg (by positivity) (integral_nonneg fun x => abs_nonneg _)

end FCont

section NodeInt

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {ng : ℕ}
  (gr : GridNodes ng)

theorem is_ae_law {P : e.Sample → Prop} (h : ∀ᵐ w ∂e.law, P w) :
    ∀ᵐ ω ∂(e.gridLaw hν gr), P ω.1 := by
  show ∀ᵐ ω ∂(e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)), P ω.1
  exact (Measure.quasiMeasurePreserving_fst (μ := e.law)
    (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)).ae h

private theorem is_nodeE_meas (m k : ℕ) :
    Measurable fun p : e.GridΩ ng × (ℝ × ℝ) =>
      testE (scatW (e.state p.1.1 (clockRung p.1.2 k) (clockY p.1.2 k)))
        (initial_eta e p.1.1 (clockRung p.1.2 k) (clockY p.1.2 k)) m p.2 :=
  is_E_meas (N := e.N) (X := e.GridΩ ng)
    (S := fun ω => e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k))
    (fun i j => is_tm_grid_meas e (G := fun w A y => e.state w A y i j)
      (fun A => is_sd_state_meas e A i j) k)
    (η := fun ω i => initial_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k) i)
    (fun i => is_tm_grid_meas e (G := fun w A y => initial_eta e w A y i)
      (fun A => is_eta_meas e A i) k) m

theorem is_E_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (k : ℕ) :
    ∫ q, initial_ebar e g m q.1 q.2.1 (clockRung q.2.2 k) (clockY q.2.2 k)
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) =
      (e.N : ℝ) ^ 2 * e.mean (fun w A y =>
        cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m)) (clockTime gr k) := by
  have hN : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, ω.1.2 x = 0 ∨ ω.1.2 x = markProb e.M :=
    is_ae_law e gr (is_law_marks e)
  have hb : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, |testE (scatW (e.state ω.1 (clockRung ω.2 k)
      (clockY ω.2 k))) (initial_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m x| ≤
      64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
    filter_upwards [hgood] with ω hω x
    have := is_E_pt e hτ0 hτ1 hncp hp (is_marks_nonneg e hω) hm (clockRung ω.2 k)
      (clockY ω.2 k) x
    rw [abs_of_nonneg this.1]
    exact this.2
  have h1 := is_gavg_int (N := e.N) hg (e.gridLaw hν gr)
    (F := fun ω x => testE (scatW (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
      (initial_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m x) (is_nodeE_meas e m k) hb
  have h2 : ∀ ω : e.GridΩ ng, ω.1 ∈ {w : e.Sample | ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M} →
      ∫ x in torusBox e.N, testE (scatW (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
        (initial_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m x =
      (e.N : ℝ) ^ 2 * cNorm1 e.N (testE (scatW (e.state ω.1 (clockRung ω.2 k)
        (clockY ω.2 k))) (initial_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m) := by
    intro ω hω
    have hω' : ∀ x, 0 ≤ ω.1.2 x := is_marks_nonneg e hω
    unfold cNorm1
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    refine setIntegral_congr_fun (is_tm_box_meas e.N) fun x _ => ?_
    exact (abs_of_nonneg (is_E_pt e hτ0 hτ1 hncp hp hω' hm _ _ x).1).symm
  have hnm := (is_node_mean e gr (G := fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m)) (is_f_meas e m)
    (is_f_bound e hτ0 hτ1 hncp hp hm) k).2
  show ∫ q, (∫ x in torusBox e.N, g (q.1 - x) * testE (scatW (e.state q.2.1
      (clockRung q.2.2 k) (clockY q.2.2 k))) (initial_eta e q.2.1 (clockRung q.2.2 k)
      (clockY q.2.2 k)) m x) ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) = _
  rw [h1]
  have h3 : ∫ ω, (∫ x in torusBox e.N, testE (scatW (e.state ω.1 (clockRung ω.2 k)
      (clockY ω.2 k))) (initial_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m x) ∂(e.gridLaw hν gr) =
      ∫ ω, (e.N : ℝ) ^ 2 * cNorm1 e.N (testE (scatW (e.state ω.1 (clockRung ω.2 k)
        (clockY ω.2 k))) (initial_eta e ω.1 (clockRung ω.2 k) (clockY ω.2 k)) m) ∂(e.gridLaw hν gr) :=
    integral_congr_ae (by filter_upwards [hgood] with ω hω using h2 ω hω)
  rw [h3, integral_const_mul]
  congr 1

end NodeInt

section RInt

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {ng : ℕ}
  (gr : GridNodes ng)

private theorem is_exc_int (m l : ℕ) (c : ℝ) (w : e.Sample) :
    ∫ x in torusBox e.N, initial_exc e m l c w x =
      ∑ z : Site e.N, max (boxAvg e.N l (siteEnergy (e.initial w)) z - c) 0 := by
  have := is_tm_box_finite e.N
  unfold initial_exc
  rw [integral_finsetSum _ fun z _ => ?_]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_mul_const, is_tm_kerP_left (N := e.N) m (siteEmb z), one_mul]
  · have hm : Measurable fun x : ℝ × ℝ => kerP e.N m x (siteEmb z) :=
      (is_tm_kerP (N := e.N) m).1.comp (measurable_id.prodMk measurable_const)
    exact (is_tm_integrableOn_box (hm.mul measurable_const) (B := sphereC e.N 1 ^ 2 * 4 *
      |max (boxAvg e.N l (siteEnergy (e.initial w)) z - c) 0|) fun x => by
        have hk := (is_tm_kerP (N := e.N) m).2.1 x (siteEmb z)
        rw [abs_mul, abs_of_nonneg hk.1]
        exact mul_le_mul_of_nonneg_right hk.2 (abs_nonneg _))

private theorem is_R_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) {l : ℕ}
    (hl1 : 1 ≤ l) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    ∫ q, (∫ x in torusBox e.N, g (q.1 - x) * initial_exc e m l c q.2.1 x)
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) =
      ∑ z : Site e.N, ∫ w, max (boxAvg e.N l (siteEnergy (e.initial w)) z - c) 0 ∂e.law := by
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, ω.1.2 x = 0 ∨ ω.1.2 x = markProb e.M :=
    is_ae_law e gr (is_law_marks e)
  have hF : Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => initial_exc e m l c p.1.1 p.2 :=
    (is_exc_meas e m l c).comp ((measurable_fst.fst).prodMk measurable_snd)
  have hb : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, |initial_exc e m l c ω.1 x| ≤
      (e.N : ℝ) ^ 2 * (sphereC e.N 1 ^ 2 * 4 *
        ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2))) := by
    filter_upwards [hgood] with ω hω x
    rw [abs_of_nonneg (is_exc_nonneg e m l c ω.1 x)]
    exact is_exc_le e (is_marks_nonneg e hω) hl1 hc x
  rw [is_gavg_int (N := e.N) hg (e.gridLaw hν gr) (F := fun ω x => initial_exc e m l c ω.1 x) hF hb]
  have h1 : ∫ ω, (∫ x in torusBox e.N, initial_exc e m l c ω.1 x) ∂(e.gridLaw hν gr) =
      ∫ w, (∫ x in torusBox e.N, initial_exc e m l c w x) ∂e.law := by
    show ∫ ω, (fun w => ∫ x in torusBox e.N, initial_exc e m l c w x) ω.1
      ∂(e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) = _
    rw [integral_fun_fst (fun w => ∫ x in torusBox e.N, initial_exc e m l c w x), probReal_univ,
      one_smul]
  rw [h1]
  simp only [is_exc_int e m l c]
  rw [integral_finsetSum]
  intro z _
  refine Integrable.of_bound (is_exc1_meas e l c z).aestronglyMeasurable
    ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)) ?_
  filter_upwards [is_law_marks e] with w hw
  have hw' := is_marks_nonneg e hw
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [is_boxAvg_le e hw' hl1 z]) (by positivity)

end RInt

section CoreAux

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {ng : ℕ}
  (gr : GridNodes ng)

/-- At a good sample the compensated martingale of the test-form functional is the one of the
`g`-averaged sphere test. -/
theorem is_mart_eq {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (jt : ℕ) (c : ClockSpace (Fin 1) ng e.m) (y0 : ℝ × ℝ) :
    e.gridMart gr (fun _ ω A y' => testAt e.N m g y0 fun X => ∑ a, cRowE
        (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
        (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt (w, c) =
      e.gridMart gr (fun _ ω A y' => initial_phi e g m y0 ω.1 A y') jt (w, c) := by
  have hbr : ∀ A y', testAt e.N m g y0 (fun X => ∑ a, cRowE
      (copyMatrix e.τ (e.closed A) (e.state w A y'))
      (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) = initial_phi e g m y0 w A y' := fun A y' =>
    (is_bridge e hg hτ0 hτ1 hncp hw hm A y' y0).symm
  unfold Experiment.gridMart
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hbr]

theorem is_mart_meas' {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m jt : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      |e.gridMart gr (fun _ ω A y' => initial_phi e g m p.1 ω.1 A y') jt p.2| :=
  continuous_abs.measurable.comp (is_mart_meas e gr hg m jt)

end CoreAux

section Core

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {ng : ℕ}
  (gr : GridNodes ng)

/-- The `g`-average of the sphere test at node `k`, as a function of the centre and the sample. -/
def initial_nodePhi (g : ℝ × ℝ → ℝ) (m k : ℕ) (p : (ℝ × ℝ) × e.GridΩ ng) : ℝ :=
  initial_phi e g m p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k)

/-- The `g`-average of the centroid test at node `k`, as a function of the centre and the
sample. -/
def initial_nodeZ (g : ℝ × ℝ → ℝ) (m k : ℕ) (p : (ℝ × ℝ) × e.GridΩ ng) : ℝ :=
  initial_zbar e g m p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k)

/-- The `g`-average of the angular test at node `k`, as a function of the centre and the
sample. -/
def initial_nodeE (g : ℝ × ℝ → ℝ) (m k : ℕ) (p : (ℝ × ℝ) × e.GridΩ ng) : ℝ :=
  initial_ebar e g m p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k)

theorem is_nodePhi_ae {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (k : ℕ) :
    ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y : ℝ × ℝ,
      |initial_nodePhi e g m k (y, ω)| ≤ 256 * (e.N : ℝ) ^ 2 := by
  filter_upwards [is_ae_law e gr (is_law_marks e)] with ω hω y
  have := is_Phi_bound e hg hτ0 hτ1 (is_marks_nonneg e hω) hm (clockRung ω.2 k) (clockY ω.2 k) y
  unfold initial_nodePhi
  rw [abs_of_nonneg this.1]
  exact this.2

theorem is_nodeZ_ae {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (k : ℕ) :
    ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y : ℝ × ℝ,
      |initial_nodeZ e g m k (y, ω)| ≤ 256 * (e.N : ℝ) ^ 2 := by
  filter_upwards [is_ae_law e gr (is_law_marks e)] with ω hω y
  have := is_Zbar_bound e hg hτ0 hτ1 (is_marks_nonneg e hω) hm (clockRung ω.2 k) (clockY ω.2 k) y
  unfold initial_nodeZ
  rw [abs_of_nonneg this.1]
  exact this.2

theorem is_nodeE_ae {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) (k : ℕ) :
    ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y : ℝ × ℝ,
      |initial_nodeE e g m k (y, ω)| ≤
        64 * ((e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 8)) := by
  filter_upwards [is_ae_law e gr (is_law_marks e)] with ω hω y
  have := is_Ebar_bound e hg hτ0 hτ1 hncp hp (is_marks_nonneg e hω) hm (clockRung ω.2 k)
    (clockY ω.2 k) y
  unfold initial_nodeE
  rw [abs_of_nonneg this.1]
  exact this.2

theorem is_nodePhi_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m k : ℕ) :
    Measurable (initial_nodePhi (ng := ng) e g m k) := is_node_Phi_meas e hg m k

theorem is_nodeZ_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m k : ℕ) :
    Measurable (initial_nodeZ (ng := ng) e g m k) := is_node_Zbar_meas e hg m k

theorem is_nodeE_meas' {g : ℝ × ℝ → ℝ} (hg : Measurable g) (m k : ℕ) :
    Measurable (initial_nodeE (ng := ng) e g m k) := is_node_Ebar_meas e hg m k

/-- The left side of (42.20) as a single integral over the box and the grid law. -/
private theorem is_lhs_rep {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (hS : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt : ℕ) :
    e.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e.N,
        g (y - x) * testQ (scatW (e.nodeS ω jt)) m x) +
      2 * e.cInt hν gr 𝒜 (fun k y ω => ∫ x in torusBox e.N,
        g (y - x) * testZ (scatW (e.nodeS ω k)) Finset.univ m x) jt =
    ((e.N : ℝ) ^ 2)⁻¹ * (∫ p, {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator
        (initial_nodePhi e g m jt) p ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) +
      2 * ∑ k ∈ Finset.range jt, clockStep gr k * ∫ p, {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator
        (initial_nodeZ e g m k) p ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) := by
  have hQ := is_cAvg_eq e gr hS (F := fun y ω => initial_nodePhi e g m jt (y, ω))
    (is_nodePhi_meas e hg.meas m jt) (is_nodePhi_ae e gr hg hτ0 hτ1 hm jt)
  have hZ : ∀ k, e.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e.N,
        g (y - x) * testZ (scatW (e.nodeS ω k)) Finset.univ m x) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator
        (initial_nodeZ e g m k) p ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) :=
    fun k => is_cAvg_eq e gr hS (F := fun y ω => initial_nodeZ e g m k (y, ω))
      (is_nodeZ_meas e hg.meas m k) (is_nodeZ_ae e gr hg hτ0 hτ1 hm k)
  have hQ' : e.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e.N,
        g (y - x) * testQ (scatW (e.nodeS ω jt)) m x) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator
        (initial_nodePhi e g m jt) p ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) :=
    hQ
  rw [hQ']
  unfold Experiment.cInt
  simp only [hZ]
  have key : ∀ (a : ℝ) (f : ℕ → ℝ), ∑ k ∈ Finset.range jt, clockStep gr k * (a * f k) =
      a * ∑ k ∈ Finset.range jt, clockStep gr k * f k := fun a f => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  ring

end Core

section CoreMain

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {ng : ℕ}
  (gr : GridNodes ng)

theorem is_ind_integrable {S : Set ((ℝ × ℝ) × e.GridΩ ng)} (hS : MeasurableSet S)
    {G : (ℝ × ℝ) × e.GridΩ ng → ℝ} (hG : Measurable G) {B : ℝ}
    (hb : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ y : ℝ × ℝ, |G (y, ω)| ≤ B) :
    Integrable (S.indicator G) ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  refine is_integrable_Λ e gr (hG.indicator hS) (B := B) ?_
  filter_upwards [hb] with ω hω y
  by_cases h : (y, ω) ∈ S
  · rw [Set.indicator_of_mem h]; exact hω y
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact (abs_nonneg _).trans (hω y)

/-- The pointwise inequality behind (42.20): the selected sphere test and twice the selected
centroid integral are bounded by the initial excess, the angular cost and the martingale. -/
private theorem is_core_pt {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {l : ℕ} (hl1 : 1 ≤ l) (hlN : l ≤ e.N) (hln : (l : ℝ) ≤ 2 ^ m)
    {c : ℝ} (hc : 0 ≤ c) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdrift : ∀ {w : e.Sample}, (∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M) →
      ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (x : ℝ × ℝ),
      clockGen (fun _ => e.shift) (fun A' y' _ => testQ (scatW (e.state w A' y')) m x) A y 0 +
          2 * testZ (scatW (e.state w A y)) Finset.univ m x ≤
        Cd * testE (scatW (e.state w A y)) (initial_eta e w A y) m x)
    (S : Set ((ℝ × ℝ) × e.GridΩ ng)) (jt : ℕ) (p : (ℝ × ℝ) × e.GridΩ ng)
    (hmk : ∀ x, p.2.1.2 x = 0 ∨ p.2.1.2 x = markProb e.M) :
    S.indicator (initial_nodePhi e g m jt) p +
        2 * ∑ k ∈ Finset.range jt, clockStep gr k * S.indicator (initial_nodeZ e g m k) p ≤
      289 * 289 * c * S.indicator (fun _ => (1 : ℝ)) p +
        289 * (∫ x in torusBox e.N, g (p.1 - x) * initial_exc e m l c p.2.1 x) +
        Cd * (∑ k ∈ Finset.range jt, clockStep gr k * initial_nodeE e g m k p) +
        |e.gridMart gr (fun _ ω A y' => testAt e.N m g p.1 fun X => ∑ a, cRowE
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
          (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt p.2| := by
  have hw : ∀ x, 0 ≤ p.2.1.2 x := is_marks_nonneg e hmk
  have hR := is_R_bound e hg hw hl1 hc (m := m) p.1
  have hE : ∀ k, 0 ≤ initial_nodeE e g m k p := fun k =>
    (is_Ebar_bound e hg hτ0 hτ1 hncp hp hw hm (clockRung p.2.2 k) (clockY p.2.2 k) p.1).1
  have hhE : 0 ≤ ∑ k ∈ Finset.range jt, clockStep gr k * initial_nodeE e g m k p :=
    Finset.sum_nonneg fun k _ => mul_nonneg (is_tm_step_nonneg gr k) (hE k)
  by_cases hpS : p ∈ S
  · simp only [Set.indicator_of_mem hpS]
    have hpath := is_path e hg hτ0 hτ1 hncp hw hm hCd (hdrift hmk) gr jt p.2.2 p.1
    have hinit := is_init_pointwise e hg hτ0 hτ1 hncp hw hm hl1 hlN hln hc p.1
    rw [is_rung_zero e p.2.2, is_Y_zero e p.2.2] at hpath
    have hM := le_abs_self (e.gridMart gr (fun _ ω A y' => testAt e.N m g p.1 fun X => ∑ a, cRowE
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
          (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt p.2)
    unfold initial_nodePhi initial_nodeZ initial_nodeE
    linarith
  · simp only [Set.indicator_of_notMem hpS, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    have := abs_nonneg (e.gridMart gr (fun _ ω A y' => testAt e.N m g p.1 fun X => ∑ a, cRowE
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
          (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt p.2)
    nlinarith [hR.1, hhE]

end CoreMain

section CoreInt

private theorem is_alg (V a IA Sm Cd F IM : ℝ) (hV : V ≠ 0) :
    V⁻¹ * (a * IA + 289 * Sm + Cd * (V * F) + IM) =
      a * (V⁻¹ * IA) + 289 * (V⁻¹ * Sm) + Cd * F + V⁻¹ * IM := by
  field_simp

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law] {ng : ℕ}
  (gr : GridNodes ng)

/-- (42.20) before the angular cost and the martingale bound: the selected sphere test and twice
the selected centroid integral are bounded by the initial excess, the angular term at the grid
nodes and the mean absolute martingale. -/
theorem is_core {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hp : 1 ≤ (e.ncp : ℝ) * e.τ) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ e.N) {l : ℕ} (hl1 : 1 ≤ l) (hlN : l ≤ e.N) (hln : (l : ℝ) ≤ 2 ^ m)
    {c : ℝ} (hc : 0 ≤ c) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdrift : ∀ {w : e.Sample}, (∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M) →
      ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (x : ℝ × ℝ),
      clockGen (fun _ => e.shift) (fun A' y' _ => testQ (scatW (e.state w A' y')) m x) A y 0 +
          2 * testZ (scatW (e.state w A y)) Finset.univ m x ≤
        Cd * testE (scatW (e.state w A y)) (initial_eta e w A y) m x)
    {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (hS : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt : ℕ) :
    e.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e.N,
        g (y - x) * testQ (scatW (e.nodeS ω jt)) m x) +
      2 * e.cInt hν gr 𝒜 (fun k y ω => ∫ x in torusBox e.N,
        g (y - x) * testZ (scatW (e.nodeS ω k)) Finset.univ m x) jt ≤
    289 * 289 * c * e.cAvg hν gr 𝒜 (fun _ _ => 1) +
      289 * (((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N, ∫ w,
        max (boxAvg e.N l (siteEnergy (e.initial w)) z - c) 0 ∂e.law) +
      Cd * (∑ k ∈ Finset.range jt, clockStep gr k * e.mean (fun w A y =>
        cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m)) (clockTime gr k)) +
      e.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e.gridMart gr (fun _ ω A y' =>
        testAt e.N m g y fun X => ∑ a, cRowE
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
          (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt ω|) := by
  classical
  have hVpos : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  set Λ : Measure ((ℝ × ℝ) × e.GridΩ ng) :=
    (volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr) with hΛ
  set S : Set ((ℝ × ℝ) × e.GridΩ ng) := {p | p.2 ∈ 𝒜 p.1} with hSdef
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, ω.1.2 x = 0 ∨ ω.1.2 x = markProb e.M :=
    is_ae_law e gr (is_law_marks e)
  have hgoodΛ : ∀ᵐ p ∂Λ, ∀ x, p.2.1.2 x = 0 ∨ p.2.1.2 x = markProb e.M :=
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
      (ν := e.gridLaw hν gr)).ae hgood
  -- the martingale integrand
  set Mf : (ℝ × ℝ) × e.GridΩ ng → ℝ := fun p => |e.gridMart gr (fun _ ω A y' =>
      testAt e.N m g p.1 fun X => ∑ a, cRowE (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
        (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt p.2| with hMf
  set Mφ : (ℝ × ℝ) × e.GridΩ ng → ℝ := fun p =>
    |e.gridMart gr (fun _ ω A y' => initial_phi e g m p.1 ω.1 A y') jt p.2| with hMφ
  have hMeq : ∀ᵐ p ∂Λ, Mf p = Mφ p := by
    filter_upwards [hgoodΛ] with p hp
    have := is_mart_eq e gr hg hτ0 hτ1 hncp (is_marks_nonneg e hp) hm jt p.2.2 p.1
    simp only [hMf, hMφ]
    rw [show p.2 = (p.2.1, p.2.2) from rfl, this]
  have hMφint : Integrable Mφ Λ := by
    refine is_integrable_Λ e gr (is_mart_meas' e gr hg.meas m jt) (B := ∑ k ∈ Finset.range jt,
      (2 * (256 * (e.N : ℝ) ^ 2) + clockStep gr k * (e.m * (2 * (256 * (e.N : ℝ) ^ 2))))) ?_
    filter_upwards [hgood] with ω hω y
    have := is_mart_bound e hg hτ0 hτ1 (is_marks_nonneg e hω) hm gr jt ω.2 y
    simp only [hMφ]
    rw [abs_abs]
    exact this
  have hMint : Integrable Mf Λ := hMφint.congr (hMeq.mono fun p hp => hp.symm)
  -- the representations
  have hlhs := is_lhs_rep e gr hg hτ0 hτ1 hm hS jt
  have hA : e.cAvg hν gr 𝒜 (fun _ _ => 1) = ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, S.indicator
      (fun _ => (1 : ℝ)) p ∂Λ :=
    is_cAvg_eq e gr hS (F := fun _ _ => (1 : ℝ)) measurable_const
      (B := 1) (ae_of_all _ fun ω y => by simp)
  have hM : e.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e.gridMart gr (fun _ ω A y' =>
        testAt e.N m g y fun X => ∑ a, cRowE
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
          (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt ω|) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, Mf p ∂Λ :=
    is_cAvg_univ e gr (F := fun y ω => |e.gridMart gr (fun _ ω A y' =>
        testAt e.N m g y fun X => ∑ a, cRowE
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))
          (fun c' : CopyIdx (Site e.N) e.ncp => X c'.1) a) jt ω|) hMint
  -- integrability of the pieces
  have hiPQ : Integrable (S.indicator (initial_nodePhi e g m jt)) Λ :=
    is_ind_integrable e gr hS (is_nodePhi_meas e hg.meas m jt)
      (is_nodePhi_ae e gr hg hτ0 hτ1 hm jt)
  have hiZ : ∀ k, Integrable (S.indicator (initial_nodeZ e g m k)) Λ := fun k =>
    is_ind_integrable e gr hS (is_nodeZ_meas e hg.meas m k) (is_nodeZ_ae e gr hg hτ0 hτ1 hm k)
  have hiE : ∀ k, Integrable (initial_nodeE e g m k) Λ := fun k =>
    is_integrable_Λ e gr (is_nodeE_meas' e hg.meas m k)
      (is_nodeE_ae e gr hg hτ0 hτ1 hncp hp hm k)
  have hiA : Integrable (S.indicator (fun _ => (1 : ℝ))) Λ :=
    is_ind_integrable e gr hS measurable_const (B := 1) (ae_of_all _ fun ω y => by simp)
  have hRm : Measurable fun q : (ℝ × ℝ) × e.GridΩ ng =>
      ∫ x in torusBox e.N, g (q.1 - x) * initial_exc e m l c q.2.1 x :=
    is_gint_meas (N := e.N) (X := e.GridΩ ng) hg.meas
      (F := fun ω x => initial_exc e m l c ω.1 x)
      ((is_exc_meas e m l c).comp ((measurable_fst.fst).prodMk measurable_snd))
  have hiR : Integrable (fun q : (ℝ × ℝ) × e.GridΩ ng =>
      ∫ x in torusBox e.N, g (q.1 - x) * initial_exc e m l c q.2.1 x) Λ := by
    refine is_integrable_Λ e gr hRm (B := (e.N : ℝ) ^ 2 * (sphereC e.N 1 ^ 2 * 4 *
      ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)))) ?_
    filter_upwards [hgood] with ω hω y
    have := is_R_bound e hg (is_marks_nonneg e hω) hl1 hc (m := m) y
    rw [abs_of_nonneg this.1]
    exact this.2
  -- the integrated inequality
  have hmono : ∫ p, (S.indicator (initial_nodePhi e g m jt) p +
        2 * ∑ k ∈ Finset.range jt, clockStep gr k * S.indicator (initial_nodeZ e g m k) p) ∂Λ ≤
      ∫ p, (289 * 289 * c * S.indicator (fun _ => (1 : ℝ)) p +
        289 * (∫ x in torusBox e.N, g (p.1 - x) * initial_exc e m l c p.2.1 x) +
        Cd * (∑ k ∈ Finset.range jt, clockStep gr k * initial_nodeE e g m k p) + Mf p) ∂Λ := by
    refine integral_mono_ae ?_ ?_ ?_
    · exact hiPQ.add ((integrable_finsetSum _ fun k _ => (hiZ k).const_mul _).const_mul _)
    · exact (((hiA.const_mul _).add (hiR.const_mul _)).add
        ((integrable_finsetSum _ fun k _ => (hiE k).const_mul _).const_mul _)).add hMint
    · filter_upwards [hgoodΛ] with p hpt
      exact is_core_pt e gr hg hτ0 hτ1 hncp hp hm hl1 hlN hln hc hCd hdrift S jt p hpt
  have hL : ∫ p, (S.indicator (initial_nodePhi e g m jt) p +
        2 * ∑ k ∈ Finset.range jt, clockStep gr k * S.indicator (initial_nodeZ e g m k) p) ∂Λ =
      ∫ p, S.indicator (initial_nodePhi e g m jt) p ∂Λ +
        2 * ∑ k ∈ Finset.range jt, clockStep gr k * ∫ p, S.indicator (initial_nodeZ e g m k) p ∂Λ := by
    rw [integral_add hiPQ ((integrable_finsetSum _ fun k _ => (hiZ k).const_mul _).const_mul _),
      integral_const_mul, integral_finsetSum _ fun k _ => (hiZ k).const_mul _]
    simp only [integral_const_mul]
  have hRr : ∫ p, (289 * 289 * c * S.indicator (fun _ => (1 : ℝ)) p +
        289 * (∫ x in torusBox e.N, g (p.1 - x) * initial_exc e m l c p.2.1 x) +
        Cd * (∑ k ∈ Finset.range jt, clockStep gr k * initial_nodeE e g m k p) + Mf p) ∂Λ =
      289 * 289 * c * ∫ p, S.indicator (fun _ => (1 : ℝ)) p ∂Λ +
        289 * ∫ p, (∫ x in torusBox e.N, g (p.1 - x) * initial_exc e m l c p.2.1 x) ∂Λ +
        Cd * (∑ k ∈ Finset.range jt, clockStep gr k * ∫ p, initial_nodeE e g m k p ∂Λ) +
        ∫ p, Mf p ∂Λ := by
    have hI1 : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
        289 * 289 * c * S.indicator (fun _ => (1 : ℝ)) p) Λ := hiA.const_mul _
    have hI2 : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
        289 * (∫ x in torusBox e.N, g (p.1 - x) * initial_exc e m l c p.2.1 x)) Λ := hiR.const_mul _
    have hI3 : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
        Cd * ∑ k ∈ Finset.range jt, clockStep gr k * initial_nodeE e g m k p) Λ :=
      (integrable_finsetSum _ fun k _ => (hiE k).const_mul _).const_mul _
    have hI12 : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
        289 * 289 * c * S.indicator (fun _ => (1 : ℝ)) p +
          289 * (∫ x in torusBox e.N, g (p.1 - x) * initial_exc e m l c p.2.1 x)) Λ := hI1.add hI2
    have hI123 : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
        289 * 289 * c * S.indicator (fun _ => (1 : ℝ)) p +
          289 * (∫ x in torusBox e.N, g (p.1 - x) * initial_exc e m l c p.2.1 x) +
          Cd * ∑ k ∈ Finset.range jt, clockStep gr k * initial_nodeE e g m k p) Λ := hI12.add hI3
    rw [integral_add hI123 hMint, integral_add hI12 hI3, integral_add hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ => (hiE k).const_mul _]
    simp only [integral_const_mul]
  have hEk : ∀ k, ∫ p, initial_nodeE e g m k p ∂Λ = (e.N : ℝ) ^ 2 * e.mean (fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m)) (clockTime gr k) :=
    fun k => is_E_int e gr hg hτ0 hτ1 hncp hp hm k
  have hRI := is_R_int e gr hg hl1 hc m
  rw [hL, hRr, hRI] at hmono
  simp only [hEk] at hmono
  have hsum : ∑ k ∈ Finset.range jt, clockStep gr k * ((e.N : ℝ) ^ 2 * e.mean (fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m)) (clockTime gr k)) =
      (e.N : ℝ) ^ 2 * ∑ k ∈ Finset.range jt, clockStep gr k * e.mean (fun w A y =>
      cNorm1 e.N (testE (scatW (e.state w A y)) (initial_eta e w A y) m)) (clockTime gr k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum] at hmono
  rw [hlhs, hA, hM]
  have hVi : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  exact (mul_le_mul_of_nonneg_left hmono hVi).trans (le_of_eq (is_alg _ _ _ _ _ _ _ hVpos.ne'))

end CoreInt

section Riemann

theorem is_time_zero {ng : ℕ} (gr : GridNodes ng) : clockTime gr 0 = 0 := by
  simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero

/-- A left Riemann sum of a continuous function on a fine grid exceeds the integral by at most
`η`, when the function is nonnegative. -/
theorem is_riemann {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    (hf0 : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ f s) {η : ℝ} (hη : 0 < η) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ {ng : ℕ} (gr : GridNodes ng), GridFits gr h₀ T → ∀ jt, jt ≤ ng →
      ∑ k ∈ Finset.range jt, clockStep gr k * f (clockTime gr k) ≤
        (∫ s in (0 : ℝ)..T, f s) + η := by
  have huc : UniformContinuousOn f (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1 huc (η / T) (by positivity)
  refine ⟨δ / 2, by positivity, fun {ng} gr hfit jt hjt => ?_⟩
  have h0 := is_time_zero gr
  have hmono := is_tm_time_mono gr
  have hnodes : ∀ k ≤ ng, clockTime gr k ∈ Set.Icc (0 : ℝ) T := fun k hk =>
    ⟨h0 ▸ hmono (Nat.zero_le k), hfit.2 ▸ hmono hk⟩
  have hstep : ∀ k ∈ Finset.range jt, clockStep gr k * f (clockTime gr k) ≤
      (∫ s in clockTime gr k..clockTime gr (k + 1), f s) + clockStep gr k * (η / T) := by
    intro k hk
    have hkn : k < ng := lt_of_lt_of_le (Finset.mem_range.1 hk) hjt
    have hk1 := hnodes k hkn.le
    have hk2 := hnodes (k + 1) hkn
    have hle : clockTime gr k ≤ clockTime gr (k + 1) := hmono (Nat.le_succ k)
    have hmesh : clockStep gr k ≤ δ / 2 := hfit.1 k hkn
    have hint := intervalIntegral.integral_mono_on hle
      ((continuous_const (y := f (clockTime gr k) - η / T)).intervalIntegrable (μ := volume) _ _)
      (hf.intervalIntegrable (μ := volume) (clockTime gr k) (clockTime gr (k + 1)))
      (fun s hs => by
        have hs' : s ∈ Set.Icc (0 : ℝ) T := ⟨hk1.1.trans hs.1, hs.2.trans hk2.2⟩
        have hd : dist (clockTime gr k) s < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1])]
          unfold clockStep at hmesh
          linarith [hs.2]
        have := hδf _ hk1 s hs' hd
        rw [Real.dist_eq] at this
        have := (abs_lt.1 this).2
        linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    unfold clockStep
    nlinarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := f) (μ := volume) (a := fun k => clockTime gr k) (n := jt)
    (fun k _ => hf.intervalIntegrable (μ := volume) _ _)
  rw [hadj, h0] at hsum
  have hjtT : clockTime gr jt ∈ Set.Icc (0 : ℝ) T := hnodes jt hjt
  have hI : (∫ s in (0 : ℝ)..clockTime gr jt, f s) ≤ ∫ s in (0 : ℝ)..T, f s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 (clockTime gr jt))
      (hf.intervalIntegrable (μ := volume) (clockTime gr jt) T)]
    have : 0 ≤ ∫ s in clockTime gr jt..T, f s :=
      intervalIntegral.integral_nonneg hjtT.2 (fun s hs => hf0 s ⟨hjtT.1.trans hs.1, hs.2⟩)
    linarith
  have hst : ∑ k ∈ Finset.range jt, clockStep gr k ≤ T := is_tm_steps_le gr hfit.2 hjt
  have hη' : (∑ k ∈ Finset.range jt, clockStep gr k) * (η / T) ≤ η := by
    calc (∑ k ∈ Finset.range jt, clockStep gr k) * (η / T) ≤ T * (η / T) :=
          mul_le_mul_of_nonneg_right hst (by positivity)
      _ = η := by field_simp
  linarith

end Riemann

section Energy

variable (e : Experiment) [hν : IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law]

theorem is_trans_nonneg (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ transEnergy (e.state w A y) := by
  rw [transEnergy_eq_sum_siteEnergy]
  exact Finset.sum_nonneg fun i _ => is_sd_site_nonneg _ i

theorem is_D_bound (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) :
    ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  filter_upwards [is_law_marks e] with w hw A y
  rw [abs_of_nonneg (is_trans_nonneg e w A y)]
  exact transEnergy_le (is_tm_state_unit' e (is_marks_nonneg e hw) hτ0 hτ1.le A y)

theorem is_D_cont (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) :
    Continuous fun s => e.mean (fun w A y => transEnergy (e.state w A y)) s :=
  is_sd_mean_cont e (G := fun w A y => transEnergy (e.state w A y)) (fun A => is_sd_trans_meas e A)
    (is_D_bound e hτ0 hτ1)

theorem is_energy_cont (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) : Continuous e.energy := by
  unfold Experiment.energy
  exact continuous_const.mul (is_D_cont e hτ0 hτ1)

/-- The angular cost term of (42.20): `K (ε + e^{−T}) V⁻¹ ∫₀ᵀ E d ≤ K (ε + e^{−T}) T 𝔣`, and
`(ε + e^{−T}) T 𝔣 ≥ 0`, for an experiment satisfying the incident estimate (41.9). -/
theorem is_angular_fsup {κc q ε T : ℝ} (hT : 0 < T) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hinc : IncidentHyp e κc q ε T) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ (ε + Real.exp (-T)) * T * e.fsup T ∧
      K * (ε + Real.exp (-T)) * ((e.N : ℝ) ^ 2)⁻¹ *
        (∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s) ≤
      K * (ε + Real.exp (-T)) * T * e.fsup T := by
  have hN : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  have hDc := is_D_cont e hτ0 hτ1
  have hEc := is_energy_cont e hτ0 hτ1
  have hD0 : ∀ s, 0 ≤ s → 0 ≤ e.mean (fun w A y => transEnergy (e.state w A y)) s :=
    fun s hs => is_sd_mean_nonneg e hs fun w A y => is_trans_nonneg e w A y
  have heT := Real.exp_pos (-T)
  by_cases ha : 0 ≤ ε + Real.exp (-T)
  · have hbdd : BddAbove (e.energy '' Set.Icc 0 T) := (isCompact_Icc.image hEc).bddAbove
    have hle : ∀ s ∈ Set.Icc (0 : ℝ) T, e.energy s ≤ e.fsup T := fun s hs =>
      le_csSup hbdd ⟨s, hs, rfl⟩
    have hen0 : ∀ s, 0 ≤ s → 0 ≤ e.energy s := fun s hs => by
      unfold Experiment.energy
      exact mul_nonneg (by positivity) (hD0 s hs)
    have hf0 : 0 ≤ e.fsup T := (hen0 0 le_rfl).trans (hle 0 ⟨le_rfl, hT.le⟩)
    have hint : ((e.N : ℝ) ^ 2)⁻¹ * (∫ s in (0 : ℝ)..T,
        e.mean (fun w A y => transEnergy (e.state w A y)) s) ≤ T * e.fsup T := by
      rw [← intervalIntegral.integral_const_mul]
      calc ∫ s in (0 : ℝ)..T, ((e.N : ℝ) ^ 2)⁻¹ *
            e.mean (fun w A y => transEnergy (e.state w A y)) s
          = ∫ s in (0 : ℝ)..T, e.energy s := rfl
        _ ≤ ∫ s in (0 : ℝ)..T, e.fsup T :=
            intervalIntegral.integral_mono_on hT.le
              (hEc.intervalIntegrable (μ := volume) _ _)
              (continuous_const.intervalIntegrable (μ := volume) _ _) hle
        _ = T * e.fsup T := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    refine ⟨mul_nonneg (mul_nonneg ha hT.le) hf0, ?_⟩
    have := mul_le_mul_of_nonneg_left hint (mul_nonneg hK ha)
    calc K * (ε + Real.exp (-T)) * ((e.N : ℝ) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..T,
          e.mean (fun w A y => transEnergy (e.state w A y)) s
        = K * (ε + Real.exp (-T)) * (((e.N : ℝ) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..T,
          e.mean (fun w A y => transEnergy (e.state w A y)) s) := by ring
      _ ≤ K * (ε + Real.exp (-T)) * (T * e.fsup T) := this
      _ = _ := by ring
  · push_neg at ha
    have hε : ε < 0 := by linarith
    have hD : ∀ s ∈ Set.Icc (0 : ℝ) T,
        e.mean (fun w A y => transEnergy (e.state w A y)) s = 0 := by
      intro s hs
      have h1 := hinc.2 s hs
      have h2 : 0 ≤ e.mean (fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
          if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
            siteEnergy (e.state w A y) i) s :=
        is_sd_mean_nonneg e hs.1 fun w A y => Finset.sum_nonneg fun i _ =>
          mul_nonneg (add_nonneg (norm_nonneg _) (by split_ifs <;> norm_num)) (is_sd_site_nonneg _ i)
      have h3 := hD0 s hs.1
      nlinarith
    have hE : e.energy '' Set.Icc 0 T = {0} := by
      ext x
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, hs, rfl⟩
        unfold Experiment.energy
        rw [hD s hs, mul_zero]
      · rintro rfl
        refine ⟨0, ⟨le_rfl, hT.le⟩, ?_⟩
        unfold Experiment.energy
        rw [hD 0 ⟨le_rfl, hT.le⟩, mul_zero]
    have hf : e.fsup T = 0 := by
      unfold Experiment.fsup
      rw [hE, csSup_singleton]
    have hI : ∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => by
        rw [Set.uIcc_of_le hT.le] at hs
        exact hD s hs)]
      simp
    rw [hf, hI]
    simp

end Energy

/-- (42.20): the initial bound for selected centres, with `p_𝒜 = V⁻¹ ∫_y Pr(𝒜_y)` and
`δ₀^box = E_z (Q_z^box(l₀, 0) − C_box K)₊`, `l₀ ≤ R_m ≤ L ≤ N`, under (41.9) with threshold
`q > 0`, for `M > 0` and a law of mass at most one, a nonempty box (`l₀ ≥ 1`) and events
`𝒜_y` jointly measurable in the centre and the sample. -/
theorem initial_selected {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, 2 < T → 0 < q → 0 < e.τ →
      e.τ ≤ Real.exp (-(2 * T)) → (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T) →
    ∀ (m : ℕ) (L : ℝ), (2 : ℝ) ^ m ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N C₀ L g →
    ∀ (l₀ : ℕ), 0 < l₀ → (l₀ : ℝ) ≤ 2 ^ m → ∀ Cbox K : ℝ, 0 < Cbox → 0 < K →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} → ∀ (jt : ℕ), jt ≤ ng →
      let gQ := fun (y : ℝ × ℝ) (ω : e'.GridΩ ng) => ∫ x in torusBox e'.N, g (y - x) *
        testQ (scatW (e'.nodeS ω jt)) m x
      let gZ := fun (k : ℕ) (y : ℝ × ℝ) (ω : e'.GridΩ ng) => ∫ x in torusBox e'.N, g (y - x) *
        testZ (scatW (e'.nodeS ω k)) Finset.univ m x
      let pA := e'.cAvg hν gr 𝒜 fun _ _ => 1
      let δbox := ((e'.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e'.N, ∫ w,
        max (boxAvg e'.N l₀ (siteEnergy (e'.initial w)) z - Cbox * K) 0 ∂e'.law
      let 𝔣 := e'.fsup T
      e'.cAvg hν gr 𝒜 gQ + 2 * e'.cInt hν gr 𝒜 gZ jt ≤
        C * Cbox * K * pA + C * δbox + C * (ε + Real.exp (-T)) * T * 𝔣 +
          C * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣) + η := by
  obtain ⟨c₀, Cd, hc₀, hCd, hdr⟩ := is_drift hχ
  obtain ⟨Ca, hCa, hang⟩ := sphere_angular_cost hχ
  obtain ⟨Cm, hCm, htm⟩ := test_martingale hχ C₀ hC₀
  refine ⟨289 * 289 + Cd * Ca + Cm, by positivity, ?_⟩
  intro e heχ hM hmass T κc q ε hT hq hτ0 hτT hinc m L hmL hLN g hg l₀ hl₀ hl₀m Cbox K hCbox hK
    η hη
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hm : (2 : ℝ) ^ m ≤ e.N := hmL.trans hLN
  have hT0 : 0 < T := by linarith
  have hηd : 0 < η / (6 * Cd) := by positivity
  obtain ⟨nA, hnA⟩ := hang e heχ T κc q ε hT hτ0 hτT hinc m hm (η / (6 * Cd)) hηd
  obtain ⟨nM, hnM⟩ := htm e heχ hmass T hT0 hτ0 hτ1 m L hmL hLN g hg (η / 3) (by positivity)
  refine ⟨max (max nA nM) (⌈32 / e.τ⌉₊ + ⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1),
    fun ncp hncp => ?_⟩
  intro e'
  have hnA' : nA ≤ ncp := ((le_max_left _ _).trans (le_max_left _ _)).trans hncp
  have hnM' : nM ≤ ncp := ((le_max_right _ _).trans (le_max_left _ _)).trans hncp
  have hnP : ⌈32 / e.τ⌉₊ + ⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1 ≤ ncp :=
    (le_max_right _ _).trans hncp
  have hncp0 : 0 < ncp := by omega
  have hp : 1 ≤ (ncp : ℝ) * e.τ := by
    have h1 : 32 / e.τ ≤ ncp :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈32 / e.τ⌉₊ ≤ ncp))
    rw [div_le_iff₀ hτ0] at h1
    linarith
  have hang' := hnA ncp hnA'
  obtain ⟨hν, h₀M, hh₀M, hMart⟩ := hnM ncp hnM'
  haveI hνI : IsProbabilityMeasure e'.shift := hν
  haveI : IsFiniteMeasure e'.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hfc := is_f_cont e' hτ0 hτ1 hncp0 hp hm
  obtain ⟨h₀R, hh₀R, hRiem⟩ := is_riemann hfc hT0
    (fun s hs => is_f_nonneg e' hτ0 hτ1 hncp0 hp hm hs.1) hηd
  refine ⟨hν, min h₀M h₀R, lt_min hh₀M hh₀R, ?_⟩
  intro ng gr hfit 𝒜 hS jt hjt
  intro gQ gZ pA δbox 𝔣
  have hfitM : GridFits gr h₀M T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_left _ _), hfit.2⟩
  have hfitR : GridFits gr h₀R T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_right _ _), hfit.2⟩
  have hl1 : 1 ≤ l₀ := hl₀
  have hlN : l₀ ≤ e'.N := by
    have : (l₀ : ℝ) ≤ e.N := hl₀m.trans hm
    exact_mod_cast this
  have hc : 0 ≤ Cbox * K := by positivity
  have hcore : e'.cAvg hν gr 𝒜 gQ + 2 * e'.cInt hν gr 𝒜 gZ jt ≤
      289 * 289 * (Cbox * K) * pA + 289 * δbox + Cd * (∑ k ∈ Finset.range jt, clockStep gr k *
        e'.mean (fun w A y => cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m))
          (clockTime gr k)) +
      e'.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e'.gridMart gr (fun _ ω A y' =>
        testAt e'.N m g y fun X => ∑ a, cRowE
          (copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y'))
          (fun c' : CopyIdx (Site e'.N) e'.ncp => X c'.1) a) jt ω|) :=
    is_core e' gr hg hτ0 hτ1 hncp0 hp hm hl1 hlN hl₀m hc hCd.le
      (fun hmk A y x => hdr e' heχ hM hτ0 hτ1 hnP hmk m hm A y x) hS jt
  have hriem := hRiem gr hfitR jt hjt
  have hfs := is_angular_fsup e' hT0 hτ0 hτ1 (hinc ncp hncp0) hCa.le
  obtain ⟨hm1, -, -⟩ := hMart ng gr hfitM 0 le_rfl (fun _ => 0) jt hjt
  have hη6 : Cd * (η / (6 * Cd)) = η / 6 := by field_simp
  have hpA : 0 ≤ pA :=
    mul_nonneg (by positivity) (setIntegral_nonneg (is_tm_box_meas _) fun y _ =>
      integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hδ : 0 ≤ δbox :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
      integral_nonneg fun w => le_max_right _ _)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hmL
  have hX4 : 0 ≤ (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣) := by positivity
  have hang2 : (∫ s in (0 : ℝ)..T, e'.mean (fun w A y =>
      cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) s) ≤
      Ca * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ * (∫ s in (0 : ℝ)..T,
        e'.mean (fun w A y => transEnergy (e'.state w A y)) s) + η / (6 * Cd) := hang'
  have hriem' : ∑ k ∈ Finset.range jt, clockStep gr k * e'.mean (fun w A y =>
      cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) (clockTime gr k) ≤
      (∫ s in (0 : ℝ)..T, e'.mean (fun w A y =>
        cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) s) + η / (6 * Cd) :=
    hriem
  have hCd0 := hCd.le
  have hF : Cd * ∑ k ∈ Finset.range jt, clockStep gr k * e'.mean (fun w A y =>
      cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) (clockTime gr k) ≤
      Cd * (Ca * (ε + Real.exp (-T)) * T * 𝔣) + η / 6 + η / 6 := by
    have h1 : ∑ k ∈ Finset.range jt, clockStep gr k * e'.mean (fun w A y =>
        cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) (clockTime gr k) ≤
        Ca * (ε + Real.exp (-T)) * T * 𝔣 + η / (6 * Cd) + η / (6 * Cd) := by
      linarith [hfs.2]
    calc _ ≤ Cd * (Ca * (ε + Real.exp (-T)) * T * 𝔣 + η / (6 * Cd) + η / (6 * Cd)) :=
          mul_le_mul_of_nonneg_left h1 hCd0
      _ = Cd * (Ca * (ε + Real.exp (-T)) * T * 𝔣) + η / 6 + η / 6 := by
          rw [mul_add, mul_add, hη6]
  have hat : 0 ≤ (ε + Real.exp (-T)) * T * 𝔣 := hfs.1
  have h1 : 0 ≤ (Cd * Ca + Cm) * (Cbox * K * pA) := by positivity
  have h2 : 0 ≤ (289 * 289 - 289 + Cd * Ca + Cm) * δbox :=
    mul_nonneg (by nlinarith [mul_pos hCd hCa]) hδ
  have h3 : 0 ≤ (289 * 289 + Cm) * ((ε + Real.exp (-T)) * T * 𝔣) := by positivity
  have h4 : 0 ≤ (289 * 289 + Cd * Ca) * ((2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣)) := by positivity
  have hmm : e'.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e'.gridMart gr (fun _ ω A y' =>
        testAt e'.N m g y fun X => ∑ a, cRowE
          (copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y'))
          (fun c' : CopyIdx (Site e'.N) e'.ncp => X c'.1) a) jt ω|) ≤
      Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣) + η / 3 := hm1
  nlinarith [hcore, hF, hmm, h1, h2, h3, h4, hη]

end Anderson2D.Variation
