module

public import Anderson2D.Profiles.LinkWeights
public import Anderson2D.Profiles.Sphere
public import Anderson2D.Profiles.JumpVariance
public import Anderson2D.Profiles.LocalAperture
public import Anderson2D.Profiles.Retained
public import Anderson2D.Variation.VectorData

/-!
# The test and the kernel of the spatial lower bound, §44.1.2

The entries `Y_{ik}` of `S X S^* − X` for complex vector data, the commutator identity
`[S, X] = Y + Y B`, the Harnack bound of `G`, the comparisons of `(r′)²` with `G r²`, the row
bound (44.9), and the lower bound on the diagonal `D′_j`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- The sphere data as complex vectors. -/
def fsCplx {N : ℕ} (f : Site N → EuclideanSpace ℝ (Fin 5)) (i : Site N) :
    EuclideanSpace ℂ (Fin 5) :=
  WithLp.toLp 2 fun c => ((WithLp.ofLp (f i) c : ℝ) : ℂ)

/-- The entry `Y_{ik}` of `Y = S X S^* − X` for complex vector data (§44.1.1). -/
def testVar {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : Matrix ι ι ℂ) (X : ι → H) (i k : ι) : H :=
  (∑ l, (S i l * star (S k l)) • X l) - if i = k then X i else 0

/-- `|Y_{ik}|² = vecYsq` for real sphere data. -/
theorem testVar_norm_sq {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) (i k : Site N) :
    ‖testVar S (fsCplx f) i k‖ ^ 2 = vecYsq S f i k := by
  simp only [testVar, fsCplx, vecYsq, vecY, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  split_ifs with h
  all_goals simp only [PiLp.sub_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  all_goals ring_nf

/-- `C = [S, X] = Y + Y B`, `B = S − 1`, for unitary `S` (§44.1.1). -/
theorem testVar_comm {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (X : ι → H)
    (i j : ι) :
    S i j • (X j - X i) = testVar S X i j + ∑ k, (S - 1) k j • testVar S X i k := by
  have hu : ∀ l m, ∑ k, star (S k l) * S k m = if l = m then 1 else 0 := fun l m => by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) l) m
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have h1 : ∑ k, (S - 1) k j • testVar S X i k =
      (∑ k, S k j • testVar S X i k) - testVar S X i j := by
    simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∑ k, S k j • testVar S X i k = S i j • X j - S i j • X i := by
    simp only [testVar, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    congr 1
    · rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      have : ∀ l, ∑ k, S k j * (S i l * star (S k l)) = S i l * if l = j then 1 else 0 := by
        intro l
        rw [← hu l j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [this, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    · simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h1, h2, smul_sub]
  abel

/-! ### Kernel facts on the continuous torus, (42.1) [eq:Y1] and (42.13) [eq:SG5] -/

section Kernel

private theorem spt_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem spt_box_sub (N : ℕ) :
    torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem spt_cpt (N : ℕ) : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
  isCompact_Icc.prod isCompact_Icc

private theorem spt_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (spt_box_sub N)) (spt_cpt N).measure_lt_top

private theorem spt_box2_fin (N : ℕ) : volume (torusBox N ×ˢ torusBox N) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (spt_box_fin N) (spt_box_fin N)

private theorem spt_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

/-- A bounded measurable function times a continuous one is integrable on the box. -/
private theorem spt_int1 (N : ℕ) {ψ u : ℝ × ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (spt_intOn_bdd (spt_box_fin N) hψ hB) hu.continuousOn
    (spt_box_meas N) (spt_cpt N) (spt_box_sub N)

/-- A bounded measurable function times a continuous one is integrable on the square of the
box. -/
private theorem spt_int2 (N : ℕ) {ψ u : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N ×ˢ torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (spt_intOn_bdd (spt_box2_fin N) hψ hB) hu.continuousOn
    ((spt_box_meas N).prod (spt_box_meas N)) ((spt_cpt N).prod (spt_cpt N))
    (Set.prod_mono (spt_box_sub N) (spt_box_sub N))

private theorem spt_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (torusBox N ×ˢ torusBox N)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hF

private theorem spt_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

private theorem spt_chordVec_sub_sq (N : ℕ) (x y : ℝ × ℝ) :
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
  have e1 := spt_chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := spt_chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

private theorem spt_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem spt_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem spt_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem spt_ico_reflect {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (c - t) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_left]
  have h := hg.intervalIntegral_add_eq (c - T) 0
  rw [zero_add] at h
  rw [show c - 0 = c - T + T by ring]
  exact h

private theorem spt_ico_shift {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Function.Periodic f T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, f (t - c) = ∫ t in Set.Ico 0 T, f t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hf.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

private theorem spt_box_reflect (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h1 : ∀ a b, f (a + N, b) = f (a, b)) (h2 : ∀ a b, f (a, b + N) = f (a, b))
    (c : ℝ × ℝ) : ∫ x in torusBox N, f (c - x) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (c - x)) (torusBox N) :=
    (hf.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (spt_cpt N) |>.mono_set (spt_box_sub N)
  have i2 : IntegrableOn f (torusBox N) :=
    hf.continuousOn.integrableOn_compact (spt_cpt N) |>.mono_set (spt_box_sub N)
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (c - (a, b))
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (c.1 - a, b) := by
        congr 1
        funext a
        exact spt_ico_reflect hN (fun b => f (c.1 - a, b)) (fun b => h2 _ b) c.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) :=
        spt_ico_reflect hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b))
          (fun a => by simp only [h1]) c.1

/-- The mass of a torus density at a shifted argument: `∫_y g(y − x) dy = 1`. -/
private theorem spt_dens_shift {N : ℕ} {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (y : ℝ × ℝ) : ∫ x in torusBox N, g (x - y) = 1 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB : ∀ x, |g x| ≤ C₀ / L ^ 2 := fun x => by
    rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x
  have i1 : IntegrableOn (fun x => g (x - y)) (torusBox N) :=
    spt_intOn_bdd (spt_box_fin N) (hg.meas.comp (measurable_id.sub measurable_const))
      (fun x => hB _)
  have i2 : IntegrableOn g (torusBox N) := spt_intOn_bdd (spt_box_fin N) hg.meas hB
  rw [← hg.mass]
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  have p1 : ∀ a b, g (a + N, b) = g (a, b) := fun a b => by
    simpa using (hg.periodic (a, b)).1
  have p2 : ∀ a b, g (a, b + N) = g (a, b) := fun a b => by
    simpa using (hg.periodic (a, b)).2
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a - y.1, b) := by
        congr 1
        funext a
        exact spt_ico_shift hN (fun b => g (a - y.1, b)) (fun b => p2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), g (a, b) :=
        spt_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), g (a, b))
          (fun a => by simp only [p1]) y.1

private theorem spt_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have := spt_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / s ^ 2 := by positivity
  positivity

private theorem spt_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (spt_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem spt_lam_congr (N : ℕ) (s : ℝ) {x y x' y' : ℝ × ℝ}
    (h : ‖chordVec N x - chordVec N y‖ ^ 2 = ‖chordVec N x' - chordVec N y'‖ ^ 2) :
    sphereLam N s x y = sphereLam N s x' y' := by
  simp only [sphereLam, lamRaw, h]

private theorem spt_lam_abs (N : ℕ) {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    |sphereLam N R x y| ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) h2)
    (sq_nonneg _)

private theorem spt_kernel_comm (N : ℕ) [NeZero N] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x z : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N a x y * sphereLam N b y z =
      ∫ y in torusBox N, sphereLam N b x y * sphereLam N a y z := by
  have hf : Continuous fun y => sphereLam N a x y * sphereLam N b y z :=
    (spt_lam_cont' N ha continuous_const continuous_id).mul
      (spt_lam_cont' N hb continuous_id continuous_const)
  have hr := spt_box_reflect N hf
    (fun c d => by simp only [sphereLam, lamRaw, spt_chordVec_add_fst])
    (fun c d => by simp only [sphereLam, lamRaw, spt_chordVec_add_snd]) (x + z)
  rw [← hr]
  refine setIntegral_congr_fun (spt_box_meas N) fun y _ => ?_
  rw [mul_comm]
  congr 1
  · apply spt_lam_congr
    rw [spt_chordVec_sub_sq N (x + z - y) z, spt_chordVec_sub_sq N x y]
    congr 4
    abel
  · apply spt_lam_congr
    rw [spt_chordVec_sub_sq N x (x + z - y), spt_chordVec_sub_sq N y z]
    congr 4
    abel

private theorem spt_fubini (N : ℕ) {ψ u : ℝ × ℝ → ℝ} {K : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u)
    (hK : Continuous (Function.uncurry K)) :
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
  refine spt_swap N (F := fun y w => ψ w * (K w y * u y)) ?_
  exact spt_int2 N (ψ := fun p => ψ p.2) (u := fun p => K p.2 p.1 * u p.1)
    (hψ.comp measurable_snd) (fun p => hB p.2)
    ((hK.comp (continuous_snd.prodMk continuous_fst)).mul (hu.comp continuous_fst))

private theorem spt_param (N : ℕ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have hae : torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
    rw [torusBox, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set hae
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (spt_cpt N)

private theorem spt_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact spt_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine spt_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      spt_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem spt_kerP_cont1 (N n : ℕ) (x : ℝ × ℝ) : Continuous fun z => kerP N n z x :=
  (spt_kerP_cont N n).comp (continuous_id.prodMk continuous_const)

private theorem spt_kerP_cont2 (N n : ℕ) (z : ℝ × ℝ) : Continuous fun x => kerP N n z x :=
  (spt_kerP_cont N n).comp (continuous_const.prodMk continuous_id)

private theorem spt_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) :
    0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (spt_box_meas N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

/-- `P_n` has mass one in its first variable. -/
private theorem spt_kerP_left (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [spt_swap N (F := fun x y => sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)]
    · simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
      exact ih z
    · have hc : Continuous (Function.uncurry fun x y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) :=
        (spt_lam_cont N hR).mul ((spt_kerP_cont1 N n z).comp continuous_snd)
      exact (hc.continuousOn.integrableOn_compact ((spt_cpt N).prod (spt_cpt N))).mono_set
        (Set.prod_mono (spt_box_sub N) (spt_box_sub N))

/-- The commutation `P_k ∗ λ_s = λ_s ∗ P_k` on the torus. -/
private theorem spt_kerP_comm (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (k : ℕ) (x z : ℝ × ℝ) :
    ∫ y in torusBox N, kerP N k x y * sphereLam N s y z =
      ∫ y in torusBox N, sphereLam N s x y * kerP N k y z := by
  induction k generalizing x z with
  | zero =>
    have := spt_kernel_comm N (one_pos : (0 : ℝ) < 1) hs x z
    simpa only [kerP] using this
  | succ k ih =>
    have ha : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hPc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N k p.1 p.2 := spt_kerP_cont N k
    have hu1 : Continuous fun y => sphereLam N s y z :=
      spt_lam_cont' N hs continuous_id continuous_const
    have hu2 : Continuous fun y => kerP N k y z := spt_kerP_cont1 N k z
    change ∫ y in torusBox N, (∫ w in torusBox N, sphereLam N (2 ^ (k + 1)) x w * kerP N k w y) *
        sphereLam N s y z =
      ∫ w in torusBox N, sphereLam N s x w *
        ∫ y in torusBox N, sphereLam N (2 ^ (k + 1)) w y * kerP N k y z
    generalize (2 : ℝ) ^ (k + 1) = a at ha ⊢
    rw [spt_fubini N (ψ := fun w => sphereLam N a x w) (u := fun y => sphereLam N s y z)
      (K := fun w y => kerP N k w y)
      (spt_lam_cont' N ha continuous_const continuous_id).measurable (spt_lam_abs N ha x) hu1 hPc]
    simp_rw [ih]
    have h1 := spt_fubini N (ψ := fun w => sphereLam N a x w) (u := fun y => kerP N k y z)
      (K := fun w y => sphereLam N s w y)
      (spt_lam_cont' N ha continuous_const continuous_id).measurable (spt_lam_abs N ha x) hu2
      (spt_lam_cont N hs)
    have h2 := spt_fubini N (ψ := fun w => sphereLam N s x w) (u := fun y => kerP N k y z)
      (K := fun w y => sphereLam N a w y)
      (spt_lam_cont' N hs continuous_const continuous_id).measurable (spt_lam_abs N hs x) hu2
      (spt_lam_cont N ha)
    rw [← h1]
    simp_rw [spt_kernel_comm N ha hs x]
    exact h2

end Kernel

/-! ### The kernel `G_{n,y}` of (42.13) [eq:SG5] -/

section GKer

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem spt_g_abs (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) : |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
private theorem spt_G_meas (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    have hF : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 :=
      (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
        ((spt_kerP_cont N n).measurable.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `0 ≤ G_{n,y}(x) ≤ ‖g‖_∞`. -/
private theorem spt_G_bound (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact ⟨hg.nonneg _, hg.le _⟩
  | succ n =>
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x ∧
      ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
    refine ⟨setIntegral_nonneg (spt_box_meas N) fun z _ =>
      mul_nonneg (hg.nonneg _) (spt_kerP_nonneg N n z x), ?_⟩
    have hPi : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      ((spt_kerP_cont1 N n x).continuousOn.integrableOn_compact (spt_cpt N)).mono_set
        (spt_box_sub N)
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
          refine setIntegral_mono_on (spt_int1 N (hg.meas.comp
            (measurable_const.sub measurable_id)) (fun z => spt_g_abs hg _)
            (spt_kerP_cont1 N n x)) (Integrable.const_mul hPi _) (spt_box_meas N) fun z _ =>
            mul_le_mul_of_nonneg_right (hg.le _) (spt_kerP_nonneg N n z x)
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, spt_kerP_left, mul_one]

private theorem spt_G_abs (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    |gKer N n g y x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (spt_G_bound hg n y x).1]; exact (spt_G_bound hg n y x).2

private theorem spt_G_int (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : IntegrableOn (fun x => gKer N n g y x * u x) (torusBox N) :=
  spt_int1 N (ψ := fun x => gKer N n g y x)
    ((spt_G_meas hg n).comp (measurable_const.prodMk measurable_id))
    (fun x => spt_G_abs hg n y x) hu

private theorem spt_G_int2 (hg : TorusDensity N C₀ L g) (n : ℕ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) :
    IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 * u p.2)
      (torusBox N ×ˢ torusBox N) :=
  spt_int2 N (ψ := fun p => gKer N n g p.1 p.2) (u := fun p => u p.2) (spt_G_meas hg n)
    (fun p => spt_G_abs hg n p.1 p.2) (hu.comp continuous_snd)

/-- `∫_y G_{n,y}(x) dy = 1`. -/
private theorem spt_G_mass (hg : TorusDensity N C₀ L g) (n : ℕ) (x : ℝ × ℝ) :
    ∫ y in torusBox N, gKer N n g y x = 1 := by
  cases n with
  | zero => exact spt_dens_shift hg x
  | succ n =>
    change ∫ y in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
    rw [spt_swap N (F := fun y z => g (y - z) * kerP N n z x)]
    · simp only [integral_mul_const, spt_dens_shift hg, one_mul]
      exact spt_kerP_left N n x
    · exact spt_int2 N (ψ := fun p => g (p.1 - p.2)) (u := fun p => kerP N n p.2 x)
        (hg.meas.comp (measurable_fst.sub measurable_snd)) (fun p => spt_g_abs hg _)
        ((spt_kerP_cont1 N n x).comp continuous_snd)

/-- `∫_y ∫_x G_{n,y}(x) u(x) dx dy = ∫_x u(x) dx`. -/
private theorem spt_G_swap (hg : TorusDensity N C₀ L g) (n : ℕ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) :
    ∫ y in torusBox N, ∫ x in torusBox N, gKer N n g y x * u x = ∫ x in torusBox N, u x := by
  rw [spt_swap N (F := fun y x => gKer N n g y x * u x) (spt_G_int2 hg n hu)]
  simp only [integral_mul_const, spt_G_mass hg n, one_mul]

/-- `∫_x G_{n,y}(x) λ_{2^n}(x − p) dx = G_{n+1,y}(p)`: the factor `λ_{2^n}` of `G`. -/
private theorem spt_G_lam (hg : TorusDensity N C₀ L g) (n : ℕ) (y p : ℝ × ℝ) :
    ∫ x in torusBox N, gKer N n g y x * sphereLam N (2 ^ n) x p = gKer N (n + 1) g y p := by
  cases n with
  | zero => simp only [pow_zero]; rfl
  | succ n =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ x in torusBox N, (∫ z in torusBox N, g (y - z) * kerP N n z x) *
        sphereLam N (2 ^ (n + 1)) x p =
      ∫ z in torusBox N, g (y - z) *
        ∫ x in torusBox N, sphereLam N (2 ^ (n + 1)) z x * kerP N n x p
    rw [spt_fubini N (ψ := fun z => g (y - z)) (u := fun x => sphereLam N (2 ^ (n + 1)) x p)
      (K := fun z x => kerP N n z x) (hg.meas.comp (measurable_const.sub measurable_id))
      (fun z => spt_g_abs hg _) (spt_lam_cont' N hR continuous_id continuous_const)
      (spt_kerP_cont N n)]
    simp_rw [spt_kerP_comm N hR n]

end GKer

/-! ### The Harnack factor of `λ_R`, §44.1.2 [step:FS2] -/

/-- `1 + b²/R² ≤ (1 + D/R)² (1 + a²/R²)` for `b ≤ a + D`, squared and inverted. -/
private theorem spt_ratio {R a b D : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hab : b ≤ a + D) :
    4 / (R ^ 2 * (1 + a ^ 2 / R ^ 2) ^ 2) ≤
      (1 + D / R) ^ 4 * (4 / (R ^ 2 * (1 + b ^ 2 / R ^ 2) ^ 2)) := by
  have hs : a ^ 2 / R ^ 2 = (a / R) ^ 2 := by rw [div_pow]
  have ht : b ^ 2 / R ^ 2 = (b / R) ^ 2 := by rw [div_pow]
  rw [hs, ht]
  have hs0 : 0 ≤ a / R := div_nonneg ha hR.le
  have ht0 : 0 ≤ b / R := div_nonneg hb hR.le
  have hδ : 0 ≤ D / R := div_nonneg hD hR.le
  have hts : b / R ≤ a / R + D / R := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hab hR.le
  generalize a / R = s at hs0 hts
  generalize b / R = t at ht0 hts
  generalize D / R = δ at hδ hts
  have ht2 : t ^ 2 ≤ (s + δ) ^ 2 := pow_le_pow_left₀ ht0 hts 2
  have key : 1 + t ^ 2 ≤ (1 + δ) ^ 2 * (1 + s ^ 2) := by
    nlinarith [mul_nonneg hδ (sq_nonneg (s - 1)), mul_nonneg hδ (sq_nonneg s),
      mul_nonneg (sq_nonneg s) (sq_nonneg δ)]
  have key2 : (1 + t ^ 2) ^ 2 ≤ (1 + δ) ^ 4 * (1 + s ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) key 2
    calc (1 + t ^ 2) ^ 2 ≤ ((1 + δ) ^ 2 * (1 + s ^ 2)) ^ 2 := this
      _ = (1 + δ) ^ 4 * (1 + s ^ 2) ^ 2 := by ring
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hR2 : 0 ≤ 4 * R ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key2 hR2]

/-- `λ_R(w − i) ≤ (1 + r_{ik}/R)⁴ λ_R(w − k)`. -/
private theorem spt_lam_harnack (N : ℕ) {R : ℝ} (hR : 0 < R) (w : ℝ × ℝ) (i k : Site N) :
    sphereLam N R w (siteEmb i) ≤
      (1 + ‖siteVec N i - siteVec N k‖ / R) ^ 4 * sphereLam N R w (siteEmb k) := by
  unfold sphereLam lamRaw
  have hab : ‖chordVec N w - siteVec N k‖ ≤
      ‖chordVec N w - siteVec N i‖ + ‖siteVec N i - siteVec N k‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h := spt_ratio hR (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hab
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- `P_n(z, i) ≤ (1 + r_{ik}/2^n)⁴ P_n(z, k)`, from the last factor `λ_{2^n}` of `P_n`. -/
private theorem spt_kerP_harnack (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) (i k : Site N) :
    kerP N n z (siteEmb i) ≤
      (1 + ‖siteVec N i - siteVec N k‖ / 2 ^ n) ^ 4 * kerP N n z (siteEmb k) := by
  cases n with
  | zero =>
    have h := spt_lam_harnack N one_pos z i k
    change sphereLam N 1 z _ ≤ (1 + _ / 2 ^ 0) ^ 4 * sphereLam N 1 z _
    simpa only [pow_zero] using h
  | succ n =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (siteEmb i) ≤
      _ * ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (siteEmb k)
    rw [← spt_kerP_comm N hR n, ← spt_kerP_comm N hR n, ← integral_const_mul]
    have hc : ∀ p : ℝ × ℝ, Continuous fun w => kerP N n z w * sphereLam N (2 ^ (n + 1)) w p :=
      fun p => (spt_kerP_cont2 N n z).mul (spt_lam_cont' N hR continuous_id continuous_const)
    refine setIntegral_mono_on
      (((hc _).continuousOn.integrableOn_compact (spt_cpt N)).mono_set (spt_box_sub N))
      (Integrable.const_mul (((hc _).continuousOn.integrableOn_compact (spt_cpt N)).mono_set
        (spt_box_sub N)) _) (spt_box_meas N) fun w _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (spt_lam_harnack N hR w i k) (spt_kerP_nonneg N n z w)

/-- `T √(ab) ≥ b` and `√(ab) ≤ T b` from `b ≤ T² a`, `a ≤ T² b`. -/
private theorem spt_sqrt_two {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (h1 : b ≤ T ^ 2 * a) (h2 : a ≤ T ^ 2 * b) :
    b ≤ T * Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ T * b := by
  have hs : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  have hs0 := Real.sqrt_nonneg (a * b)
  constructor
  · refine (pow_le_pow_iff_left₀ hb (mul_nonneg hT hs0) two_ne_zero).1 ?_
    rw [mul_pow, hs]
    nlinarith [mul_le_mul_of_nonneg_right h1 hb]
  · refine (pow_le_pow_iff_left₀ hs0 (mul_nonneg hT hb) two_ne_zero).1 ?_
    rw [mul_pow, hs]
    nlinarith [mul_le_mul_of_nonneg_right h2 hb]

/-! ### Continuity of the sphere data in the centre -/

private theorem spt_test_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := spt_chordVec_cont N
  have h2 : Continuous fun x => fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then 2 * (WithLp.ofLp (R⁻¹ • (siteVec N i - chordVec N x))) ⟨k, h⟩
      else 1 - ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2 := by
    refine continuous_pi fun k => ?_
    by_cases hk : (k : ℕ) < 4
    · simp only [hk, dite_true]
      fun_prop
    · simp only [hk, dite_false]
      fun_prop
  have h1 : Continuous fun x =>
      sphereC N R / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2) :=
    continuous_const.div (by fun_prop) fun x => by positivity
  exact h1.smul ((PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp h2)

private theorem spt_vecYsq_cont {X ι F : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Matrix ι ι ℂ) {f : X → ι → F}
    (hf : ∀ l, Continuous fun x => f x l) (i k : ι) :
    Continuous fun x => vecYsq S (f x) i k := by
  unfold vecYsq vecY
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

/-! ### The diagonal entry against the conformal differential, (42.2) [eq:Y2] -/

/-- `α_j √λ (|Σ_i P_{ji}(X_i − X_j)| − C e_j/R)_+ ≤ |D_j|` from a linear map with
`|L w|² = λ |w|²` and the remainders `|f_l − f_j − L(X_l − X_j)| ≤ C √λ r_{jl}²/R`. -/
private theorem spt_diag_pt {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) {Cs R lam : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam)
    (f : ι → EuclideanSpace ℝ (Fin 5))
    (Lm : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 5))
    (X : ι → EuclideanSpace ℝ (Fin 4)) (j : ι) (hL : ∀ w, ‖Lm w‖ ^ 2 = lam * ‖w‖ ^ 2)
    (hε : ∀ l, ‖f l - f j - Lm (X l - X j)‖ ≤ Cs * Real.sqrt lam * ‖X l - X j‖ ^ 2 / R) :
    scatAlpha S j ^ 2 * lam *
        max 0 (‖∑ i, scatP S j i • (X i - X j)‖ -
          Cs * (rowEn (scatW S) X j / scatAlpha S j) / R) ^ 2 ≤
      vecYsq S f j j := by
  have hW0 : ∀ l, 0 ≤ scatW S j l := fun l => by unfold scatW; positivity
  have hα0 : 0 ≤ scatAlpha S j := Finset.sum_nonneg fun l _ => hW0 l
  have hY0 : ‖(vecY S f j j).1‖ ^ 2 ≤ vecYsq S f j j :=
    le_add_of_nonneg_right (sq_nonneg _)
  rcases hα0.eq_or_lt with hα | hα
  · rw [← hα]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact (sq_nonneg _).trans hY0
  -- the row identity `D_j = Σ_l W_jl (f_l − f_j)`
  have hrow : ∑ l, (S j l * (starRingEnd ℂ) (S j l)).re = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) j) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    have := congrArg Complex.re h
    simpa [Complex.re_sum] using this
  have hD : (vecY S f j j).1 = ∑ l, scatW S j l • (f l - f j) := by
    simp only [vecY, ite_true]
    calc (∑ l, (S j l * (starRingEnd ℂ) (S j l)).re • f l) - f j
        = (∑ l, (S j l * (starRingEnd ℂ) (S j l)).re • f l) -
            (∑ l, (S j l * (starRingEnd ℂ) (S j l)).re) • f j := by rw [hrow, one_smul]
      _ = ∑ l, (S j l * (starRingEnd ℂ) (S j l)).re • (f l - f j) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          simp_rw [smul_sub]
      _ = ∑ l, scatW S j l • (f l - f j) := Finset.sum_congr rfl fun l _ => by
          by_cases hl : l = j
          · subst hl; simp
          · congr 1
            rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, scatW,
              Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hl), sub_zero]
  -- the split into the differential and the remainders
  set v := ∑ i, scatP S j i • (X i - X j) with hv
  have hsplit : ∑ l, scatW S j l • (f l - f j) = Lm (scatAlpha S j • v) +
      ∑ l, scatW S j l • (f l - f j - Lm (X l - X j)) := by
    have hαv : scatAlpha S j • v = ∑ l, scatW S j l • (X l - X j) := by
      rw [hv, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul, scatP, mul_div_cancel₀ _ hα.ne']
    rw [hαv, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, ← smul_add]
    congr 1
    abel
  have hLv : ‖Lm (scatAlpha S j • v)‖ = scatAlpha S j * (Real.sqrt lam * ‖v‖) := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hα]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg (Lm v)), hL, Real.sqrt_mul hlam, Real.sqrt_sq (norm_nonneg _)]
  have herr : ‖∑ l, scatW S j l • (f l - f j - Lm (X l - X j))‖ ≤
      Cs * Real.sqrt lam * rowEn (scatW S) X j / R := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ l, ‖scatW S j l • (f l - f j - Lm (X l - X j))‖ ≤
        Cs * Real.sqrt lam / R * (scatW S j l * ‖X j - X l‖ ^ 2) := fun l => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW0 l), norm_sub_rev (X j)]
      calc scatW S j l * ‖f l - f j - Lm (X l - X j)‖
          ≤ scatW S j l * (Cs * Real.sqrt lam * ‖X l - X j‖ ^ 2 / R) :=
            mul_le_mul_of_nonneg_left (hε l) (hW0 l)
        _ = Cs * Real.sqrt lam / R * (scatW S j l * ‖X l - X j‖ ^ 2) := by ring
    refine (Finset.sum_le_sum fun l _ => this l).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, rowEn]
    ring
  have hlow : scatAlpha S j * (Real.sqrt lam * ‖v‖) - Cs * Real.sqrt lam *
      rowEn (scatW S) X j / R ≤ ‖(vecY S f j j).1‖ := by
    rw [hD, hsplit, ← hLv]
    have h := norm_sub_le (Lm (scatAlpha S j • v) +
      ∑ l, scatW S j l • (f l - f j - Lm (X l - X j)))
      (∑ l, scatW S j l • (f l - f j - Lm (X l - X j)))
    rw [add_sub_cancel_right] at h
    linarith
  have hkey : scatAlpha S j * Real.sqrt lam *
      max 0 (‖v‖ - Cs * (rowEn (scatW S) X j / scatAlpha S j) / R) ≤ ‖(vecY S f j j).1‖ := by
    rcases le_total (‖v‖ - Cs * (rowEn (scatW S) X j / scatAlpha S j) / R) 0 with ht | ht
    · rw [max_eq_left ht, mul_zero]; exact norm_nonneg _
    · rw [max_eq_right ht]
      refine le_trans (le_of_eq ?_) hlow
      field_simp
  have hk0 : 0 ≤ scatAlpha S j * Real.sqrt lam *
      max 0 (‖v‖ - Cs * (rowEn (scatW S) X j / scatAlpha S j) / R) :=
    mul_nonneg (mul_nonneg hα.le (Real.sqrt_nonneg _)) (le_max_left _ _)
  calc scatAlpha S j ^ 2 * lam *
        max 0 (‖v‖ - Cs * (rowEn (scatW S) X j / scatAlpha S j) / R) ^ 2
      = (scatAlpha S j * Real.sqrt lam *
          max 0 (‖v‖ - Cs * (rowEn (scatW S) X j / scatAlpha S j) / R)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hlam]
    _ ≤ ‖(vecY S f j j).1‖ ^ 2 := pow_le_pow_left₀ hk0 hkey 2
    _ ≤ vecYsq S f j j := hY0

/-! ### The comparisons of §44.1.2 [step:FS2] and the row bound (44.9) [eq:FS8] -/

/-- §44.1.2: `G_i ≤ (1 + r_{ik}/R_m)⁴ G_k` (the factor `λ_{R_m}` of `G`). -/
theorem gKer_harnack {N m : ℕ} [NeZero N] {C L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C L g) (y : ℝ × ℝ) (i k : Site N) :
    gKer N (m + 1) g y (siteEmb i) ≤
      (1 + ‖siteVec N i - siteVec N k‖ / 2 ^ m) ^ 4 * gKer N (m + 1) g y (siteEmb k) := by
  change ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb i) ≤
    _ * ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb k)
  rw [← integral_const_mul]
  have hgm : Measurable fun z => g (y - z) := hg.meas.comp (measurable_const.sub measurable_id)
  refine setIntegral_mono_on (spt_int1 N hgm (fun z => spt_g_abs hg _) (spt_kerP_cont1 N m _))
    (Integrable.const_mul (spt_int1 N hgm (fun z => spt_g_abs hg _) (spt_kerP_cont1 N m _)) _)
    (spt_box_meas N) fun z _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (spt_kerP_harnack N m z i k) (hg.nonneg _)

/-- §44.1.2, from (42.2): `(r'_{ik})² ≍ G_k r_{ik}²` with the factors
`(1 + r_{ik}/R_m)^{±2}`. -/
theorem testAt_chord {N m : ℕ} [NeZero N] {C L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C L g) (hm : (2 : ℝ) ^ m ≤ N) (y : ℝ × ℝ) (i k : Site N) :
    ‖siteVec N i - siteVec N k‖ ^ 2 * gKer N (m + 1) g y (siteEmb k) ≤
        (1 + ‖siteVec N i - siteVec N k‖ / 2 ^ m) ^ 2 *
          testAt N m g y (fun f => ‖f i - f k‖ ^ 2) ∧
      testAt N m g y (fun f => ‖f i - f k‖ ^ 2) ≤
        (1 + ‖siteVec N i - siteVec N k‖ / 2 ^ m) ^ 2 * ‖siteVec N i - siteVec N k‖ ^ 2 *
          gKer N (m + 1) g y (siteEmb k) := by
  obtain ⟨Cs, -, hid⟩ := sphere_identities
  have hR1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hR : (0 : ℝ) < 2 ^ m := by positivity
  set D := ‖siteVec N i - siteVec N k‖ with hDdef
  set T := (1 + D / 2 ^ m) ^ 2 with hTdef
  have hT0 : 0 ≤ T := sq_nonneg _
  have hT2 : T ^ 2 = (1 + D / 2 ^ m) ^ 4 := by rw [hTdef, ← pow_mul]
  have hlc : ∀ p : ℝ × ℝ, Continuous fun x => sphereLam N (2 ^ m) x p :=
    fun p => spt_lam_cont' N hR continuous_id continuous_const
  have hsc : Continuous fun x => D ^ 2 * Real.sqrt (sphereLam N (2 ^ m) x (siteEmb i) *
      sphereLam N (2 ^ m) x (siteEmb k)) :=
    continuous_const.mul (((hlc _).mul (hlc _)).sqrt)
  have hTA : testAt N m g y (fun f => ‖f i - f k‖ ^ 2) =
      ∫ x in torusBox N, gKer N m g y x * (D ^ 2 * Real.sqrt (sphereLam N (2 ^ m) x (siteEmb i) *
        sphereLam N (2 ^ m) x (siteEmb k))) := by
    unfold testAt
    refine setIntegral_congr_fun (spt_box_meas N) fun x _ => ?_
    beta_reduce
    rw [(hid N (2 ^ m) hR1 hm x i k).1]
  have hG := (spt_G_lam hg m y (siteEmb k)).symm
  have hpt : ∀ x, sphereLam N (2 ^ m) x (siteEmb k) ≤
        T * Real.sqrt (sphereLam N (2 ^ m) x (siteEmb i) * sphereLam N (2 ^ m) x (siteEmb k)) ∧
      Real.sqrt (sphereLam N (2 ^ m) x (siteEmb i) * sphereLam N (2 ^ m) x (siteEmb k)) ≤
        T * sphereLam N (2 ^ m) x (siteEmb k) := fun x => by
    refine spt_sqrt_two (sphereLam_pos N hR _ _).le (sphereLam_pos N hR _ _).le hT0 ?_ ?_
    · have h := spt_lam_harnack N hR x k i
      rwa [norm_sub_rev, ← hDdef, ← hT2] at h
    · have h := spt_lam_harnack N hR x i k
      rwa [← hDdef, ← hT2] at h
  have hGI : ∀ p, IntegrableOn (fun x => gKer N m g y x * sphereLam N (2 ^ m) x p)
      (torusBox N) := fun p => spt_G_int hg m y (hlc p)
  constructor
  · rw [hG, hTA, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on (Integrable.const_mul (hGI _) _)
      (Integrable.const_mul (spt_G_int hg m y hsc) _) (spt_box_meas N) fun x _ => ?_
    have h0 := (spt_G_bound hg m y x).1
    have h1 := mul_le_mul_of_nonneg_left (hpt x).1 (mul_nonneg h0 (sq_nonneg D))
    nlinarith [h1]
  · rw [hG, hTA, ← integral_const_mul]
    refine setIntegral_mono_on (spt_G_int hg m y hsc)
      (Integrable.const_mul (hGI _) _) (spt_box_meas N) fun x _ => ?_
    have h0 := (spt_G_bound hg m y x).1
    have h1 := mul_le_mul_of_nonneg_left (hpt x).2 (mul_nonneg h0 (sq_nonneg D))
    nlinarith [h1]

/-- §44.1.2, from (42.3): `∫_y (r'_{ik})² dy ≤ r_{ik}²`. -/
theorem testAt_pair {N m : ℕ} [NeZero N] {C L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C L g) (hm : (2 : ℝ) ^ m ≤ N) (i k : Site N) :
    ∫ y in torusBox N, testAt N m g y (fun f => ‖f i - f k‖ ^ 2) ≤
      ‖siteVec N i - siteVec N k‖ ^ 2 := by
  obtain ⟨Cp, -, hp⟩ := sphere_pair
  have hR1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  unfold testAt
  rw [spt_G_swap hg m (u := fun x => ‖sphereTest N (2 ^ m) x i - sphereTest N (2 ^ m) x k‖ ^ 2)
    (((spt_test_cont N _ i).sub (spt_test_cont N _ k)).norm.pow 2)]
  have h := hp N (2 ^ m) hR1 hm i k
  exact h.1.trans (min_le_left _ _)

/-- (44.9): `∫_y Σ_k |Y'_{ik}|² dy ≤ d_i` for unitary `S`. -/
theorem testAt_rows {N m : ℕ} [NeZero N] {C L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C L g) (hm : (2 : ℝ) ^ m ≤ N) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) :
    ∫ y in torusBox N, testAt N m g y (fun f => ∑ k, vecYsq S f i k) ≤
      rowEn (scatW S) (siteVec N) i := by
  have hrow : ∀ f : Site N → EuclideanSpace ℝ (Fin 5),
      ∑ k, vecYsq S f i k = ∑ k, scatW S i k * ‖f i - f k‖ ^ 2 := fun f =>
    ((variations_le hS f).1 i).symm
  have hc : ∀ k, Continuous fun x =>
      ‖sphereTest N (2 ^ m) x i - sphereTest N (2 ^ m) x k‖ ^ 2 := fun k =>
    ((spt_test_cont N _ i).sub (spt_test_cont N _ k)).norm.pow 2
  unfold testAt
  simp only [hrow]
  rw [spt_G_swap hg m (u := fun x => ∑ k, scatW S i k *
      ‖sphereTest N (2 ^ m) x i - sphereTest N (2 ^ m) x k‖ ^ 2)
    (continuous_finsetSum _ fun k _ => continuous_const.mul (hc k))]
  rw [integral_finsetSum _ fun k _ => Integrable.const_mul
    (((hc k).continuousOn.integrableOn_compact (spt_cpt N)).mono_set (spt_box_sub N)) _]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold scatW; positivity)
  have h := testAt_pair hg hm i k
  unfold testAt at h
  rwa [spt_G_swap hg m (hc k)] at h

/-- §44.1.2, from (42.2) in the direct integral:
`|D'_j|² ≥ α_j² G_j (|Σ_i P_{ji}(X_i − X_j)| − C e_j/R_m)_+²`. -/
theorem testAt_diag_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ) [NeZero N] (C₀ L : ℝ) (g : ℝ × ℝ → ℝ),
      TorusDensity N C₀ L g → (2 : ℝ) ^ m ≤ N → ∀ (S : Matrix (Site N) (Site N) ℂ),
      S ∈ unitaryGroup (Site N) ℂ → ∀ (y : ℝ × ℝ) (j : Site N),
      scatAlpha S j ^ 2 * gKer N (m + 1) g y (siteEmb j) *
          max 0 (‖∑ i, scatP S j i • (siteVec N i - siteVec N j)‖ -
            C * (rowEn (scatW S) (siteVec N) j / scatAlpha S j) / 2 ^ m) ^ 2 ≤
        testAt N m g y (fun f => vecYsq S f j j) := by
  obtain ⟨Cs, hCs, hid⟩ := sphere_identities
  refine ⟨Cs, hCs, fun N m _ C₀ L g hg hm S hS y j => ?_⟩
  have hR1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hR : (0 : ℝ) < 2 ^ m := by positivity
  set M := max 0 (‖∑ i, scatP S j i • (siteVec N i - siteVec N j)‖ -
    Cs * (rowEn (scatW S) (siteVec N) j / scatAlpha S j) / 2 ^ m) with hM
  have hlc : Continuous fun x => sphereLam N (2 ^ m) x (siteEmb j) :=
    spt_lam_cont' N hR continuous_id continuous_const
  have hvc : Continuous fun x => vecYsq S (sphereTest N (2 ^ m) x) j j :=
    spt_vecYsq_cont S (f := fun x => sphereTest N (2 ^ m) x)
      (fun l => spt_test_cont N _ l) j j
  rw [← spt_G_lam hg m y (siteEmb j), ← integral_const_mul, ← integral_mul_const]
  unfold testAt
  refine setIntegral_mono_on (Integrable.mul_const (Integrable.const_mul
    (spt_G_int hg m y hlc) _) _) (spt_G_int hg m y hvc) (spt_box_meas N) fun x _ => ?_
  have h := spt_diag_pt hS hR (sphereLam_pos N hR x (siteEmb j)).le (sphereTest N (2 ^ m) x)
    (fderiv ℝ (stereo (sphereC N (2 ^ m)) (2 ^ m) (chordVec N x)) (siteVec N j)) (siteVec N) j
    (hid N (2 ^ m) hR1 hm x j j).2.1 (fun l => (hid N (2 ^ m) hR1 hm x l j).2.2)
  have h0 := (spt_G_bound hg m y x).1
  rw [← hM] at h
  calc scatAlpha S j ^ 2 * (gKer N m g y x * sphereLam N (2 ^ m) x (siteEmb j)) * M ^ 2
      = gKer N m g y x * (scatAlpha S j ^ 2 * sphereLam N (2 ^ m) x (siteEmb j) * M ^ 2) := by
        ring
    _ ≤ gKer N m g y x * vecYsq S (sphereTest N (2 ^ m) x) j j :=
        mul_le_mul_of_nonneg_left h h0

end Anderson2D.Variation
