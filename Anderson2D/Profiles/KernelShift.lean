module

public import Anderson2D.Profiles.StageAssembly
public import Anderson2D.Profiles.SpatialLower
public import Anderson2D.Profiles.ClipWeak
public import Anderson2D.Profiles.ApertureActive
public import Anderson2D.Profiles.ThresholdBound
public import Anderson2D.Profiles.PadBound
public import Anderson2D.Profiles.ReverseBound

/-!
# Moving weights and kernel shifts

The moving weights and tests of (45.14) [eq:FL5], the step data of §45.2.6, and the kernel
shift bounds (45.16) [eq:FL7]–(45.19) [eq:FL10] of §45.2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- `ψ(v) = (β/2) e^{−β|v|}` of §45.2.2. -/
def movePsi (β v : ℝ) : ℝ := β / 2 * Real.exp (-(β * |v|))

/-- `Ψ(v) = ∫_{−∞}^v ψ` of §45.2.2. -/
def moveCdf (β v : ℝ) : ℝ :=
  if v ≤ 0 then Real.exp (β * v) / 2 else 1 - Real.exp (-(β * v)) / 2

/-- `Ψ(j − b)` at `1 ≤ j ≤ m`, `0` at `j = 0`, `1` above `m`: the tails collapsed to the
endpoints. -/
def moveCdfAt (β : ℝ) (m : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ m then moveCdf β ((j : ℝ) - b) else 1

/-- `ω_b(k)` of §45.2.2, a probability on `{0, …, m}`. -/
def moveW (β : ℝ) (m : ℕ) (b : ℝ) (k : ℕ) : ℝ := moveCdfAt β m b (k + 1) - moveCdfAt β m b k

/-- `(g ∗ K_{m,k} ∗ U)(y)` with `K_{m,m} = δ₀` (§45.2.1). -/
def moveSmooth (N : ℕ) (g : ℝ × ℝ → ℝ) (m k : ℕ) (U : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  ∫ x in torusBox N, g (y - x) *
    if k < m then ∫ z in torusBox N, kerK N k (m - k) x z * U z else U x

/-- `Q_k^y` of (45.14) [eq:FL5]. -/
def moveQ (N : ℕ) [NeZero N] (g : ℝ × ℝ → ℝ) (W : Site N → Site N → ℝ) (m k : ℕ)
    (y : ℝ × ℝ) : ℝ :=
  moveSmooth N g m k (testQ W k) y

/-- `Z_k^y` of (45.14) [eq:FL5]. -/
def moveZ (N : ℕ) [NeZero N] (g : ℝ × ℝ → ℝ) (W : Site N → Site N → ℝ) (m k : ℕ)
    (y : ℝ × ℝ) : ℝ :=
  moveSmooth N g m k (testZ W Finset.univ k) y

/-- `𝒟_b(y) = Σ_k ω_b(k)(Q_m^y − Q_k^y)` of (45.14) [eq:FL5]. -/
def moveD (N : ℕ) [NeZero N] (β : ℝ) (g : ℝ × ℝ → ℝ) (W : Site N → Site N → ℝ) (m : ℕ)
    (b : ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), moveW β m b k * (moveQ N g W m m y - moveQ N g W m k y)

/-- `Σ_{k=1}^m ψ(k − b)(Q_k^y − Q_{k−1}^y)` of §45.2.2. -/
def moveDer (N : ℕ) [NeZero N] (β : ℝ) (g : ℝ × ℝ → ℝ) (W : Site N → Site N → ℝ) (m : ℕ)
    (b : ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, movePsi β ((k : ℝ) - b) * (moveQ N g W m k y - moveQ N g W m (k - 1) y)

/-- `e_j = d_j/α_j`. -/
def moveRowE (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (j : Site N) : ℝ :=
  rowEn (scatW S) (siteVec N) j / scatAlpha S j

/-- `𝒵_b(y)` of (45.14) [eq:FL5]: the test at `m` over the rows `e_j ≥ 𝓑^{100} R_b²`. -/
def moveCen (N : ℕ) [NeZero N] (Bs : ℝ) (g : ℝ × ℝ → ℝ) (S : Matrix (Site N) (Site N) ℂ)
    (m : ℕ) (b : ℝ) (y : ℝ × ℝ) : ℝ :=
  ∫ x in torusBox N, g (y - x) * testZ (scatW S)
    (Finset.univ.filter fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N S j) m x

/-- `G(y − i) = (g ∗ P_m)(y − i)`. -/
def moveG (N : ℕ) [NeZero N] (g : ℝ × ℝ → ℝ) (m : ℕ) (y : ℝ × ℝ) (i : Site N) : ℝ :=
  gKer N (m + 1) g y (siteEmb i)

/-- `G_k(y − x) = (g ∗ K_{m,k} ∗ P_{k−1})(y − x)` of §45.2.3, `P_{−1} = δ₀`. -/
def moveGk (N : ℕ) (g : ℝ × ℝ → ℝ) (m k : ℕ) (y x : ℝ × ℝ) : ℝ :=
  if k < m then ∫ z in torusBox N, g (y - z) * (match k with
    | 0 => kerK N 0 m z x
    | k' + 1 => ∫ w in torusBox N, kerK N (k' + 1) (m - (k' + 1)) z w * kerP N k' w x)
  else gKer N m g y x

/-- `d_b^ψ(y) = Σ_{j,i} G(y − j) W_{ji} r_{ji}² ψ(log₂ r_{ji} − b)` of (45.14) [eq:FL5]. -/
def moveEnergy (N : ℕ) [NeZero N] (β : ℝ) (g : ℝ × ℝ → ℝ) (S : Matrix (Site N) (Site N) ℂ)
    (m : ℕ) (b : ℝ) (y : ℝ × ℝ) : ℝ :=
  wEnergy S fun i k => moveG N g m y i * profU (movePsi β) b ‖siteVec N i - siteVec N k‖

/-- `Σ_j G(y − j) α_j e_j^ψ (ξ_j^ψ)^{1/2}` of (45.22) [eq:FL13]. -/
def moveXiMass (N : ℕ) [NeZero N] (β : ℝ) (g : ℝ × ℝ → ℝ) (S : Matrix (Site N) (Site N) ℂ)
    (m : ℕ) (b : ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑ j, moveG N g m y j * scatAlpha S j * fsE S β b j *
    Real.sqrt (fsL S β b j / Real.sqrt (fsE S β b j))

/-- `Σ_{j : ξ_j^ψ ≥ c_*} G(y − j) α_j e_j^ψ` of (45.23) [eq:FL14]. -/
def moveBroad (N : ℕ) [NeZero N] (β : ℝ) (g : ℝ × ℝ → ℝ) (S : Matrix (Site N) (Site N) ℂ)
    (m : ℕ) (b cs : ℝ) (y : ℝ × ℝ) : ℝ :=
  fsBroadMass S (moveG N g m y) β b cs

/-- The curve `b(u, s) = n₀ + 2h³ + νs + u` of §45.2.6, with `s` clamped to `[0, t]`. -/
def moveCurve (a : ℕ) (h ν u t s : ℝ) : ℝ := a + 2 * h ^ 3 + ν * min (max s 0) t + u

/-- The step data of §45.2.6 in the form of §44.1.1: `κ = Σ_{i<j_t} (s_{i+1} − s_i)·(law ⊗
δ_{s_i})`, the event `𝒜`, `ε_f = 𝓑^{−2}` and the node state (the identity off the samples with
nonnegative strengths, a null set of the law). -/
def moveStep (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (jt m : ℕ) (Bs D Z : ℝ) (b₀ : ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) : FSData where
  N := e.N
  m := m
  Ω := e.GridΩ ng
  κ := ∑ i ∈ Finset.range jt,
    ENNReal.ofReal (clockStep gr i) • (e.gridLaw hν gr).prod (Measure.dirac (clockTime gr i))
  ev := {q | q.1.1 ∈ 𝒜 q.2}
  Bp := Bs
  D := D
  Z := Z
  εf := Bs ^ (-2 : ℝ)
  b₀ := b₀
  g := g
  S := fun p => if ∀ x, 0 ≤ p.1.1.2 x then e.nodeS p.1 (gridIdx gr p.2) else 1

/-! ### Chord coordinates and the fundamental domain -/

private theorem ks_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

private theorem ks_chordVec_sub_sq (N : ℕ) (x y : ℝ × ℝ) :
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
  have e1 := ks_chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := ks_chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

private theorem ks_chord_trans (N : ℕ) (a b t : ℝ × ℝ) :
    ‖chordVec N (a + t) - chordVec N (b + t)‖ ^ 2 = ‖chordVec N a - chordVec N b‖ ^ 2 := by
  rw [ks_chordVec_sub_sq N (a + t), ks_chordVec_sub_sq N a b, add_sub_add_right_eq_sub]

private theorem ks_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem ks_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem ks_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem ks_measurableSet_box (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem ks_integrableOn (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem ks_ico_shift {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (t - c) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hg.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

/-- The integral over `[0, N)²` of a continuous function, `N`-periodic in each coordinate, is
translation invariant. -/
private theorem ks_box_shift (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h1 : ∀ a b, f (a + N, b) = f (a, b)) (h2 : ∀ a b, f (a, b + N) = f (a, b))
    (y : ℝ × ℝ) : ∫ x in torusBox N, f (x - y) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (x - y)) (torusBox N) :=
    ks_integrableOn N (by fun_prop)
  have i2 := ks_integrableOn N hf
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a - y.1, b) := by
        congr 1
        funext a
        exact ks_ico_shift hN (fun b => f (a - y.1, b)) (fun b => h2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) :=
        ks_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b))
          (fun a => by simp only [h1]) y.1

private theorem ks_box_ae (N : ℕ) :
    torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
  rw [torusBox, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

/-- A parametric integral over `[0, N)²` of a jointly continuous integrand is continuous. -/
private theorem ks_continuous_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (N : ℕ) {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set (ks_box_ae N)
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_Icc)

/-- Fubini on `[0, N)² × [0, N)²` for a jointly continuous integrand. -/
private theorem ks_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : IsCompact ((Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) ×ˢ
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  exact (hF.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))

/-! ### The densities `λ_R` -/

private theorem ks_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have hc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 :=
    ((((ks_continuous_chordVec N).comp continuous_fst).sub
      ((ks_continuous_chordVec N).comp continuous_snd)).norm).pow 2
  have hden : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 :=
    continuous_const.mul ((continuous_const.add (hc.div_const _)).pow 2)
  have hne : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 ≠ 0 := fun p => by
    positivity
  exact continuous_const.mul (continuous_const.div hden hne)

private theorem ks_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (ks_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem ks_lam_congr (N : ℕ) (s : ℝ) {x y x' y' : ℝ × ℝ}
    (h : ‖chordVec N x - chordVec N y‖ ^ 2 = ‖chordVec N x' - chordVec N y'‖ ^ 2) :
    sphereLam N s x y = sphereLam N s x' y' := by
  simp only [sphereLam, lamRaw, h]

private theorem ks_lam_trans (N : ℕ) (s : ℝ) (x y t : ℝ × ℝ) :
    sphereLam N s (x + t) (y + t) = sphereLam N s x y :=
  ks_lam_congr N s (ks_chord_trans N x y t)

private theorem ks_lam_per1 (N : ℕ) [NeZero N] (s : ℝ) (a b : ℝ) (y : ℝ × ℝ) :
    sphereLam N s (a + N, b) y = sphereLam N s (a, b) y := by
  simp only [sphereLam, lamRaw, ks_chordVec_add_fst]

private theorem ks_lam_per2 (N : ℕ) [NeZero N] (s : ℝ) (a b : ℝ) (y : ℝ × ℝ) :
    sphereLam N s (a, b + N) y = sphereLam N s (a, b) y := by
  simp only [sphereLam, lamRaw, ks_chordVec_add_snd]

private theorem ks_lam_per1' (N : ℕ) [NeZero N] (s : ℝ) (a b : ℝ) (y : ℝ × ℝ) :
    sphereLam N s y (a + N, b) = sphereLam N s y (a, b) := by
  simp only [sphereLam, lamRaw, ks_chordVec_add_fst]

private theorem ks_lam_per2' (N : ℕ) [NeZero N] (s : ℝ) (a b : ℝ) (y : ℝ × ℝ) :
    sphereLam N s y (a, b + N) = sphereLam N s y (a, b) := by
  simp only [sphereLam, lamRaw, ks_chordVec_add_snd]

/-! ### Difference kernels on the torus -/

/-- A nonnegative continuous two-point kernel on the torus that depends on the difference of its
arguments, is `N`-periodic in each coordinate of each argument, and has unit mass in the first
variable. -/
structure KernelShift_Ker (N : ℕ) (H : ℝ × ℝ → ℝ × ℝ → ℝ) : Prop where
  /-- `H` is jointly continuous. -/
  cont : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => H p.1 p.2
  /-- `H` is nonnegative. -/
  nonneg : ∀ a b, 0 ≤ H a b
  /-- `H(·, b)` has unit mass on `[0, N)²`. -/
  col : ∀ b, ∫ a in torusBox N, H a b = 1
  /-- `H` depends only on the difference of its arguments. -/
  trans : ∀ a b t, H (a + t) (b + t) = H a b
  /-- `N`-periodicity of the first argument in its first coordinate. -/
  per1 : ∀ (a b : ℝ) (y : ℝ × ℝ), H (a + N, b) y = H (a, b) y
  /-- `N`-periodicity of the first argument in its second coordinate. -/
  per2 : ∀ (a b : ℝ) (y : ℝ × ℝ), H (a, b + N) y = H (a, b) y
  /-- `N`-periodicity of the second argument in its first coordinate. -/
  per1' : ∀ (a b : ℝ) (y : ℝ × ℝ), H y (a + N, b) = H y (a, b)
  /-- `N`-periodicity of the second argument in its second coordinate. -/
  per2' : ∀ (a b : ℝ) (y : ℝ × ℝ), H y (a, b + N) = H y (a, b)

private theorem ks_cont2 {N : ℕ} {H : ℝ × ℝ → ℝ × ℝ → ℝ} (hH : KernelShift_Ker N H) {X : Type*}
    [TopologicalSpace X] {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => H (f x) (g x) := by
  have h := hH.cont.comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem ks_ker_lam (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) : KernelShift_Ker N (sphereLam N s) where
  cont := ks_lam_cont N hs
  nonneg := fun a b => (sphereLam_pos N hs a b).le
  col := fun b => sphereLam_integral N hs b
  trans := fun a b t => ks_lam_trans N s a b t
  per1 := fun a b y => ks_lam_per1 N s a b y
  per2 := fun a b y => ks_lam_per2 N s a b y
  per1' := fun a b y => ks_lam_per1' N s a b y
  per2' := fun a b y => ks_lam_per2' N s a b y

private theorem ks_ker_comp {N : ℕ} [NeZero N] {A B : ℝ × ℝ → ℝ × ℝ → ℝ} (hA : KernelShift_Ker N A)
    (hB : KernelShift_Ker N B) : KernelShift_Ker N (fun a b => ∫ w in torusBox N, A a w * B w b) where
  cont := by
    refine ks_continuous_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) w => A p.1 w * B w p.2) ?_
    exact (ks_cont2 hA (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) (f := fun q => q.1.1)
      (g := fun q => q.2) (by fun_prop) (by fun_prop)).mul
      (ks_cont2 hB (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) (f := fun q => q.2)
      (g := fun q => q.1.2) (by fun_prop) (by fun_prop))
  nonneg := fun a b => setIntegral_nonneg (ks_measurableSet_box N) fun w _ =>
    mul_nonneg (hA.nonneg _ _) (hB.nonneg _ _)
  col := fun b => by
    have hF : Continuous (Function.uncurry fun a w => A a w * B w b) :=
      (ks_cont2 hA (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.1) (g := fun q => q.2)
        (by fun_prop) (by fun_prop)).mul
        (ks_cont2 hB (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.2) (g := fun _ => b)
        (by fun_prop) (by fun_prop))
    rw [ks_swap N hF]
    simp_rw [integral_mul_const, hA.col, one_mul]
    exact hB.col b
  trans := fun a b t => by
    have hF : Continuous fun w => A (a + t) w * B w (b + t) :=
      (ks_cont2 hA (X := ℝ × ℝ) (f := fun _ => a + t) (g := id) (by fun_prop) (by fun_prop)).mul
        (ks_cont2 hB (X := ℝ × ℝ) (f := id) (g := fun _ => b + t) (by fun_prop) (by fun_prop))
    have h := ks_box_shift N hF
      (fun p q => by simp only [hA.per1', hB.per1])
      (fun p q => by simp only [hA.per2', hB.per2]) (-t)
    rw [← h]
    refine setIntegral_congr_fun (ks_measurableSet_box N) fun w _ => ?_
    simp only [sub_neg_eq_add, hA.trans, hB.trans]
  per1 := fun a b y => by simp only [hA.per1]
  per2 := fun a b y => by simp only [hA.per2]
  per1' := fun a b y => by simp only [hB.per1']
  per2' := fun a b y => by simp only [hB.per2']

private theorem ks_ker_kerP (N : ℕ) [NeZero N] : ∀ n, KernelShift_Ker N (kerP N n)
  | 0 => ks_ker_lam N one_pos
  | n + 1 => ks_ker_comp (ks_ker_lam N (by positivity)) (ks_ker_kerP N n)

private theorem ks_ker_kerK (N : ℕ) [NeZero N] (m : ℕ) : ∀ d, KernelShift_Ker N (kerK N m (d + 1))
  | 0 => ks_ker_lam N (by positivity)
  | d + 1 => ks_ker_comp (ks_ker_lam N (by positivity)) (ks_ker_kerK N m d)

/-! ### The kernels `G_k` -/

/-- A displacement density on the torus: continuous, nonnegative, `N`-periodic in each
coordinate, of unit mass. -/
structure KernelShift_G (N : ℕ) (g : ℝ × ℝ → ℝ) : Prop where
  /-- `g` is continuous. -/
  cont : Continuous g
  /-- `g` is nonnegative. -/
  nonneg : ∀ z, 0 ≤ g z
  /-- `g(· − z)` has unit mass on `[0, N)²`. -/
  mass : ∀ z, ∫ y in torusBox N, g (y - z) = 1
  /-- `N`-periodicity in the first coordinate. -/
  per1 : ∀ a b : ℝ, g (a + N, b) = g (a, b)
  /-- `N`-periodicity in the second coordinate. -/
  per2 : ∀ a b : ℝ, g (a, b + N) = g (a, b)

/-- The properties of `G_k` (`G_k(y, x)`, a density in `y` for each `x`) that the kernel shift
bounds use: continuity, positivity, unit mass, the identity `G = G_k ∗ λ_{R_k}`, and the transfer
of the translation modulus of `g`. -/
structure KernelShift_Gk (N : ℕ) [NeZero N] (g : ℝ × ℝ → ℝ) (m k : ℕ)
    (Gk : ℝ × ℝ → ℝ × ℝ → ℝ) : Prop where
  /-- `G_k` is jointly continuous. -/
  cont : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => Gk p.1 p.2
  /-- `G_k` is nonnegative. -/
  nonneg : ∀ y x, 0 ≤ Gk y x
  /-- `G_k(·, x)` has unit mass on `[0, N)²`. -/
  mass : ∀ x, ∫ y in torusBox N, Gk y x = 1
  /-- `G(y − j) = ∫ G_k(y, x) λ_{R_k}(x, j) dx`. -/
  center : ∀ (y : ℝ × ℝ) (j : Site N), moveG N g m y j =
    ∫ x in torusBox N, Gk y x * sphereLam N ((2 : ℝ) ^ k) x (siteEmb j)
  /-- A bound `M` on the `L¹` translation modulus of `g` at `t` bounds that of `G_k` at `t`. -/
  shift : ∀ (x t : ℝ × ℝ) (M : ℝ), (∀ z, ∫ y in torusBox N, |g (y - z - t) - g (y - z)| ≤ M) →
    ∫ y in torusBox N, |Gk y (x + t) - Gk y x| ≤ M

private theorem ks_g_per1_sub {N : ℕ} {g : ℝ × ℝ → ℝ} (hg : KernelShift_G N g) (u : ℝ × ℝ) :
    g (u.1 - N, u.2) = g u := by
  have := hg.per1 (u.1 - N) u.2
  rw [sub_add_cancel] at this
  exact this.symm

private theorem ks_g_per2_sub {N : ℕ} {g : ℝ × ℝ → ℝ} (hg : KernelShift_G N g) (u : ℝ × ℝ) :
    g (u.1, u.2 - N) = g u := by
  have := hg.per2 u.1 (u.2 - N)
  rw [sub_add_cancel] at this
  exact this.symm

/-- `G_k` is the family `y, x ↦ ∫ g(y − z) H(z, x) dz` for a difference kernel `H` with
`H ∗ λ_{R_k} = P_m`. -/
private theorem ks_gk_of_ker {N : ℕ} [NeZero N] {g : ℝ × ℝ → ℝ} (hg : KernelShift_G N g)
    {H : ℝ × ℝ → ℝ × ℝ → ℝ} (hH : KernelShift_Ker N H) (m k : ℕ)
    (h4 : ∀ (z : ℝ × ℝ) (j : Site N),
      ∫ x in torusBox N, H z x * sphereLam N ((2 : ℝ) ^ k) x (siteEmb j) =
        kerP N m z (siteEmb j)) :
    KernelShift_Gk N g m k (fun y x => ∫ z in torusBox N, g (y - z) * H z x) where
  cont := by
    refine ks_continuous_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) z => g (p.1 - z) * H z p.2) ?_
    exact (hg.cont.comp (by fun_prop : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        q.1.1 - q.2)).mul
      (ks_cont2 hH (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) (f := fun q => q.2)
        (g := fun q => q.1.2) (by fun_prop) (by fun_prop))
  nonneg := fun y x => setIntegral_nonneg (ks_measurableSet_box N) fun z _ =>
    mul_nonneg (hg.nonneg _) (hH.nonneg _ _)
  mass := fun x => by
    have hF : Continuous (Function.uncurry fun y z => g (y - z) * H z x) :=
      (hg.cont.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1 - q.2)).mul
        (ks_cont2 hH (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.2) (g := fun _ => x)
          (by fun_prop) (by fun_prop))
    rw [ks_swap N hF]
    simp_rw [integral_mul_const, hg.mass, one_mul]
    exact hH.col x
  center := fun y j => by
    have hF : Continuous (Function.uncurry fun z x =>
        g (y - z) * (H z x * sphereLam N ((2 : ℝ) ^ k) x (siteEmb j))) :=
      (hg.cont.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => y - q.1)).mul
        ((ks_cont2 hH (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.1) (g := fun q => q.2)
          (by fun_prop) (by fun_prop)).mul
          (ks_lam_cont' N (by positivity) (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.2)
            (g := fun _ => siteEmb j) (by fun_prop) (by fun_prop)))
    calc moveG N g m y j = ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb j) := rfl
      _ = ∫ z in torusBox N, ∫ x in torusBox N,
            g (y - z) * (H z x * sphereLam N ((2 : ℝ) ^ k) x (siteEmb j)) := by
          refine setIntegral_congr_fun (ks_measurableSet_box N) fun z _ => ?_
          rw [← h4 z j, integral_const_mul]
      _ = ∫ x in torusBox N, ∫ z in torusBox N,
            g (y - z) * (H z x * sphereLam N ((2 : ℝ) ^ k) x (siteEmb j)) := ks_swap N hF
      _ = _ := by
          refine setIntegral_congr_fun (ks_measurableSet_box N) fun x _ => ?_
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          ring
  shift := fun x t M hM => by
    have hc : ∀ y : ℝ × ℝ, Continuous fun z => g (y - z - t) * H z x := fun y =>
      (hg.cont.comp (by fun_prop)).mul
        (ks_cont2 hH (X := ℝ × ℝ) (f := id) (g := fun _ => x) (by fun_prop) (by fun_prop))
    have hc' : ∀ y : ℝ × ℝ, Continuous fun z => g (y - z) * H z x := fun y =>
      (hg.cont.comp (by fun_prop)).mul
        (ks_cont2 hH (X := ℝ × ℝ) (f := id) (g := fun _ => x) (by fun_prop) (by fun_prop))
    have hsh : ∀ y : ℝ × ℝ, ∫ z in torusBox N, g (y - z) * H z (x + t) =
        ∫ z in torusBox N, g (y - z - t) * H z x := by
      intro y
      have h := ks_box_shift N (hc y)
        (fun a b => by
          have e : y - (a + N, b) - t = ((y - (a, b) - t).1 - N, (y - (a, b) - t).2) := by
            ext <;> simp; ring
          simp only [hH.per1, e, ks_g_per1_sub hg])
        (fun a b => by
          have e : y - (a, b + N) - t = ((y - (a, b) - t).1, (y - (a, b) - t).2 - N) := by
            ext <;> simp; ring
          simp only [hH.per2, e, ks_g_per2_sub hg]) t
      rw [← h]
      refine setIntegral_congr_fun (ks_measurableSet_box N) fun z _ => ?_
      have e1 : y - (z - t) - t = y - z := by abel
      have e2 : H (z - t) x = H z (x + t) := by
        have := hH.trans (z - t) x t
        rw [sub_add_cancel] at this
        exact this.symm
      rw [e1, e2]
    have hdiff : ∀ y : ℝ × ℝ,
        |(∫ z in torusBox N, g (y - z) * H z (x + t)) - ∫ z in torusBox N, g (y - z) * H z x| ≤
          ∫ z in torusBox N, |g (y - z - t) - g (y - z)| * H z x := by
      intro y
      rw [hsh y, ← integral_sub (ks_integrableOn N (hc y)) (ks_integrableOn N (hc' y))]
      refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [← sub_mul, abs_mul, abs_of_nonneg (hH.nonneg z x)]
    have hF : Continuous (Function.uncurry fun y z =>
        |g (y - z - t) - g (y - z)| * H z x) :=
      ((hg.cont.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1 - q.2 - t)).sub
        (hg.cont.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1 - q.2))).abs.mul
        (ks_cont2 hH (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.2) (g := fun _ => x)
          (by fun_prop) (by fun_prop))
    have hci : Continuous fun y : ℝ × ℝ => ∫ z in torusBox N, |g (y - z - t) - g (y - z)| *
        H z x := by
      refine ks_continuous_param N (f := fun (y : ℝ × ℝ) z =>
        |g (y - z - t) - g (y - z)| * H z x) hF
    calc ∫ y in torusBox N, |(∫ z in torusBox N, g (y - z) * H z (x + t)) -
          ∫ z in torusBox N, g (y - z) * H z x|
        ≤ ∫ y in torusBox N, ∫ z in torusBox N, |g (y - z - t) - g (y - z)| * H z x := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
            (ks_integrableOn N hci) (ae_of_all _ hdiff)
      _ = ∫ z in torusBox N, ∫ y in torusBox N, |g (y - z - t) - g (y - z)| * H z x :=
          ks_swap N hF
      _ ≤ ∫ z in torusBox N, M * H z x := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun z => integral_nonneg fun y => mul_nonneg (abs_nonneg _)
              (hH.nonneg z x))
            ((ks_integrableOn N (continuous_const.mul
              (ks_cont2 hH (X := ℝ × ℝ) (f := id) (g := fun _ => x) (by fun_prop)
                (by fun_prop))))) (ae_of_all _ fun z => ?_)
          simp only
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right (hM z) (hH.nonneg z x)
      _ = M := by rw [integral_const_mul, hH.col x, mul_one]

/-- `G_0` for `m = 0`: `K_{0,0} = δ₀`, `G_0(y, x) = g(y − x)`. -/
private theorem ks_gk_zero {N : ℕ} [NeZero N] {g : ℝ × ℝ → ℝ} (hg : KernelShift_G N g) :
    KernelShift_Gk N g 0 0 (fun y x => g (y - x)) where
  cont := hg.cont.comp (by fun_prop)
  nonneg := fun y x => hg.nonneg _
  mass := fun x => hg.mass x
  center := fun y j => by
    rw [pow_zero]
    rfl
  shift := fun x t M hM => by
    have := hM x
    simpa only [sub_add_eq_sub_sub] using this

/-- `G_k` is a `KernelShift_Gk` for every `k ≤ m` (the three cases of `moveGk`). -/
private theorem ks_gk {N : ℕ} [NeZero N] {g : ℝ × ℝ → ℝ} (hg : KernelShift_G N g) (m k : ℕ)
    (hk : k ≤ m) : KernelShift_Gk N g m k (moveGk N g m k) := by
  rcases Nat.lt_or_ge k m with hlt | hge
  · rcases k with _ | k'
    · obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
      have h : moveGk N g (d + 1) 0 = fun y x => ∫ z in torusBox N, g (y - z) * kerK N 0 (d + 1) z x := by
        funext y x
        simp only [moveGk, hlt, ↓reduceIte]
      rw [h]
      refine ks_gk_of_ker hg (ks_ker_kerK N 0 d) (d + 1) 0 fun z j => ?_
      have := kerK_kerP N (k := 0) (n := d + 1) (Nat.succ_pos d) z (siteEmb j)
      rw [pow_zero]
      exact this
    · obtain ⟨d, hd⟩ : ∃ d, m - (k' + 1) = d + 1 := ⟨m - (k' + 1) - 1, by omega⟩
      have h : moveGk N g m (k' + 1) = fun y x => ∫ z in torusBox N, g (y - z) *
          ∫ w in torusBox N, kerK N (k' + 1) (d + 1) z w * kerP N k' w x := by
        funext y x
        simp only [moveGk, hlt, ↓reduceIte, hd]
      rw [h]
      refine ks_gk_of_ker hg (ks_ker_comp (ks_ker_kerK N (k' + 1) d) (ks_ker_kerP N k')) m
        (k' + 1) fun z j => ?_
      have hKP := kerK_kerP N (k := k' + 1) (n := m) hlt z (siteEmb j)
      rw [hd] at hKP
      have hi : ∀ w : ℝ × ℝ, ∫ x in torusBox N, kerP N k' w x *
          sphereLam N ((2 : ℝ) ^ (k' + 1)) x (siteEmb j) = kerP N (k' + 1) w (siteEmb j) :=
        fun w => convPrev_lam N (k' + 1) w (siteEmb j)
      have hF : Continuous (Function.uncurry fun w x =>
          kerK N (k' + 1) (d + 1) z w * (kerP N k' w x *
            sphereLam N ((2 : ℝ) ^ (k' + 1)) x (siteEmb j))) :=
        (ks_cont2 (ks_ker_kerK N (k' + 1) d) (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun _ => z)
          (g := fun q => q.1) (by fun_prop) (by fun_prop)).mul
          ((ks_cont2 (ks_ker_kerP N k') (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.1)
            (g := fun q => q.2) (by fun_prop) (by fun_prop)).mul
            (ks_lam_cont' N (by positivity) (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.2)
              (g := fun _ => siteEmb j) (by fun_prop) (by fun_prop)))
      calc ∫ x in torusBox N, (∫ w in torusBox N, kerK N (k' + 1) (d + 1) z w * kerP N k' w x) *
            sphereLam N ((2 : ℝ) ^ (k' + 1)) x (siteEmb j)
          = ∫ x in torusBox N, ∫ w in torusBox N, kerK N (k' + 1) (d + 1) z w *
              (kerP N k' w x * sphereLam N ((2 : ℝ) ^ (k' + 1)) x (siteEmb j)) := by
            refine setIntegral_congr_fun (ks_measurableSet_box N) fun x _ => ?_
            rw [← integral_mul_const]
            refine integral_congr_ae (ae_of_all _ fun w => ?_)
            ring
        _ = ∫ w in torusBox N, ∫ x in torusBox N, kerK N (k' + 1) (d + 1) z w *
              (kerP N k' w x * sphereLam N ((2 : ℝ) ^ (k' + 1)) x (siteEmb j)) :=
            (ks_swap N (F := fun x w => kerK N (k' + 1) (d + 1) z w *
              (kerP N k' w x * sphereLam N ((2 : ℝ) ^ (k' + 1)) x (siteEmb j)))
              ((ks_cont2 (ks_ker_kerK N (k' + 1) d) (X := (ℝ × ℝ) × (ℝ × ℝ))
                (f := fun _ => z) (g := fun q => q.2) (by fun_prop) (by fun_prop)).mul
                ((ks_cont2 (ks_ker_kerP N k') (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.2)
                  (g := fun q => q.1) (by fun_prop) (by fun_prop)).mul
                  (ks_lam_cont' N (by positivity) (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.1)
                    (g := fun _ => siteEmb j) (by fun_prop) (by fun_prop)))))
        _ = ∫ w in torusBox N, kerK N (k' + 1) (d + 1) z w * kerP N (k' + 1) w (siteEmb j) := by
            refine setIntegral_congr_fun (ks_measurableSet_box N) fun w _ => ?_
            rw [integral_const_mul, hi w]
        _ = kerP N m z (siteEmb j) := hKP
  · have hkm : k = m := le_antisymm hk hge
    subst hkm
    rcases k with _ | k'
    · exact ks_gk_zero hg
    · have h : moveGk N g (k' + 1) (k' + 1) = fun y x => ∫ z in torusBox N, g (y - z) *
          kerP N k' z x := by
        funext y x
        simp only [moveGk, lt_irrefl, ↓reduceIte]
        rfl
      rw [h]
      exact ks_gk_of_ker hg (ks_ker_kerP N k') (k' + 1) (k' + 1) fun z j =>
        convPrev_lam N (k' + 1) z (siteEmb j)

private theorem ks_lamRaw_eq (N : ℕ) {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    lamRaw N R x y = 4 / R ^ 2 * (1 / (1 + (‖chordVec N x - chordVec N y‖ / R) ^ 2) ^ 2) := by
  unfold lamRaw
  rw [div_pow]
  field_simp

private theorem ks_ratio_core {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    |1 / (1 + P ^ 2) ^ 2 - 1 / (1 + Q ^ 2) ^ 2| ≤
      |P - Q| * (1 / (1 + P ^ 2) ^ 2 + 1 / (1 + Q ^ 2) ^ 2) := by
  have hA0 : 0 < 1 + P ^ 2 := by positivity
  have hB0 : 0 < 1 + Q ^ 2 := by positivity
  have e1 : 1 / (1 + P ^ 2) ^ 2 - 1 / (1 + Q ^ 2) ^ 2 =
      ((1 + Q ^ 2) ^ 2 - (1 + P ^ 2) ^ 2) / ((1 + P ^ 2) ^ 2 * (1 + Q ^ 2) ^ 2) := by
    field_simp
  have e2 : 1 / (1 + P ^ 2) ^ 2 + 1 / (1 + Q ^ 2) ^ 2 =
      ((1 + P ^ 2) ^ 2 + (1 + Q ^ 2) ^ 2) / ((1 + P ^ 2) ^ 2 * (1 + Q ^ 2) ^ 2) := by
    field_simp
    ring
  have key : |(1 + Q ^ 2) ^ 2 - (1 + P ^ 2) ^ 2| ≤
      |P - Q| * ((1 + P ^ 2) ^ 2 + (1 + Q ^ 2) ^ 2) := by
    have f : (1 + Q ^ 2) ^ 2 - (1 + P ^ 2) ^ 2 =
        (Q - P) * ((Q + P) * ((1 + P ^ 2) + (1 + Q ^ 2))) := by ring
    rw [f, abs_mul, abs_sub_comm,
      abs_of_nonneg (by positivity : 0 ≤ (Q + P) * ((1 + P ^ 2) + (1 + Q ^ 2)))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hs : Q + P ≤ ((1 + P ^ 2) + (1 + Q ^ 2)) / 2 := by
      nlinarith [sq_nonneg (P - 1), sq_nonneg (Q - 1)]
    nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (1 + P ^ 2) + (1 + Q ^ 2)),
      sq_nonneg ((1 + P ^ 2) - (1 + Q ^ 2))]
  rw [e1, e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + P ^ 2) ^ 2 * (1 + Q ^ 2) ^ 2),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right key (by positivity)

private theorem ks_lam_diff (N : ℕ) {R : ℝ} (hR : 0 < R) (z a b : ℝ × ℝ) :
    |sphereLam N R z a - sphereLam N R z b| ≤
      ‖chordVec N a - chordVec N b‖ / R * (sphereLam N R z a + sphereLam N R z b) := by
  simp only [sphereLam, ks_lamRaw_eq N hR]
  set P := ‖chordVec N z - chordVec N a‖ / R
  set Q := ‖chordVec N z - chordVec N b‖ / R
  have hPQ : |P - Q| ≤ ‖chordVec N a - chordVec N b‖ / R := by
    rw [← sub_div, abs_div, abs_of_pos hR]
    refine div_le_div_of_nonneg_right ?_ hR.le
    have := abs_norm_sub_norm_le (chordVec N z - chordVec N a) (chordVec N z - chordVec N b)
    rwa [sub_sub_sub_cancel_left, norm_sub_rev (chordVec N b) (chordVec N a)] at this
  have hc := ks_ratio_core (P := P) (Q := Q) (by positivity) (by positivity)
  have hK : 0 ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by positivity
  have e : sphereC N R ^ 2 * (4 / R ^ 2 * (1 / (1 + P ^ 2) ^ 2)) -
      sphereC N R ^ 2 * (4 / R ^ 2 * (1 / (1 + Q ^ 2) ^ 2)) =
      sphereC N R ^ 2 * (4 / R ^ 2) * (1 / (1 + P ^ 2) ^ 2 - 1 / (1 + Q ^ 2) ^ 2) := by ring
  rw [e, abs_mul, abs_of_nonneg hK]
  calc sphereC N R ^ 2 * (4 / R ^ 2) * |1 / (1 + P ^ 2) ^ 2 - 1 / (1 + Q ^ 2) ^ 2|
      ≤ sphereC N R ^ 2 * (4 / R ^ 2) *
          (|P - Q| * (1 / (1 + P ^ 2) ^ 2 + 1 / (1 + Q ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hc hK
    _ ≤ sphereC N R ^ 2 * (4 / R ^ 2) * (‖chordVec N a - chordVec N b‖ / R *
          (1 / (1 + P ^ 2) ^ 2 + 1 / (1 + Q ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPQ (by positivity)) hK
    _ = _ := by ring

private theorem ks_lam_l1 (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (a b : ℝ × ℝ) :
    ∫ z in torusBox N, |sphereLam N R z a - sphereLam N R z b| ≤
      2 * min 1 (‖chordVec N a - chordVec N b‖ / R) := by
  set δ := min 1 (‖chordVec N a - chordVec N b‖ / R) with hδ
  have hpt : ∀ z, |sphereLam N R z a - sphereLam N R z b| ≤
      δ * (sphereLam N R z a + sphereLam N R z b) := by
    intro z
    rcases min_cases 1 (‖chordVec N a - chordVec N b‖ / R) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hδ, h, one_mul]
      have ha := (sphereLam_pos N hR z a).le
      have hb := (sphereLam_pos N hR z b).le
      rw [abs_le]
      constructor <;> linarith
    · rw [hδ, h]
      exact ks_lam_diff N hR z a b
  have ia : Integrable (fun z => sphereLam N R z a) (volume.restrict (torusBox N)) :=
    ks_integrableOn N (ks_lam_cont' N hR continuous_id continuous_const)
  have ib : Integrable (fun z => sphereLam N R z b) (volume.restrict (torusBox N)) :=
    ks_integrableOn N (ks_lam_cont' N hR continuous_id continuous_const)
  calc ∫ z in torusBox N, |sphereLam N R z a - sphereLam N R z b|
      ≤ ∫ z in torusBox N, δ * (sphereLam N R z a + sphereLam N R z b) :=
        integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) ((ia.add ib).const_mul δ)
          (ae_of_all _ hpt)
    _ = δ * ((∫ z in torusBox N, sphereLam N R z a) + ∫ z in torusBox N, sphereLam N R z b) := by
        rw [integral_const_mul, integral_add ia ib]
    _ = 2 * δ := by
        rw [sphereLam_integral N hR a, sphereLam_integral N hR b]
        ring


/-- `stageG N L` is a displacement density in the sense of `KernelShift_G`. -/
private theorem ks_G_stage (N : ℕ) [NeZero N] {L : ℝ} (hL : 0 < L) : KernelShift_G N (stageG N L) where
  cont := by
    have := ks_lam_cont' N hL (X := ℝ × ℝ) (f := id) (g := fun _ => (0 : ℝ × ℝ)) continuous_id
      continuous_const
    exact this
  nonneg := fun z => (sphereLam_pos N hL z 0).le
  mass := fun z => by
    simp_rw [← sphereLam_eq_stageG]
    exact sphereLam_integral N hL z
  per1 := fun a b => ks_lam_per1 N L a b 0
  per2 := fun a b => ks_lam_per2 N L a b 0

/-! ### The sphere tests -/

private theorem ks_embL_apply (a : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    sphere_embL (a, t) = WithLp.toLp 2 fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then WithLp.ofLp a ⟨k, h⟩ else t := rfl

private theorem ks_sphereTest_eq (N : ℕ) (R : ℝ) (x : ℝ × ℝ) (i : Site N) :
    sphereTest N R x i = sphereC N R • sphere_sig (R⁻¹ • (siteVec N i - chordVec N x)) := by
  rw [sphere_sig, smul_smul, ← div_eq_mul_inv, sphereTest, stereo, ks_embL_apply]
  congr 1

private theorem ks_sig_cont : Continuous sphere_sig := by
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 4) => (1 + ‖v‖ ^ 2)⁻¹ :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀ fun v =>
      (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2).ne'
  have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 4) =>
      sphere_embL ((2 : ℝ) • v, 1 - ‖v‖ ^ 2) :=
    sphere_embL.continuous.comp ((continuous_id.const_smul (2 : ℝ)).prodMk
      (continuous_const.sub (continuous_norm.pow 2)))
  exact h1.smul h2

private theorem ks_test_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun y => sphereTest N R y i := by
  simp_rw [ks_sphereTest_eq]
  exact (ks_sig_cont.comp ((continuous_const.sub (ks_continuous_chordVec N)).const_smul
    R⁻¹)).const_smul (sphereC N R)

/-- `‖Σ_k w_k v_k‖² ≤ (Σ_k w_k)(Σ_k w_k ‖v_k‖²)` for `w ≥ 0`. -/
private theorem ks_cs {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : ι → ℝ) (v : ι → F) (hw : ∀ k, 0 ≤ w k) :
    ‖∑ k, w k • v k‖ ^ 2 ≤ (∑ k, w k) * ∑ k, w k * ‖v k‖ ^ 2 := by
  have h1 : ‖∑ k, w k • v k‖ ≤ ∑ k, w k * ‖v k‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw k)]
  have h2 : (∑ k, w k * ‖v k‖) ^ 2 ≤ (∑ k, w k) * ∑ k, w k * ‖v k‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (w k))
      (fun k => Real.sqrt (w k) * ‖v k‖)
    have e1 : ∀ k, Real.sqrt (w k) * (Real.sqrt (w k) * ‖v k‖) = w k * ‖v k‖ := fun k => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw k)]
    have e2 : ∀ k, Real.sqrt (w k) ^ 2 = w k := fun k => Real.sq_sqrt (hw k)
    have e3 : ∀ k, (Real.sqrt (w k) * ‖v k‖) ^ 2 = w k * ‖v k‖ ^ 2 := fun k => by
      rw [mul_pow, Real.sq_sqrt (hw k)]
    simp only [e1, e2, e3] at this
    exact this
  calc ‖∑ k, w k • v k‖ ^ 2 ≤ (∑ k, w k * ‖v k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- (45.17) [eq:FL8]: the first line, the isometry of `J_R`, and the second line. -/
theorem kernel_shift_sphere : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R → R ≤ N →
    ∀ i j : Site N,
    let r := ‖siteVec N i - siteVec N j‖
    let J := fun x : ℝ × ℝ => fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j)
    (∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
      min (r ^ 2) (C * R ^ 2 * (1 + Real.posLog (r / R)))) ∧
    (∀ v : EuclideanSpace ℝ (Fin 4), ∫ x in torusBox N, ‖J x v‖ ^ 2 = ‖v‖ ^ 2) ∧
    ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j -
        J x (siteVec N i - siteVec N j)‖ ^ 2 ≤ (C * r * min 1 (r / R)) ^ 2 := by
  obtain ⟨C₀, hC₀, hid⟩ := sphere_identities
  obtain ⟨C₁, hC₁, hpair⟩ := sphere_pair
  refine ⟨C₀ + C₁ + 2, by positivity, fun N _ R hR1 hRN i j => ?_⟩
  intro r J
  have hR : 0 < R := by linarith
  have hr0 : 0 ≤ r := norm_nonneg _
  have hlam : Continuous fun x => sphereLam N R x (siteEmb j) :=
    ks_lam_cont' N hR continuous_id continuous_const
  have hlamI : ∫ x in torusBox N, sphereLam N R x (siteEmb j) = 1 := sphereLam_integral N hR _
  have hJ2 : ∀ (x : ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 4)),
      ‖J x v‖ ^ 2 = sphereLam N R x (siteEmb j) * ‖v‖ ^ 2 := fun x v =>
    (hid N R hR1 hRN x i j).2.1 v
  have hP := (hpair N R hR1 hRN i j).1
  have hrl : Continuous fun x : ℝ × ℝ => r ^ 2 * sphereLam N R x (siteEmb j) :=
    continuous_const.mul hlam
  have hD : Continuous fun x => ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 :=
    (((ks_test_cont N R i).sub (ks_test_cont N R j)).norm).pow 2
  refine ⟨?_, fun v => ?_, ?_⟩
  · refine hP.trans (min_le_min le_rfl ?_)
    have h0 : 0 ≤ R ^ 2 * (1 + Real.posLog (r / R)) := by
      have := Real.posLog_nonneg (x := r / R)
      positivity
    nlinarith
  · simp_rw [hJ2, integral_mul_const, hlamI, one_mul]
  · have hpt1 : ∀ x : ℝ × ℝ, ‖sphereTest N R x i - sphereTest N R x j - J x (siteVec N i - siteVec N j)‖ ^ 2 ≤
        C₀ ^ 2 * (r ^ 4 / R ^ 2) * sphereLam N R x (siteEmb j) := by
      intro x
      have h3 := (hid N R hR1 hRN x i j).2.2
      have hl0 : 0 ≤ sphereLam N R x (siteEmb j) := (sphereLam_pos N hR _ _).le
      have h4 : ‖sphereTest N R x i - sphereTest N R x j - J x (siteVec N i - siteVec N j)‖ ^ 2 ≤
          (C₀ * Real.sqrt (sphereLam N R x (siteEmb j)) * r ^ 2 / R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
      refine h4.trans (le_of_eq ?_)
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hl0]
      ring
    have hpt2 : ∀ x : ℝ × ℝ, ‖sphereTest N R x i - sphereTest N R x j - J x (siteVec N i - siteVec N j)‖ ^ 2 ≤
        2 * ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 + 2 * (r ^ 2 * sphereLam N R x (siteEmb j)) := by
      intro x
      have h := hJ2 x (siteVec N i - siteVec N j)
      have hh : ‖sphereTest N R x i - sphereTest N R x j - J x (siteVec N i - siteVec N j)‖ ^ 2 ≤
          2 * ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 + 2 * ‖J x (siteVec N i - siteVec N j)‖ ^ 2 := by
        have := norm_sub_le (sphereTest N R x i - sphereTest N R x j) (J x (siteVec N i - siteVec N j))
        nlinarith [norm_nonneg (sphereTest N R x i - sphereTest N R x j),
          norm_nonneg (J x (siteVec N i - siteVec N j)),
          norm_nonneg (sphereTest N R x i - sphereTest N R x j - J x (siteVec N i - siteVec N j)),
          sq_nonneg (‖sphereTest N R x i - sphereTest N R x j‖ - ‖J x (siteVec N i - siteVec N j)‖)]
      rw [h] at hh
      change _ ≤ 2 * _ + 2 * (sphereLam N R x (siteEmb j) * r ^ 2) at hh
      linarith
    have hI1 : ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j - J x (siteVec N i - siteVec N j)‖ ^ 2 ≤
        C₀ ^ 2 * (r ^ 4 / R ^ 2) := by
      calc _ ≤ ∫ x in torusBox N, C₀ ^ 2 * (r ^ 4 / R ^ 2) * sphereLam N R x (siteEmb j) :=
            integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
              ((ks_integrableOn N hlam).const_mul _) (ae_of_all _ hpt1)
        _ = _ := by rw [integral_const_mul, hlamI, mul_one]
    have hI2 : ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j - J x (siteVec N i - siteVec N j)‖ ^ 2 ≤
        4 * r ^ 2 := by
      calc _ ≤ ∫ x in torusBox N, (2 * ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 +
              2 * (r ^ 2 * sphereLam N R x (siteEmb j))) :=
            integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
              (((ks_integrableOn N hD).const_mul 2).add
                ((ks_integrableOn N hrl).const_mul 2))
              (ae_of_all _ hpt2)
        _ = 2 * (∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2) +
              2 * (r ^ 2 * ∫ x in torusBox N, sphereLam N R x (siteEmb j)) := by
            rw [integral_add ((ks_integrableOn N hD).const_mul 2)
              ((ks_integrableOn N hrl).const_mul 2), integral_const_mul,
              integral_const_mul, integral_const_mul]
        _ ≤ 4 * r ^ 2 := by
            rw [hlamI]
            have : ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤ r ^ 2 :=
              hP.trans (min_le_left _ _)
            nlinarith
    rcases le_total R r with hRr | hrR
    · have hm : min 1 (r / R) = 1 := min_eq_left ((one_le_div hR).mpr hRr)
      rw [hm, mul_one]
      calc _ ≤ 4 * r ^ 2 := hI2
        _ ≤ ((C₀ + C₁ + 2) * r) ^ 2 := by
          have h4 : (4 : ℝ) ≤ (C₀ + C₁ + 2) ^ 2 := by nlinarith
          calc 4 * r ^ 2 ≤ (C₀ + C₁ + 2) ^ 2 * r ^ 2 := by gcongr
            _ = _ := by ring
    · have hm : min 1 (r / R) = r / R := min_eq_right ((div_le_one hR).mpr hrR)
      rw [hm]
      calc _ ≤ C₀ ^ 2 * (r ^ 4 / R ^ 2) := hI1
        _ ≤ ((C₀ + C₁ + 2) * r * (r / R)) ^ 2 := by
          have : C₀ ^ 2 ≤ (C₀ + C₁ + 2) ^ 2 := pow_le_pow_left₀ hC₀.le (by linarith) 2
          have h0 : 0 ≤ r ^ 4 / R ^ 2 := by positivity
          calc C₀ ^ 2 * (r ^ 4 / R ^ 2) ≤ (C₀ + C₁ + 2) ^ 2 * (r ^ 4 / R ^ 2) :=
                mul_le_mul_of_nonneg_right this h0
            _ = _ := by ring

/-! ### Rows of the sphere tests -/

private theorem ks_rowZ_cont {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (R : ℝ) (i : Site N) :
    Continuous fun y => rowZ W (sphereTest N R y) i := by
  have h : Continuous fun y => rowCent W (sphereTest N R y) i := by
    unfold rowCent
    exact continuous_finsetSum _ fun k _ =>
      ((ks_test_cont N R k).sub (ks_test_cont N R i)).const_smul (W i k)
  unfold rowZ
  exact (h.norm.pow 2).div_const _

/-- `Z_j ≤ d_j` for any nonnegative weights. -/
private theorem ks_rowZ_le {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (hW : ∀ i k, 0 ≤ W i k)
    (X : Site N → EuclideanSpace ℝ (Fin 5)) (j : Site N) : rowZ W X j ≤ rowEn W X j := by
  have hd : 0 ≤ rowEn W X j := Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (sq_nonneg _)
  have hα : 0 ≤ wAlpha W j := Finset.sum_nonneg fun k _ => hW j k
  rcases hα.eq_or_lt with h0 | hpos
  · rw [rowZ, ← h0, div_zero]
    exact hd
  · rw [rowZ, div_le_iff₀ hpos]
    have := ks_cs (fun k => W j k) (fun k => X k - X j) (hW j)
    refine this.trans (le_of_eq ?_)
    rw [rowEn, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_sub_rev]

private theorem ks_chordVec_norm_le (N : ℕ) [NeZero N] (x : ℝ × ℝ) : ‖chordVec N x‖ ≤ N / 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h : ‖chordVec N x‖ ^ 2 = 2 * ((N : ℝ) / Real.pi) ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.1 / N)
    have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.2 / N)
    linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, h]
  have hπ2 : 8 ≤ Real.pi ^ 2 := by nlinarith
  rw [div_pow, div_pow]
  have : 2 * ((N : ℝ) ^ 2 / Real.pi ^ 2) ≤ (N : ℝ) ^ 2 / 2 ^ 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (N : ℝ)]
  exact this

private theorem ks_site_dist_le (N : ℕ) [NeZero N] (i j : Site N) :
    ‖siteVec N i - siteVec N j‖ ≤ N := by
  have := norm_sub_le (chordVec N (siteEmb i)) (chordVec N (siteEmb j))
  have h1 := ks_chordVec_norm_le N (siteEmb i)
  have h2 := ks_chordVec_norm_le N (siteEmb j)
  change ‖chordVec N (siteEmb i) - chordVec N (siteEmb j)‖ ≤ N
  linarith

/-- `∫ Z_j(f_{R,x}) dx ≤ C R² (1 + log N) α_j` for `1 ≤ R ≤ N`. -/
private theorem ks_int_rowZ {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hpair : ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R → R ≤ N → ∀ i j : Site N,
      ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
        min (‖siteVec N i - siteVec N j‖ ^ 2)
          (C₁ * R ^ 2 * (1 + Real.posLog (‖siteVec N i - siteVec N j‖ / R))))
    (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (hR1 : 1 ≤ R) (hRN : R ≤ N)
    (j : Site N) :
    ∫ x in torusBox N, rowZ (scatW S) (sphereTest N R x) j ≤
      C₁ * R ^ 2 * (1 + Real.log N) * scatAlpha S j := by
  have hW : ∀ i k, 0 ≤ scatW S i k := fun i k => sq_nonneg _
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hR : 0 < R := by linarith
  have hcont : ∀ k, Continuous fun x => ‖sphereTest N R x j - sphereTest N R x k‖ ^ 2 :=
    fun k => (((ks_test_cont N R j).sub (ks_test_cont N R k)).norm).pow 2
  have hint : ∀ k, IntegrableOn (fun x => scatW S j k *
      ‖sphereTest N R x j - sphereTest N R x k‖ ^ 2) (torusBox N) := fun k =>
    ks_integrableOn N (continuous_const.mul (hcont k))
  calc ∫ x in torusBox N, rowZ (scatW S) (sphereTest N R x) j
      ≤ ∫ x in torusBox N, rowEn (scatW S) (sphereTest N R x) j :=
        integral_mono_of_nonneg
          (ae_of_all _ fun x => div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => hW j k))
          (ks_integrableOn N (continuous_finsetSum _ fun k _ => continuous_const.mul (hcont k)))
          (ae_of_all _ fun x => ks_rowZ_le _ hW _ j)
    _ = ∑ k, scatW S j k * ∫ x in torusBox N, ‖sphereTest N R x j - sphereTest N R x k‖ ^ 2 := by
        unfold rowEn
        rw [integral_finsetSum _ fun k _ => hint k]
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    _ ≤ ∑ k, scatW S j k * (C₁ * R ^ 2 * (1 + Real.log N)) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hW j k)
        refine (hpair N R hR1 hRN j k).trans ((min_le_right _ _).trans ?_)
        have hr : ‖siteVec N j - siteVec N k‖ / R ≤ N :=
          (div_le_self (norm_nonneg _) hR1).trans (ks_site_dist_le N j k)
        have : Real.posLog (‖siteVec N j - siteVec N k‖ / R) ≤ Real.log N := by
          rw [← Real.log_of_nat_eq_posLog]
          exact Real.posLog_le_posLog (by have := norm_nonneg (siteVec N j - siteVec N k)
                                          have : 0 ≤ ‖siteVec N j - siteVec N k‖ / R := by positivity
                                          linarith) hr
        have h0 : 0 ≤ C₁ * R ^ 2 := by positivity
        nlinarith
    _ = C₁ * R ^ 2 * (1 + Real.log N) * scatAlpha S j := by
        rw [← Finset.sum_mul]
        unfold scatAlpha
        ring

/-- (45.19) [eq:FL10] for any row set with `e_j ≥ 𝓑^{100} R_k²`. -/
theorem kernel_shift_large : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m k : ℕ) (Bs G₀ : ℝ),
    k ≤ m → 1 ≤ Bs → 0 ≤ G₀ → Bs ^ G₀ * 2 ^ m ≤ N →
    ∀ (S : Matrix (Site N) (Site N) ℂ) (sel : Finset (Site N)),
    (∀ j ∈ sel, Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 ≤ moveRowE N S j) →
    ∫ y in torusBox N, ∫ x in torusBox N, moveGk N (stageG N (Bs ^ G₀ * 2 ^ m)) m k y x *
        ∑ j ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ k) x) j ≤
      C * (1 + Real.log N) * Bs ^ (-100 : ℝ) * ∑ j, rowEn (scatW S) (siteVec N) j := by
  obtain ⟨C₁, hC₁, hpair'⟩ := sphere_pair
  have hpair : ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R → R ≤ N → ∀ i j : Site N,
      ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
        min (‖siteVec N i - siteVec N j‖ ^ 2)
          (C₁ * R ^ 2 * (1 + Real.posLog (‖siteVec N i - siteVec N j‖ / R))) :=
    fun N _ R hR1 hRN i j => (hpair' N R hR1 hRN i j).1
  refine ⟨C₁, hC₁, fun N _ m k Bs G₀ hkm hB hG hL S sel hsel => ?_⟩
  have hBG : 1 ≤ Bs ^ G₀ := Real.one_le_rpow hB hG
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hLpos : 0 < Bs ^ G₀ * 2 ^ m := by positivity
  have hkN : (2 : ℝ) ^ k ≤ N := by
    refine le_trans ?_ hL
    calc (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hkm
      _ = 1 * 2 ^ m := (one_mul _).symm
      _ ≤ Bs ^ G₀ * 2 ^ m := by gcongr
  have hg := ks_G_stage N hLpos
  have hGk := ks_gk hg m k hkm
  have hW : ∀ i k, 0 ≤ scatW S i k := fun i k => sq_nonneg _
  have hZc : Continuous fun x => ∑ j ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ k) x) j :=
    continuous_finsetSum _ fun j _ => ks_rowZ_cont _ _ j
  have hFc : Continuous (Function.uncurry fun y x => moveGk N (stageG N (Bs ^ G₀ * 2 ^ m)) m k y x *
      ∑ j ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ k) x) j) :=
    (hGk.cont).mul (hZc.comp continuous_snd)
  rw [ks_swap N hFc]
  have hstep : ∀ x, ∫ y in torusBox N, moveGk N (stageG N (Bs ^ G₀ * 2 ^ m)) m k y x *
      ∑ j ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ k) x) j =
        ∑ j ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ k) x) j := by
    intro x
    rw [integral_mul_const, hGk.mass x, one_mul]
  simp_rw [hstep]
  rw [integral_finsetSum _ fun j _ => ks_integrableOn N (ks_rowZ_cont _ _ j)]
  have hbound : ∀ j ∈ sel, ∫ x in torusBox N, rowZ (scatW S) (sphereTest N (2 ^ k) x) j ≤
      C₁ * (1 + Real.log N) * Bs ^ (-100 : ℝ) * rowEn (scatW S) (siteVec N) j := by
    intro j hj
    have h1 := ks_int_rowZ hC₁ hpair N S (2 ^ k) h2k hkN j
    have h100 : 1 ≤ Bs ^ (100 : ℝ) := Real.one_le_rpow hB (by norm_num)
    have hej := hsel j hj
    have hα0 : 0 ≤ scatAlpha S j := Finset.sum_nonneg fun k _ => hW j k
    have hαpos : 0 < scatAlpha S j := by
      rcases hα0.eq_or_lt with h | h
      · exfalso
        have : moveRowE N S j = 0 := by rw [moveRowE, ← h, div_zero]
        rw [this] at hej
        have : 0 < Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 := by positivity
        linarith
      · exact h
    have hd : Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 * scatAlpha S j ≤
        rowEn (scatW S) (siteVec N) j := by
      rw [moveRowE, le_div_iff₀ hαpos] at hej
      exact hej
    have hneg : Bs ^ (-100 : ℝ) = (Bs ^ (100 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
    have hBpos : 0 < Bs ^ (100 : ℝ) := by linarith
    have h3 : ((2 : ℝ) ^ k) ^ 2 * scatAlpha S j ≤ Bs ^ (-100 : ℝ) * rowEn (scatW S) (siteVec N) j := by
      rw [hneg, inv_mul_eq_div, le_div_iff₀ hBpos]
      linarith
    have hlog : 0 ≤ 1 + Real.log N := by
      have : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
      linarith
    calc _ ≤ C₁ * ((2 : ℝ) ^ k) ^ 2 * (1 + Real.log N) * scatAlpha S j := h1
      _ = C₁ * (1 + Real.log N) * (((2 : ℝ) ^ k) ^ 2 * scatAlpha S j) := by ring
      _ ≤ C₁ * (1 + Real.log N) * (Bs ^ (-100 : ℝ) * rowEn (scatW S) (siteVec N) j) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  calc ∑ j ∈ sel, ∫ x in torusBox N, rowZ (scatW S) (sphereTest N (2 ^ k) x) j
      ≤ ∑ j ∈ sel, C₁ * (1 + Real.log N) * Bs ^ (-100 : ℝ) * rowEn (scatW S) (siteVec N) j :=
        Finset.sum_le_sum hbound
    _ ≤ ∑ j, C₁ * (1 + Real.log N) * Bs ^ (-100 : ℝ) * rowEn (scatW S) (siteVec N) j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
        have hlog : 0 ≤ 1 + Real.log N := by
          have : 0 ≤ Real.log N :=
            Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
          linarith
        have hBn : 0 ≤ Bs ^ (-100 : ℝ) := Real.rpow_nonneg (by linarith) _
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum]

/-! ### The second-order expansion for small rows -/

private theorem ks_amgm {a b t : ℝ} (ht : 0 < t) : a * b ≤ t / 2 * a ^ 2 + b ^ 2 / (2 * t) := by
  have h : t / 2 * a ^ 2 + b ^ 2 / (2 * t) - a * b = (t * a - b) ^ 2 / (2 * t) := by
    field_simp
    ring
  have : 0 ≤ (t * a - b) ^ 2 / (2 * t) := by positivity
  linarith

/-- The row average of the sphere tests against the row average of the chord data: the difference
of the two squared norms is at most `2 C e^{3/2}/R`. -/
private theorem ks_small_core {C₀ : ℝ} (hC₀ : 0 < C₀) (N : ℕ) [NeZero N] (R : ℝ) (hR : 0 < R)
    (S : Matrix (Site N) (Site N) ℂ) (j : Site N)
    (hJ2 : ∀ (x : ℝ × ℝ) (w : EuclideanSpace ℝ (Fin 4)),
      ‖fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) w‖ ^ 2 =
        sphereLam N R x (siteEmb j) * ‖w‖ ^ 2)
    (hJ3 : ∀ (x : ℝ × ℝ) (i : Site N),
      ‖sphereTest N R x i - sphereTest N R x j -
          fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j)
            (siteVec N i - siteVec N j)‖ ≤
        C₀ * Real.sqrt (sphereLam N R x (siteEmb j)) * ‖siteVec N i - siteVec N j‖ ^ 2 / R)
    (hP1 : ∀ i : Site N, ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
      ‖siteVec N i - siteVec N j‖ ^ 2) :
    |(∫ x in torusBox N,
        ‖∑ i, scatP S j i • (sphereTest N R x i - sphereTest N R x j)‖ ^ 2) -
      ‖∑ i, scatP S j i • (siteVec N i - siteVec N j)‖ ^ 2| ≤
      2 * C₀ * (moveRowE N S j * Real.sqrt (moveRowE N S j)) / R := by
  set e := moveRowE N S j with he
  have hW : ∀ i k, 0 ≤ scatW S i k := fun i k => sq_nonneg _
  have hα0 : 0 ≤ scatAlpha S j := Finset.sum_nonneg fun k _ => hW j k
  have hP0 : ∀ i, 0 ≤ scatP S j i := fun i => div_nonneg (hW j i) hα0
  rcases hα0.eq_or_lt with hα | hα
  · have hP : ∀ i, scatP S j i = 0 := fun i => by rw [scatP, ← hα, div_zero]
    have he0 : e = 0 := by rw [he, moveRowE, ← hα, div_zero]
    simp only [hP, zero_smul, Finset.sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, sub_self, abs_zero, he0, Real.sqrt_zero,
      mul_zero, zero_div, le_refl]
  set P : Site N → ℝ := fun i => scatP S j i with hPdef
  have hPsum : ∑ i, P i = 1 := by
    simp only [hPdef, scatP]
    rw [← Finset.sum_div]
    exact div_self hα.ne'
  have hr : ∀ i, 0 ≤ ‖siteVec N i - siteVec N j‖ ^ 2 := fun i => sq_nonneg _
  have heq : e = ∑ i, P i * ‖siteVec N i - siteVec N j‖ ^ 2 := by
    rw [he, moveRowE, rowEn, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hPdef, scatP]
    rw [norm_sub_rev (siteVec N j) (siteVec N i)]
    ring
  have he0 : 0 ≤ e := by rw [heq]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hP0 i) (hr i)
  set u := ∑ i, P i • (siteVec N i - siteVec N j) with hu
  set E : ℝ × ℝ → EuclideanSpace ℝ (Fin 5) :=
    fun x => ∑ i, P i • (sphereTest N R x i - sphereTest N R x j) with hE
  set J : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    fun x => fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) with hJ
  set lam : ℝ × ℝ → ℝ := fun x => sphereLam N R x (siteEmb j) with hlam
  have hlamc : Continuous lam := ks_lam_cont' N hR continuous_id continuous_const
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => (sphereLam_pos N hR _ _).le
  have hlamI : ∫ x in torusBox N, lam x = 1 := sphereLam_integral N hR _
  have hEc : Continuous fun x => ‖E x‖ ^ 2 := by
    refine (continuous_norm.comp ?_).pow 2
    exact continuous_finsetSum _ fun i _ =>
      (((ks_test_cont N R i).sub (ks_test_cont N R j))).const_smul (P i)
  have hu2 : ‖u‖ ^ 2 ≤ e := by
    have := ks_cs P (fun i => siteVec N i - siteVec N j) hP0
    rw [hPsum, one_mul, ← heq] at this
    exact this
  have hE2 : ∀ x, ‖E x‖ ^ 2 ≤ ∑ i, P i * ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 := by
    intro x
    have := ks_cs P (fun i => sphereTest N R x i - sphereTest N R x j) hP0
    rwa [hPsum, one_mul] at this
  have hfc : ∀ i : Site N, Continuous fun x : ℝ × ℝ =>
      P i * ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 := fun i =>
    continuous_const.mul ((((ks_test_cont N R i).sub (ks_test_cont N R j)).norm).pow 2)
  have hEint : ∫ x in torusBox N, ‖E x‖ ^ 2 ≤ e := by
    calc ∫ x in torusBox N, ‖E x‖ ^ 2
        ≤ ∫ x in torusBox N, ∑ i, P i * ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 :=
          integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
            (ks_integrableOn N (continuous_finsetSum _ fun i _ => hfc i))
            (ae_of_all _ hE2)
      _ = ∑ i, P i * ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 := by
          rw [integral_finsetSum _ fun i _ => ks_integrableOn N (hfc i)]
          exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      _ ≤ ∑ i, P i * ‖siteVec N i - siteVec N j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hP1 i) (hP0 i)
      _ = e := heq.symm
  -- the pointwise comparison of `E x` with `J x u`
  have hdiff : ∀ x, ‖E x - J x u‖ ≤ C₀ * Real.sqrt (lam x) * e / R := by
    intro x
    have hJu' : J x u = ∑ i, P i • J x (siteVec N i - siteVec N j) := by
      rw [hu, map_sum]
      simp only [map_smul]
    have h1 : E x - J x u = ∑ i, P i • (sphereTest N R x i - sphereTest N R x j -
        J x (siteVec N i - siteVec N j)) := by
      rw [hJu']
      simp only [hE]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖P i • (sphereTest N R x i - sphereTest N R x j -
          J x (siteVec N i - siteVec N j))‖
        ≤ ∑ i, P i * (C₀ * Real.sqrt (lam x) * ‖siteVec N i - siteVec N j‖ ^ 2 / R) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP0 i)]
          exact mul_le_mul_of_nonneg_left (hJ3 x i) (hP0 i)
      _ = C₀ * Real.sqrt (lam x) * e / R := by
          rw [heq, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  have hJu : ∀ x, ‖J x u‖ ^ 2 = lam x * ‖u‖ ^ 2 := fun x => hJ2 x u
  -- pointwise: `|‖E‖² − λ‖u‖²| ≤ (t/2) C₀² λ e²/R² + (1/t)(‖E‖² + λ‖u‖²)`
  have hpt : ∀ t : ℝ, 0 < t → ∀ x : ℝ × ℝ, |‖E x‖ ^ 2 - lam x * ‖u‖ ^ 2| ≤
      t / 2 * (C₀ ^ 2 * (e / R) ^ 2 * lam x) + (1 / t) * (‖E x‖ ^ 2 + lam x * ‖u‖ ^ 2) := by
    intro t ht x
    set a := ‖E x - J x u‖ with ha
    set b := ‖E x‖ + ‖J x u‖ with hb
    have h1 : |‖E x‖ ^ 2 - lam x * ‖u‖ ^ 2| ≤ a * b := by
      rw [← hJu x]
      have e1 : ‖E x‖ ^ 2 - ‖J x u‖ ^ 2 = (‖E x‖ - ‖J x u‖) * (‖E x‖ + ‖J x u‖) := by ring
      rw [e1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖E x‖ + ‖J x u‖)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (abs_norm_sub_norm_le _ _)
    have h2 := ks_amgm (a := a) (b := b) ht
    have ha2 : a ^ 2 ≤ C₀ ^ 2 * (e / R) ^ 2 * lam x := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hdiff x) 2
      refine this.trans (le_of_eq ?_)
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (hlam0 x), div_pow]
      ring
    have hb2 : b ^ 2 ≤ 2 * (‖E x‖ ^ 2 + lam x * ‖u‖ ^ 2) := by
      rw [← hJu x]
      nlinarith [sq_nonneg (‖E x‖ - ‖J x u‖)]
    have h3 : b ^ 2 / (2 * t) ≤ (1 / t) * (‖E x‖ ^ 2 + lam x * ‖u‖ ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / t * (‖E x‖ ^ 2 + lam x * ‖u‖ ^ 2) * (2 * t) =
          2 * (‖E x‖ ^ 2 + lam x * ‖u‖ ^ 2) := by field_simp
      rw [this]
      exact hb2
    have h4 : t / 2 * a ^ 2 ≤ t / 2 * (C₀ ^ 2 * (e / R) ^ 2 * lam x) :=
      mul_le_mul_of_nonneg_left ha2 (by positivity)
    linarith
  have hintE : Integrable (fun x => ‖E x‖ ^ 2) (volume.restrict (torusBox N)) :=
    ks_integrableOn N hEc
  have hintL : Integrable (fun x => lam x * ‖u‖ ^ 2) (volume.restrict (torusBox N)) :=
    ks_integrableOn N (hlamc.mul continuous_const)
  have hmain : ∀ t : ℝ, 0 < t →
      |(∫ x in torusBox N, ‖E x‖ ^ 2) - ‖u‖ ^ 2| ≤
        t / 2 * (C₀ ^ 2 * (e / R) ^ 2) + 2 * e / t := by
    intro t ht
    have hl : ∫ x in torusBox N, lam x * ‖u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [integral_mul_const, hlamI, one_mul]
    have hrhs : Integrable (fun x => t / 2 * (C₀ ^ 2 * (e / R) ^ 2 * lam x) +
        (1 / t) * (‖E x‖ ^ 2 + lam x * ‖u‖ ^ 2)) (volume.restrict (torusBox N)) :=
      (((ks_integrableOn N hlamc).const_mul _).const_mul _).add ((hintE.add hintL).const_mul _)
    calc |(∫ x in torusBox N, ‖E x‖ ^ 2) - ‖u‖ ^ 2|
        = |∫ x in torusBox N, (‖E x‖ ^ 2 - lam x * ‖u‖ ^ 2)| := by
          rw [integral_sub hintE hintL, hl]
      _ ≤ ∫ x in torusBox N, |‖E x‖ ^ 2 - lam x * ‖u‖ ^ 2| := abs_integral_le_integral_abs
      _ ≤ ∫ x in torusBox N, (t / 2 * (C₀ ^ 2 * (e / R) ^ 2 * lam x) +
            (1 / t) * (‖E x‖ ^ 2 + lam x * ‖u‖ ^ 2)) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) hrhs
            (ae_of_all _ (hpt t ht))
      _ = t / 2 * (C₀ ^ 2 * (e / R) ^ 2) + (1 / t) * ((∫ x in torusBox N, ‖E x‖ ^ 2) + ‖u‖ ^ 2) := by
          have i1 : Integrable (fun x => t / 2 * (C₀ ^ 2 * (e / R) ^ 2 * lam x))
              (volume.restrict (torusBox N)) :=
            ((ks_integrableOn N hlamc).const_mul _).const_mul _
          have i2 : Integrable (fun x => (1 / t) * (‖E x‖ ^ 2 + lam x * ‖u‖ ^ 2))
              (volume.restrict (torusBox N)) := (hintE.add hintL).const_mul _
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul, hlamI,
            integral_const_mul, integral_add hintE hintL, hl, mul_one]
      _ ≤ t / 2 * (C₀ ^ 2 * (e / R) ^ 2) + (1 / t) * (e + e) := by
          gcongr
      _ = _ := by ring
  rcases he0.eq_or_lt with h0 | hpos
  · have := hmain 1 one_pos
    rw [← h0] at this ⊢
    simp only [zero_div, mul_zero, Real.sqrt_zero, add_zero] at this ⊢
    simpa using this
  · have hse : 0 < Real.sqrt e := Real.sqrt_pos.mpr hpos
    have := hmain (2 * R / (C₀ * Real.sqrt e)) (by positivity)
    refine this.trans (le_of_eq ?_)
    have hs2 : Real.sqrt e ^ 2 = e := Real.sq_sqrt he0
    field_simp
    linarith [hs2]

private theorem ks_rpow_even (Bs : ℝ) (n : ℕ) (hn : Even n) : Bs ^ (n : ℝ) = |Bs| ^ n := by
  rw [Real.rpow_natCast]
  exact (hn.pow_abs Bs).symm

private theorem ks_rpow_neg_even (Bs : ℝ) (n : ℕ) (hn : Even n) :
    Bs ^ (-(n : ℝ)) = (|Bs| ^ n)⁻¹ := by
  rw [← Int.cast_natCast, ← Int.cast_neg, Real.rpow_intCast, _root_.zpow_neg, zpow_natCast]
  rw [hn.pow_abs Bs]

/-- (45.18) [eq:FL9] for `e_j ≤ 𝓑^{100} R_k²`, `k ≤ m − h³`, `h ≥ h₀`. -/
theorem kernel_shift_small : ∃ h₀ : ℝ, ∀ (N : ℕ) [NeZero N] (m k : ℕ) (Bs : ℝ),
    h₀ ≤ Real.log Bs → (k : ℝ) ≤ m - Real.log Bs ^ 3 → (2 : ℝ) ^ m ≤ N →
    ∀ (S : Matrix (Site N) (Site N) ℂ) (j : Site N),
    moveRowE N S j ≤ Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 →
    |(∫ x in torusBox N,
        ‖∑ i, scatP S j i • (sphereTest N (2 ^ m) x i - sphereTest N (2 ^ m) x j)‖ ^ 2) -
      ‖∑ i, scatP S j i • (siteVec N i - siteVec N j)‖ ^ 2| ≤
      Bs ^ (-30 : ℝ) * moveRowE N S j := by
  obtain ⟨C₀, hC₀, hid⟩ := sphere_identities
  obtain ⟨C₁, hC₁, hpair⟩ := sphere_pair
  refine ⟨11 + 2 * C₀, fun N _ m k Bs hh hk hmN S j hrow => ?_⟩
  set h := Real.log Bs with hhdef
  have hR1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hR : (0 : ℝ) < 2 ^ m := by positivity
  have core := ks_small_core hC₀ N ((2 : ℝ) ^ m) hR S j
    (fun x w => (hid N _ hR1 hmN x j j).2.1 w) (fun x i => (hid N _ hR1 hmN x i j).2.2)
    (fun i => ((hpair N _ hR1 hmN i j).1).trans (min_le_left _ _))
  set e := moveRowE N S j with he
  -- the size of `|Bs|`
  have hh11 : 11 ≤ h := by linarith
  have hBpos : 0 < |Bs| := by
    rcases (abs_nonneg Bs).eq_or_lt with h0 | h0
    · exfalso
      have : Bs = 0 := abs_eq_zero.mp h0.symm
      rw [hhdef, this, Real.log_zero] at hh11
      norm_num at hh11
    · exact h0
  have hBexp : |Bs| = Real.exp h := by rw [hhdef, ← Real.log_abs, Real.exp_log hBpos]
  have hB1 : 1 ≤ |Bs| := by
    rw [hBexp]; exact Real.one_le_exp (by linarith)
  -- `Bs ^ 100`, `Bs ^ (-30)`
  have e100 : Bs ^ (100 : ℝ) = |Bs| ^ 100 := by
    have := ks_rpow_even Bs 100 (by decide)
    simpa using this
  have e30 : Bs ^ (-30 : ℝ) = (|Bs| ^ 30)⁻¹ := by
    have := ks_rpow_neg_even Bs 30 (by decide)
    simpa using this
  rw [e30]
  rw [e100] at hrow
  -- `2^k 2^{h³} ≤ 2^m`
  have h2k : (2 : ℝ) ^ k * (2 : ℝ) ^ (h ^ 3) ≤ 2 ^ m := by
    have h1 : (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (h ^ 3) = (2 : ℝ) ^ ((k : ℝ) + h ^ 3) :=
      (Real.rpow_add (by norm_num) _ _).symm
    have h2 : (2 : ℝ) ^ ((k : ℝ) + h ^ 3) ≤ (2 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
    have h4 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
    rw [h3, h4, h1]
    exact h2
  -- `2 C₀ |Bs|^80 ≤ 2^{h³}`
  have hexp : 2 * C₀ * |Bs| ^ 80 ≤ (2 : ℝ) ^ (h ^ 3) := by
    have e1 : |Bs| ^ 80 = Real.exp (80 * h) := by
      rw [hBexp, ← Real.exp_natCast_mul]
      norm_num
    have e2 : (2 : ℝ) ^ (h ^ 3) = Real.exp (Real.log 2 * h ^ 3) :=
      Real.rpow_def_of_pos (by norm_num) _
    have e3 : 2 * C₀ ≤ Real.exp (2 * C₀) := by
      have := Real.add_one_le_exp (2 * C₀)
      linarith
    have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have e4 : 2 * C₀ + 80 * h ≤ Real.log 2 * h ^ 3 := by
      have hh2 : (121 : ℝ) ≤ h ^ 2 := by nlinarith
      have : (83 : ℝ) * h ≤ Real.log 2 * h ^ 3 := by
        have h3 : Real.log 2 * h ^ 3 = (Real.log 2 * h ^ 2) * h := by ring
        rw [h3]
        have : (83 : ℝ) ≤ Real.log 2 * h ^ 2 := by nlinarith
        nlinarith
      nlinarith
    rw [e1, e2]
    calc 2 * C₀ * Real.exp (80 * h) ≤ Real.exp (2 * C₀) * Real.exp (80 * h) := by gcongr
      _ = Real.exp (2 * C₀ + 80 * h) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr e4
  have he0 : 0 ≤ e := by
    rw [he, moveRowE]
    refine div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hsq : Real.sqrt e ≤ |Bs| ^ 50 * 2 ^ k := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc e ≤ |Bs| ^ 100 * ((2 : ℝ) ^ k) ^ 2 := hrow
      _ = (|Bs| ^ 50 * 2 ^ k) ^ 2 := by ring
  refine core.trans ?_
  -- `2 C₀ e √e / 2^m ≤ |Bs|^{-30} e`
  have hB30 : 0 < |Bs| ^ 30 := by positivity
  rw [div_le_iff₀ hR, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hB30]
  have hk' : (2 : ℝ) ^ k * 2 ^ (h ^ 3) ≤ 2 ^ m := h2k
  have hse : 0 ≤ Real.sqrt e := Real.sqrt_nonneg _
  calc 2 * C₀ * (e * Real.sqrt e) * |Bs| ^ 30
      ≤ 2 * C₀ * (e * (|Bs| ^ 50 * 2 ^ k)) * |Bs| ^ 30 := by gcongr
    _ = e * (2 * C₀ * |Bs| ^ 80 * 2 ^ k) := by ring
    _ ≤ e * ((2 : ℝ) ^ (h ^ 3) * 2 ^ k) := by gcongr
    _ ≤ e * 2 ^ m := by
        gcongr
        linarith

private theorem ks_lamRaw_eq_kap (N : ℕ) {s : ℝ} (hs : s ≠ 0) (x y : ℝ × ℝ) :
    lamRaw N s x y = sphere_kap s (‖chordVec N x - chordVec N y‖ ^ 2) := by
  have hP : 0 ≤ ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  have h2 : 0 < s ^ 2 := by positivity
  have h3 : 0 < s ^ 2 + ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  unfold lamRaw sphere_kap
  field_simp

private theorem ks_lamRaw_nonneg (N : ℕ) (s : ℝ) (x y : ℝ × ℝ) : 0 ≤ lamRaw N s x y := by
  unfold lamRaw
  positivity

private theorem ks_integral_lamRaw (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (y : ℝ × ℝ) :
    ∫ x in torusBox N, lamRaw N s x y = (sphereC N s ^ 2)⁻¹ := by
  have h1 := sphereLam_integral N hs y
  simp only [sphereLam] at h1
  rw [integral_const_mul] at h1
  exact eq_inv_of_mul_eq_one_right h1

private theorem ks_chord_sq_zero (N : ℕ) (x : ℝ × ℝ) :
    ‖chordVec N x - chordVec N 0‖ ^ 2 = sphere_chordE N x.1 + sphere_chordE N x.2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Prod.fst_zero,
    Prod.snd_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Matrix.head_cons,
    Matrix.tail_cons, sphere_chordE]
  have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.1 / N)
  have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

private theorem ks_chordE_nonneg (N : ℕ) (t : ℝ) : 0 ≤ sphere_chordE N t := by
  unfold sphere_chordE
  have := Real.cos_le_one (2 * Real.pi * t / N)
  have : 0 ≤ 2 - 2 * Real.cos (2 * Real.pi * t / N) := by linarith
  positivity

private theorem ks_chordE_eq_sin (N : ℕ) (t : ℝ) :
    sphere_chordE N t = 4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * t / N) ^ 2 := by
  unfold sphere_chordE
  rw [show 2 * Real.pi * t / N = 2 * (Real.pi * t / N) by ring, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi * t / N)
  linear_combination (-4 * ((N : ℝ) / Real.pi) ^ 2) * this

/-- Jordan's inequality for the chord: `e(u) ≥ 16u²/π²` for `0 ≤ u ≤ N/2`. -/
private theorem ks_chordE_ge_aux (N : ℕ) [NeZero N] {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ N / 2) :
    16 / Real.pi ^ 2 * u ^ 2 ≤
      4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * u / N) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  have hz0 : 0 ≤ Real.pi * u / N := by positivity
  have hz1 : Real.pi * u / N ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hj := Real.mul_le_sin hz0 hz1
  have h2 : 2 / Real.pi * (Real.pi * u / N) = 2 * u / N := by field_simp
  rw [h2] at hj
  have h0 : 0 ≤ 2 * u / N := by positivity
  have hsq : (2 * u / N) ^ 2 ≤ Real.sin (Real.pi * u / N) ^ 2 := pow_le_pow_left₀ h0 hj 2
  calc 16 / Real.pi ^ 2 * u ^ 2 = 4 * ((N : ℝ) / Real.pi) ^ 2 * (2 * u / N) ^ 2 := by
        field_simp
        ring
    _ ≤ 4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * u / N) ^ 2 := by gcongr

/-- `e(t) ≥ 16 min(t, N − t)²/π²` on `[0, N]`. -/
private theorem ks_chordE_ge (N : ℕ) [NeZero N] {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ N) :
    16 / Real.pi ^ 2 * t ^ 2 ≤ sphere_chordE N t ∨
      16 / Real.pi ^ 2 * (N - t) ^ 2 ≤ sphere_chordE N t := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [ks_chordE_eq_sin]
  by_cases h : t ≤ N / 2
  · exact Or.inl (ks_chordE_ge_aux N ht0 h)
  · right
    have e : Real.sin (Real.pi * t / N) = Real.sin (Real.pi * (N - t) / N) := by
      rw [show Real.pi * (N - t) / N = Real.pi - Real.pi * t / N by field_simp, Real.sin_pi_sub]
    rw [e]
    exact ks_chordE_ge_aux N (by linarith) (by linarith)

private theorem ks_continuous_hmaj (N : ℕ) {s : ℝ} (hs : 0 < s) : Continuous (sphere_hmaj N s) := by
  unfold sphere_hmaj
  refine Continuous.add ?_ ?_
  · exact continuous_const.div (by fun_prop) fun t => by positivity
  · exact continuous_const.div (by fun_prop) fun t => by positivity

private theorem ks_hmaj_nonneg (N : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  positivity

/-- `∫_0^N (s/(s² + κt²) + s/(s² + κ(N − t)²)) dt ≤ π²/4`. -/
private theorem ks_integral_hmaj_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t ≤ Real.pi ^ 2 / 4 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  set F : ℝ → ℝ := fun t => Real.pi / 4 * (Real.arctan (4 * t / (Real.pi * s)) -
    Real.arctan (4 * ((N : ℝ) - t) / (Real.pi * s))) with hF
  have hd : ∀ t, HasDerivAt F (sphere_hmaj N s t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 4 * t / (Real.pi * s)) (4 * 1 / (Real.pi * s)) t :=
      ((hasDerivAt_id t).const_mul 4).div_const _
    have h2 : HasDerivAt (fun t : ℝ => 4 * ((N : ℝ) - t) / (Real.pi * s))
        (4 * (-1) / (Real.pi * s)) t :=
      (((hasDerivAt_id t).const_sub (N : ℝ)).const_mul 4).div_const _
    have := (h1.arctan.sub h2.arctan).const_mul (Real.pi / 4)
    convert this using 1
    unfold sphere_hmaj
    field_simp
    ring
  have hint : IntervalIntegrable (sphere_hmaj N s) volume 0 (N : ℝ) :=
    (ks_continuous_hmaj N hs).intervalIntegrable _ _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hN.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint]
  simp only [hF, sub_self, mul_zero, zero_div, Real.arctan_zero, sub_zero, zero_sub]
  have ha := Real.arctan_lt_pi_div_two (4 * N / (Real.pi * s))
  nlinarith

/-- `s/(s² + e(t)) ≤` the one-dimensional majorant on `[0, N]`. -/
private theorem ks_chord_frac_le (N : ℕ) [NeZero N] {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t)
    (ht : t ≤ N) : s / (s ^ 2 + sphere_chordE N t) ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  have h1 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) := by positivity
  have h2 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) := by positivity
  rcases ks_chordE_ge N ht0 ht with h | h
  · have : s / (s ^ 2 + sphere_chordE N t) ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith
  · have : s / (s ^ 2 + sphere_chordE N t) ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith

/-- `c_s^{−2} = ∫_{[0,N)²} λ_s^{raw} ≤ 64` for every `s > 0`: the torus is two-dimensional. -/
private theorem ks_integral_lamRaw_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    ∫ x in torusBox N, lamRaw N s x 0 ≤ 64 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hmeas := ks_measurableSet_box N
  have hgi : Integrable (fun x : ℝ × ℝ => 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2))
      (volume.restrict (torusBox N)) :=
    ks_integrableOn N (by
      have := ks_continuous_hmaj N hs
      fun_prop)
  have hpt : ∀ x ∈ torusBox N,
      lamRaw N s x 0 ≤ 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) := by
    intro x hx
    obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hx
    rw [ks_lamRaw_eq_kap N hs.ne', ks_chord_sq_zero]
    have e1 := ks_chordE_nonneg N x.1
    have e2 := ks_chordE_nonneg N x.2
    have f1 := ks_chord_frac_le N hs h10 h11.le
    have f2 := ks_chord_frac_le N hs h20 h21.le
    have hk : sphere_kap s (sphere_chordE N x.1 + sphere_chordE N x.2) ≤
        4 * (s / (s ^ 2 + sphere_chordE N x.1) * (s / (s ^ 2 + sphere_chordE N x.2))) := by
      unfold sphere_kap
      rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : (s ^ 2 + sphere_chordE N x.1) * (s ^ 2 + sphere_chordE N x.2) ≤
          (s ^ 2 + (sphere_chordE N x.1 + sphere_chordE N x.2)) ^ 2 := by
        nlinarith [mul_nonneg e1 e2, sq_nonneg s]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * s ^ 2)]
    calc sphere_kap s (sphere_chordE N x.1 + sphere_chordE N x.2)
        ≤ 4 * (s / (s ^ 2 + sphere_chordE N x.1) * (s / (s ^ 2 + sphere_chordE N x.2))) := hk
      _ ≤ 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) := by
        gcongr
        · exact ks_hmaj_nonneg N hs _
  have hle := integral_mono_of_nonneg (ae_of_all _ fun x => ks_lamRaw_nonneg N s x 0) hgi
    (ae_restrict_of_forall_mem hmeas hpt)
  have hprod : ∫ x in torusBox N, 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) =
      4 * ((∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) *
        ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) := by
    rw [integral_const_mul, torusBox, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul]
  have hI := ks_integral_hmaj_le N hs
  have hI0 : 0 ≤ ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t :=
    setIntegral_nonneg measurableSet_Ico fun t _ => ks_hmaj_nonneg N hs t
  have hπ2 : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith
  rw [hprod] at hle
  nlinarith [mul_le_mul hI hI hI0 (by positivity)]

/-! ### The tail of `λ_R` -/

/-- `c_s² ≥ 1/64` for every `s > 0`. -/
private theorem ks_c_sq_ge (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) : 1 / 64 ≤ sphereC N s ^ 2 := by
  have h1 := ks_integral_lamRaw_le N hs
  have h2 := ks_integral_lamRaw N hs 0
  rw [h2] at h1
  have hc : 0 < sphereC N s ^ 2 := by
    have h := sphereLam_pos N hs 0 0
    unfold sphereLam at h
    have h0 : 0 < lamRaw N s 0 0 := by
      unfold lamRaw
      positivity
    exact (mul_pos_iff_of_pos_right h0).mp h
  have := inv_anti₀ (inv_pos.mpr hc) h1
  rw [inv_inv] at this
  rw [one_div]
  exact this

/-- `λ_R ≤ (4096/τ²) λ_{τR}` at chord distance at least `τ R` from the centre. -/
private theorem ks_lam_tail_pt (N : ℕ) [NeZero N] {R τ : ℝ} (hR : 0 < R) (hRN : R ≤ N)
    (hτ : 1 ≤ τ) (x p : ℝ × ℝ) (hx : τ * R ≤ ‖chordVec N x - chordVec N p‖) :
    sphereLam N R x p ≤ 4096 / τ ^ 2 * sphereLam N (τ * R) x p := by
  have hτ0 : 0 < τ := by linarith
  have hS : 0 < τ * R := by positivity
  have hcR := sphere_c_sq_le N hR hRN
  have hcS := ks_c_sq_ge N hS
  set P := ‖chordVec N x - chordVec N p‖ ^ 2 with hP
  have hP2 : (τ * R) ^ 2 ≤ P := by
    rw [hP]
    exact pow_le_pow_left₀ hS.le hx 2
  have hP0 : 0 ≤ P := by positivity
  have hraw : lamRaw N R x p ≤ 4 / τ ^ 2 * lamRaw N (τ * R) x p := by
    rw [ks_lamRaw_eq_kap N hR.ne', ks_lamRaw_eq_kap N hS.ne']
    unfold sphere_kap
    have e : 4 / τ ^ 2 * (4 * (τ * R) ^ 2 / ((τ * R) ^ 2 + P) ^ 2) =
        16 * R ^ 2 / ((τ * R) ^ 2 + P) ^ 2 := by
      field_simp
      norm_num
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (τ * R) ^ 2 + P ≤ 2 * (R ^ 2 + P) := by nlinarith [sq_nonneg R]
    have h2 : ((τ * R) ^ 2 + P) ^ 2 ≤ (2 * (R ^ 2 + P)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * R ^ 2)]
  have hrawS : 0 ≤ lamRaw N (τ * R) x p := ks_lamRaw_nonneg N _ x p
  have hrawR : 0 ≤ lamRaw N R x p := ks_lamRaw_nonneg N _ x p
  unfold sphereLam
  calc sphereC N R ^ 2 * lamRaw N R x p ≤ 16 * lamRaw N R x p :=
        mul_le_mul_of_nonneg_right hcR hrawR
    _ ≤ 16 * (4 / τ ^ 2 * lamRaw N (τ * R) x p) := by gcongr
    _ = 64 / τ ^ 2 * lamRaw N (τ * R) x p := by ring
    _ ≤ 64 / τ ^ 2 * (64 * (sphereC N (τ * R) ^ 2 * lamRaw N (τ * R) x p)) := by
        have : lamRaw N (τ * R) x p ≤ 64 * (sphereC N (τ * R) ^ 2 * lamRaw N (τ * R) x p) := by
          nlinarith [mul_le_mul_of_nonneg_right hcS hrawS]
        gcongr
    _ = 4096 / τ ^ 2 * (sphereC N (τ * R) ^ 2 * lamRaw N (τ * R) x p) := by ring

/-- The mass of `λ_R(· − p)` at chord distance at least `τ R` from `p` is at most `4096/τ²`. -/
private theorem ks_tail (N : ℕ) [NeZero N] {R τ : ℝ} (hR : 0 < R) (hRN : R ≤ N) (hτ : 1 ≤ τ)
    (p : ℝ × ℝ) :
    ∫ x in torusBox N, Set.indicator {x : ℝ × ℝ | τ * R ≤ ‖chordVec N x - chordVec N p‖}
      (fun x => sphereLam N R x p) x ≤ 4096 / τ ^ 2 := by
  have hτ0 : 0 < τ := by linarith
  have hS : 0 < τ * R := by positivity
  calc _ ≤ ∫ x in torusBox N, 4096 / τ ^ 2 * sphereLam N (τ * R) x p := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
          ((ks_integrableOn N (ks_lam_cont' N hS continuous_id continuous_const)).const_mul _)
          (ae_of_all _ fun x => ?_)
        · exact Set.indicator_nonneg (fun z _ => (sphereLam_pos N hR z p).le) x
        · by_cases hx : τ * R ≤ ‖chordVec N x - chordVec N p‖
          · rw [Set.indicator_of_mem (by exact hx)]
            exact ks_lam_tail_pt N hR hRN hτ x p hx
          · rw [Set.indicator_of_notMem (by exact hx)]
            exact mul_nonneg (by positivity) (sphereLam_pos N hS x p).le
    _ = 4096 / τ ^ 2 := by rw [integral_const_mul, sphereLam_integral N hS p, mul_one]

/-! ### The replacement of `G_k` by `G` -/

private theorem ks_chord_shift (N : ℕ) (z x t : ℝ × ℝ) :
    ‖chordVec N (z + t) - chordVec N z‖ = ‖chordVec N (x + t) - chordVec N x‖ := by
  have h1 := ks_chordVec_sub_sq N (z + t) z
  have h2 := ks_chordVec_sub_sq N (x + t) x
  rw [add_sub_cancel_left] at h1 h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

/-- The `y`-integral of `|G_k(y, x) − G(y − j)|` is at most the `λ_{R_k}(· − j)`-average of
twice the translation modulus `min(1, r/L)`. -/
private theorem ks_M_le {N : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L) {m k : ℕ}
    {Gk : ℝ × ℝ → ℝ × ℝ → ℝ} (hGk : KernelShift_Gk N (stageG N L) m k Gk) (j : Site N) (x : ℝ × ℝ) :
    ∫ y in torusBox N, |Gk y x - moveG N (stageG N L) m y j| ≤
      2 * ∫ x' in torusBox N, sphereLam N ((2 : ℝ) ^ k) x' (siteEmb j) *
        min 1 (‖chordVec N x' - chordVec N x‖ / L) := by
  have hR : (0 : ℝ) < 2 ^ k := by positivity
  set lam : ℝ × ℝ → ℝ := fun x' => sphereLam N ((2 : ℝ) ^ k) x' (siteEmb j) with hlam
  have hlamc : Continuous lam := ks_lam_cont' N hR continuous_id continuous_const
  have hlam0 : ∀ x', 0 ≤ lam x' := fun x' => (sphereLam_pos N hR _ _).le
  have hlamI : ∫ x' in torusBox N, lam x' = 1 := sphereLam_integral N hR _
  have hGc : ∀ y, Continuous fun x' => Gk y x' := fun y =>
    hGk.cont.comp (continuous_const.prodMk continuous_id)
  have hGc' : ∀ x', Continuous fun y => Gk y x' := fun x' =>
    hGk.cont.comp (continuous_id.prodMk continuous_const)
  have hy : ∀ y, |Gk y x - moveG N (stageG N L) m y j| ≤
      ∫ x' in torusBox N, lam x' * |Gk y x - Gk y x'| := by
    intro y
    have h1 : Gk y x = ∫ x' in torusBox N, Gk y x * lam x' := by
      rw [integral_const_mul, hlamI, mul_one]
    have i1 : Integrable (fun x' => Gk y x * lam x') (volume.restrict (torusBox N)) :=
      ks_integrableOn N (continuous_const.mul hlamc)
    have i2 : Integrable (fun x' => Gk y x' * lam x') (volume.restrict (torusBox N)) :=
      ks_integrableOn N ((hGc y).mul hlamc)
    have h2 : Gk y x - moveG N (stageG N L) m y j =
        ∫ x' in torusBox N, (Gk y x - Gk y x') * lam x' := by
      have hc : moveG N (stageG N L) m y j = ∫ x' in torusBox N, Gk y x' * lam x' :=
        hGk.center y j
      rw [hc]
      calc Gk y x - ∫ x' in torusBox N, Gk y x' * lam x'
          = (∫ x' in torusBox N, Gk y x * lam x') - ∫ x' in torusBox N, Gk y x' * lam x' := by
            rw [← h1]
        _ = ∫ x' in torusBox N, (Gk y x * lam x' - Gk y x' * lam x') := (integral_sub i1 i2).symm
        _ = _ := integral_congr_ae (ae_of_all _ fun x' => by ring)
    rw [h2]
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun x' => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (hlam0 x'), mul_comm]
  have hFc : Continuous (Function.uncurry fun (y x' : ℝ × ℝ) =>
      lam x' * |Gk y x - Gk y x'|) :=
    (hlamc.comp continuous_snd).mul
      (((hGk.cont.comp (continuous_fst.prodMk continuous_const)).sub hGk.cont).abs)
  have hFi : Continuous fun y : ℝ × ℝ => ∫ x' in torusBox N, lam x' * |Gk y x - Gk y x'| :=
    ks_continuous_param N (f := fun (y x' : ℝ × ℝ) => lam x' * |Gk y x - Gk y x'|) hFc
  have hmin : Continuous fun x' : ℝ × ℝ => min 1 (‖chordVec N x' - chordVec N x‖ / L) :=
    continuous_const.min ((((ks_continuous_chordVec N).sub continuous_const).norm).div_const _)
  have hpt : ∀ x', ∫ y in torusBox N, |Gk y x - Gk y x'| ≤
      2 * min 1 (‖chordVec N x' - chordVec N x‖ / L) := by
    intro x'
    have hsh := hGk.shift x (x' - x) (2 * min 1 (‖chordVec N x' - chordVec N x‖ / L))
      (fun z => by
        have h := ks_lam_l1 N hL (z + (x' - x)) z
        have e1 : ∀ y : ℝ × ℝ, stageG N L (y - z - (x' - x)) = sphereLam N L y (z + (x' - x)) := by
          intro y
          rw [sphereLam_eq_stageG, sub_sub]
        have e2 : ∀ y : ℝ × ℝ, stageG N L (y - z) = sphereLam N L y z := fun y =>
          (sphereLam_eq_stageG N L y z).symm
        simp_rw [e1, e2]
        refine h.trans (le_of_eq ?_)
        rw [ks_chord_shift N z x (x' - x), add_sub_cancel])
    rw [add_sub_cancel] at hsh
    simp_rw [abs_sub_comm (Gk _ x)]
    exact hsh
  calc ∫ y in torusBox N, |Gk y x - moveG N (stageG N L) m y j|
      ≤ ∫ y in torusBox N, ∫ x' in torusBox N, lam x' * |Gk y x - Gk y x'| :=
        integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _) (ks_integrableOn N hFi)
          (ae_of_all _ hy)
    _ = ∫ x' in torusBox N, ∫ y in torusBox N, lam x' * |Gk y x - Gk y x'| := ks_swap N hFc
    _ = ∫ x' in torusBox N, lam x' * ∫ y in torusBox N, |Gk y x - Gk y x'| := by
        refine setIntegral_congr_fun (ks_measurableSet_box N) fun x' _ => ?_
        exact integral_const_mul _ _
    _ ≤ ∫ x' in torusBox N, lam x' * (2 * min 1 (‖chordVec N x' - chordVec N x‖ / L)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x' => mul_nonneg (hlam0 x')
          (integral_nonneg fun y => abs_nonneg _))
          (ks_integrableOn N (hlamc.mul (continuous_const.mul hmin)))
          (ae_of_all _ fun x' => mul_le_mul_of_nonneg_left (hpt x') (hlam0 x'))
    _ = 2 * ∫ x' in torusBox N, lam x' * min 1 (‖chordVec N x' - chordVec N x‖ / L) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x' => ?_)
        ring

/-- The `λ_{R}(· − j)`-average of `min(1, r/L)` is at most `(r_{xj} + τ R)/L + 4096/τ²`. -/
private theorem ks_W_le (N : ℕ) [NeZero N] {R τ L : ℝ} (hR : 0 < R) (hRN : R ≤ N) (hτ : 1 ≤ τ)
    (hL : 0 < L) (j : Site N) (x : ℝ × ℝ) :
    ∫ x' in torusBox N, sphereLam N R x' (siteEmb j) *
        min 1 (‖chordVec N x' - chordVec N x‖ / L) ≤
      (‖chordVec N x - chordVec N (siteEmb j)‖ + τ * R) / L + 4096 / τ ^ 2 := by
  set lam : ℝ × ℝ → ℝ := fun x' => sphereLam N R x' (siteEmb j) with hlam
  have hlamc : Continuous lam := ks_lam_cont' N hR continuous_id continuous_const
  have hlam0 : ∀ x', 0 ≤ lam x' := fun x' => (sphereLam_pos N hR _ _).le
  have hlamI : ∫ x' in torusBox N, lam x' = 1 := sphereLam_integral N hR _
  set A : Set (ℝ × ℝ) := {x' | τ * R ≤ ‖chordVec N x' - chordVec N (siteEmb j)‖} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const
      ((((ks_continuous_chordVec N).sub continuous_const).norm).measurable)
  have hmin : Continuous fun x' : ℝ × ℝ => min 1 (‖chordVec N x' - chordVec N x‖ / L) :=
    continuous_const.min ((((ks_continuous_chordVec N).sub continuous_const).norm).div_const _)
  have hpt : ∀ x', lam x' * min 1 (‖chordVec N x' - chordVec N x‖ / L) ≤
      lam x' * ((‖chordVec N x - chordVec N (siteEmb j)‖ + τ * R) / L) + A.indicator lam x' := by
    intro x'
    by_cases hx' : x' ∈ A
    · rw [Set.indicator_of_mem hx']
      have h1 : lam x' * min 1 (‖chordVec N x' - chordVec N x‖ / L) ≤ lam x' * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (hlam0 x')
      have h2 : 0 ≤ lam x' * ((‖chordVec N x - chordVec N (siteEmb j)‖ + τ * R) / L) := by
        have := norm_nonneg (chordVec N x - chordVec N (siteEmb j))
        have : 0 ≤ τ * R := by positivity
        exact mul_nonneg (hlam0 x') (by positivity)
      linarith
    · rw [Set.indicator_of_notMem hx', add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (hlam0 x')
      have hlt : ‖chordVec N x' - chordVec N (siteEmb j)‖ < τ * R := by
        simpa [hA] using hx'
      have htri : ‖chordVec N x' - chordVec N x‖ ≤
          ‖chordVec N x - chordVec N (siteEmb j)‖ + τ * R := by
        have := norm_sub_le_norm_sub_add_norm_sub (chordVec N x') (chordVec N (siteEmb j))
          (chordVec N x)
        rw [norm_sub_rev (chordVec N (siteEmb j)) (chordVec N x)] at this
        linarith
      calc min 1 (‖chordVec N x' - chordVec N x‖ / L) ≤ ‖chordVec N x' - chordVec N x‖ / L :=
            min_le_right _ _
        _ ≤ _ := div_le_div_of_nonneg_right htri hL.le
  have hIA : Integrable (A.indicator lam) (volume.restrict (torusBox N)) :=
    (ks_integrableOn N hlamc).indicator hAm
  calc ∫ x' in torusBox N, lam x' * min 1 (‖chordVec N x' - chordVec N x‖ / L)
      ≤ ∫ x' in torusBox N, (lam x' * ((‖chordVec N x - chordVec N (siteEmb j)‖ + τ * R) / L) +
          A.indicator lam x') :=
        integral_mono_of_nonneg (ae_of_all _ fun x' => mul_nonneg (hlam0 x') (le_min zero_le_one
          (by positivity)))
          (((ks_integrableOn N hlamc).mul_const _).add hIA) (ae_of_all _ hpt)
    _ = (∫ x' in torusBox N, lam x') * ((‖chordVec N x - chordVec N (siteEmb j)‖ + τ * R) / L) +
          ∫ x' in torusBox N, A.indicator lam x' := by
        rw [integral_add ((ks_integrableOn N hlamc).mul_const _) hIA, integral_mul_const]
    _ ≤ _ := by
        rw [hlamI, one_mul]
        have := ks_tail N hR hRN hτ (siteEmb j)
        linarith

/-- `λ_R(x − i) ≤ 16 λ_R(x − j)` when `2 |X_i − X_j| ≤ |X_x − X_j|`. -/
private theorem ks_lam_ratio (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) (i j : Site N)
    (h : 2 * ‖siteVec N i - siteVec N j‖ ≤ ‖chordVec N x - siteVec N j‖) :
    sphereLam N R x (siteEmb i) ≤ 16 * sphereLam N R x (siteEmb j) := by
  have hlam : ∀ k : Site N, sphereLam N R x (siteEmb k) = sphereC N R ^ 2 *
      (4 * R ^ 2 / (R ^ 2 + ‖chordVec N x - siteVec N k‖ ^ 2) ^ 2) := by
    intro k
    unfold sphereLam
    rw [ks_lamRaw_eq_kap N hR.ne']
    rfl
  rw [hlam i, hlam j]
  have htri : ‖chordVec N x - siteVec N j‖ ≤ ‖chordVec N x - siteVec N i‖ +
      ‖siteVec N i - siteVec N j‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (chordVec N x) (siteVec N i) (siteVec N j)
    linarith
  have h1 : ‖chordVec N x - siteVec N j‖ ≤ 2 * ‖chordVec N x - siteVec N i‖ := by
    have := norm_nonneg (siteVec N i - siteVec N j)
    linarith
  have h2 : ‖chordVec N x - siteVec N j‖ ^ 2 ≤ 4 * ‖chordVec N x - siteVec N i‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
  set Pi := ‖chordVec N x - siteVec N i‖ ^ 2
  set Pj := ‖chordVec N x - siteVec N j‖ ^ 2
  have hPi : 0 ≤ Pi := by positivity
  have hPj : 0 ≤ Pj := by positivity
  have hc : 0 ≤ sphereC N R ^ 2 := sq_nonneg _
  have h3 : R ^ 2 + Pj ≤ 4 * (R ^ 2 + Pi) := by nlinarith [sq_nonneg R]
  have h4 : (R ^ 2 + Pj) ^ 2 ≤ 16 * (R ^ 2 + Pi) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    nlinarith
  have e : sphereC N R ^ 2 * (4 * R ^ 2 / (R ^ 2 + Pi) ^ 2) ≤
      16 * (sphereC N R ^ 2 * (4 * R ^ 2 / (R ^ 2 + Pj) ^ 2)) := by
    have : 4 * R ^ 2 / (R ^ 2 + Pi) ^ 2 ≤ 16 * (4 * R ^ 2 / (R ^ 2 + Pj) ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * R ^ 2)]
    calc sphereC N R ^ 2 * (4 * R ^ 2 / (R ^ 2 + Pi) ^ 2)
        ≤ sphereC N R ^ 2 * (16 * (4 * R ^ 2 / (R ^ 2 + Pj) ^ 2)) :=
          mul_le_mul_of_nonneg_left this hc
      _ = _ := by ring
  exact e

/-- (45.16) [eq:FL7] for `k ≤ m`, `g = λ_L`, `L = 𝓑^{G₀} R_m`, `G₀ ≥ 131`. -/
theorem kernel_shift_replace : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m k : ℕ) (Bs G₀ : ℝ),
    k ≤ m → 2 ≤ Bs → 131 ≤ G₀ → Bs ^ G₀ * 2 ^ m ≤ N → ∀ i j : Site N,
    ∫ y in torusBox N, ∫ x in torusBox N,
      |moveGk N (stageG N (Bs ^ G₀ * 2 ^ m)) m k y x - moveG N (stageG N (Bs ^ G₀ * 2 ^ m)) m y j| *
        ‖sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j‖ ^ 2 ≤
      C * Bs ^ (-31 : ℝ) * ‖siteVec N i - siteVec N j‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hid⟩ := sphere_identities
  obtain ⟨C₁, hC₁, hpair⟩ := sphere_pair
  refine ⟨2 * C₁ + 40964, by positivity, fun N _ m k Bs G₀ hkm hB hG hL i j => ?_⟩
  have hBpos : 0 < Bs := by linarith
  have hB1 : 1 ≤ Bs := by linarith
  have hBG : Bs ^ (131 : ℝ) ≤ Bs ^ G₀ := Real.rpow_le_rpow_of_exponent_le hB1 hG
  have hB131 : Bs ^ (131 : ℝ) = Bs ^ 131 := by simp
  have hBG1 : 1 ≤ Bs ^ G₀ := Real.one_le_rpow hB1 (by linarith)
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h2km : (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hkm
  have hLpos : 0 < Bs ^ G₀ * 2 ^ m := by positivity
  have hRN : (2 : ℝ) ^ k ≤ N := by
    refine le_trans ?_ hL
    calc (2 : ℝ) ^ k ≤ 2 ^ m := h2km
      _ = 1 * 2 ^ m := (one_mul _).symm
      _ ≤ Bs ^ G₀ * 2 ^ m := by gcongr
  have hRL : (2 : ℝ) ^ k * Bs ^ 131 ≤ Bs ^ G₀ * 2 ^ m := by
    rw [← hB131]
    calc (2 : ℝ) ^ k * Bs ^ (131 : ℝ) ≤ 2 ^ m * Bs ^ G₀ := by gcongr
      _ = _ := by ring
  set L := Bs ^ G₀ * 2 ^ m with hLdef
  set R : ℝ := (2 : ℝ) ^ k with hRdef
  have hR : 0 < R := by positivity
  have hg := ks_G_stage N hLpos
  have hGk := ks_gk hg m k hkm
  set r := ‖siteVec N i - siteVec N j‖ with hrdef
  have hr0 : 0 ≤ r := norm_nonneg _
  have hE : Bs ^ (-31 : ℝ) = (Bs ^ 31)⁻¹ := by
    rw [Real.rpow_neg hBpos.le]
    have := Real.rpow_natCast Bs 31
    simp only [Nat.cast_ofNat] at this
    rw [this]
  rw [hE]
  set E : ℝ := (Bs ^ 31)⁻¹ with hEdef
  have hE0 : 0 < E := by positivity
  -- the functions of `x`
  set lam : ℝ × ℝ → ℝ := fun x => sphereLam N R x (siteEmb j) with hlam
  have hlamc : Continuous lam := ks_lam_cont' N hR continuous_id continuous_const
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => (sphereLam_pos N hR _ _).le
  have hlamI : ∫ x in torusBox N, lam x = 1 := sphereLam_integral N hR _
  set Δ : ℝ × ℝ → ℝ := fun x => ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 with hΔ
  have hΔc : Continuous Δ := (((ks_test_cont N R i).sub (ks_test_cont N R j)).norm).pow 2
  have hΔ0 : ∀ x, 0 ≤ Δ x := fun x => sq_nonneg _
  have hΔint : ∫ x in torusBox N, Δ x ≤ min (r ^ 2) (C₁ * R ^ 2 * (1 + Real.posLog (r / R))) :=
    (hpair N R h2k hRN i j).1
  -- the `y`-integral
  have hGjc : Continuous fun y => moveG N (stageG N L) m y j := by
    have h : (fun y => moveG N (stageG N L) m y j) = fun y => ∫ x in torusBox N,
        moveGk N (stageG N L) m k y x * lam x := funext fun y => hGk.center y j
    rw [h]
    refine ks_continuous_param N (f := fun (y x : ℝ × ℝ) =>
      moveGk N (stageG N L) m k y x * lam x) ?_
    exact hGk.cont.mul (hlamc.comp continuous_snd)
  have hFc : Continuous (Function.uncurry fun (y x : ℝ × ℝ) =>
      |moveGk N (stageG N L) m k y x - moveG N (stageG N L) m y j| * Δ x) :=
    (((hGk.cont).sub (hGjc.comp continuous_fst)).abs).mul (hΔc.comp continuous_snd)
  rw [ks_swap N hFc]
  simp_rw [integral_mul_const]
  set M : ℝ × ℝ → ℝ := fun x => ∫ y in torusBox N,
    |moveGk N (stageG N L) m k y x - moveG N (stageG N L) m y j| with hM
  have hM0 : ∀ x, 0 ≤ M x := fun x => integral_nonneg fun y => abs_nonneg _
  set W : ℝ × ℝ → ℝ := fun x => ∫ x' in torusBox N, lam x' *
    min 1 (‖chordVec N x' - chordVec N x‖ / L) with hW
  have hMW : ∀ x, M x ≤ 2 * W x := fun x => ks_M_le hLpos hGk j x
  have hW1 : ∀ x, W x ≤ 1 := by
    intro x
    have hmin : Continuous fun x' : ℝ × ℝ => min 1 (‖chordVec N x' - chordVec N x‖ / L) :=
      continuous_const.min ((((ks_continuous_chordVec N).sub continuous_const).norm).div_const _)
    calc W x ≤ ∫ x' in torusBox N, lam x' :=
          integral_mono_of_nonneg (ae_of_all _ fun x' => mul_nonneg (hlam0 x')
            (le_min zero_le_one (by positivity)))
            (ks_integrableOn N hlamc) (ae_of_all _ fun x' => by
              calc lam x' * min 1 (‖chordVec N x' - chordVec N x‖ / L) ≤ lam x' * 1 :=
                    mul_le_mul_of_nonneg_left (min_le_left _ _) (hlam0 x')
                _ = lam x' := mul_one _)
      _ = 1 := hlamI
  have hM2 : ∀ x, M x ≤ 2 := fun x => (hMW x).trans (by linarith [hW1 x])
  have hΔint0 : ∫ x in torusBox N, Δ x ≤ r ^ 2 := hΔint.trans (min_le_left _ _)
  by_cases hfar : Bs ^ 50 * R < r
  · -- far pairs: the multiplier is at most 2
    have hu : 1 ≤ r / R := by
      rw [le_div_iff₀ hR]
      have : (1 : ℝ) ≤ Bs ^ 50 := one_le_pow₀ hB1
      nlinarith
    have hlogu : Real.posLog (r / R) = Real.log (r / R) :=
      Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hu)
    have hlog : 1 + Real.log (r / R) ≤ r / R := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < r / R)
      linarith
    have hB31 : Bs ^ 31 ≤ r / R := by
      have h50 : Bs ^ 31 ≤ Bs ^ 50 := pow_le_pow_right₀ hB1 (by norm_num)
      have : Bs ^ 50 < r / R := by rw [lt_div_iff₀ hR]; exact hfar
      linarith
    have hkey : (1 + Real.log (r / R)) ≤ E * (r / R) ^ 2 := by
      have h0 : 0 < Bs ^ 31 := by positivity
      have : (1 + Real.log (r / R)) * Bs ^ 31 ≤ (r / R) ^ 2 := by
        calc (1 + Real.log (r / R)) * Bs ^ 31 ≤ (r / R) * (r / R) :=
              mul_le_mul hlog hB31 h0.le (by linarith)
          _ = (r / R) ^ 2 := by ring
      rw [hEdef, ← div_eq_inv_mul, le_div_iff₀ h0]
      exact this
    calc ∫ x in torusBox N, M x * Δ x ≤ ∫ x in torusBox N, 2 * Δ x :=
          integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hM0 x) (hΔ0 x))
            ((ks_integrableOn N hΔc).const_mul _)
            (ae_of_all _ fun x => mul_le_mul_of_nonneg_right (hM2 x) (hΔ0 x))
      _ = 2 * ∫ x in torusBox N, Δ x := integral_const_mul _ _
      _ ≤ 2 * (C₁ * R ^ 2 * (1 + Real.posLog (r / R))) :=
          mul_le_mul_of_nonneg_left (hΔint.trans (min_le_right _ _)) (by norm_num)
      _ = 2 * C₁ * (R ^ 2 * (1 + Real.log (r / R))) := by rw [hlogu]; ring
      _ ≤ 2 * C₁ * (R ^ 2 * (E * (r / R) ^ 2)) := by gcongr
      _ = 2 * C₁ * E * r ^ 2 := by
          field_simp
      _ ≤ (2 * C₁ + 40964) * E * r ^ 2 := by
          have : 0 ≤ E * r ^ 2 := by positivity
          nlinarith
  · -- near pairs
    have hnear : r ≤ Bs ^ 50 * R := not_lt.mp hfar
    set T : ℝ := Bs ^ 100 * R with hT
    have hB50 : 2 ≤ Bs ^ 50 := by
      calc (2 : ℝ) ≤ Bs := hB
        _ = Bs ^ 1 := (pow_one _).symm
        _ ≤ Bs ^ 50 := pow_le_pow_right₀ hB1 (by norm_num)
    have hB16 : (1 : ℝ) ≤ Bs ^ 16 := one_le_pow₀ hB1
    have hB16' : Bs ^ 16 ≤ Bs ^ 100 := pow_le_pow_right₀ hB1 (by norm_num)
    set A : Set (ℝ × ℝ) := {x | T ≤ ‖chordVec N x - chordVec N (siteEmb j)‖} with hA
    have hAm : MeasurableSet A :=
      measurableSet_le measurable_const
        ((((ks_continuous_chordVec N).sub continuous_const).norm).measurable)
    -- the pointwise bound
    have hpt : ∀ x : ℝ × ℝ, M x * Δ x ≤ 8196 * E * Δ x + 8 * r ^ 2 * A.indicator lam x := by
      intro x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        have hxT : T ≤ ‖chordVec N x - chordVec N (siteEmb j)‖ := hx
        have hrho : 2 * ‖siteVec N i - siteVec N j‖ ≤ ‖chordVec N x - siteVec N j‖ := by
          have h1 : Bs ^ 50 * r ≤ T := by
            rw [hT]
            calc Bs ^ 50 * r ≤ Bs ^ 50 * (Bs ^ 50 * R) :=
                  mul_le_mul_of_nonneg_left hnear (by positivity)
              _ = Bs ^ 100 * R := by ring
          have : 2 * r ≤ Bs ^ 50 * r := mul_le_mul_of_nonneg_right hB50 hr0
          change 2 * r ≤ ‖chordVec N x - chordVec N (siteEmb j)‖
          linarith
        have hl := ks_lam_ratio N hR x i j hrho
        have hΔle : Δ x ≤ 4 * r ^ 2 * lam x := by
          have h1 := (hid N R h2k hRN x i j).1
          have h2 : Real.sqrt (sphereLam N R x (siteEmb i) * sphereLam N R x (siteEmb j)) ≤
              4 * lam x := by
            rw [Real.sqrt_le_iff]
            refine ⟨by have := hlam0 x; positivity, ?_⟩
            have h0 : 0 ≤ sphereLam N R x (siteEmb j) := hlam0 x
            calc sphereLam N R x (siteEmb i) * sphereLam N R x (siteEmb j)
                ≤ (16 * sphereLam N R x (siteEmb j)) * sphereLam N R x (siteEmb j) :=
                  mul_le_mul_of_nonneg_right hl h0
              _ = (4 * lam x) ^ 2 := by simp only [hlam]; ring
          calc Δ x = r ^ 2 * Real.sqrt (sphereLam N R x (siteEmb i) * sphereLam N R x (siteEmb j)) :=
                h1
            _ ≤ r ^ 2 * (4 * lam x) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
            _ = 4 * r ^ 2 * lam x := by ring
        have hΔ0x := hΔ0 x
        have h1 : M x * Δ x ≤ 2 * (4 * r ^ 2 * lam x) :=
          mul_le_mul (hM2 x) hΔle hΔ0x (by norm_num)
        have h2 : 0 ≤ 8196 * E * Δ x := by positivity
        linarith
      · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
        have hxT : ‖chordVec N x - chordVec N (siteEmb j)‖ < T := by simpa [hA] using hx
        have hWb := ks_W_le N hR hRN (τ := Bs ^ 16) hB16 hLpos j x
        have h1 : (‖chordVec N x - chordVec N (siteEmb j)‖ + Bs ^ 16 * R) / L ≤ 2 * E := by
          rw [div_le_iff₀ hLpos]
          have e1 : ‖chordVec N x - chordVec N (siteEmb j)‖ + Bs ^ 16 * R ≤ 2 * (Bs ^ 100 * R) := by
            have : Bs ^ 16 * R ≤ Bs ^ 100 * R := mul_le_mul_of_nonneg_right hB16' hR.le
            linarith
          have e2 : Bs ^ 100 * R ≤ E * L := by
            have : E * (R * Bs ^ 131) = Bs ^ 100 * R := by
              rw [hEdef]
              have : Bs ^ 131 = Bs ^ 31 * Bs ^ 100 := by rw [← pow_add]
              rw [this]
              field_simp
            calc Bs ^ 100 * R = E * (R * Bs ^ 131) := this.symm
              _ ≤ E * L := mul_le_mul_of_nonneg_left hRL hE0.le
          nlinarith
        have h2 : 4096 / (Bs ^ 16) ^ 2 ≤ 4096 * E := by
          rw [← pow_mul, hEdef, ← div_eq_mul_inv]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact pow_le_pow_right₀ hB1 (by norm_num)
        have hWx : W x ≤ 4098 * E := by
          have := hWb
          linarith
        have hMx : M x ≤ 8196 * E := by
          have := hMW x
          linarith
        exact mul_le_mul_of_nonneg_right hMx (hΔ0 x)
    have hIA : Integrable (A.indicator lam) (volume.restrict (torusBox N)) :=
      (ks_integrableOn N hlamc).indicator hAm
    have htail : ∫ x in torusBox N, A.indicator lam x ≤ 4096 * E := by
      have h := ks_tail N hR hRN (τ := Bs ^ 100) (one_le_pow₀ hB1) (siteEmb j)
      refine h.trans ?_
      rw [← pow_mul, hEdef, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact pow_le_pow_right₀ hB1 (by norm_num)
    calc ∫ x in torusBox N, M x * Δ x
        ≤ ∫ x in torusBox N, (8196 * E * Δ x + 8 * r ^ 2 * A.indicator lam x) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hM0 x) (hΔ0 x))
            (((ks_integrableOn N hΔc).const_mul _).add (hIA.const_mul _)) (ae_of_all _ hpt)
      _ = 8196 * E * (∫ x in torusBox N, Δ x) + 8 * r ^ 2 * ∫ x in torusBox N, A.indicator lam x := by
          rw [integral_add ((ks_integrableOn N hΔc).const_mul _) (hIA.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 8196 * E * r ^ 2 + 8 * r ^ 2 * (4096 * E) := by
          gcongr
      _ ≤ (2 * C₁ + 40964) * E * r ^ 2 := by
          have h3 : 0 ≤ E * r ^ 2 := by positivity
          nlinarith [mul_nonneg hC₁.le h3]

end Anderson2D.Variation
