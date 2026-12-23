module

public import Anderson2D.Profiles.Retained
public import Anderson2D.Profiles.LocalAperture
public import Anderson2D.Profiles.SphereEnds

/-!
# Rows and kernels of the local aperture, §43.1.2

The low-row bound (43.3) at any threshold and its integrated form, the convolution identities
and unit masses of the kernels `P_l` and `𝒦 = K_{n,k}`, the smoothing `𝒦 ≤ C 𝒦 ∗ g`, the signed
comparison (43.4), the deterministic part of (43.6), and the omitted low rows of §43.1.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Chord coordinates and the fundamental domain -/

private theorem ar_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

/-- `‖X_x − X_y‖² = ‖X_{x−y} − X_0‖²`. -/
private theorem ar_chordVec_sub_sq (N : ℕ) (x y : ℝ × ℝ) :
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
  have e1 := ar_chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := ar_chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

/-- The chord distance is invariant under a common translation. -/
private theorem ar_chord_trans (N : ℕ) (a b t : ℝ × ℝ) :
    ‖chordVec N (a + t) - chordVec N (b + t)‖ ^ 2 = ‖chordVec N a - chordVec N b‖ ^ 2 := by
  rw [ar_chordVec_sub_sq N (a + t), ar_chordVec_sub_sq N a b, add_sub_add_right_eq_sub]

private theorem ar_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem ar_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem ar_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem ar_measurableSet_box (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem ar_integrableOn (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

/-- The integral of a `T`-periodic function over `[0, T)` is translation invariant. -/
private theorem ar_ico_shift {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (t - c) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hg.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

/-- The integral of a `T`-periodic function over `[0, T)` is reflection invariant. -/
private theorem ar_ico_reflect {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (c - t) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_left]
  have h := hg.intervalIntegral_add_eq (c - T) 0
  rw [zero_add] at h
  rw [show c - 0 = c - T + T by ring]
  exact h

/-- The integral over `[0, N)²` of a continuous function, `N`-periodic in each coordinate, is
translation invariant. -/
private theorem ar_box_shift (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h1 : ∀ a b, f (a + N, b) = f (a, b)) (h2 : ∀ a b, f (a, b + N) = f (a, b))
    (y : ℝ × ℝ) : ∫ x in torusBox N, f (x - y) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (x - y)) (torusBox N) :=
    ar_integrableOn N (by fun_prop)
  have i2 := ar_integrableOn N hf
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a - y.1, b) := by
        congr 1
        funext a
        exact ar_ico_shift hN (fun b => f (a - y.1, b)) (fun b => h2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) :=
        ar_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b))
          (fun a => by simp only [h1]) y.1

/-- The integral over `[0, N)²` of a continuous function, `N`-periodic in each coordinate, is
invariant under the reflection `x ↦ c − x`. -/
private theorem ar_box_reflect (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h1 : ∀ a b, f (a + N, b) = f (a, b)) (h2 : ∀ a b, f (a, b + N) = f (a, b))
    (c : ℝ × ℝ) : ∫ x in torusBox N, f (c - x) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (c - x)) (torusBox N) :=
    ar_integrableOn N (by fun_prop)
  have i2 := ar_integrableOn N hf
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (c - (a, b))
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (c.1 - a, b) := by
        congr 1
        funext a
        exact ar_ico_reflect hN (fun b => f (c.1 - a, b)) (fun b => h2 _ b) c.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) :=
        ar_ico_reflect hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b))
          (fun a => by simp only [h1]) c.1

private theorem ar_box_ae (N : ℕ) :
    torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
  rw [torusBox, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

/-- A parametric integral over `[0, N)²` of a jointly continuous integrand is continuous. -/
private theorem ar_continuous_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (N : ℕ) {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set (ar_box_ae N)
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_Icc)

/-- Fubini on `[0, N)² × [0, N)²` for a jointly continuous integrand. -/
private theorem ar_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : IsCompact ((Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) ×ˢ
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  exact (hF.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))

/-- `∫_y (∫_w ψ(w) K(w, y)) u(y) = ∫_w ψ(w) ∫_y K(w, y) u(y)`. -/
private theorem ar_fubini (N : ℕ) {ψ u : ℝ × ℝ → ℝ} {K : ℝ × ℝ → ℝ × ℝ → ℝ}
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
  exact (ar_swap N (F := fun w y => ψ w * (K w y * u y))
    ((hψ.comp continuous_fst).mul (hK.mul (hu.comp continuous_snd)))).symm

/-! ### The densities `λ_R` -/

private theorem ar_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have hc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 :=
    ((((ar_continuous_chordVec N).comp continuous_fst).sub
      ((ar_continuous_chordVec N).comp continuous_snd)).norm).pow 2
  have hden : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 :=
    continuous_const.mul ((continuous_const.add (hc.div_const _)).pow 2)
  have hne : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 ≠ 0 := fun p => by
    positivity
  exact continuous_const.mul (continuous_const.div hden hne)

private theorem ar_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (ar_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem ar_lam_left (N : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ × ℝ) :
    Continuous fun y => sphereLam N s x y :=
  ar_lam_cont' N hs continuous_const continuous_id

private theorem ar_lam_right (N : ℕ) {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) :
    Continuous fun y => sphereLam N s y z :=
  ar_lam_cont' N hs continuous_id continuous_const

/-- `λ_s(x, y)` depends only on the chord distance `‖X_x − X_y‖`. -/
private theorem ar_lam_congr (N : ℕ) (s : ℝ) {x y x' y' : ℝ × ℝ}
    (h : ‖chordVec N x - chordVec N y‖ ^ 2 = ‖chordVec N x' - chordVec N y'‖ ^ 2) :
    sphereLam N s x y = sphereLam N s x' y' := by
  simp only [sphereLam, lamRaw, h]

/-- `λ_s(x, y) = λ_s(y, x)`. -/
private theorem ar_lam_symm (N : ℕ) (s : ℝ) (x y : ℝ × ℝ) :
    sphereLam N s x y = sphereLam N s y x :=
  ar_lam_congr N s (by rw [norm_sub_rev])

/-- `λ_s(x + t, y + t) = λ_s(x, y)`. -/
private theorem ar_lam_trans (N : ℕ) (s : ℝ) (x y t : ℝ × ℝ) :
    sphereLam N s (x + t) (y + t) = sphereLam N s x y :=
  ar_lam_congr N s (ar_chord_trans N x y t)

private theorem ar_lam_per1 (N : ℕ) [NeZero N] (s : ℝ) (a b : ℝ) (y : ℝ × ℝ) :
    sphereLam N s (a + N, b) y = sphereLam N s (a, b) y := by
  simp only [sphereLam, lamRaw, ar_chordVec_add_fst]

private theorem ar_lam_per2 (N : ℕ) [NeZero N] (s : ℝ) (a b : ℝ) (y : ℝ × ℝ) :
    sphereLam N s (a, b + N) y = sphereLam N s (a, b) y := by
  simp only [sphereLam, lamRaw, ar_chordVec_add_snd]

private theorem ar_lam_per1' (N : ℕ) [NeZero N] (s : ℝ) (a b : ℝ) (y : ℝ × ℝ) :
    sphereLam N s y (a + N, b) = sphereLam N s y (a, b) := by
  simp only [sphereLam, lamRaw, ar_chordVec_add_fst]

private theorem ar_lam_per2' (N : ℕ) [NeZero N] (s : ℝ) (a b : ℝ) (y : ℝ × ℝ) :
    sphereLam N s y (a, b + N) = sphereLam N s y (a, b) := by
  simp only [sphereLam, lamRaw, ar_chordVec_add_snd]

/-- `∫_y λ_s(x, y) dy = 1`. -/
private theorem ar_lam_mass_right (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N s x y = 1 := by
  simp_rw [ar_lam_symm N s x]
  exact sphereLam_integral N hs x

/-- `λ_a ∗ λ_b = λ_b ∗ λ_a` as two-point densities. -/
private theorem ar_kernel_comm (N : ℕ) [NeZero N] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x z : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N a x y * sphereLam N b y z =
      ∫ y in torusBox N, sphereLam N b x y * sphereLam N a y z := by
  have hf : Continuous fun y => sphereLam N a x y * sphereLam N b y z :=
    (ar_lam_left N ha x).mul (ar_lam_right N hb z)
  have hr := ar_box_reflect N hf
    (fun c d => by simp only [ar_lam_per1, ar_lam_per1'])
    (fun c d => by simp only [ar_lam_per2, ar_lam_per2'])
    (x + z)
  rw [← hr]
  refine setIntegral_congr_fun (ar_measurableSet_box N) fun y _ => ?_
  rw [mul_comm]
  congr 1
  · apply ar_lam_congr
    rw [ar_chordVec_sub_sq N (x + z - y) z, ar_chordVec_sub_sq N x y]
    congr 4
    abel
  · apply ar_lam_congr
    rw [ar_chordVec_sub_sq N x (x + z - y), ar_chordVec_sub_sq N y z]
    congr 4
    abel

/-! ### The kernels `P_l` -/

private theorem ar_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact ar_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine ar_continuous_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      ar_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem ar_kerP_left (N n : ℕ) (x : ℝ × ℝ) : Continuous fun y => kerP N n x y :=
  (ar_kerP_cont N n).comp (continuous_const.prodMk continuous_id)

private theorem ar_kerP_right (N n : ℕ) (z : ℝ × ℝ) : Continuous fun y => kerP N n y z :=
  (ar_kerP_cont N n).comp (continuous_id.prodMk continuous_const)

private theorem ar_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) : 0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (ar_measurableSet_box N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

private theorem ar_kerP_mass (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    have hs : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    rw [ar_swap N (F := fun x y => sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
      ((ar_lam_cont N hs).mul ((ar_kerP_cont N n).comp (continuous_snd.prodMk continuous_const)))]
    have : ∀ y, ∫ x in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z =
        kerP N n y z := by
      intro y
      rw [integral_mul_const, sphereLam_integral N hs y, one_mul]
    simp_rw [this]
    exact ih

private theorem ar_kerP_mass_right (N : ℕ) [NeZero N] (n : ℕ) (x : ℝ × ℝ) :
    ∫ z in torusBox N, kerP N n x z = 1 := by
  induction n generalizing x with
  | zero => exact ar_lam_mass_right N one_pos x
  | succ n ih =>
    change ∫ z in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    have hs : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    rw [ar_swap N (F := fun z y => sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
      (((ar_lam_left N hs x).comp continuous_snd).mul
        ((ar_kerP_cont N n).comp (continuous_snd.prodMk continuous_fst)))]
    simp_rw [integral_const_mul, ih, mul_one]
    exact ar_lam_mass_right N hs x

/-- `∫_y P_k(x, y) λ_s(y, z) = ∫_y λ_s(x, y) P_k(y, z)`. -/
private theorem ar_kerP_comm (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (k : ℕ) (x z : ℝ × ℝ) :
    ∫ y in torusBox N, kerP N k x y * sphereLam N s y z =
      ∫ y in torusBox N, sphereLam N s x y * kerP N k y z := by
  induction k generalizing x z with
  | zero =>
    have := ar_kernel_comm N (one_pos : (0 : ℝ) < 1) hs x z
    simpa only [kerP] using this
  | succ k ih =>
    have ha : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hPc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N k p.1 p.2 := ar_kerP_cont N k
    have hu1 : Continuous fun y => sphereLam N s y z := ar_lam_right N hs z
    have hu2 : Continuous fun y => kerP N k y z := ar_kerP_right N k z
    change ∫ y in torusBox N, (∫ w in torusBox N, sphereLam N (2 ^ (k + 1)) x w * kerP N k w y) *
        sphereLam N s y z =
      ∫ w in torusBox N, sphereLam N s x w *
        ∫ y in torusBox N, sphereLam N (2 ^ (k + 1)) w y * kerP N k y z
    generalize (2 : ℝ) ^ (k + 1) = a at ha ⊢
    rw [ar_fubini N (ar_lam_left N ha x) hu1 hPc]
    simp_rw [ih]
    have h1 := ar_fubini N (ψ := fun w => sphereLam N a x w) (u := fun y => kerP N k y z)
      (K := fun w y => sphereLam N s w y) (ar_lam_left N ha x) hu2 (ar_lam_cont N hs)
    have h2 := ar_fubini N (ψ := fun w => sphereLam N s x w) (u := fun y => kerP N k y z)
      (K := fun w y => sphereLam N a w y) (ar_lam_left N hs x) hu2 (ar_lam_cont N ha)
    rw [← h1]
    simp_rw [ar_kernel_comm N ha hs x]
    exact h2

/-! ### Convolution with `P_{l−1}` -/

private theorem ar_convPrev_cont (N : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    Continuous (convPrev N n u) := by
  cases n with
  | zero => exact hu
  | succ k =>
    exact ar_continuous_param N (f := fun x y => kerP N k x y * u y)
      ((ar_kerP_cont N k).mul (hu.comp continuous_snd))

private theorem ar_convPrev_mass (N : ℕ) [NeZero N] {u : ℝ × ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    ∫ x in torusBox N, convPrev N n u x = ∫ y in torusBox N, u y := by
  cases n with
  | zero => rfl
  | succ k =>
    change ∫ x in torusBox N, ∫ y in torusBox N, kerP N k x y * u y = _
    rw [ar_swap N (F := fun x y => kerP N k x y * u y)
      ((ar_kerP_cont N k).mul (hu.comp continuous_snd))]
    simp_rw [integral_mul_const, ar_kerP_mass N k, one_mul]

private theorem ar_convPrev_mono (N : ℕ) [NeZero N] {u v : ℝ × ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (h : ∀ y, u y ≤ v y) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n u x ≤ convPrev N n v x := by
  cases n with
  | zero => exact h x
  | succ k =>
    have hl := ar_kerP_left N k x
    exact setIntegral_mono (ar_integrableOn N (hl.mul hu)) (ar_integrableOn N (hl.mul hv))
      fun y => mul_le_mul_of_nonneg_left (h y) (ar_kerP_nonneg N k x y)

/-- `P_{n−1} ∗ (a u + b v) = a P_{n−1} ∗ u + b P_{n−1} ∗ v`. -/
private theorem ar_convPrev_lin (N : ℕ) {u v : ℝ × ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (a b : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n (fun y => a * u y + b * v y) x = a * convPrev N n u x + b * convPrev N n v x := by
  cases n with
  | zero => rfl
  | succ k =>
    have hl := ar_kerP_left N k x
    change ∫ y in torusBox N, kerP N k x y * (a * u y + b * v y) =
      a * (∫ y in torusBox N, kerP N k x y * u y) + b * ∫ y in torusBox N, kerP N k x y * v y
    have i1 : Integrable (fun y => a * (kerP N k x y * u y)) (volume.restrict (torusBox N)) :=
      (ar_integrableOn N (hl.mul hu)).const_mul a
    have i2 : Integrable (fun y => b * (kerP N k x y * v y)) (volume.restrict (torusBox N)) :=
      (ar_integrableOn N (hl.mul hv)).const_mul b
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    congr 1
    funext y
    ring

private theorem ar_convPrev_add (N : ℕ) {u v : ℝ × ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n (fun y => u y + v y) x = convPrev N n u x + convPrev N n v x := by
  have h := ar_convPrev_lin N hu hv 1 1 n x
  simp only [one_mul] at h
  exact h

/-- `P_{n−1} ∗ (Σ_i λ_{2^n}(·, i) a_i) = Σ_i P_n(·, i) a_i`. -/
private theorem ar_convPrev_lamsum (N : ℕ) [NeZero N] (n : ℕ) (d : Site N → ℝ) (x : ℝ × ℝ) :
    convPrev N n (fun y => ∑ i, sphereLam N (2 ^ n) y (siteEmb i) * d i) x =
      ∑ i, kerP N n x (siteEmb i) * d i := by
  cases n with
  | zero => simp [convPrev, kerP]
  | succ k =>
    have ha : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hl := ar_kerP_left N k x
    change ∫ y in torusBox N, kerP N k x y *
        ∑ i, sphereLam N (2 ^ (k + 1)) y (siteEmb i) * d i = _
    simp_rw [Finset.mul_sum]
    have hint : ∀ i : Site N, Integrable
        (fun y => kerP N k x y * (sphereLam N (2 ^ (k + 1)) y (siteEmb i) * d i))
        (volume.restrict (torusBox N)) := fun i =>
      ar_integrableOn N (hl.mul ((ar_lam_right N ha _).mul continuous_const))
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∫ y in torusBox N, kerP N k x y * (sphereLam N (2 ^ (k + 1)) y (siteEmb i) * d i)
        = (∫ y in torusBox N, kerP N k x y * sphereLam N (2 ^ (k + 1)) y (siteEmb i)) * d i := by
          simp_rw [← mul_assoc]
          rw [integral_mul_const]
      _ = (∫ y in torusBox N, sphereLam N (2 ^ (k + 1)) x y * kerP N k y (siteEmb i)) * d i := by
          rw [ar_kerP_comm N ha k x (siteEmb i)]
      _ = kerP N (k + 1) x (siteEmb i) * d i := rfl

/-! ### The kernels `K_{m+d,m}` -/

private theorem ar_kerK_cont (N m : ℕ) :
    ∀ d, Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerK N m d p.1 p.2
  | 0 => continuous_const
  | 1 => ar_lam_cont N (by positivity)
  | d + 2 => by
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (m + d + 2)) p.1 y * kerK N m (d + 1) y p.2
    refine ar_continuous_param N (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y =>
      sphereLam N (2 ^ (m + d + 2)) p.1 y * kerK N m (d + 1) y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (m + d + 2)) q.1.1 q.2 :=
      ar_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerK N m (d + 1) q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := (ar_kerK_cont N m (d + 1)).comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem ar_kerK_left (N m d : ℕ) (x : ℝ × ℝ) : Continuous fun y => kerK N m d x y :=
  (ar_kerK_cont N m d).comp (continuous_const.prodMk continuous_id)

private theorem ar_kerK_right (N m d : ℕ) (z : ℝ × ℝ) : Continuous fun y => kerK N m d y z :=
  (ar_kerK_cont N m d).comp (continuous_id.prodMk continuous_const)

/-- `K_{m+d+1,m}(x, z) = ∫_y λ_{2^{m+d+1}}(x, y) K_{m+d,m}(y, z)` for `d ≥ 1`. -/
private theorem ar_kerK_succ (N m d : ℕ) (x z : ℝ × ℝ) :
    kerK N m (d + 2) x z =
      ∫ y in torusBox N, sphereLam N (2 ^ (m + d + 2)) x y * kerK N m (d + 1) y z := rfl

private theorem ar_kerK_nonneg (N : ℕ) [NeZero N] (m : ℕ) :
    ∀ d (x z : ℝ × ℝ), 0 ≤ kerK N m d x z
  | 0, _, _ => le_rfl
  | 1, x, z => (sphereLam_pos N (by positivity) x z).le
  | d + 2, x, z => by
    rw [ar_kerK_succ]
    exact setIntegral_nonneg (ar_measurableSet_box N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ar_kerK_nonneg N m (d + 1) y z)

private theorem ar_kerK_mass (N : ℕ) [NeZero N] (m : ℕ) :
    ∀ d, ∀ (x z : ℝ × ℝ), (∫ y in torusBox N, kerK N m (d + 1) y z) = 1 ∧
      ∫ y in torusBox N, kerK N m (d + 1) x y = 1
  | 0, x, z => ⟨sphereLam_integral N (by positivity) z, ar_lam_mass_right N (by positivity) x⟩
  | d + 1, x, z => by
    have hs : (0 : ℝ) < 2 ^ (m + d + 2) := by positivity
    constructor
    · simp_rw [ar_kerK_succ]
      rw [ar_swap N (F := fun x y => sphereLam N (2 ^ (m + d + 2)) x y * kerK N m (d + 1) y z)
        ((ar_lam_cont N hs).mul ((ar_kerK_cont N m (d + 1)).comp
          (continuous_snd.prodMk continuous_const)))]
      have : ∀ y, ∫ x in torusBox N, sphereLam N (2 ^ (m + d + 2)) x y * kerK N m (d + 1) y z =
          kerK N m (d + 1) y z := by
        intro y
        rw [integral_mul_const, sphereLam_integral N hs y, one_mul]
      simp_rw [this]
      exact (ar_kerK_mass N m d x z).1
    · simp_rw [ar_kerK_succ]
      rw [ar_swap N (F := fun z y => sphereLam N (2 ^ (m + d + 2)) x y * kerK N m (d + 1) y z)
        (((ar_lam_left N hs x).comp continuous_snd).mul
          ((ar_kerK_cont N m (d + 1)).comp (continuous_snd.prodMk continuous_fst)))]
      have : ∀ y, ∫ z in torusBox N, sphereLam N (2 ^ (m + d + 2)) x y * kerK N m (d + 1) y z =
          sphereLam N (2 ^ (m + d + 2)) x y := by
        intro y
        rw [integral_const_mul, (ar_kerK_mass N m d y z).2, mul_one]
      simp_rw [this]
      exact ar_lam_mass_right N hs x

private theorem ar_kerK_per1 (N : ℕ) [NeZero N] (m : ℕ) :
    ∀ d (a b : ℝ) (z : ℝ × ℝ), kerK N m d (a + N, b) z = kerK N m d (a, b) z
  | 0, _, _, _ => rfl
  | 1, a, b, z => ar_lam_per1 N _ a b z
  | d + 2, a, b, z => by
    simp only [ar_kerK_succ, ar_lam_per1]

private theorem ar_kerK_per2 (N : ℕ) [NeZero N] (m : ℕ) :
    ∀ d (a b : ℝ) (z : ℝ × ℝ), kerK N m d (a, b + N) z = kerK N m d (a, b) z
  | 0, _, _, _ => rfl
  | 1, a, b, z => ar_lam_per2 N _ a b z
  | d + 2, a, b, z => by
    simp only [ar_kerK_succ, ar_lam_per2]

/-- `K(a + t, b + t) = K(a, b)`: the kernels are difference kernels on the torus. -/
private theorem ar_kerK_trans (N : ℕ) [NeZero N] (m : ℕ) :
    ∀ d (a b t : ℝ × ℝ), kerK N m d (a + t) (b + t) = kerK N m d a b
  | 0, _, _, _ => rfl
  | 1, a, b, t => ar_lam_trans N _ a b t
  | d + 2, a, b, t => by
    rw [ar_kerK_succ, ar_kerK_succ]
    have hs : (0 : ℝ) < 2 ^ (m + d + 2) := by positivity
    set F : ℝ × ℝ → ℝ := fun y => sphereLam N (2 ^ (m + d + 2)) (a + t) y *
      kerK N m (d + 1) y (b + t) with hF
    have hFc : Continuous F :=
      (ar_lam_left N hs _).mul (ar_kerK_right N m (d + 1) _)
    have h := ar_box_shift N hFc
      (fun p q => by simp only [hF, ar_lam_per1', ar_kerK_per1])
      (fun p q => by simp only [hF, ar_lam_per2', ar_kerK_per2]) (-t)
    change ∫ y in torusBox N, F y = _
    rw [← h]
    refine setIntegral_congr_fun (ar_measurableSet_box N) fun y _ => ?_
    simp only [hF, sub_neg_eq_add, ar_lam_trans, ar_kerK_trans N m (d + 1)]

/-! ### The rows of the sphere tests -/

private theorem ar_embL_apply (a : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    sphere_embL (a, t) = WithLp.toLp 2 fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then WithLp.ofLp a ⟨k, h⟩ else t := rfl

private theorem ar_sphereTest_eq (N : ℕ) (R : ℝ) (x : ℝ × ℝ) (i : Site N) :
    sphereTest N R x i = sphereC N R • sphere_sig (R⁻¹ • (siteVec N i - chordVec N x)) := by
  rw [sphere_sig, smul_smul, ← div_eq_mul_inv, sphereTest, stereo, ar_embL_apply]
  congr 1

private theorem ar_sig_cont : Continuous sphere_sig := by
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 4) => (1 + ‖v‖ ^ 2)⁻¹ :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀ fun v =>
      (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2).ne'
  have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 4) =>
      sphere_embL ((2 : ℝ) • v, 1 - ‖v‖ ^ 2) :=
    sphere_embL.continuous.comp ((continuous_id.const_smul (2 : ℝ)).prodMk
      (continuous_const.sub (continuous_norm.pow 2)))
  exact h1.smul h2

private theorem ar_test_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun y => sphereTest N R y i := by
  simp_rw [ar_sphereTest_eq]
  exact (ar_sig_cont.comp ((continuous_const.sub (ar_continuous_chordVec N)).const_smul
    R⁻¹)).const_smul (sphereC N R)

private theorem ar_rowZ_cont {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (R : ℝ) (i : Site N) :
    Continuous fun y => rowZ W (sphereTest N R y) i := by
  have h : Continuous fun y => rowCent W (sphereTest N R y) i := by
    unfold rowCent
    exact continuous_finsetSum _ fun k _ =>
      ((ar_test_cont N R k).sub (ar_test_cont N R i)).const_smul (W i k)
  unfold rowZ
  exact (h.norm.pow 2).div_const _

private theorem ar_rowEn_cont {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (R : ℝ) (i : Site N) :
    Continuous fun y => rowEn W (sphereTest N R y) i := by
  unfold rowEn
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    (((ar_test_cont N R i).sub (ar_test_cont N R k)).norm.pow 2)

private theorem ar_rowZ_nonneg {N : ℕ} [NeZero N] {W : Site N → Site N → ℝ} (hW : ∀ i k, 0 ≤ W i k)
    (X : Site N → EuclideanSpace ℝ (Fin 5)) (i : Site N) : 0 ≤ rowZ W X i :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => hW i k)

private theorem ar_rowEn_nonneg {N : ℕ} [NeZero N] {F : Type*} [NormedAddCommGroup F]
    {W : Site N → Site N → ℝ} (hW : ∀ i k, 0 ≤ W i k) (X : Site N → F) (i : Site N) :
    0 ≤ rowEn W X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

private theorem ar_rowZX_nonneg {N : ℕ} [NeZero N] {W : Site N → Site N → ℝ} (hW : ∀ i k, 0 ≤ W i k)
    (i : Site N) : 0 ≤ rowZ W (siteVec N) i :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => hW i k)

private theorem ar_testZ_cont {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (S : Finset (Site N))
    (n : ℕ) : Continuous (testZ W S n) :=
  ar_convPrev_cont N (continuous_finsetSum _ fun i _ => ar_rowZ_cont W _ i) n

/-- `‖Σ_k w_k v_k‖² ≤ (Σ_k w_k)(Σ_k w_k ‖v_k‖²)` for `w ≥ 0`. -/
private theorem ar_cs {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin 4))
    (hw : ∀ k, 0 ≤ w k) :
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

/-- (43.3) at any threshold `θ ∈ (0, 1]`: for a low row `e_j < θR²` and
`1 ≤ R ≤ N`, `|Z_j(f_{R,x}) − λ_R(x − j) Z_j(X)| ≤ C √θ λ_R(x − j) d_j`. -/
theorem low_row_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (W : Site N → Site N → ℝ), (∀ i k, 0 ≤ W i k) →
      ∀ R : ℝ, 1 ≤ R → R ≤ N → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ (x : ℝ × ℝ) (j : Site N),
      rowEn W (siteVec N) j / wAlpha W j < θ * R ^ 2 →
      |rowZ W (sphereTest N R x) j - sphereLam N R x (siteEmb j) * rowZ W (siteVec N) j| ≤
        C * Real.sqrt θ * sphereLam N R x (siteEmb j) * rowEn W (siteVec N) j := by
  obtain ⟨C₀, hC₀, hid⟩ := sphere_identities
  refine ⟨2 * C₀ + C₀ ^ 2, by positivity, ?_⟩
  intro N _ W hW R hR1 hRN θ hθ hθ1 x j hlow
  have hR : 0 < R := by linarith
  set L := fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) with hL
  set lam := sphereLam N R x (siteEmb j) with hlam
  set α := wAlpha W j with hα
  set d := rowEn W (siteVec N) j with hd
  set D := rowCent W (siteVec N) j with hD
  set b := ∑ k, W j k • (sphereTest N R x k - sphereTest N R x j -
    L (siteVec N k - siteVec N j)) with hb
  have hlam0 : 0 ≤ lam := (sphereLam_pos N hR _ _).le
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun k _ => hW j k
  have hd0 : 0 ≤ d := ar_rowEn_nonneg hW (siteVec N) j
  have hcent : rowCent W (sphereTest N R x) j = L D + b := by
    simp only [rowCent, hD, hb, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    abel
  have hbn : ‖b‖ * R ≤ C₀ * Real.sqrt lam * d := by
    have h1 : ‖b‖ ≤ ∑ k, W j k * (C₀ * Real.sqrt lam * ‖siteVec N j - siteVec N k‖ ^ 2 / R) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW j k), norm_sub_rev (siteVec N j)]
      exact mul_le_mul_of_nonneg_left ((hid N R hR1 hRN x k j).2.2) (hW j k)
    have h2 : ∑ k, W j k * (C₀ * Real.sqrt lam * ‖siteVec N j - siteVec N k‖ ^ 2 / R) =
        C₀ * Real.sqrt lam * d / R := by
      rw [hd, rowEn, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h2] at h1
    rwa [le_div_iff₀ hR] at h1
  have hLD : ‖L D‖ ^ 2 = lam * ‖D‖ ^ 2 := (hid N R hR1 hRN x j j).2.1 D
  have hDn : ‖D‖ ^ 2 ≤ α * d := by
    have := ar_cs (fun k => W j k) (fun k => siteVec N k - siteVec N j) (hW j)
    rw [hD, rowCent, hα, wAlpha, hd, rowEn]
    refine this.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_sub_rev]
  rcases hα0.eq_or_lt with hα0' | hαpos
  · have e1 : rowZ W (sphereTest N R x) j = 0 := by
      rw [rowZ, ← hα, ← hα0', div_zero]
    have e2 : rowZ W (siteVec N) j = 0 := by
      rw [rowZ, ← hα, ← hα0', div_zero]
    rw [e1, e2, mul_zero, sub_zero, abs_zero]
    positivity
  set s := Real.sqrt θ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg θ
  have hs2 : s ^ 2 = θ := Real.sq_sqrt hθ.le
  have hs1 : s ≤ 1 := by
    rw [hs, Real.sqrt_le_one]
    exact hθ1
  have hdlt : d ≤ s ^ 2 * R ^ 2 * α := by
    rw [div_lt_iff₀ hαpos] at hlow
    rw [hs2]
    linarith
  have hαne : α ≠ 0 := hαpos.ne'
  have hdiff : rowZ W (sphereTest N R x) j - lam * rowZ W (siteVec N) j =
      (2 * inner ℝ (L D) b + ‖b‖ ^ 2) / α := by
    rw [rowZ, rowZ, hcent, ← hα, ← hD, norm_add_sq_real, hLD]
    field_simp
    ring
  set A := ‖L D‖ with hA
  set B := ‖b‖ with hB
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hA2 : A ^ 2 ≤ lam * α * d := by
    rw [hLD]
    calc lam * ‖D‖ ^ 2 ≤ lam * (α * d) := mul_le_mul_of_nonneg_left hDn hlam0
      _ = lam * α * d := by ring
  have hB2 : B ^ 2 * R ^ 2 ≤ C₀ ^ 2 * lam * d ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hbn 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlam0] at h
    exact h
  have hR2 : 0 < R ^ 2 := by positivity
  have hAB : A * B ≤ C₀ * lam * d * α * s := by
    have h1 : (A * B) ^ 2 * R ^ 2 ≤ (C₀ * lam * d * α * s) ^ 2 * R ^ 2 := by
      calc (A * B) ^ 2 * R ^ 2 = A ^ 2 * (B ^ 2 * R ^ 2) := by ring
        _ ≤ (lam * α * d) * (C₀ ^ 2 * lam * d ^ 2) :=
          mul_le_mul hA2 hB2 (by positivity) (by positivity)
        _ = C₀ ^ 2 * lam ^ 2 * d ^ 2 * α * d := by ring
        _ ≤ C₀ ^ 2 * lam ^ 2 * d ^ 2 * α * (s ^ 2 * R ^ 2 * α) := by gcongr
        _ = (C₀ * lam * d * α * s) ^ 2 * R ^ 2 := by ring
    have h2 := le_of_mul_le_mul_right h1 hR2
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have hBB : B ^ 2 ≤ C₀ ^ 2 * lam * d * α * s := by
    have h1 : B ^ 2 * R ^ 2 ≤ (C₀ ^ 2 * lam * d * α * s ^ 2) * R ^ 2 := by
      calc B ^ 2 * R ^ 2 ≤ C₀ ^ 2 * lam * d ^ 2 := hB2
        _ = C₀ ^ 2 * lam * d * d := by ring
        _ ≤ C₀ ^ 2 * lam * d * (s ^ 2 * R ^ 2 * α) := by gcongr
        _ = (C₀ ^ 2 * lam * d * α * s ^ 2) * R ^ 2 := by ring
    have h2 := le_of_mul_le_mul_right h1 hR2
    have h3 : s ^ 2 ≤ s := by nlinarith
    calc B ^ 2 ≤ C₀ ^ 2 * lam * d * α * s ^ 2 := h2
      _ ≤ C₀ ^ 2 * lam * d * α * s := by gcongr
  rw [hdiff, abs_div, abs_of_pos hαpos, div_le_iff₀ hαpos]
  have hin : |2 * inner ℝ (L D) b + B ^ 2| ≤ 2 * (A * B) + B ^ 2 := by
    have h := abs_real_inner_le_norm (L D) b
    calc |2 * inner ℝ (L D) b + B ^ 2| ≤ |2 * inner ℝ (L D) b| + |B ^ 2| := abs_add_le _ _
      _ = 2 * |inner ℝ (L D) b| + B ^ 2 := by
        rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg B)]
      _ ≤ 2 * (A * B) + B ^ 2 := by linarith
  calc |2 * inner ℝ (L D) b + B ^ 2| ≤ 2 * (A * B) + B ^ 2 := hin
    _ ≤ 2 * (C₀ * lam * d * α * s) + C₀ ^ 2 * lam * d * α * s := by linarith
    _ = (2 * C₀ + C₀ ^ 2) * s * lam * d * α := by ring

/-- The bounds of (43.3) [eq:FC3] summed over the rows of a set `p`: the sum of `Z_j(f_{R,y})`
over `p` lies between `Σ_j λ_R(y − j)(Z_j(X) ∓ C √θ d_j)` over `p`. -/
private theorem ar_low_sum {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) {R θ C : ℝ}
    (p : Site N → Prop) [DecidablePred p]
    (h1 : ∀ (y : ℝ × ℝ) (j : Site N), p j →
      |rowZ W (sphereTest N R y) j - sphereLam N R y (siteEmb j) * rowZ W (siteVec N) j| ≤
        C * Real.sqrt θ * sphereLam N R y (siteEmb j) * rowEn W (siteVec N) j)
    (y : ℝ × ℝ) :
    (∑ j ∈ Finset.univ.filter p, rowZ W (sphereTest N R y) j ≤
      ∑ j, sphereLam N R y (siteEmb j) * (if p j then rowZ W (siteVec N) j +
        C * Real.sqrt θ * rowEn W (siteVec N) j else 0)) ∧
    (∑ j, sphereLam N R y (siteEmb j) * (if p j then rowZ W (siteVec N) j -
        C * Real.sqrt θ * rowEn W (siteVec N) j else 0) ≤
      ∑ j ∈ Finset.univ.filter p, rowZ W (sphereTest N R y) j) := by
  rw [Finset.sum_filter]
  constructor
  · refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hp
    · have h := (abs_le.mp (h1 y j hp)).2
      have e : sphereLam N R y (siteEmb j) * (rowZ W (siteVec N) j +
          C * Real.sqrt θ * rowEn W (siteVec N) j) = sphereLam N R y (siteEmb j) *
          rowZ W (siteVec N) j + C * Real.sqrt θ * sphereLam N R y (siteEmb j) *
          rowEn W (siteVec N) j := by ring
      rw [e]
      linarith
    · rw [mul_zero]
  · refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hp
    · have h := (abs_le.mp (h1 y j hp)).1
      have e : sphereLam N R y (siteEmb j) * (rowZ W (siteVec N) j -
          C * Real.sqrt θ * rowEn W (siteVec N) j) = sphereLam N R y (siteEmb j) *
          rowZ W (siteVec N) j - C * Real.sqrt θ * sphereLam N R y (siteEmb j) *
          rowEn W (siteVec N) j := by ring
      rw [e]
      linarith
    · rw [mul_zero]

/-- The loss omitted in `F_n^*`, integrated over the centre (§45.1.2, from (43.3)
and the unit masses of the kernels): `∫_x Z_n^{low}(x) dx ≤ Σ_j Z_j(X) + C √θ Σ_j d_j`
for the rows with `e_j < θR_n²`. -/
theorem low_rows_omitted :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (W : Site N → Site N → ℝ), (∀ i k, 0 ≤ W i k) →
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ N → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∫ x in torusBox N, testZ W (Finset.univ.filter fun j =>
          rowEn W (siteVec N) j / wAlpha W j < θ * ((2 : ℝ) ^ n) ^ 2) n x ≤
        (∑ j, rowZ W (siteVec N) j) + C * Real.sqrt θ * ∑ j, rowEn W (siteVec N) j := by
  obtain ⟨C, hC, hP1⟩ := low_row_linear
  refine ⟨C, hC, ?_⟩
  intro N _ W hW n hnN θ hθ hθ1
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  set p : Site N → Prop := fun j => rowEn W (siteVec N) j / wAlpha W j < θ * ((2 : ℝ) ^ n) ^ 2
  set a : Site N → ℝ := fun j => if p j then rowZ W (siteVec N) j +
    C * Real.sqrt θ * rowEn W (siteVec N) j else 0 with ha
  have hu : Continuous fun y => ∑ j ∈ Finset.univ.filter p,
      rowZ W (sphereTest N (2 ^ n) y) j :=
    continuous_finsetSum _ fun i _ => ar_rowZ_cont W _ i
  have hv : Continuous fun y => ∑ j, sphereLam N (2 ^ n) y (siteEmb j) * a j :=
    continuous_finsetSum _ fun i _ => (ar_lam_right N hR _).mul continuous_const
  have hle : ∀ y, ∑ j ∈ Finset.univ.filter p, rowZ W (sphereTest N (2 ^ n) y) j ≤
      ∑ j, sphereLam N (2 ^ n) y (siteEmb j) * a j := fun y =>
    (ar_low_sum W p (fun y j hp => hP1 N W hW _ hR1 hnN θ hθ hθ1 y j hp) y).1
  unfold testZ
  rw [ar_convPrev_mass N hu n]
  calc ∫ y in torusBox N, ∑ j ∈ Finset.univ.filter p, rowZ W (sphereTest N (2 ^ n) y) j
      ≤ ∫ y in torusBox N, ∑ j, sphereLam N (2 ^ n) y (siteEmb j) * a j :=
        setIntegral_mono (ar_integrableOn N hu) (ar_integrableOn N hv) hle
    _ = ∑ j, a j := by
        have hint : ∀ j : Site N, Integrable (fun y => sphereLam N (2 ^ n) y (siteEmb j) * a j)
            (volume.restrict (torusBox N)) := fun j =>
          ar_integrableOn N ((ar_lam_right N hR _).mul continuous_const)
        rw [integral_finsetSum _ fun j _ => hint j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_mul_const, sphereLam_integral N hR, one_mul]
    _ ≤ ∑ j, (rowZ W (siteVec N) j + C * Real.sqrt θ * rowEn W (siteVec N) j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [ha]
        split_ifs
        · exact le_rfl
        · exact add_nonneg (ar_rowZX_nonneg hW j) (mul_nonneg
            (mul_nonneg hC.le (Real.sqrt_nonneg _)) (ar_rowEn_nonneg hW (siteVec N) j))
    _ = (∑ j, rowZ W (siteVec N) j) + C * Real.sqrt θ * ∑ j, rowEn W (siteVec N) j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- `P_{l−1} ∗ λ_{R_l}(· − z) = P_l(·, z)` (§42.1.1). -/
theorem convPrev_lam (N : ℕ) [NeZero N] (l : ℕ) (x z : ℝ × ℝ) :
    convPrev N l (fun y => sphereLam N (2 ^ l) y z) x = kerP N l x z := by
  cases l with
  | zero => simp [convPrev, kerP]
  | succ l =>
    change ∫ y in torusBox N, kerP N l x y * sphereLam N (2 ^ (l + 1)) y z =
      ∫ y in torusBox N, sphereLam N (2 ^ (l + 1)) x y * kerP N l y z
    exact ar_kerP_comm N (by positivity) l x z

private theorem ar_kerK_kerP (N : ℕ) [NeZero N] (k : ℕ) :
    ∀ d (x z : ℝ × ℝ),
      ∫ y in torusBox N, kerK N k (d + 1) x y * kerP N k y z = kerP N (k + d + 1) x z
  | 0, x, z => rfl
  | d + 1, x, z => by
    have hs : (0 : ℝ) < 2 ^ (k + d + 2) := by positivity
    simp_rw [ar_kerK_succ]
    rw [ar_fubini N (ar_lam_left N hs x) (ar_kerP_right N k z) (ar_kerK_cont N k (d + 1))]
    simp_rw [ar_kerK_kerP N k d]
    rfl

/-- `𝒦 ∗ P_k = P_n` for `𝒦 = K_{n,k}`, `k < n` (§43.1.2). -/
theorem kerK_kerP (N : ℕ) [NeZero N] {k n : ℕ} (hkn : k < n) (x z : ℝ × ℝ) :
    ∫ y in torusBox N, kerK N k (n - k) x y * kerP N k y z = kerP N n x z := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d + 1 := ⟨n - k - 1, by omega⟩
  rw [show k + d + 1 - k = d + 1 by omega]
  exact ar_kerK_kerP N k d x z

/-- The kernels `K_{k+d,k}` (`d ≥ 1`) and `P_l` are nonnegative with unit mass in each
variable (§42.2.1). -/
theorem kerK_mass (N : ℕ) [NeZero N] :
    (∀ (k d : ℕ), 0 < d → ∀ x z, 0 ≤ kerK N k d x z ∧
      (∫ y in torusBox N, kerK N k d y z) = 1 ∧ ∫ y in torusBox N, kerK N k d x y = 1) ∧
    ∀ (l : ℕ) (x z : ℝ × ℝ), 0 ≤ kerP N l x z ∧
      (∫ y in torusBox N, kerP N l y z) = 1 ∧ ∫ y in torusBox N, kerP N l x y = 1 := by
  refine ⟨fun k d hd x z => ?_, fun l x z =>
    ⟨ar_kerP_nonneg N l x z, ar_kerP_mass N l z, ar_kerP_mass_right N l x⟩⟩
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact ⟨ar_kerK_nonneg N k _ x z, (ar_kerK_mass N k d x z).1, (ar_kerK_mass N k d x z).2⟩

/-! ### The smoothing `𝒦 ≤ C 𝒦 ∗ g` -/

/-- The weight `1/(4(1 + |X_t − X_0|²/R²)²)` by which a shift of the centre by `t` can lower
`λ_R` (§43.1.4). -/
def apertureRows_hw (N : ℕ) (R : ℝ) (t : ℝ × ℝ) : ℝ :=
  1 / (4 * (1 + ‖chordVec N t - chordVec N 0‖ ^ 2 / R ^ 2) ^ 2)

private theorem ar_hw_cont (N : ℕ) (R : ℝ) : Continuous (apertureRows_hw N R) := by
  unfold apertureRows_hw
  refine continuous_const.div ?_ fun t => by positivity
  have := ar_continuous_chordVec N
  fun_prop

private theorem ar_hw_nonneg (N : ℕ) (R : ℝ) (t : ℝ × ℝ) : 0 ≤ apertureRows_hw N R t := by
  unfold apertureRows_hw
  positivity

/-- A shift by `t` lowers `λ_R(a, ·)` by at most the factor `apertureRows_hw N R t`. -/
private theorem ar_lam_shift (N : ℕ) {R : ℝ} (hR : 0 < R) (a w t : ℝ × ℝ) :
    sphereLam N R a w * apertureRows_hw N R t ≤ sphereLam N R a (w + t) := by
  set u := ‖chordVec N a - chordVec N w‖ with hu
  set v := ‖chordVec N a - chordVec N (w + t)‖ with hv
  set τ := ‖chordVec N t - chordVec N 0‖ with hτ
  have hτ' : ‖chordVec N w - chordVec N (w + t)‖ = τ := by
    have h := ar_chordVec_sub_sq N (w + t) w
    rw [add_sub_cancel_left] at h
    rw [norm_sub_rev, hτ]
    rw [← Real.sqrt_sq (norm_nonneg (chordVec N (w + t) - chordVec N w)), h,
      Real.sqrt_sq (norm_nonneg _)]
  have hvu : v ≤ u + τ := by
    rw [hv, hu, ← hτ']
    calc ‖chordVec N a - chordVec N (w + t)‖
        = ‖(chordVec N a - chordVec N w) + (chordVec N w - chordVec N (w + t))‖ := by
          congr 1
          abel
      _ ≤ _ := norm_add_le _ _
  have hu0 : 0 ≤ u := norm_nonneg _
  have hv0 : 0 ≤ v := norm_nonneg _
  have hτ0 : 0 ≤ τ := norm_nonneg _
  have hc : 0 ≤ sphereC N R ^ 2 := sq_nonneg _
  set U := 1 + u ^ 2 / R ^ 2 with hU
  set V := 1 + v ^ 2 / R ^ 2 with hV
  set T := 1 + τ ^ 2 / R ^ 2 with hT
  have hU1 : 1 ≤ U := by
    have : 0 ≤ u ^ 2 / R ^ 2 := by positivity
    linarith
  have hT1 : 1 ≤ T := by
    have : 0 ≤ τ ^ 2 / R ^ 2 := by positivity
    linarith
  have hV1 : 1 ≤ V := by
    have : 0 ≤ v ^ 2 / R ^ 2 := by positivity
    linarith
  have hVUT : V ≤ 2 * U * T := by
    have h0 : v ^ 2 ≤ (u + τ) ^ 2 := pow_le_pow_left₀ hv0 hvu 2
    have h1 : v ^ 2 ≤ 2 * u ^ 2 + 2 * τ ^ 2 := by nlinarith [sq_nonneg (u - τ)]
    have hR2 : 0 < R ^ 2 := by positivity
    have h2 : v ^ 2 / R ^ 2 ≤ 2 * (u ^ 2 / R ^ 2) + 2 * (τ ^ 2 / R ^ 2) := by
      have := div_le_div_of_nonneg_right h1 hR2.le
      rw [add_div, mul_div_assoc, mul_div_assoc] at this
      exact this
    have h3 : 0 ≤ (u ^ 2 / R ^ 2) * (τ ^ 2 / R ^ 2) := by positivity
    rw [hV, hU, hT]
    nlinarith
  unfold sphereLam lamRaw apertureRows_hw
  rw [← hu, ← hv, ← hτ, ← hU, ← hV, ← hT]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hR2 : 0 < R ^ 2 := by positivity
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have hV2 : V ^ 2 ≤ (2 * U * T) ^ 2 := pow_le_pow_left₀ (by linarith) hVUT 2
  have : R ^ 2 * V ^ 2 ≤ R ^ 2 * (4 * U ^ 2 * T ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hR2.le
    calc V ^ 2 ≤ (2 * U * T) ^ 2 := hV2
      _ = 4 * U ^ 2 * T ^ 2 := by ring
  nlinarith

/-- `K_{m+d+1,m}(x, y) ≥ K_{m+d+1,m}(x, z) · apertureRows_hw (y − z)` at the outer scale
`2^{m+d+1}`. -/
private theorem ar_kerK_lower (N : ℕ) [NeZero N] (m : ℕ) :
    ∀ d (x y z : ℝ × ℝ),
      kerK N m (d + 1) x z * apertureRows_hw N (2 ^ (m + d + 1)) (y - z) ≤ kerK N m (d + 1) x y
  | 0, x, y, z => by
    have h := ar_lam_shift N (by positivity : (0 : ℝ) < 2 ^ (m + 0 + 1)) x z (y - z)
    rw [add_sub_cancel] at h
    exact h
  | d + 1, x, y, z => by
    have hs : (0 : ℝ) < 2 ^ (m + d + 2) := by positivity
    rw [ar_kerK_succ, ar_kerK_succ]
    set F : ℝ × ℝ → ℝ := fun w => sphereLam N (2 ^ (m + d + 2)) x w *
      kerK N m (d + 1) w y with hF
    have hFc : Continuous F :=
      (ar_lam_left N hs _).mul (ar_kerK_right N m (d + 1) _)
    have h := ar_box_shift N hFc
      (fun p q => by simp only [hF, ar_lam_per1', ar_kerK_per1])
      (fun p q => by simp only [hF, ar_lam_per2', ar_kerK_per2]) (z - y)
    change _ ≤ ∫ w in torusBox N, F w
    rw [← h, ← integral_mul_const]
    have hi1 : Integrable (fun w => sphereLam N (2 ^ (m + d + 2)) x w *
        kerK N m (d + 1) w z * apertureRows_hw N (2 ^ (m + (d + 1) + 1)) (y - z))
        (volume.restrict (torusBox N)) :=
      ar_integrableOn N (((ar_lam_left N hs _).mul (ar_kerK_right N m (d + 1) _)).mul
        continuous_const)
    have hi2 : Integrable (fun w => F (w - (z - y))) (volume.restrict (torusBox N)) :=
      ar_integrableOn N (hFc.comp (continuous_id.sub continuous_const))
    refine setIntegral_mono hi1 hi2 fun w => ?_
    have e1 : w - (z - y) = w + (y - z) := by abel
    have e2 : kerK N m (d + 1) (w + (y - z)) y = kerK N m (d + 1) w z := by
      have := ar_kerK_trans N m (d + 1) w z (y - z)
      rwa [add_sub_cancel] at this
    simp only [hF, e1, e2]
    have h3 := ar_lam_shift N hs x w (y - z)
    have h4 := ar_kerK_nonneg N m (d + 1) w z
    have e3 : (2 : ℝ) ^ (m + (d + 1) + 1) = 2 ^ (m + d + 2) := by ring
    rw [e3]
    calc sphereLam N (2 ^ (m + d + 2)) x w * kerK N m (d + 1) w z *
          apertureRows_hw N (2 ^ (m + d + 2)) (y - z)
        = (sphereLam N (2 ^ (m + d + 2)) x w * apertureRows_hw N (2 ^ (m + d + 2)) (y - z)) *
          kerK N m (d + 1) w z := by ring
      _ ≤ sphereLam N (2 ^ (m + d + 2)) x (w + (y - z)) * kerK N m (d + 1) w z :=
          mul_le_mul_of_nonneg_right h3 h4

/-! ### The normalization `c_s² ≥ 1/64` -/

private theorem ar_lamRaw_eq_kap (N : ℕ) {s : ℝ} (hs : s ≠ 0) (x y : ℝ × ℝ) :
    lamRaw N s x y = sphere_kap s (‖chordVec N x - chordVec N y‖ ^ 2) := by
  have hP : 0 ≤ ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  have h2 : 0 < s ^ 2 := by positivity
  have h3 : 0 < s ^ 2 + ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  unfold lamRaw sphere_kap
  field_simp

private theorem ar_lamRaw_nonneg (N : ℕ) (s : ℝ) (x y : ℝ × ℝ) : 0 ≤ lamRaw N s x y := by
  unfold lamRaw
  positivity

private theorem ar_chord_sq_zero (N : ℕ) (x : ℝ × ℝ) :
    ‖chordVec N x - chordVec N 0‖ ^ 2 = sphere_chordE N x.1 + sphere_chordE N x.2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Prod.fst_zero,
    Prod.snd_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Matrix.head_cons,
    Matrix.tail_cons, sphere_chordE]
  have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.1 / N)
  have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

private theorem ar_chordE_nonneg (N : ℕ) (t : ℝ) : 0 ≤ sphere_chordE N t := by
  unfold sphere_chordE
  have := Real.cos_le_one (2 * Real.pi * t / N)
  have : 0 ≤ 2 - 2 * Real.cos (2 * Real.pi * t / N) := by linarith
  positivity

private theorem ar_chordE_le (N : ℕ) [NeZero N] (t : ℝ) : sphere_chordE N t ≤ 4 * t ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * t / N)
  unfold sphere_chordE
  have hq : 0 ≤ ((N : ℝ) / Real.pi) ^ 2 := by positivity
  calc ((N : ℝ) / Real.pi) ^ 2 * (2 - 2 * Real.cos (2 * Real.pi * t / N))
      ≤ ((N : ℝ) / Real.pi) ^ 2 * (2 * Real.pi * t / N) ^ 2 := by
        gcongr
        linarith
    _ = 4 * t ^ 2 := by
        field_simp
        ring

private theorem ar_chordE_eq_sin (N : ℕ) (t : ℝ) :
    sphere_chordE N t = 4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * t / N) ^ 2 := by
  unfold sphere_chordE
  rw [show 2 * Real.pi * t / N = 2 * (Real.pi * t / N) by ring, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi * t / N)
  linear_combination (-4 * ((N : ℝ) / Real.pi) ^ 2) * this

private theorem ar_chordE_ge_aux (N : ℕ) [NeZero N] {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ N / 2) :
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

private theorem ar_chordE_ge (N : ℕ) [NeZero N] {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ N) :
    16 / Real.pi ^ 2 * t ^ 2 ≤ sphere_chordE N t ∨
      16 / Real.pi ^ 2 * (N - t) ^ 2 ≤ sphere_chordE N t := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [ar_chordE_eq_sin]
  by_cases h : t ≤ N / 2
  · exact Or.inl (ar_chordE_ge_aux N ht0 h)
  · right
    have e : Real.sin (Real.pi * t / N) = Real.sin (Real.pi * (N - t) / N) := by
      rw [show Real.pi * (N - t) / N = Real.pi - Real.pi * t / N by field_simp, Real.sin_pi_sub]
    rw [e]
    exact ar_chordE_ge_aux N (by linarith) (by linarith)

private theorem ar_continuous_hmaj (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous (sphere_hmaj N s) := by
  unfold sphere_hmaj
  refine Continuous.add ?_ ?_
  · exact continuous_const.div (by fun_prop) fun t => by positivity
  · exact continuous_const.div (by fun_prop) fun t => by positivity

private theorem ar_hmaj_nonneg (N : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  positivity

private theorem ar_integral_hmaj_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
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
    (ar_continuous_hmaj N hs).intervalIntegrable _ _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hN.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint]
  simp only [hF, sub_self, mul_zero, zero_div, Real.arctan_zero, sub_zero, zero_sub]
  have ha := Real.arctan_lt_pi_div_two (4 * N / (Real.pi * s))
  nlinarith

private theorem ar_chord_frac_le (N : ℕ) [NeZero N] {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t)
    (ht : t ≤ N) : s / (s ^ 2 + sphere_chordE N t) ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  have h1 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) := by positivity
  have h2 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) := by positivity
  rcases ar_chordE_ge N ht0 ht with h | h
  · have : s / (s ^ 2 + sphere_chordE N t) ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith
  · have : s / (s ^ 2 + sphere_chordE N t) ≤
        s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith

/-- `∫_{[0,N)²} λ_s^{raw} ≤ 64` for every `s > 0`. -/
private theorem ar_integral_lamRaw_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    ∫ x in torusBox N, lamRaw N s x 0 ≤ 64 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hmeas := ar_measurableSet_box N
  have hgi : Integrable (fun x : ℝ × ℝ => 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2))
      (volume.restrict (torusBox N)) :=
    ar_integrableOn N (by
      have := ar_continuous_hmaj N hs
      fun_prop)
  have hpt : ∀ x ∈ torusBox N,
      lamRaw N s x 0 ≤ 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) := by
    intro x hx
    obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hx
    rw [ar_lamRaw_eq_kap N hs.ne', ar_chord_sq_zero]
    have e1 := ar_chordE_nonneg N x.1
    have e2 := ar_chordE_nonneg N x.2
    have f1 := ar_chord_frac_le N hs h10 h11.le
    have f2 := ar_chord_frac_le N hs h20 h21.le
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
        · exact ar_hmaj_nonneg N hs _
  have hle := integral_mono_of_nonneg (ae_of_all _ fun x => ar_lamRaw_nonneg N s x 0) hgi
    (ae_restrict_of_forall_mem hmeas hpt)
  have hprod : ∫ x in torusBox N, 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) =
      4 * ((∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) *
        ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) := by
    rw [integral_const_mul, torusBox, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul]
  have hI := ar_integral_hmaj_le N hs
  have hI0 : 0 ≤ ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t :=
    setIntegral_nonneg measurableSet_Ico fun t _ => ar_hmaj_nonneg N hs t
  have hπ2 : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith
  rw [hprod] at hle
  nlinarith [mul_le_mul hI hI hI0 (by positivity)]

/-- `c_s² ≥ 1/64` for every `s > 0`. -/
private theorem ar_c_sq_ge (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    1 / 64 ≤ sphereC N s ^ 2 := by
  have hI := ar_integral_lamRaw_le N hs
  have hI0 : 0 ≤ ∫ x in torusBox N, lamRaw N s x 0 :=
    setIntegral_nonneg (ar_measurableSet_box N) fun x _ => ar_lamRaw_nonneg N s x 0
  have hpos : 0 < sphereC N s := by
    have h := sphereLam_pos N hs 0 0
    have h0 : 0 ≤ sphereC N s := by
      unfold sphereC
      positivity
    rcases h0.lt_or_eq with h0 | h0
    · exact h0
    · rw [sphereLam, ← h0] at h
      simp at h
  have hIpos : 0 < ∫ x in torusBox N, lamRaw N s x 0 := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [sphereC, ← h, Real.sqrt_zero, div_zero] at hpos
      exact lt_irrefl _ hpos
  rw [sphereC, div_pow, one_pow, Real.sq_sqrt hI0]
  exact one_div_le_one_div_of_le hIpos hI

/-- `∫_y apertureRows_hw R (y) λ_s^{raw}(y, 0) ≥ 1/256` for `0 < s ≤ R` and `s ≤ N`, from the square
`[0, s/4)²`. -/
private theorem ar_hw_lamRaw_ge (N : ℕ) [NeZero N] {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    (hsN : s ≤ N) :
    1 / 256 ≤ ∫ y in torusBox N, apertureRows_hw N R y * lamRaw N s y 0 := by
  have hR : 0 < R := lt_of_lt_of_le hs hsR
  set S : Set (ℝ × ℝ) := Set.Ico 0 (s / 4) ×ˢ Set.Ico 0 (s / 4) with hS
  have hSm : MeasurableSet S := measurableSet_Ico.prod measurableSet_Ico
  have hSB : S ⊆ torusBox N :=
    Set.prod_mono (Set.Ico_subset_Ico_right (by linarith))
      (Set.Ico_subset_Ico_right (by linarith))
  have hcont : Continuous fun y => apertureRows_hw N R y * lamRaw N s y 0 := by
    refine (ar_hw_cont N R).mul ?_
    have h := ar_lam_right N hs 0
    unfold sphereLam at h
    unfold lamRaw
    refine continuous_const.div ?_ fun x => by positivity
    have := ar_continuous_chordVec N
    fun_prop
  have hint : IntegrableOn (fun y => apertureRows_hw N R y * lamRaw N s y 0) (torusBox N) :=
    ar_integrableOn N hcont
  have h1 : ∫ y in S, apertureRows_hw N R y * lamRaw N s y 0 ≤
      ∫ y in torusBox N, apertureRows_hw N R y * lamRaw N s y 0 :=
    setIntegral_mono_set hint
      (ae_of_all _ fun y => mul_nonneg (ar_hw_nonneg N R y) (ar_lamRaw_nonneg N s y 0))
      (Eventually.of_forall hSB)
  have hvol : volume.real S = (s / 4) ^ 2 := by
    rw [hS, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ s / 4 - 0), sub_zero]
    ring
  have hpt : ∀ y ∈ S, 1 / (16 * s ^ 2) ≤ apertureRows_hw N R y * lamRaw N s y 0 := by
    intro y hy
    obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hy
    have e1 := ar_chordE_le N y.1
    have e2 := ar_chordE_le N y.2
    have q1 : y.1 ^ 2 ≤ (s / 4) ^ 2 := pow_le_pow_left₀ h10 h11.le 2
    have q2 : y.2 ^ 2 ≤ (s / 4) ^ 2 := pow_le_pow_left₀ h20 h21.le 2
    have hE0 : 0 ≤ ‖chordVec N y - chordVec N 0‖ ^ 2 := sq_nonneg _
    have hE : ‖chordVec N y - chordVec N 0‖ ^ 2 ≤ s ^ 2 := by
      rw [ar_chord_sq_zero]
      nlinarith
    set E := ‖chordVec N y - chordVec N 0‖ ^ 2 with hEdef
    have hs2 : 0 < s ^ 2 := by positivity
    have hR2 : 0 < R ^ 2 := by positivity
    have hsR2 : s ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hs.le hsR 2
    have hER : E / R ^ 2 ≤ 1 := by
      rw [div_le_one hR2]
      linarith
    have hEs : E / s ^ 2 ≤ 1 := by
      rw [div_le_one hs2]
      exact hE
    have hE0' : 0 ≤ E / R ^ 2 := by positivity
    have hE0'' : 0 ≤ E / s ^ 2 := by positivity
    have hh : 1 / 16 ≤ apertureRows_hw N R y := by
      unfold apertureRows_hw
      rw [← hEdef]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hl : 1 / s ^ 2 ≤ lamRaw N s y 0 := by
      unfold lamRaw
      rw [← hEdef]
      rw [div_le_div_iff₀ hs2 (by positivity)]
      have : (1 + E / s ^ 2) ^ 2 ≤ 4 := by nlinarith
      nlinarith
    calc 1 / (16 * s ^ 2) = 1 / 16 * (1 / s ^ 2) := by field_simp
      _ ≤ apertureRows_hw N R y * lamRaw N s y 0 :=
        mul_le_mul hh hl (by positivity) (ar_hw_nonneg N R y)
  have h2 := setIntegral_ge_of_const_le_real hSm (by
      rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hpt
    (hint.mono_set hSB)
  rw [hvol] at h2
  have : 1 / (16 * s ^ 2) * (s / 4) ^ 2 = 1 / 256 := by field_simp; ring
  linarith

/-- `𝒦 ≤ C 𝒦 ∗ g` for `𝒦 = K_{k+d,k}` and the density `g = λ_{R_g}` with `R_g ≤ R_{k+d}`
(§43.1.4); `C` is absolute. -/
theorem kerK_smooth :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (N : ℕ) [NeZero N] (k d : ℕ), 0 < d → (2 : ℝ) ^ (k + d) ≤ N →
      ∀ Rg : ℝ, 0 < Rg → Rg ≤ 2 ^ (k + d) → ∀ x z : ℝ × ℝ,
        kerK N k d x z ≤ Cs * ∫ y in torusBox N, kerK N k d x y * stageG N Rg (y - z) := by
  refine ⟨16384, by norm_num, ?_⟩
  intro N _ k d hd hN Rg hRg hRgR x z
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have eR : (2 : ℝ) ^ (k + (d + 1)) = 2 ^ (k + d + 1) := by rw [← add_assoc]
  rw [eR] at hN hRgR
  set R : ℝ := 2 ^ (k + d + 1) with hRdef
  have hRgN : Rg ≤ N := hRgR.trans hN
  simp_rw [← sphereLam_eq_stageG]
  set K := kerK N k (d + 1) with hK
  have hK0 : 0 ≤ K x z := ar_kerK_nonneg N k _ x z
  -- the shifted weight integrates against `λ_{R_g}(·, z)` to at least `1/16384`
  set G : ℝ × ℝ → ℝ := fun y => apertureRows_hw N R y * sphereLam N Rg y 0 with hG
  have hGc : Continuous G := (ar_hw_cont N R).mul (ar_lam_right N hRg 0)
  have hGshift : ∫ y in torusBox N, apertureRows_hw N R (y - z) * sphereLam N Rg y z =
      ∫ y in torusBox N, G y := by
    rw [← ar_box_shift N hGc
      (fun a b => by simp only [hG, apertureRows_hw, ar_chordVec_add_fst, ar_lam_per1])
      (fun a b => by simp only [hG, apertureRows_hw, ar_chordVec_add_snd, ar_lam_per2]) z]
    refine setIntegral_congr_fun (ar_measurableSet_box N) fun y _ => ?_
    simp only [hG]
    congr 1
    have := ar_lam_trans N Rg (y - z) 0 z
    rw [sub_add_cancel, zero_add] at this
    exact this
  have hGlow : 1 / 16384 ≤ ∫ y in torusBox N, G y := by
    have hc := ar_c_sq_ge N hRg
    have hl := ar_hw_lamRaw_ge N hRg hRgR hRgN
    have e : ∫ y in torusBox N, G y =
        sphereC N Rg ^ 2 * ∫ y in torusBox N, apertureRows_hw N R y * lamRaw N Rg y 0 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (ar_measurableSet_box N) fun y _ => ?_
      simp only [hG, sphereLam]
      ring
    rw [e]
    calc (1 : ℝ) / 16384 = 1 / 64 * (1 / 256) := by norm_num
      _ ≤ _ := mul_le_mul hc hl (by norm_num) (sq_nonneg _)
  have hlow : ∀ y, K x z * apertureRows_hw N R (y - z) ≤ K x y := fun y => ar_kerK_lower N k d x y z
  have hi1 : Integrable (fun y => K x z * (apertureRows_hw N R (y - z) * sphereLam N Rg y z))
      (volume.restrict (torusBox N)) :=
    ar_integrableOn N (continuous_const.mul
      (((ar_hw_cont N R).comp (continuous_id.sub continuous_const)).mul (ar_lam_right N hRg z)))
  have hi2 : Integrable (fun y => K x y * sphereLam N Rg y z) (volume.restrict (torusBox N)) :=
    ar_integrableOn N ((ar_kerK_left N k _ x).mul (ar_lam_right N hRg z))
  have hmain : K x z * (1 / 16384) ≤ ∫ y in torusBox N, K x y * sphereLam N Rg y z := by
    calc K x z * (1 / 16384) ≤ K x z * ∫ y in torusBox N, G y :=
          mul_le_mul_of_nonneg_left hGlow hK0
      _ = ∫ y in torusBox N, K x z * (apertureRows_hw N R (y - z) * sphereLam N Rg y z) := by
          rw [integral_const_mul, hGshift]
      _ ≤ ∫ y in torusBox N, K x y * sphereLam N Rg y z :=
          setIntegral_mono hi1 hi2 fun y => by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hlow y) (sphereLam_pos N hRg y z).le
  linarith

/-! ### The signed comparison and the squared rate -/

/-- (43.4) at any threshold `θ ∈ (0, 1]`, pointwise in the centre, with
`F_l^*` the part of `Z_l` over the rows with `e_j ≥ θR_l²`:
`𝒦 ∗ Z_k − Z_n ≤ 𝒦 ∗ F_k^* − F_n^* + C √θ P_n ∗ d_•`. -/
theorem signed_compare :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (W : Site N → Site N → ℝ), (∀ i k, 0 ≤ W i k) →
      ∀ k n : ℕ, k < n → (2 : ℝ) ^ n ≤ N → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ x : ℝ × ℝ,
      let hi := fun l : ℕ => Finset.univ.filter fun j =>
        θ * ((2 : ℝ) ^ l) ^ 2 ≤ rowEn W (siteVec N) j / wAlpha W j
      (∫ y in torusBox N, kerK N k (n - k) x y * testZ W Finset.univ k y) -
          testZ W Finset.univ n x ≤
        (∫ y in torusBox N, kerK N k (n - k) x y * testZ W (hi k) k y) - testZ W (hi n) n x +
          C * Real.sqrt θ * ∑ j, kerP N n x (siteEmb j) * rowEn W (siteVec N) j := by
  obtain ⟨C, hC, hP1⟩ := low_row_linear
  refine ⟨2 * C, by positivity, ?_⟩
  intro N _ W hW k n hkn hnN θ hθ hθ1 x hi
  set e : Site N → ℝ := fun j => rowEn W (siteVec N) j / wAlpha W j with he
  set Zx : Site N → ℝ := fun j => rowZ W (siteVec N) j with hZx
  set dd : Site N → ℝ := fun j => rowEn W (siteVec N) j with hdd
  set s := Real.sqrt θ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg θ
  have hkN : (2 : ℝ) ^ k ≤ N :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkn.le).trans hnN
  -- the low rows at scale `l`
  set low : ℕ → Site N → Prop := fun l j => ¬ (θ * ((2 : ℝ) ^ l) ^ 2 ≤ e j) with hlow
  have hsplit : ∀ (l : ℕ) (y : ℝ × ℝ), testZ W Finset.univ l y =
      testZ W (hi l) l y + testZ W (Finset.univ.filter (low l)) l y := by
    intro l y
    unfold testZ
    have hu : Continuous fun y' => ∑ i ∈ hi l, rowZ W (sphereTest N (2 ^ l) y') i :=
      continuous_finsetSum _ fun i _ => ar_rowZ_cont W _ i
    have hv : Continuous fun y' => ∑ i ∈ Finset.univ.filter (low l),
        rowZ W (sphereTest N (2 ^ l) y') i :=
      continuous_finsetSum _ fun i _ => ar_rowZ_cont W _ i
    rw [← ar_convPrev_add N hu hv l y]
    congr 1
    funext y'
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- (43.3) on the low rows
  have hP1l : ∀ l : ℕ, (2 : ℝ) ^ l ≤ N → ∀ (y : ℝ × ℝ) (j : Site N), low l j →
      |rowZ W (sphereTest N (2 ^ l) y) j - sphereLam N (2 ^ l) y (siteEmb j) * Zx j| ≤
        C * s * sphereLam N (2 ^ l) y (siteEmb j) * dd j := fun l hl y j hj =>
    hP1 N W hW _ (one_le_pow₀ (by norm_num)) hl θ hθ hθ1 y j (lt_of_not_ge hj)
  set a : Site N → ℝ := fun j => if low k j then Zx j + C * s * dd j else 0 with ha
  set b : Site N → ℝ := fun j => if low n j then Zx j - C * s * dd j else 0 with hb
  have hLk : ∀ y, testZ W (Finset.univ.filter (low k)) k y ≤
      ∑ j, kerP N k y (siteEmb j) * a j := by
    intro y
    have hR : (0 : ℝ) < 2 ^ k := by positivity
    rw [← ar_convPrev_lamsum]
    exact ar_convPrev_mono N (continuous_finsetSum _ fun i _ => ar_rowZ_cont W _ i)
      (continuous_finsetSum _ fun i _ => (ar_lam_right N hR _).mul continuous_const)
      (fun y' => (ar_low_sum W (low k) (hP1l k hkN) y').1) k y
  have hLn : ∑ j, kerP N n x (siteEmb j) * b j ≤
      testZ W (Finset.univ.filter (low n)) n x := by
    have hR : (0 : ℝ) < 2 ^ n := by positivity
    rw [← ar_convPrev_lamsum]
    exact ar_convPrev_mono N
      (continuous_finsetSum _ fun i _ => (ar_lam_right N hR _).mul continuous_const)
      (continuous_finsetSum _ fun i _ => ar_rowZ_cont W _ i)
      (fun y' => (ar_low_sum W (low n) (hP1l n hnN) y').2) n x
  have hKc : Continuous fun y => kerK N k (n - k) x y := ar_kerK_left N k _ x
  have hK0 : ∀ y, 0 ≤ kerK N k (n - k) x y := fun y => ar_kerK_nonneg N k _ x y
  have hKL : ∫ y in torusBox N, kerK N k (n - k) x y *
      testZ W (Finset.univ.filter (low k)) k y ≤ ∑ j, kerP N n x (siteEmb j) * a j := by
    have hv : Continuous fun y => ∑ j, kerP N k y (siteEmb j) * a j :=
      continuous_finsetSum _ fun j _ => (ar_kerP_right N k _).mul continuous_const
    calc ∫ y in torusBox N, kerK N k (n - k) x y * testZ W (Finset.univ.filter (low k)) k y
        ≤ ∫ y in torusBox N, kerK N k (n - k) x y * ∑ j, kerP N k y (siteEmb j) * a j :=
          setIntegral_mono (ar_integrableOn N (hKc.mul (ar_testZ_cont W _ k)))
            (ar_integrableOn N (hKc.mul hv))
            fun y => mul_le_mul_of_nonneg_left (hLk y) (hK0 y)
      _ = ∑ j, kerP N n x (siteEmb j) * a j := by
          simp_rw [Finset.mul_sum]
          have hint : ∀ j : Site N, Integrable
              (fun y => kerK N k (n - k) x y * (kerP N k y (siteEmb j) * a j))
              (volume.restrict (torusBox N)) := fun j =>
            ar_integrableOn N (hKc.mul ((ar_kerP_right N k _).mul continuous_const))
          rw [integral_finsetSum _ fun j _ => hint j]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [← mul_assoc]
          rw [integral_mul_const, kerK_kerP N hkn]
  have hKsplit : ∫ y in torusBox N, kerK N k (n - k) x y * testZ W Finset.univ k y =
      (∫ y in torusBox N, kerK N k (n - k) x y * testZ W (hi k) k y) +
        ∫ y in torusBox N, kerK N k (n - k) x y * testZ W (Finset.univ.filter (low k)) k y := by
    have i1 : Integrable (fun y => kerK N k (n - k) x y * testZ W (hi k) k y)
        (volume.restrict (torusBox N)) := ar_integrableOn N (hKc.mul (ar_testZ_cont W _ k))
    have i2 : Integrable (fun y => kerK N k (n - k) x y *
        testZ W (Finset.univ.filter (low k)) k y) (volume.restrict (torusBox N)) :=
      ar_integrableOn N (hKc.mul (ar_testZ_cont W _ k))
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun (ar_measurableSet_box N) fun y _ => ?_
    rw [hsplit k y, mul_add]
  have hab : (∑ j, kerP N n x (siteEmb j) * a j) - ∑ j, kerP N n x (siteEmb j) * b j ≤
      2 * C * s * ∑ j, kerP N n x (siteEmb j) * dd j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hP := ar_kerP_nonneg N n x (siteEmb j)
    have hZ : 0 ≤ Zx j := ar_rowZX_nonneg hW j
    have hd : 0 ≤ dd j := ar_rowEn_nonneg hW (siteVec N) j
    have hCs : 0 ≤ C * s * dd j := by positivity
    have hkn' : low k j → low n j := by
      intro h1 h2
      apply h1
      refine le_trans ?_ h2
      have : ((2 : ℝ) ^ k) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkn.le) 2
      exact mul_le_mul_of_nonneg_left this hθ.le
    rw [← mul_sub]
    have hcoef : a j - b j ≤ 2 * C * s * dd j := by
      simp only [ha, hb]
      split_ifs with h1 h2 h2
      · linarith
      · exact absurd (hkn' h1) h2
      · linarith
      · linarith
    calc kerP N n x (siteEmb j) * (a j - b j) ≤ kerP N n x (siteEmb j) * (2 * C * s * dd j) :=
          mul_le_mul_of_nonneg_left hcoef hP
      _ = 2 * C * s * (kerP N n x (siteEmb j) * dd j) := by ring
  rw [hKsplit, hsplit n x]
  linarith

/-- `λ_R ≤ 64/R²` for `0 < R ≤ N`. -/
private theorem ar_lam_le (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x y : ℝ × ℝ) :
    sphereLam N R x y ≤ 64 / R ^ 2 := by
  rw [sphereLam_eq_stageG]
  exact (stageG_density N hR hRN).le _

/-- The deterministic part of (43.6):
`P_{l−1} ∗ Σ_i d_i(f_{R_l,·})²/α_i ≤ 64 F_l^* + 64 θ P_l ∗ d_•`. -/
theorem sqrate_split {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (hW : ∀ i k, 0 ≤ W i k)
    (hsym : ∀ i k, W i k = W k i) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ N) {θ : ℝ} (hθ : 0 < θ)
    (x : ℝ × ℝ) :
    convPrev N l (fun y => ∑ i, rowEn W (sphereTest N (2 ^ l) y) i ^ 2 / wAlpha W i) x ≤
      64 * testZ W (Finset.univ.filter fun j =>
          θ * ((2 : ℝ) ^ l) ^ 2 ≤ rowEn W (siteVec N) j / wAlpha W j) l x +
        64 * θ * ∑ j, kerP N l x (siteEmb j) * rowEn W (siteVec N) j := by
  obtain ⟨C₀, -, hid⟩ := sphere_identities
  set R : ℝ := 2 ^ l with hRdef
  have hR : 0 < R := by positivity
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  set hiS := Finset.univ.filter fun j : Site N =>
    θ * R ^ 2 ≤ rowEn W (siteVec N) j / wAlpha W j with hhiS
  -- the pointwise bound
  have hpt : ∀ y, ∑ i, rowEn W (sphereTest N R y) i ^ 2 / wAlpha W i ≤
      64 * (∑ i ∈ hiS, rowZ W (sphereTest N R y) i) +
        64 * θ * ∑ i, rowEn W (sphereTest N R y) i := by
    intro y
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hE0 : 0 ≤ rowEn W (sphereTest N R y) i := ar_rowEn_nonneg hW (sphereTest N R y) i
    have hα0 : 0 ≤ wAlpha W i := Finset.sum_nonneg fun k _ => hW i k
    split_ifs with hhi
    · have h1 := sphere_centroid R hR y W hW i
      have h2 := sphere_c_sq_le N hR hl
      have hZ := ar_rowZ_nonneg hW (sphereTest N R y) i
      have : 4 * sphereC N R ^ 2 * rowZ W (sphereTest N R y) i ≤
          64 * rowZ W (sphereTest N R y) i := by nlinarith
      have : 0 ≤ 64 * θ * rowEn W (sphereTest N R y) i := by positivity
      linarith
    · rw [mul_zero, zero_add]
      rcases hα0.eq_or_lt with hα | hα
      · rw [← hα, div_zero]
        positivity
      · -- a low row: `d_i(f) ≤ 64 d_i/R²`
        have hdf : rowEn W (sphereTest N R y) i ≤ 64 / R ^ 2 * rowEn W (siteVec N) i := by
          unfold rowEn
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [(hid N R hR1 hl y i k).1]
          have hl1 := ar_lam_le N hR hl y (siteEmb i)
          have hl2 := ar_lam_le N hR hl y (siteEmb k)
          have hp1 := (sphereLam_pos N hR y (siteEmb i)).le
          have hp2 := (sphereLam_pos N hR y (siteEmb k)).le
          have hsq : Real.sqrt (sphereLam N R y (siteEmb i) * sphereLam N R y (siteEmb k)) ≤
              64 / R ^ 2 := by
            rw [Real.sqrt_le_left (by positivity), sq]
            exact mul_le_mul hl1 hl2 hp2 (by positivity)
          have := hW i k
          calc W i k * (‖siteVec N i - siteVec N k‖ ^ 2 *
                Real.sqrt (sphereLam N R y (siteEmb i) * sphereLam N R y (siteEmb k)))
              ≤ W i k * (‖siteVec N i - siteVec N k‖ ^ 2 * (64 / R ^ 2)) := by gcongr
            _ = 64 / R ^ 2 * (W i k * ‖siteVec N i - siteVec N k‖ ^ 2) := by ring
        have hlowi : rowEn W (siteVec N) i / wAlpha W i < θ * R ^ 2 := lt_of_not_ge hhi
        have hrat : rowEn W (sphereTest N R y) i / wAlpha W i ≤ 64 * θ := by
          rw [div_le_iff₀ hα]
          rw [div_lt_iff₀ hα] at hlowi
          have hR2 : 0 < R ^ 2 := by positivity
          calc rowEn W (sphereTest N R y) i ≤ 64 / R ^ 2 * rowEn W (siteVec N) i := hdf
            _ ≤ 64 / R ^ 2 * (θ * R ^ 2 * wAlpha W i) := by
                gcongr
            _ = 64 * θ * wAlpha W i := by field_simp
        calc rowEn W (sphereTest N R y) i ^ 2 / wAlpha W i
            = rowEn W (sphereTest N R y) i * (rowEn W (sphereTest N R y) i / wAlpha W i) := by
              ring
          _ ≤ rowEn W (sphereTest N R y) i * (64 * θ) := mul_le_mul_of_nonneg_left hrat hE0
          _ = 64 * θ * rowEn W (sphereTest N R y) i := by ring
  have hu : Continuous fun y => ∑ i, rowEn W (sphereTest N R y) i ^ 2 / wAlpha W i :=
    continuous_finsetSum _ fun i _ => ((ar_rowEn_cont W R i).pow 2).div_const _
  have hZc : Continuous fun y => ∑ i ∈ hiS, rowZ W (sphereTest N R y) i :=
    continuous_finsetSum _ fun i _ => ar_rowZ_cont W R i
  have hQc : Continuous fun y => ∑ i, rowEn W (sphereTest N R y) i :=
    continuous_finsetSum _ fun i _ => ar_rowEn_cont W R i
  have hmono : convPrev N l (fun y => ∑ i, rowEn W (sphereTest N R y) i ^ 2 / wAlpha W i) x ≤
      convPrev N l (fun y => 64 * (∑ i ∈ hiS, rowZ W (sphereTest N R y) i) +
        64 * θ * ∑ i, rowEn W (sphereTest N R y) i) x :=
    ar_convPrev_mono N hu ((hZc.const_mul 64).add (hQc.const_mul (64 * θ))) hpt l x
  have hlin := ar_convPrev_lin N hZc hQc 64 (64 * θ) l x
  rw [hlin] at hmono
  have hQ := (sphere_upper W hW hsym l x).2
  unfold testQ at hQ
  rw [← hRdef] at hQ
  unfold testZ
  have : 64 * θ * convPrev N l (fun y => ∑ i, rowEn W (sphereTest N (2 ^ l) y) i) x ≤
      64 * θ * ∑ j, kerP N l x (siteEmb j) * rowEn W (siteVec N) j :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  linarith

/-- The omitted low rows of §43.1.5: `e_j < θR²` gives `R² α_j q_j(R)² ≤ θ d_j`. -/
theorem low_row_crowd {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (hW : ∀ i k, 0 ≤ W i k)
    {R θ : ℝ} (hR : 0 < R) (j : Site N) (hlow : rowEn W (siteVec N) j / wAlpha W j < θ * R ^ 2) :
    R ^ 2 * wAlpha W j * rowQR W R j ^ 2 ≤ θ * rowEn W (siteVec N) j := by
  have hα0 : 0 ≤ wAlpha W j := Finset.sum_nonneg fun k _ => hW j k
  have hd0 : 0 ≤ rowEn W (siteVec N) j := ar_rowEn_nonneg hW (siteVec N) j
  have hR2 : 0 < R ^ 2 := by positivity
  rcases hα0.eq_or_lt with hα | hα
  · rw [← hα, div_zero] at hlow
    have hθ : 0 < θ := by
      by_contra h
      have h' := le_of_not_gt h
      nlinarith
    rw [← hα, mul_zero, zero_mul]
    positivity
  · have hq0 : 0 ≤ rowQR W R j := Finset.sum_nonneg fun k _ =>
      mul_nonneg (div_nonneg (hW j k) hα.le) (le_min zero_le_one (by positivity))
    have hq : rowQR W R j ≤ rowEn W (siteVec N) j / wAlpha W j / R ^ 2 := by
      unfold rowQR wP
      calc ∑ k, W j k / wAlpha W j * min 1 (‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2)
          ≤ ∑ k, W j k / wAlpha W j * (‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (min_le_right _ _)
              (div_nonneg (hW j k) hα.le)
        _ = rowEn W (siteVec N) j / wAlpha W j / R ^ 2 := by
            rw [rowEn, Finset.sum_div, Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
    set e := rowEn W (siteVec N) j / wAlpha W j with he
    have he0 : 0 ≤ e := div_nonneg hd0 hα.le
    have hde : rowEn W (siteVec N) j = e * wAlpha W j := by
      rw [he]
      field_simp
    calc R ^ 2 * wAlpha W j * rowQR W R j ^ 2
        ≤ R ^ 2 * wAlpha W j * (e / R ^ 2) ^ 2 := by
          gcongr
      _ = e / R ^ 2 * (e * wAlpha W j) := by
          field_simp
      _ ≤ θ * (e * wAlpha W j) := by
          gcongr
          rw [div_le_iff₀ hR2]
          exact hlow.le
      _ = θ * rowEn W (siteVec N) j := by rw [hde]

end Anderson2D.Variation
