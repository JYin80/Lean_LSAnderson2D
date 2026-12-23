module

public import Anderson2D.Profiles.Kernels

/-!
# The pairwise order of the sphere kernels, (42.10)

For `0 < a < R`, `λ_a * k_R ≥ λ_R * k_a` pointwise on the continuous torus, and the pairwise
nonnegativity of the differences `B_{n,m}` for the pair kernel `k_s`.
-/

@[expose] public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission

/-! ### The continuous torus: chord coordinates and translation invariance -/

/-- `(cos a − cos b)² + (sin a − sin b)² = (cos (a − b) − 1)² + sin² (a − b)`. -/
private theorem po_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

/-- `‖X_x − X_y‖² = ‖X_{x−y} − X_0‖²`. -/
private theorem po_chordVec_sub_sq (N : ℕ) (x y : ℝ × ℝ) :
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
  have e1 := po_chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := po_chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

/-- `X_x` is `N`-periodic in the first coordinate. -/
private theorem po_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `X_x` is `N`-periodic in the second coordinate. -/
private theorem po_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem po_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

/-- The integral of a `T`-periodic function over `[0, T)` is translation invariant. -/
private theorem po_ico_shift {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (t - c) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hg.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

/-- The integral of a `T`-periodic function over `[0, T)` is reflection invariant. -/
private theorem po_ico_reflect {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (c - t) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_left]
  have h := hg.intervalIntegral_add_eq (c - T) 0
  rw [zero_add] at h
  rw [show c - 0 = c - T + T by ring]
  exact h

private theorem po_integrableOn (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

/-- The integral over `[0, N)²` of a continuous function, `N`-periodic in each coordinate, is
translation invariant. -/
private theorem po_box_shift (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h1 : ∀ a b, f (a + N, b) = f (a, b)) (h2 : ∀ a b, f (a, b + N) = f (a, b))
    (y : ℝ × ℝ) : ∫ x in torusBox N, f (x - y) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (x - y)) (torusBox N) :=
    po_integrableOn N (by fun_prop)
  have i2 := po_integrableOn N hf
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a - y.1, b) := by
        congr 1
        funext a
        exact po_ico_shift hN (fun b => f (a - y.1, b)) (fun b => h2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) :=
        po_ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b))
          (fun a => by simp only [h1]) y.1

/-- The integral over `[0, N)²` of a continuous function, `N`-periodic in each coordinate, is
invariant under the reflection `x ↦ c − x`. -/
private theorem po_box_reflect (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h1 : ∀ a b, f (a + N, b) = f (a, b)) (h2 : ∀ a b, f (a, b + N) = f (a, b))
    (c : ℝ × ℝ) : ∫ x in torusBox N, f (c - x) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (c - x)) (torusBox N) :=
    po_integrableOn N (by fun_prop)
  have i2 := po_integrableOn N hf
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (c - (a, b))
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (c.1 - a, b) := by
        congr 1
        funext a
        exact po_ico_reflect hN (fun b => f (c.1 - a, b)) (fun b => h2 _ b) c.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) :=
        po_ico_reflect hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b))
          (fun a => by simp only [h1]) c.1

/-- `[0, N)²` and the closed square `Icc 0 N ×ˢ Icc 0 N` agree up to a null set. -/
private theorem po_box_ae (N : ℕ) :
    torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
  rw [torusBox, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

/-- A parametric integral over `[0, N)²` of a jointly continuous integrand is continuous. -/
private theorem po_continuous_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (N : ℕ) {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set (po_box_ae N)
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_Icc)

/-- Fubini on `[0, N)² × [0, N)²` for a jointly continuous integrand. -/
private theorem po_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : IsCompact ((Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) ×ˢ
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  exact (hF.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))

/-! ### The densities `λ_s` and the convolutions of §42.2.1 -/

private theorem po_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have hc := po_continuous_chordVec N
  refine continuous_const.mul (continuous_const.div ?_ fun p => ?_)
  · fun_prop
  · have : 0 < 1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2 := by positivity
    positivity

private theorem po_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (po_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem po_lam_left (N : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ × ℝ) :
    Continuous fun y => sphereLam N s x y :=
  po_lam_cont' N hs continuous_const continuous_id

private theorem po_lam_right (N : ℕ) {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) :
    Continuous fun y => sphereLam N s y z :=
  po_lam_cont' N hs continuous_id continuous_const

/-- `λ_s(x, y)` depends only on the chord distance `‖X_x − X_y‖`. -/
private theorem po_lam_congr (N : ℕ) (s : ℝ) {x y x' y' : ℝ × ℝ}
    (h : ‖chordVec N x - chordVec N y‖ ^ 2 = ‖chordVec N x' - chordVec N y'‖ ^ 2) :
    sphereLam N s x y = sphereLam N s x' y' := by
  simp only [sphereLam, lamRaw, h]

private theorem po_measurableSet_box (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- `λ_a * λ_b = λ_b * λ_a` as two-point densities: convolution on the torus is commutative. -/
private theorem po_kernel_comm (N : ℕ) [NeZero N] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x z : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N a x y * sphereLam N b y z =
      ∫ y in torusBox N, sphereLam N b x y * sphereLam N a y z := by
  have hf : Continuous fun y => sphereLam N a x y * sphereLam N b y z :=
    (po_lam_left N ha x).mul (po_lam_right N hb z)
  have hr := po_box_reflect N hf
    (fun c d => by simp only [sphereLam, lamRaw, po_chordVec_add_fst])
    (fun c d => by simp only [sphereLam, lamRaw, po_chordVec_add_snd]) (x + z)
  rw [← hr]
  refine setIntegral_congr_fun (po_measurableSet_box N) fun y _ => ?_
  rw [mul_comm]
  congr 1
  · apply po_lam_congr
    rw [po_chordVec_sub_sq N (x + z - y) z, po_chordVec_sub_sq N x y]
    congr 4
    abel
  · apply po_lam_congr
    rw [po_chordVec_sub_sq N x (x + z - y), po_chordVec_sub_sq N y z]
    congr 4
    abel

/-- The convolution `Λ_s u(x) = ∫_y λ_s(x, y) u(y)` over `[0, N)²`. -/
def pair_lamOp (N : ℕ) (s : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ y in torusBox N, sphereLam N s x y * u y

private theorem po_lamOp_cont (N : ℕ) {s : ℝ} (hs : 0 < s) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : Continuous (pair_lamOp N s u) :=
  po_continuous_param N (f := fun x y => sphereLam N s x y * u y)
    ((po_lam_cont N hs).mul (hu.comp continuous_snd))

/-- Fubini for a kernel composition: `∫_y (∫_w ψ(w) K(w, y)) u(y) = ∫_w ψ(w) ∫_y K(w, y) u(y)`. -/
private theorem po_fubini (N : ℕ) {ψ u : ℝ × ℝ → ℝ} {K : ℝ × ℝ → ℝ × ℝ → ℝ}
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
  exact (po_swap N (F := fun w y => ψ w * (K w y * u y))
    ((hψ.comp continuous_fst).mul (hK.mul (hu.comp continuous_snd)))).symm

private theorem po_lamOp_comm (N : ℕ) [NeZero N] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℝ × ℝ → ℝ} (hu : Continuous u) :
    pair_lamOp N a (pair_lamOp N b u) = pair_lamOp N b (pair_lamOp N a u) := by
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ x, pair_lamOp N a (pair_lamOp N b u) x =
      ∫ z in torusBox N, (∫ y in torusBox N, sphereLam N a x y * sphereLam N b y z) * u z := by
    intro a b ha hb x
    unfold pair_lamOp
    exact (po_fubini N (po_lam_left N ha x) hu
      (K := fun y z => sphereLam N b y z) (po_lam_cont N hb)).symm
  funext x
  rw [key ha hb, key hb ha]
  simp_rw [po_kernel_comm N ha hb x]

private theorem po_lamOp_mono (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) {u v : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ y, u y ≤ v y) (x : ℝ × ℝ) :
    pair_lamOp N s u x ≤ pair_lamOp N s v x := by
  have hl : Continuous fun y => sphereLam N s x y := po_lam_left N hs x
  exact setIntegral_mono (po_integrableOn N (hl.mul hu)) (po_integrableOn N (hl.mul hv))
    fun y => mul_le_mul_of_nonneg_left (h y) (sphereLam_pos N hs x y).le

/-! ### The kernels `P_n` and `K_{n,m}` as iterated convolutions -/

private theorem po_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact po_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine po_continuous_param N 
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      po_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop)
        (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

/-- `P_n * u = Λ_{2^n} (P_{n−1} * u)`. -/
private theorem po_convPrev_succ (N : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    convPrev N (n + 1) u = pair_lamOp N (2 ^ n) (convPrev N n u) := by
  funext x
  cases n with
  | zero => simp only [convPrev, kerP, pair_lamOp, pow_zero]
  | succ k =>
    change ∫ y in torusBox N, kerP N (k + 1) x y * u y =
      ∫ w in torusBox N, sphereLam N (2 ^ (k + 1)) x w * ∫ y in torusBox N, kerP N k w y * u y
    simp only [kerP]
    exact po_fubini N (po_lam_left N (by positivity) x) hu
      (po_kerP_cont N k)

private theorem po_convPrev_cont (N : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    Continuous (convPrev N n u) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [po_convPrev_succ N hu n]
    exact po_lamOp_cont N (by positivity) ih

private theorem po_convPrev_comm (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) (n : ℕ) :
    convPrev N n (pair_lamOp N s u) = pair_lamOp N s (convPrev N n u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [po_convPrev_succ N (po_lamOp_cont N hs hu) n, po_convPrev_succ N hu n, ih,
      po_lamOp_comm N (by positivity) hs (po_convPrev_cont N hu n)]

private theorem po_convPrev_mono (N : ℕ) [NeZero N] {u v : ℝ × ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (h : ∀ y, u y ≤ v y) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n u x ≤ convPrev N n v x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [po_convPrev_succ N hu n, po_convPrev_succ N hv n]
    exact po_lamOp_mono N (by positivity) (po_convPrev_cont N hu n) (po_convPrev_cont N hv n) ih x

/-- `K_{m+k,m}` as an operator: `Λ_{2^{m+k}} ⋯ Λ_{2^{m+1}}`, the identity for `k = 0`. -/
def pair_kkOp (N : ℕ) (m : ℕ) : ℕ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | 0 => fun u => u
  | k + 1 => fun u => pair_lamOp N (2 ^ (m + k + 1)) (pair_kkOp N m k u)

private theorem po_kerK_cont (N : ℕ) (m k : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerK N m (k + 1) p.1 p.2 := by
  induction k with
  | zero => exact po_lam_cont N (by positivity)
  | succ k ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (m + k + 2)) p.1 y * kerK N m (k + 1) y p.2
    refine po_continuous_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y =>
        sphereLam N (2 ^ (m + k + 2)) p.1 y * kerK N m (k + 1) y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (m + k + 2)) q.1.1 q.2 :=
      po_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop)
        (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerK N m (k + 1) q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem po_kerK_op (N : ℕ) {v : ℝ × ℝ → ℝ} (hv : Continuous v) (m k : ℕ) (x : ℝ × ℝ) :
    ∫ y in torusBox N, kerK N m (k + 1) x y * v y = pair_kkOp N m (k + 1) v x := by
  induction k generalizing x with
  | zero => simp only [kerK, pair_kkOp, pair_lamOp, add_zero]
  | succ k ih =>
    change ∫ y in torusBox N, (∫ w in torusBox N, sphereLam N (2 ^ (m + k + 2)) x w *
        kerK N m (k + 1) w y) * v y =
      ∫ w in torusBox N, sphereLam N (2 ^ (m + (k + 1) + 1)) x w * pair_kkOp N m (k + 1) v w
    refine (po_fubini N (po_lam_left N (by positivity) x) hv (po_kerK_cont N m k)).trans ?_
    simp_rw [ih, show m + (k + 1) + 1 = m + k + 2 by omega]

private theorem po_kkOp_cont (N : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) (m k : ℕ) :
    Continuous (pair_kkOp N m k u) := by
  induction k with
  | zero => exact hu
  | succ k ih => exact po_lamOp_cont N (by positivity) ih

private theorem po_kkOp_comm (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) (m k : ℕ) :
    pair_kkOp N m k (pair_lamOp N s u) = pair_lamOp N s (pair_kkOp N m k u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change pair_lamOp N (2 ^ (m + k + 1)) (pair_kkOp N m k (pair_lamOp N s u)) =
      pair_lamOp N s (pair_lamOp N (2 ^ (m + k + 1)) (pair_kkOp N m k u))
    rw [ih, po_lamOp_comm N (by positivity) hs (po_kkOp_cont N hu m k)]

private theorem po_kkOp_mono (N : ℕ) [NeZero N] {u v : ℝ × ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (h : ∀ y, u y ≤ v y) (m k : ℕ) (x : ℝ × ℝ) :
    pair_kkOp N m k u x ≤ pair_kkOp N m k v x := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    exact po_lamOp_mono N (by positivity) (po_kkOp_cont N hu m k) (po_kkOp_cont N hv m k) ih x

/-- `P_{m+k} * u = K_{m+k,m} * (P_m * u)`. -/
private theorem po_convPrev_split (N : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) (m k : ℕ) :
    convPrev N (m + 1 + k) u = pair_kkOp N m k (convPrev N (m + 1) u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show m + 1 + (k + 1) = m + 1 + k + 1 by omega, po_convPrev_succ N hu, ih,
      show m + 1 + k = m + k + 1 by omega]
    rfl

private theorem po_kSph_cont (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (i j : Site N) :
    Continuous fun y => kSph N s y i j := by
  unfold kSph
  exact continuous_const.mul (Real.continuous_sqrt.comp
    ((po_lam_right N hs _).mul (po_lam_right N hs _)))

/-! ### The angular integrals of the proof of (42.10) -/

/-- The angle `2π u / N` of a coordinate `u` on the circle of length `N`. -/
def pair_ang (N : ℕ) (u : ℝ) : ℝ := 2 * Real.pi * u / N

private theorem po_ang_cont (N : ℕ) : Continuous (pair_ang N) := by
  unfold pair_ang
  fun_prop

private theorem po_ang_add (N : ℕ) [NeZero N] (u : ℝ) :
    pair_ang N (u + N) = pair_ang N u + 2 * Real.pi := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold pair_ang
  field_simp

private theorem po_ang_sub (N : ℕ) (u c : ℝ) :
    pair_ang N (u - c) = pair_ang N u - pair_ang N c := by
  unfold pair_ang
  ring

private theorem po_ang_half (N : ℕ) [NeZero N] : pair_ang N ((N : ℝ) / 2) = Real.pi := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold pair_ang
  field_simp

private theorem po_ang_inv (N : ℕ) [NeZero N] (φ : ℝ) :
    pair_ang N (φ * N / (2 * Real.pi)) = φ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold pair_ang
  field_simp

/-- The exponential `exp(r₁ cos θ₁ + r₂ cos θ₂)` on the torus. -/
def pair_expF (N : ℕ) (r₁ r₂ : ℝ) (y : ℝ × ℝ) : ℝ :=
  Real.exp (r₁ * Real.cos (pair_ang N y.1) + r₂ * Real.cos (pair_ang N y.2))

/-- `∫ cosh(r₁ cos θ₁) cosh(r₂ cos θ₂)`, the product of the two angular integrals `I₀`. -/
def pair_gam (N : ℕ) (r₁ r₂ : ℝ) : ℝ :=
  ∫ y in torusBox N,
    Real.cosh (r₁ * Real.cos (pair_ang N y.1)) * Real.cosh (r₂ * Real.cos (pair_ang N y.2))

private theorem po_expF_cont (N : ℕ) (r₁ r₂ : ℝ) : Continuous (pair_expF N r₁ r₂) := by
  have := po_ang_cont N
  unfold pair_expF
  fun_prop

private theorem po_expF_shift (N : ℕ) [NeZero N] (r₁ r₂ : ℝ) (c : ℝ × ℝ) :
    ∫ y in torusBox N, pair_expF N r₁ r₂ (y - c) = ∫ y in torusBox N, pair_expF N r₁ r₂ y :=
  po_box_shift N (po_expF_cont N r₁ r₂)
    (fun a b => by simp only [pair_expF, po_ang_add, Real.cos_add_two_pi])
    (fun a b => by simp only [pair_expF, po_ang_add, Real.cos_add_two_pi]) c

private theorem po_expF_neg₁ (N : ℕ) [NeZero N] (r₁ r₂ : ℝ) :
    ∫ y in torusBox N, pair_expF N (-r₁) r₂ y = ∫ y in torusBox N, pair_expF N r₁ r₂ y := by
  rw [← po_expF_shift N r₁ r₂ ((N : ℝ) / 2, 0)]
  refine setIntegral_congr_fun (po_measurableSet_box N) fun y _ => ?_
  simp only [pair_expF, Prod.fst_sub, Prod.snd_sub, sub_zero, po_ang_sub, po_ang_half,
    Real.cos_sub_pi]
  ring_nf

private theorem po_expF_neg₂ (N : ℕ) [NeZero N] (r₁ r₂ : ℝ) :
    ∫ y in torusBox N, pair_expF N r₁ (-r₂) y = ∫ y in torusBox N, pair_expF N r₁ r₂ y := by
  rw [← po_expF_shift N r₁ r₂ (0, (N : ℝ) / 2)]
  refine setIntegral_congr_fun (po_measurableSet_box N) fun y _ => ?_
  simp only [pair_expF, Prod.fst_sub, Prod.snd_sub, sub_zero, po_ang_sub, po_ang_half,
    Real.cos_sub_pi]
  ring_nf

private theorem po_expF_gam (N : ℕ) [NeZero N] (r₁ r₂ : ℝ) :
    ∫ y in torusBox N, pair_expF N r₁ r₂ y = pair_gam N r₁ r₂ := by
  have e1 := po_expF_neg₁ N r₁ r₂
  have e2 := po_expF_neg₂ N r₁ r₂
  have e3 := po_expF_neg₂ N (-r₁) r₂
  have hi : ∀ a b : ℝ, IntegrableOn (pair_expF N a b) (torusBox N) :=
    fun a b => po_integrableOn N (po_expF_cont N a b)
  have hpt : ∀ y : ℝ × ℝ, Real.cosh (r₁ * Real.cos (pair_ang N y.1)) *
      Real.cosh (r₂ * Real.cos (pair_ang N y.2)) =
        (1 / 4) * (((pair_expF N r₁ r₂ y + pair_expF N (-r₁) r₂ y) +
        pair_expF N r₁ (-r₂) y) + pair_expF N (-r₁) (-r₂) y) := by
    intro y
    simp only [pair_expF, Real.cosh_eq, neg_mul, Real.exp_add, Real.exp_neg]
    ring
  unfold pair_gam
  simp_rw [hpt]
  have i2 : IntegrableOn (fun y => pair_expF N r₁ r₂ y + pair_expF N (-r₁) r₂ y) (torusBox N) :=
    (hi _ _).add (hi _ _)
  have i3 : IntegrableOn
      (fun y => pair_expF N r₁ r₂ y + pair_expF N (-r₁) r₂ y + pair_expF N r₁ (-r₂) y)
      (torusBox N) := i2.add (hi _ _)
  rw [integral_const_mul, integral_add i3 (hi _ _), integral_add i2 (hi _ _),
    integral_add (hi _ _) (hi _ _), e1, e2, e3, e1]
  ring

private theorem po_cosh_le {x y : ℝ} (h : |x| ≤ |y|) : Real.cosh x ≤ Real.cosh y := by
  rw [← Real.cosh_abs x, ← Real.cosh_abs y, Real.cosh_eq, Real.cosh_eq]
  have e1 : Real.exp |x| ≤ Real.exp |y| := Real.exp_le_exp.mpr h
  have e2 : Real.exp (-|x|) * Real.exp |x| = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp (-|y|) * Real.exp |y| = 1 := by rw [← Real.exp_add]; simp
  have f1 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
  have f2 : Real.exp (-|y|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg y))
  have key : Real.exp |y| + Real.exp (-|y|) - (Real.exp |x| + Real.exp (-|x|)) =
      (Real.exp |y| - Real.exp |x|) * (1 - Real.exp (-|x|) * Real.exp (-|y|)) := by
    linear_combination (-Real.exp (-|y|)) * e2 + Real.exp (-|x|) * e3
  have hn : 0 ≤ (Real.exp |y| - Real.exp |x|) * (1 - Real.exp (-|x|) * Real.exp (-|y|)) :=
    mul_nonneg (sub_nonneg.mpr e1) (sub_nonneg.mpr
      (by nlinarith [Real.exp_pos (-|x|), Real.exp_pos (-|y|)]))
  linarith

private theorem po_gam_mono (N : ℕ) {r₁ r₂ r₁' r₂' : ℝ} (h₁ : |r₁| ≤ |r₁'|) (h₂ : |r₂| ≤ |r₂'|) :
    pair_gam N r₁ r₂ ≤ pair_gam N r₁' r₂' := by
  have := po_ang_cont N
  unfold pair_gam
  refine setIntegral_mono (po_integrableOn N (by fun_prop)) (po_integrableOn N (by fun_prop))
    fun y => ?_
  have c1 : Real.cosh (r₁ * Real.cos (pair_ang N y.1)) ≤
      Real.cosh (r₁' * Real.cos (pair_ang N y.1)) :=
    po_cosh_le (by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
  have c2 : Real.cosh (r₂ * Real.cos (pair_ang N y.2)) ≤
      Real.cosh (r₂' * Real.cos (pair_ang N y.2)) :=
    po_cosh_le (by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
  exact mul_le_mul c1 c2 (Real.cosh_pos _).le (Real.cosh_pos _).le

/-- Polar form: `A cos θ + B sin θ = √(A² + B²) cos (θ − φ)`. -/
private theorem po_polar (A B : ℝ) : ∃ φ : ℝ, ∀ θ : ℝ,
    A * Real.cos θ + B * Real.sin θ = Real.sqrt (A ^ 2 + B ^ 2) * Real.cos (θ - φ) := by
  refine ⟨Complex.arg ⟨A, B⟩, fun θ => ?_⟩
  have h1 := Complex.norm_mul_cos_arg (⟨A, B⟩ : ℂ)
  have h2 := Complex.norm_mul_sin_arg (⟨A, B⟩ : ℂ)
  have hn : ‖(⟨A, B⟩ : ℂ)‖ = Real.sqrt (A ^ 2 + B ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _
  rw [Real.cos_sub, ← hn]
  linear_combination (-Real.cos θ) * h1 + (-Real.sin θ) * h2

/-- The angular integral of `exp` of a trigonometric polynomial of degree one in each coordinate
depends only on the two moduli. -/
private theorem po_rot (N : ℕ) [NeZero N] (A₁ B₁ A₂ B₂ : ℝ) :
    ∫ y in torusBox N, Real.exp ((A₁ * Real.cos (pair_ang N y.1) + B₁ * Real.sin (pair_ang N y.1)) +
      (A₂ * Real.cos (pair_ang N y.2) + B₂ * Real.sin (pair_ang N y.2))) =
    pair_gam N (Real.sqrt (A₁ ^ 2 + B₁ ^ 2)) (Real.sqrt (A₂ ^ 2 + B₂ ^ 2)) := by
  obtain ⟨φ₁, h₁⟩ := po_polar A₁ B₁
  obtain ⟨φ₂, h₂⟩ := po_polar A₂ B₂
  have hc : ∀ y : ℝ × ℝ,
      Real.exp ((A₁ * Real.cos (pair_ang N y.1) + B₁ * Real.sin (pair_ang N y.1)) +
      (A₂ * Real.cos (pair_ang N y.2) + B₂ * Real.sin (pair_ang N y.2))) =
      pair_expF N (Real.sqrt (A₁ ^ 2 + B₁ ^ 2)) (Real.sqrt (A₂ ^ 2 + B₂ ^ 2))
        (y - (φ₁ * N / (2 * Real.pi), φ₂ * N / (2 * Real.pi))) := by
    intro y
    simp only [h₁, h₂, pair_expF, Prod.fst_sub, Prod.snd_sub, po_ang_sub, po_ang_inv]
  simp_rw [hc]
  rw [po_expF_shift, po_expF_gam]

/-! ### The Laplace integrand `𝒞` and its monotonicity under the interchange -/

/-- The squared chord distance `r_pq² = ‖X_p − X_q‖²`. -/
def pair_dq (N : ℕ) (p q : ℝ × ℝ) : ℝ := ‖chordVec N p - chordVec N q‖ ^ 2

private theorem po_dq_expand (N : ℕ) (p q : ℝ × ℝ) :
    pair_dq N p q = ((N : ℝ) / Real.pi) ^ 2 *
      ((Real.cos (pair_ang N p.1) - Real.cos (pair_ang N q.1)) ^ 2 +
        (Real.sin (pair_ang N p.1) - Real.sin (pair_ang N q.1)) ^ 2 +
        (Real.cos (pair_ang N p.2) - Real.cos (pair_ang N q.2)) ^ 2 +
        (Real.sin (pair_ang N p.2) - Real.sin (pair_ang N q.2)) ^ 2) := by
  simp only [pair_dq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec, pair_ang]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem po_dq_cont (N : ℕ) : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => pair_dq N p.1 p.2 := by
  have := po_continuous_chordVec N
  unfold pair_dq
  fun_prop

private theorem po_dq_nonneg (N : ℕ) (p q : ℝ × ℝ) : 0 ≤ pair_dq N p q := by
  unfold pair_dq
  positivity

/-- The coefficient `2(N/π)² (s f(θ_u) + t (τ f(θ_v) + (1 − τ) f(θ_w)))` of the angular
exponent, for `f = cos, sin`. -/
def pair_coef (N : ℕ) (f : ℝ → ℝ) (u v w s t τ : ℝ) : ℝ :=
  2 * ((N : ℝ) / Real.pi) ^ 2 *
    (s * f (pair_ang N u) + t * (τ * f (pair_ang N v) + (1 - τ) * f (pair_ang N w)))

/-- The exponent of `𝒞`: `−(s r_xy² + t (τ r_yp² + (1 − τ) r_yq²))` as a trigonometric polynomial
in the two angles of `y`. -/
private theorem po_expo (N : ℕ) (x p q y : ℝ × ℝ) (s t τ : ℝ) :
    -(s * pair_dq N x y + t * (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) =
      -(4 * ((N : ℝ) / Real.pi) ^ 2 * (s + t)) +
      ((pair_coef N Real.cos x.1 p.1 q.1 s t τ * Real.cos (pair_ang N y.1) +
          pair_coef N Real.sin x.1 p.1 q.1 s t τ * Real.sin (pair_ang N y.1)) +
        (pair_coef N Real.cos x.2 p.2 q.2 s t τ * Real.cos (pair_ang N y.2) +
          pair_coef N Real.sin x.2 p.2 q.2 s t τ * Real.sin (pair_ang N y.2))) := by
  rw [po_dq_expand N x y, po_dq_expand N y p, po_dq_expand N y q]
  unfold pair_coef
  have hx1 := Real.sin_sq_add_cos_sq (pair_ang N x.1)
  have hx2 := Real.sin_sq_add_cos_sq (pair_ang N x.2)
  have hy1 := Real.sin_sq_add_cos_sq (pair_ang N y.1)
  have hy2 := Real.sin_sq_add_cos_sq (pair_ang N y.2)
  have hp1 := Real.sin_sq_add_cos_sq (pair_ang N p.1)
  have hp2 := Real.sin_sq_add_cos_sq (pair_ang N p.2)
  have hq1 := Real.sin_sq_add_cos_sq (pair_ang N q.1)
  have hq2 := Real.sin_sq_add_cos_sq (pair_ang N q.2)
  set κ := ((N : ℝ) / Real.pi) ^ 2
  linear_combination (-κ * s) * hx1 + (-κ * s) * hx2 + (-κ * (s + t)) * hy1 +
    (-κ * (s + t)) * hy2 + (-κ * t * τ) * hp1 + (-κ * t * τ) * hp2 +
    (-κ * t * (1 - τ)) * hq1 + (-κ * t * (1 - τ)) * hq2

/-- The squared modulus `|s z_u + t w|²` does not decrease under `s ↔ t` when `s ≥ t ≥ 0`:
the difference is `(2κ)² (s² − t²) τ(1 − τ) |z_v − z_w|²`. -/
private theorem po_coef_le (N : ℕ) (u v w : ℝ) {s t τ : ℝ} (hst : t ≤ s) (ht : 0 ≤ t)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    pair_coef N Real.cos u v w t s τ ^ 2 + pair_coef N Real.sin u v w t s τ ^ 2 ≤
      pair_coef N Real.cos u v w s t τ ^ 2 + pair_coef N Real.sin u v w s t τ ^ 2 := by
  unfold pair_coef
  have hu := Real.sin_sq_add_cos_sq (pair_ang N u)
  have hv := Real.sin_sq_add_cos_sq (pair_ang N v)
  have hw := Real.sin_sq_add_cos_sq (pair_ang N w)
  set κ := ((N : ℝ) / Real.pi) ^ 2
  set cu := Real.cos (pair_ang N u)
  set su := Real.sin (pair_ang N u)
  set cv := Real.cos (pair_ang N v)
  set sv := Real.sin (pair_ang N v)
  set cw := Real.cos (pair_ang N w)
  set sw := Real.sin (pair_ang N w)
  have key : (2 * κ * (s * cu + t * (τ * cv + (1 - τ) * cw))) ^ 2 +
      (2 * κ * (s * su + t * (τ * sv + (1 - τ) * sw))) ^ 2 -
      ((2 * κ * (t * cu + s * (τ * cv + (1 - τ) * cw))) ^ 2 +
        (2 * κ * (t * su + s * (τ * sv + (1 - τ) * sw))) ^ 2) =
      4 * κ ^ 2 * (s ^ 2 - t ^ 2) * τ * (1 - τ) * ((cv - cw) ^ 2 + (sv - sw) ^ 2) := by
    linear_combination (4 * κ ^ 2 * (s ^ 2 - t ^ 2)) * hu -
      (4 * κ ^ 2 * (s ^ 2 - t ^ 2) * τ) * hv - (4 * κ ^ 2 * (s ^ 2 - t ^ 2) * (1 - τ)) * hw
  have h1 : 0 ≤ s ^ 2 - t ^ 2 := by nlinarith
  have hn : 0 ≤ 4 * κ ^ 2 * (s ^ 2 - t ^ 2) * τ * (1 - τ) * ((cv - cw) ^ 2 + (sv - sw) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h1) hτ0)
      (sub_nonneg.mpr hτ1)) (by positivity)
  linarith

/-- The Laplace integrand `𝒞(s, t) = ∫_y e^{−s r_xy² − t (τ r_yp² + (1 − τ) r_yq²)}`. -/
def pair_lapC (N : ℕ) (x p q : ℝ × ℝ) (τ s t : ℝ) : ℝ :=
  ∫ y in torusBox N,
    Real.exp (-(s * pair_dq N x y + t * (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)))

/-- `𝒞(s, t) = V e^{−2β} I₀ I₀`: the angular factorization. -/
private theorem po_lapC_eq (N : ℕ) [NeZero N] (x p q : ℝ × ℝ) (τ s t : ℝ) :
    pair_lapC N x p q τ s t = Real.exp (-(4 * ((N : ℝ) / Real.pi) ^ 2 * (s + t))) *
      pair_gam N (Real.sqrt (pair_coef N Real.cos x.1 p.1 q.1 s t τ ^ 2 +
          pair_coef N Real.sin x.1 p.1 q.1 s t τ ^ 2))
        (Real.sqrt (pair_coef N Real.cos x.2 p.2 q.2 s t τ ^ 2 +
          pair_coef N Real.sin x.2 p.2 q.2 s t τ ^ 2)) := by
  unfold pair_lapC
  simp_rw [po_expo N x p q _ s t τ, Real.exp_add (-(4 * ((N : ℝ) / Real.pi) ^ 2 * (s + t)))]
  rw [integral_const_mul, po_rot]

/-- `𝒞(s, t) ≥ 𝒞(t, s)` for `s ≥ t ≥ 0`: the claim of (42.10) on `𝒞(u) ≥ 𝒞(1 − u)`. -/
private theorem po_lapC_mono (N : ℕ) [NeZero N] (x p q : ℝ × ℝ) {τ s t : ℝ} (hst : t ≤ s)
    (ht : 0 ≤ t) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    pair_lapC N x p q τ t s ≤ pair_lapC N x p q τ s t := by
  rw [po_lapC_eq, po_lapC_eq, add_comm t s]
  refine mul_le_mul_of_nonneg_left (po_gam_mono N ?_ ?_) (Real.exp_pos _).le
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (po_coef_le N _ _ _ hst ht hτ0 hτ1)
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (po_coef_le N _ _ _ hst ht hτ0 hτ1)

/-! ### The Laplace and Feynman representations -/

/-- A nonnegative function with positive Bochner integral has the corresponding finite
lower integral. -/
private theorem po_lint_of_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {c : ℝ} (hc : 0 < c) (hf : 0 ≤ᵐ[μ] f) (hm : AEStronglyMeasurable f μ)
    (h : ∫ a, f a ∂μ = c) : ∫⁻ a, ENNReal.ofReal (f a) ∂μ = ENNReal.ofReal c := by
  have h' := integral_eq_lintegral_of_nonneg_ae hf hm
  rw [h] at h'
  have hne : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≠ ∞ := by
    intro hinf
    rw [hinf, ENNReal.toReal_top] at h'
    exact hc.ne' h'
  rw [← ENNReal.ofReal_toReal hne, ← h']

/-- `z^{−2} = ∫_0^∞ s e^{−sz} ds` for `z > 0`. -/
private theorem po_laplace {z : ℝ} (hz : 0 < z) :
    ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(s * z)) = (z ^ 2)⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := z) two_pos hz
  have hG : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one]
  rw [hG, mul_one, Real.rpow_two, one_div, inv_pow] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm z s]

private theorem po_laplace_l {z : ℝ} (hz : 0 < z) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-(s * z))) =
      ENNReal.ofReal ((z ^ 2)⁻¹) :=
  po_lint_of_int (by positivity)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      mul_nonneg (le_of_lt hs) (Real.exp_pos _).le)
    (by fun_prop) (po_laplace hz)

/-- `(BC)^{−1} = ∫_0^1 (τB + (1 − τ)C)^{−2} dτ` for `B, C > 0`. -/
private theorem po_feynman {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    ∫ τ in (0 : ℝ)..1, ((τ * B + (1 - τ) * C) ^ 2)⁻¹ = (B * C)⁻¹ := by
  have hpos : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, 0 < τ * B + (1 - τ) * C := by
    intro τ hτ
    rw [Set.uIcc_of_le zero_le_one] at hτ
    rcases lt_or_ge τ 1 with h | h
    · have : 0 < (1 - τ) * C := mul_pos (by linarith) hC
      nlinarith [hτ.1]
    · nlinarith [hτ.2]
  have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun τ => τ / (C * ((B - C) * τ + C)))
      (((τ * B + (1 - τ) * C) ^ 2)⁻¹) τ := by
    intro τ hτ
    have hL := hpos τ hτ
    have hL' : (B - C) * τ + C = τ * B + (1 - τ) * C := by ring
    have h := (hasDerivAt_id τ).div
      ((((hasDerivAt_id τ).const_mul (B - C)).add_const C).const_mul C)
      (by rw [id, hL']; positivity)
    refine h.congr_deriv ?_
    simp only [id, mul_one, one_mul]
    rw [hL']
    field_simp
    ring
  have hcont : ContinuousOn (fun τ => ((τ * B + (1 - τ) * C) ^ 2)⁻¹) (Set.uIcc 0 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun τ hτ => (pow_pos (hpos τ hτ) 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  simp only [zero_div, sub_zero, mul_one, sub_add_cancel]
  rw [mul_comm]
  field_simp

private theorem po_feynman_l {b I J : ℝ} (hb : 0 < b) (hI : 0 ≤ I) (hJ : 0 ≤ J) :
    ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (((b + (τ * I + (1 - τ) * J)) ^ 2)⁻¹) =
      ENNReal.ofReal (((b + I) * (b + J))⁻¹) := by
  have h := po_feynman (B := b + I) (C := b + J) (by positivity) (by positivity)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  refine po_lint_of_int (by positivity) (ae_of_all _ fun τ => by positivity) (by fun_prop) ?_
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => ?_
  congr 2
  ring

/-! ### The interchange of the two scales, (42.10) -/

/-- The Laplace weight `s e^{−sA²} · t e^{−tB²}`. -/
def pair_lapW (A B s t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s * Real.exp (-(s * A ^ 2))) * ENNReal.ofReal (t * Real.exp (-(t * B ^ 2)))

/-- The integrand of `𝒞`. -/
def pair_lapE (N : ℕ) (x p q : ℝ × ℝ) (τ : ℝ) (y : ℝ × ℝ) (s t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (Real.exp (-(s * pair_dq N x y + t * (τ * pair_dq N y p + (1 - τ) * pair_dq N y q))))

private theorem po_dq_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {f g : X → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => pair_dq N (f a) (g a) := by
  have h := (po_dq_cont N).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem po_lapW_meas (A B : ℝ) : Measurable fun z : ℝ × ℝ => pair_lapW A B z.1 z.2 := by
  unfold pair_lapW
  have h1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.1 * Real.exp (-(z.1 * A ^ 2))) :=
    Measurable.ennreal_ofReal (Continuous.measurable (by fun_prop))
  have h2 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.2 * Real.exp (-(z.2 * B ^ 2))) :=
    Measurable.ennreal_ofReal (Continuous.measurable (by fun_prop))
  exact h1.mul h2

private theorem po_lapE_meas {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (N : ℕ) (x p q : ℝ × ℝ) (τ : ℝ) {fy : β → ℝ × ℝ}
    {fs ft : β → ℝ} (hy : Continuous fy) (hs : Continuous fs) (ht : Continuous ft) :
    Measurable fun b => pair_lapE N x p q τ (fy b) (fs b) (ft b) := by
  unfold pair_lapE
  refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
  have h1 := po_dq_cont' N (continuous_const (y := x)) hy
  have h2 := po_dq_cont' N hy (continuous_const (y := p))
  have h3 := po_dq_cont' N hy (continuous_const (y := q))
  fun_prop

/-- The per-point Laplace representation of `(A² + r_xy²)^{−2} (B² + ρ)^{−2}`. -/
private theorem po_stepA (N : ℕ) (x p q y : ℝ × ℝ) {A B τ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ENNReal.ofReal (((A ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
        ((B ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) ^ 2)⁻¹) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
        pair_lapW A B s t * pair_lapE N x p q τ y s t := by
  have hX := po_dq_nonneg N x y
  have hρ : 0 ≤ τ * pair_dq N y p + (1 - τ) * pair_dq N y q :=
    add_nonneg (mul_nonneg hτ0 (po_dq_nonneg N y p))
      (mul_nonneg (sub_nonneg.mpr hτ1) (po_dq_nonneg N y q))
  rw [ENNReal.ofReal_mul (by positivity),
    ← po_laplace_l (z := A ^ 2 + pair_dq N x y) (by positivity),
    ← po_laplace_l (z := B ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) (by positivity),
    ← lintegral_mul_const _ (Measurable.ennreal_ofReal (Continuous.measurable (by fun_prop)))]
  refine lintegral_congr fun s => ?_
  rw [← lintegral_const_mul _ (Measurable.ennreal_ofReal (Continuous.measurable (by fun_prop)))]
  refine lintegral_congr fun t => ?_
  simp only [pair_lapW, pair_lapE]
  have e1 : s * Real.exp (-(s * (A ^ 2 + pair_dq N x y))) =
      s * Real.exp (-(s * A ^ 2)) * Real.exp (-(s * pair_dq N x y)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : t * Real.exp (-(t * (B ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)))) =
      t * Real.exp (-(t * B ^ 2)) *
        Real.exp (-(t * (τ * pair_dq N y p + (1 - τ) * pair_dq N y q))) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e3 : Real.exp (-(s * pair_dq N x y + t * (τ * pair_dq N y p + (1 - τ) * pair_dq N y q))) =
      Real.exp (-(s * pair_dq N x y)) *
        Real.exp (-(t * (τ * pair_dq N y p + (1 - τ) * pair_dq N y q))) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e1, e2, e3, ENNReal.ofReal_mul' (Real.exp_pos (-(s * pair_dq N x y))).le,
    ENNReal.ofReal_mul' (Real.exp_pos (-(t * (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)))).le,
    ENNReal.ofReal_mul (Real.exp_pos (-(s * pair_dq N x y))).le]
  ring

private theorem po_lapE_int (N : ℕ) (x p q : ℝ × ℝ) (τ s t : ℝ) :
    ∫⁻ y in torusBox N, pair_lapE N x p q τ y s t = ENNReal.ofReal (pair_lapC N x p q τ s t) := by
  unfold pair_lapE pair_lapC
  have h1 := po_dq_cont' N (continuous_const (y := x)) continuous_id
  have h2 := po_dq_cont' N continuous_id (continuous_const (y := p))
  have h3 := po_dq_cont' N continuous_id (continuous_const (y := q))
  rw [ofReal_integral_eq_lintegral_ofReal (po_integrableOn N (by fun_prop))
    (ae_of_all _ fun y => (Real.exp_pos _).le)]

/-- `∫_y (A² + r_xy²)^{−2} (B² + ρ)^{−2} = ∫∫ s t e^{−sA² − tB²} 𝒞(s, t)` (Tonelli). -/
private theorem po_stepB (N : ℕ) (x p q : ℝ × ℝ) {A B τ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫⁻ y in torusBox N, ENNReal.ofReal (((A ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
        ((B ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) ^ 2)⁻¹) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
        pair_lapW A B s t * ENNReal.ofReal (pair_lapC N x p q τ s t) := by
  simp_rw [po_stepA N x p q _ hA hB hτ0 hτ1]
  have m1 : Measurable fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
      pair_lapW A B z.1.2 z.2 * pair_lapE N x p q τ z.1.1 z.1.2 z.2 :=
    ((po_lapW_meas A B).comp (f := fun z : ((ℝ × ℝ) × ℝ) × ℝ => (z.1.2, z.2)) (by fun_prop)).mul
      (po_lapE_meas N x p q τ (fy := fun z : ((ℝ × ℝ) × ℝ) × ℝ => z.1.1) (fs := fun z => z.1.2)
        (ft := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop))
  rw [lintegral_lintegral_swap (m1.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun s => ?_
  have m2 : Measurable fun z : (ℝ × ℝ) × ℝ => pair_lapW A B s z.2 * pair_lapE N x p q τ z.1 s z.2 :=
    ((po_lapW_meas A B).comp (f := fun z : (ℝ × ℝ) × ℝ => (s, z.2)) (by fun_prop)).mul
      (po_lapE_meas N x p q τ (fy := fun z : (ℝ × ℝ) × ℝ => z.1) (fs := fun _ => s)
        (ft := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop))
  rw [lintegral_lintegral_swap m2.aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [lintegral_const_mul _ (po_lapE_meas N x p q τ (fy := fun y => y) (fs := fun _ => s)
    (ft := fun _ => t) continuous_id continuous_const continuous_const), po_lapE_int]

/-- Pairing the two halves `s > t` and `s < t` of a double Laplace integral. -/
private theorem po_sym {F G : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (hG : Measurable (Function.uncurry G))
    (h : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
      F t s * G s t + F s t * G t s ≤ F s t * G s t + F t s * G t s) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F t s * G s t ≤
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F s t * G s t := by
  have mF : Measurable fun z : ℝ × ℝ => F z.1 z.2 := hF
  have mG : Measurable fun z : ℝ × ℝ => G z.1 z.2 := hG
  have mF' : Measurable fun z : ℝ × ℝ => F z.2 z.1 := hF.comp measurable_swap
  have mG' : Measurable fun z : ℝ × ℝ => G z.2 z.1 := hG.comp measurable_swap
  have m1 : Measurable fun z : ℝ × ℝ => F z.2 z.1 * G z.1 z.2 := mF'.mul mG
  have m2 : Measurable fun z : ℝ × ℝ => F z.1 z.2 * G z.2 z.1 := mF.mul mG'
  have m3 : Measurable fun z : ℝ × ℝ => F z.1 z.2 * G z.1 z.2 := mF.mul mG
  have m4 : Measurable fun z : ℝ × ℝ => F z.2 z.1 * G z.2 z.1 := mF'.mul mG'
  have sw1 : ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F t s * G s t =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F s t * G t s :=
    lintegral_lintegral_swap (f := fun s t => F t s * G s t) m1.aemeasurable
  have sw2 : ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F t s * G t s =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F s t * G s t :=
    lintegral_lintegral_swap (f := fun s t => F t s * G t s) m4.aemeasurable
  have split : ∀ {a b : ℝ → ℝ → ℝ≥0∞}, Measurable (Function.uncurry a) →
      Measurable (Function.uncurry b) →
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), (a s t + b s t) =
        (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), a s t) +
          ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), b s t := by
    intro a b ha hb
    have ha' : ∀ s, Measurable fun t => a s t := fun s => ha.comp measurable_prodMk_left
    have ha'' : Measurable fun s => ∫⁻ t in Set.Ioi (0 : ℝ), a s t := ha.lintegral_prod_right'
    rw [← lintegral_add_left ha'']
    exact lintegral_congr fun s => lintegral_add_left (ha' s) _
  have key : (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F t s * G s t) +
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F t s * G s t ≤
      (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F s t * G s t) +
        ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F s t * G s t := by
    calc _ = (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F t s * G s t) +
          ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F s t * G t s := by rw [← sw1]
      _ = ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), (F t s * G s t + F s t * G t s) :=
          (split (a := fun s t => F t s * G s t) (b := fun s t => F s t * G t s) m1 m2).symm
      _ ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), (F s t * G s t + F t s * G t s) :=
          setLIntegral_mono' measurableSet_Ioi fun s hs =>
            setLIntegral_mono' measurableSet_Ioi fun t ht => h s hs t ht
      _ = (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F s t * G s t) +
          ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), F t s * G t s :=
          split (a := fun s t => F s t * G s t) (b := fun s t => F t s * G t s) m3 m4
      _ = _ := by rw [sw2]
  by_contra hlt
  rw [not_le] at hlt
  exact absurd key (not_le.mpr (ENNReal.add_lt_add hlt hlt))

private theorem po_lapW_eq {A B s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    pair_lapW A B s t =
      ENNReal.ofReal (s * Real.exp (-(s * A ^ 2)) * (t * Real.exp (-(t * B ^ 2)))) :=
  (ENNReal.ofReal_mul (mul_nonneg hs (Real.exp_pos _).le)).symm

/-- The exponential factors: `E(u) ≥ E(1 − u)` for `u ≥ 1/2`, in the variables `s ≥ t`. -/
private theorem po_w_le {a R s t : ℝ} (haR : a ^ 2 ≤ R ^ 2) (hts : t ≤ s) (ht : 0 ≤ t) :
    t * Real.exp (-(t * a ^ 2)) * (s * Real.exp (-(s * R ^ 2))) ≤
      s * Real.exp (-(s * a ^ 2)) * (t * Real.exp (-(t * R ^ 2))) := by
  have he : Real.exp (-(t * a ^ 2)) * Real.exp (-(s * R ^ 2)) ≤
      Real.exp (-(s * a ^ 2)) * Real.exp (-(t * R ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr haR)])
  have hst : 0 ≤ s * t := mul_nonneg (ht.trans hts) ht
  calc _ = (s * t) * (Real.exp (-(t * a ^ 2)) * Real.exp (-(s * R ^ 2))) := by ring
    _ ≤ (s * t) * (Real.exp (-(s * a ^ 2)) * Real.exp (-(t * R ^ 2))) :=
        mul_le_mul_of_nonneg_left he hst
    _ = _ := by ring

private theorem po_rearr {W1 W2 D1 D2 : ℝ} (hW2 : 0 ≤ W2) (hD2 : 0 ≤ D2) (hW : W2 ≤ W1)
    (hD : D2 ≤ D1) :
    ENNReal.ofReal W2 * ENNReal.ofReal D1 + ENNReal.ofReal W1 * ENNReal.ofReal D2 ≤
      ENNReal.ofReal W1 * ENNReal.ofReal D1 + ENNReal.ofReal W2 * ENNReal.ofReal D2 := by
  have hW1 : 0 ≤ W1 := hW2.trans hW
  have hD1 : 0 ≤ D1 := hD2.trans hD
  rw [← ENNReal.ofReal_mul hW2, ← ENNReal.ofReal_mul hW1, ← ENNReal.ofReal_mul hW1,
    ← ENNReal.ofReal_mul hW2, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hD)])

private theorem po_lapC_nonneg (N : ℕ) (x p q : ℝ × ℝ) (τ s t : ℝ) : 0 ≤ pair_lapC N x p q τ s t :=
  integral_nonneg fun _ => (Real.exp_pos _).le

private theorem po_lapC_cont (N : ℕ) (x p q : ℝ × ℝ) (τ : ℝ) :
    Continuous fun z : ℝ × ℝ => pair_lapC N x p q τ z.1 z.2 := by
  exact po_continuous_param N (f := fun (z : ℝ × ℝ) (y : ℝ × ℝ) =>
    Real.exp (-(z.1 * pair_dq N x y + z.2 * (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)))) (by
      have k1 := po_dq_cont' N (continuous_const (y := x))
        (continuous_snd (X := ℝ × ℝ) (Y := ℝ × ℝ))
      have k2 := po_dq_cont' N (continuous_snd (X := ℝ × ℝ) (Y := ℝ × ℝ))
        (continuous_const (y := p))
      have k3 := po_dq_cont' N (continuous_snd (X := ℝ × ℝ) (Y := ℝ × ℝ))
        (continuous_const (y := q))
      change Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.exp (-(w.1.1 * pair_dq N x w.2 +
          w.1.2 * (τ * pair_dq N w.2 p + (1 - τ) * pair_dq N w.2 q)))
      fun_prop)

/-- (42.10) for one Feynman parameter `τ ∈ [0, 1]`. -/
private theorem po_core_tau (N : ℕ) [NeZero N] (x p q : ℝ × ℝ) {a R τ : ℝ} (ha : 0 < a)
    (haR : a < R) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (∀ y, (a ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) ^ 2 ≠ 0) ∧
    ∫⁻ y in torusBox N, ENNReal.ofReal (((R ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
        ((a ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) ^ 2)⁻¹) ≤
      ∫⁻ y in torusBox N, ENNReal.ofReal (((a ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
        ((R ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) ^ 2)⁻¹) := by
  refine ⟨fun y => ?_, ?_⟩
  · have := po_dq_nonneg N y p
    have := po_dq_nonneg N y q
    have : 0 ≤ τ * pair_dq N y p + (1 - τ) * pair_dq N y q :=
      add_nonneg (mul_nonneg hτ0 (po_dq_nonneg N y p))
        (mul_nonneg (sub_nonneg.mpr hτ1) (po_dq_nonneg N y q))
    positivity
  have hR : 0 < R := ha.trans haR
  have haR2 : a ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ha.le haR.le 2
  rw [po_stepB N x p q hR ha hτ0 hτ1, po_stepB N x p q ha hR hτ0 hτ1]
  have hW : ∀ s t, pair_lapW R a s t = pair_lapW a R t s := fun s t => by
    unfold pair_lapW
    ring
  simp_rw [hW]
  refine po_sym (F := fun s t => pair_lapW a R s t)
    (G := fun s t => ENNReal.ofReal (pair_lapC N x p q τ s t)) (po_lapW_meas a R)
    (Measurable.ennreal_ofReal (po_lapC_cont N x p q τ).measurable) fun s hs t ht => ?_
  have hs' : (0 : ℝ) ≤ s := le_of_lt hs
  have ht' : (0 : ℝ) ≤ t := le_of_lt ht
  simp only [po_lapW_eq hs', po_lapW_eq ht']
  rcases le_total t s with hts | hst
  · exact po_rearr (by positivity) (po_lapC_nonneg N x p q τ t s) (po_w_le haR2 hts ht')
      (po_lapC_mono N x p q hts ht' hτ0 hτ1)
  · rw [add_comm, add_comm (ENNReal.ofReal _ * ENNReal.ofReal (pair_lapC N x p q τ s t))]
    exact po_rearr (by positivity) (po_lapC_nonneg N x p q τ s t) (po_w_le haR2 hst hs')
      (po_lapC_mono N x p q hst hs' hτ0 hτ1)

/-- The Feynman parameter: `(B² + r_yp²)^{−1} (B² + r_yq²)^{−1} = ∫_0^1 (B² + ρ_τ)^{−2} dτ`. -/
private theorem po_stepF (N : ℕ) (x p q y : ℝ × ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ENNReal.ofReal (((A ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
        ((B ^ 2 + pair_dq N y p) * (B ^ 2 + pair_dq N y q))⁻¹) =
      ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (((A ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
        ((B ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) ^ 2)⁻¹) := by
  have hX := po_dq_nonneg N x y
  have hm : Measurable fun τ : ℝ =>
      ENNReal.ofReal (((B ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) ^ 2)⁻¹) :=
    Measurable.ennreal_ofReal (by fun_prop)
  rw [ENNReal.ofReal_mul (by positivity),
    ← po_feynman_l (b := B ^ 2) (by positivity) (po_dq_nonneg N y p) (po_dq_nonneg N y q),
    ← lintegral_const_mul _ hm]
  refine lintegral_congr fun τ => ?_
  rw [ENNReal.ofReal_mul (by positivity)]

/-- (42.10) after the common factor `16 c_a² c_R² a² R² r_ij²` is cancelled, for arbitrary
points `x, p, q` of the plane. -/
private theorem po_core (N : ℕ) [NeZero N] (x p q : ℝ × ℝ) {a R : ℝ} (ha : 0 < a)
    (haR : a < R) :
    (∀ y, (a ^ 2 + pair_dq N y p) * (a ^ 2 + pair_dq N y q) ≠ 0) ∧
    ∫ y in torusBox N,
        ((R ^ 2 + pair_dq N x y) ^ 2)⁻¹ * ((a ^ 2 + pair_dq N y p) * (a ^ 2 + pair_dq N y q))⁻¹ ≤
      ∫ y in torusBox N,
        ((a ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
          ((R ^ 2 + pair_dq N y p) * (R ^ 2 + pair_dq N y q))⁻¹ := by
  refine ⟨fun y => ?_, ?_⟩
  · have := po_dq_nonneg N y p
    have := po_dq_nonneg N y q
    positivity
  have hR : 0 < R := ha.trans haR
  have h1 := po_dq_cont' N (continuous_const (y := x)) continuous_id
  have h2 := po_dq_cont' N continuous_id (continuous_const (y := p))
  have h3 := po_dq_cont' N continuous_id (continuous_const (y := q))
  have hcont : ∀ {A B : ℝ}, 0 < A → 0 < B → Continuous fun y =>
      ((A ^ 2 + pair_dq N x y) ^ 2)⁻¹ * ((B ^ 2 + pair_dq N y p) * (B ^ 2 + pair_dq N y q))⁻¹ := by
    intro A B hA hB
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun y => ?_)
      (Continuous.inv₀ (by fun_prop) fun y => ?_)
    · have := po_dq_nonneg N x y
      positivity
    · have := po_dq_nonneg N y p
      have := po_dq_nonneg N y q
      positivity
  have hnn : ∀ {A B : ℝ}, 0 < A → 0 < B → ∀ y,
      0 ≤ ((A ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
        ((B ^ 2 + pair_dq N y p) * (B ^ 2 + pair_dq N y q))⁻¹ := by
    intro A B hA hB y
    have := po_dq_nonneg N x y
    have := po_dq_nonneg N y p
    have := po_dq_nonneg N y q
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg (hnn ha hR)),
    ofReal_integral_eq_lintegral_ofReal (po_integrableOn N (hcont hR ha)) (ae_of_all _ (hnn hR ha)),
    ofReal_integral_eq_lintegral_ofReal (po_integrableOn N (hcont ha hR)) (ae_of_all _ (hnn ha hR))]
  simp_rw [po_stepF N x p q _ hR ha, po_stepF N x p q _ ha hR]
  have hm : ∀ {A B : ℝ}, Measurable fun z : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (((A ^ 2 + pair_dq N x z.1) ^ 2)⁻¹ *
        ((B ^ 2 + (z.2 * pair_dq N z.1 p + (1 - z.2) * pair_dq N z.1 q)) ^ 2)⁻¹) := by
    intro A B
    have k1 := po_dq_cont' N (continuous_const (y := x)) (continuous_fst (X := ℝ × ℝ) (Y := ℝ))
    have k2 := po_dq_cont' N (continuous_fst (X := ℝ × ℝ) (Y := ℝ)) (continuous_const (y := p))
    have k3 := po_dq_cont' N (continuous_fst (X := ℝ × ℝ) (Y := ℝ)) (continuous_const (y := q))
    exact Measurable.ennreal_ofReal (Measurable.mul (Measurable.inv (by fun_prop))
      (Measurable.inv (by fun_prop)))
  have sw : ∀ {A B : ℝ}, (∫⁻ y in torusBox N, ∫⁻ τ in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (((A ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
        ((B ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) ^ 2)⁻¹)) =
      ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ y in torusBox N,
        ENNReal.ofReal (((A ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
          ((B ^ 2 + (τ * pair_dq N y p + (1 - τ) * pair_dq N y q)) ^ 2)⁻¹) :=
    fun {A B} => lintegral_lintegral_swap (hm (A := A) (B := B)).aemeasurable
  rw [sw, sw]
  exact setLIntegral_mono' measurableSet_Ioc fun τ hτ =>
    (po_core_tau N x p q ha haR hτ.1.le hτ.2).2

/-! ### The pin -/

private theorem po_lam_eq (N : ℕ) {s : ℝ} (hs : 0 < s) (x y : ℝ × ℝ) :
    sphereLam N s x y = sphereC N s ^ 2 * (4 * s ^ 2 / (s ^ 2 + pair_dq N x y) ^ 2) := by
  have hd := po_dq_nonneg N x y
  have : 0 < s ^ 2 + pair_dq N x y := by positivity
  unfold sphereLam lamRaw
  rw [show ‖chordVec N x - chordVec N y‖ ^ 2 = pair_dq N x y from rfl]
  field_simp

private theorem po_kSph_eq (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (y : ℝ × ℝ) (i j : Site N) :
    kSph N s y i j = pair_dq N (siteEmb i) (siteEmb j) * (4 * sphereC N s ^ 2 * s ^ 2 /
      ((s ^ 2 + pair_dq N y (siteEmb i)) * (s ^ 2 + pair_dq N y (siteEmb j)))) := by
  have h1 := po_dq_nonneg N y (siteEmb i)
  have h2 := po_dq_nonneg N y (siteEmb j)
  have hI : 0 < s ^ 2 + pair_dq N y (siteEmb i) := by positivity
  have hJ : 0 < s ^ 2 + pair_dq N y (siteEmb j) := by positivity
  unfold kSph
  rw [po_lam_eq N hs, po_lam_eq N hs]
  rw [show sphereC N s ^ 2 * (4 * s ^ 2 / (s ^ 2 + pair_dq N y (siteEmb i)) ^ 2) *
      (sphereC N s ^ 2 * (4 * s ^ 2 / (s ^ 2 + pair_dq N y (siteEmb j)) ^ 2)) =
      (4 * sphereC N s ^ 2 * s ^ 2 /
        ((s ^ 2 + pair_dq N y (siteEmb i)) * (s ^ 2 + pair_dq N y (siteEmb j)))) ^ 2 by
    field_simp]
  rw [Real.sqrt_sq (by positivity)]
  rfl

/-- The first conjunct of (42.10). -/
private theorem po_conj1 (N : ℕ) [NeZero N] (i j : Site N) {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y * kSph N a y i j ≤
      ∫ y in torusBox N, sphereLam N a x y * kSph N R y i j := by
  have hR : 0 < R := ha.trans haR
  have hD : 0 ≤ pair_dq N (siteEmb i) (siteEmb j) := po_dq_nonneg N _ _
  have e : ∀ {A B : ℝ}, 0 < A → 0 < B → ∀ y, sphereLam N A x y * kSph N B y i j =
      (16 * sphereC N A ^ 2 * sphereC N B ^ 2 * A ^ 2 * B ^ 2 * pair_dq N (siteEmb i) (siteEmb j)) *
        (((A ^ 2 + pair_dq N x y) ^ 2)⁻¹ *
          ((B ^ 2 + pair_dq N y (siteEmb i)) * (B ^ 2 + pair_dq N y (siteEmb j)))⁻¹) := by
    intro A B hA hB y
    have h0 := po_dq_nonneg N x y
    have h1 := po_dq_nonneg N y (siteEmb i)
    have h2 := po_dq_nonneg N y (siteEmb j)
    have : 0 < A ^ 2 + pair_dq N x y := by positivity
    have : 0 < B ^ 2 + pair_dq N y (siteEmb i) := by positivity
    have : 0 < B ^ 2 + pair_dq N y (siteEmb j) := by positivity
    rw [po_lam_eq N hA, po_kSph_eq N hB]
    field_simp
    ring
  simp_rw [e hR ha, e ha hR, integral_const_mul]
  rw [show 16 * sphereC N a ^ 2 * sphereC N R ^ 2 * a ^ 2 * R ^ 2 *
      pair_dq N (siteEmb i) (siteEmb j) =
    16 * sphereC N R ^ 2 * sphereC N a ^ 2 * R ^ 2 * a ^ 2 * pair_dq N (siteEmb i) (siteEmb j) by
      ring]
  exact mul_le_mul_of_nonneg_left (po_core N x (siteEmb i) (siteEmb j) ha haR).2
    (mul_nonneg (by positivity) hD)

/-- The second conjunct of (42.10): the contribution of one pair to `B_{n,m}` is nonnegative. -/
private theorem po_conj2 (N : ℕ) [NeZero N] (i j : Site N) {m n : ℕ} (hmn : m < n)
    (x : ℝ × ℝ) :
    ∫ y in torusBox N, kerK N m (n - m) x y * convPrev N m (fun y' => kSph N (2 ^ m) y' i j) y ≤
      convPrev N n (fun y => kSph N (2 ^ n) y i j) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  rw [show m + k + 1 - m = k + 1 by omega]
  have ha : (0 : ℝ) < 2 ^ m := by positivity
  have hR : (0 : ℝ) < 2 ^ (m + k + 1) := by positivity
  have haR : (2 : ℝ) ^ m < 2 ^ (m + k + 1) := pow_lt_pow_right₀ one_lt_two (by omega)
  have cka : Continuous fun y => kSph N (2 ^ m) y i j := po_kSph_cont N ha i j
  have ckR : Continuous fun y => kSph N (2 ^ (m + k + 1)) y i j := po_kSph_cont N hR i j
  rw [po_kerK_op N (po_convPrev_cont N cka m) m k x]
  change pair_lamOp N (2 ^ (m + k + 1))
    (pair_kkOp N m k (convPrev N m fun y => kSph N (2 ^ m) y i j)) x ≤ _
  rw [← po_kkOp_comm N hR (po_convPrev_cont N cka m), ← po_convPrev_comm N hR cka]
  have hidx : convPrev N (m + k + 1) (fun y => kSph N (2 ^ (m + k + 1)) y i j) =
      convPrev N (m + 1 + k) (fun y => kSph N (2 ^ (m + k + 1)) y i j) := by
    rw [show m + 1 + k = m + k + 1 by omega]
  rw [hidx, po_convPrev_split N ckR m k, po_convPrev_succ N ckR m, ← po_convPrev_comm N ha ckR]
  exact po_kkOp_mono N (po_convPrev_cont N (po_lamOp_cont N hR cka) m)
    (po_convPrev_cont N (po_lamOp_cont N ha ckR) m)
    (po_convPrev_mono N (po_lamOp_cont N hR cka) (po_lamOp_cont N ha ckR)
      (fun z => po_conj1 N i j ha haR z) m) m k x

/-- (42.10): `λ_a * k_R ≥ λ_R * k_a` for `0 < a < R`, and the pairwise nonnegativity
of `B_{n,m}`. -/
theorem pairwise_order {N : ℕ} [NeZero N] (i j : Site N) :
    (∀ a R : ℝ, 0 < a → a < R → ∀ x : ℝ × ℝ,
      ∫ y in torusBox N, sphereLam N R x y * kSph N a y i j ≤
        ∫ y in torusBox N, sphereLam N a x y * kSph N R y i j) ∧
    ∀ m n : ℕ, m < n → ∀ x : ℝ × ℝ,
      ∫ y in torusBox N, kerK N m (n - m) x y * convPrev N m (fun y' => kSph N (2 ^ m) y' i j) y ≤
        convPrev N n (fun y => kSph N (2 ^ n) y i j) x :=
  ⟨fun _ _ ha haR x => po_conj1 N i j ha haR x, fun _ _ hmn x => po_conj2 N i j hmn x⟩

end Anderson2D.Variation
