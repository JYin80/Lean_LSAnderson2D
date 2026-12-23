module

public import Anderson2D.Profiles.Sphere
public import Anderson2D.Profiles.PairOrder

/-!
# The local aperture and the centroid lower bound, (42.9) and (42.11)

The row quantities `q_i(R)` and the local aperture `𝒩_j(R; A, δ)` of §42.2.1, the bound of the
local aperture by the pair differences `B_{n,m}` of the sphere tests, and the lower bound of the
smoothed centroid variations.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission

/-- `q_i(R) = Σ_k P_ik min(1, r_ik²/R²)`. -/
def rowQR {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (R : ℝ) (i : Site N) : ℝ :=
  ∑ k, wP W i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2)

/-- `𝒩_j(R; A, δ) = Σ_{i : r_ij ≤ AR, q_i(R) ≥ δ} α_i`. -/
def localAp {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (R A δ : ℝ) (j : Site N) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => ‖siteVec N i - siteVec N j‖ ≤ A * R ∧ δ ≤ rowQR W R i),
    wAlpha W i

/-! ### Continuity and integrability on the fundamental domain -/

private theorem la_chord_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

private theorem la_integrableOn (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem la_measurableSet_box (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem la_box_ae (N : ℕ) :
    torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
  rw [torusBox, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

private theorem la_continuous_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (N : ℕ) {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set (la_box_ae N)
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_Icc)

private theorem la_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : IsCompact ((Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) ×ˢ
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  exact (hF.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))

private theorem la_lamRaw_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => lamRaw N s p.1 p.2 := by
  unfold lamRaw
  have hc := la_chord_cont N
  refine continuous_const.div ?_ fun p => ?_
  · fun_prop
  · have : 0 < 1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2 := by positivity
    positivity

private theorem la_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 :=
  continuous_const.mul (la_lamRaw_cont N hs)

private theorem la_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (la_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem la_lam_left (N : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ × ℝ) :
    Continuous fun y => sphereLam N s x y :=
  la_lam_cont' N hs continuous_const continuous_id

private theorem la_lamRaw_left (N : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ × ℝ) :
    Continuous fun y => lamRaw N s y x := by
  have h := (la_lamRaw_cont N hs).comp
    ((continuous_id (X := ℝ × ℝ)).prodMk (continuous_const (y := x)))
  simpa only [Function.comp_def, id] using h

private theorem la_fubini (N : ℕ) {ψ u : ℝ × ℝ → ℝ} {K : ℝ × ℝ → ℝ × ℝ → ℝ}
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
  exact (la_swap N (F := fun w y => ψ w * (K w y * u y))
    ((hψ.comp continuous_fst).mul (hK.mul (hu.comp continuous_snd)))).symm

private theorem la_lamOp_cont (N : ℕ) {s : ℝ} (hs : 0 < s) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : Continuous (pair_lamOp N s u) :=
  la_continuous_param N (f := fun x y => sphereLam N s x y * u y)
    ((la_lam_cont N hs).mul (hu.comp continuous_snd))

private theorem la_lamOp_mono (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) {u v : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ y, u y ≤ v y) (x : ℝ × ℝ) :
    pair_lamOp N s u x ≤ pair_lamOp N s v x := by
  have hl : Continuous fun y => sphereLam N s x y := la_lam_left N hs x
  exact setIntegral_mono (la_integrableOn N (hl.mul hu)) (la_integrableOn N (hl.mul hv))
    fun y => mul_le_mul_of_nonneg_left (h y) (sphereLam_pos N hs x y).le

private theorem la_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact la_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine la_continuous_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      la_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

/-- `P_n * u = Λ_{2^n} (P_{n−1} * u)`. -/
private theorem la_convPrev_succ (N : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    convPrev N (n + 1) u = pair_lamOp N (2 ^ n) (convPrev N n u) := by
  funext x
  cases n with
  | zero => simp only [convPrev, kerP, pair_lamOp, pow_zero]
  | succ k =>
    change ∫ y in torusBox N, kerP N (k + 1) x y * u y =
      ∫ w in torusBox N, sphereLam N (2 ^ (k + 1)) x w * ∫ y in torusBox N, kerP N k w y * u y
    simp only [kerP]
    exact la_fubini N (la_lam_left N (by positivity) x) hu (la_kerP_cont N k)

private theorem la_convPrev_cont (N : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    Continuous (convPrev N n u) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [la_convPrev_succ N hu n]
    exact la_lamOp_cont N (by positivity) ih

private theorem la_convPrev_mono (N : ℕ) [NeZero N] {u v : ℝ × ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (h : ∀ y, u y ≤ v y) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n u x ≤ convPrev N n v x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [la_convPrev_succ N hu n, la_convPrev_succ N hv n]
    exact la_lamOp_mono N (by positivity) (la_convPrev_cont N hu n) (la_convPrev_cont N hv n) ih x

private theorem la_kerK_cont (N : ℕ) (m k : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerK N m (k + 1) p.1 p.2 := by
  induction k with
  | zero => exact la_lam_cont N (by positivity)
  | succ k ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (m + k + 2)) p.1 y * kerK N m (k + 1) y p.2
    refine la_continuous_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y =>
        sphereLam N (2 ^ (m + k + 2)) p.1 y * kerK N m (k + 1) y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (m + k + 2)) q.1.1 q.2 :=
      la_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        kerK N m (k + 1) q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

/-- `K_{m+k+1,m} * v = Λ_{2^{m+k+1}} ⋯ Λ_{2^{m+1}} v`. -/
private theorem la_kerK_op (N : ℕ) {v : ℝ × ℝ → ℝ} (hv : Continuous v) (m k : ℕ)
    (x : ℝ × ℝ) :
    ∫ y in torusBox N, kerK N m (k + 1) x y * v y = pair_kkOp N m (k + 1) v x := by
  induction k generalizing x with
  | zero => simp only [kerK, pair_kkOp, pair_lamOp, add_zero]
  | succ k ih =>
    change ∫ y in torusBox N, (∫ w in torusBox N, sphereLam N (2 ^ (m + k + 2)) x w *
        kerK N m (k + 1) w y) * v y =
      ∫ w in torusBox N, sphereLam N (2 ^ (m + (k + 1) + 1)) x w * pair_kkOp N m (k + 1) v w
    refine (la_fubini N (la_lam_left N (by positivity) x) hv (la_kerK_cont N m k)).trans ?_
    simp_rw [ih, show m + (k + 1) + 1 = m + k + 2 by omega]

private theorem la_kkOp_cont (N : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) (m k : ℕ) :
    Continuous (pair_kkOp N m k u) := by
  induction k with
  | zero => exact hu
  | succ k ih => exact la_lamOp_cont N (by positivity) ih

private theorem la_kSph_cont (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (i j : Site N) :
    Continuous fun y => kSph N s y i j := by
  unfold kSph
  have hr : ∀ z : ℝ × ℝ, Continuous fun y => sphereLam N s y z := fun z =>
    la_lam_cont' N hs continuous_id continuous_const
  exact continuous_const.mul (Real.continuous_sqrt.comp ((hr _).mul (hr _)))

/-! ### The densities `λ_s` as Markov kernels -/

private theorem la_lamRaw_symm (N : ℕ) (s : ℝ) (x y : ℝ × ℝ) : lamRaw N s x y = lamRaw N s y x := by
  simp only [lamRaw, norm_sub_rev]

private theorem la_lam_symm (N : ℕ) (s : ℝ) (x y : ℝ × ℝ) :
    sphereLam N s x y = sphereLam N s y x := by
  simp only [sphereLam, la_lamRaw_symm N s x y]

/-- `∫_y λ_s(x, y) dy = 1`. -/
private theorem la_lam_mass (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N s x y = 1 := by
  simp_rw [la_lam_symm N s x]
  exact sphereLam_integral N hs x

/-- `Λ_s (a + b v) = a + b Λ_s v`. -/
private theorem la_lamOp_affine (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) {v : ℝ × ℝ → ℝ}
    (hv : Continuous v) (a b : ℝ) (x : ℝ × ℝ) :
    pair_lamOp N s (fun y => a + b * v y) x = a + b * pair_lamOp N s v x := by
  have hl := la_lam_left N hs x
  unfold pair_lamOp
  simp_rw [mul_add]
  have i1 : Integrable (fun y => sphereLam N s x y * a) (volume.restrict (torusBox N)) :=
    la_integrableOn N (hl.mul continuous_const)
  have i2 : Integrable (fun y => sphereLam N s x y * (b * v y)) (volume.restrict (torusBox N)) :=
    la_integrableOn N (hl.mul (continuous_const.mul hv))
  rw [integral_add i1 i2]
  simp_rw [mul_comm (sphereLam N s x _) a, mul_left_comm (sphereLam N s x _) b]
  rw [integral_const_mul, integral_const_mul, la_lam_mass N hs x, mul_one]

/-- `∫_x (Λ_s g)(x) dx = ∫ g`. -/
private theorem la_lamOp_int (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) :
    ∫ x in torusBox N, pair_lamOp N s g x = ∫ y in torusBox N, g y := by
  unfold pair_lamOp
  rw [la_swap N (F := fun x y => sphereLam N s x y * g y)
    ((la_lam_cont N hs).mul (hg.comp continuous_snd))]
  refine setIntegral_congr_fun (la_measurableSet_box N) fun y _ => ?_
  rw [integral_mul_const, sphereLam_integral N hs y, one_mul]

/-- `λ_s ≤ 64/s²` for `0 < s ≤ N`. -/
private theorem la_lam_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (hsN : s ≤ N)
    (x y : ℝ × ℝ) : sphereLam N s x y ≤ 64 / s ^ 2 := by
  have hc := sphere_c_sq_le N hs hsN
  have hr : lamRaw N s x y ≤ 4 / s ^ 2 := by
    unfold lamRaw
    have h1 : 1 ≤ (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / s ^ 2) ^ 2 := by
      have : 0 ≤ ‖chordVec N x - chordVec N y‖ ^ 2 / s ^ 2 := by positivity
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg s]
  have hr0 : 0 ≤ lamRaw N s x y := by unfold lamRaw; positivity
  unfold sphereLam
  calc sphereC N s ^ 2 * lamRaw N s x y ≤ 16 * (4 / s ^ 2) :=
        mul_le_mul hc hr hr0 (by norm_num)
    _ = 64 / s ^ 2 := by ring

/-- `(Λ_s g)(x) ≤ (64/s²) ∫ g` for `g ≥ 0` and `0 < s ≤ N`. -/
private theorem la_lamOp_le_int (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (hsN : s ≤ N)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (x : ℝ × ℝ) :
    pair_lamOp N s g x ≤ 64 / s ^ 2 * ∫ y in torusBox N, g y := by
  unfold pair_lamOp
  rw [← integral_const_mul]
  exact setIntegral_mono (la_integrableOn N ((la_lam_left N hs x).mul hg))
    (la_integrableOn N (continuous_const.mul hg))
    fun y => mul_le_mul_of_nonneg_right (la_lam_le N hs hsN x y) (hg0 y)

/-- `P_{n−1} * (a + b v) = a + b (P_{n−1} * v)`. -/
private theorem la_convPrev_affine (N : ℕ) [NeZero N] {v : ℝ × ℝ → ℝ} (hv : Continuous v)
    (a b : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n (fun y => a + b * v y) x = a + b * convPrev N n v x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hc : Continuous fun y => a + b * v y := continuous_const.add (continuous_const.mul hv)
    rw [la_convPrev_succ N hc n, la_convPrev_succ N hv n]
    have : convPrev N n (fun y => a + b * v y) = fun y => a + b * convPrev N n v y :=
      funext ih
    rw [this]
    exact la_lamOp_affine N (by positivity) (la_convPrev_cont N hv n) a b x

/-! ### The normalization `c_s` from below -/

private theorem la_lamRaw_eq_kap (N : ℕ) {s : ℝ} (hs : s ≠ 0) (x y : ℝ × ℝ) :
    lamRaw N s x y = sphere_kap s (‖chordVec N x - chordVec N y‖ ^ 2) := by
  have hP : 0 ≤ ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  have h2 : 0 < s ^ 2 := by positivity
  have h3 : 0 < s ^ 2 + ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  unfold lamRaw sphere_kap
  field_simp

private theorem la_lamRaw_nonneg (N : ℕ) (s : ℝ) (x y : ℝ × ℝ) : 0 ≤ lamRaw N s x y := by
  unfold lamRaw
  positivity

private theorem la_chord_sq_zero (N : ℕ) (x : ℝ × ℝ) :
    ‖chordVec N x - chordVec N 0‖ ^ 2 = sphere_chordE N x.1 + sphere_chordE N x.2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Prod.fst_zero,
    Prod.snd_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Matrix.head_cons,
    Matrix.tail_cons, sphere_chordE]
  have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.1 / N)
  have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

private theorem la_chordE_nonneg (N : ℕ) (t : ℝ) : 0 ≤ sphere_chordE N t := by
  unfold sphere_chordE
  have := Real.cos_le_one (2 * Real.pi * t / N)
  have : 0 ≤ 2 - 2 * Real.cos (2 * Real.pi * t / N) := by linarith
  positivity

private theorem la_chordE_eq_sin (N : ℕ) (t : ℝ) :
    sphere_chordE N t = 4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * t / N) ^ 2 := by
  unfold sphere_chordE
  rw [show 2 * Real.pi * t / N = 2 * (Real.pi * t / N) by ring, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi * t / N)
  linear_combination (-4 * ((N : ℝ) / Real.pi) ^ 2) * this

/-- Jordan's inequality for the chord: `e(u) ≥ 16u²/π²` for `0 ≤ u ≤ N/2`. -/
private theorem la_chordE_ge_aux (N : ℕ) [NeZero N] {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ N / 2) :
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
private theorem la_chordE_ge (N : ℕ) [NeZero N] {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ N) :
    16 / Real.pi ^ 2 * t ^ 2 ≤ sphere_chordE N t ∨
      16 / Real.pi ^ 2 * (N - t) ^ 2 ≤ sphere_chordE N t := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [la_chordE_eq_sin]
  by_cases h : t ≤ N / 2
  · exact Or.inl (la_chordE_ge_aux N ht0 h)
  · right
    have e : Real.sin (Real.pi * t / N) = Real.sin (Real.pi * (N - t) / N) := by
      rw [show Real.pi * (N - t) / N = Real.pi - Real.pi * t / N by field_simp, Real.sin_pi_sub]
    rw [e]
    exact la_chordE_ge_aux N (by linarith) (by linarith)

private theorem la_continuous_hmaj (N : ℕ) {s : ℝ} (hs : 0 < s) : Continuous (sphere_hmaj N s) := by
  unfold sphere_hmaj
  refine Continuous.add ?_ ?_
  · exact continuous_const.div (by fun_prop) fun t => by positivity
  · exact continuous_const.div (by fun_prop) fun t => by positivity

private theorem la_hmaj_nonneg (N : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  positivity

/-- `∫_0^N (s/(s² + κt²) + s/(s² + κ(N − t)²)) dt ≤ π²/4`. -/
private theorem la_integral_hmaj_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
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
    (la_continuous_hmaj N hs).intervalIntegrable _ _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hN.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint]
  simp only [hF, sub_self, mul_zero, zero_div, Real.arctan_zero, sub_zero, zero_sub]
  have ha := Real.arctan_lt_pi_div_two (4 * N / (Real.pi * s))
  nlinarith

/-- `s/(s² + e(t)) ≤` the one-dimensional majorant on `[0, N]`. -/
private theorem la_chord_frac_le (N : ℕ) [NeZero N] {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t)
    (ht : t ≤ N) : s / (s ^ 2 + sphere_chordE N t) ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  have h1 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) := by positivity
  have h2 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) := by positivity
  rcases la_chordE_ge N ht0 ht with h | h
  · have : s / (s ^ 2 + sphere_chordE N t) ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith
  · have : s / (s ^ 2 + sphere_chordE N t) ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith

/-- `c_s^{−2} = ∫_{[0,N)²} λ_s^{raw} ≤ 64` for every `s > 0`: the torus is two-dimensional. -/
private theorem la_integral_lamRaw_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    ∫ x in torusBox N, lamRaw N s x 0 ≤ 64 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hmeas := la_measurableSet_box N
  have hgi : Integrable (fun x : ℝ × ℝ => 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2))
      (volume.restrict (torusBox N)) :=
    la_integrableOn N (by
      have := la_continuous_hmaj N hs
      fun_prop)
  have hpt : ∀ x ∈ torusBox N,
      lamRaw N s x 0 ≤ 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) := by
    intro x hx
    obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hx
    rw [la_lamRaw_eq_kap N hs.ne', la_chord_sq_zero]
    have e1 := la_chordE_nonneg N x.1
    have e2 := la_chordE_nonneg N x.2
    have f1 := la_chord_frac_le N hs h10 h11.le
    have f2 := la_chord_frac_le N hs h20 h21.le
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
        · exact la_hmaj_nonneg N hs _
  have hle := integral_mono_of_nonneg (ae_of_all _ fun x => la_lamRaw_nonneg N s x 0) hgi
    (ae_restrict_of_forall_mem hmeas hpt)
  have hprod : ∫ x in torusBox N, 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) =
      4 * ((∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) *
        ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) := by
    rw [integral_const_mul, torusBox, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul]
  have hI := la_integral_hmaj_le N hs
  have hI0 : 0 ≤ ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t :=
    setIntegral_nonneg measurableSet_Ico fun t _ => la_hmaj_nonneg N hs t
  have hπ2 : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith
  rw [hprod] at hle
  nlinarith [mul_le_mul hI hI hI0 (by positivity)]

/-- `c_s² ≥ 1/64` for every `s > 0`. -/
private theorem la_c_sq_ge (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) : 1 / 64 ≤ sphereC N s ^ 2 := by
  have h1 := sphereLam_integral N hs 0
  simp only [sphereLam] at h1
  rw [integral_const_mul] at h1
  have h2 := la_integral_lamRaw_le N hs
  have h3 : 0 ≤ sphereC N s ^ 2 := sq_nonneg _
  nlinarith

/-- `∫_y λ_t^{raw}(y − z) dy ≤ 64`. -/
private theorem la_lamRaw_mass_le (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 < t) (z : ℝ × ℝ) :
    ∫ y in torusBox N, lamRaw N t y z ≤ 64 := by
  have h1 := sphereLam_integral N ht z
  simp only [sphereLam] at h1
  rw [integral_const_mul] at h1
  have h2 := la_c_sq_ge N ht
  have h3 : 0 ≤ ∫ y in torusBox N, lamRaw N t y z :=
    setIntegral_nonneg (la_measurableSet_box N) fun y _ => la_lamRaw_nonneg N t y z
  nlinarith

/-! ### The displacement under `P_{n−1}`, §42.2.3 -/

/-- `|X_x| ≤ N`. -/
private theorem la_chord_norm_le (N : ℕ) (x : ℝ × ℝ) : ‖chordVec N x‖ ≤ N := by
  have hπ := Real.pi_gt_three
  have hsq : ‖chordVec N x‖ ^ 2 = 2 * ((N : ℝ) / Real.pi) ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_pow]
    have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.1 / N)
    have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.2 / N)
    linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hq : ((N : ℝ) / Real.pi) ^ 2 * Real.pi ^ 2 = (N : ℝ) ^ 2 := by
    field_simp
  have hle : ‖chordVec N x‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    rw [hsq]
    have h0 : 0 ≤ ((N : ℝ) / Real.pi) ^ 2 := sq_nonneg _
    have hπ2 : 2 ≤ Real.pi ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hπ2 h0]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hN two_ne_zero).mp hle

/-- One dyadic shell: `r · κ_s(r²) ≤ (32s²/t) κ_t(r²)` for `t/2 ≤ r ≤ t`. -/
private theorem la_kap_shell {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr1 : t / 2 ≤ r)
    (hr2 : r ≤ t) : r * sphere_kap s (r ^ 2) ≤ 32 * s ^ 2 / t * sphere_kap t (r ^ 2) := by
  unfold sphere_kap
  have hr : 0 < r := by linarith
  have h1 : r * (4 * s ^ 2 / (s ^ 2 + r ^ 2) ^ 2) ≤ 4 * s ^ 2 / r ^ 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : r ^ 4 ≤ (s ^ 2 + r ^ 2) ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg r]
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * s ^ 2)]
  have h2 : 4 * s ^ 2 / r ^ 3 ≤ 32 * s ^ 2 / t ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : t ^ 3 ≤ 8 * r ^ 3 := by
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ t / 2) hr1 3
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * s ^ 2)]
  have h3 : 32 * s ^ 2 / t ^ 3 ≤ 32 * s ^ 2 / t * (4 * t ^ 2 / (t ^ 2 + r ^ 2) ^ 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (t ^ 2 + r ^ 2) ^ 2 ≤ 4 * t ^ 4 := by
      have : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.le hr2 2
      nlinarith
    have h32 : 0 ≤ 32 * s ^ 2 * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h32]
  linarith

/-- The dyadic majorant of `r · κ_s(r²)` for `0 ≤ r ≤ 2^{K+1} s`. -/
private theorem la_kap_disp {s : ℝ} (hs : 0 < s) :
    ∀ (K : ℕ) {r : ℝ}, 0 ≤ r → r ≤ 2 ^ (K + 1) * s →
      r * sphere_kap s (r ^ 2) ≤ s * sphere_kap s (r ^ 2) +
        ∑ k ∈ Finset.range (K + 1),
          16 * s * (1 / 2) ^ k * sphere_kap (2 ^ (k + 1) * s) (r ^ 2) := by
  have kap0 : ∀ t : ℝ, ∀ P : ℝ, 0 ≤ P → 0 ≤ sphere_kap t P := fun t P hP => by
    unfold sphere_kap; positivity
  intro K
  induction K with
  | zero =>
    intro r hr hrK
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one]
    have ha := kap0 s (r ^ 2) (sq_nonneg r)
    have hb := kap0 (2 * s) (r ^ 2) (sq_nonneg r)
    rcases le_or_gt r s with h | h
    · nlinarith [mul_le_mul_of_nonneg_right h ha]
    · have hrK' : r ≤ 2 * s := by simpa using hrK
      have := la_kap_shell (r := r) hs (by positivity : (0 : ℝ) < 2 * s) (by linarith)
        (by linarith)
      have e : 32 * s ^ 2 / (2 * s) = 16 * s := by field_simp; ring
      rw [e] at this
      nlinarith
  | succ K ih =>
    intro r hr hrK
    rw [Finset.sum_range_succ]
    have hnew := kap0 (2 ^ (K + 1 + 1) * s) (r ^ 2) (sq_nonneg r)
    have hc : 0 ≤ 16 * s * (1 / 2 : ℝ) ^ (K + 1) := by positivity
    rcases le_or_gt r (2 ^ (K + 1) * s) with h | h
    · have := ih hr h
      nlinarith [mul_nonneg hc hnew]
    · have hsum : 0 ≤ ∑ k ∈ Finset.range (K + 1),
          16 * s * (1 / 2 : ℝ) ^ k * sphere_kap (2 ^ (k + 1) * s) (r ^ 2) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (kap0 _ _ (sq_nonneg r))
      have hs0 := kap0 s (r ^ 2) (sq_nonneg r)
      have hT : (0 : ℝ) < 2 ^ (K + 1 + 1) * s := by positivity
      have h2 : 2 ^ (K + 1 + 1) * s / 2 ≤ r := by
        rw [pow_succ]; linarith
      have := la_kap_shell hs hT h2 hrK
      have e : 32 * s ^ 2 / (2 ^ (K + 1 + 1) * s) = 16 * s * (1 / 2 : ℝ) ^ (K + 1) := by
        rw [one_div, inv_pow]
        field_simp
        ring
      rw [e] at this
      nlinarith [mul_nonneg hs.le hs0]

/-- `∫_w λ_s(y, w) r_yw dw ≤ 33792 s` for `0 < s ≤ N`. -/
private theorem la_step (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (hsN : s ≤ N) (y : ℝ × ℝ) :
    ∫ w in torusBox N, sphereLam N s y w * ‖chordVec N y - chordVec N w‖ ≤ 33792 * s := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * (N : ℝ) / s) (one_lt_two (α := ℝ))
  have hKs : 2 * (N : ℝ) ≤ 2 ^ (K + 1) * s := by
    rw [div_lt_iff₀ hs] at hK
    have : (2 : ℝ) ^ K ≤ 2 ^ (K + 1) := pow_le_pow_right₀ one_le_two (by omega)
    nlinarith
  set c2 := sphereC N s ^ 2 with hc2
  have hc := sphere_c_sq_le N hs hsN
  have hc0 : 0 ≤ c2 := sq_nonneg _
  set G : ℝ × ℝ → ℝ := fun w => s * lamRaw N s y w + ∑ k ∈ Finset.range (K + 1),
    16 * s * (1 / 2) ^ k * lamRaw N (2 ^ (k + 1) * s) y w with hG
  have hrawc : ∀ t : ℝ, 0 < t → Continuous fun w => lamRaw N t y w := fun t ht => by
    have h := (la_lamRaw_cont N ht).comp
      ((continuous_const (y := y)).prodMk (continuous_id (X := ℝ × ℝ)))
    simpa only [Function.comp_def, id] using h
  have hGc : Continuous G := by
    refine (continuous_const.mul (hrawc s hs)).add ?_
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (hrawc _ (by positivity))
  have hpt : ∀ w, sphereLam N s y w * ‖chordVec N y - chordVec N w‖ ≤ c2 * G w := by
    intro w
    set r := ‖chordVec N y - chordVec N w‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have hrK : r ≤ 2 ^ (K + 1) * s := by
      have := norm_sub_le (chordVec N y) (chordVec N w)
      have := la_chord_norm_le N y
      have := la_chord_norm_le N w
      linarith
    have hd := la_kap_disp hs K hr0 hrK
    simp only [hG, sphereLam, la_lamRaw_eq_kap N hs.ne', la_lamRaw_eq_kap N (by positivity :
      (2 : ℝ) ^ (_ + 1) * s ≠ 0)]
    rw [← hr]
    calc c2 * sphere_kap s (r ^ 2) * r = c2 * (r * sphere_kap s (r ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hc0
  have hint : Integrable (fun w => sphereLam N s y w * ‖chordVec N y - chordVec N w‖)
      (volume.restrict (torusBox N)) :=
    la_integrableOn N ((la_lam_left N hs y).mul
      ((continuous_const.sub (la_chord_cont N)).norm))
  have hGi : Integrable (fun w => c2 * G w) (volume.restrict (torusBox N)) :=
    la_integrableOn N (continuous_const.mul hGc)
  have hle := setIntegral_mono hint hGi hpt
  have hrawI : ∀ t : ℝ, 0 < t → Integrable (fun w => lamRaw N t y w)
      (volume.restrict (torusBox N)) := fun t ht => la_integrableOn N (hrawc t ht)
  have hraw64 : ∀ t : ℝ, 0 < t → ∫ w in torusBox N, lamRaw N t y w ≤ 64 := fun t ht => by
    simp_rw [la_lamRaw_symm N t y]
    exact la_lamRaw_mass_le N ht y
  have hGint : ∫ w in torusBox N, G w = s * (∫ w in torusBox N, lamRaw N s y w) +
      ∑ k ∈ Finset.range (K + 1), 16 * s * (1 / 2) ^ k *
        ∫ w in torusBox N, lamRaw N (2 ^ (k + 1) * s) y w := by
    rw [hG, integral_add ((hrawI s hs).const_mul s)
      (integrable_finsetSum _ fun k _ => (hrawI _ (by positivity)).const_mul _),
      integral_const_mul, integral_finsetSum _ fun k _ => (hrawI _ (by positivity)).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact integral_const_mul _ _
  have hGle : ∫ w in torusBox N, G w ≤ 33 * s * 64 := by
    rw [hGint]
    have h1 : s * (∫ w in torusBox N, lamRaw N s y w) ≤ s * 64 :=
      mul_le_mul_of_nonneg_left (hraw64 s hs) hs.le
    have h2 : ∑ k ∈ Finset.range (K + 1), 16 * s * (1 / 2 : ℝ) ^ k *
        ∫ w in torusBox N, lamRaw N (2 ^ (k + 1) * s) y w ≤
        ∑ k ∈ Finset.range (K + 1), 16 * s * (1 / 2 : ℝ) ^ k * 64 :=
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hraw64 _ (by positivity)) (by positivity)
    have h3 : ∑ k ∈ Finset.range (K + 1), 16 * s * (1 / 2 : ℝ) ^ k * 64 ≤ 32 * s * 64 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have := sum_geometric_two_le (K + 1)
      nlinarith
    linarith
  have hG0 : 0 ≤ ∫ w in torusBox N, G w := by
    refine setIntegral_nonneg (la_measurableSet_box N) fun w _ => ?_
    have := la_lamRaw_nonneg N s y w
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (la_lamRaw_nonneg N _ y w))
  rw [integral_const_mul] at hle
  calc _ ≤ c2 * ∫ w in torusBox N, G w := hle
    _ ≤ 16 * (33 * s * 64) := mul_le_mul hc hGle hG0 (by norm_num)
    _ = 33792 * s := by ring

/-- `(P_{n−1} * r_{x·})(y) ≤ r_xy + 33792 (2^n − 1)` for `2^n ≤ N`. -/
private theorem la_disp (N : ℕ) [NeZero N] :
    ∀ n : ℕ, (2 : ℝ) ^ n ≤ N → ∀ x y : ℝ × ℝ,
      convPrev N n (fun z => ‖chordVec N x - chordVec N z‖) y ≤
        ‖chordVec N x - chordVec N y‖ + 33792 * (2 ^ n - 1) := by
  have hdc : ∀ x : ℝ × ℝ, Continuous fun z => ‖chordVec N x - chordVec N z‖ := fun x =>
    (continuous_const.sub (la_chord_cont N)).norm
  intro n
  induction n with
  | zero =>
    intro _ x y
    simp only [convPrev, pow_zero, sub_self, mul_zero, add_zero, le_refl]
  | succ n ih =>
    intro hN x y
    have hn : (2 : ℝ) ^ n ≤ N :=
      le_trans (pow_le_pow_right₀ one_le_two (by omega)) hN
    have hs : (0 : ℝ) < 2 ^ n := by positivity
    set S : ℝ := 33792 * (2 ^ n - 1)
    rw [la_convPrev_succ N (hdc x) n]
    have h1 : pair_lamOp N (2 ^ n) (convPrev N n fun z => ‖chordVec N x - chordVec N z‖) y ≤
        pair_lamOp N (2 ^ n) (fun w => S + 1 * ‖chordVec N x - chordVec N w‖) y :=
      la_lamOp_mono N hs (v := fun w => S + 1 * ‖chordVec N x - chordVec N w‖)
        (la_convPrev_cont N (hdc x) n) (continuous_const.add (continuous_const.mul (hdc x)))
        (fun w => by have := ih hn x w; beta_reduce; linarith) y
    rw [la_lamOp_affine N hs (hdc x)] at h1
    have h2 : pair_lamOp N (2 ^ n) (fun w => ‖chordVec N x - chordVec N w‖) y ≤
        pair_lamOp N (2 ^ n) (fun w => ‖chordVec N x - chordVec N y‖ + 1 *
          ‖chordVec N y - chordVec N w‖) y :=
      la_lamOp_mono N hs (u := fun w => ‖chordVec N x - chordVec N w‖)
        (v := fun w => ‖chordVec N x - chordVec N y‖ + 1 * ‖chordVec N y - chordVec N w‖)
        (hdc x) (continuous_const.add (continuous_const.mul (hdc y)))
        (fun w => by
          have := norm_sub_le_norm_sub_add_norm_sub (chordVec N x) (chordVec N y) (chordVec N w)
          beta_reduce
          linarith) y
    rw [la_lamOp_affine N hs (hdc y)] at h2
    have h3 := la_step N hs hn y
    change ∫ w in torusBox N, sphereLam N (2 ^ n) y w * ‖chordVec N y - chordVec N w‖ ≤ _ at h3
    unfold pair_lamOp at h1 h2 ⊢
    beta_reduce at h1 h2 ⊢
    have e : (33792 : ℝ) * (2 ^ (n + 1) - 1) = S + 33792 * 2 ^ n := by
      simp only [S, pow_succ]; ring
    rw [e]
    linarith

/-- If `u ≥ L(1 − r_x·/ρ)` with `ρ = 67584 · 2^n` and `2^n ≤ N`, then `(P_{n−1} * u)(x) ≥ L/2`:
half the mass of `P_{n−1}(x, ·)` lies in the chord ball of radius `ρ`. -/
private theorem la_lower (N : ℕ) [NeZero N] {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) {L : ℝ} (hL : 0 ≤ L)
    {u : ℝ × ℝ → ℝ} (hu : Continuous u) (x : ℝ × ℝ)
    (hpt : ∀ y, L + -(L / (67584 * 2 ^ n)) * ‖chordVec N x - chordVec N y‖ ≤ u y) :
    L / 2 ≤ convPrev N n u x := by
  have hdc : Continuous fun z => ‖chordVec N x - chordVec N z‖ :=
    (continuous_const.sub (la_chord_cont N)).norm
  have h1 := la_convPrev_mono N
    (u := fun y => L + -(L / (67584 * 2 ^ n)) * ‖chordVec N x - chordVec N y‖) (v := u)
    (continuous_const.add (continuous_const.mul hdc)) hu hpt n x
  rw [la_convPrev_affine N hdc] at h1
  have h2 := la_disp N n hn x x
  rw [sub_self, norm_zero, zero_add] at h2
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hρ : (0 : ℝ) < 67584 * 2 ^ n := by positivity
  have hq : 0 ≤ L / (67584 * 2 ^ n) := div_nonneg hL hρ.le
  have h3 : L / (67584 * 2 ^ n) * (33792 * (2 ^ n - 1)) ≤ L / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hρ two_pos]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hq]

/-! ### The pair kernel `k_s` -/

/-- `λ_s(y − z) = c_s² · 4s²/(s² + r_yz²)²`. -/
private theorem la_lam_eq (N : ℕ) {s : ℝ} (hs : 0 < s) (y z : ℝ × ℝ) :
    sphereLam N s y z = sphereC N s ^ 2 *
      (4 * s ^ 2 / (s ^ 2 + ‖chordVec N y - chordVec N z‖ ^ 2) ^ 2) := by
  have : 0 < s ^ 2 + ‖chordVec N y - chordVec N z‖ ^ 2 := by positivity
  unfold sphereLam lamRaw
  field_simp

/-- `k_s(y; i, k) = r_ik² · 4c_s²s²/((s² + r_yi²)(s² + r_yk²))`. -/
private theorem la_kSph_eq (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (y : ℝ × ℝ) (i k : Site N) :
    kSph N s y i k = ‖siteVec N i - siteVec N k‖ ^ 2 * (4 * sphereC N s ^ 2 * s ^ 2 /
      ((s ^ 2 + ‖chordVec N y - siteVec N i‖ ^ 2) *
        (s ^ 2 + ‖chordVec N y - siteVec N k‖ ^ 2))) := by
  have hI : 0 < s ^ 2 + ‖chordVec N y - siteVec N i‖ ^ 2 := by positivity
  have hK : 0 < s ^ 2 + ‖chordVec N y - siteVec N k‖ ^ 2 := by positivity
  unfold kSph
  rw [la_lam_eq N hs, la_lam_eq N hs]
  change ‖siteVec N i - siteVec N k‖ ^ 2 * Real.sqrt (sphereC N s ^ 2 * (4 * s ^ 2 /
      (s ^ 2 + ‖chordVec N y - siteVec N i‖ ^ 2) ^ 2) * (sphereC N s ^ 2 * (4 * s ^ 2 /
      (s ^ 2 + ‖chordVec N y - siteVec N k‖ ^ 2) ^ 2))) = _
  rw [show sphereC N s ^ 2 * (4 * s ^ 2 / (s ^ 2 + ‖chordVec N y - siteVec N i‖ ^ 2) ^ 2) *
      (sphereC N s ^ 2 * (4 * s ^ 2 / (s ^ 2 + ‖chordVec N y - siteVec N k‖ ^ 2) ^ 2)) =
      (4 * sphereC N s ^ 2 * s ^ 2 / ((s ^ 2 + ‖chordVec N y - siteVec N i‖ ^ 2) *
        (s ^ 2 + ‖chordVec N y - siteVec N k‖ ^ 2))) ^ 2 by field_simp]
  rw [Real.sqrt_sq (by positivity)]

private theorem la_kSph_nonneg (N : ℕ) [NeZero N] (s : ℝ) (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ kSph N s y i k := by
  unfold kSph
  positivity

/-- The lower bound of `k_R(y; i, k)` for `r_yi ≤ aR`:
`k_R ≥ 4c_R² r_ik² R²/((R² + a²R²)(R² + 2a²R² + 2r_ik²))`. -/
private theorem la_kSph_lower (N : ℕ) [NeZero N] {R a : ℝ} (hR : 0 < R)
    (y : ℝ × ℝ) (i k : Site N) (hyi : ‖chordVec N y - siteVec N i‖ ≤ a * R) :
    4 * sphereC N R ^ 2 * (‖siteVec N i - siteVec N k‖ ^ 2 * R ^ 2) /
        ((R ^ 2 + a ^ 2 * R ^ 2) * (R ^ 2 + 2 * a ^ 2 * R ^ 2 +
          2 * ‖siteVec N i - siteVec N k‖ ^ 2)) ≤ kSph N R y i k := by
  rw [la_kSph_eq N hR]
  set r := ‖siteVec N i - siteVec N k‖
  set ρi := ‖chordVec N y - siteVec N i‖
  set ρk := ‖chordVec N y - siteVec N k‖
  have hρi0 : 0 ≤ ρi := norm_nonneg _
  have hr0 : 0 ≤ r := norm_nonneg _
  have hρk : ρk ≤ ρi + r := by
    have := norm_sub_le_norm_sub_add_norm_sub (chordVec N y) (siteVec N i) (siteVec N k)
    simpa [ρk, ρi, r] using this
  have hρk0 : 0 ≤ ρk := norm_nonneg _
  have h1 : R ^ 2 + ρi ^ 2 ≤ R ^ 2 + a ^ 2 * R ^ 2 := by
    have := pow_le_pow_left₀ hρi0 hyi 2
    nlinarith
  have h2 : R ^ 2 + ρk ^ 2 ≤ R ^ 2 + 2 * a ^ 2 * R ^ 2 + 2 * r ^ 2 := by
    have e1 := pow_le_pow_left₀ hρk0 hρk 2
    have e2 := pow_le_pow_left₀ hρi0 hyi 2
    nlinarith [sq_nonneg (ρi - r)]
  have hD : 0 < (R ^ 2 + ρi ^ 2) * (R ^ 2 + ρk ^ 2) := by positivity
  have hle : (R ^ 2 + ρi ^ 2) * (R ^ 2 + ρk ^ 2) ≤
      (R ^ 2 + a ^ 2 * R ^ 2) * (R ^ 2 + 2 * a ^ 2 * R ^ 2 + 2 * r ^ 2) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [mul_div_assoc', show 4 * sphereC N R ^ 2 * (r ^ 2 * R ^ 2) = r ^ 2 *
    (4 * sphereC N R ^ 2 * R ^ 2) by ring]
  exact div_le_div_of_nonneg_left (by positivity) hD hle

/-- `k_s(y; i, k) ≤ 128 (s²/(s² + r_yi²) + s²/(s² + r_yk²))` for `0 < s ≤ N`. -/
private theorem la_kSph_upper (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (hsN : s ≤ N)
    (y : ℝ × ℝ) (i k : Site N) :
    kSph N s y i k ≤ 128 * (s ^ 2 / (s ^ 2 + ‖chordVec N y - siteVec N i‖ ^ 2) +
      s ^ 2 / (s ^ 2 + ‖chordVec N y - siteVec N k‖ ^ 2)) := by
  rw [la_kSph_eq N hs]
  have hc := sphere_c_sq_le N hs hsN
  set r := ‖siteVec N i - siteVec N k‖
  set a := ‖chordVec N y - siteVec N i‖
  set b := ‖chordVec N y - siteVec N k‖
  have hr : r ≤ a + b := by
    have := norm_sub_le_norm_sub_add_norm_sub (siteVec N i) (chordVec N y) (siteVec N k)
    rw [norm_sub_rev (siteVec N i) (chordVec N y)] at this
    exact this
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr2 : r ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    have := pow_le_pow_left₀ hr0 hr 2
    nlinarith [sq_nonneg (a - b)]
  have hA : 0 < s ^ 2 + a ^ 2 := by positivity
  have hB : 0 < s ^ 2 + b ^ 2 := by positivity
  have hc0 : 0 ≤ sphereC N s ^ 2 := sq_nonneg _
  have e1 : r ^ 2 * (4 * sphereC N s ^ 2 * s ^ 2 / ((s ^ 2 + a ^ 2) * (s ^ 2 + b ^ 2))) ≤
      (2 * a ^ 2 + 2 * b ^ 2) * (4 * 16 * s ^ 2 / ((s ^ 2 + a ^ 2) * (s ^ 2 + b ^ 2))) := by
    apply mul_le_mul hr2 _ (by positivity) (by positivity)
    gcongr
  have e2 : (2 * a ^ 2 + 2 * b ^ 2) * (4 * 16 * s ^ 2 / ((s ^ 2 + a ^ 2) * (s ^ 2 + b ^ 2))) =
      128 * (a ^ 2 / (s ^ 2 + a ^ 2) * (s ^ 2 / (s ^ 2 + b ^ 2)) +
        b ^ 2 / (s ^ 2 + b ^ 2) * (s ^ 2 / (s ^ 2 + a ^ 2))) := by
    field_simp
    ring
  have f1 : a ^ 2 / (s ^ 2 + a ^ 2) ≤ 1 := (div_le_one hA).mpr (by nlinarith [sq_nonneg s])
  have f2 : b ^ 2 / (s ^ 2 + b ^ 2) ≤ 1 := (div_le_one hB).mpr (by nlinarith [sq_nonneg s])
  have g1 : a ^ 2 / (s ^ 2 + a ^ 2) * (s ^ 2 / (s ^ 2 + b ^ 2)) ≤ s ^ 2 / (s ^ 2 + b ^ 2) :=
    mul_le_of_le_one_left (by positivity) f1
  have g2 : b ^ 2 / (s ^ 2 + b ^ 2) * (s ^ 2 / (s ^ 2 + a ^ 2)) ≤ s ^ 2 / (s ^ 2 + a ^ 2) :=
    mul_le_of_le_one_left (by positivity) f2
  rw [e2] at e1
  linarith

/-- `R²/(R² + P) ≤ 4R² Σ_{j ≤ K} κ_{2^j R}(P)` for `P ≤ (2^K R)²`. -/
private theorem la_dyadic_cover {R : ℝ} (hR : 0 < R) :
    ∀ (K : ℕ) {P : ℝ}, 0 ≤ P → P ≤ (2 ^ K * R) ^ 2 →
      R ^ 2 / (R ^ 2 + P) ≤ 4 * R ^ 2 * ∑ m ∈ Finset.range (K + 1), sphere_kap (2 ^ m * R) P := by
  have kap_nonneg : ∀ s P : ℝ, 0 ≤ P → 0 ≤ sphere_kap s P := fun s P hP => by
    unfold sphere_kap; positivity
  intro K
  induction K with
  | zero =>
    intro P hP hPK
    simp only [pow_zero, one_mul] at hPK
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, sphere_kap]
    have hA : 0 < R ^ 2 + P := by positivity
    have h1 : R ^ 2 / (R ^ 2 + P) ≤ 1 := (div_le_one hA).mpr (by linarith)
    have h2 : 1 ≤ 4 * R ^ 2 * (4 * R ^ 2 / (R ^ 2 + P) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have : (R ^ 2 + P) ^ 2 ≤ (2 * R ^ 2) ^ 2 := by
        gcongr
        linarith
      nlinarith
    linarith
  | succ K ih =>
    intro P hP hPK
    rw [Finset.sum_range_succ, mul_add]
    have hk := kap_nonneg (2 ^ (K + 1) * R) P hP
    by_cases hc : P ≤ (2 ^ K * R) ^ 2
    · have := ih hP hc
      nlinarith [sq_nonneg R]
    · push Not at hc
      set s := 2 ^ (K + 1) * R with hs
      have hs2 : s ^ 2 = 4 * (2 ^ K * R) ^ 2 := by rw [hs, pow_succ]; ring
      have hs0 : 0 < s ^ 2 := by positivity
      have hS : 0 ≤ 4 * R ^ 2 * ∑ m ∈ Finset.range (K + 1), sphere_kap (2 ^ m * R) P :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => kap_nonneg _ P hP)
      have hP0 : 0 < P := lt_of_le_of_lt (by positivity) hc
      have h1 : R ^ 2 / (R ^ 2 + P) ≤ 4 * R ^ 2 / s ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hs0]
        nlinarith [sq_nonneg R]
      have h2 : 4 * R ^ 2 / s ^ 2 ≤ 4 * R ^ 2 * sphere_kap s P := by
        unfold sphere_kap
        rw [div_le_iff₀ hs0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : (s ^ 2 + P) ^ 2 ≤ (2 * s ^ 2) ^ 2 := by
          gcongr
          linarith
        nlinarith [sq_nonneg R,
          mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * R ^ 2)]
      linarith

/-- `s²/(s² + P) ≤ s²/R² + 4s² Σ_{j ≤ K} κ_{2^j s}(P)` for `R = 2^K s` and every `P ≥ 0`. -/
private theorem la_phi_split {s : ℝ} (hs : 0 < s) (K : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    s ^ 2 / (s ^ 2 + P) ≤ s ^ 2 / (2 ^ K * s) ^ 2 +
      4 * s ^ 2 * ∑ j ∈ Finset.range (K + 1), sphere_kap (2 ^ j * s) P := by
  have h0 : 0 ≤ s ^ 2 / (2 ^ K * s) ^ 2 := by positivity
  have h1 : 0 ≤ 4 * s ^ 2 * ∑ j ∈ Finset.range (K + 1), sphere_kap (2 ^ j * s) P :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by unfold sphere_kap; positivity)
  rcases le_or_gt P ((2 ^ K * s) ^ 2) with h | h
  · have := la_dyadic_cover hs K hP h
    linarith
  · have : s ^ 2 / (s ^ 2 + P) ≤ s ^ 2 / (2 ^ K * s) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [sq_nonneg s])
    linarith

/-! ### The upper bound of the composite kernel -/

/-- One factor `Λ_s` preserves `v ≤ c + g` with `g ≥ 0`, and the integral of `g`. -/
private theorem la_up_lam (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) {v g : ℝ × ℝ → ℝ} {c : ℝ}
    (hv : Continuous v) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (hvg : ∀ y, v y ≤ c + g y) :
    (∀ y, pair_lamOp N s v y ≤ c + pair_lamOp N s g y) ∧ (∀ y, 0 ≤ pair_lamOp N s g y) ∧
      ∫ y in torusBox N, pair_lamOp N s g y = ∫ y in torusBox N, g y := by
  refine ⟨fun y => ?_, fun y => ?_, la_lamOp_int N hs hg⟩
  · have := la_lamOp_mono N hs (v := fun w => c + 1 * g w) hv
      (continuous_const.add (continuous_const.mul hg)) (fun w => by simp [hvg w]) y
    rw [la_lamOp_affine N hs hg] at this
    linarith
  · exact setIntegral_nonneg (la_measurableSet_box N) fun w _ =>
      mul_nonneg (sphereLam_pos N hs y w).le (hg0 w)

/-- `P_{m−1}` preserves `v ≤ c + g` with `g ≥ 0`, and the integral of `g`. -/
private theorem la_up_conv (N : ℕ) [NeZero N] {v g : ℝ × ℝ → ℝ} {c : ℝ}
    (hv : Continuous v) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (hvg : ∀ y, v y ≤ c + g y) :
    ∀ m : ℕ, (∀ y, convPrev N m v y ≤ c + convPrev N m g y) ∧ (∀ y, 0 ≤ convPrev N m g y) ∧
      ∫ y in torusBox N, convPrev N m g y = ∫ y in torusBox N, g y := by
  intro m
  induction m with
  | zero => exact ⟨hvg, hg0, rfl⟩
  | succ m ih =>
    rw [la_convPrev_succ N hv, la_convPrev_succ N hg]
    obtain ⟨h1, h2, h3⟩ := la_up_lam N (s := 2 ^ m) (by positivity) (la_convPrev_cont N hv m)
      (la_convPrev_cont N hg m) ih.2.1 ih.1
    exact ⟨h1, h2, h3.trans ih.2.2⟩

/-- `K_{m+k,m}` preserves `v ≤ c + g` with `g ≥ 0`, and the integral of `g`. -/
private theorem la_up_kk (N : ℕ) [NeZero N] {v g : ℝ × ℝ → ℝ} {c : ℝ}
    (hv : Continuous v) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (hvg : ∀ y, v y ≤ c + g y)
    (m : ℕ) : ∀ k : ℕ, (∀ y, pair_kkOp N m k v y ≤ c + pair_kkOp N m k g y) ∧
      (∀ y, 0 ≤ pair_kkOp N m k g y) ∧
      ∫ y in torusBox N, pair_kkOp N m k g y = ∫ y in torusBox N, g y := by
  intro k
  induction k with
  | zero => exact ⟨hvg, hg0, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := la_up_lam N (s := 2 ^ (m + k + 1)) (by positivity)
      (la_kkOp_cont N hv m k) (la_kkOp_cont N hg m k) ih.2.1 ih.1
    exact ⟨h1, h2, h3.trans ih.2.2⟩

/-- `(K_{n,m} * P_{m−1} * k_{r₀}(·; i, k))(x) ≤ 2^{23}/2^{n−m}` for `m < n`, `2^n ≤ N`,
`r₀ = 2^m`. -/
private theorem la_upper (N : ℕ) [NeZero N] {m n : ℕ} (hmn : m < n) (hnN : (2 : ℝ) ^ n ≤ N)
    (i k : Site N) (x : ℝ × ℝ) :
    ∫ y in torusBox N, kerK N m (n - m) x y *
        convPrev N m (fun y' => kSph N (2 ^ m) y' i k) y ≤ 2 ^ 23 / 2 ^ (n - m) := by
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_lt hmn
  have hnm : n - m = K + 1 := by omega
  set r₀ : ℝ := 2 ^ m with hr₀
  have hr0 : 0 < r₀ := by positivity
  have hRe : (2 : ℝ) ^ n = 2 ^ (K + 1) * r₀ := by rw [hK, hr₀, ← pow_add]; ring_nf
  have hr0N : r₀ ≤ N := le_trans (pow_le_pow_right₀ one_le_two (by omega)) hnN
  set c0 : ℝ := 256 * (r₀ ^ 2 / (2 ^ (K + 1) * r₀) ^ 2) with hc0
  set g : ℝ × ℝ → ℝ := fun y => 512 * r₀ ^ 2 * ∑ j ∈ Finset.range (K + 1 + 1),
    (lamRaw N (2 ^ j * r₀) y (siteEmb i) + lamRaw N (2 ^ j * r₀) y (siteEmb k)) with hg
  have hrawc : ∀ (t : ℝ), 0 < t → ∀ z : ℝ × ℝ, Continuous fun y => lamRaw N t y z :=
    fun t ht z => la_lamRaw_left N ht z
  have hgc : Continuous g := continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (hrawc _ (by positivity) _).add (hrawc _ (by positivity) _))
  have hg0 : ∀ y, 0 ≤ g y := fun y => mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    add_nonneg (la_lamRaw_nonneg N _ _ _) (la_lamRaw_nonneg N _ _ _))
  have hvc : Continuous fun y => kSph N r₀ y i k := la_kSph_cont N hr0 i k
  have hvg : ∀ y, kSph N r₀ y i k ≤ c0 + g y := by
    intro y
    have hu := la_kSph_upper N hr0 hr0N y i k
    have hsplit : ∀ l : Site N, r₀ ^ 2 / (r₀ ^ 2 + ‖chordVec N y - siteVec N l‖ ^ 2) ≤
        r₀ ^ 2 / (2 ^ (K + 1) * r₀) ^ 2 + 4 * r₀ ^ 2 * ∑ j ∈ Finset.range (K + 1 + 1),
          lamRaw N (2 ^ j * r₀) y (siteEmb l) := by
      intro l
      have := la_phi_split hr0 (K + 1) (sq_nonneg ‖chordVec N y - siteVec N l‖)
      simp only [la_lamRaw_eq_kap N (by positivity : (2 : ℝ) ^ _ * r₀ ≠ 0)]
      exact this
    have hi := hsplit i
    have hk := hsplit k
    simp only [hg, hc0, Finset.sum_add_distrib]
    nlinarith
  obtain ⟨hc1, hc2, hc3⟩ := la_up_conv N hvc hgc hg0 hvg m
  obtain ⟨hk1, hk2, hk3⟩ := la_up_kk N (la_convPrev_cont N hvc m) (la_convPrev_cont N hgc m)
    hc2 hc1 m K
  have hR : (0 : ℝ) < 2 ^ (m + K + 1) := by positivity
  have hRN : (2 : ℝ) ^ (m + K + 1) ≤ N := by rw [← hK]; exact hnN
  have hcalc := la_kerK_op N (la_convPrev_cont N hvc m) m K x
  rw [hnm, hcalc]
  change pair_lamOp N (2 ^ (m + K + 1)) (pair_kkOp N m K (convPrev N m
    fun y' => kSph N (2 ^ m) y' i k)) x ≤ _
  obtain ⟨hl1, -, -⟩ := la_up_lam N hR (la_kkOp_cont N (la_convPrev_cont N hvc m) m K)
    (la_kkOp_cont N (la_convPrev_cont N hgc m) m K) hk2 hk1
  have hfin := la_lamOp_le_int N hR hRN (la_kkOp_cont N (la_convPrev_cont N hgc m) m K) hk2 x
  rw [hk3, hc3] at hfin
  -- the integral of `g`
  have hrawI : ∀ (t : ℝ), 0 < t → ∀ z : ℝ × ℝ, Integrable (fun y => lamRaw N t y z)
      (volume.restrict (torusBox N)) := fun t ht z => la_integrableOn N (hrawc t ht z)
  have hgint : ∫ y in torusBox N, g y ≤ 512 * r₀ ^ 2 * ((K + 1 + 1 : ℕ) * 128) := by
    simp only [hg]
    rw [integral_const_mul, integral_finsetSum
      (f := fun j y => lamRaw N (2 ^ j * r₀) y (siteEmb i) + lamRaw N (2 ^ j * r₀) y (siteEmb k))
      _ fun j _ =>
      (hrawI _ (by positivity) _).add (hrawI _ (by positivity) _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ ∑ j ∈ Finset.range (K + 1 + 1), (128 : ℝ) := Finset.sum_le_sum fun j _ => by
          rw [integral_add (hrawI _ (by positivity) _) (hrawI _ (by positivity) _)]
          linarith [la_lamRaw_mass_le N (by positivity : (0 : ℝ) < 2 ^ j * r₀) (siteEmb i),
            la_lamRaw_mass_le N (by positivity : (0 : ℝ) < 2 ^ j * r₀) (siteEmb k)]
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- the arithmetic
  have hkey : pair_lamOp N (2 ^ (m + K + 1)) (pair_kkOp N m K (convPrev N m
      fun y' => kSph N (2 ^ m) y' i k)) x ≤
      c0 + 64 / (2 ^ (m + K + 1)) ^ 2 * (512 * r₀ ^ 2 * ((K + 1 + 1 : ℕ) * 128)) := by
    have := hl1 x
    have h64 : 0 ≤ 64 / ((2 : ℝ) ^ (m + K + 1)) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hgint h64]
  refine hkey.trans ?_
  set t : ℝ := 2 ^ (K + 1) with ht
  have ht1 : 1 ≤ t := one_le_pow₀ one_le_two
  have hKt : ((K + 1 + 1 : ℕ) : ℝ) ≤ t := by
    have : K + 1 + 1 ≤ 2 ^ (K + 1) := by
      have := Nat.lt_two_pow_self (n := K + 1)
      omega
    rw [ht]
    exact_mod_cast this
  have hRt : (2 : ℝ) ^ (m + K + 1) = r₀ * t := by rw [ht, hr₀, ← pow_add]; ring_nf
  rw [hRt, hc0]
  have ht0 : 0 < t := by positivity
  have e1 : 256 * (r₀ ^ 2 / (t * r₀) ^ 2) = 256 / t ^ 2 := by field_simp
  have e2 : 64 / (r₀ * t) ^ 2 * (512 * r₀ ^ 2 * (((K + 1 + 1 : ℕ) : ℝ) * 128)) =
      2 ^ 22 * ((K + 1 + 1 : ℕ) : ℝ) / t ^ 2 := by field_simp; ring
  rw [e1, e2, ← add_div, div_le_div_iff₀ (by positivity) ht0]
  nlinarith

/-! ### Linearity in the rows -/

private theorem la_int_sum (N : ℕ) [NeZero N] {κ : ℝ × ℝ → ℝ} (hκ : Continuous κ)
    (W : Site N → Site N → ℝ) {u : Site N → Site N → ℝ × ℝ → ℝ}
    (hu : ∀ i k, Continuous (u i k)) :
    ∫ y in torusBox N, κ y * ∑ i, ∑ k, W i k * u i k y =
      ∑ i, ∑ k, W i k * ∫ y in torusBox N, κ y * u i k y := by
  have hI : ∀ i k, Integrable (fun y => W i k * (κ y * u i k y)) (volume.restrict (torusBox N)) :=
    fun i k => la_integrableOn N (continuous_const.mul (hκ.mul (hu i k)))
  simp_rw [Finset.mul_sum, mul_left_comm (κ _) (W _ _)]
  rw [integral_finsetSum (f := fun i y => ∑ k, W i k * (κ y * u i k y)) _
    fun i _ => integrable_finsetSum _ fun k _ => hI i k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum (f := fun k y => W i k * (κ y * u i k y)) _ fun k _ => hI i k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact integral_const_mul _ _

private theorem la_convPrev_sum (N : ℕ) [NeZero N] (W : Site N → Site N → ℝ)
    {u : Site N → Site N → ℝ × ℝ → ℝ} (hu : ∀ i k, Continuous (u i k)) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n (fun y => ∑ i, ∑ k, W i k * u i k y) x =
      ∑ i, ∑ k, W i k * convPrev N n (u i k) x := by
  cases n with
  | zero => rfl
  | succ n =>
    have hκ : Continuous fun y => kerP N n x y := by
      have h := (la_kerP_cont N n).comp
        ((continuous_const (y := x)).prodMk (continuous_id (X := ℝ × ℝ)))
      simpa only [Function.comp_def, id] using h
    exact la_int_sum N hκ W hu

/-- `Q_n(x) = Σ_{i,k} W_ik (P_{n−1} * k_R(·; i, k))(x)` for `1 ≤ R = 2^n ≤ N`. -/
private theorem la_testQ_eq {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) {n : ℕ}
    (hnN : (2 : ℝ) ^ n ≤ N) (x : ℝ × ℝ) :
    testQ W n x = ∑ i, ∑ k, W i k * convPrev N n (fun y => kSph N (2 ^ n) y i k) x := by
  obtain ⟨C, -, hC⟩ := sphere_identities
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hf : (fun y => ∑ i, rowEn W (sphereTest N (2 ^ n) y) i) =
      fun y => ∑ i, ∑ k, W i k * kSph N (2 ^ n) y i k := by
    funext y
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [(hC N (2 ^ n) h1 hnN y i k).1]
    rfl
  unfold testQ
  rw [hf]
  exact la_convPrev_sum N W (fun i k => la_kSph_cont N (by positivity) i k) n x

/-- `B_{n,m}(x) = Σ_{i,k} W_ik β_ik(x)` for `m < n`, `2^n ≤ N`, with the pair differences
`β_ik = P_{n−1} * k_R − K_{n,m} * P_{m−1} * k_{r₀}` of §42.2.2. -/
private theorem la_testB_eq {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) {m n : ℕ}
    (hmn : m < n) (hnN : (2 : ℝ) ^ n ≤ N) (x : ℝ × ℝ) :
    testB W n m x = ∑ i, ∑ k, W i k * (convPrev N n (fun y => kSph N (2 ^ n) y i k) x -
      ∫ y in torusBox N, kerK N m (n - m) x y *
        convPrev N m (fun y' => kSph N (2 ^ m) y' i k) y) := by
  have hmN : (2 : ℝ) ^ m ≤ N := le_trans (pow_le_pow_right₀ one_le_two hmn.le) hnN
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_lt hmn
  have hnm : n - m = K + 1 := by omega
  have hκ : Continuous fun y => kerK N m (n - m) x y := by
    rw [hnm]
    have h := (la_kerK_cont N m K).comp
      ((continuous_const (y := x)).prodMk (continuous_id (X := ℝ × ℝ)))
    simpa only [Function.comp_def, id] using h
  have hQm : (fun y => testQ W m y) = fun y => ∑ i, ∑ k, W i k *
      convPrev N m (fun y' => kSph N (2 ^ m) y' i k) y :=
    funext fun y => la_testQ_eq W hmN y
  unfold testB
  simp only [show ¬n ≤ m by omega, ↓reduceIte]
  rw [la_testQ_eq W hnN x]
  simp only [hQm]
  rw [la_int_sum N hκ W (u := fun i k y => convPrev N m (fun y' => kSph N (2 ^ m) y' i k) y)
    fun i k => la_convPrev_cont N (la_kSph_cont N (by positivity) i k) m]
  simp only [← Finset.sum_sub_distrib, mul_sub]

/-! ### Rows -/

/-- `Σ_k W_ik min(1, r_ik²/R²) = α_i q_i(R)` for `W ≥ 0`. -/
private theorem la_rowQR_mul {N : ℕ} [NeZero N] {W : Site N → Site N → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) (R : ℝ) (i : Site N) :
    ∑ k, W i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) = wAlpha W i * rowQR W R i := by
  unfold rowQR wP
  rw [Finset.mul_sum]
  by_cases hα : wAlpha W i = 0
  · have h0 : ∀ k ∈ Finset.univ, W i k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hW i k).mp hα
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h0 k hk, hα]
    simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    field_simp

/-- If `q_i(R) ≥ δ > 0`, then `α_i ≤ (2/δ) Σ_{k : r_ik² ≥ δR²/2} W_ik`. -/
private theorem la_alpha_far {N : ℕ} [NeZero N] {W : Site N → Site N → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (i : Site N)
    (hq : δ ≤ rowQR W R i) :
    wAlpha W i ≤ 2 / δ * ∑ k ∈ Finset.univ.filter
      (fun k => δ / 2 * R ^ 2 ≤ ‖siteVec N i - siteVec N k‖ ^ 2), W i k := by
  have hα0 : 0 ≤ wAlpha W i := Finset.sum_nonneg fun k _ => hW i k
  have hpt : ∀ k, W i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) ≤
      (if δ / 2 * R ^ 2 ≤ ‖siteVec N i - siteVec N k‖ ^ 2 then W i k else 0) + δ / 2 * W i k := by
    intro k
    have hWk := hW i k
    split_ifs with h
    · have : W i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) ≤ W i k * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hWk
      nlinarith
    · push Not at h
      have h1 : ‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2 ≤ δ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have : W i k * min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) ≤ W i k * (δ / 2) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h1) hWk
      linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
  rw [la_rowQR_mul hW, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum] at hsum
  change wAlpha W i * rowQR W R i ≤ _ + δ / 2 * wAlpha W i at hsum
  have h2 : wAlpha W i * δ ≤ wAlpha W i * rowQR W R i := mul_le_mul_of_nonneg_left hq hα0
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  nlinarith

/-- `0 ≤ q_i(R) ≤ 1` for `W ≥ 0`. -/
private theorem la_rowQR_mem {N : ℕ} [NeZero N] {W : Site N → Site N → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) (R : ℝ) (i : Site N) : 0 ≤ rowQR W R i ∧ rowQR W R i ≤ 1 := by
  have hα0 : 0 ≤ wAlpha W i := Finset.sum_nonneg fun k _ => hW i k
  have hP0 : ∀ k, 0 ≤ wP W i k := fun k => div_nonneg (hW i k) hα0
  have hm : ∀ k, 0 ≤ min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) := fun k =>
    le_min zero_le_one (by positivity)
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hP0 k) (hm k), ?_⟩
  calc rowQR W R i ≤ ∑ k, wP W i k := Finset.sum_le_sum fun k _ =>
        mul_le_of_le_one_right (hP0 k) (min_le_left _ _)
    _ ≤ 1 := by
        unfold wP
        rw [← Finset.sum_div]
        exact div_le_one_of_le₀ le_rfl hα0

/-! ### The sphere tests along the centre -/

private theorem la_stereo_cont (c R : ℝ) (X : EuclideanSpace ℝ (Fin 4)) :
    Continuous fun X₀ : EuclideanSpace ℝ (Fin 4) => stereo c R X₀ X := by
  unfold stereo
  have h1 : Continuous fun X₀ : EuclideanSpace ℝ (Fin 4) => c / (1 + ‖R⁻¹ • (X - X₀)‖ ^ 2) :=
    continuous_const.div (by fun_prop) fun _ => by positivity
  have h2 : Continuous fun X₀ : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then 2 * (WithLp.ofLp (R⁻¹ • (X - X₀))) ⟨k, h⟩
      else 1 - ‖R⁻¹ • (X - X₀)‖ ^ 2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    by_cases h : (k : ℕ) < 4
    · simp only [h, dite_true]
      have h3 : Continuous fun X₀ : EuclideanSpace ℝ (Fin 4) => R⁻¹ • (X - X₀) := by fun_prop
      exact continuous_const.mul ((continuous_apply _).comp
        ((PiLp.continuous_ofLp 2 _).comp h3))
    · simp only [h, dite_false]
      fun_prop
  exact h1.smul h2

private theorem la_rowZ_cont {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (R : ℝ) (j : Site N) :
    Continuous fun y => rowZ W (sphereTest N R y) j := by
  have hf : ∀ k, Continuous fun y => sphereTest N R y k := fun k =>
    (la_stereo_cont _ _ _).comp (la_chord_cont N)
  unfold rowZ rowCent
  refine Continuous.div_const ?_ _
  refine (Continuous.norm ?_).pow 2
  exact continuous_finsetSum _ fun k _ => ((hf k).sub (hf j)).const_smul (W j k)

/-- (42.11) at one row: for `r_yj ≤ aR`, `1 ≤ R ≤ N` and `W ≥ 0`,
`Z_j(f_{R,y}) ≥ α_j q_j(R)² / (16 ((1 + a²)(3 + 2a²))²)`. -/
private theorem la_rowZ_lower {N : ℕ} [NeZero N] {W : Site N → Site N → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) {R a : ℝ} (hR1 : 1 ≤ R) (hRN : R ≤ N) (y : ℝ × ℝ)
    (j : Site N) (hyj : ‖chordVec N y - siteVec N j‖ ≤ a * R) :
    wAlpha W j * rowQR W R j ^ 2 / (16 * ((1 + a ^ 2) * (3 + 2 * a ^ 2)) ^ 2) ≤
      rowZ W (sphereTest N R y) j := by
  have hR : 0 < R := by linarith
  obtain ⟨C, -, hC⟩ := sphere_identities
  set c2 := sphereC N R ^ 2 with hc2
  have hcl := la_c_sq_ge N hR
  set D : ℝ := (1 + a ^ 2) * (3 + 2 * a ^ 2) with hD
  have hD0 : 0 < D := by positivity
  set G : ℝ := 4 * c2 / D with hG
  have hG0 : 0 ≤ G := by positivity
  have hα0 : 0 ≤ wAlpha W j := Finset.sum_nonneg fun k _ => hW j k
  have hq0 := (la_rowQR_mem hW R j).1
  -- the pair kernel from below
  have hk : ∀ k, G * min 1 (‖siteVec N j - siteVec N k‖ ^ 2 / R ^ 2) ≤ kSph N R y j k := by
    intro k
    refine le_trans ?_ (la_kSph_lower N hR y j k hyj)
    set r2 := ‖siteVec N j - siteVec N k‖ ^ 2
    have hr2 : 0 ≤ r2 := by positivity
    have hR2 : 0 < R ^ 2 := by positivity
    rw [hG, div_mul_eq_mul_div, div_le_div_iff₀ hD0 (by positivity)]
    have hc0 : 0 ≤ c2 := sq_nonneg _
    rcases le_total r2 (R ^ 2) with h | h
    · rw [min_eq_right ((div_le_one hR2).mpr h)]
      have e : (1 + a ^ 2) * (3 + 2 * a ^ 2) * R ^ 2 * R ^ 2 ≥
          (R ^ 2 + a ^ 2 * R ^ 2) * (R ^ 2 + 2 * a ^ 2 * R ^ 2 + 2 * r2) := by
        have : R ^ 2 + 2 * a ^ 2 * R ^ 2 + 2 * r2 ≤ (3 + 2 * a ^ 2) * R ^ 2 := by nlinarith
        have h1 : 0 ≤ R ^ 2 + a ^ 2 * R ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h1]
      have e2 : r2 / R ^ 2 * ((R ^ 2 + a ^ 2 * R ^ 2) * (R ^ 2 + 2 * a ^ 2 * R ^ 2 + 2 * r2)) ≤
          r2 * R ^ 2 * D := by
        calc _ ≤ r2 / R ^ 2 * ((1 + a ^ 2) * (3 + 2 * a ^ 2) * R ^ 2 * R ^ 2) :=
              mul_le_mul_of_nonneg_left e (by positivity)
          _ = r2 * R ^ 2 * D := by rw [hD]; field_simp
      have h4 : 0 ≤ 4 * c2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left e2 h4]
    · rw [min_eq_left ((one_le_div hR2).mpr h)]
      have e : (R ^ 2 + a ^ 2 * R ^ 2) * (R ^ 2 + 2 * a ^ 2 * R ^ 2 + 2 * r2) ≤
          r2 * R ^ 2 * ((1 + a ^ 2) * (3 + 2 * a ^ 2)) := by
        have : R ^ 2 + 2 * a ^ 2 * R ^ 2 + 2 * r2 ≤ r2 * (3 + 2 * a ^ 2) := by nlinarith
        have h1 : 0 ≤ (1 + a ^ 2) * R ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h1]
      have h4 : 0 ≤ 4 * c2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left e h4]
  -- the row energy from below
  have hEn : G * (wAlpha W j * rowQR W R j) ≤ rowEn W (sphereTest N R y) j := by
    rw [← la_rowQR_mul hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [(hC N R hR1 hRN y j k).1, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hk k) (hW j k)
  have hZ0 : 0 ≤ rowZ W (sphereTest N R y) j := by unfold rowZ; positivity
  rcases hα0.lt_or_eq with hα | hα
  · have hcen := sphere_centroid R hR y W hW j
    have hE0 : 0 ≤ G * (wAlpha W j * rowQR W R j) := by positivity
    have h1 : (G * (wAlpha W j * rowQR W R j)) ^ 2 / wAlpha W j ≤
        rowEn W (sphereTest N R y) j ^ 2 / wAlpha W j :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hE0 hEn 2) hα.le
    have h2 : (G * (wAlpha W j * rowQR W R j)) ^ 2 / wAlpha W j =
        G ^ 2 * (wAlpha W j * rowQR W R j ^ 2) := by
      field_simp
    rw [h2] at h1
    have hc0 : 0 < c2 := by linarith
    have h3 : G ^ 2 * (wAlpha W j * rowQR W R j ^ 2) = 4 * c2 * (4 * c2 *
        (wAlpha W j * rowQR W R j ^ 2) / D ^ 2) := by
      rw [hG]; field_simp
    rw [h3] at h1
    have h4 : 4 * c2 * (wAlpha W j * rowQR W R j ^ 2) / D ^ 2 ≤ rowZ W (sphereTest N R y) j := by
      have := h1.trans hcen
      exact le_of_mul_le_mul_left this (by positivity)
    refine le_trans ?_ h4
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hX : 0 ≤ wAlpha W j * rowQR W R j ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcl (mul_nonneg hX (sq_nonneg D))]
  · rw [← hα]
    simpa using hZ0

/-! ### The local aperture and the centroid lower bound -/

private theorem la_le_div_mul {P ρ r : ℝ} (hP : 0 ≤ P) (hρ : 0 < ρ) (hr : ρ ≤ r) :
    P ≤ P / ρ * r := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  nlinarith

/-- (42.9): `𝒩_j(R; A, δ) ≤ C B_{n,m}(x)` for `n − m ≥ h`, `r_xj ≤ A₁R`, any symmetric
`W ≥ 0`. -/
theorem local_aperture (A δ A₁ : ℝ) (hA : 1 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA₁ : 1 ≤ A₁) :
    ∃ (h : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ) [NeZero N] (W : Site N → Site N → ℝ),
      (∀ i k, 0 ≤ W i k) → (∀ i k, W i k = W k i) → ∀ m n : ℕ, m + h ≤ n → (2 : ℝ) ^ n ≤ N →
      ∀ (x : ℝ × ℝ) (j : Site N), ‖chordVec N x - siteVec N j‖ ≤ A₁ * 2 ^ n →
        localAp W (2 ^ n) A δ j ≤ C * testB W n m x := by
  set a : ℝ := 67584 + (A + A₁) with ha
  set L : ℝ := δ / 2 / (16 * ((1 + a ^ 2) * (1 + 2 * a ^ 2 + 2 * (δ / 2)))) with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨h₀, hh₀⟩ := pow_unbounded_of_one_lt (2 ^ 25 / L) (one_lt_two (α := ℝ))
  refine ⟨h₀ + 1, 8 / (δ * L), by positivity, ?_⟩
  intro N _ W hW _ m n hmn hnN x j hxj
  have hmn' : m < n := by omega
  have hR0 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨β, hβ⟩ : ∃ β : Site N → Site N → ℝ, ∀ i k, β i k =
      convPrev N n (fun y => kSph N (2 ^ n) y i k) x - ∫ y in torusBox N, kerK N m (n - m) x y *
        convPrev N m (fun y' => kSph N (2 ^ m) y' i k) y := ⟨_, fun _ _ => rfl⟩
  have hβ0 : ∀ i k, 0 ≤ β i k := fun i k => by
    rw [hβ]
    exact sub_nonneg.mpr ((pairwise_order i k).2 m n hmn' x)
  -- the pairs with `r_xi ≤ (A + A₁)R` and `r_ik² ≥ δR²/2`
  have hβL : ∀ i k, ‖chordVec N x - siteVec N i‖ ≤ (A + A₁) * 2 ^ n →
      δ / 2 * (2 ^ n) ^ 2 ≤ ‖siteVec N i - siteVec N k‖ ^ 2 → L / 4 ≤ β i k := by
    intro i k hxi hik
    have hlow : L / 2 ≤ convPrev N n (fun y => kSph N (2 ^ n) y i k) x := by
      refine la_lower N hnN hL0.le (la_kSph_cont N hR0 i k) x fun y => ?_
      have hq : 0 ≤ L / (67584 * 2 ^ n) * ‖chordVec N x - chordVec N y‖ := by positivity
      rcases le_or_gt ‖chordVec N x - chordVec N y‖ (67584 * 2 ^ n) with hy | hy
      · have hyi : ‖chordVec N y - siteVec N i‖ ≤ a * 2 ^ n := by
          have := norm_sub_le_norm_sub_add_norm_sub (chordVec N y) (chordVec N x) (siteVec N i)
          have hyx : ‖chordVec N y - chordVec N x‖ = ‖chordVec N x - chordVec N y‖ :=
            norm_sub_rev _ _
          rw [ha]
          nlinarith
        have hk := la_kSph_lower N hR0 y i k hyi
        set r2 := ‖siteVec N i - siteVec N k‖ ^ 2
        set R2 : ℝ := (2 ^ n) ^ 2
        have hR2 : 0 < R2 := by positivity
        have hr2 : 0 ≤ r2 := by positivity
        have hcl := la_c_sq_ge N hR0
        set c2 := sphereC N (2 ^ n) ^ 2
        have hE : 0 < (R2 + a ^ 2 * R2) * (R2 + 2 * a ^ 2 * R2 + 2 * r2) := by positivity
        have hkL : L ≤ 4 * c2 * (r2 * R2) /
            ((R2 + a ^ 2 * R2) * (R2 + 2 * a ^ 2 * R2 + 2 * r2)) := by
          rw [le_div_iff₀ hE]
          have e : L * ((R2 + a ^ 2 * R2) * (R2 + 2 * a ^ 2 * R2 + 2 * r2)) =
              δ / 2 * R2 * (R2 + 2 * a ^ 2 * R2 + 2 * r2) /
                (16 * (1 + 2 * a ^ 2 + 2 * (δ / 2))) := by
            rw [hL]
            field_simp
          rw [e, div_le_iff₀ (by positivity)]
          have h1 : δ / 2 * (R2 + 2 * a ^ 2 * R2 + 2 * r2) ≤
              r2 * (1 + 2 * a ^ 2 + 2 * (δ / 2)) := by nlinarith
          have h2 : r2 * (1 + 2 * a ^ 2 + 2 * (δ / 2)) ≤
              64 * c2 * (r2 * (1 + 2 * a ^ 2 + 2 * (δ / 2))) := by
            have : 0 ≤ r2 * (1 + 2 * a ^ 2 + 2 * (δ / 2)) := by positivity
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hR2.le]
        linarith
      · have h1 := la_le_div_mul hL0.le (by positivity : (0 : ℝ) < 67584 * 2 ^ n) hy.le
        have := la_kSph_nonneg N (2 ^ n) y i k
        linarith
    have hup := la_upper N hmn' hnN i k x
    have hpow : 2 ^ 25 / L < 2 ^ (n - m) :=
      lt_of_lt_of_le hh₀ (pow_le_pow_right₀ one_le_two (by omega))
    have hsmall : (2 : ℝ) ^ 23 / 2 ^ (n - m) ≤ L / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_lt_iff₀ hL0] at hpow
      nlinarith
    rw [hβ]
    linarith
  -- the count
  rw [la_testB_eq W hmn' hnN x]
  simp only [← hβ]
  unfold localAp
  have hrow : ∀ i ∈ Finset.univ.filter (fun i => ‖siteVec N i - siteVec N j‖ ≤ A * 2 ^ n ∧
      δ ≤ rowQR W (2 ^ n) i), wAlpha W i ≤ 8 / (δ * L) * ∑ k, W i k * β i k := by
    intro i hi
    obtain ⟨hij, hq⟩ := (Finset.mem_filter.mp hi).2
    have hxi : ‖chordVec N x - siteVec N i‖ ≤ (A + A₁) * 2 ^ n := by
      have := norm_sub_le_norm_sub_add_norm_sub (chordVec N x) (siteVec N j) (siteVec N i)
      rw [norm_sub_rev (siteVec N j)] at this
      nlinarith
    have hα := la_alpha_far hW hR0 hδ0 i hq
    have hfar : ∑ k ∈ Finset.univ.filter
        (fun k => δ / 2 * (2 ^ n) ^ 2 ≤ ‖siteVec N i - siteVec N k‖ ^ 2), W i k ≤
        4 / L * ∑ k, W i k * β i k := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ k ∈ Finset.univ.filter
            (fun k => δ / 2 * (2 ^ n) ^ 2 ≤ ‖siteVec N i - siteVec N k‖ ^ 2),
              4 / L * (W i k * β i k) := Finset.sum_le_sum fun k hk => by
            have hb := hβL i k hxi (Finset.mem_filter.mp hk).2
            have hw := hW i k
            rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
            nlinarith [mul_le_mul_of_nonneg_left hb hw]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ => mul_nonneg (by positivity) (mul_nonneg (hW i k) (hβ0 i k))
    calc wAlpha W i ≤ 2 / δ * (4 / L * ∑ k, W i k * β i k) :=
          hα.trans (mul_le_mul_of_nonneg_left hfar (by positivity))
      _ = 8 / (δ * L) * ∑ k, W i k * β i k := by field_simp; ring
  calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ‖siteVec N i - siteVec N j‖ ≤ A * 2 ^ n ∧
        δ ≤ rowQR W (2 ^ n) i), 8 / (δ * L) * ∑ k, W i k * β i k := Finset.sum_le_sum hrow
    _ ≤ ∑ i, 8 / (δ * L) * ∑ k, W i k * β i k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (hβ0 i k))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- (42.11): `(P_{n−1} * Σ_{j ∈ 𝒟} Z_j(f_{R,·}))(x) ≥ c Σ_{j ∈ 𝒟, r_xj ≤ A₃R} α_j q_j(R)²`. -/
theorem centroid_lower (A₃ : ℝ) (hA₃ : 0 < A₃) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (W : Site N → Site N → ℝ), (∀ i k, 0 ≤ W i k) →
      ∀ (n : ℕ), (2 : ℝ) ^ n ≤ N → ∀ (𝒟 : Finset (Site N)) (x : ℝ × ℝ),
        c * ∑ j ∈ 𝒟.filter (fun j => ‖chordVec N x - siteVec N j‖ ≤ A₃ * 2 ^ n),
            wAlpha W j * rowQR W (2 ^ n) j ^ 2 ≤ testZ W 𝒟 n x := by
  set a : ℝ := 67584 + A₃ with ha
  set g0 : ℝ := 1 / (16 * ((1 + a ^ 2) * (3 + 2 * a ^ 2)) ^ 2) with hg0
  have hg00 : 0 < g0 := by positivity
  refine ⟨g0 / 2, by positivity, ?_⟩
  intro N _ W hW n hnN 𝒟 x
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  set M := ∑ j ∈ 𝒟.filter (fun j => ‖chordVec N x - siteVec N j‖ ≤ A₃ * 2 ^ n),
    wAlpha W j * rowQR W (2 ^ n) j ^ 2 with hM
  have hα0 : ∀ j, 0 ≤ wAlpha W j := fun j => Finset.sum_nonneg fun k _ => hW j k
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (hα0 j) (sq_nonneg _)
  have hZ0 : ∀ y j, 0 ≤ rowZ W (sphereTest N (2 ^ n) y) j := fun y j => by
    unfold rowZ
    exact div_nonneg (sq_nonneg _) (hα0 j)
  have hu : Continuous fun y => ∑ j ∈ 𝒟, rowZ W (sphereTest N (2 ^ n) y) j :=
    continuous_finsetSum _ fun j _ => la_rowZ_cont W _ j
  have hlow := la_lower N hnN (L := g0 * M) (mul_nonneg hg00.le hM0) hu x fun y => by
    have hq : 0 ≤ g0 * M / (67584 * 2 ^ n) * ‖chordVec N x - chordVec N y‖ := by positivity
    have hS0 : 0 ≤ ∑ j ∈ 𝒟, rowZ W (sphereTest N (2 ^ n) y) j :=
      Finset.sum_nonneg fun j _ => hZ0 y j
    rcases le_or_gt ‖chordVec N x - chordVec N y‖ (67584 * 2 ^ n) with hy | hy
    · have h1 : g0 * M ≤ ∑ j ∈ 𝒟.filter (fun j => ‖chordVec N x - siteVec N j‖ ≤ A₃ * 2 ^ n),
          rowZ W (sphereTest N (2 ^ n) y) j := by
        rw [hM, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hxj := (Finset.mem_filter.mp hj).2
        have hyj : ‖chordVec N y - siteVec N j‖ ≤ a * 2 ^ n := by
          have := norm_sub_le_norm_sub_add_norm_sub (chordVec N y) (chordVec N x) (siteVec N j)
          have hyx : ‖chordVec N y - chordVec N x‖ = ‖chordVec N x - chordVec N y‖ :=
            norm_sub_rev _ _
          rw [ha]
          nlinarith
        refine le_trans (le_of_eq ?_) (la_rowZ_lower hW hR1 hnN y j hyj)
        rw [hg0]
        ring
      have h2 : ∑ j ∈ 𝒟.filter (fun j => ‖chordVec N x - siteVec N j‖ ≤ A₃ * 2 ^ n),
          rowZ W (sphereTest N (2 ^ n) y) j ≤ ∑ j ∈ 𝒟, rowZ W (sphereTest N (2 ^ n) y) j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hZ0 y j
      linarith
    · have h1 := la_le_div_mul (mul_nonneg hg00.le hM0) (by positivity : (0 : ℝ) < 67584 * 2 ^ n)
        hy.le
      linarith
  unfold testZ
  linarith

end Anderson2D.Variation
