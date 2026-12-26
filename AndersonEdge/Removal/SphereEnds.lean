module

public import AndersonEdge.Removal.Basic
public import Anderson2D.Profiles.SphereEnds

/-!
# The sphere tests at the two ends

The entrance term at time zero and the terminal bound for an arbitrary law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The kernels on the torus -/

private theorem se_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem se_integrableOn (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

/-- `[0, N)²` and the closed square `Icc 0 N ×ˢ Icc 0 N` agree up to a null set. -/
private theorem se_box_ae (N : ℕ) :
    torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
  rw [torusBox, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

/-- A parametric integral over `[0, N)²` of a jointly continuous integrand is continuous. -/
private theorem se_continuous_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (N : ℕ) {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set (se_box_ae N)
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_Icc)

/-- Fubini on `[0, N)² × [0, N)²` for a jointly continuous integrand. -/
private theorem se_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : IsCompact ((Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) ×ˢ
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  exact (hF.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))

private theorem se_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have hc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 :=
    ((((se_continuous_chordVec N).comp continuous_fst).sub
      ((se_continuous_chordVec N).comp continuous_snd)).norm).pow 2
  have hden : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 :=
    continuous_const.mul ((continuous_const.add (hc.div_const _)).pow 2)
  have hne : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 ≠ 0 := fun p => by
    positivity
  exact continuous_const.mul (continuous_const.div hden hne)

private theorem se_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (se_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem se_lam_right (N : ℕ) {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) :
    Continuous fun y => sphereLam N s y z :=
  se_lam_cont' N hs continuous_id continuous_const

private theorem se_measurableSet_box (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem se_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact se_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine se_continuous_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      se_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop)
        (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

/-- `P_n ≥ 0`. -/
private theorem se_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) : 0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (se_measurableSet_box N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

/-- `∫_x P_n(x, z) dx = 1`. -/
private theorem se_kerP_mass (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    have hs : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    rw [se_swap N (F := fun x y => sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
      ((se_lam_cont N hs).mul ((se_kerP_cont N n).comp (continuous_snd.prodMk continuous_const)))]
    have : ∀ y, ∫ x in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z =
        kerP N n y z := by
      intro y
      rw [integral_mul_const, sphereLam_integral N hs y, one_mul]
    simp_rw [this]
    exact ih

/-- `convPrev` of a continuous function is continuous. -/
private theorem se_convPrev_cont (N : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    Continuous (convPrev N n u) := by
  cases n with
  | zero => exact hu
  | succ k =>
    exact se_continuous_param N (f := fun x y => kerP N k x y * u y)
      ((se_kerP_cont N k).mul (hu.comp continuous_snd))

/-- `∫_x (P_{n−1} * u)(x) dx = ∫_y u(y) dy`. -/
private theorem se_convPrev_mass (N : ℕ) [NeZero N] {u : ℝ × ℝ → ℝ} (hu : Continuous u) (n : ℕ) :
    ∫ x in torusBox N, convPrev N n u x = ∫ y in torusBox N, u y := by
  cases n with
  | zero => rfl
  | succ k =>
    change ∫ x in torusBox N, ∫ y in torusBox N, kerP N k x y * u y = _
    rw [se_swap N (F := fun x y => kerP N k x y * u y)
      ((se_kerP_cont N k).mul (hu.comp continuous_snd))]
    simp_rw [integral_mul_const, se_kerP_mass N k, one_mul]

/-- `P_{n−1} * u ≥ 0` for `u ≥ 0`. -/
private theorem se_convPrev_nonneg (N : ℕ) [NeZero N] {u : ℝ × ℝ → ℝ} (hu : ∀ y, 0 ≤ u y) (n : ℕ)
    (x : ℝ × ℝ) : 0 ≤ convPrev N n u x := by
  cases n with
  | zero => exact hu x
  | succ k =>
    exact setIntegral_nonneg (se_measurableSet_box N) fun y _ =>
      mul_nonneg (se_kerP_nonneg N k x y) (hu y)

/-! ### The chordal identity at every positive scale, §54.4 [inw:48.4] -/

private theorem se_embL_apply (a : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    sphere_embL (a, t) = WithLp.toLp 2 fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then WithLp.ofLp a ⟨k, h⟩ else t := rfl

private theorem se_inner_embL (a b : EuclideanSpace ℝ (Fin 4)) (t s : ℝ) :
    inner ℝ (sphere_embL (a, t)) (sphere_embL (b, s)) = inner ℝ a b + t * s := by
  simp only [se_embL_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, lt_irrefl, dite_false]
  simp [mul_comm]

private theorem se_norm_embL_sq (a : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    ‖sphere_embL (a, t)‖ ^ 2 = ‖a‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, se_inner_embL, real_inner_self_eq_norm_sq]
  ring

private theorem se_norm_embL_comb (v w : EuclideanSpace ℝ (Fin 4)) (α β τ : ℝ) :
    ‖sphere_embL (α • v + β • w, τ)‖ ^ 2 =
      α ^ 2 * ‖v‖ ^ 2 + 2 * α * β * inner ℝ v w + β ^ 2 * ‖w‖ ^ 2 + τ ^ 2 := by
  rw [se_norm_embL_sq, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    sq_abs]
  ring

private theorem se_stereo_eq (c R : ℝ) (X₀ X : EuclideanSpace ℝ (Fin 4)) :
    stereo c R X₀ X = c • sphere_sig (R⁻¹ • (X - X₀)) := by
  rw [sphere_sig, smul_smul, ← div_eq_mul_inv, stereo, se_embL_apply]
  congr 1

private theorem se_sig_sub (v w : EuclideanSpace ℝ (Fin 4)) :
    sphere_sig v - sphere_sig w =
      sphere_embL ((2 * (1 + ‖v‖ ^ 2)⁻¹) • v + (-(2 * (1 + ‖w‖ ^ 2)⁻¹)) • w,
      (1 + ‖v‖ ^ 2)⁻¹ * (1 - ‖v‖ ^ 2) - (1 + ‖w‖ ^ 2)⁻¹ * (1 - ‖w‖ ^ 2)) := by
  rw [sphere_sig, sphere_sig, ← map_smul, ← map_smul, ← map_sub]
  refine congrArg sphere_embL (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_smul]
    module
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]

private theorem se_norm_sig_sub_sq (v w : EuclideanSpace ℝ (Fin 4)) :
    ‖sphere_sig v - sphere_sig w‖ ^ 2 =
      4 * ‖v - w‖ ^ 2 * (1 + ‖v‖ ^ 2)⁻¹ * (1 + ‖w‖ ^ 2)⁻¹ := by
  have hv : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hw : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [se_sig_sub, se_norm_embL_comb, norm_sub_sq_real]
  field_simp
  ring

private theorem se_norm_inv_smul_sq (R : ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    ‖R⁻¹ • a‖ ^ 2 = (R ^ 2)⁻¹ * ‖a‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]

private theorem se_sphereTest_eq (N : ℕ) (R : ℝ) (x : ℝ × ℝ) (i : Site N) :
    sphereTest N R x i = sphereC N R • sphere_sig (R⁻¹ • (siteVec N i - chordVec N x)) :=
  se_stereo_eq _ _ _ _

private theorem se_sphereLam_site (N : ℕ) (R : ℝ) (x : ℝ × ℝ) (k : Site N) :
    sphereLam N R x (siteEmb k) = sphereC N R ^ 2 *
      (4 / R ^ 2 * ((1 + ‖R⁻¹ • (siteVec N k - chordVec N x)‖ ^ 2)⁻¹) ^ 2) := by
  rw [sphereLam, lamRaw, se_norm_inv_smul_sq, norm_sub_rev, siteVec]
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- The chordal identity `‖f_{R,x}(i) − f_{R,x}(j)‖² = r_ij² √(λ_R(x − i) λ_R(x − j))` of the
stereographic tests of §54.4 [inw:48.4] at every positive scale `R`. -/
private theorem se_chordal (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) (i j : Site N) :
    ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 = kSph N R x i j := by
  set c := sphereC N R with hc
  set X₀ := chordVec N x
  set vi := R⁻¹ • (siteVec N i - X₀) with hvi
  set vj := R⁻¹ • (siteVec N j - X₀) with hvj
  set gi := (1 + ‖vi‖ ^ 2)⁻¹ with hgi
  set gj := (1 + ‖vj‖ ^ 2)⁻¹ with hgj
  have hgi0 : 0 ≤ gi := by positivity
  have hgj0 : 0 ≤ gj := by positivity
  have hdiff : vi - vj = R⁻¹ • (siteVec N i - siteVec N j) := by
    rw [hvi, hvj, ← smul_sub]
    congr 1
    abel
  have hLi : sphereLam N R x (siteEmb i) = c ^ 2 * (4 / R ^ 2 * gi ^ 2) := se_sphereLam_site N R x i
  have hLj : sphereLam N R x (siteEmb j) = c ^ 2 * (4 / R ^ 2 * gj ^ 2) := se_sphereLam_site N R x j
  have e1 : sphereTest N R x i = c • sphere_sig vi := se_sphereTest_eq N R x i
  have e2 : sphereTest N R x j = c • sphere_sig vj := se_sphereTest_eq N R x j
  unfold kSph
  rw [e1, e2, ← smul_sub, norm_smul, mul_pow, se_norm_sig_sub_sq, hdiff,
    se_norm_inv_smul_sq, hLi, hLj]
  rw [show c ^ 2 * (4 / R ^ 2 * gi ^ 2) * (c ^ 2 * (4 / R ^ 2 * gj ^ 2)) =
      (c ^ 2 * (4 / R ^ 2) * gi * gj) ^ 2 by ring,
    Real.sqrt_sq (by positivity), Real.norm_eq_abs, sq_abs]
  simp only [div_eq_mul_inv]
  ring

/-! ### The norm of the sphere test -/

/-- `y ↦ k_s(y; i, j)` is continuous. -/
private theorem se_kSph_cont (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (i j : Site N) :
    Continuous fun y => kSph N s y i j := by
  unfold kSph
  exact continuous_const.mul (Real.continuous_sqrt.comp
    ((se_lam_right N hs _).mul (se_lam_right N hs _)))

/-- `Σ_i d_i(f_{R,y}) = Σ_{i,k} W_ik k_R(y; i, k)`. -/
private theorem se_F_eq {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) {R : ℝ} (hR : 0 < R)
    (y : ℝ × ℝ) : ∑ i, rowEn W (sphereTest N R y) i =
      ∑ i, ∑ k, W i k * kSph N R y i k := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold rowEn
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [se_chordal N hR y i k]

private theorem se_F_cont {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) {R : ℝ} (hR : 0 < R) :
    Continuous fun y : ℝ × ℝ => ∑ i, rowEn W (sphereTest N R y) i := by
  simp_rw [se_F_eq W hR]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    continuous_const.mul (se_kSph_cont N hR i k)

private theorem se_F_nonneg {N : ℕ} [NeZero N] {W : Site N → Site N → ℝ}
    (hW : ∀ i k, 0 ≤ W i k) (R : ℝ) (y : ℝ × ℝ) :
    0 ≤ ∑ i, rowEn W (sphereTest N R y) i :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

/-- `∫_y Σ_i d_i(f_{R,y}) = Σ_{i,k} W_ik ∫_y k_R(y; i, k)`. -/
private theorem se_intF {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ y in torusBox N, ∑ i, rowEn W (sphereTest N R y) i =
      ∑ i, ∑ k, W i k * ∫ y in torusBox N, kSph N R y i k := by
  simp_rw [se_F_eq W hR]
  have hi : ∀ i k, Integrable (fun y => W i k * kSph N R y i k)
      (volume.restrict (torusBox N)) := fun i k =>
    se_integrableOn N (continuous_const.mul (se_kSph_cont N hR i k))
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => hi i k]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

/-- `‖Q_n‖₁ = V⁻¹ Σ_{i,k} W_ik ∫_y k_R(y; i, k)` for `W ≥ 0`. -/
private theorem se_cNorm_Q {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (hW : ∀ i k, 0 ≤ W i k)
    (n : ℕ) : cNorm1 N (testQ W n) = ((N : ℝ) ^ 2)⁻¹ *
      ∑ i, ∑ k, W i k * ∫ y in torusBox N, kSph N (2 ^ n) y i k := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  unfold cNorm1
  congr 1
  have h1 : ∀ x : ℝ × ℝ, |testQ W n x| = testQ W n x := fun x =>
    abs_of_nonneg (se_convPrev_nonneg N (se_F_nonneg hW _) n x)
  simp_rw [h1]
  have h2 : ∫ x in torusBox N, testQ W n x =
      ∫ y in torusBox N, ∑ i, rowEn W (sphereTest N (2 ^ n) y) i :=
    se_convPrev_mass N (se_F_cont W hR) n
  rw [h2]
  exact se_intF W hR

/-- The pair integrals and the logarithm: `∫_y k_R(y; i, k) ≤ C R² (1 + log N)` for
`1 ≤ R ≤ N`. -/
private theorem se_terminal_pt : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) [NeZero N]
    (W : Site N → Site N → ℝ), (∀ i k, 0 ≤ W i k) → ∀ n : ℕ, (2 : ℝ) ^ n ≤ N →
      cNorm1 N (testQ W n) ≤ C₀ * ((2 : ℝ) ^ n) ^ 2 * (1 + Real.log N) *
        (((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ k, W i k) := by
  obtain ⟨C₀, hC₀, hpair⟩ := sphere_pair
  refine ⟨C₀, hC₀, fun N _ W hW n hn => ?_⟩
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hN1 : (1 : ℝ) ≤ N := hR1.trans hn
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hint : ∀ i k : Site N, ∫ y in torusBox N, kSph N (2 ^ n) y i k ≤
      C₀ * ((2 : ℝ) ^ n) ^ 2 * (1 + Real.log N) := by
    intro i k
    have h := (hpair N (2 ^ n) hR1 hn i k).1
    have heq : ∫ y in torusBox N, kSph N (2 ^ n) y i k =
        ∫ x in torusBox N, ‖sphereTest N (2 ^ n) x i - sphereTest N (2 ^ n) x k‖ ^ 2 := by
      simp_rw [se_chordal N hR]
    rw [heq]
    refine h.trans ((min_le_right _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (by positivity)
    set r := ‖siteVec N i - siteVec N k‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have hrN : r ≤ N := by
      have h2 : r ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [hr, siteVec_dist_sq]
        refine (chordSq_le_diam i k).trans ?_
        have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (N : ℝ)]
      exact (pow_le_pow_iff_left₀ hr0 (by positivity) two_ne_zero).mp h2
    calc Real.posLog (r / 2 ^ n) ≤ Real.posLog (N : ℝ) :=
          Real.posLog_le_posLog (by have : 0 ≤ r / 2 ^ n := by positivity
                                    linarith)
            ((div_le_self hr0 hR1).trans hrN)
      _ = Real.log N := Real.log_of_nat_eq_posLog
  rw [se_cNorm_Q W hW n]
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ k, W i k * ∫ y in torusBox N, kSph N (2 ^ n) y i k
      ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ k, W i k * (C₀ * ((2 : ℝ) ^ n) ^ 2 * (1 + Real.log N)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hint i k) (hW i k)) (by positivity)
    _ = C₀ * ((2 : ℝ) ^ n) ^ 2 * (1 + Real.log N) * (((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ k, W i k) := by
        simp only [← Finset.sum_mul]
        ring

/-- Cauchy–Schwarz for the weights `w`: `(Σ w r³)² ≤ (Σ w r⁴)(Σ w r²)`. -/
private theorem se_cs3 {ι : Type*} [Fintype ι] (w r : ι → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ p, w p * r p ^ 3) ^ 2 ≤ (∑ p, w p * r p ^ 4) * ∑ p, w p * r p ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => Real.sqrt (w p) * r p)
    (fun p => Real.sqrt (w p) * r p ^ 2)
  have e1 : ∀ p, Real.sqrt (w p) * r p * (Real.sqrt (w p) * r p ^ 2) = w p * r p ^ 3 := fun p => by
    have := Real.mul_self_sqrt (hw p)
    calc _ = (Real.sqrt (w p) * Real.sqrt (w p)) * r p ^ 3 := by ring
      _ = _ := by rw [this]
  have e2 : ∀ p, (Real.sqrt (w p) * r p) ^ 2 = w p * r p ^ 2 := fun p => by
    rw [mul_pow, Real.sq_sqrt (hw p)]
  have e3 : ∀ p, (Real.sqrt (w p) * r p ^ 2) ^ 2 = w p * r p ^ 4 := fun p => by
    rw [mul_pow, Real.sq_sqrt (hw p)]
    ring
  simp only [e1, e2, e3] at h
  linarith

/-- The pointwise bound of the entrance error: for a symmetric `S`, the norm of
`Q_n − P_n * d` is at most `C/(R V) √(F⁽⁴⁾ d)`. -/
private theorem se_initial_pt : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) [NeZero N]
    (S : Matrix (Site N) (Site N) ℂ), Sᵀ = S → ∀ n : ℕ, (2 : ℝ) ^ n ≤ N →
      cNorm1 N (fun x => testQ (scatW S) n x -
          ∑ j, kerP N n x (siteEmb j) * siteEnergy S j) ≤
        C₀ / ((2 : ℝ) ^ n * (N : ℝ) ^ 2) *
          Real.sqrt (fourthEnergy S * transEnergy S) := by
  obtain ⟨C₀, hC₀, hpair⟩ := sphere_pair
  refine ⟨C₀, hC₀, fun N _ S hS n hn => ?_⟩
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  set W := scatW S with hWdef
  have hW : ∀ i k, 0 ≤ W i k := fun i k => sq_nonneg _
  have hsymS : ∀ i k, S i k = S k i := fun i k => by
    have := congrFun (congrFun hS k) i
    simpa [Matrix.transpose_apply] using this
  have hsym : ∀ i k, W i k = W k i := fun i k => by
    simp only [hWdef, scatW, Matrix.sub_apply, Matrix.one_apply, hsymS i k, eq_comm (a := i)]
  set r : Site N → Site N → ℝ := fun i k => ‖siteVec N i - siteVec N k‖ with hrdef
  -- the sign: `Q_n ≤ P_n * d`
  have hup : ∀ x, testQ W n x ≤ ∑ j, kerP N n x (siteEmb j) * siteEnergy S j := fun x => by
    have := (sphere_upper W hW hsym n x).2
    simpa only [siteEnergy_eq_rowEn] using this
  -- the pair estimate
  have hpb : ∀ i k, r i k ^ 2 - ∫ y in torusBox N, kSph N (2 ^ n) y i k ≤
      C₀ * (r i k ^ 3 / 2 ^ n) := by
    intro i k
    have h2 := (hpair N (2 ^ n) hR1 hn i k).2
    have hl : Continuous fun y => sphereLam N (2 ^ n) y (siteEmb k) := se_lam_right N hR _
    have hone : ∫ y in torusBox N, r i k ^ 2 * sphereLam N (2 ^ n) y (siteEmb k) = r i k ^ 2 := by
      rw [integral_const_mul, sphereLam_integral N hR, mul_one]
    have hk : Continuous fun y => kSph N (2 ^ n) y i k := se_kSph_cont N hR i k
    have habs : Continuous fun y => |kSph N (2 ^ n) y i k -
        r i k ^ 2 * sphereLam N (2 ^ n) y (siteEmb k)| :=
      (hk.sub (continuous_const.mul hl)).abs
    have i1 : Integrable (fun y => r i k ^ 2 * sphereLam N (2 ^ n) y (siteEmb k))
        (volume.restrict (torusBox N)) := se_integrableOn N (continuous_const.mul hl)
    have i2 : Integrable (fun y => kSph N (2 ^ n) y i k) (volume.restrict (torusBox N)) :=
      se_integrableOn N hk
    calc r i k ^ 2 - ∫ y in torusBox N, kSph N (2 ^ n) y i k
        = ∫ y in torusBox N, (r i k ^ 2 * sphereLam N (2 ^ n) y (siteEmb k) -
            kSph N (2 ^ n) y i k) := by
          rw [integral_sub i1 i2, hone]
      _ ≤ ∫ y in torusBox N, |kSph N (2 ^ n) y i k -
            r i k ^ 2 * sphereLam N (2 ^ n) y (siteEmb k)| := by
          refine setIntegral_mono (i1.sub i2) (se_integrableOn N habs) fun y => ?_
          rw [← abs_neg]
          exact le_abs_self _ |>.trans_eq (by rw [neg_sub])
      _ = ∫ x in torusBox N, |‖sphereTest N (2 ^ n) x i - sphereTest N (2 ^ n) x k‖ ^ 2 -
            r i k ^ 2 * sphereLam N (2 ^ n) x (siteEmb k)| := by
          simp_rw [se_chordal N hR]
      _ ≤ C₀ * min (r i k ^ 2) (r i k ^ 3 / 2 ^ n) := h2
      _ ≤ C₀ * (r i k ^ 3 / 2 ^ n) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le
  have hQc := se_F_cont W hR
  have hkc : ∀ j : Site N, Continuous fun x : ℝ × ℝ => kerP N n x (siteEmb j) := fun j =>
    (se_kerP_cont N n).comp (continuous_id.prodMk continuous_const)
  have hDc : Continuous fun x : ℝ × ℝ => ∑ j, kerP N n x (siteEmb j) * siteEnergy S j :=
    continuous_finsetSum _ fun j _ => (hkc j).mul continuous_const
  have hQcont : Continuous (testQ W n) := se_convPrev_cont N hQc n
  have habs : ∀ x : ℝ × ℝ, |testQ W n x - ∑ j, kerP N n x (siteEmb j) * siteEnergy S j| =
      (∑ j, kerP N n x (siteEmb j) * siteEnergy S j) - testQ W n x := fun x => by
    rw [abs_of_nonpos (sub_nonpos.2 (hup x)), neg_sub]
  have hintD : ∫ x in torusBox N, ∑ j, kerP N n x (siteEmb j) * siteEnergy S j =
      ∑ j, siteEnergy S j := by
    have hi : ∀ j : Site N, Integrable (fun x => kerP N n x (siteEmb j) * siteEnergy S j)
        (volume.restrict (torusBox N)) := fun j =>
      se_integrableOn N ((hkc j).mul continuous_const)
    rw [integral_finsetSum _ fun j _ => hi j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, se_kerP_mass N n, one_mul]
  have hintQ : ∫ x in torusBox N, testQ W n x =
      ∑ i, ∑ k, W i k * ∫ y in torusBox N, kSph N (2 ^ n) y i k :=
    (se_convPrev_mass N hQc n).trans (se_intF W hR)
  have hd : ∑ j, siteEnergy S j = ∑ i, ∑ k, W i k * r i k ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold siteEnergy
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrdef, siteVec_dist_sq]
  have hnorm : cNorm1 N (fun x => testQ W n x -
      ∑ j, kerP N n x (siteEmb j) * siteEnergy S j) = ((N : ℝ) ^ 2)⁻¹ *
        ∑ i, ∑ k, W i k * (r i k ^ 2 - ∫ y in torusBox N, kSph N (2 ^ n) y i k) := by
    unfold cNorm1
    congr 1
    simp_rw [habs]
    rw [integral_sub (se_integrableOn N hDc) (se_integrableOn N hQcont), hintD, hintQ, hd,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hnorm]
  have hCS : (∑ i, ∑ k, W i k * r i k ^ 3) ^ 2 ≤
      (∑ i, ∑ k, W i k * r i k ^ 4) * ∑ i, ∑ k, W i k * r i k ^ 2 := by
    have h := se_cs3 (ι := Site N × Site N) (fun p => W p.1 p.2) (fun p => r p.1 p.2)
      (fun p => hW _ _)
    beta_reduce at h
    rw [show (∑ p : Site N × Site N, W p.1 p.2 * r p.1 p.2 ^ 3) =
        ∑ i, ∑ k, W i k * r i k ^ 3 from
          Fintype.sum_prod_type' (fun i k => W i k * r i k ^ 3),
      show (∑ p : Site N × Site N, W p.1 p.2 * r p.1 p.2 ^ 4) =
        ∑ i, ∑ k, W i k * r i k ^ 4 from
          Fintype.sum_prod_type' (fun i k => W i k * r i k ^ 4),
      show (∑ p : Site N × Site N, W p.1 p.2 * r p.1 p.2 ^ 2) =
        ∑ i, ∑ k, W i k * r i k ^ 2 from
          Fintype.sum_prod_type' (fun i k => W i k * r i k ^ 2)] at h
    exact h
  have hF4 : fourthEnergy S = ∑ i, ∑ k, W i k * r i k ^ 4 := by
    unfold fourthEnergy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hrdef, show ‖siteVec N i - siteVec N k‖ ^ 4 = (‖siteVec N i - siteVec N k‖ ^ 2) ^ 2 by ring,
      siteVec_dist_sq]
  have hT : transEnergy S = ∑ i, ∑ k, W i k * r i k ^ 2 := by
    rw [transEnergy_eq_sum_siteEnergy, hd]
  rw [hF4, hT]
  have hcs' : ∑ i, ∑ k, W i k * r i k ^ 3 ≤
      Real.sqrt ((∑ i, ∑ k, W i k * r i k ^ 4) * ∑ i, ∑ k, W i k * r i k ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hCS)
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    positivity
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ k, W i k * (r i k ^ 2 - ∫ y in torusBox N, kSph N (2 ^ n) y i k)
      ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ k, W i k * (C₀ * (r i k ^ 3 / 2 ^ n)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hpb i k) (hW i k)) (by positivity)
    _ = C₀ / (2 ^ n * (N : ℝ) ^ 2) * ∑ i, ∑ k, W i k * r i k ^ 3 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        field_simp
    _ ≤ C₀ / (2 ^ n * (N : ℝ) ^ 2) * Real.sqrt ((∑ i, ∑ k, W i k * r i k ^ 4) *
          ∑ i, ∑ k, W i k * r i k ^ 2) :=
        mul_le_mul_of_nonneg_left hcs' (by positivity)

/-! ### Measurability and finiteness for a removal experiment -/

/-- A normalized measure `(μ univ)⁻¹ • μ` is finite. -/
private theorem se_inv_smul_finite {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    IsFiniteMeasure ((μ Set.univ)⁻¹ • μ) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul]
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ Set.univ) ⊤ with ht | ht
  · simp [ht]
  · rw [ENNReal.inv_mul_cancel h0 ht]
    exact ENNReal.one_lt_top

/-- The law of one shift is a finite measure for every cutoff. -/
private theorem se_shift_finite (e : Removal) : IsFiniteMeasure e.shift := by
  unfold Removal.shift shiftLaw
  exact se_inv_smul_finite _

/-- The determinant of a matrix with measurable entries is measurable. -/
private theorem se_meas_det {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun t => M t i j) :
    Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul measurable_const ?_
  exact Finset.measurable_prod _ fun i _ => hM _ _

/-- The inverse of a matrix with measurable entries has measurable entries. -/
private theorem se_meas_inv {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) :
    Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine Measurable.mul (se_meas_det M hM).inv ?_
  simp only [Matrix.adjugate_apply]
  refine se_meas_det _ fun a b => ?_
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a b

/-- Entrywise measurability of the scattering matrix at `ξ = 0`. -/
private theorem se_meas_scatMatrix {α : Type*} [MeasurableSpace α] {N : ℕ} [NeZero N]
    (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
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
  have hG := se_meas_inv _ hA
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

/-- The initial matrix is entrywise measurable in the sample. -/
private theorem se_initial_meas (e : Removal) [h : e.IsRegular] (i j : Site e.N) :
    Measurable fun w : e.Ω => e.initial w i j :=
  se_meas_scatMatrix e.ham e.str e.E h.meas_ham h.meas_str i j

private theorem se_meas_w {β : Type*} [MeasurableSpace β] {N : ℕ}
    {S : β → Matrix (Site N) (Site N) ℂ} (hS : ∀ i j, Measurable fun t => S t i j)
    (i j : Site N) : Measurable fun t => scatW (S t) i j := by
  unfold scatW
  simp only [Matrix.sub_apply]
  exact ((hS i j).sub measurable_const).norm.pow_const 2

private theorem se_meas_alphaSum {β : Type*} [MeasurableSpace β] {N : ℕ} [NeZero N]
    {S : β → Matrix (Site N) (Site N) ℂ} (hS : ∀ i j, Measurable fun t => S t i j) :
    Measurable fun t => ∑ x, scatAlpha (S t) x :=
  Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun j _ => se_meas_w hS x j

private theorem se_meas_trans {β : Type*} [MeasurableSpace β] {N : ℕ} [NeZero N]
    {S : β → Matrix (Site N) (Site N) ℂ} (hS : ∀ i j, Measurable fun t => S t i j) :
    Measurable fun t => transEnergy (S t) := by
  unfold transEnergy
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  simp only [Matrix.sub_apply]
  exact (((hS i j).sub measurable_const).norm.pow_const 2).mul measurable_const

private theorem se_meas_fourth {β : Type*} [MeasurableSpace β] {N : ℕ} [NeZero N]
    {S : β → Matrix (Site N) (Site N) ℂ} (hS : ∀ i j, Measurable fun t => S t i j) :
    Measurable fun t => fourthEnergy (S t) := by
  unfold fourthEnergy
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (se_meas_w hS i j).mul measurable_const

/-! ### Unitary matrices -/

/-- A unitary matrix has `Σ_j |S_ij|² = 1`. -/
private theorem se_unitary_row {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ Matrix.unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- For a unitary matrix, `α_x ≤ 4`. -/
private theorem se_alpha_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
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
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, se_unitary_row hS x, h2]
    _ = 4 := by norm_num

/-- `S = 1` when the argument is singular, otherwise the scattering matrix is unitary for
nonnegative strengths. -/
private theorem se_scat_unitary {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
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

/-- The scattering weights are nonnegative, so `Σ_x α_x ≥ 0`. -/
private theorem se_alphaSum_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) :
    0 ≤ ∑ x, scatAlpha S x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For a unitary matrix, `Σ_x α_x ≤ 4 N²`. -/
private theorem se_alphaSum_le {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) : ∑ x, scatAlpha S x ≤ 4 * (N : ℝ) ^ 2 := by
  calc ∑ x, scatAlpha S x ≤ ∑ _x : Site N, (4 : ℝ) :=
        Finset.sum_le_sum fun x _ => se_alpha_le hS x
    _ = 4 * (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

/-! ### The real-time mean -/

/-- The clock weights are nonnegative at nonnegative times. -/
private theorem se_clockWeight_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have h1 : 0 ≤ 1 - Real.exp (-s) := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  positivity

/-- Each state law is a finite measure. -/
private theorem se_stateLaw_finite (e : Removal) (A : Finset (Fin e.m)) :
    IsFiniteMeasure (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := se_shift_finite e
  unfold stateLaw
  have : ∀ a : Fin e.m, IsFiniteMeasure (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
    fun a => by split_ifs <;> infer_instance
  infer_instance

/-- A jointly measurable state function, almost surely bounded, has an integrable mean. -/
private theorem se_mean_integrable (e : Removal) [e.IsRegular] (s : ℝ)
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {B : ℝ}
    (hm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2)
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    Integrable (fun w => clockMix (fun _ => e.shift) (G w) s) e.law := by
  have hfin := se_stateLaw_finite e
  have hmeas : Measurable fun w => clockMix (fun _ => e.shift) (G w) s := by
    unfold clockMix
    refine Finset.measurable_sum _ fun A _ => measurable_const.mul ?_
    exact (StronglyMeasurable.integral_prod_right (f := fun w y => G w A y)
      (hm A).stronglyMeasurable).measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (∑ A, |clockWeight e.m s A| * (B * (stateLaw (fun _ : Fin e.m => e.shift) A).real Set.univ))
    ?_
  filter_upwards [hb] with w hw
  unfold clockMix
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)) (abs_nonneg _)

/-- The real-time mean is monotone for nonnegative times. -/
private theorem se_clockMix_mono (e : Removal) {s : ℝ} (hs : 0 ≤ s)
    {F G : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hF : ∀ A y, 0 ≤ F A y)
    (hFG : ∀ A y, F A y ≤ G A y)
    (hG : ∀ A, Integrable (G A) (stateLaw (fun _ : Fin e.m => e.shift) A)) :
    clockMix (fun _ => e.shift) F s ≤ clockMix (fun _ => e.shift) G s := by
  unfold clockMix
  refine Finset.sum_le_sum fun A _ =>
    mul_le_mul_of_nonneg_left ?_ (se_clockWeight_nonneg e.m hs A)
  exact integral_mono_of_nonneg (ae_of_all _ fun y => hF A y) (hG A)
    (ae_of_all _ fun y => hFG A y)

private theorem se_clockMix_nonneg (e : Removal) {s : ℝ} (hs : 0 ≤ s)
    {F : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hF : ∀ A y, 0 ≤ F A y) :
    0 ≤ clockMix (fun _ => e.shift) F s :=
  Finset.sum_nonneg fun A _ =>
    mul_nonneg (se_clockWeight_nonneg e.m hs A) (integral_nonneg fun y => hF A y)

private theorem se_clockMix_const_mul (e : Removal) (s K : ℝ)
    (G : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ) :
    clockMix (fun _ => e.shift) (fun A y => K * G A y) s =
      K * clockMix (fun _ => e.shift) G s := by
  unfold clockMix
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_const_mul]
  ring

/-! ### Energies and Cauchy–Schwarz -/

/-- The chord distance is nonnegative. -/
private theorem se_chordSq_nonneg {N : ℕ} [NeZero N] (i j : Site N) : 0 ≤ chordSq N i j := by
  unfold chordSq
  positivity

/-- The transmission energy is nonnegative. -/
private theorem se_trans_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    0 ≤ transEnergy S :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (se_chordSq_nonneg i j)

/-- The fourth energy is nonnegative. -/
private theorem se_fourth_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    0 ≤ fourthEnergy S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The norm `‖·‖₁` of a function on the torus box is nonnegative. -/
private theorem se_cNorm1_nonneg (N : ℕ) (u : ℝ × ℝ → ℝ) : 0 ≤ cNorm1 N u :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)

/-- For a unitary matrix, the energies are bounded by powers of the diameter. -/
private theorem se_energy_bounds {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) :
    transEnergy S ≤ (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) ∧
      fourthEnergy S ≤ (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) * ((N : ℝ) ^ 2 *
        (8 * (N : ℝ) ^ 2 / Real.pi ^ 2)) := by
  set D : ℝ := 8 * (N : ℝ) ^ 2 / Real.pi ^ 2 with hD
  have hF : fourthEnergy S ≤ D * transEnergy S := by
    unfold fourthEnergy transEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold scatW
    have h1 := chordSq_le_diam (N := N) i j
    have h2 := se_chordSq_nonneg (N := N) i j
    nlinarith [sq_nonneg ‖(S - 1) i j‖, mul_nonneg (sq_nonneg ‖(S - 1) i j‖) h2,
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg ‖(S - 1) i j‖) h2)]
  have hDn : 0 ≤ D := by positivity
  exact ⟨transEnergy_le hS, hF.trans (mul_le_mul_of_nonneg_left (transEnergy_le hS) hDn)⟩

/-- Integral Cauchy–Schwarz for nonnegative bounded measurable functions. -/
private theorem se_integral_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ w, 0 ≤ f w)
    (hg0 : ∀ w, 0 ≤ g w) {Bf Bg : ℝ} (hfb : ∀ᵐ w ∂μ, f w ≤ Bf) (hgb : ∀ᵐ w ∂μ, g w ≤ Bg) :
    Integrable (fun w => Real.sqrt (f w * g w)) μ ∧
      ∫ w, Real.sqrt (f w * g w) ∂μ ≤ Real.sqrt ((∫ w, f w ∂μ) * ∫ w, g w ∂μ) := by
  have hbd : ∀ {h : α → ℝ} {B : ℝ}, Measurable h → (∀ w, 0 ≤ h w) → (∀ᵐ w ∂μ, h w ≤ B) →
      Integrable h μ := fun {h B} hm h0 hb =>
    Integrable.of_bound hm.aestronglyMeasurable B (hb.mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 w)]; exact hw)
  have hFi : Integrable f μ := hbd hf hf0 hfb
  have hGi : Integrable g μ := hbd hg hg0 hgb
  set u : α → ℝ := fun w => Real.sqrt (f w) with hu
  set v : α → ℝ := fun w => Real.sqrt (g w) with hv
  have hum : Measurable u := Real.continuous_sqrt.measurable.comp hf
  have hvm : Measurable v := Real.continuous_sqrt.measurable.comp hg
  have hu2 : ∀ w, u w ^ 2 = f w := fun w => Real.sq_sqrt (hf0 w)
  have hv2 : ∀ w, v w ^ 2 = g w := fun w => Real.sq_sqrt (hg0 w)
  have huv : ∀ w, Real.sqrt (f w * g w) = u w * v w := fun w => Real.sqrt_mul (hf0 w) _
  have hub : ∀ᵐ w ∂μ, u w * v w ≤ Real.sqrt Bf * Real.sqrt Bg := by
    filter_upwards [hfb, hgb] with w h1 h2
    exact mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have hUV : Integrable (fun w => u w * v w) μ :=
    hbd (hum.mul hvm) (fun w => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hub
  have hq : ∀ t : ℝ, 0 ≤ (∫ w, f w ∂μ) * t ^ 2 + (-2 * ∫ w, u w * v w ∂μ) * t +
      ∫ w, g w ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ w, (t * u w - v w) ^ 2 ∂μ := integral_nonneg fun w => sq_nonneg _
    have h1 : ∫ w, (t * u w - v w) ^ 2 ∂μ = (∫ w, f w ∂μ) * t ^ 2 +
        (-2 * ∫ w, u w * v w ∂μ) * t + ∫ w, g w ∂μ := by
      have e1 : ∀ w, (t * u w - v w) ^ 2 =
          t ^ 2 * f w + (-2 * t) * (u w * v w) + g w := fun w => by
        rw [← hu2 w, ← hv2 w]; ring
      simp_rw [e1]
      have i1 : Integrable (fun w => t ^ 2 * f w) μ := hFi.const_mul _
      have i2 : Integrable (fun w => (-2 * t) * (u w * v w)) μ := hUV.const_mul _
      have i12 : Integrable (fun w => t ^ 2 * f w + (-2 * t) * (u w * v w)) μ := i1.add i2
      rw [integral_add i12 hGi, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    linarith
  have hdisc := discrim_le_zero (a := ∫ w, f w ∂μ) (b := -2 * ∫ w, u w * v w ∂μ)
    (c := ∫ w, g w ∂μ) fun t => by nlinarith [hq t]
  unfold discrim at hdisc
  have hB0 : 0 ≤ ∫ w, u w * v w ∂μ :=
    integral_nonneg fun w => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simp_rw [huv]
  exact ⟨hUV, Real.le_sqrt_of_sq_le (by nlinarith [hdisc])⟩

/-! ### The two ends -/

/-- The entrance term at time zero. -/
theorem sphere_initial :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Removal) [e.IsRegular] (n : ℕ), (2 : ℝ) ^ n ≤ e.N →
      ∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) n x -
          ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law ≤
        C / ((2 : ℝ) ^ n * (e.N : ℝ) ^ 2) *
          Real.sqrt ((∫ w, fourthEnergy (e.initial w) ∂e.law) *
            ∫ w, transEnergy (e.initial w) ∂e.law) := by
  obtain ⟨C₀, hC₀, hpt⟩ := se_initial_pt
  refine ⟨C₀, hC₀, fun e he n hn => ?_⟩
  have hae := e.str_nonneg
  have hini : ∀ i j, Measurable fun w : e.Ω => e.initial w i j := se_initial_meas e
  have hF4m : Measurable fun w : e.Ω => fourthEnergy (e.initial w) := se_meas_fourth hini
  have hdm : Measurable fun w : e.Ω => transEnergy (e.initial w) := se_meas_trans hini
  have hU : ∀ᵐ w ∂e.law, e.initial w ∈ Matrix.unitaryGroup (Site e.N) ℂ :=
    hae.mono fun w hw => se_scat_unitary (he.symm w) hw e.E
  have hbF : ∀ᵐ w ∂e.law, fourthEnergy (e.initial w) ≤ (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) *
      ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)) :=
    hU.mono fun w hw => (se_energy_bounds hw).2
  have hbd : ∀ᵐ w ∂e.law, transEnergy (e.initial w) ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) :=
    hU.mono fun w hw => (se_energy_bounds hw).1
  obtain ⟨hsq, hcs⟩ := se_integral_cs (μ := e.law) hF4m hdm (fun w => se_fourth_nonneg _)
    (fun w => se_trans_nonneg _) hbF hbd
  have hK0 : 0 ≤ C₀ / ((2 : ℝ) ^ n * (e.N : ℝ) ^ 2) := by positivity
  calc ∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) n x -
          ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law
      ≤ ∫ w, C₀ / ((2 : ℝ) ^ n * (e.N : ℝ) ^ 2) *
          Real.sqrt (fourthEnergy (e.initial w) * transEnergy (e.initial w)) ∂e.law := by
        refine integral_mono_of_nonneg (ae_of_all _ fun w => se_cNorm1_nonneg _ _)
          (hsq.const_mul _) (ae_of_all _ fun w => ?_)
        exact hpt e.N (e.initial w) (scatMatrix_transpose (he.symm w) _ _ _) n hn
    _ = C₀ / ((2 : ℝ) ^ n * (e.N : ℝ) ^ 2) *
          ∫ w, Real.sqrt (fourthEnergy (e.initial w) * transEnergy (e.initial w)) ∂e.law :=
        integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs hK0

/-- The terminal bound, with a free constant. -/
theorem sphere_terminal :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Removal) [e.IsRegular] (Cst T : ℝ), 0 ≤ T → 0 < e.τ →
      e.τ ≤ Real.exp (-(2 * T)) →
      ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∑ x, scatAlpha (e.state w A y) x) T ≤
        Cst * (Real.exp (-T) + e.τ) →
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ e.N →
        e.mean (fun w A y => cNorm1 e.N (testQ (scatW (e.state w A y)) n)) T ≤
          C * Cst * (2 : ℝ) ^ (2 * n) * (1 + Real.log e.N) * Real.exp (-T) := by
  obtain ⟨C₀, hC₀, hpt⟩ := se_terminal_pt
  refine ⟨2 * C₀, by positivity, fun e he Cst T hT hτ0 hτ hhyp n hn => ?_⟩
  have hae := e.str_nonneg
  have hτ1 : e.τ ≤ 1 := hτ.trans (Real.exp_le_one_iff.2 (by linarith))
  have hexp : Real.exp (-(2 * T)) ≤ Real.exp (-T) := Real.exp_le_exp.2 (by linarith)
  set α' : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ :=
    fun w A y => ∑ x, scatAlpha (e.state w A y) x with hα'
  have hαm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => α' p.1 A p.2 := fun A =>
    se_meas_alphaSum (S := fun p : e.Ω × (Fin e.m → ℝ) => e.state p.1 A p.2)
      (e.state_measurable A)
  have hαb : ∀ᵐ w ∂e.law, ∀ A y, |α' w A y| ≤ 4 * (e.N : ℝ) ^ 2 := by
    filter_upwards [hae] with w hw A y
    rw [abs_of_nonneg (se_alphaSum_nonneg _)]
    exact se_alphaSum_le (e.state_unitary hτ0.le hτ1 hw A y).1
  have hαint := se_mean_integrable e T hαm hαb
  have hmean0 : 0 ≤ e.mean α' T :=
    integral_nonneg fun w => se_clockMix_nonneg e hT fun A y => se_alphaSum_nonneg _
  have hCst : 0 ≤ Cst := by
    by_contra hneg0
    have hneg : Cst < 0 := lt_of_not_ge hneg0
    have h1 : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ * e.mean α' T := by positivity
    have h2 : 0 < Real.exp (-T) + e.τ := by positivity
    nlinarith
  set K : ℝ := C₀ * ((2 : ℝ) ^ n) ^ 2 * (1 + Real.log e.N) with hK
  have hlog : 0 ≤ Real.log e.N := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    exact this.trans hn)
  have hK0 : 0 ≤ K := by positivity
  set c : ℝ := K * ((e.N : ℝ) ^ 2)⁻¹ with hc
  have hgint : Integrable (fun w => c * clockMix (fun _ => e.shift) (α' w) T) e.law :=
    hαint.const_mul c
  have hmono : e.mean (fun w A y => cNorm1 e.N (testQ (scatW (e.state w A y)) n)) T ≤
      ∫ w, c * clockMix (fun _ => e.shift) (α' w) T ∂e.law := by
    unfold Removal.mean
    refine integral_mono_of_nonneg (ae_of_all _ fun w =>
      se_clockMix_nonneg e hT fun A y => se_cNorm1_nonneg _ _) hgint ?_
    filter_upwards [hae] with w hw
    rw [← se_clockMix_const_mul]
    refine se_clockMix_mono e hT (fun A y => se_cNorm1_nonneg _ _) (fun A y => ?_) fun A => ?_
    · have h := hpt e.N (scatW (e.state w A y)) (fun i k => sq_nonneg _) n hn
      have hα : ∑ i, ∑ k, scatW (e.state w A y) i k = α' w A y := rfl
      rw [hα] at h
      calc _ ≤ _ := h
        _ = c * α' w A y := by rw [hc, hK]; ring
    · have hs := se_stateLaw_finite e A
      refine Integrable.of_bound ?_ (c * (4 * (e.N : ℝ) ^ 2)) (ae_of_all _ fun y => ?_)
      · exact (measurable_const.mul ((hαm A).comp measurable_prodMk_left)).aestronglyMeasurable
      · have hcn : 0 ≤ c := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcn (se_alphaSum_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (se_alphaSum_le (e.state_unitary hτ0.le hτ1 hw A y).1) hcn
  have hint_eq : ∫ w, c * clockMix (fun _ => e.shift) (α' w) T ∂e.law =
      c * e.mean α' T := integral_const_mul _ _
  have h2 : ((e.N : ℝ) ^ 2)⁻¹ * e.mean α' T ≤ Cst * (Real.exp (-T) + e.τ) := hhyp
  have hfinal : c * e.mean α' T ≤ K * (Cst * (2 * Real.exp (-T))) := by
    have : c * e.mean α' T = K * (((e.N : ℝ) ^ 2)⁻¹ * e.mean α' T) := by rw [hc]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) hK0
    exact mul_le_mul_of_nonneg_left (by linarith) hCst
  refine hmono.trans (hint_eq ▸ hfinal.trans (le_of_eq ?_))
  have h22 : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
  rw [hK, h22]
  ring

end AndersonEdge
