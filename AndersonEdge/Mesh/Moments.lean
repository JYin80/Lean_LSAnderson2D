module

public import AndersonEdge.Mesh.Kernel
public import AndersonEdge.Mesh.Tilt

/-!
# Random estimates under tile laws

(8.5) [disp:proxy:5] and (8.7) [disp:proxy:7]. The random constant is one explicit function of the
sample.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The left side of (8.5) [disp:proxy:5]. -/
def meshP {N : ℕ} [NeZero N] (r : ℝ) (V : Site N → ℝ) : ℝ :=
  Real.exp (gridSup (massField r V)) + holderSemi (3 / 4) (massField r V) +
    Real.sqrt (sobSq (-(1 / 8)) fun x => ((meshZ r V x : ℝ) : ℂ))

/-- The bounds `B` of §8.6 [ss:proxy:6]: polynomial in `R`, in `1 + |u|` and in the random constant,
with the same number `C` as factor and as power. -/
def meshBd (C R u P : ℝ) : ℝ := C * (R * (1 + |u|) * P) ^ C

/-! ### Measurability and square means -/

/-- A field with a Fourier multiplier is measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma moments_measurable_mult {N : ℕ} [NeZero N] (a : Site N → ℂ) (x : Site N) :
    Measurable fun V => gridMult a V x := by
  unfold gridMult gridHat
  fun_prop

/-- `Y` is measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma moments_measurable_field {N : ℕ} [NeZero N] (r : ℝ) (x : Site N) :
    Measurable fun V => massField r V x := moments_measurable_mult _ x

/-- `Z` is measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma moments_measurable_Z {N : ℕ} [NeZero N] (r : ℝ) (x : Site N) :
    Measurable fun V => meshZ r V x := by
  have h := moments_measurable_field (N := N) r
  unfold meshZ gridQuad nbrSum
  fun_prop

/-- The Fourier coefficients of `Z` are measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma moments_measurable_hat {N : ℕ} [NeZero N] (r : ℝ) (k : Site N) :
    Measurable fun V => gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) k := by
  have h := moments_measurable_Z (N := N) r
  unfold gridHat
  fun_prop

/-- The field of a mesh is measurable in the Gaussians of the pieces, §8.1 [ss:proxy:1]. -/
private lemma moments_measurable_mesh {ι : Type*} [Fintype ι] {N : ℕ} (S : ι → Set (ℝ × ℝ))
    (c : ι → Site N) : Measurable (meshField S c) := by
  unfold meshField
  fun_prop

/-- The supremum norm of `Y` is measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma moments_measurable_sup {N : ℕ} [NeZero N] (r : ℝ) :
    Measurable fun V : Site N → ℝ => gridSup (massField r V) := by
  unfold gridSup
  exact Measurable.iSup fun x => (moments_measurable_field r x).norm

/-- The Hölder seminorm of `Y` is measurable in the noise, §8.3 [ss:proxy:3]. -/
private lemma moments_measurable_semi {N : ℕ} [NeZero N] (r : ℝ) :
    Measurable fun V : Site N → ℝ => holderSemi (3 / 4) (massField r V) := by
  unfold holderSemi
  exact Measurable.iSup fun q =>
    (((moments_measurable_field r q.1).sub (moments_measurable_field r q.2)).norm).div_const _

/-- The power integral behind an `L^q` norm, §8.3 [ss:proxy:3]. -/
private lemma moments_lintegral_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ q) ∂μ = eLpNorm X (ENNReal.ofReal q) μ ^ q := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
    hX.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le, ← Real.norm_eq_abs, ofReal_norm]

/-- An `L²` bound gives a bound of the second moment, §8.3 [ss:proxy:3]. -/
private lemma moments_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) {K : ℝ} (hK : 0 ≤ K)
    (h : eLpNorm X (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal K) : ∫ ω, X ω ^ 2 ∂μ ≤ K ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    (hX.pow_const 2).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (sq_nonneg K) ?_
  have h1 := moments_lintegral_rpow (μ := μ) hX two_pos
  simp only [Real.rpow_two, sq_abs] at h1
  rw [h1]
  refine (ENNReal.rpow_le_rpow h zero_le_two).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg hK zero_le_two, Real.rpow_two]

/-- The second moment of a linear form in the reference law, §8.3 [ss:proxy:3]. -/
private lemma moments_linear_sq {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    Integrable (fun V => (∑ y, d y * V y) ^ 2) (Anderson2D.Grid.stdGauss ι) ∧
      ∫ V, (∑ y, d y * V y) ^ 2 ∂Anderson2D.Grid.stdGauss ι = ∑ y, d y ^ 2 := by
  have hmem : MemLp (fun V : ι → ℝ => ∑ y, d y * V y) 2 (Anderson2D.Grid.stdGauss ι) := by
    refine memLp_finsetSum _ fun y _ => MemLp.const_mul ?_ (d y)
    exact (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) y)
  refine ⟨hmem.integrable_sq, ?_⟩
  have hX : ∀ y : ι, MemLp (fun t : ℝ => d y * t) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    fun y => (ProbabilityTheory.memLp_id_gaussianReal 2).const_mul (d y)
  have hv := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : ι => ProbabilityTheory.gaussianReal 0 1) hX
  have hmean : ∫ V, (∑ y, d y * V y) ∂Anderson2D.Grid.stdGauss ι = 0 := by
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun y _ => ?_
      have h0 : ∫ V, V y ∂Anderson2D.Grid.stdGauss ι = 0 :=
        (integral_comp_eval (μ := fun _ : ι => ProbabilityTheory.gaussianReal 0 1) (i := y)
          aestronglyMeasurable_id).trans ProbabilityTheory.integral_id_gaussianReal
      rw [integral_const_mul, h0, mul_zero]
    · intro y _
      refine Integrable.const_mul ?_ (d y)
      exact ((ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) y)
        ).integrable one_le_two
  rw [← ProbabilityTheory.variance_of_integral_eq_zero hmem.aestronglyMeasurable.aemeasurable hmean]
  have e : (fun V : ι → ℝ => ∑ y, d y * V y) = ∑ y, fun V : ι → ℝ => d y * V y := by
    funext V
    rw [Finset.sum_apply]
  rw [e]
  refine hv.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal,
    NNReal.coe_one, mul_one]

/-- The field with a Fourier multiplier is a linear form in the noise, §8.3 [ss:proxy:3]. -/
private lemma moments_linear {N : ℕ} [NeZero N] (a : Site N → ℂ) (x : Site N) :
    ∃ c : Site N → ℝ, ∀ V, gridMult a V x = ∑ y, c y * V y := by
  refine ⟨fun y => (∑ k, a k * (((N : ℂ) ^ 2)⁻¹ * (star (Anderson2D.Fourier.phase N k y) * N)) *
    Anderson2D.Fourier.phase N k x).re, fun V => ?_⟩
  have h : ∑ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * Anderson2D.Fourier.phase N k x =
      ∑ y, (∑ k, a k * (((N : ℂ) ^ 2)⁻¹ * (star (Anderson2D.Fourier.phase N k y) * N)) *
        Anderson2D.Fourier.phase N k x) * (V y : ℂ) := by
    simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [gridMult, h, Complex.re_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_mul_ofReal]

/-! ### The Fourier coefficients of `Z` -/

/-- The four directed unit steps of the grid, §8.2 [ss:proxy:2]. -/
private lemma moments_step (N : ℕ) (i : Fin 4) :
    kernel_step N i = (1, 0) ∨ kernel_step N i = -(1, 0) ∨ kernel_step N i = (0, 1) ∨
      kernel_step N i = -(0, 1) := by
  fin_cases i <;> simp [kernel_step]

/-- `Z` is half the sum of the centred squares of the directed gradients of `Y / r`, before
(8.7) [disp:proxy:7]. -/
private lemma moments_Z_eq {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r) (V : Site N → ℝ) (x : Site N) :
    meshZ r V x = 1 / 2 * ∑ i, (gridMult (gradSymbol r (kernel_step N i)) V x ^ 2 -
      ∫ V', gridMult (gradSymbol r (kernel_step N i)) V' x ^ 2 ∂noiseLaw N) := by
  have hquad : ∀ V : Site N → ℝ, (r ^ 2)⁻¹ * gridQuad (massField r V) x =
      1 / 2 * ∑ i, gridMult (gradSymbol r (kernel_step N i)) V x ^ 2 := by
    intro V
    have hg : ∀ i, gridMult (gradSymbol r (kernel_step N i)) V x =
        r⁻¹ * (N * (massField r V (x + kernel_step N i) - massField r V x)) :=
      fun i => ((massField_gradient hr (moments_step N i)).2 V x).symm
    simp only [hg]
    simp only [kernel_step, gridQuad, nbrSum, Fin.sum_univ_four, Matrix.cons_val, sub_eq_add_neg x]
    ring
  have hint : ∀ i, Integrable (fun V => gridMult (gradSymbol r (kernel_step N i)) V x ^ 2)
      (noiseLaw N) := by
    intro i
    obtain ⟨c, hc⟩ := moments_linear (gradSymbol r (kernel_step N i)) x
    simp only [hc]
    exact (moments_linear_sq c).1
  have hmean := (massQuad_mean hr x).2
  simp only [hquad] at hmean
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i] at hmean
  rw [meshZ, hquad, ← hmean, Finset.sum_sub_distrib, mul_sub]

/-- (8.7) [disp:proxy:7] for the reference law, in every `L^p`, for all meshes and all `r > 0`. The
case `p = 2` is the variance. -/
theorem meshZ_hat_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (r : ℝ), 0 < r → ∀ p : ℝ, 1 ≤ p →
    ∀ k : Site N, eLpNorm (fun V => gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) k)
      (ENNReal.ofReal p) (noiseLaw N) ≤
        ENNReal.ofReal (C * p * Real.sqrt
          (Real.log (2 + Real.sqrt (freqSq k)) * (1 + freqSq k)⁻¹)) := by
  obtain ⟨Cs, hCs, hs⟩ := gridMult_sq_hat_le
  refine ⟨2 * Cs, by positivity, fun N _ r hr p hp k => ?_⟩
  set w : ℝ := Real.sqrt (Real.log (2 + Real.sqrt (freqSq k)) * (1 + freqSq k)⁻¹) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  set F : Fin 4 → (Site N → ℝ) → ℂ := fun i V => gridHat (fun x =>
    ((gridMult (gradSymbol r (kernel_step N i)) V x ^ 2 -
      ∫ V', gridMult (gradSymbol r (kernel_step N i)) V' x ^ 2 ∂noiseLaw N : ℝ) : ℂ)) k with hF
  have e : (fun V => gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) k) = (1 / 2 : ℂ) • ∑ i, F i := by
    funext V
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [hF, moments_Z_eq hr, gridHat, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  have hone : ∀ i, eLpNorm (F i) (ENNReal.ofReal p) (noiseLaw N) ≤
      ENNReal.ofReal (Cs * p * w) := by
    intro i
    have h := hs N (gradSymbol r (kernel_step N i)) 1
      (fun k => by rw [one_mul]; exact (massField_gradient hr (moments_step N i)).1 k) p hp k
    rwa [one_pow, mul_one] at h
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e, eLpNorm_const_smul, ← ofReal_norm, hhalf]
  refine (mul_le_mul_right ((eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans
    (Finset.sum_le_sum fun i _ => hone i)) _).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

/-! ### Polynomials in the field of a mesh under a tile law -/

/-- The tiles that carry a polynomial in the field of a mesh number at most `4 A R²`,
§8.3 [ss:proxy:3]. -/
private lemma moments_tiles {A R : ℝ} (hA : 1 ≤ A) (hR : 2 ≤ R) {ι θ : Type*} [Finite θ]
    {S : ι → Set (ℝ × ℝ)} {tile : ι → θ} (hT : IsTiling A R S tile) :
    ∃ T : Finset θ, (∀ i, pieceArea S i ≠ 0 → tile i ∈ T) ∧ (T.card : ℝ) ≤ 4 * A * R ^ 2 := by
  classical
  have hfin : ({t | ∃ i, tile i = t ∧ (S i).Nonempty} : Set θ).Finite := Set.toFinite _
  refine ⟨hfin.toFinset, fun i hi => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    refine ⟨i, rfl, Set.ne_empty_iff_nonempty.1 fun h0 => hi ?_⟩
    simp [pieceArea, h0]
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    refine (tiling_card_le hR hT).trans ?_
    have h1 : (R + 1) ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith

/-- A linear polynomial in the field of a mesh under a tile law, §8.3 [ss:proxy:3]. -/
private lemma moments_field_linear {A R : ℝ} (hA : 1 ≤ A) (hR : 2 ≤ R) {ι θ : Type*} [Fintype ι]
    [Fintype θ] {N : ℕ} [NeZero N] {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {tile : ι → θ}
    {ν : Measure (ι → ℝ)} (hS : IsPieces S) (hc : IsRefined N S c) (hT : IsTiling A R S tile)
    (hν : MeshTileLaw tile ν) (d : Site N → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun g => ∑ x, d x * meshField S c g x) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (12 * Real.sqrt A * R * Real.sqrt p * Real.sqrt (∑ x, d x ^ 2)) := by
  classical
  obtain ⟨T, hT1, hT2⟩ := moments_tiles hA hR hT
  obtain ⟨b, hb0, hbs, hb⟩ := (meshField_chaos hS hc).1 d
  simp only [hb]
  refine (meshTileLaw_linear hν T (fun i hi => hT1 i (hb0 i hi)) hp).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [hbs]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h1 : Real.sqrt T.card ≤ 2 * Real.sqrt A * R := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hT2.trans (le_of_eq ?_)⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  calc 6 * Real.sqrt p * Real.sqrt T.card ≤ 6 * Real.sqrt p * (2 * Real.sqrt A * R) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 12 * Real.sqrt A * R * Real.sqrt p := by ring

/-- A centred quadratic polynomial in the field of a mesh under a tile law, §8.3 [ss:proxy:3]. -/
private lemma moments_field_chaos {A R : ℝ} (hA : 1 ≤ A) (hR : 2 ≤ R) {ι θ : Type*} [Fintype ι]
    [Fintype θ] {N : ℕ} [NeZero N] {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {tile : ι → θ}
    {ν : Measure (ι → ℝ)} (hS : IsPieces S) (hc : IsRefined N S c) (hT : IsTiling A R S tile)
    (hν : MeshTileLaw tile ν) {M : Matrix (Site N) (Site N) ℝ} (hM : M.IsSymm) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (fun g => gaussChaos M (meshField S c g)) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (360 * A * R ^ 2 * p * matrixHS M) := by
  classical
  obtain ⟨T, hT1, hT2⟩ := moments_tiles hA hR hT
  obtain ⟨B, hBs, hB0, hBn, hB⟩ := (meshField_chaos hS hc).2 M hM
  simp only [hB]
  refine (meshTileLaw_chaos hν T hBs (fun i j hij => ⟨hT1 i (hB0 i j hij).1,
    hT1 j (hB0 i j hij).2⟩) hp).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hBn]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc 90 * p * T.card ≤ 90 * p * (4 * A * R ^ 2) :=
        mul_le_mul_of_nonneg_left hT2 (by positivity)
    _ = 360 * A * R ^ 2 * p := by ring

/-! ### The field at one point and its increments -/

/-- The field at one point under a tile law, before (8.5) [disp:proxy:5]: no power of `R`. -/
theorem massField_point_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (tile : ι → θ)
      (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c → IsTiling A R S tile →
      MeshTileLaw tile ν → ∀ p : ℝ, 1 ≤ p → ∀ x : Site N,
        eLpNorm (fun g => massField (N * h) (meshField S c g) x) (ENNReal.ofReal p) ν ≤
          ENNReal.ofReal (C * Real.sqrt p) := by
  obtain ⟨C, hC, H⟩ := massField_tile_sum hA
  refine ⟨6 * C, by positivity, fun R h N _ hM ι θ _ _ S c tile ν hS hc hT hν p hp x => ?_⟩
  classical
  obtain ⟨b, hb, hbs⟩ := H R h N hM S c tile hS hc hT x
  simp only [hb]
  refine (meshTileLaw_linear_sum hν b hp).trans (ENNReal.ofReal_le_ofReal ?_)
  calc 6 * Real.sqrt p * ∑ t, Real.sqrt (∑ i with tile i = t, b i ^ 2)
      ≤ 6 * Real.sqrt p * C := mul_le_mul_of_nonneg_left hbs (by positivity)
    _ = 6 * C * Real.sqrt p := by ring

/-- The increments of `Y` under a tile law, before (8.5) [disp:proxy:5]. -/
private lemma moments_increment {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (tile : ι → θ)
      (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c → IsTiling A R S tile →
      MeshTileLaw tile ν → ∀ p : ℝ, 2 ≤ p → ∀ x y : Site N,
        eLpNorm (fun g => massField (N * h) (meshField S c g) x -
          massField (N * h) (meshField S c g) y) (ENNReal.ofReal p) ν ≤
            ENNReal.ofReal (C * R ^ 2 * Real.sqrt p * gridDist x y ^ (7 / 8 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := gridMult_eLpNorm_le
  have hA0 : 0 < A := by linarith
  refine ⟨24 * Real.sqrt A * C * A * Real.sqrt 2, by positivity,
    fun R h N _ hM ι θ _ _ S c tile ν hS hc hT hν p hp x y => ?_⟩
  have hR := hM.two_le
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set r : ℝ := N * h with hr
  have hr0 : 0 < r := mul_pos hN hM.pos
  have hrr : r + r⁻¹ ≤ 2 * A * R := by
    have h1 : r⁻¹ ≤ A * R := by
      rw [inv_le_iff_one_le_mul₀ hr0]
      have h2 := hM.le_side
      have h3 : R * 1 ≤ R * (A * r) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h2 := hM.side_le
    linarith
  have hδ : 0 ≤ gridDist x y ^ (7 / 8 : ℝ) := by
    refine Real.rpow_nonneg ?_ _
    unfold gridDist
    positivity
  have hK := (H N (fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) (2 * A * R) (fun k =>
    (massSymbol_le hr0 k).trans (mul_le_mul_of_nonneg_right hrr (by unfold freqSq; positivity)))
    2 one_le_two x y).2
  obtain ⟨c₁, h₁⟩ := moments_linear (fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) x
  obtain ⟨c₂, h₂⟩ := moments_linear (fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) y
  have hd : ∀ V : Site N → ℝ, massField r V x - massField r V y =
      ∑ z, (c₁ z - c₂ z) * V z := by
    intro V
    rw [massField, h₁, h₂, ← Finset.sum_sub_distrib]
    simp only [sub_mul]
  have hK' : eLpNorm (fun V : Site N → ℝ => ∑ z, (c₁ z - c₂ z) * V z) (ENNReal.ofReal 2)
      (Anderson2D.Grid.stdGauss (Site N)) ≤
        ENNReal.ofReal (C * (2 * A * R) * Real.sqrt 2 * gridDist x y ^ (7 / 8 : ℝ)) := by
    simp only [← hd]
    exact hK
  have hK0 : 0 ≤ C * (2 * A * R) * Real.sqrt 2 * gridDist x y ^ (7 / 8 : ℝ) := by positivity
  have hsq := moments_sq_integral_le (by fun_prop) hK0 hK'
  rw [(moments_linear_sq fun z => c₁ z - c₂ z).2] at hsq
  simp only [hd]
  refine (moments_field_linear hA hR hS hc hT hν _ (by linarith)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨hK0, hsq⟩) (by positivity)).trans
    (le_of_eq ?_)
  ring

/-- The Hölder seminorm under a tile law, (8.5) [disp:proxy:5]. -/
theorem massField_holder_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (tile : ι → θ)
      (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c → IsTiling A R S tile →
      MeshTileLaw tile ν → ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun g => holderSemi (3 / 4) (massField (N * h) (meshField S c g)))
          (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C * R ^ 2 * Real.sqrt p) := by
  obtain ⟨C, hC, H⟩ := moments_increment hA
  obtain ⟨Ch, hCh, hh⟩ := holderSemi_eLpNorm_le (α := 3 / 4) (α' := 7 / 8) (by norm_num)
    (by norm_num)
  refine ⟨Ch * C, by positivity, fun R h N _ hM ι θ _ _ S c tile ν hS hc hT hν p hp => ?_⟩
  have hprob := (meshTileLaw_prob hν).1
  have h1 := hh N ν (fun x g => massField (N * h) (meshField S c g) x) (C * R ^ 2) (by positivity)
    (fun q hq x y => H R h N hM S c tile ν hS hc hT hν q hq x y) p hp
  rwa [← mul_assoc] at h1

/-! ### The exponential of the supremum -/

/-- The terms of the exponential series of a variable with Gaussian moments, for the first term
of (8.5) [disp:proxy:5]. -/
private lemma moments_series_term (a : ℝ) (n : ℕ) :
    (a * Real.sqrt (2 * n)) ^ n / n.factorial ≤
      (1 / 2 : ℝ) ^ n + (4 * Real.exp 1 * a ^ 2) ^ n / n.factorial := by
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1 : (n : ℝ) ^ n ≤ Real.exp 1 ^ n * n.factorial := by
    have h := Real.pow_div_factorial_le_exp n (Nat.cast_nonneg n) n
    rw [div_le_iff₀ hf] at h
    rwa [← Real.exp_natCast_mul, mul_one]
  set u : ℝ := (1 / 2 : ℝ) ^ n with hu
  set v : ℝ := (4 * Real.exp 1 * a ^ 2) ^ n / n.factorial with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  have h2 : ((a * Real.sqrt (2 * n)) ^ n / n.factorial) ^ 2 ≤ u * v := by
    have e1 : ((a * Real.sqrt (2 * n)) ^ n / n.factorial) ^ 2 =
        (a ^ 2) ^ n * 2 ^ n * (n : ℝ) ^ n / (n.factorial : ℝ) ^ 2 := by
      rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_pow, Real.sq_sqrt (by positivity),
        mul_pow, mul_pow]
      ring
    have e2 : u * v = (a ^ 2) ^ n * 2 ^ n * (Real.exp 1 ^ n * n.factorial) /
        (n.factorial : ℝ) ^ 2 := by
      have e3 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      rw [hu, hv, mul_pow, mul_pow, e3, div_pow, one_pow]
      field_simp
    rw [e1, e2]
    gcongr
  nlinarith [mul_nonneg hu0 hv0, sq_nonneg u, sq_nonneg v]

/-- Exponential moments of a variable whose `L^q` norms are at most `K √q`, for the first term
of (8.5) [disp:proxy:5]. -/
private lemma moments_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ q : ℝ, 2 ≤ q → eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K * Real.sqrt q))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |X ω|)) ∂μ ≤
      ENNReal.ofReal (2 + Real.exp (4 * Real.exp 1 * (t * K) ^ 2)) := by
  have hsum : ∀ s : ℝ, HasSum (fun n => s ^ n / (n.factorial : ℝ)) (Real.exp s) := by
    intro s
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp s
  have hexp : ∀ ω, ENNReal.ofReal (Real.exp (t * |X ω|)) =
      ∑' n : ℕ, ENNReal.ofReal ((t * |X ω|) ^ n / n.factorial) := by
    intro ω
    rw [← (hsum (t * |X ω|)).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum _).summable]
  have hmom : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((t * |X ω|) ^ n / n.factorial) ∂μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (4 * Real.exp 1 * (t * K) ^ 2) ^ n / n.factorial) := by
    intro n
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (moments_series_term (t * K) n))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h1 : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ n) ∂μ ≤
        ENNReal.ofReal ((K * Real.sqrt (2 * n)) ^ n) := by
      have h2 := moments_lintegral_rpow (μ := μ) hX hn0
      simp only [Real.rpow_natCast] at h2
      rw [h2]
      have h3 : eLpNorm X (ENNReal.ofReal n) μ ≤ ENNReal.ofReal (K * Real.sqrt (2 * n)) :=
        (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans
          (h (2 * n) (by linarith))
      refine (ENNReal.rpow_le_rpow h3 hn0.le).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hn0.le, Real.rpow_natCast]
    have e : ∀ ω, ENNReal.ofReal ((t * |X ω|) ^ n / n.factorial) =
        ENNReal.ofReal (t ^ n / n.factorial) * ENNReal.ofReal (|X ω| ^ n) := by
      intro ω
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]
      ring
    simp only [e]
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc t K, mul_pow t]
    ring
  have hgeo : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := hasSum_geometric_two
  have htot := hgeo.add (hsum (4 * Real.exp 1 * (t * K) ^ 2))
  simp only [hexp]
  rw [lintegral_tsum fun n => by fun_prop]
  refine (tsum_le_tsum hmom).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) htot.summable, htot.tsum_eq]

/-- Two residues in one block of length `N / L` are at cyclic distance less than `N / L`, for the
net of (8.5) [disp:proxy:5]. -/
private lemma moments_block {N L : ℕ} [NeZero N] {a b : ZMod N}
    (h : a.val * L / N = b.val * L / N) : cyclicDist a b * L ≤ N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ a b : ZMod N, a.val * L / N = b.val * L / N → b.val ≤ a.val →
      (a - b).val * L ≤ N := by
    intro a b h hab
    rw [ZMod.val_sub hab, Nat.sub_mul]
    have h1 := Nat.div_add_mod (a.val * L) N
    have h2 := Nat.div_add_mod (b.val * L) N
    have h3 := Nat.mod_lt (a.val * L) hN
    rw [h] at h1
    omega
  rcases le_total b.val a.val with hab | hab
  · exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (key a b h hab)
  · exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (key b a h.symm hab)

/-- The net for the first term of (8.5) [disp:proxy:5]: at most `4 R⁸` sites, and every site is
within `R⁻⁴` of one of them. -/
private lemma moments_net {R : ℝ} (hR : 1 ≤ R) (N : ℕ) [NeZero N] :
    ∃ F : Finset (Site N), (F.card : ℝ) ≤ 4 * R ^ 8 ∧
      ∀ x : Site N, ∃ y ∈ F, gridDist x y ≤ (R ^ 4)⁻¹ := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  set L : ℕ := ⌈R ^ 4⌉₊ with hL
  have hL1 : R ^ 4 ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) ≤ 2 * R ^ 4 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ R ^ 4 by linarith)
    linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hL0' : 0 < L := by exact_mod_cast hL0
  set key : Site N → ℕ × ℕ := fun x => (x.1.val * L / N, x.2.val * L / N) with hkey
  refine ⟨(Finset.range L ×ˢ Finset.range L).image (Function.invFun key), ?_, fun x => ?_⟩
  · have h1 : (((Finset.range L ×ˢ Finset.range L).image (Function.invFun key)).card : ℝ) ≤
        (L : ℝ) * L := by
      have h := Finset.card_image_le (s := Finset.range L ×ˢ Finset.range L)
        (f := Function.invFun key)
      rw [Finset.card_product, Finset.card_range] at h
      exact_mod_cast h
    refine h1.trans ((mul_le_mul hL2 hL2 hL0.le (by positivity)).trans (le_of_eq ?_))
    ring
  · have hblk : ∀ a : ZMod N, a.val * L / N < L := by
      intro a
      refine (Nat.div_lt_iff_lt_mul hN).2 ?_
      rw [mul_comm L]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt a) hL0'
    refine ⟨Function.invFun key (key x), Finset.mem_image_of_mem _
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (hblk x.1), Finset.mem_range.2 (hblk x.2)⟩), ?_⟩
    have h1 : key (Function.invFun key (key x)) = key x := Function.invFun_eq ⟨x, rfl⟩
    set y := Function.invFun key (key x)
    have h2 := moments_block (a := x.1) (b := y.1) (congrArg Prod.fst h1).symm
    have h3 := moments_block (a := x.2) (b := y.2) (congrArg Prod.snd h1).symm
    have h4 : torusDist x y * L ≤ N := by
      rw [torusDist]
      rcases max_choice (cyclicDist x.1 y.1) (cyclicDist x.2 y.2) with h | h <;> rw [h]
      · exact h2
      · exact h3
    have h5 : (torusDist x y : ℝ) * L ≤ N := by exact_mod_cast h4
    rw [gridDist, div_le_iff₀ hNr]
    have h6 : (torusDist x y : ℝ) * R ^ 4 ≤ N :=
      (mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg _)).trans h5
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h6

/-- The exponential of the supremum under a tile law, (8.5) [disp:proxy:5]: a net of `O(R⁸)` points,
so that the power of `R` is `8 / p`. -/
theorem massField_exp_le {A p : ℝ} (hA : 1 ≤ A) (hp : 2 ≤ p) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (tile : ι → θ)
      (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c → IsTiling A R S tile →
      MeshTileLaw tile ν →
        eLpNorm (fun g => Real.exp (gridSup (massField (N * h) (meshField S c g))))
          (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C * R ^ (8 / p)) := by
  obtain ⟨C1, hC1, H1⟩ := massField_point_le hA
  obtain ⟨C2, hC2, H2⟩ := massField_holder_le hA
  have hp0 : 0 < p := by linarith
  set D1 : ℝ := 2 + Real.exp (4 * Real.exp 1 * (2 * p * C1) ^ 2) with hD1
  set D2 : ℝ := 2 + Real.exp (4 * Real.exp 1 * (2 * p * C2) ^ 2) with hD2
  have hD1' : 0 < D1 := by positivity
  have hD2' : 0 < D2 := by positivity
  refine ⟨(4 * D1 + D2) ^ p⁻¹, by positivity, fun R h N _ hM ι θ _ _ S c tile ν hS hc hT hν => ?_⟩
  have hprob := (meshTileLaw_prob hν).1
  have hR := hM.two_le
  have hR0 : 0 < R := by linarith
  have hm := moments_measurable_mesh S c
  set Y : (ι → ℝ) → Site N → ℝ := fun g => massField (N * h) (meshField S c g) with hY
  have hYm : ∀ x, Measurable fun g => Y g x := fun x =>
    (moments_measurable_field (N * h) x).comp hm
  have hHm : Measurable fun g => holderSemi (3 / 4) (Y g) :=
    (moments_measurable_semi (N * h)).comp hm
  have hSm : Measurable fun g => gridSup (Y g) := (moments_measurable_sup (N * h)).comp hm
  obtain ⟨F, hF, hnet⟩ := moments_net (show 1 ≤ R by linarith) N
  -- the fluctuation between the points of the net
  set B : (ι → ℝ) → ℝ := (R ^ 3)⁻¹ • fun g => holderSemi (3 / 4) (Y g) with hB
  have hBm : Measurable B := hHm.const_smul _
  have hpow : ((R ^ 4)⁻¹) ^ (3 / 4 : ℝ) = (R ^ 3)⁻¹ := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast R 4, ← Real.rpow_mul hR0.le,
      ← Real.rpow_natCast R 3]
    norm_num
  have hBq : ∀ q : ℝ, 2 ≤ q → eLpNorm B (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (C2 * Real.sqrt q) := by
    intro q hq
    rw [hB, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_right (H2 R h N hM S c tile ν hS hc hT hν q hq) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (R ^ 3)⁻¹ * (C2 * R ^ 2 * Real.sqrt q) = C2 * Real.sqrt q * R⁻¹ := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  -- the pointwise bound
  have hpt : ∀ g, Real.exp (p * gridSup (Y g)) ≤
      (∑ y ∈ F, Real.exp (2 * p * |Y g y|)) + Real.exp (2 * p * |B g|) := by
    intro g
    have hsup : ∃ x : Site N, gridSup (Y g) = |Y g x| := by
      obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x : Site N => |Y g x|)
      exact ⟨x, hx.symm⟩
    obtain ⟨x, hx⟩ := hsup
    obtain ⟨y, hyF, hxy⟩ := hnet x
    have hd0 : 0 ≤ gridDist x y := by unfold gridDist; positivity
    obtain ⟨-, h2, h3, -⟩ := holderNorm_bounds (α := 3 / 4) (by norm_num) (Y g) x y
    have h4 : |Y g x| ≤ |Y g y| + |B g| := by
      have h5 : ‖Y g x - Y g y‖ ≤ holderSemi (3 / 4) (Y g) * (R ^ 3)⁻¹ := by
        rw [← hpow]
        exact h2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hd0 hxy (by norm_num)) h3)
      have h6 : B g = holderSemi (3 / 4) (Y g) * (R ^ 3)⁻¹ := by
        rw [hB, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [Real.norm_eq_abs, ← h6] at h5
      have h7 := abs_sub_abs_le_abs_sub (Y g x) (Y g y)
      linarith [le_abs_self (B g)]
    have h8 : Real.exp (2 * p * |Y g y|) ≤ ∑ y ∈ F, Real.exp (2 * p * |Y g y|) :=
      Finset.single_le_sum (f := fun y => Real.exp (2 * p * |Y g y|))
        (fun _ _ => (Real.exp_pos _).le) hyF
    rw [hx]
    rcases le_total |Y g y| |B g| with h9 | h9
    · have : Real.exp (p * |Y g x|) ≤ Real.exp (2 * p * |B g|) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h10 : 0 ≤ ∑ y ∈ F, Real.exp (2 * p * |Y g y|) :=
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      linarith
    · have : Real.exp (p * |Y g x|) ≤ Real.exp (2 * p * |Y g y|) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith [Real.exp_pos (2 * p * |B g|)]
  have hint : ∫⁻ g, ENNReal.ofReal (Real.exp (p * gridSup (Y g))) ∂ν ≤
      ENNReal.ofReal ((4 * D1 + D2) * R ^ 8) := by
    have h1 : ∀ y, ∫⁻ g, ENNReal.ofReal (Real.exp (2 * p * |Y g y|)) ∂ν ≤ ENNReal.ofReal D1 :=
      fun y => moments_exp_le (hYm y) hC1.le
        (fun q hq => H1 R h N hM S c tile ν hS hc hT hν q (by linarith) y) (by positivity)
    have h2 : ∫⁻ g, ENNReal.ofReal (Real.exp (2 * p * |B g|)) ∂ν ≤ ENNReal.ofReal D2 :=
      moments_exp_le hBm hC2.le hBq (by positivity)
    calc ∫⁻ g, ENNReal.ofReal (Real.exp (p * gridSup (Y g))) ∂ν
        ≤ ∫⁻ g, ((∑ y ∈ F, ENNReal.ofReal (Real.exp (2 * p * |Y g y|))) +
            ENNReal.ofReal (Real.exp (2 * p * |B g|))) ∂ν := by
          refine lintegral_mono fun g => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le,
            ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
              (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (hpt g)
      _ = (∑ y ∈ F, ∫⁻ g, ENNReal.ofReal (Real.exp (2 * p * |Y g y|)) ∂ν) +
            ∫⁻ g, ENNReal.ofReal (Real.exp (2 * p * |B g|)) ∂ν := by
          rw [lintegral_add_right _ (by fun_prop), lintegral_finsetSum _ fun y _ => by
            have := hYm y
            fun_prop]
      _ ≤ (∑ _y ∈ F, ENNReal.ofReal D1) + ENNReal.ofReal D2 :=
          add_le_add (Finset.sum_le_sum fun y _ => h1 y) h2
      _ = ENNReal.ofReal (F.card * D1 + D2) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hD2'.le]
      _ ≤ ENNReal.ofReal ((4 * D1 + D2) * R ^ 8) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 := mul_le_mul_of_nonneg_right hF hD1'.le
          have h4 : D2 * 1 ≤ D2 * R ^ 8 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hD2'.le
          linarith
  have hEm : Measurable fun g => Real.exp (gridSup (Y g)) := hSm.exp
  have h5 := moments_lintegral_rpow (μ := ν) hEm hp0
  have h6 : ∀ g, |Real.exp (gridSup (Y g))| ^ p = Real.exp (p * gridSup (Y g)) := by
    intro g
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
  simp only [h6] at h5
  rw [h5] at hint
  have h7 := ENNReal.rpow_le_rpow hint (inv_nonneg.2 hp0.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hp0.le),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast R 8,
    ← Real.rpow_mul hR0.le] at h7
  exact h7

/-! ### The norm of `Z` -/

/-- A field whose Fourier coefficients have `L^p` norm at most `K (⟨k⟩⁻² log(2 + |k|))^{1/2}` has
the third norm of (8.5) [disp:proxy:5] at most a constant times `K`. -/
private lemma moments_sobolev : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] {Ω : Type}
    [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Site N → ℂ),
    (∀ k, Measurable fun ω => gridHat (f ω) k) → ∀ p K : ℝ, 2 ≤ p → 0 ≤ K →
    (∀ k, eLpNorm (fun ω => gridHat (f ω) k) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K *
      Real.sqrt (Real.log (2 + Real.sqrt (freqSq k)) * (1 + freqSq k)⁻¹))) →
    eLpNorm (fun ω => Real.sqrt (sobSq (-(1 / 8)) (f ω))) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * K) := by
  obtain ⟨Cl, hCl, hl⟩ := latticeSum_log (θ := 1 / 8) (by norm_num)
  refine ⟨Real.sqrt Cl, by positivity, fun N _ Ω _ μ f hhm p K hp hK hZ => ?_⟩
  have hf : ∀ k : Site N, 0 ≤ freqSq k := fun k => by unfold freqSq; positivity
  have hlog : ∀ k : Site N, 0 ≤ Real.log (2 + Real.sqrt (freqSq k)) := fun k =>
    Real.log_nonneg (by linarith [Real.sqrt_nonneg (freqSq k)])
  set w : Site N → ℝ := fun k =>
    Real.log (2 + Real.sqrt (freqSq k)) * (1 + freqSq k)⁻¹ with hwdef
  have hw : ∀ k, 0 ≤ w k := fun k =>
    mul_nonneg (hlog k) (inv_nonneg.2 (by linarith [hf k]))
  set u : Site N → Ω → ℝ := fun k ω => (1 + freqSq k) ^ (-(1 / 16) : ℝ) *
    ‖gridHat (f ω) k‖ with hudef
  have hum : ∀ k, Measurable (u k) := fun k => (hhm k).norm.const_mul _
  have hpw : ∀ k : Site N, 0 ≤ (1 + freqSq k) ^ (-(1 / 16) : ℝ) := fun k =>
    Real.rpow_nonneg (by linarith [hf k]) _
  have hpw2 : ∀ k : Site N, ((1 + freqSq k) ^ (-(1 / 16) : ℝ)) ^ 2 =
      (1 + freqSq k) ^ (-(1 / 8) : ℝ) := by
    intro k
    rw [← Real.rpow_mul_natCast (by linarith [hf k])]
    norm_num
  have hsob : (fun ω => Real.sqrt (sobSq (-(1 / 8)) (f ω))) =
      fun ω => ‖∑ k, u k ω ^ 2‖ ^ (1 / 2 : ℝ) := by
    funext ω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _), ← Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hudef, mul_pow, hpw2]
  have hu : ∀ k, eLpNorm (u k) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((1 + freqSq k) ^ (-(1 / 16) : ℝ) * (K * Real.sqrt (w k))) := by
    intro k
    have e : u k = (1 + freqSq k) ^ (-(1 / 16) : ℝ) • fun ω => ‖gridHat (f ω) k‖ := rfl
    rw [e, eLpNorm_const_smul, eLpNorm_norm _ (hhm k).aestronglyMeasurable, ← ofReal_norm,
      Real.norm_of_nonneg (hpw k), ENNReal.ofReal_mul (hpw k)]
    exact mul_le_mul_right (hZ k) _
  have hsq : ∀ k, eLpNorm (fun ω => u k ω ^ 2) (ENNReal.ofReal (p / 2)) μ ≤
      ENNReal.ofReal (K ^ 2 * ((1 + freqSq k) ^ (-(1 + 1 / 8) : ℝ) *
        Real.log (2 + Real.sqrt (freqSq k)))) := by
    intro k
    have e : (fun ω => u k ω ^ 2) = fun ω => ‖u k ω‖ ^ (2 : ℝ) := by
      funext ω
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have ep : ENNReal.ofReal (p / 2) * ENNReal.ofReal 2 = ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_mul (by linarith), div_mul_cancel₀ p two_ne_zero]
    rw [e, eLpNorm_norm_rpow _ (hum k).aestronglyMeasurable two_pos, ep]
    refine (ENNReal.rpow_le_rpow (hu k) zero_le_two).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hpw k) (mul_nonneg hK (Real.sqrt_nonneg _)))
      zero_le_two, Real.rpow_two]
    congr 1
    have e2 : (1 + freqSq k) ^ (-(1 + 1 / 8) : ℝ) =
        (1 + freqSq k) ^ (-(1 / 8) : ℝ) * (1 + freqSq k)⁻¹ := by
      rw [← Real.rpow_neg_one (1 + freqSq k), ← Real.rpow_add (by linarith [hf k])]
      norm_num
    rw [mul_pow, mul_pow, hpw2, Real.sq_sqrt (hw k), e2]
    simp only [hwdef]
    ring
  have hsum : eLpNorm (fun ω => ∑ k, u k ω ^ 2) (ENNReal.ofReal (p / 2)) μ ≤
      ENNReal.ofReal (K ^ 2 * Cl) := by
    have e : (fun ω => ∑ k, u k ω ^ 2) = ∑ k, fun ω => u k ω ^ 2 := by
      funext ω
      rw [Finset.sum_apply]
    have hq : 1 ≤ ENNReal.ofReal (p / 2) := ENNReal.one_le_ofReal.mpr (by linarith)
    rw [e]
    refine (eLpNorm_sum_le hq).trans ((Finset.sum_le_sum fun k _ => hsq k).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (sq_nonneg K)
      (mul_nonneg (Real.rpow_nonneg (by linarith [hf k]) _) (hlog k)), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hl N) (sq_nonneg K))
  have hSm : Measurable fun ω => ∑ k, u k ω ^ 2 :=
    Finset.measurable_sum _ fun k _ => (hum k).pow_const 2
  have ep : ENNReal.ofReal p * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_mul (by linarith), mul_one_div]
  rw [hsob, eLpNorm_norm_rpow _ hSm.aestronglyMeasurable one_half_pos, ep]
  refine (ENNReal.rpow_le_rpow hsum one_half_pos.le).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) one_half_pos.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK, mul_comm]

/-- `Z` at a site is a centred quadratic polynomial in the noise, §8.3 [ss:proxy:3]. -/
private lemma moments_Z_chaos {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r) (x : Site N) :
    ∃ M : Matrix (Site N) (Site N) ℝ, M.IsSymm ∧ ∀ V, meshZ r V x = gaussChaos M V := by
  choose c hc using fun i => moments_linear (gradSymbol r (kernel_step N i)) x
  refine ⟨Matrix.of fun y y' => 1 / 2 * ∑ i, c i y * c i y', Matrix.IsSymm.ext fun y y' => ?_,
    fun V => ?_⟩
  · simp only [Matrix.of_apply, mul_comm (c _ y)]
  have h : ∀ i, gridMult (gradSymbol r (kernel_step N i)) V x ^ 2 -
      ∫ V', gridMult (gradSymbol r (kernel_step N i)) V' x ^ 2 ∂noiseLaw N =
        ∑ y, ∑ y', c i y * c i y' * (V y * V y' - if y = y' then 1 else 0) := by
    intro i
    have h1 : ∫ V', gridMult (gradSymbol r (kernel_step N i)) V' x ^ 2 ∂noiseLaw N =
        ∑ y, c i y ^ 2 := by
      simp only [hc]
      exact (moments_linear_sq (c i)).2
    rw [h1, hc]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
    · simp [sq]
  rw [moments_Z_eq hr, Finset.sum_congr rfl fun i _ => h i, gaussChaos, Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Matrix.of_apply, ← Finset.sum_mul, mul_assoc]

/-- A real combination of the values of `Z` that is controlled in `L²` of the reference law is
controlled under a tile law, with the factor `p R²`, §8.3 [ss:proxy:3]. -/
private lemma moments_Z_transfer {A R : ℝ} (hA : 1 ≤ A) (hR : 2 ≤ R) {ι θ : Type*} [Fintype ι]
    [Fintype θ] {N : ℕ} [NeZero N] {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {tile : ι → θ}
    {ν : Measure (ι → ℝ)} (hS : IsPieces S) (hc : IsRefined N S c) (hT : IsTiling A R S tile)
    (hν : MeshTileLaw tile ν) {r : ℝ} (hr : 0 < r) (a : Site N → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : eLpNorm (fun V => ∑ x, a x * meshZ r V x) (ENNReal.ofReal 2) (noiseLaw N) ≤
      ENNReal.ofReal K) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun g => ∑ x, a x * meshZ r (meshField S c g) x) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (360 * A * R ^ 2 * p * K) := by
  choose M hMs hM using fun x : Site N => moments_Z_chaos hr x
  set B : Matrix (Site N) (Site N) ℝ := Matrix.of fun y y' => ∑ x, a x * M x y y' with hB
  have hBs : B.IsSymm := Matrix.IsSymm.ext fun y y' => by
    simp only [hB, Matrix.of_apply, (hMs _).apply y y']
  have e : ∀ V, ∑ x, a x * meshZ r V x = gaussChaos B V := by
    intro V
    simp only [hM, gaussChaos, hB, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ => by ring
  simp only [e] at h ⊢
  have hm : Measurable (gaussChaos B) := by
    unfold gaussChaos
    fun_prop
  have h1 : ∫ V, gaussChaos B V ^ 2 ∂Anderson2D.Grid.stdGauss (Site N) ≤ K ^ 2 :=
    moments_sq_integral_le hm hK h
  rw [gaussChaos_sq_integral hBs] at h1
  have h2 : matrixHS B ≤ K := by
    refine le_of_sq_le_sq ?_ hK
    nlinarith [sq_nonneg (matrixHS B)]
  have hA0 : 0 < A := by linarith
  exact (moments_field_chaos hA hR hS hc hT hν hBs hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 (by positivity)))

/-- The norm of `Z` under a tile law, (8.5) [disp:proxy:5]. -/
theorem meshZ_sobolev_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (tile : ι → θ)
      (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c → IsTiling A R S tile →
      MeshTileLaw tile ν → ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun g => Real.sqrt (sobSq (-(1 / 8))
          fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ))) (ENNReal.ofReal p) ν ≤
            ENNReal.ofReal (C * p * R ^ 2) := by
  obtain ⟨C0, hC0, H0⟩ := meshZ_hat_le
  obtain ⟨C3, hC3, H3⟩ := moments_sobolev
  have hA0 : 0 < A := by linarith
  refine ⟨C3 * (1440 * A * C0), by positivity,
    fun R h N _ hM ι θ _ _ S c tile ν hS hc hT hν p hp => ?_⟩
  have hR := hM.two_le
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set r : ℝ := N * h with hr
  have hr0 : 0 < r := mul_pos hN hM.pos
  have hp1 : 1 ≤ p := by linarith
  have hm := moments_measurable_mesh S c
  refine (H3 N ν (fun g x => ((meshZ r (meshField S c g) x : ℝ) : ℂ))
    (fun k => (moments_measurable_hat r k).comp hm) p (1440 * A * C0 * p * R ^ 2) hp (by positivity)
    fun k => ?_).trans (le_of_eq (by ring_nf))
  set ℓ : ℝ := Real.sqrt (Real.log (2 + Real.sqrt (freqSq k)) * (1 + freqSq k)⁻¹) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.sqrt_nonneg _
  set φ : Site N → ℂ := fun x => ((N : ℂ) ^ 2)⁻¹ * star (Anderson2D.Fourier.phase N k x) with hφ
  have hhat : ∀ V, gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) k =
      ∑ x, φ x * ((meshZ r V x : ℝ) : ℂ) := by
    intro V
    rw [gridHat, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hφ]; ring
  have hre : ∀ V, (gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) k).re =
      ∑ x, (φ x).re * meshZ r V x := by
    intro V
    rw [hhat, Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ => Complex.re_mul_ofReal _ _
  have him : ∀ V, (gridHat (fun x => ((meshZ r V x : ℝ) : ℂ)) k).im =
      ∑ x, (φ x).im * meshZ r V x := by
    intro V
    rw [hhat, Complex.im_sum]
    exact Finset.sum_congr rfl fun x _ => Complex.im_mul_ofReal _ _
  have hZm := fun x => moments_measurable_Z (N := N) r x
  have h2 := H0 N r hr0 2 one_le_two k
  have hK : 0 ≤ C0 * 2 * ℓ := by positivity
  have h1 := moments_Z_transfer hA hR hS hc hT hν hr0 (fun x => (φ x).re) hK
    ((eLpNorm_mono (by fun_prop) fun V => by
      rw [← hre, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _).trans h2) hp1
  have h3 := moments_Z_transfer hA hR hS hc hT hν hr0 (fun x => (φ x).im) hK
    ((eLpNorm_mono (by fun_prop) fun V => by
      rw [← him, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm _).trans h2) hp1
  have hZm' := fun x => (hZm x).comp hm
  simp only [Function.comp_def] at hZm'
  set X1 : (ι → ℝ) → ℝ := fun g => ∑ x, (φ x).re * meshZ r (meshField S c g) x with hX1
  set X2 : (ι → ℝ) → ℝ := fun g => ∑ x, (φ x).im * meshZ r (meshField S c g) x with hX2
  have hX1m : Measurable X1 := by fun_prop
  have hX2m : Measurable X2 := by fun_prop
  refine (eLpNorm_mono_real (g := (fun g => ‖X1 g‖) + fun g => ‖X2 g‖)
    ((moments_measurable_hat r k).comp hm).aestronglyMeasurable fun g => ?_).trans ?_
  · have h4 := Complex.norm_le_abs_re_add_abs_im
      (gridHat (fun x => ((meshZ r (meshField S c g) x : ℝ) : ℂ)) k)
    rw [hre, him] at h4
    exact h4
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp1)).trans ?_
  rw [eLpNorm_norm _ hX1m.aestronglyMeasurable, eLpNorm_norm _ hX2m.aestronglyMeasurable]
  refine (add_le_add h1 h3).trans (le_of_eq ?_)
  have h0 : 0 ≤ 360 * A * R ^ 2 * p * (C0 * 2 * ℓ) := by positivity
  rw [← ENNReal.ofReal_add h0 h0]
  congr 1
  ring

/-! ### The random constant -/

/-- (8.5) [disp:proxy:5]: all moments of the random constant are polynomial in `R`, uniformly in the
mesh, the tiling and the tile law. -/
theorem meshP_moment {A p : ℝ} (hA : 1 ≤ A) (hp : 2 ≤ p) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (tile : ι → θ)
      (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c → IsTiling A R S tile →
      MeshTileLaw tile ν →
        eLpNorm (fun g => meshP (N * h) (meshField S c g)) (ENNReal.ofReal p) ν ≤
          ENNReal.ofReal (C * R ^ C) := by
  obtain ⟨C1, hC1, H1⟩ := massField_exp_le hA hp
  obtain ⟨C2, hC2, H2⟩ := massField_holder_le hA
  obtain ⟨C3, hC3, H3⟩ := meshZ_sobolev_le hA
  have hp0 : 0 < p := by linarith
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  set C : ℝ := 4 + C1 + C2 * Real.sqrt p + C3 * p with hC
  refine ⟨C, by positivity, fun R h N _ hM ι θ _ _ S c tile ν hS hc hT hν => ?_⟩
  have hR := hM.two_le
  have hR1 : 1 ≤ R := by linarith
  have hm := moments_measurable_mesh S c
  have e : (fun g => meshP (N * h) (meshField S c g)) =
      ((fun g => Real.exp (gridSup (massField (N * h) (meshField S c g)))) +
        fun g => holderSemi (3 / 4) (massField (N * h) (meshField S c g))) +
        fun g => Real.sqrt (sobSq (-(1 / 8))
          fun x => ((meshZ (N * h) (meshField S c g) x : ℝ) : ℂ)) := rfl
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  rw [e]
  refine (eLpNorm_add_le hp1).trans ((add_le_add ((eLpNorm_add_le hp1).trans
    (add_le_add (H1 R h N hM S c tile ν hS hc hT hν) (H2 R h N hM S c tile ν hS hc hT hν p hp)))
    (H3 R h N hM S c tile ν hS hc hT hν p hp)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hC4 : 4 ≤ C := by
    have : 0 ≤ C1 + C2 * Real.sqrt p + C3 * p := by positivity
    linarith
  have hpos : 0 ≤ R ^ C := by positivity
  have h1 : R ^ (8 / p) ≤ R ^ C := by
    refine Real.rpow_le_rpow_of_exponent_le hR1 (le_trans ?_ hC4)
    rw [div_le_iff₀ hp0]
    linarith
  have h2 : R ^ 2 ≤ R ^ C := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 hC1.le
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos hC2 hs).le
  have h5 := mul_le_mul_of_nonneg_left h2 (mul_pos hC3 hp0).le
  have e2 : C * R ^ C = 4 * R ^ C + C1 * R ^ C + C2 * Real.sqrt p * R ^ C + C3 * p * R ^ C := by
    nth_rewrite 1 [hC]
    ring
  rw [e2]
  linarith

end AndersonEdge
