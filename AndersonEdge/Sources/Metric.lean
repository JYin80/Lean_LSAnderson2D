module

public import AndersonEdge.Sources.Objects

/-!
# The metric of a coefficient space

§16.1 [sub:sources-1] and §16.3 [sub:sources-3]: the square root of `B_s` is a norm, also for
dependent source columns; its Gram matrix; the comparison of the metric on one unit of time from the
points of a net; the tests on the whole coefficient space and the bounds (16.1) [eq:F58].
-/

@[expose] public section

open Matrix
open scoped ComplexOrder
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The Gram matrix `D*(Im G)D + κ` of the form `B_s`, §16.3 [sub:sources-3]. -/
def mapGram (d : RespData l) (κ : ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Dᴴ * ((2 * Complex.I)⁻¹ • (d.G - d.Gᴴ)) * D + (κ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- A net of the unit sphere of a form `B` with radius `ϱ`: unit points, and every unit vector is
within `B^{1/2}`-distance `ϱ` of one of them, §16.3 [sub:sources-3]. -/
def IsCoeffNet {n N : ℕ} (B : (Fin n → ℂ) → ℝ) (ϱ : ℝ) (pt : Fin N → Fin n → ℂ) : Prop :=
  (∀ i, B (pt i) = 1) ∧ ∀ f, B f = 1 → ∃ i, B (f - pt i) ≤ ϱ ^ 2

/-- The tests of §16.2 [sub:sources-2] on a coefficient space through order `m`, both orientations:
`N_j ≤ H^N_jB`, `F_j ≤ H^F_jB²`, and both parts of `A_j` at most `H^A_j√(BB)`, `j ≥ 1` for `N_j`
and `A_j`. -/
def MapTests (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (m : ℕ) (HN HF HA : ℕ → ℝ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) : Prop :=
  ∀ (rev : Bool) (f : Fin n → ℂ), ∀ j ≤ m,
    (1 ≤ j → outN d φ j rev (D *ᵥ f) ≤ HN j * mapForm d κ D f) ∧
    outF d φ j rev (D *ᵥ f) ≤ HF j * mapForm d κ D f ^ 2 ∧
    (1 ≤ j → ∀ (g : Fin n → ℂ) (im : Bool), |partC im (srcPair d φ j rev (D *ᵥ g) (D *ᵥ f))| ≤
      HA j * Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f))

/-! ### The Gram matrix -/

omit [NeZero l] in
/-- `Im G = (G − G*)/2i` is Hermitian. -/
private theorem metric_imPart_herm (G : Matrix (Site l) (Site l) ℂ) :
    ((2 * Complex.I)⁻¹ • (G - Gᴴ)).IsHermitian := by
  unfold Matrix.IsHermitian
  have h : star ((2 * Complex.I)⁻¹ : ℂ) = -(2 * Complex.I)⁻¹ := by
    rw [star_inv₀, star_mul', Complex.star_def, Complex.conj_I, map_ofNat, mul_neg, inv_neg]
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, h, neg_smul,
    ← smul_neg, neg_sub]

/-- `ξ*(Im G)ξ = Im ξ*Gξ`. -/
private theorem metric_imPart_form (G : Matrix (Site l) (Site l) ℂ) (ξ : Site l → ℂ) :
    star ξ ⬝ᵥ (((2 * Complex.I)⁻¹ • (G - Gᴴ)) *ᵥ ξ) = ((star ξ ⬝ᵥ (G *ᵥ ξ)).im : ℂ) := by
  have h : star ξ ⬝ᵥ (Gᴴ *ᵥ ξ) = star (star ξ ⬝ᵥ (G *ᵥ ξ)) := by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  rw [smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, h, Complex.star_def,
    Complex.sub_conj, smul_eq_mul]
  push_cast
  field_simp

/-- `f*(D*(Im G)D + κ)f = B_s(f)`. -/
private theorem metric_form (d : RespData l) (κ : ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ)
    (f : Fin n → ℂ) : star f ⬝ᵥ (mapGram d κ D *ᵥ f) = (mapForm d κ D f : ℂ) := by
  have h1 : star f ⬝ᵥ f = ((∑ i, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' (f i)
  have h2 : star f ⬝ᵥ ((Dᴴ * ((2 * Complex.I)⁻¹ • (d.G - d.Gᴴ)) * D) *ᵥ f) =
      (((star (D *ᵥ f) ⬝ᵥ (d.G *ᵥ (D *ᵥ f))).im : ℝ) : ℂ) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, metric_imPart_form]
  unfold mapGram mapForm
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, h1, h2, smul_eq_mul]
  push_cast
  ring

/-- The real part of `metric_form`. -/
private theorem metric_re (d : RespData l) (κ : ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ)
    (f : Fin n → ℂ) : (star f ⬝ᵥ (mapGram d κ D *ᵥ f)).re = mapForm d κ D f := by
  rw [metric_form, Complex.ofReal_re]

/-- The Gram matrix is Hermitian. -/
private theorem metric_gram_herm (d : RespData l) (κ : ℝ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) : (mapGram d κ D).IsHermitian := by
  unfold mapGram
  refine (isHermitian_conjTranspose_mul_mul D (metric_imPart_herm d.G)).add ?_
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

/-- `|f|² > 0` for `f ≠ 0`. -/
private theorem metric_sum_pos {n : ℕ} {f : Fin n → ℂ} (hf : f ≠ 0) : 0 < ∑ i, ‖f i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

/-- `κ|f|² ≤ B(f)` if `Im G ≥ 0`. -/
private theorem metric_ge (d : RespData l)
    (hR : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im) (κ : ℝ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) (f : Fin n → ℂ) : κ * ∑ i, ‖f i‖ ^ 2 ≤ mapForm d κ D f := by
  unfold mapForm
  linarith [hR (D *ᵥ f)]

/-! ### Forms of Hermitian matrices -/

/-- The form of a Hermitian matrix along `x + ty`, `t` real. -/
private theorem metric_line {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x y : ι → ℂ) (t : ℝ) :
    (star (x + (t : ℂ) • y) ⬝ᵥ (A *ᵥ (x + (t : ℂ) • y))).re =
      (star x ⬝ᵥ (A *ᵥ x)).re + 2 * t * (star x ⬝ᵥ (A *ᵥ y)).re +
        t ^ 2 * (star y ⬝ᵥ (A *ᵥ y)).re := by
  have h : star y ⬝ᵥ (A *ᵥ x) = star (star x ⬝ᵥ (A *ᵥ y)) := by
    rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hA.eq]
  rw [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_add, mulVec_smul,
    add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, h]
  simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.star_def,
    Complex.conj_re]
  ring

/-- The form of a matrix is homogeneous of degree two. -/
private theorem metric_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (x : ι → ℂ) :
    (star (c • x) ⬝ᵥ (A *ᵥ (c • x))).re = ‖c‖ ^ 2 * (star x ⬝ᵥ (A *ᵥ x)).re := by
  rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- The form of a matrix is continuous. -/
private theorem metric_cont {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    Continuous fun x : ι → ℂ => (star x ⬝ᵥ (A *ᵥ x)).re := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  fun_prop

/-- A Hermitian form of size at most `1/200` at the points of a net of radius `1/100` of the unit
sphere of a definite form is at most `13/2500` times that form. -/
private theorem metric_net {n N : ℕ} {M A : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (hA : A.IsHermitian) {κ : ℝ} (hκ : 0 < κ)
    (hκM : ∀ x, κ * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) (pt : Fin N → Fin n → ℂ)
    (h1 : ∀ i, (star (pt i) ⬝ᵥ (M *ᵥ pt i)).re = 1)
    (h2 : ∀ f, (star f ⬝ᵥ (M *ᵥ f)).re = 1 →
      ∃ i, (star (f - pt i) ⬝ᵥ (M *ᵥ (f - pt i))).re ≤ (1 / 100) ^ 2)
    (h3 : ∀ i, |(star (pt i) ⬝ᵥ (A *ᵥ pt i)).re| ≤ 1 / 200) (x : Fin n → ℂ) :
    |(star x ⬝ᵥ (A *ᵥ x)).re| ≤ 13 / 2500 * (star x ⬝ᵥ (M *ᵥ x)).re := by
  have hB0 : ∀ y, 0 ≤ (star y ⬝ᵥ (M *ᵥ y)).re := fun y =>
    (mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hκM y)
  have hpos : ∀ y, y ≠ 0 → 0 < (star y ⬝ᵥ (M *ᵥ y)).re := fun y hy =>
    lt_of_lt_of_le (mul_pos hκ (metric_sum_pos hy)) (hκM y)
  have hunit : ∀ y, y ≠ 0 → ∃ c : ℂ, ‖c‖ ^ 2 = ((star y ⬝ᵥ (M *ᵥ y)).re)⁻¹ ∧
      (star (c • y) ⬝ᵥ (M *ᵥ (c • y))).re = 1 := by
    intro y hy
    have hc : ‖(((Real.sqrt (star y ⬝ᵥ (M *ᵥ y)).re)⁻¹ : ℝ) : ℂ)‖ ^ 2 =
        ((star y ⬝ᵥ (M *ᵥ y)).re)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (hB0 y)]
    refine ⟨_, hc, ?_⟩
    rw [metric_smul, hc, inv_mul_cancel₀ (hpos y hy).ne']
  have hS : IsCompact {y : Fin n → ℂ | (star y ⬝ᵥ (M *ᵥ y)).re = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (metric_cont M) continuous_const) ?_
    refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt κ⁻¹, fun y hy =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_⟩
    refine Real.le_sqrt_of_sq_le ?_
    have h := (hκM y).trans_eq hy
    have hi : ‖y i‖ ^ 2 ≤ ∑ j, ‖y j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [inv_eq_one_div, le_div_iff₀ hκ, mul_comm]
    exact (mul_le_mul_of_nonneg_left hi hκ.le).trans h
  rcases Set.eq_empty_or_nonempty {y : Fin n → ℂ | (star y ⬝ᵥ (M *ᵥ y)).re = 1} with hS0 | hSne
  · have hx : x = 0 := by
      by_contra h
      obtain ⟨c, -, hc⟩ := hunit x h
      exact Set.eq_empty_iff_forall_notMem.1 hS0 (c • x) hc
    subst hx
    simp
  obtain ⟨x0, hx0, hmax⟩ := hS.exists_isMaxOn hSne (metric_cont A).abs.continuousOn
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = |(star x0 ⬝ᵥ (A *ᵥ x0)).re| := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := hμ ▸ abs_nonneg _
  have hall : ∀ y, |(star y ⬝ᵥ (A *ᵥ y)).re| ≤ μ * (star y ⬝ᵥ (M *ᵥ y)).re := by
    intro y
    by_cases hy : y = 0
    · subst hy
      simp
    obtain ⟨c, hc2, hc⟩ := hunit y hy
    have h := isMaxOn_iff.1 hmax (c • y) hc
    rw [metric_smul, abs_mul, abs_of_nonneg (sq_nonneg _), hc2, ← hμ] at h
    rwa [inv_mul_le_iff₀ (hpos y hy), mul_comm] at h
  obtain ⟨i, hi⟩ := h2 x0 hx0
  obtain ⟨e, he⟩ : ∃ e, e = x0 - pt i := ⟨_, rfl⟩
  have hBe : μ * (star e ⬝ᵥ (M *ᵥ e)).re ≤ μ * (1 / 100) ^ 2 :=
    mul_le_mul_of_nonneg_left (he ▸ hi) hμ0
  have hcross : |(star (pt i) ⬝ᵥ (A *ᵥ e)).re| ≤ μ / 100 := by
    have hp := hall (pt i + ((100 : ℝ) : ℂ) • e)
    have hm := hall (pt i + ((-100 : ℝ) : ℂ) • e)
    rw [metric_line hA, metric_line hM, h1 i] at hp hm
    rw [abs_le] at hp hm ⊢
    constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
  have hμle : μ ≤ 13 / 2500 := by
    have hsum := metric_line hA (pt i) e 1
    have hx0e : pt i + e = x0 := by rw [he, add_sub_cancel]
    rw [Complex.ofReal_one, one_smul, hx0e] at hsum
    have h4 : μ ≤ 1 / 200 + 2 * (μ / 100) + μ * (1 / 100) ^ 2 := by
      have hee := (hall e).trans hBe
      have h5 := abs_le.1 (h3 i)
      have h6 := abs_le.1 hcross
      have h7 := abs_le.1 hee
      refine hμ.le.trans ?_
      rw [hsum, abs_le]
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]
    linarith
  exact (hall x).trans (mul_le_mul_of_nonneg_right hμle (hB0 x))

/-- `w⁴ ≤ FB²` gives `w ≤ F^{1/4}√B`. -/
private theorem metric_fourth {w F B : ℝ} (hw : 0 ≤ w) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (h : w ^ 4 ≤ F * B ^ 2) : w ≤ F ^ (1 / 4 : ℝ) * Real.sqrt B := by
  have e1 : (F ^ (1 / 4 : ℝ)) ^ 4 = F := by
    rw [one_div]
    exact_mod_cast Real.rpow_inv_natCast_pow hF (by norm_num : (4 : ℕ) ≠ 0)
  have e2 : Real.sqrt B ^ 4 = B ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hB]
  refine (pow_le_pow_iff_left₀ hw (mul_nonneg (Real.rpow_nonneg hF _) (Real.sqrt_nonneg _))
    (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  rwa [mul_pow, e1, e2]

/-! ### The metric -/

/-- `B_s` is the quadratic form of its Gram matrix, and the Gram matrix is positive definite, also
for dependent columns, §16.3 [sub:sources-3]. -/
theorem mapGram_posDef (d : RespData l) {κ : ℝ} (hκ : 0 < κ)
    (hR : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) :
    (mapGram d κ D).PosDef ∧ ∀ f, mapForm d κ D f = (star f ⬝ᵥ (mapGram d κ D *ᵥ f)).re := by
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos (metric_gram_herm d κ D) fun f hf => ?_,
    fun f => (metric_re d κ D f).symm⟩
  rw [metric_form, Complex.zero_lt_real]
  exact lt_of_lt_of_le (mul_pos hκ (metric_sum_pos hf)) (metric_ge d hR κ D f)

/-- The metric on one unit of time, §16.3 [sub:sources-3]: if `(Df)*(Im G)Df` moves by at most
`1/200` at the points of a net of radius `1/100` and `κ` falls by the factor `e^{−t/100}`, `t ≤ 1`,
then `B_s` is between `.98` and `1.02` times the frozen form on the whole space. -/
theorem mapForm_compare (dr ds : RespData l) {κ t ϱ : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t ∧ t ≤ 1)
    (hϱ : 0 ≤ ϱ ∧ ϱ ≤ 1 / 100) (hR : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (dr.G *ᵥ ξ)).im) {n N : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) (pt : Fin N → Fin n → ℂ)
    (hnet : IsCoeffNet (mapForm dr κ D) ϱ pt)
    (hosc : ∀ i, |mapForm ds 0 D (pt i) - mapForm dr 0 D (pt i)| ≤ 1 / 200) (f : Fin n → ℂ) :
    49 / 50 * mapForm dr κ D f ≤ mapForm ds (κ * Real.exp (-t / 100)) D f ∧
      mapForm ds (κ * Real.exp (-t / 100)) D f ≤ 51 / 50 * mapForm dr κ D f := by
  have hΔ : |mapForm ds 0 D f - mapForm dr 0 D f| ≤ 13 / 2500 * mapForm dr κ D f := by
    have eA : ∀ y, (star y ⬝ᵥ ((mapGram ds 0 D - mapGram dr 0 D) *ᵥ y)).re =
        mapForm ds 0 D y - mapForm dr 0 D y := fun y => by
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, metric_re, metric_re]
    have h := metric_net (metric_gram_herm dr κ D)
      ((metric_gram_herm ds 0 D).sub (metric_gram_herm dr 0 D)) hκ
      (fun y => by rw [metric_re]; exact metric_ge dr hR κ D y) pt
      (fun i => by rw [metric_re]; exact hnet.1 i)
      (fun y hy => by
        rw [metric_re] at hy
        obtain ⟨i, hi⟩ := hnet.2 y hy
        exact ⟨i, by rw [metric_re]; exact hi.trans (pow_le_pow_left₀ hϱ.1 hϱ.2 2)⟩)
      (fun i => by rw [eA]; exact hosc i) f
    rwa [eA, metric_re] at h
  have h1 := abs_le.1 hΔ
  have h2 := hR (D *ᵥ f)
  have h3 : 0 ≤ κ * ∑ i, ‖f i‖ ^ 2 :=
    mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have e1 : Real.exp (-t / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
  have e2 : 99 / 100 ≤ Real.exp (-t / 100) := by
    linarith [Real.add_one_le_exp (-t / 100), ht.2]
  have h4 := mul_le_mul_of_nonneg_right e1 h3
  have h5 := mul_le_mul_of_nonneg_right e2 h3
  unfold mapForm at h1 ⊢
  simp only [zero_mul, add_zero] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- The tests on the whole coefficient space with `N₀ ≤ B` give (16.1) [eq:F58]. -/
theorem outBounds_of_tests {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {κ : ℝ} (hκ : 0 ≤ κ)
    {φ : Site l → ℝ} {m n : ℕ} {HN HF HA : ℕ → ℝ} (hN : ∀ j, 1 ≤ HN j) (hF : ∀ j, 0 ≤ HF j)
    (hA : ∀ j, 0 ≤ HA j) {D : Matrix (Site l) (Fin n) ℂ}
    (h : MapTests (stateData' H0 E γ (Z, s)) κ φ m HN HF HA D) :
    OutBounds (stateData' H0 E γ (Z, s)) φ m
      (fun j => Real.sqrt (HN j) + HF j ^ (1 / 4 : ℝ) + 2 * HA j) D
      (mapForm (stateData' H0 E γ (Z, s)) κ D) := by
  obtain ⟨-, -, hm, hβ, hroot, -⟩ := commOps_root hH hγ hp
  obtain ⟨d, hd⟩ : ∃ d, d = stateData' H0 E γ (Z, s) := ⟨_, rfl⟩
  rw [← hd] at h hm hβ hroot ⊢
  have hc : ∀ a, 0 ≤ d.mass a := fun a => mul_nonneg (div_pos hβ hm).le (sq_nonneg _)
  -- Ward's identity: `N₀ = Im ξ*Gξ ≥ 0`
  have hW : ∀ (rev : Bool) (ξ : Site l → ℂ),
      outN d φ 0 rev ξ = (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im ∧ 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im := by
    intro rev ξ
    have hw := srcR_ward hH hγ hp (lipW d φ) φ rev (((Real.sqrt d.m)⁻¹ : ℂ) • ξ) 0 le_rfl
    have hdic := srcOut_dictionary d hm φ 0 rev ξ ξ
    rw [← hd, hdic.1, hdic.2.2] at hw
    exact ⟨hw.1, hw.2.1⟩
  have hsum : ∀ g : Fin n → ℂ, 0 ≤ κ * ∑ i, ‖g i‖ ^ 2 := fun g =>
    mul_nonneg hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB : ∀ g, 0 ≤ mapForm d κ D g := fun g => by
    unfold mapForm
    exact add_nonneg (hW false (D *ᵥ g)).2 (hsum g)
  intro rev f
  refine ⟨fun j hj => ?_, fun j hj hj' g => ?_⟩
  · have hN' : outN d φ j rev (D *ᵥ f) ≤ HN j * mapForm d κ D f := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · rw [(hW rev (D *ᵥ f)).1]
        refine le_trans ?_ (le_mul_of_one_le_left (hB f) (hN 0))
        unfold mapForm
        linarith [hsum f]
      · exact (h rev f j hj).1 h0
    have h2 : Real.sqrt (l2sq (srcOut d φ j rev (D *ᵥ f))) ≤
        Real.sqrt (HN j) * Real.sqrt (mapForm d κ D f) := by
      rw [← Real.sqrt_mul (zero_le_one.trans (hN j))]
      exact Real.sqrt_le_sqrt hN'
    have h4 : wNorm 4 d.mass (srcOut d φ j rev (D *ᵥ f)) ≤
        HF j ^ (1 / 4 : ℝ) * Real.sqrt (mapForm d κ D f) :=
      metric_fourth (Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _)
        (hF j) (hB f) (h rev f j hj).2.1
    refine (add_le_add h2 h4).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith [hA j]))
      (Real.sqrt_nonneg _)
  · have hre := (h rev f j hj').2.2 hj g false
    have him := (h rev f j hj').2.2 hj g true
    simp only [partC, Bool.false_eq_true, ite_false, ite_true] at hre him
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hre him).trans ?_)
    have hC : 2 * HA j ≤ Real.sqrt (HN j) + HF j ^ (1 / 4 : ℝ) + 2 * HA j :=
      le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hF j) _))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    ring

end AndersonEdge
