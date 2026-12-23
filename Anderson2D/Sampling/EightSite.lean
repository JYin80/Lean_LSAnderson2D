module

public import Anderson2D.Sampling.TwoPhase
public import Anderson2D.Sampling.MultiAffine
public import Anderson2D.Scatter.Matrix
public import Anderson2D.MainDefs

/-!
# Eight sites around a bond, §39.3.2

The torus matrix `Ĥ = Adj + diag(v)`, the eight sites of a bond and its six other neighbours,
and the inverse-moment bound (39.12) of the current across the bond by the response on those sites.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-- The real matrix `Ĥ = Adj + diag(v)` on the torus. -/
def torusHam (L : ℕ) [NeZero L] (v : Site L → ℝ) : Matrix (Site L) (Site L) ℝ :=
  (hopping L).map Complex.re + Matrix.diagonal v

/-- The endpoints of a bond and their six other neighbours. -/
def bondNbhd (N : ℕ) [NeZero N] (x y : Site N) : Finset (Site N) :=
  {x, y, x + (1, 0), x - (1, 0), x + (0, 1), x - (0, 1), y + (1, 0), y - (1, 0), y + (0, 1),
    y - (0, 1)}

/-! ### Complex matrices with a real symmetric part -/

section Generic

variable {ι : Type*} [Fintype ι]

/-- The matrix `H + diag(c)` with `H` real. -/
def eightSite_dmat [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℂ) : Matrix ι ι ℂ :=
  H.map (fun t => (t : ℂ)) + Matrix.diagonal c

omit [Fintype ι] in
private theorem eight_herm {H : Matrix ι ι ℝ} (hH : Hᵀ = H) :
    (H.map (fun t => (t : ℂ))).IsHermitian := by
  ext i j
  have h := congrFun (congrFun hH j) i
  simp only [Matrix.transpose_apply] at h
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, h]

/-- The Ward identity: `Im ⟨g, (H + diag c) g⟩ = Σ_k Im(c_k) |g_k|²` for real symmetric `H`. -/
private theorem eight_ward [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : Hᵀ = H) (c g : ι → ℂ) :
    (star g ⬝ᵥ (eightSite_dmat H c *ᵥ g)).im = ∑ k, (c k).im * ‖g k‖ ^ 2 := by
  have h1 : (star g ⬝ᵥ (H.map (fun t => (t : ℂ)) *ᵥ g)).im = 0 :=
    Complex.conj_eq_iff_im.mp ((eight_herm hH).star_dotProduct_mulVec_comm g g)
  rw [eightSite_dmat, Matrix.add_mulVec, dotProduct_add, Complex.add_im, h1, zero_add]
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.star_def]
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private theorem eight_det_ne [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : Hᵀ = H) {c : ι → ℂ}
    (hc : ∀ k, (c k).im < 0) : (eightSite_dmat H c).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv
  have h := eight_ward hH c v
  rw [hAv, dotProduct_zero, Complex.zero_im] at h
  have hterm : ∀ k ∈ (Finset.univ : Finset ι), (c k).im * ‖v k‖ ^ 2 ≤ 0 :=
    fun k _ => mul_nonpos_of_nonpos_of_nonneg (hc k).le (sq_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp h.symm
  funext k
  have hk := h0 k (Finset.mem_univ _)
  rcases mul_eq_zero.mp hk with h' | h'
  · exact absurd h' (hc k).ne
  · simpa using h'

private theorem eight_vecSq_nonneg (v : ι → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem eight_cs_sum (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Cauchy–Schwarz: `|⟨a, b⟩|² ≤ ‖a‖² ‖b‖²`. -/
private theorem eight_cs (a b : ι → ℂ) : ‖star a ⬝ᵥ b‖ ^ 2 ≤ vecSq a * vecSq b := by
  have h := eight_cs_sum (star a) b
  simp only [Pi.star_apply, norm_star] at h
  exact h

private theorem eight_cs_dot (a b : ι → ℂ) : ‖a ⬝ᵥ b‖ ^ 2 ≤ vecSq a * vecSq b :=
  eight_cs_sum a b

private theorem eight_ward_sq {δ : ℝ} (hδ : 0 < δ) {g r : ι → ℂ}
    (h : δ * vecSq g ≤ ‖star g ⬝ᵥ r‖) : δ ^ 2 * vecSq g ≤ vecSq r := by
  have hcs := eight_cs g r
  have hg := eight_vecSq_nonneg g
  have hr := eight_vecSq_nonneg r
  have h2 : (δ * vecSq g) ^ 2 ≤ vecSq g * vecSq r :=
    (pow_le_pow_left₀ (by positivity) h 2).trans hcs
  rcases hg.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hr
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith

/-- `‖A v‖² ≤ (Σ_{ij} |A_ij|²) ‖v‖²`. -/
private theorem eight_mulVec_le {κ : Type*} [Fintype κ] (A : Matrix κ ι ℂ) (v : ι → ℂ) :
    vecSq (A *ᵥ v) ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * vecSq v := by
  unfold vecSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => eight_cs_sum (fun j => A i j) v

/-- The Leibniz bound `|det A| ≤ n! Π_r κ_r` when the entries of row `r` are at most `κ_r`. -/
private theorem eight_det_le [DecidableEq ι] (A : Matrix ι ι ℂ) (κ : ι → ℝ)
    (hA : ∀ r c, ‖A r c‖ ≤ κ r) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * ∏ r, κ r := by
  have hκ : ∀ r, 0 ≤ κ r := fun r => (norm_nonneg _).trans (hA r r)
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm ι,
      ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∏ r, κ r := by
    intro σ
    have hs : ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ = ‖∏ i, A (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, Complex.norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ i, κ (σ i) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hA _ _
      _ = ∏ r, κ r := Equiv.prod_comp σ κ
  calc ∑ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖
      ≤ ∑ _σ : Equiv.Perm ι, ∏ r, κ r := Finset.sum_le_sum fun σ _ => hterm σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem eight_inv_mulVec [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.det ≠ 0) (v : ι → ℂ) :
    A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]

private theorem eight_mulVec_inv [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.det ≠ 0) (v : ι → ℂ) :
    A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]

/-- `det A • v = adj A (A v)`. -/
private theorem eight_adj_mulVec [DecidableEq ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    A.det • v = A.adjugate *ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem eight_dot_self (y : ι → ℂ) : star y ⬝ᵥ y = ((vecSq y : ℝ) : ℂ) := by
  simp only [dotProduct, vecSq, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
    Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' (y i)

/-- From `c ‖y‖² ≤ |⟨q, y⟩|` with `c > 0`: `c² ‖y‖² ≤ ‖q‖²`. -/
private theorem eight_sq_of_dot {c : ℝ} (hc : 0 < c) {q y : ι → ℂ}
    (h : c * vecSq y ≤ ‖star q ⬝ᵥ y‖) : c ^ 2 * vecSq y ≤ vecSq q := by
  have hcs := eight_cs q y
  have hy := eight_vecSq_nonneg y
  have hq := eight_vecSq_nonneg q
  have h2 : (c * vecSq y) ^ 2 ≤ vecSq q * vecSq y :=
    (pow_le_pow_left₀ (by positivity) h 2).trans hcs
  rcases hy.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hq
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith

private theorem eight_norm_add_sq (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := norm_add_le x y
  nlinarith [norm_nonneg (x + y), sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]

private theorem eight_vecSq_add (u v : ι → ℂ) : vecSq (u + v) ≤ 2 * vecSq u + 2 * vecSq v := by
  unfold vecSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => eight_norm_add_sq (u i) (v i)

end Generic

/-- Entries of the inverse of a continuous family of matrices are Borel. -/
private theorem eight_meas_inv {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {n : Type*} [Fintype n] [DecidableEq n] {A : α → Matrix n n ℂ}
    (hA : Continuous A) (i j : n) : Measurable fun t => (A t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hA.matrix_det.measurable.inv).mul (hA.matrix_adjugate.matrix_elem i j).measurable

/-! ### The hopping matrix -/

section Hop

variable {N : ℕ} [NeZero N]

private theorem eight_hop_re (j k : Site N) :
    (hopping N j k).re = (if k = j + (1, 0) then 1 else 0) + (if k = j - (1, 0) then 1 else 0) +
      (if k = j + (0, 1) then 1 else 0) + (if k = j - (0, 1) then 1 else 0) := by
  simp only [hopping, Matrix.of_apply, Complex.add_re]
  split_ifs <;> simp

private theorem eight_hop_nonneg (j k : Site N) : 0 ≤ (hopping N j k).re := by
  rw [eight_hop_re]; split_ifs <;> norm_num

private theorem eight_hop_le (j k : Site N) : (hopping N j k).re ≤ 4 := by
  rw [eight_hop_re]; split_ifs <;> norm_num

private theorem eight_hop_symm (j k : Site N) : (hopping N j k).re = (hopping N k j).re := by
  have h₁ : ∀ e : Site N, (k = j + e) ↔ (j = k - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (k = j - e) ↔ (j = k + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  rw [eight_hop_re, eight_hop_re]
  simp only [h₁, h₂]
  ring

/-- `Σ_k Adj_{jk} g_k = g_{j+e₁} + g_{j-e₁} + g_{j+e₂} + g_{j-e₂}`. -/
private theorem eight_hop_sum (j : Site N) (g : Site N → ℂ) :
    ∑ k, ((hopping N j k).re : ℂ) * g k =
      g (j + (1, 0)) + g (j - (1, 0)) + g (j + (0, 1)) + g (j - (0, 1)) := by
  simp only [eight_hop_re, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem eight_torusHam_symm (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam N v := by
  ext j k
  simp only [torusHam, Matrix.transpose_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.diagonal_apply, eight_hop_symm k j]
  by_cases h : j = k
  · subst h; rfl
  · simp [h, Ne.symm h]

end Hop

/-! ### The Cayley map from Cauchy potentials to uniform phases -/

/-- `e^{i(π − 2 arctan X)} = (X + i)/(X − i)`. -/
private theorem eight_cayley (X : ℝ) :
    Complex.exp (((Real.pi - 2 * Real.arctan X : ℝ) : ℂ) * Complex.I) =
      ((X : ℂ) + Complex.I) / ((X : ℂ) - Complex.I) := by
  have hne : (X : ℂ) - Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [eq_div_iff hne, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set t := Real.arctan X with ht
  have hc : 0 < Real.cos t := Real.cos_arctan_pos X
  have hX : X = Real.sin t / Real.cos t := by
    rw [← Real.tan_eq_sin_div_cos, ht, Real.tan_arctan]
  have hcos : Real.cos (Real.pi - 2 * t) = 1 - 2 * Real.cos t ^ 2 := by
    rw [Real.cos_pi_sub, Real.cos_two_mul]; ring
  have hsin : Real.sin (Real.pi - 2 * t) = 2 * Real.sin t * Real.cos t := by
    rw [Real.sin_pi_sub, Real.sin_two_mul]
  have hpy := Real.sin_sq_add_cos_sq t
  have hXc : X * Real.cos t = Real.sin t := by rw [hX]; field_simp
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.add_im]
    rw [hcos, hsin]
    linear_combination (-2 * Real.cos t) * hXc
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.add_im]
    rw [hcos, hsin]
    linear_combination 2 * hpy + 2 * Real.sin t * hXc

private theorem eight_phaseDiag_mulVec (X : Fin 2 → ℝ) (r : Fin 2 → ℂ) :
    phaseDiag (Real.pi - 2 * Real.arctan (X 0)) (Real.pi - 2 * Real.arctan (X 1)) *ᵥ r =
      fun i => ((X i : ℂ) + Complex.I) / ((X i : ℂ) - Complex.I) * r i := by
  funext i
  simp only [phaseDiag, Matrix.mulVec_diagonal]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [eight_cayley]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [eight_cayley]

/-- `v = (I + F diag(X + i))⁻¹ u` equals `(I - 𝒰)(I - S𝒰)⁻¹ u` with `S = I + 2iF` and
`𝒰 = diag((X_j + i)/(X_j - i))`, §39.3.2. -/
private theorem eight_twoPhaseV {S F : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S = 1 + (2 * Complex.I) • F) (X : Fin 2 → ℝ)
    (hU : IsUnit (1 - S * phaseDiag (Real.pi - 2 * Real.arctan (X 0))
      (Real.pi - 2 * Real.arctan (X 1))).det)
    {p u : Fin 2 → ℂ} (hp : p + F *ᵥ (fun i => ((X i : ℂ) + Complex.I) * p i) = u) :
    twoPhaseV S u (Real.pi - 2 * Real.arctan (X 0)) (Real.pi - 2 * Real.arctan (X 1)) = p := by
  set U := phaseDiag (Real.pi - 2 * Real.arctan (X 0)) (Real.pi - 2 * Real.arctan (X 1))
    with hUdef
  have hne : ∀ i, (X i : ℂ) - Complex.I ≠ 0 := fun i h => by
    have := congrArg Complex.im h; simp at this
  have hI : (-2 * Complex.I) ≠ 0 := by simp
  set q : Fin 2 → ℂ := fun i => ((X i : ℂ) + Complex.I) * p i with hq
  set r : Fin 2 → ℂ := fun i => ((X i : ℂ) - Complex.I) / (-2 * Complex.I) * p i with hr
  have hUr : U *ᵥ r = (-2 * Complex.I)⁻¹ • q := by
    rw [hUdef, eight_phaseDiag_mulVec]
    funext i
    simp only [hr, hq, Pi.smul_apply, smul_eq_mul]
    field_simp [hne i]
  have hrU : r - U *ᵥ r = p := by
    rw [hUr]; funext i
    simp only [hr, hq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have h2 : (2 * Complex.I) • ((-2 * Complex.I)⁻¹ • (F *ᵥ q)) = -(F *ᵥ q) := by
    rw [smul_smul, show (2 * Complex.I) * (-2 * Complex.I)⁻¹ = -1 by field_simp, neg_one_smul]
  have hmain : (1 - S * U) *ᵥ r = u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hS, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, hUr, Matrix.mulVec_smul, h2, ← hp, ← hrU, hUr]
    abel
  have hinv : (1 - S * U)⁻¹ *ᵥ u = r := by
    rw [← hmain, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
  unfold twoPhaseV
  rw [← hUdef, hinv, Matrix.sub_mulVec, Matrix.one_mulVec, hrU]

private theorem eight_unit {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (θ φ : ℝ) :
    IsUnit (1 - S * phaseDiag θ φ).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at h1
  have hD : vecSq (phaseDiag θ φ *ᵥ v) = vecSq v := by
    unfold vecSq phaseDiag
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul]
    fin_cases i <;> simp [Complex.norm_exp_ofReal_mul_I]
  have h2 := hS (phaseDiag θ φ *ᵥ v)
  rw [← h1, hD, sub_self] at h2
  have h3 : vecSq v = 0 := le_antisymm (by nlinarith [eight_vecSq_nonneg v]) (eight_vecSq_nonneg v)
  apply hv
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).mp h3 i
    (Finset.mem_univ _)
  simpa using this

/-- The density of `N(0, M⁻¹)` is at most `2√M/(1 + x²)` for `M ≥ 1`. -/
private theorem eight_pdf_le {M : ℝ} (hM : 1 ≤ M) (x : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal M⁻¹) x ≤ Real.sqrt M * (2 / (1 + x ^ 2)) := by
  have hM0 : 0 < M := by linarith
  have hv : ((Real.toNNReal M⁻¹ : ℝ≥0) : ℝ) = M⁻¹ := Real.coe_toNNReal _ (by positivity)
  have h1 : gaussianPDFReal 0 (Real.toNNReal M⁻¹) x ≤ Real.sqrt M * Real.exp (-x ^ 2 / 2) := by
    rw [gaussianPDFReal, hv, sub_zero]
    apply mul_le_mul _ _ (Real.exp_pos _).le (Real.sqrt_nonneg _)
    · have h1 : Real.sqrt M⁻¹ ≤ Real.sqrt (2 * Real.pi * M⁻¹) := by
        apply Real.sqrt_le_sqrt
        have := Real.two_le_pi
        have : 0 < M⁻¹ := by positivity
        nlinarith
      have h2 : 0 < Real.sqrt M⁻¹ := Real.sqrt_pos.2 (by positivity)
      calc (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ ≤ (Real.sqrt M⁻¹)⁻¹ := inv_anti₀ h2 h1
        _ = Real.sqrt M := by rw [Real.sqrt_inv, inv_inv]
    · apply Real.exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      apply div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
      have : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
      linarith
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have he := Real.add_one_le_exp (x ^ 2 / 2)
  have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, le_div_iff₀ (by positivity),
    inv_mul_eq_div, div_le_iff₀ hpos]
  nlinarith [sq_nonneg x]

private theorem eight_arc_image :
    (fun X : ℝ => Real.pi - 2 * Real.arctan X) '' Set.univ = Set.Ioo 0 (2 * Real.pi) := by
  ext θ
  simp only [Set.image_univ, Set.mem_range, Set.mem_Ioo]
  constructor
  · rintro ⟨X, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan X
    have h2 := Real.arctan_lt_pi_div_two X
    constructor <;> linarith
  · rintro ⟨h0, h2⟩
    refine ⟨Real.tan ((Real.pi - θ) / 2), ?_⟩
    rw [Real.arctan_tan (by linarith) (by linarith)]
    ring

/-- `N(0, M⁻¹) ≤ 2√M` times the standard Cauchy law, and the map `X ↦ π − 2 arctan X` sends
the standard Cauchy law to the uniform law on `(0, 2π)`. -/
private theorem eight_gauss_arc {M : ℝ} (hM : 1 ≤ M) (k : ℝ → ℝ≥0∞) (hk : Measurable k) :
    ∫⁻ X, k (Real.pi - 2 * Real.arctan X) ∂(gaussianReal 0 (Real.toNNReal M⁻¹)) ≤
      ENNReal.ofReal (Real.sqrt M) * ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), k θ := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    have : 0 < M⁻¹ := by
      have : 0 < M := by linarith
      positivity
    simpa using this
  have hg : Measurable fun X : ℝ => Real.pi - 2 * Real.arctan X :=
    (continuous_const.sub (continuous_const.mul Real.continuous_arctan)).measurable
  have hkg : Measurable fun X : ℝ => k (Real.pi - 2 * Real.arctan X) := hk.comp hg
  rw [gaussianReal_of_var_ne_zero 0 hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 _) hkg]
  have hcv : ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), k θ =
      ∫⁻ X, ENNReal.ofReal (2 / (1 + X ^ 2)) * k (Real.pi - 2 * Real.arctan X) := by
    rw [← eight_arc_image, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (f' := fun X => 0 - 2 * (1 / (1 + X ^ 2)))]
    · rw [Measure.restrict_univ]
      refine lintegral_congr fun X => ?_
      congr 2
      rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      ring
    · intro X _
      exact ((hasDerivAt_const X Real.pi).sub
        ((Real.hasDerivAt_arctan X).const_mul 2)).hasDerivWithinAt
    · intro X _ Y _ h
      exact Real.arctan_injective (by simp only at h; linarith)
  rw [hcv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  gcongr
  exact eight_pdf_le hM X

private theorem eight_gauss_arc2 {M : ℝ} (hM : 1 ≤ M) (k : ℝ × ℝ → ℝ≥0∞) (hk : Measurable k) :
    ∫⁻ X, k (Real.pi - 2 * Real.arctan X.1, Real.pi - 2 * Real.arctan X.2)
        ∂((gaussianReal 0 (Real.toNNReal M⁻¹)).prod (gaussianReal 0 (Real.toNNReal M⁻¹))) ≤
      ENNReal.ofReal M * ∫⁻ θ in Set.Ioo 0 (2 * Real.pi),
        ∫⁻ φ in Set.Ioo 0 (2 * Real.pi), k (θ, φ) := by
  have hg : Measurable fun X : ℝ => Real.pi - 2 * Real.arctan X :=
    (continuous_const.sub (continuous_const.mul Real.continuous_arctan)).measurable
  have hkk : Measurable fun X : ℝ × ℝ =>
      k (Real.pi - 2 * Real.arctan X.1, Real.pi - 2 * Real.arctan X.2) :=
    hk.comp ((hg.comp measurable_fst).prodMk (hg.comp measurable_snd))
  rw [lintegral_prod _ hkk.aemeasurable]
  set L : ℝ → ℝ≥0∞ := fun θ => ∫⁻ φ in Set.Ioo 0 (2 * Real.pi), k (θ, φ) with hLdef
  have hL : Measurable L := hk.lintegral_prod_right'
  have h1 : ∀ X₀ : ℝ, ∫⁻ X₁, k (Real.pi - 2 * Real.arctan X₀, Real.pi - 2 * Real.arctan X₁)
      ∂(gaussianReal 0 (Real.toNNReal M⁻¹)) ≤
        ENNReal.ofReal (Real.sqrt M) * L (Real.pi - 2 * Real.arctan X₀) := fun X₀ =>
    eight_gauss_arc hM (fun φ => k (Real.pi - 2 * Real.arctan X₀, φ))
      (hk.comp measurable_prodMk_left)
  calc ∫⁻ X₀, ∫⁻ X₁, k (Real.pi - 2 * Real.arctan X₀, Real.pi - 2 * Real.arctan X₁)
          ∂(gaussianReal 0 (Real.toNNReal M⁻¹)) ∂(gaussianReal 0 (Real.toNNReal M⁻¹))
      ≤ ∫⁻ X₀, ENNReal.ofReal (Real.sqrt M) * L (Real.pi - 2 * Real.arctan X₀)
          ∂(gaussianReal 0 (Real.toNNReal M⁻¹)) := lintegral_mono h1
    _ = ENNReal.ofReal (Real.sqrt M) * ∫⁻ X₀, L (Real.pi - 2 * Real.arctan X₀)
          ∂(gaussianReal 0 (Real.toNNReal M⁻¹)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.sqrt M) * (ENNReal.ofReal (Real.sqrt M) *
          ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), L θ) := by
        gcongr
        exact eight_gauss_arc hM _ hL
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          Real.mul_self_sqrt (by linarith)]

private theorem eight_tpm_meas (S : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) :
    Measurable fun p : ℝ × ℝ =>
      |(star (twoPhaseV S u p.1 p.2 0) * twoPhaseV S u p.1 p.2 1).im| := by
  have hD : Continuous fun p : ℝ × ℝ => phaseDiag p.1 p.2 := by
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hA : Continuous fun p : ℝ × ℝ => 1 - S * phaseDiag p.1 p.2 :=
    continuous_const.sub (continuous_const.matrix_mul hD)
  have hinv := eight_meas_inv hA
  have hV : ∀ i, Measurable fun p : ℝ × ℝ => twoPhaseV S u p.1 p.2 i := by
    intro i
    have e : (fun p : ℝ × ℝ => twoPhaseV S u p.1 p.2 i) = fun p => ∑ j,
        (1 - phaseDiag p.1 p.2) i j * ∑ k, (1 - S * phaseDiag p.1 p.2)⁻¹ j k * u k := by
      funext p; rfl
    rw [e]
    refine Finset.measurable_sum _ fun j _ => ?_
    refine (((continuous_const.sub hD).matrix_elem i j).measurable).mul ?_
    exact Finset.measurable_sum _ fun k _ => (hinv j k).mul measurable_const
  exact continuous_abs.measurable.comp
    (Complex.measurable_im.comp ((continuous_star.measurable.comp (hV 0)).mul (hV 1)))

private theorem eight_iter_eq {F : ℝ → ℝ → ℝ} (hmeas : Measurable fun p : ℝ × ℝ => F p.1 p.2)
    (hF0 : ∀ θ φ, 0 ≤ F θ φ) {Bd : ℝ}
    (hbd : ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), ∀ φ ∈ Set.Ioo 0 (2 * Real.pi), F θ φ ≤ Bd) :
    ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), ∫⁻ φ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (F θ φ) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, F θ φ) := by
  have hFm : ∀ θ, Measurable (F θ) := fun θ => hmeas.comp measurable_prodMk_left
  have hpi : 0 < Real.pi := Real.pi_pos
  have hBd : 0 ≤ Bd :=
    (hF0 Real.pi Real.pi).trans (hbd _ ⟨hpi, by linarith⟩ _ ⟨hpi, by linarith⟩)
  have hvol : volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Ioo, sub_zero]
  have hLm : Measurable fun θ => ∫⁻ φ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (F θ φ) :=
    hmeas.ennreal_ofReal.lintegral_prod_right'
  have hLfin : ∀ θ ∈ Set.Ioo 0 (2 * Real.pi),
      ∫⁻ φ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (F θ φ) ≤
        ENNReal.ofReal (Bd * (2 * Real.pi)) := by
    intro θ hθ
    calc ∫⁻ φ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (F θ φ)
        ≤ ∫⁻ _φ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal Bd :=
          setLIntegral_mono measurable_const fun φ hφ =>
            ENNReal.ofReal_le_ofReal (hbd θ hθ φ hφ)
      _ = _ := by rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul hBd]
  have hinner : ∀ θ, ∫ φ in (0 : ℝ)..2 * Real.pi, F θ φ =
      (∫⁻ φ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (F θ φ)).toReal := by
    intro θ
    rw [intervalIntegral.integral_of_le (by positivity),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hF0 θ)) (hFm θ).aestronglyMeasurable]
  have htot : ∫⁻ θ in Set.Ioo 0 (2 * Real.pi),
      ∫⁻ φ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (F θ φ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _θ in Set.Ioo 0 (2 * Real.pi),
      ENNReal.ofReal (Bd * (2 * Real.pi))) ?_ (setLIntegral_mono measurable_const hLfin)
    rw [setLIntegral_const, hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have heq : ∫⁻ θ in Set.Ioo 0 (2 * Real.pi),
      ENNReal.ofReal (∫⁻ φ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (F θ φ)).toReal =
      ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), ∫⁻ φ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (F θ φ) :=
    setLIntegral_congr_fun measurableSet_Ioo fun θ hθ =>
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hLfin θ hθ))
  rw [intervalIntegral.integral_congr (g := fun θ =>
      (∫⁻ φ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (F θ φ)).toReal) fun θ _ => hinner θ,
    intervalIntegral.integral_of_le (by positivity),
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      hLm.ennreal_toReal.aestronglyMeasurable, heq, ENNReal.ofReal_toReal htot]

/-- `4π² E_{z,w}|Im(v̄₁v₂)|` as an iterated integral over `(0, 2π)²`. -/
private theorem eight_tpm {S : Matrix (Fin 2) (Fin 2) ℂ} {u : Fin 2 → ℂ} {Bd : ℝ}
    (hbd : ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), ∀ φ ∈ Set.Ioo 0 (2 * Real.pi),
      |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im| ≤ Bd) :
    ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), ∫⁻ φ in Set.Ioo 0 (2 * Real.pi),
        ENNReal.ofReal |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im| =
      ENNReal.ofReal (4 * Real.pi ^ 2 * twoPhaseMean S u) := by
  rw [eight_iter_eq (F := fun θ φ => |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im|)
    (eight_tpm_meas S u) (fun _ _ => abs_nonneg _) hbd, twoPhaseMean, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Polynomials affine in each of six variables -/

private theorem eight_degreeOf_det {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Matrix n n (MvPolynomial (Fin 6) ℂ)) (i : Fin 6) (col : n)
    (hY : ∀ r c, MvPolynomial.degreeOf i (Y r c) ≤ if c = col then 1 else 0) :
    MvPolynomial.degreeOf i Y.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  have hprod : MvPolynomial.degreeOf i (∏ c, Y (σ c) c) ≤ 1 := by
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    calc ∑ c, MvPolynomial.degreeOf i (Y (σ c) c) ≤ ∑ c, if c = col then 1 else 0 :=
          Finset.sum_le_sum fun c _ => hY _ _
      _ = 1 := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hprod
  · rw [h, Units.neg_smul, one_smul,
      show -(∏ c, Y (σ c) c) = MvPolynomial.C (-1) * ∏ c, Y (σ c) c by simp]
    exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans hprod

private theorem eight_support_card (P : MvPolynomial (Fin 6) ℂ)
    (hP : ∀ μ ∈ P.support, ∀ i, μ i ≤ 1) : P.support.card ≤ 64 := by
  classical
  let T : Finset (Fin 6 →₀ ℕ) := Finset.univ.image fun b : Fin 6 → Fin 2 =>
    Finsupp.equivFunOnFinite.symm fun i => ((b i : Fin 2) : ℕ)
  have hsub : P.support ⊆ T := by
    intro μ hμ
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun i => ⟨μ i, by have := hP μ hμ i; omega⟩, ?_⟩
    ext i
    simp
  calc P.support.card ≤ T.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 6 → Fin 2)).card := Finset.card_image_le
    _ = 64 := by simp

/-- A polynomial affine in each variable with `|P(ζ)| ≥ κ` at a point with `|ζ_i| ≤ t`
has a coefficient of modulus at least `κ/(128 t⁶)`. -/
private theorem eight_coeff_lb (P : MvPolynomial (Fin 6) ℂ) (hP : ∀ μ ∈ P.support, ∀ i, μ i ≤ 1)
    {t κ : ℝ} (ht : 1 ≤ t) (hκ : 0 < κ) (ζ : Fin 6 → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ t)
    (hval : κ ≤ ‖MvPolynomial.eval ζ P‖) : ∃ μ, κ / (128 * t ^ 6) ≤ ‖P.coeff μ‖ := by
  by_contra hcon
  push Not at hcon
  have ht0 : 0 < t := by linarith
  have hterm : ∀ μ ∈ P.support, ‖P.coeff μ * ∏ i ∈ μ.support, ζ i ^ μ i‖ ≤ κ / 128 := by
    intro μ hμ
    rw [norm_mul, Complex.norm_prod]
    have hprod : ∏ i ∈ μ.support, ‖ζ i ^ μ i‖ ≤ t ^ 6 := by
      calc ∏ i ∈ μ.support, ‖ζ i ^ μ i‖ ≤ ∏ _i ∈ μ.support, t :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
              rw [norm_pow]
              have h1 := hP μ hμ i
              interval_cases (μ i)
              · simp [ht]
              · simpa using hζ i
        _ = t ^ μ.support.card := Finset.prod_const _
        _ ≤ t ^ 6 := pow_le_pow_right₀ ht (by simpa using Finset.card_le_univ μ.support)
    calc ‖P.coeff μ‖ * ∏ i ∈ μ.support, ‖ζ i ^ μ i‖ ≤ (κ / (128 * t ^ 6)) * t ^ 6 :=
          mul_le_mul (hcon μ).le hprod (by positivity) (by positivity)
      _ = κ / 128 := by field_simp
  rw [MvPolynomial.eval_eq] at hval
  have hle : ‖∑ μ ∈ P.support, P.coeff μ * ∏ i ∈ μ.support, ζ i ^ μ i‖ ≤ κ / 2 := by
    calc _ ≤ ∑ μ ∈ P.support, ‖P.coeff μ * ∏ i ∈ μ.support, ζ i ^ μ i‖ := norm_sum_le _ _
      _ ≤ ∑ _μ ∈ P.support, κ / 128 := Finset.sum_le_sum hterm
      _ = P.support.card * (κ / 128) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 64 * (κ / 128) := by
          gcongr
          exact_mod_cast eight_support_card P hP
      _ = κ / 2 := by ring
  linarith

private theorem eight_gauss_moment {M : ℝ} :
    Integrable (fun x : ℝ => (1 + |x|) ^ 9) (gaussianReal 0 (Real.toNNReal M⁻¹)) := by
  have h0 : MemLp (fun x : ℝ => ‖id x‖) ((9 : ℝ≥0) : ℝ≥0∞)
      (gaussianReal 0 (Real.toNNReal M⁻¹)) := (memLp_id_gaussianReal 9).norm
  have h1 : MemLp (fun x : ℝ => 1 + ‖id x‖) ((9 : ℕ) : ℝ≥0∞)
      (gaussianReal 0 (Real.toNNReal M⁻¹)) := by
    have e : ((9 : ℝ≥0) : ℝ≥0∞) = ((9 : ℕ) : ℝ≥0∞) := by norm_num
    rw [← e]
    exact (memLp_const (1 : ℝ)).add h0
  have h2 := h1.integrable_norm_pow (by norm_num)
  refine h2.congr (ae_of_all _ fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |x|)]

private theorem eight_norm_le_prod (ξ : Fin 6 → ℝ) : 1 + ‖ξ‖ ≤ ∏ i, (1 + |ξ i|) := by
  have hle : ∀ i, 1 + |ξ i| ≤ ∏ j, (1 + |ξ j|) := by
    intro i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have : 1 ≤ ∏ j ∈ Finset.univ.erase i, (1 + |ξ j|) :=
      Finset.one_le_prod₀ fun j _ => by linarith [abs_nonneg (ξ j)]
    nlinarith [abs_nonneg (ξ i)]
  have h0 : 0 ≤ (∏ j, (1 + |ξ j|)) - 1 := by linarith [hle 0, abs_nonneg (ξ 0)]
  have : ‖ξ‖ ≤ (∏ j, (1 + |ξ j|)) - 1 :=
    (pi_norm_le_iff_of_nonneg h0).2 fun i => by
      rw [Real.norm_eq_abs]; linarith [hle i]
  linarith

private theorem eight_eval_meas (P : MvPolynomial (Fin 6) ℂ) :
    Continuous fun ξ : Fin 6 → ℝ => MvPolynomial.eval (fun i => (ξ i : ℂ)) P :=
  (MvPolynomial.continuous_eval P).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

private theorem eight_six_integrable {M H : ℝ} (hH : 0 ≤ H) (P : MvPolynomial (Fin 6) ℂ) :
    Integrable (fun ξ : Fin 6 → ℝ => (1 + ‖ξ‖) ^ 9 *
        min H ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖⁻¹)
      (Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹)) := by
  have hprod : Integrable (fun ξ : Fin 6 → ℝ => ∏ i, (1 + |ξ i|) ^ 9)
      (Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹)) :=
    Integrable.fintype_prod (f := fun _ x => (1 + |x|) ^ 9) fun _ => eight_gauss_moment
  refine (hprod.const_mul H).mono' ?_ (ae_of_all _ fun ξ => ?_)
  · exact (((continuous_const.add continuous_norm).pow 9).measurable.mul
      (measurable_const.min (eight_eval_meas P).measurable.norm.inv)).aestronglyMeasurable
  · have hn : 0 ≤ ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (le_min hH hn))]
    calc (1 + ‖ξ‖) ^ 9 * min H ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖⁻¹
        ≤ (1 + ‖ξ‖) ^ 9 * H := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (∏ i, (1 + |ξ i|)) ^ 9 * H := by
          gcongr
          exact eight_norm_le_prod ξ
      _ = H * ∏ i, (1 + |ξ i|) ^ 9 := by rw [Finset.prod_pow]; ring

/-- The zero set of a polynomial affine in each variable with a coefficient of modulus at least
`c_* > 0` is null for i.i.d. `N(0, M⁻¹)` variables: by (39.11) applied to `P + ε`. -/
private theorem eight_null {M : ℝ} (hM : 1 ≤ M) (P : MvPolynomial (Fin 6) ℂ)
    (hP : ∀ μ ∈ P.support, ∀ i, μ i ≤ 1) {cs : ℝ} (hcs : 0 < cs) (hμ : ∃ μ, cs ≤ ‖P.coeff μ‖) :
    (Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹))
      {ξ | MvPolynomial.eval (fun i => (ξ i : ℂ)) P = 0} = 0 := by
  obtain ⟨C, hC0, hC⟩ := six_gauss_poly cs hcs
  obtain ⟨μ₀, hμ₀⟩ := hμ
  set γ6 := Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹) with hγ6
  set Z := {ξ : Fin 6 → ℝ | MvPolynomial.eval (fun i => (ξ i : ℂ)) P = 0} with hZ
  have hZm : MeasurableSet Z :=
    measurableSet_eq_fun (eight_eval_meas P).measurable measurable_const
  have hc0 : μ₀ = 0 → P.coeff 0 ≠ 0 := by
    rintro rfl h; rw [h, norm_zero] at hμ₀; linarith
  set w : ℂ := if μ₀ = 0 then P.coeff 0 / (‖P.coeff 0‖ : ℂ) else 1 with hw
  have hwn : ‖w‖ = 1 := by
    by_cases h0 : μ₀ = 0
    · rw [hw, ite_eq_left h0, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (hc0 h0))]
    · rw [hw, ite_eq_right h0, norm_one]
  have key : ∀ H : ℝ, 2 ≤ H → H * (γ6 Z).toReal ≤ C * M ^ 3 * (1 + Real.log H) ^ 6 := by
    intro H hH
    have hH0 : 0 < H := by linarith
    set Pε := P + MvPolynomial.C ((H⁻¹ : ℂ) * w) with hPε
    have hPεa : ∀ μ ∈ Pε.support, ∀ i, μ i ≤ 1 := by
      intro μ hμ i
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
      · exact hP μ h i
      · have : μ = 0 := by
          classical
          rw [MvPolynomial.support_C] at h
          split_ifs at h
          · simp at h
          · simpa using h
        simp [this]
    have hcoef : ∃ μ, cs ≤ ‖Pε.coeff μ‖ := by
      refine ⟨μ₀, ?_⟩
      have hadd : Pε.coeff μ₀ = P.coeff μ₀ + (MvPolynomial.C ((H⁻¹ : ℂ) * w)).coeff μ₀ := by
        rw [hPε]; simp
      rw [hadd, MvPolynomial.coeff_C]
      by_cases h0 : μ₀ = 0
      · subst h0
        rw [ite_eq_left rfl, hw, ite_eq_left rfl]
        have hne := norm_ne_zero_iff.2 (hc0 rfl)
        have hpos : 0 < ‖P.coeff 0‖ := norm_pos_iff.2 (hc0 rfl)
        have : P.coeff 0 + (H⁻¹ : ℂ) * (P.coeff 0 / (‖P.coeff 0‖ : ℂ)) =
            P.coeff 0 * (((1 + H⁻¹ / ‖P.coeff 0‖ : ℝ)) : ℂ) := by
          push_cast
          field_simp
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have : 0 ≤ ‖P.coeff 0‖ * (H⁻¹ / ‖P.coeff 0‖) := by positivity
        nlinarith
      · rw [ite_eq_right (Ne.symm h0), add_zero]; exact hμ₀
    have hint := hC M H hM hH Pε hPεa hcoef
    have hg_int := eight_six_integrable (M := M) hH0.le Pε
    have hge : ∫ ξ, Z.indicator (fun _ => H) ξ ∂γ6 ≤ ∫ ξ, (1 + ‖ξ‖) ^ 9 *
        min H ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) Pε‖⁻¹ ∂γ6 := by
      refine integral_mono ((integrable_const H).indicator hZm) hg_int fun ξ => ?_
      by_cases hξ : ξ ∈ Z
      · rw [Set.indicator_of_mem hξ]
        have hev : ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) Pε‖⁻¹ = H := by
          have h' : MvPolynomial.eval (fun i => (ξ i : ℂ)) P = 0 := hξ
          rw [hPε, map_add, h', MvPolynomial.eval_C, zero_add, norm_mul, hwn, mul_one,
            norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH0, inv_inv]
        rw [hev, min_self]
        have : 1 ≤ (1 + ‖ξ‖) ^ 9 := one_le_pow₀ (by linarith [norm_nonneg ξ])
        nlinarith
      · rw [Set.indicator_of_notMem hξ]
        exact mul_nonneg (by positivity) (le_min hH0.le (inv_nonneg.2 (norm_nonneg _)))
    rw [integral_indicator_const _ hZm, smul_eq_mul] at hge
    have hreal : γ6.real Z = (γ6 Z).toReal := rfl
    rw [hreal] at hge
    nlinarith
  set m := (γ6 Z).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmz : m = 0 := by
    by_contra hne
    have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hne)
    set K := C * M ^ 3 * 13 ^ 6 with hK
    have hK0 : 0 < K := by positivity
    set y := K / m + 2 with hy
    have hy2 : 2 ≤ y := by have : 0 < K / m := by positivity
                           linarith
    have hH : 2 ≤ y ^ 2 := by nlinarith
    have h1 := key (y ^ 2) hH
    have hlog : 1 + Real.log (y ^ 2) ≤ 13 * (y ^ 2) ^ ((1 : ℝ) / 12) := by
      have hl := Real.log_le_rpow_div (x := y ^ 2) (by positivity) (by norm_num : (0 : ℝ) < 1 / 12)
      have h1' : 1 ≤ (y ^ 2) ^ ((1 : ℝ) / 12) := Real.one_le_rpow (by nlinarith) (by norm_num)
      rw [div_div_eq_mul_div, div_one] at hl
      linarith
    have hpow : ((y ^ 2) ^ ((1 : ℝ) / 12)) ^ 6 = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 : ℝ) / 12 * ((6 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by linarith)]
    have h2 : (1 + Real.log (y ^ 2)) ^ 6 ≤ 13 ^ 6 * y := by
      have h0 : 0 ≤ 1 + Real.log (y ^ 2) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ y ^ 2 by nlinarith)
        linarith
      calc (1 + Real.log (y ^ 2)) ^ 6 ≤ (13 * (y ^ 2) ^ ((1 : ℝ) / 12)) ^ 6 :=
            pow_le_pow_left₀ h0 hlog 6
        _ = 13 ^ 6 * y := by rw [mul_pow, hpow]
    have h3 : y ^ 2 * m ≤ K * y := by
      calc y ^ 2 * m ≤ C * M ^ 3 * (1 + Real.log (y ^ 2)) ^ 6 := h1
        _ ≤ C * M ^ 3 * (13 ^ 6 * y) := by gcongr
        _ = K * y := by rw [hK]; ring
    have h4 : y * m ≤ K := by
      have hy0 : 0 < y := by linarith
      nlinarith
    have h5 : y * m = K + 2 * m := by rw [hy]; field_simp
    linarith
  rcases ENNReal.toReal_eq_zero_iff _ |>.mp hmz with h | h
  · exact h
  · exact absurd h (measure_ne_top _ _)

/-- `γ⁶{‖ξ‖_∞ ≤ 2} ≥ (3/4)⁶` for `N(0, M⁻¹)` with `M ≥ 1` (Chebyshev). -/
private theorem eight_box {M : ℝ} (hM : 1 ≤ M) :
    ENNReal.ofReal ((3 / 4) ^ 6) ≤ (Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹))
      (Set.univ.pi fun _ => Set.Icc (-2) 2) := by
  set γ := gaussianReal 0 (Real.toNNReal M⁻¹)
  have hmem : MemLp id 2 γ := by
    have := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := Real.toNNReal M⁻¹) 2
    have e : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
    rwa [e] at this
  have hcheb := meas_ge_le_variance_div_sq hmem (c := 2) (by norm_num)
  have hint : ∫ x, id x ∂γ = 0 := by simp [γ]
  rw [hint, variance_id_gaussianReal] at hcheb
  have hv : ((Real.toNNReal M⁻¹ : ℝ≥0) : ℝ) / 2 ^ 2 ≤ 1 / 4 := by
    rw [Real.coe_toNNReal _ (inv_nonneg.2 (by linarith))]
    have : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
    linarith
  have hsub : (Set.Icc (-2 : ℝ) 2)ᶜ ⊆ {ω | 2 ≤ |id ω - 0|} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    simp only [Set.mem_ofPred_eq, id, sub_zero]
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hc : γ (Set.Icc (-2) 2)ᶜ ≤ ENNReal.ofReal (1 / 4) :=
    (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal hv))
  rw [prob_compl_eq_one_sub measurableSet_Icc, tsub_le_iff_right] at hc
  have h1 : ENNReal.ofReal (3 / 4) ≤ γ (Set.Icc (-2) 2) := by
    have e : (1 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [e, add_comm (ENNReal.ofReal (3 / 4))] at hc
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 hc
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by norm_num)]
  exact pow_le_pow_left₀ (zero_le) h1 6

/-! ### The eight sites of a bond -/

section Eight

variable {N : ℕ} [NeZero N]

/-- A vector on the eight sites `s`, placed on the torus and zero elsewhere. -/
def eightSite_ext (s : Fin 2 ⊕ Fin 6 → Site N) (q : Fin 2 ⊕ Fin 6 → ℂ) : Site N → ℂ :=
  fun k => ∑ i, if s i = k then q i else 0

/-- `Ĥ` with zero potential on the eight sites `s` and potential `w` elsewhere. -/
def eightSite_H0 (s : Fin 2 ⊕ Fin 6 → Site N) (w : Site N → ℝ) : Matrix (Site N) (Site N) ℝ :=
  torusHam N (Function.extend s (fun _ => 0) w)

/-- The diagonal `-E - i(a + δ)`. -/
def eightSite_c (a : Site N → ℝ) (E δ : ℝ) : Site N → ℂ :=
  fun k => -(E : ℂ) - Complex.I * ((a k + δ : ℝ) : ℂ)

/-- `Ĥ - E - iD - iδ` with the complex potentials `q` on the eight sites `s`. -/
def eightSite_K (s : Fin 2 ⊕ Fin 6 → Site N) (w a : Site N → ℝ) (E δ : ℝ)
    (q : Fin 2 ⊕ Fin 6 → ℂ) : Matrix (Site N) (Site N) ℂ :=
  eightSite_dmat (eightSite_H0 s w) (eightSite_c a E δ + eightSite_ext s q)

/-- `eightSite_H0` with every bond at the pair `s (inl 0)`, `s (inl 1)` removed. -/
def eightSite_Hflat (s : Fin 2 ⊕ Fin 6 → Site N) (w : Site N → ℝ) :
    Matrix (Site N) (Site N) ℝ :=
  Matrix.of fun j k => if (j = s (Sum.inl 0) ∨ j = s (Sum.inl 1)) ∨
    (k = s (Sum.inl 0) ∨ k = s (Sum.inl 1)) then 0 else eightSite_H0 s w j k

/-- The system with the pair decoupled and unit absorption on the eight sites. -/
def eightSite_Kflat (s : Fin 2 ⊕ Fin 6 → Site N) (w a : Site N → ℝ) (E δ : ℝ) :
    Matrix (Site N) (Site N) ℂ :=
  eightSite_dmat (eightSite_Hflat s w) (eightSite_c a E δ + eightSite_ext s fun _ => -Complex.I)

/-- `(T - iI)⁻¹` on the six neighbours, §39.3.2. -/
def eightSite_G (s : Fin 2 ⊕ Fin 6 → Site N) (w a : Site N → ℝ) (E δ : ℝ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun m l => (eightSite_Kflat s w a E δ)⁻¹ (s (Sum.inr m)) (s (Sum.inr l))

/-- The matrix `diag(I, (T - iI)⁻¹) 𝒦` of §39.3.2 with the potentials `ζ` on the six
neighbours. -/
def eightSite_N (s : Fin 2 ⊕ Fin 6 → Site N) (w a : Site N → ℝ) (E δ : ℝ) (ζ : Fin 6 → ℂ) :
    Matrix (Fin 2 ⊕ Fin 6) (Fin 2 ⊕ Fin 6) ℂ :=
  Matrix.fromBlocks
    (Matrix.of fun i i' =>
      eightSite_K s w a E δ (fun _ => -Complex.I) (s (Sum.inl i)) (s (Sum.inl i')))
    (Matrix.of fun i l => ((eightSite_H0 s w (s (Sum.inl i)) (s (Sum.inr l)) : ℝ) : ℂ))
    (Matrix.of fun m i => ∑ l, eightSite_G s w a E δ m l *
      ((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl i)) : ℝ) : ℂ))
    (Matrix.of fun m l => (if m = l then 1 else 0) + eightSite_G s w a E δ m l * (ζ l + Complex.I))

/-- The cofactor `P₀` of §39.3.2 as a polynomial in the six neighbouring potentials. -/
def eightSite_P0 (s : Fin 2 ⊕ Fin 6 → Site N) (w a : Site N → ℝ) (E δ : ℝ) :
    MvPolynomial (Fin 6) ℂ :=
  (Matrix.updateRow (Matrix.fromBlocks
    (Matrix.of fun i i' => MvPolynomial.C (eightSite_N s w a E δ 0 (Sum.inl i) (Sum.inl i')))
    (Matrix.of fun i l => MvPolynomial.C (eightSite_N s w a E δ 0 (Sum.inl i) (Sum.inr l)))
    (Matrix.of fun m i => MvPolynomial.C (eightSite_N s w a E δ 0 (Sum.inr m) (Sum.inl i)))
    (Matrix.of fun m l =>
      MvPolynomial.C ((if m = l then 1 else 0) + eightSite_G s w a E δ m l * Complex.I) +
        MvPolynomial.C (eightSite_G s w a E δ m l) * MvPolynomial.X l))
    (Sum.inl 1) (Pi.single (Sum.inl 0) 1)).det

variable {s : Fin 2 ⊕ Fin 6 → Site N} {w a : Site N → ℝ} {E δ : ℝ}

omit [NeZero N] in
private theorem eight_ext_apply (hs : Function.Injective s) (q : Fin 2 ⊕ Fin 6 → ℂ)
    (j : Fin 2 ⊕ Fin 6) : eightSite_ext s q (s j) = q j := by
  simp only [eightSite_ext, hs.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [NeZero N] in
private theorem eight_ext_notin (q : Fin 2 ⊕ Fin 6 → ℂ) {k : Site N} (hk : ∀ i, s i ≠ k) :
    eightSite_ext s q k = 0 := by
  simp [eightSite_ext, hk]

private theorem eight_sum_ext (F : Site N → ℂ) (q : Fin 2 ⊕ Fin 6 → ℂ) :
    ∑ k, F k * eightSite_ext s q k = ∑ i, F (s i) * q i := by
  simp only [eightSite_ext, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

private theorem eight_sum_extR (F : Site N → ℝ) (r : Fin 2 ⊕ Fin 6 → ℝ) :
    ∑ k, (∑ i, if s i = k then r i else 0) * F k = ∑ i, r i * F (s i) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

private theorem eight_mulVec_ext (A : Matrix (Site N) (Site N) ℂ) (q : Fin 2 ⊕ Fin 6 → ℂ)
    (k : Site N) : (A *ᵥ eightSite_ext s q) k = ∑ i, A k (s i) * q i :=
  eight_sum_ext (fun j => A k j) q

private theorem eight_dot_ext (g : Site N → ℂ) (q : Fin 2 ⊕ Fin 6 → ℂ) :
    star g ⬝ᵥ eightSite_ext s q = ∑ i, star (g (s i)) * q i :=
  eight_sum_ext (fun k => star (g k)) q

omit [NeZero N] in
private theorem eight_ext_im (q : Fin 2 ⊕ Fin 6 → ℂ) (k : Site N) :
    (eightSite_ext s q k).im = ∑ i, if s i = k then (q i).im else 0 := by
  simp only [eightSite_ext, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem eight_H0_apply (j k : Site N) : eightSite_H0 s w j k =
    (hopping N j k).re + if j = k then Function.extend s (fun _ => 0) w j else 0 := by
  simp [eightSite_H0, torusHam, Matrix.diagonal_apply]

private theorem eight_H0_symm (j k : Site N) : eightSite_H0 s w j k = eightSite_H0 s w k j := by
  have := congrFun (congrFun (eight_torusHam_symm (N := N) (Function.extend s (fun _ => 0) w)) k) j
  simpa [eightSite_H0, Matrix.transpose_apply] using this

private theorem eight_H0_trans : (eightSite_H0 s w)ᵀ = eightSite_H0 s w := by
  ext j k; exact eight_H0_symm k j

private theorem eight_H0_ne {j k : Site N} (h : j ≠ k) :
    eightSite_H0 s w j k = (hopping N j k).re := by
  rw [eight_H0_apply, ite_eq_right h, add_zero]

private theorem eight_H0_s (hs : Function.Injective s) (i j : Fin 2 ⊕ Fin 6) :
    eightSite_H0 s w (s i) (s j) = (hopping N (s i) (s j)).re := by
  rw [eight_H0_apply, hs.extend_apply]
  split_ifs <;> simp

private theorem eight_H0_abs (hs : Function.Injective s) (i j : Fin 2 ⊕ Fin 6) :
    |eightSite_H0 s w (s i) (s j)| ≤ 4 := by
  rw [eight_H0_s hs, abs_of_nonneg (eight_hop_nonneg _ _)]
  exact eight_hop_le _ _

private theorem eight_Hflat_trans : (eightSite_Hflat s w)ᵀ = eightSite_Hflat s w := by
  ext j k
  simp only [Matrix.transpose_apply, eightSite_Hflat, Matrix.of_apply, eight_H0_symm k j]
  congr 1
  exact propext or_comm

private theorem eight_K_apply (q : Fin 2 ⊕ Fin 6 → ℂ) (j k : Site N) :
    eightSite_K s w a E δ q j k = ((eightSite_H0 s w j k : ℝ) : ℂ) +
      if j = k then eightSite_c a E δ j + eightSite_ext s q j else 0 := by
  simp [eightSite_K, eightSite_dmat, Matrix.diagonal_apply]

private theorem eight_Kflat_apply (j k : Site N) :
    eightSite_Kflat s w a E δ j k = ((eightSite_Hflat s w j k : ℝ) : ℂ) +
      if j = k then eightSite_c a E δ j + eightSite_ext s (fun _ => -Complex.I) j else 0 := by
  simp [eightSite_Kflat, eightSite_dmat, Matrix.diagonal_apply]

omit [NeZero N] in
private theorem eight_c_im (k : Site N) : (eightSite_c a E δ k).im = -(a k + δ) := by
  simp [eightSite_c]

/-- The Ward bound for `eightSite_K`: `δ‖g‖² + Σ_i (-Im q_i)|g_{s i}|² ≤ -Im⟨g, K g⟩`. -/
private theorem eight_K_ward (ha : ∀ k, 0 ≤ a k) (q : Fin 2 ⊕ Fin 6 → ℂ) (g : Site N → ℂ) :
    δ * vecSq g + ∑ i, -(q i).im * ‖g (s i)‖ ^ 2 ≤
      -(star g ⬝ᵥ (eightSite_K s w a E δ q *ᵥ g)).im := by
  rw [eightSite_K, eight_ward eight_H0_trans]
  have h1 : ∑ k, ((eightSite_c a E δ + eightSite_ext s q) k).im * ‖g k‖ ^ 2 =
      (∑ k, -(a k + δ) * ‖g k‖ ^ 2) + ∑ i, (q i).im * ‖g (s i)‖ ^ 2 := by
    rw [← eight_sum_extR (fun k => ‖g k‖ ^ 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.add_apply, Complex.add_im, eight_c_im, eight_ext_im]
    ring
  rw [h1, vecSq, Finset.mul_sum]
  have h2 : ∀ k, δ * ‖g k‖ ^ 2 ≤ (a k + δ) * ‖g k‖ ^ 2 := fun k =>
    mul_le_mul_of_nonneg_right (by linarith [ha k]) (sq_nonneg _)
  have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
  simp only [neg_mul, Finset.sum_neg_distrib] at h3 ⊢
  linarith

/-- The Ward bound for `eightSite_Kflat`. -/
private theorem eight_Kflat_ward (ha : ∀ k, 0 ≤ a k) (g : Site N → ℂ) :
    δ * vecSq g + ∑ i, ‖g (s i)‖ ^ 2 ≤ -(star g ⬝ᵥ (eightSite_Kflat s w a E δ *ᵥ g)).im := by
  rw [eightSite_Kflat, eight_ward eight_Hflat_trans]
  have h1 : ∑ k, ((eightSite_c a E δ + eightSite_ext s fun _ => -Complex.I) k).im * ‖g k‖ ^ 2 =
      (∑ k, -(a k + δ) * ‖g k‖ ^ 2) + ∑ i, (-1) * ‖g (s i)‖ ^ 2 := by
    rw [← eight_sum_extR (fun k => ‖g k‖ ^ 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.add_apply, Complex.add_im, eight_c_im, eight_ext_im]
    simp only [Complex.neg_im, Complex.I_im]
    ring
  rw [h1, vecSq, Finset.mul_sum]
  have h2 : ∀ k, δ * ‖g k‖ ^ 2 ≤ (a k + δ) * ‖g k‖ ^ 2 := fun k =>
    mul_le_mul_of_nonneg_right (by linarith [ha k]) (sq_nonneg _)
  have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
  simp only [neg_mul, Finset.sum_neg_distrib, one_mul] at h3 ⊢
  linarith

private theorem eight_K_det (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) {q : Fin 2 ⊕ Fin 6 → ℂ}
    (hq : ∀ i, (q i).im ≤ 0) : (eightSite_K s w a E δ q).det ≠ 0 := by
  refine eight_det_ne eight_H0_trans fun k => ?_
  rw [Pi.add_apply, Complex.add_im, eight_c_im, eight_ext_im]
  have : ∑ i, (if s i = k then (q i).im else 0) ≤ 0 :=
    Finset.sum_nonpos fun i _ => by split_ifs <;> simp [hq i]
  linarith [ha k]

private theorem eight_Kflat_det (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) :
    (eightSite_Kflat s w a E δ).det ≠ 0 := by
  refine eight_det_ne eight_Hflat_trans fun k => ?_
  rw [Pi.add_apply, Complex.add_im, eight_c_im, eight_ext_im]
  have : ∑ i, (if s i = k then (-Complex.I).im else 0) ≤ 0 :=
    Finset.sum_nonpos fun i _ => by split_ifs <;> simp
  linarith [ha k]

/-- A vector with its entries at the pair `s (inl 0)`, `s (inl 1)` set to zero. -/
def eightSite_flat (s : Fin 2 ⊕ Fin 6 → Site N) (g : Site N → ℂ) : Site N → ℂ :=
  fun k => if k = s (Sum.inl 0) ∨ k = s (Sum.inl 1) then 0 else g k

/-- The coupling of the six neighbours to the pair and their potentials `q + i`. -/
def eightSite_rho (s : Fin 2 ⊕ Fin 6 → Site N) (w : Site N → ℝ) (q : Fin 2 ⊕ Fin 6 → ℂ)
    (g : Site N → ℂ) : Fin 6 → ℂ :=
  fun l => (q (Sum.inr l) + Complex.I) * g (s (Sum.inr l)) +
    ∑ i, ((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl i)) : ℝ) : ℂ) * g (s (Sum.inl i))

private theorem eight_sum_pair (hs : Function.Injective s) (F g : Site N → ℂ) :
    ∑ k, F k * (if k = s (Sum.inl 0) ∨ k = s (Sum.inl 1) then g k else 0) =
      F (s (Sum.inl 0)) * g (s (Sum.inl 0)) + F (s (Sum.inl 1)) * g (s (Sum.inl 1)) := by
  have hne : s (Sum.inl 0) ≠ s (Sum.inl 1) := hs.ne (by simp)
  have e : ∀ k, (if k = s (Sum.inl 0) ∨ k = s (Sum.inl 1) then g k else 0) =
      (if k = s (Sum.inl 0) then g k else 0) + (if k = s (Sum.inl 1) then g k else 0) := by
    intro k
    by_cases h0 : k = s (Sum.inl 0)
    · subst h0; simp [hne]
    · by_cases h1 : k = s (Sum.inl 1) <;> simp [h0, h1, Ne.symm hne]
  simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Neighbours of the pair lie among the eight sites. -/
private theorem eight_H0_out (hnb : ∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0)
    (i : Fin 2) {k : Site N} (hk : ∀ j, s j ≠ k) : eightSite_H0 s w k (s (Sum.inl i)) = 0 := by
  rw [eight_H0_symm, eight_H0_ne (hk _), hnb i k hk]

/-- The rows of the six neighbours and the exterior after the pair is decoupled:
`Kflat (g off the pair) = (K g off the pair) - ρ`. -/
private theorem eight_flat_eq (hs : Function.Injective s)
    (hnb : ∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0)
    (q : Fin 2 ⊕ Fin 6 → ℂ) (g : Site N → ℂ) :
    eightSite_Kflat s w a E δ *ᵥ eightSite_flat s g =
      eightSite_flat s (eightSite_K s w a E δ q *ᵥ g) -
        eightSite_ext s (Sum.elim (fun _ => 0) (eightSite_rho s w q g)) := by
  funext j
  by_cases hj : j = s (Sum.inl 0) ∨ j = s (Sum.inl 1)
  · have hL : (eightSite_Kflat s w a E δ *ᵥ eightSite_flat s g) j = 0 := by
      simp only [Matrix.mulVec, dotProduct, eight_Kflat_apply, eightSite_Hflat, Matrix.of_apply,
        ite_eq_left (Or.inl hj), Complex.ofReal_zero, zero_add]
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [ite_eq_right (Ne.symm hk), zero_mul])
        (by simp)]
      simp [eightSite_flat, hj]
    have hZ : eightSite_ext s (Sum.elim (fun _ => 0) (eightSite_rho s w q g)) j = 0 := by
      simp only [eightSite_ext, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_self,
        Finset.sum_const_zero, zero_add]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [ite_eq_right]
      rintro rfl
      rcases hj with h | h <;> exact absurd (hs h) (by simp)
    rw [hL, Pi.sub_apply, hZ, sub_zero]
    simp [eightSite_flat, hj]
  · have hflat : ∀ k, ((eightSite_Hflat s w j k : ℝ) : ℂ) * eightSite_flat s g k =
        ((eightSite_H0 s w j k : ℝ) : ℂ) * eightSite_flat s g k := by
      intro k
      by_cases hk : k = s (Sum.inl 0) ∨ k = s (Sum.inl 1)
      · simp [eightSite_flat, hk]
      · simp [eightSite_Hflat, hj, hk]
    have hgdiff : ∀ k, eightSite_flat s g k =
        g k - (if k = s (Sum.inl 0) ∨ k = s (Sum.inl 1) then g k else 0) := by
      intro k; unfold eightSite_flat; split_ifs <;> ring
    have hL : (eightSite_Kflat s w a E δ *ᵥ eightSite_flat s g) j =
        (∑ k, ((eightSite_H0 s w j k : ℝ) : ℂ) * g k) -
          (((eightSite_H0 s w j (s (Sum.inl 0)) : ℝ) : ℂ) * g (s (Sum.inl 0)) +
            ((eightSite_H0 s w j (s (Sum.inl 1)) : ℝ) : ℂ) * g (s (Sum.inl 1))) +
          (eightSite_c a E δ j + eightSite_ext s (fun _ => -Complex.I) j) * g j := by
      have hsplit : ∑ k, ((eightSite_H0 s w j k : ℝ) : ℂ) * eightSite_flat s g k =
          (∑ k, ((eightSite_H0 s w j k : ℝ) : ℂ) * g k) -
            (((eightSite_H0 s w j (s (Sum.inl 0)) : ℝ) : ℂ) * g (s (Sum.inl 0)) +
              ((eightSite_H0 s w j (s (Sum.inl 1)) : ℝ) : ℂ) * g (s (Sum.inl 1))) := by
        rw [← eight_sum_pair hs (fun k => ((eightSite_H0 s w j k : ℝ) : ℂ)) g,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hgdiff k, mul_sub]
      have hfj : eightSite_flat s g j = g j := by simp [eightSite_flat, hj]
      simp only [Matrix.mulVec, dotProduct, eight_Kflat_apply, add_mul, Finset.sum_add_distrib,
        hflat, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hsplit, hfj]
    have hR : (eightSite_K s w a E δ q *ᵥ g) j = (∑ k, ((eightSite_H0 s w j k : ℝ) : ℂ) * g k) +
        (eightSite_c a E δ j + eightSite_ext s q j) * g j := by
      simp only [Matrix.mulVec, dotProduct, eight_K_apply, add_mul, Finset.sum_add_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hL, Pi.sub_apply]
    simp only [eightSite_flat, ite_eq_right hj]
    rw [hR]
    have hP0 : ∀ i : Fin 2, s (Sum.inl i) ≠ j := fun i h => hj (by
      fin_cases i
      · exact Or.inl h.symm
      · exact Or.inr h.symm)
    by_cases hz : ∃ l, s (Sum.inr l) = j
    · obtain ⟨l₀, rfl⟩ := hz
      have hsum : eightSite_ext s (Sum.elim (fun _ => 0) (eightSite_rho s w q g))
          (s (Sum.inr l₀)) = eightSite_rho s w q g l₀ := eight_ext_apply hs _ _
      rw [hsum, eight_ext_apply hs, eight_ext_apply hs]
      simp only [eightSite_rho, Fin.sum_univ_two]
      ring
    · push Not at hz
      have hout : ∀ i, s i ≠ j := by
        rintro (i | l)
        · exact hP0 i
        · exact hz l
      rw [eight_ext_notin _ hout, eight_ext_notin _ hout, eight_ext_notin _ hout,
        eight_H0_out hnb 0 hout, eight_H0_out hnb 1 hout]
      simp

/-- The rows of the pair only involve the eight sites. -/
private theorem eight_rowP (hs : Function.Injective s)
    (hnb : ∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0)
    (q : Fin 2 ⊕ Fin 6 → ℂ) (g : Site N → ℂ) (i : Fin 2) :
    (eightSite_K s w a E δ q *ᵥ g) (s (Sum.inl i)) =
      (∑ i', eightSite_K s w a E δ q (s (Sum.inl i)) (s (Sum.inl i')) * g (s (Sum.inl i'))) +
        ∑ l, ((eightSite_H0 s w (s (Sum.inl i)) (s (Sum.inr l)) : ℝ) : ℂ) * g (s (Sum.inr l)) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Fintype.sum_of_injective s hs
    (fun j => eightSite_K s w a E δ q (s (Sum.inl i)) (s j) * g (s j)) _ ?_ (fun _ => rfl),
    Fintype.sum_sum_type]
  · congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eight_K_apply, ite_eq_right (hs.ne (by simp)), add_zero]
  · intro k hk
    have hk' : ∀ j, s j ≠ k := fun j h => hk ⟨j, h⟩
    rw [eight_K_apply, ite_eq_right (hk' _).symm.symm, add_zero, eight_H0_ne (hk' _),
      hnb i k hk']
    simp

private theorem eight_K_PP (hs : Function.Injective s) {q : Fin 2 ⊕ Fin 6 → ℂ}
    (hq : ∀ i, q (Sum.inl i) = -Complex.I) (i i' : Fin 2) :
    eightSite_K s w a E δ q (s (Sum.inl i)) (s (Sum.inl i')) =
      eightSite_K s w a E δ (fun _ => -Complex.I) (s (Sum.inl i)) (s (Sum.inl i')) := by
  rw [eight_K_apply, eight_K_apply, eight_ext_apply hs, eight_ext_apply hs, hq]

/-- The matrix `eightSite_N ζ` maps `g` on the eight sites to `r = 𝒦g` on the pair and to
`(T - iI)⁻¹ r` on the six neighbours, §39.3.2. -/
private theorem eight_N_mulVec (hs : Function.Injective s)
    (hnb : ∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0)
    (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) (ζ : Fin 6 → ℂ) (g : Site N → ℂ) :
    eightSite_N s w a E δ ζ *ᵥ (g ∘ s) =
      Sum.elim (fun i => (eightSite_K s w a E δ (Sum.elim (fun _ => -Complex.I) ζ) *ᵥ g)
          (s (Sum.inl i)))
        (fun m => ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ eightSite_flat s
          (eightSite_K s w a E δ (Sum.elim (fun _ => -Complex.I) ζ) *ᵥ g)) (s (Sum.inr m))) := by
  set q : Fin 2 ⊕ Fin 6 → ℂ := Sum.elim (fun _ => -Complex.I) ζ with hqdef
  have hq : ∀ i, q (Sum.inl i) = -Complex.I := fun i => rfl
  have hT := eight_flat_eq (w := w) (a := a) (E := E) (δ := δ) hs hnb q g
  have hdet := eight_Kflat_det (s := s) (w := w) (E := E) ha hδ
  have hT' : eightSite_flat s g = (eightSite_Kflat s w a E δ)⁻¹ *ᵥ
      eightSite_flat s (eightSite_K s w a E δ q *ᵥ g) -
      (eightSite_Kflat s w a E δ)⁻¹ *ᵥ
        eightSite_ext s (Sum.elim (fun _ => 0) (eightSite_rho s w q g)) := by
    rw [← Matrix.mulVec_sub, ← hT, eight_mulVec_inv hdet]
  rw [eightSite_N, Matrix.fromBlocks_mulVec]
  congr 1
  · funext i
    rw [eight_rowP hs hnb q g i]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
    congr 1
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [eight_K_PP hs hq]
  · funext m
    have hm := congrFun hT' (s (Sum.inr m))
    have hfl : ∀ h : Site N → ℂ, eightSite_flat s h (s (Sum.inr m)) = h (s (Sum.inr m)) := by
      intro h
      simp only [eightSite_flat]
      rw [ite_eq_right]
      rintro (h0 | h0) <;> exact absurd (hs h0) (by simp)
    rw [hfl, Pi.sub_apply, eight_mulVec_ext, eq_sub_iff_add_eq] at hm
    rw [← hm]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
      zero_add, eightSite_G, eightSite_rho, hqdef]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_add, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    simp only [mul_assoc]
    ring

/-- The Ward bound for the six-site block `G = (T - iI)⁻¹`: `‖Gq‖² ≤ Im⟨q, Gq⟩`. -/
private theorem eight_G_ward (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ)
    (q : Fin 6 → ℂ) :
    vecSq (eightSite_G s w a E δ *ᵥ q) ≤ (star q ⬝ᵥ (eightSite_G s w a E δ *ᵥ q)).im := by
  set e := eightSite_ext s (Sum.elim (fun _ => 0) q) with he
  set g := (eightSite_Kflat s w a E δ)⁻¹ *ᵥ e with hg
  have hdet := eight_Kflat_det (s := s) (w := w) (E := E) ha hδ
  have hKg : eightSite_Kflat s w a E δ *ᵥ g = e := eight_inv_mulVec hdet e
  have hW := eight_Kflat_ward (s := s) (w := w) (E := E) (δ := δ) ha g
  rw [hKg] at hW
  have hGq : ∀ m, (eightSite_G s w a E δ *ᵥ q) m = g (s (Sum.inr m)) := by
    intro m
    rw [hg, eight_mulVec_ext]
    simp [eightSite_G, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hdot : star g ⬝ᵥ e = ∑ l, star (g (s (Sum.inr l))) * q l := by
    rw [he, eight_dot_ext]
    simp [Fintype.sum_sum_type]
  have hsw : (star q ⬝ᵥ (eightSite_G s w a E δ *ᵥ q)).im = -(star g ⬝ᵥ e).im := by
    rw [hdot]
    simp only [dotProduct, Pi.star_apply, hGq, Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hZ : vecSq (eightSite_G s w a E δ *ᵥ q) ≤ ∑ i, ‖g (s i)‖ ^ 2 := by
    unfold vecSq
    simp only [hGq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hsw]
  nlinarith [eight_vecSq_nonneg g]

/-- `P₀(ζ)` is the `(x, y)` cofactor of `eightSite_N ζ`. -/
private theorem eight_P0_eval (ζ : Fin 6 → ℂ) :
    MvPolynomial.eval ζ (eightSite_P0 s w a E δ) =
      (eightSite_N s w a E δ ζ).adjugate (Sum.inl 0) (Sum.inl 1) := by
  rw [Matrix.adjugate_apply, eightSite_P0, RingHom.map_det]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.updateRow_apply, eightSite_N, Pi.single_apply, apply_ite (MvPolynomial.eval ζ)]
  ring

/-- `P₀` is affine in each of the six variables. -/
private theorem eight_P0_affine :
    ∀ μ ∈ (eightSite_P0 s w a E δ).support, ∀ i, μ i ≤ 1 := by
  intro μ hμ i
  refine (MvPolynomial.monomial_le_degreeOf i hμ).trans ?_
  refine eight_degreeOf_det _ i (Sum.inr i) fun r c => ?_
  have hC : ∀ z : ℂ, MvPolynomial.degreeOf i (MvPolynomial.C z : MvPolynomial (Fin 6) ℂ) ≤
      if c = Sum.inr i then 1 else 0 := fun z => by
    rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le _
  rw [Matrix.updateRow_apply]
  by_cases hr : r = Sum.inl 1
  · rw [ite_eq_left hr, Pi.single_apply]
    split_ifs <;> simp
  · rw [ite_eq_right hr]
    rcases r with r | r <;> rcases c with c | c
    · exact hC _
    · exact hC _
    · exact hC _
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ((hC _).trans le_rfl) ?_)
      refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
      rw [MvPolynomial.degreeOf_X]
      by_cases h : i = c
      · subst h; simp
      · simp [h, Ne.symm h]

/-- With `W = 1 - 191 i G`, `W y = G q` forces `192² ‖y‖² ≤ ‖q‖²`. -/
private theorem eight_W_bound (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) {y q : Fin 6 → ℂ}
    (h : (1 - (191 * Complex.I) • eightSite_G s w a E δ) *ᵥ y = eightSite_G s w a E δ *ᵥ q) :
    192 ^ 2 * vecSq y ≤ vecSq q := by
  set G := eightSite_G s w a E δ
  have h1 : y = G *ᵥ (q + (191 * Complex.I) • y) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← h, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
    abel
  have h2 := eight_G_ward (s := s) (w := w) (E := E) ha hδ (q + (191 * Complex.I) • y)
  rw [← h1] at h2
  have h3 : (star (q + (191 * Complex.I) • y) ⬝ᵥ y).im = (star q ⬝ᵥ y).im - 191 * vecSq y := by
    rw [star_add, add_dotProduct, star_smul, smul_dotProduct, eight_dot_self, Complex.add_im,
      smul_eq_mul]
    simp [Complex.mul_im]
    ring
  rw [h3] at h2
  refine eight_sq_of_dot (by norm_num) ?_
  have := Complex.im_le_norm (star q ⬝ᵥ y)
  linarith

private theorem eight_H0_C_le (hs : Function.Injective s) (i j : Fin 2 ⊕ Fin 6) :
    ‖((eightSite_H0 s w (s i) (s j) : ℝ) : ℂ)‖ ≤ 4 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact eight_H0_abs hs i j

private theorem eight_vecSq_le_six {u : Fin 6 → ℂ} (hu : ∀ l, ‖u l‖ ≤ 4) : vecSq u ≤ 96 := by
  unfold vecSq
  calc ∑ l, ‖u l‖ ^ 2 ≤ ∑ _l : Fin 6, (4 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (hu l) 2
    _ = 96 := by simp; norm_num

/-- At `ζ = -192 i` the cofactor satisfies `|P₀| ≥ 1/92160`, §39.3.2. -/
private theorem eight_P0_star (hs : Function.Injective s) (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ)
    (hxy : 1 ≤ (hopping N (s (Sum.inl 0)) (s (Sum.inl 1))).re) :
    1 / 92160 ≤ ‖MvPolynomial.eval (fun _ => -(192 : ℂ) * Complex.I) (eightSite_P0 s w a E δ)‖ := by
  set G := eightSite_G s w a E δ with hG
  set W : Matrix (Fin 6) (Fin 6) ℂ := 1 - (191 * Complex.I) • G with hW
  have hWb : ∀ y q, W *ᵥ y = G *ᵥ q → 192 ^ 2 * vecSq y ≤ vecSq q := fun y q h =>
    eight_W_bound ha hδ h
  have hWdet : W.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hWv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have := hWb v 0 (by rw [hWv, Matrix.mulVec_zero])
    have h00 : vecSq (0 : Fin 6 → ℂ) = 0 := by simp [vecSq]
    rw [h00] at this
    have hv0 : vecSq v = 0 := le_antisymm (by nlinarith [eight_vecSq_nonneg v])
      (eight_vecSq_nonneg v)
    apply hv
    funext l
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg ‖v l‖).mp hv0 l
      (Finset.mem_univ _)
    simpa using this
  -- entries of `W⁻¹`
  have hWinv : ∀ i j, ‖W⁻¹ i j‖ ≤ 2 := by
    intro i j
    set e : Fin 6 → ℂ := Pi.single j 1
    set y := W⁻¹ *ᵥ (G *ᵥ e)
    have hy : 192 ^ 2 * vecSq y ≤ vecSq e := hWb y e (eight_inv_mulVec hWdet _)
    have he : vecSq e = 1 := by
      unfold vecSq
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [e, hb]) (by simp)]
      simp [e]
    have hWe : W *ᵥ (e + (191 * Complex.I) • y) = e := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, eight_inv_mulVec hWdet, hW, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec]
      abel
    have hinv : W⁻¹ *ᵥ e = e + (191 * Complex.I) • y := by
      conv_lhs => rw [← hWe]
      exact eight_mulVec_inv hWdet _
    have hcol : W⁻¹ i j = (e + (191 * Complex.I) • y) i := by
      rw [← hinv, Matrix.mulVec_single_one]; rfl
    have hyi : ‖y i‖ ^ 2 ≤ vecSq y :=
      Finset.single_le_sum (f := fun l => ‖y l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hyi' : ‖y i‖ ≤ 1 / 192 := by
      have : ‖y i‖ ^ 2 ≤ (1 / 192) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
    have hei : ‖e i‖ ≤ 1 := by
      simp only [e, Pi.single_apply]; split_ifs <;> simp
    rw [hcol, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ‖e i + 191 * Complex.I * y i‖ ≤ ‖e i‖ + ‖191 * Complex.I * y i‖ := norm_add_le _ _
      _ = ‖e i‖ + 191 * ‖y i‖ := by simp
      _ ≤ 1 + 191 * (1 / 192) := by gcongr
      _ ≤ 2 := by norm_num
  have hdetW : 1 / 46080 ≤ ‖W.det‖ := by
    have h1 := eight_det_le W⁻¹ (fun _ => 2) hWinv
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv] at h1
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ] at h1
    have hpos : 0 < ‖W.det‖ := norm_pos_iff.2 hWdet
    rw [inv_le_iff_one_le_mul₀' hpos] at h1
    norm_num [Nat.factorial] at h1
    rw [div_le_iff₀ (by norm_num)]
    linarith
  set u₁ : Fin 6 → ℂ := fun l => ((eightSite_H0 s w (s (Sum.inl 0)) (s (Sum.inr l)) : ℝ) : ℂ)
  set u₂ : Fin 6 → ℂ := fun l => ((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl 1)) : ℝ) : ℂ)
  set yv := W⁻¹ *ᵥ (G *ᵥ u₂)
  have hyv : 192 ^ 2 * vecSq yv ≤ vecSq u₂ := hWb yv u₂ (eight_inv_mulVec hWdet _)
  have hu₁ : vecSq u₁ ≤ 96 := eight_vecSq_le_six fun l => eight_H0_C_le hs _ _
  have hu₂ : vecSq u₂ ≤ 96 := eight_vecSq_le_six fun l => eight_H0_C_le hs _ _
  have hdot : ‖u₁ ⬝ᵥ yv‖ ≤ 1 / 2 := by
    have h1 := eight_cs_dot u₁ yv
    have h2 : vecSq u₁ * vecSq yv ≤ 96 * (96 / 192 ^ 2) := by
      apply mul_le_mul hu₁ _ (eight_vecSq_nonneg _) (by norm_num)
      rw [le_div_iff₀ (by norm_num)]; linarith
    have h3 : ‖u₁ ⬝ᵥ yv‖ ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h3
  have hA01 : eightSite_K s w a E δ (fun _ => -Complex.I) (s (Sum.inl 0)) (s (Sum.inl 1)) =
      (((hopping N (s (Sum.inl 0)) (s (Sum.inl 1))).re : ℝ) : ℂ) := by
    rw [eight_K_apply, ite_eq_right (hs.ne (by simp)), add_zero, eight_H0_s hs]
  have : Invertible W := Matrix.invertibleOfIsUnitDet W (isUnit_iff_ne_zero.2 hWdet)
  set A' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i i' : Fin 2 =>
    if i = 1 then (if i' = 0 then (1 : ℂ) else 0) else
      eightSite_K s w a E δ (fun _ => -Complex.I) (s (Sum.inl i)) (s (Sum.inl i')) with hA'
  set B' : Matrix (Fin 2) (Fin 6) ℂ := Matrix.of fun (i : Fin 2) (l : Fin 6) =>
    if i = 1 then (0 : ℂ) else ((eightSite_H0 s w (s (Sum.inl i)) (s (Sum.inr l)) : ℝ) : ℂ)
    with hB'
  set Cz : Matrix (Fin 6) (Fin 2) ℂ := Matrix.of fun (m : Fin 6) (i : Fin 2) => ∑ l, G m l *
    ((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl i)) : ℝ) : ℂ) with hCz
  have hupd : (eightSite_N s w a E δ (fun _ => -(192 : ℂ) * Complex.I)).updateRow (Sum.inl 1)
      (Pi.single (Sum.inl 0) 1) = Matrix.fromBlocks A' B' Cz W := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [hA', Matrix.updateRow_apply, eightSite_N, Pi.single_apply]
    · simp [hB', Matrix.updateRow_apply, eightSite_N]
    · simp [hCz, Matrix.updateRow_apply, eightSite_N, hG]
    · simp only [Matrix.updateRow_apply, eightSite_N, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        hW, hG, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [reduceCtorEq, ite_false]
      ring
  have h10 : (A' - B' * W⁻¹ * Cz) 1 0 = 1 := by
    simp [hA', hB', Matrix.sub_apply, Matrix.mul_apply]
  have h11 : (A' - B' * W⁻¹ * Cz) 1 1 = 0 := by
    simp [hA', hB', Matrix.sub_apply, Matrix.mul_apply]
  have h01 : (A' - B' * W⁻¹ * Cz) 0 1 =
      (((hopping N (s (Sum.inl 0)) (s (Sum.inl 1))).re : ℝ) : ℂ) - u₁ ⬝ᵥ yv := by
    rw [Matrix.sub_apply, hA', Matrix.of_apply, ite_eq_right (by decide), hA01]
    congr 1
    have hcz : Cz *ᵥ Pi.single 1 1 = G *ᵥ u₂ := by
      rw [Matrix.mulVec_single_one]; funext m
      simp [Matrix.col, hCz, Matrix.mulVec, dotProduct, u₂]
    have hcol : (B' * W⁻¹ * Cz) 0 1 = ((B' * W⁻¹ * Cz) *ᵥ Pi.single 1 1) 0 := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [hcol, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcz]
    change (B' *ᵥ yv) 0 = u₁ ⬝ᵥ yv
    simp [Matrix.mulVec, dotProduct, hB', u₁]
  rw [eight_P0_eval, Matrix.adjugate_apply, hupd, Matrix.det_fromBlocks₂₂,
    Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_two, h10, h11, h01, mul_zero, mul_one, zero_sub,
    norm_mul, norm_neg]
  have hM : 1 / 2 ≤ ‖(((hopping N (s (Sum.inl 0)) (s (Sum.inl 1))).re : ℝ) : ℂ) - u₁ ⬝ᵥ yv‖ := by
    have := norm_sub_norm_le (((hopping N (s (Sum.inl 0)) (s (Sum.inl 1))).re : ℝ) : ℂ)
      (u₁ ⬝ᵥ yv)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
    linarith
  calc (1 / 92160 : ℝ) = (1 / 46080) * (1 / 2) := by norm_num
    _ ≤ _ := mul_le_mul hdetW hM (by norm_num) (norm_nonneg _)

omit [NeZero N] in
private theorem eight_flat_ext (hs : Function.Injective s) (R : Fin 2 ⊕ Fin 6 → ℂ) :
    eightSite_flat s (eightSite_ext s R) =
      eightSite_ext s (Sum.elim (fun _ => 0) (R ∘ Sum.inr)) := by
  funext k
  simp only [eightSite_flat]
  split_ifs with hk
  · rcases hk with rfl | rfl <;> rw [eight_ext_apply hs] <;> rfl
  · have hP : ∀ i : Fin 2, ¬ s (Sum.inl i) = k := by
      intro i h; apply hk
      fin_cases i
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    simp [eightSite_ext, Fintype.sum_sum_type, hP]

private theorem eight_vecSq_ext (hs : Function.Injective s) (R : Fin 2 ⊕ Fin 6 → ℂ) :
    vecSq (eightSite_ext s R) = vecSq R := by
  unfold vecSq
  refine (Fintype.sum_of_injective s hs (fun i => ‖R i‖ ^ 2) _ ?_ fun i => ?_).symm
  · intro k hk
    rw [eight_ext_notin _ fun j h => hk ⟨j, h⟩, norm_zero]
    norm_num
  · rw [eight_ext_apply hs]

private theorem eight_K_det' (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) {ζ : Fin 6 → ℂ}
    (hζ : ∀ l, (ζ l).im ≤ 0) :
    (eightSite_K s w a E δ (Sum.elim (fun _ => -Complex.I) ζ)).det ≠ 0 :=
  eight_K_det ha hδ (by rintro (i | l) <;> simp [hζ])

/-- `det(eightSite_N ζ) · 𝒦⁻¹(x, y) = P₀(ζ)` (Cramer's rule), §39.3.2. -/
private theorem eight_cofactor (hs : Function.Injective s)
    (hnb : ∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0)
    (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) {ζ : Fin 6 → ℂ} (hζ : ∀ l, (ζ l).im ≤ 0) :
    (eightSite_N s w a E δ ζ).det *
        (eightSite_K s w a E δ (Sum.elim (fun _ => -Complex.I) ζ))⁻¹ (s (Sum.inl 0))
          (s (Sum.inl 1)) =
      MvPolynomial.eval ζ (eightSite_P0 s w a E δ) := by
  set 𝒦 := eightSite_K s w a E δ (Sum.elim (fun _ => -Complex.I) ζ)
  have hdet : 𝒦.det ≠ 0 := eight_K_det' ha hδ hζ
  set g := 𝒦⁻¹ *ᵥ Pi.single (s (Sum.inl 1)) 1 with hg
  have hKg : 𝒦 *ᵥ g = Pi.single (s (Sum.inl 1)) 1 := eight_inv_mulVec hdet _
  have hN := eight_N_mulVec (w := w) (E := E) hs hnb ha hδ ζ g
  have hfl : eightSite_flat s (Pi.single (s (Sum.inl 1)) (1 : ℂ)) = 0 := by
    funext k
    by_cases hk : k = s (Sum.inl 1) <;> simp [eightSite_flat, hk]
  have hv : eightSite_N s w a E δ ζ *ᵥ (g ∘ s) = Pi.single (Sum.inl 1) 1 := by
    rw [hN, hKg, hfl, Matrix.mulVec_zero]
    funext j
    rcases j with i | m
    · simp [Pi.single_apply, hs.eq_iff]
    · simp
  have h := congrFun (eight_adj_mulVec (eightSite_N s w a E δ ζ) (g ∘ s)) (Sum.inl 0)
  rw [hv, Matrix.mulVec_single_one] at h
  rw [eight_P0_eval, ← show (eightSite_N s w a E δ ζ).adjugate.col (Sum.inl 1) (Sum.inl 0) =
    (eightSite_N s w a E δ ζ).adjugate (Sum.inl 0) (Sum.inl 1) from rfl, ← h]
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hg, Matrix.mulVec_single_one]
  rfl

/-- `‖Gq‖ ≤ ‖q‖`. -/
private theorem eight_G_contr (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) (q : Fin 6 → ℂ) :
    vecSq (eightSite_G s w a E δ *ᵥ q) ≤ vecSq q := by
  have h := eight_G_ward (s := s) (w := w) (E := E) ha hδ q
  have := eight_sq_of_dot (c := 1) one_pos (q := q)
    (y := eightSite_G s w a E δ *ᵥ q) (by
      rw [one_mul]; exact h.trans (Complex.im_le_norm _))
  simpa using this

private theorem eight_G_le (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) (m l : Fin 6) :
    ‖eightSite_G s w a E δ m l‖ ≤ 1 := by
  have h := eight_G_contr (s := s) (w := w) (E := E) ha hδ (Pi.single l 1)
  have he : vecSq (Pi.single l (1 : ℂ)) = 1 := by
    unfold vecSq
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [he, Matrix.mulVec_single_one] at h
  have hm : ‖eightSite_G s w a E δ m l‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => ‖(eightSite_G s w a E δ).col l j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ m)).trans h
  nlinarith [norm_nonneg (eightSite_G s w a E δ m l)]

private theorem eight_N_entry (hs : Function.Injective s) (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hE : |E| ≤ 4) (haP : ∀ i, a (s (Sum.inl i)) ≤ 1) (ξ : Fin 6 → ℝ)
    (r c : Fin 2 ⊕ Fin 6) :
    ‖eightSite_N s w a E δ (fun l => (ξ l : ℂ)) r c‖ ≤ 24 * (1 + ‖ξ‖) := by
  have hB : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  rcases r with i | m <;> rcases c with i' | l
  · simp only [eightSite_N, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    rw [eight_K_apply, eight_ext_apply hs]
    refine (norm_add_le _ _).trans ?_
    have h1 := eight_H0_C_le (w := w) hs (Sum.inl i) (Sum.inl i')
    have h2 : ‖(if s (Sum.inl i) = s (Sum.inl i') then
        eightSite_c a E δ (s (Sum.inl i)) + -Complex.I else 0)‖ ≤ 7 := by
      split_ifs
      · simp only [eightSite_c]
        have hai := haP i
        have ha0 := ha (s (Sum.inl i))
        calc ‖-(E : ℂ) - Complex.I * ((a (s (Sum.inl i)) + δ : ℝ) : ℂ) + -Complex.I‖
            ≤ ‖-(E : ℂ)‖ + ‖Complex.I * ((a (s (Sum.inl i)) + δ : ℝ) : ℂ)‖ + ‖-Complex.I‖ :=
              (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
          _ = |E| + (a (s (Sum.inl i)) + δ) + 1 := by
              have hp : 0 ≤ a (s (Sum.inl i)) + δ := by linarith
              rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, norm_neg,
                Complex.norm_I]
          _ ≤ 7 := by linarith
      · simp
    linarith
  · simp only [eightSite_N, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    linarith [eight_H0_C_le (w := w) hs (Sum.inl i) (Sum.inr l)]
  · simp only [eightSite_N, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    calc ‖∑ l, eightSite_G s w a E δ m l *
          ((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl i')) : ℝ) : ℂ)‖
        ≤ ∑ _l : Fin 6, (1 : ℝ) * 4 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (eight_G_le ha hδ m l) (eight_H0_C_le hs _ _) (norm_nonneg _)
            zero_le_one
      _ ≤ 24 * (1 + ‖ξ‖) := by simp; linarith
  · simp only [eightSite_N, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    have hξl : |ξ l| ≤ ‖ξ‖ := by
      have := norm_le_pi_norm ξ l; rwa [Real.norm_eq_abs] at this
    calc ‖(if m = l then (1 : ℂ) else 0) + eightSite_G s w a E δ m l * ((ξ l : ℂ) + Complex.I)‖
        ≤ 1 + 1 * (|ξ l| + 1) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · split_ifs <;> simp
          · rw [norm_mul]
            refine mul_le_mul (eight_G_le ha hδ m l) ?_ (norm_nonneg _) zero_le_one
            refine (norm_add_le _ _).trans ?_
            simp
      _ ≤ 24 * (1 + ‖ξ‖) := by linarith

/-- The cofactors of `eightSite_N ξ` are at most `8! (24(1 + ‖ξ‖))⁷`. -/
private theorem eight_adj_le (hs : Function.Injective s) (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hE : |E| ≤ 4) (haP : ∀ i, a (s (Sum.inl i)) ≤ 1) (ξ : Fin 6 → ℝ)
    (i j : Fin 2 ⊕ Fin 6) :
    ‖(eightSite_N s w a E δ (fun l => (ξ l : ℂ))).adjugate i j‖ ≤
      40320 * (24 * (1 + ‖ξ‖)) ^ 7 := by
  rw [Matrix.adjugate_apply]
  have hK : 0 ≤ 24 * (1 + ‖ξ‖) := by positivity
  have h := eight_det_le ((eightSite_N s w a E δ (fun l => (ξ l : ℂ))).updateRow j
    (Pi.single i 1)) (fun r => if r = j then 1 else 24 * (1 + ‖ξ‖)) fun r c => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]; split_ifs <;> simp
      · exact eight_N_entry hs ha hδ hδ1 hE haP ξ r c
  refine h.trans (le_of_eq ?_)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl, one_mul,
    Finset.prod_congr rfl (g := fun _ => 24 * (1 + ‖ξ‖)) fun r hr =>
      ite_eq_right (Finset.ne_of_mem_erase hr),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [Nat.factorial]

/-- The residual of the trial vector `h = (T - iI)⁻¹ f` on the eight sites. -/
def eightSite_res (s : Fin 2 ⊕ Fin 6 → Site N) (w : Site N → ℝ) (ζ : Fin 6 → ℂ)
    (h : Site N → ℂ) : Fin 2 ⊕ Fin 6 → ℂ :=
  Sum.elim (fun i => ∑ l, ((eightSite_H0 s w (s (Sum.inl i)) (s (Sum.inr l)) : ℝ) : ℂ) *
      h (s (Sum.inr l)))
    (fun l => (ζ l + Complex.I) * h (s (Sum.inr l)))

private theorem eight_h_pair (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) {f : Site N → ℂ}
    (hf : ∀ i, f (s i) = 0) (i : Fin 2) :
    ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ f) (s (Sum.inl i)) = 0 := by
  set h := (eightSite_Kflat s w a E δ)⁻¹ *ᵥ f
  have hdet := eight_Kflat_det (s := s) (w := w) (E := E) ha hδ
  have hKh := congrFun (eight_inv_mulVec hdet f) (s (Sum.inl i))
  rw [hf] at hKh
  have hrow : (eightSite_Kflat s w a E δ *ᵥ h) (s (Sum.inl i)) =
      (eightSite_c a E δ (s (Sum.inl i)) + eightSite_ext s (fun _ => -Complex.I) (s (Sum.inl i))) *
        h (s (Sum.inl i)) := by
    simp only [Matrix.mulVec, dotProduct, eight_Kflat_apply, eightSite_Hflat, Matrix.of_apply]
    have hP : (s (Sum.inl i) = s (Sum.inl 0) ∨ s (Sum.inl i) = s (Sum.inl 1)) := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    simp only [hP, true_or, ite_true, Complex.ofReal_zero, zero_add, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
  rw [hrow] at hKh
  rcases mul_eq_zero.mp hKh with h0 | h0
  · exfalso
    have := congrArg Complex.im h0
    rw [Complex.add_im, eight_c_im, eight_ext_im] at this
    have hs0 : ∑ j, (if s j = s (Sum.inl i) then (-Complex.I).im else 0) ≤ 0 :=
      Finset.sum_nonpos fun j _ => by split_ifs <;> simp
    simp at this hs0
    linarith [ha (s (Sum.inl i))]
  · exact h0

/-- `𝒦 h = f + R` with `R` the residual on the eight sites. -/
private theorem eight_res_eq (hs : Function.Injective s)
    (hnb : ∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0)
    (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) {f : Site N → ℂ} (hf : ∀ i, f (s i) = 0) (ζ : Fin 6 → ℂ) :
    eightSite_K s w a E δ (Sum.elim (fun _ => -Complex.I) ζ) *ᵥ
        ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ f) =
      f + eightSite_ext s (eightSite_res s w ζ ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ f)) := by
  set h := (eightSite_Kflat s w a E δ)⁻¹ *ᵥ f with hh
  set q : Fin 2 ⊕ Fin 6 → ℂ := Sum.elim (fun _ => -Complex.I) ζ
  have hdet := eight_Kflat_det (s := s) (w := w) (E := E) ha hδ
  have hp : ∀ i, h (s (Sum.inl i)) = 0 := eight_h_pair (w := w) (E := E) ha hδ hf
  have hflat : eightSite_flat s h = h := by
    funext k
    simp only [eightSite_flat]
    split_ifs with hk
    · rcases hk with rfl | rfl
      · exact (hp 0).symm
      · exact (hp 1).symm
    · rfl
  have hT := eight_flat_eq (w := w) (a := a) (E := E) (δ := δ) hs hnb q h
  rw [hflat, eight_inv_mulVec hdet] at hT
  have hρ : eightSite_rho s w q h = (eightSite_res s w ζ h) ∘ Sum.inr := by
    funext l
    simp [eightSite_rho, eightSite_res, q, hp]
  funext k
  by_cases hk : k = s (Sum.inl 0) ∨ k = s (Sum.inl 1)
  · have hk' : ∃ i, k = s (Sum.inl i) := by
      rcases hk with hk | hk
      · exact ⟨0, hk⟩
      · exact ⟨1, hk⟩
    obtain ⟨i, rfl⟩ := hk'
    rw [eight_rowP hs hnb q h i, Pi.add_apply, hf, zero_add, eight_ext_apply hs]
    simp only [hp, mul_zero, Finset.sum_const_zero, zero_add, eightSite_res, Sum.elim_inl]
  · have h1 := congrFun hT k
    have h2 := congrFun (eight_flat_ext hs (eightSite_res s w ζ h)) k
    simp only [eightSite_flat, hk, ite_false] at h1 h2
    rw [Pi.sub_apply, hρ] at h1
    rw [Pi.add_apply, h2, h1]
    simp only [eightSite_flat, hk, ite_false]
    ring

private theorem eight_res_vecSq (hs : Function.Injective s) (ξ : Fin 6 → ℝ) (h : Site N → ℂ) :
    vecSq (eightSite_res s w (fun l => (ξ l : ℂ)) h) ≤
      193 * (1 + ‖ξ‖) ^ 2 * vecSq (fun l => h (s (Sum.inr l))) := by
  set z : Fin 6 → ℂ := fun l => h (s (Sum.inr l))
  have hB : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hz := eight_vecSq_nonneg z
  have e : vecSq (eightSite_res s w (fun l => (ξ l : ℂ)) h) =
      (∑ i : Fin 2, ‖eightSite_res s w (fun l => (ξ l : ℂ)) h (Sum.inl i)‖ ^ 2) +
        ∑ l : Fin 6, ‖eightSite_res s w (fun l => (ξ l : ℂ)) h (Sum.inr l)‖ ^ 2 := by
    unfold vecSq; rw [Fintype.sum_sum_type]
  rw [e]
  have h1 : ∀ i : Fin 2, ‖eightSite_res s w (fun l => (ξ l : ℂ)) h (Sum.inl i)‖ ^ 2 ≤
      96 * vecSq z := by
    intro i
    simp only [eightSite_res, Sum.elim_inl]
    exact (eight_cs_sum _ z).trans (mul_le_mul_of_nonneg_right
      (eight_vecSq_le_six fun l => eight_H0_C_le hs _ _) (eight_vecSq_nonneg z))
  have h2 : ∀ l : Fin 6, ‖eightSite_res s w (fun l => (ξ l : ℂ)) h (Sum.inr l)‖ ^ 2 ≤
      (1 + ‖ξ‖) ^ 2 * ‖z l‖ ^ 2 := by
    intro l
    simp only [eightSite_res, Sum.elim_inr, norm_mul]
    rw [mul_pow]
    gcongr
    refine (norm_add_le _ _).trans ?_
    have := norm_le_pi_norm ξ l
    simp only [Complex.norm_real, Complex.norm_I] at this ⊢
    linarith
  calc (∑ i : Fin 2, ‖eightSite_res s w (fun l => (ξ l : ℂ)) h (Sum.inl i)‖ ^ 2) +
        ∑ l : Fin 6, ‖eightSite_res s w (fun l => (ξ l : ℂ)) h (Sum.inr l)‖ ^ 2
      ≤ (∑ _i : Fin 2, 96 * vecSq z) + ∑ l : Fin 6, (1 + ‖ξ‖) ^ 2 * ‖z l‖ ^ 2 :=
        add_le_add (Finset.sum_le_sum fun i _ => h1 i) (Finset.sum_le_sum fun l _ => h2 l)
    _ = 192 * vecSq z + (1 + ‖ξ‖) ^ 2 * vecSq z := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        simp only [vecSq]
        push_cast
        ring
    _ ≤ 193 * (1 + ‖ξ‖) ^ 2 * vecSq z := by
        have hB2 : 1 ≤ (1 + ‖ξ‖) ^ 2 := one_le_pow₀ hB
        nlinarith [mul_le_mul_of_nonneg_right hB2 hz]

private theorem eight_G_apply (q : Fin 6 → ℂ) (m : Fin 6) :
    ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ eightSite_ext s (Sum.elim (fun _ => 0) q)) (s (Sum.inr m)) =
      (eightSite_G s w a E δ *ᵥ q) m := by
  rw [eight_mulVec_ext]
  simp [eightSite_G, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private theorem eight_sqrt_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  abs_le_of_sq_le_sq' h hy |>.2

/-- The two bounds on `u = (𝒦⁻¹ f)|_{x,y}` of §39.3.2: `‖u‖² ≤ ‖R‖²/δ` and
`|det 𝒩| ‖u‖² ≤ 8 · 8! (24(1 + ‖ξ‖))⁷ ‖R‖²`. -/
private theorem eight_u_bounds (hs : Function.Injective s)
    (hnb : ∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0)
    (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE : |E| ≤ 4)
    (haP : ∀ i, a (s (Sum.inl i)) ≤ 1) {f : Site N → ℂ} (hf : ∀ i, f (s i) = 0) (ξ : Fin 6 → ℝ) :
    let u : Fin 2 → ℂ := fun i => ((eightSite_K s w a E δ
      (Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f) (s (Sum.inl i))
    let R := eightSite_res s w (fun l => (ξ l : ℂ)) ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ f)
    δ * vecSq u ≤ vecSq R ∧
      ‖(eightSite_N s w a E δ fun l => (ξ l : ℂ)).det‖ * vecSq u ≤
        8 * (40320 * (24 * (1 + ‖ξ‖)) ^ 7) * vecSq R := by
  intro u R
  set ζ : Fin 6 → ℂ := fun l => (ξ l : ℂ)
  set q : Fin 2 ⊕ Fin 6 → ℂ := Sum.elim (fun _ => -Complex.I) ζ with hq
  set 𝒦 := eightSite_K s w a E δ q
  have hd : 𝒦.det ≠ 0 := eight_K_det' ha hδ (fun l => by simp [ζ])
  set h := (eightSite_Kflat s w a E δ)⁻¹ *ᵥ f
  have hp : ∀ i, h (s (Sum.inl i)) = 0 := eight_h_pair (w := w) (E := E) ha hδ hf
  set r := eightSite_ext s R
  have hKh : 𝒦 *ᵥ h = f + r := eight_res_eq hs hnb ha hδ hf ζ
  set e := 𝒦⁻¹ *ᵥ r
  have hKe : 𝒦 *ᵥ e = r := eight_inv_mulVec hd r
  have hinvf : 𝒦⁻¹ *ᵥ f = h - e := by
    have : f = 𝒦 *ᵥ h - r := by rw [hKh]; abel
    rw [this, Matrix.mulVec_sub, eight_mulVec_inv hd]
  have hu : vecSq u = ∑ i : Fin 2, ‖e (s (Sum.inl i))‖ ^ 2 := by
    unfold vecSq
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖(𝒦⁻¹ *ᵥ f) (s (Sum.inl i))‖ ^ 2 = _
    rw [hinvf, Pi.sub_apply, hp, zero_sub, norm_neg]
  have hW : δ * vecSq e + vecSq u ≤ ‖star e ⬝ᵥ r‖ := by
    have h1 := eight_K_ward (s := s) (w := w) (E := E) (δ := δ) ha q e
    rw [hKe] at h1
    have h2 : ∑ j, -(q j).im * ‖e (s j)‖ ^ 2 = vecSq u := by
      rw [hu, Fintype.sum_sum_type]
      simp [hq, ζ]
    rw [h2] at h1
    exact h1.trans (neg_le_abs _ |>.trans (Complex.abs_im_le_norm _))
  have hr : vecSq r = vecSq R := eight_vecSq_ext hs R
  have hu0 := eight_vecSq_nonneg u
  have he0 := eight_vecSq_nonneg e
  have hR0 := eight_vecSq_nonneg R
  have hcs := eight_cs e r
  rw [hr] at hcs
  have hde : 0 ≤ δ * vecSq e := mul_nonneg hδ.le he0
  have hue : vecSq u ≤ ‖star e ⬝ᵥ r‖ := by linarith
  constructor
  · have h1 : δ ^ 2 * vecSq e ≤ vecSq R := by
      rw [← hr]; exact eight_ward_sq hδ (by linarith)
    have h2 : vecSq u ^ 2 ≤ vecSq e * vecSq R :=
      (pow_le_pow_left₀ hu0 (by linarith) 2).trans hcs
    refine eight_sqrt_le hR0 ?_
    have : (δ * vecSq u) ^ 2 ≤ δ ^ 2 * (vecSq e * vecSq R) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  · set A : ℝ := 40320 * (24 * (1 + ‖ξ‖)) ^ 7
    set 𝒩 := eightSite_N s w a E δ ζ
    have hA : ∀ i j, ‖𝒩.adjugate i j‖ ≤ A := eight_adj_le hs ha hδ hδ1 hE haP ξ
    have hA0 : 0 ≤ A := by positivity
    set v := e ∘ s
    have hNv : 𝒩 *ᵥ v = Sum.elim (R ∘ Sum.inl) (eightSite_G s w a E δ *ᵥ (R ∘ Sum.inr)) := by
      rw [eight_N_mulVec hs hnb ha hδ ζ e, hKe, eight_flat_ext hs]
      congr 1
      · funext i; exact eight_ext_apply hs R _
      · funext m; exact eight_G_apply _ m
    have hb : vecSq (𝒩 *ᵥ v) ≤ vecSq R := by
      rw [hNv]
      have hG := eight_G_contr (s := s) (w := w) (E := E) ha hδ (R ∘ Sum.inr)
      unfold vecSq at hG ⊢
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hG ⊢
      linarith
    have hadj : vecSq (𝒩.adjugate *ᵥ (𝒩 *ᵥ v)) ≤ 64 * A ^ 2 * vecSq R := by
      refine (eight_mulVec_le _ _).trans ?_
      have hsum : ∑ i, ∑ j, ‖𝒩.adjugate i j‖ ^ 2 ≤ 64 * A ^ 2 := by
        calc ∑ i, ∑ j, ‖𝒩.adjugate i j‖ ^ 2 ≤ ∑ _i : Fin 2 ⊕ Fin 6, ∑ _j : Fin 2 ⊕ Fin 6, A ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
          _ = 64 * A ^ 2 := by simp; ring
      exact mul_le_mul hsum hb (eight_vecSq_nonneg _) (by positivity)
    have hdv : star (𝒩.det • v) ⬝ᵥ R = star 𝒩.det * (star e ⬝ᵥ r) := by
      rw [eight_dot_ext, star_smul, smul_dotProduct, smul_eq_mul]
      rfl
    have hkey : (‖𝒩.det‖ * ‖star e ⬝ᵥ r‖) ^ 2 ≤ (8 * A * vecSq R) ^ 2 := by
      have h1 := eight_cs (𝒩.det • v) R
      rw [hdv, norm_mul, norm_star, eight_adj_mulVec] at h1
      calc (‖𝒩.det‖ * ‖star e ⬝ᵥ r‖) ^ 2 ≤ 64 * A ^ 2 * vecSq R * vecSq R :=
            h1.trans (mul_le_mul_of_nonneg_right hadj hR0)
        _ = (8 * A * vecSq R) ^ 2 := by ring
    have := eight_sqrt_le (by positivity) hkey
    calc ‖𝒩.det‖ * vecSq u ≤ ‖𝒩.det‖ * ‖star e ⬝ᵥ r‖ :=
          mul_le_mul_of_nonneg_left hue (norm_nonneg _)
      _ ≤ 8 * A * vecSq R := this
      _ = _ := by ring

private theorem eight_hop_sq (j : Site N) : ∑ k, (hopping N j k).re ^ 2 ≤ 16 := by
  have h1 : ∑ k, ((hopping N j k).re : ℂ) * 1 = 4 := by
    rw [eight_hop_sum]; norm_num
  have h2 : ∑ k, (hopping N j k).re = 4 := by
    have := congrArg Complex.re h1
    simpa [Complex.re_sum] using this
  calc ∑ k, (hopping N j k).re ^ 2 ≤ ∑ k, 4 * (hopping N j k).re :=
        Finset.sum_le_sum fun k _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (eight_hop_le j k) (eight_hop_nonneg j k)
    _ = 16 := by rw [← Finset.mul_sum, h2]; norm_num

private theorem eight_K_trans (q : Fin 2 ⊕ Fin 6 → ℂ) :
    (eightSite_K s w a E δ q)ᵀ = eightSite_K s w a E δ q := by
  ext j k
  rw [Matrix.transpose_apply, eight_K_apply, eight_K_apply, eight_H0_symm k j]
  by_cases h : j = k
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The rows of `𝒦` at the pair: `|(𝒦 g)(x)|² ≤ 130 ‖g‖²`. -/
private theorem eight_K_row (hs : Function.Injective s) (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hE : |E| ≤ 4) (haP : ∀ i, a (s (Sum.inl i)) ≤ 1) {q : Fin 2 ⊕ Fin 6 → ℂ}
    (hq : ∀ i, q (Sum.inl i) = -Complex.I) (g : Site N → ℂ) (i : Fin 2) :
    ‖(eightSite_K s w a E δ q *ᵥ g) (s (Sum.inl i))‖ ^ 2 ≤ 130 * vecSq g := by
  set j := s (Sum.inl i)
  have hsplit : (eightSite_K s w a E δ q *ᵥ g) j = (∑ k, ((hopping N j k).re : ℂ) * g k) +
      (eightSite_c a E δ j + -Complex.I) * g j := by
    simp only [Matrix.mulVec, dotProduct, eight_K_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [eight_ext_apply hs, hq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eight_H0_apply]
    by_cases hk : j = k
    · subst hk; rw [ite_eq_left rfl, hs.extend_apply]; simp
    · rw [ite_eq_right hk, add_zero]
  have h1 : ‖∑ k, ((hopping N j k).re : ℂ) * g k‖ ^ 2 ≤ 16 * vecSq g := by
    refine (eight_cs_sum _ g).trans (mul_le_mul_of_nonneg_right ?_ (eight_vecSq_nonneg g))
    simpa [Complex.norm_real] using eight_hop_sq j
  have hc : ‖eightSite_c a E δ j + -Complex.I‖ ≤ 7 := by
    simp only [eightSite_c]
    have hai := haP i
    have ha0 := ha j
    calc ‖-(E : ℂ) - Complex.I * ((a j + δ : ℝ) : ℂ) + -Complex.I‖
        ≤ ‖-(E : ℂ)‖ + ‖Complex.I * ((a j + δ : ℝ) : ℂ)‖ + ‖-Complex.I‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ = |E| + (a j + δ) + 1 := by
          have hp : 0 ≤ a j + δ := by linarith
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, norm_neg, Complex.norm_I]
      _ ≤ 7 := by linarith
  have hgj : ‖g j‖ ^ 2 ≤ vecSq g :=
    Finset.single_le_sum (f := fun k => ‖g k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ‖(eightSite_c a E δ j + -Complex.I) * g j‖ ^ 2 ≤ 49 * vecSq g := by
    rw [norm_mul, mul_pow]
    calc ‖eightSite_c a E δ j + -Complex.I‖ ^ 2 * ‖g j‖ ^ 2 ≤ 7 ^ 2 * vecSq g :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc 2) hgj (sq_nonneg _) (by norm_num)
      _ = 49 * vecSq g := by norm_num
  rw [hsplit]
  have h4 := eight_norm_add_sq (∑ k, ((hopping N j k).re : ℂ) * g k)
    ((eightSite_c a E δ j + -Complex.I) * g j)
  linarith

/-- The `2 × 2` block `F = 𝒦⁻¹|_{x,y}`. -/
def eightSite_F (s : Fin 2 ⊕ Fin 6 → Site N) (w a : Site N → ℝ) (E δ : ℝ) (ξ : Fin 6 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (eightSite_K s w a E δ
    (Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ)))⁻¹ (s (Sum.inl i)) (s (Sum.inl j))

/-- `S = 1 + 2iF` is symmetric and `‖Sv‖² ≤ (1 - δ/65)‖v‖²`. -/
private theorem eight_S (hs : Function.Injective s) (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hE : |E| ≤ 4) (haP : ∀ i, a (s (Sum.inl i)) ≤ 1) (ξ : Fin 6 → ℝ) :
    (1 + (2 * Complex.I) • eightSite_F s w a E δ ξ)ᵀ =
        1 + (2 * Complex.I) • eightSite_F s w a E δ ξ ∧
      ∀ v, δ / 65 * vecSq v ≤
        vecSq v - vecSq ((1 + (2 * Complex.I) • eightSite_F s w a E δ ξ) *ᵥ v) := by
  set q : Fin 2 ⊕ Fin 6 → ℂ := Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ) with hq
  set 𝒦 := eightSite_K s w a E δ q
  have hd : 𝒦.det ≠ 0 := eight_K_det' ha hδ (fun l => by simp)
  constructor
  · have hT : 𝒦⁻¹ᵀ = 𝒦⁻¹ := by rw [Matrix.transpose_nonsing_inv, eight_K_trans]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
    congr 2
    ext i j
    simp only [Matrix.transpose_apply, eightSite_F, Matrix.of_apply]
    exact congrFun (congrFun hT (s (Sum.inl i))) (s (Sum.inl j))
  · intro v
    set g := 𝒦⁻¹ *ᵥ eightSite_ext s (Sum.elim v fun _ => 0)
    have hKg : 𝒦 *ᵥ g = eightSite_ext s (Sum.elim v fun _ => 0) := eight_inv_mulVec hd _
    have hFv : ∀ i, (eightSite_F s w a E δ ξ *ᵥ v) i = g (s (Sum.inl i)) := by
      intro i
      simp only [g, eight_mulVec_ext, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.mulVec, dotProduct, eightSite_F, Matrix.of_apply]
      rfl
    have hW := eight_K_ward (s := s) (w := w) (E := E) (δ := δ) ha q g
    rw [hKg, eight_dot_ext] at hW
    have hq1 : ∑ j, -(q j).im * ‖g (s j)‖ ^ 2 = ∑ i : Fin 2, ‖g (s (Sum.inl i))‖ ^ 2 := by
      rw [Fintype.sum_sum_type]; simp [hq]
    rw [hq1] at hW
    have hsum : (∑ j, star (g (s j)) * (Sum.elim v fun _ => 0) j) =
        ∑ i : Fin 2, star (g (s (Sum.inl i))) * v i := by
      rw [Fintype.sum_sum_type]; simp
    rw [hsum] at hW
    have hSv : vecSq ((1 + (2 * Complex.I) • eightSite_F s w a E δ ξ) *ᵥ v) =
        vecSq v + 4 * (∑ i : Fin 2, ‖g (s (Sum.inl i))‖ ^ 2) +
          4 * (∑ i : Fin 2, star (g (s (Sum.inl i))) * v i).im := by
      simp only [vecSq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hFv, Complex.im_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hv : vecSq v ≤ 260 * vecSq g := by
      have hrow : ∀ i, ‖v i‖ ^ 2 ≤ 130 * vecSq g := by
        intro i
        have := eight_K_row (w := w) hs ha hδ hδ1 hE haP (q := q) (fun _ => rfl) g i
        rwa [hKg, eight_ext_apply hs] at this
      unfold vecSq
      rw [Fin.sum_univ_two]
      have := hrow 0
      have := hrow 1
      unfold vecSq at *
      linarith
    rw [hSv]
    nlinarith [eight_vecSq_nonneg g, eight_vecSq_nonneg v]

private theorem eight_K_sub (q q' : Fin 2 ⊕ Fin 6 → ℂ)
    (g : Site N → ℂ) : eightSite_K s w a E δ q *ᵥ g =
      eightSite_K s w a E δ q' *ᵥ g + eightSite_ext s (fun j => (q j - q' j) * g (s j)) := by
  have hK : ∀ q, eightSite_K s w a E δ q *ᵥ g =
      (eightSite_H0 s w).map (fun t => (t : ℂ)) *ᵥ g +
        fun k => (eightSite_c a E δ k + eightSite_ext s q k) * g k := by
    intro q
    rw [eightSite_K, eightSite_dmat, Matrix.add_mulVec]
    congr 1
    funext k
    rw [Matrix.mulVec_diagonal]
    rfl
  rw [hK, hK]
  funext k
  have : eightSite_ext s (fun j => (q j - q' j) * g (s j)) k =
      (eightSite_ext s q k - eightSite_ext s q' k) * g k := by
    simp only [eightSite_ext, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [h]
    · simp
  simp only [Pi.add_apply, this]
  ring

/-- For `X ∈ ℝ²`, `ψ = (Ĥ - E - iD - iδ)⁻¹ f` on the pair is `twoPhaseV S u` at the phases
`π - 2 arctan X_i`, §39.3.2. -/
private theorem eight_psi_twoPhase (hs : Function.Injective s) (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hE : |E| ≤ 4) (haP : ∀ i, a (s (Sum.inl i)) ≤ 1) (f : Site N → ℂ)
    (ξ : Fin 6 → ℝ) (X : Fin 2 → ℝ) :
    twoPhaseV (1 + (2 * Complex.I) • eightSite_F s w a E δ ξ)
        (fun i => ((eightSite_K s w a E δ
          (Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f) (s (Sum.inl i)))
        (Real.pi - 2 * Real.arctan (X 0)) (Real.pi - 2 * Real.arctan (X 1)) =
      fun i => ((eightSite_K s w a E δ
        (Sum.elim (fun i => (X i : ℂ)) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f) (s (Sum.inl i)) := by
  obtain ⟨_, hS⟩ := eight_S (w := w) hs ha hδ hδ1 hE haP ξ
  refine eight_twoPhaseV rfl X (eight_unit (by positivity) hS _ _) ?_
  set q : Fin 2 ⊕ Fin 6 → ℂ := Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ)
  set qX : Fin 2 ⊕ Fin 6 → ℂ := Sum.elim (fun i => (X i : ℂ)) fun l => (ξ l : ℂ)
  set 𝒦 := eightSite_K s w a E δ q
  have hd : 𝒦.det ≠ 0 := eight_K_det' ha hδ (fun l => by simp)
  have hdX : (eightSite_K s w a E δ qX).det ≠ 0 :=
    eight_K_det ha hδ (by rintro (i | l) <;> simp [qX])
  set ψ := (eightSite_K s w a E δ qX)⁻¹ *ᵥ f
  have hKψ : eightSite_K s w a E δ qX *ᵥ ψ = f := eight_inv_mulVec hdX f
  set d : Fin 2 ⊕ Fin 6 → ℂ := Sum.elim (fun i => ((X i : ℂ) + Complex.I) * ψ (s (Sum.inl i)))
    fun _ => 0
  have hsub := eight_K_sub (s := s) (w := w) (a := a) (E := E) (δ := δ) qX q ψ
  have hd' : (fun j => (qX j - q j) * ψ (s j)) = d := by
    funext j; rcases j with i | l <;> simp [qX, q, d]
  rw [hKψ, hd'] at hsub
  have h1 : ψ = 𝒦⁻¹ *ᵥ f - 𝒦⁻¹ *ᵥ eightSite_ext s d := by
    rw [← Matrix.mulVec_sub, hsub, add_sub_cancel_right, eight_mulVec_inv hd]
  funext i
  have h2 := congrFun h1 (s (Sum.inl i))
  rw [Pi.sub_apply, eight_mulVec_ext] at h2
  simp only [Pi.add_apply]
  rw [h2]
  simp only [Fintype.sum_sum_type, d, Sum.elim_inl, Sum.elim_inr, mul_zero,
    Finset.sum_const_zero, add_zero, Matrix.mulVec, dotProduct, eightSite_F, Matrix.of_apply]
  ring

/-- `δ² ‖(Ĥ - E - iD - iδ + q)⁻¹ f‖² ≤ ‖f‖²` when `Im q ≤ 0`. -/
private theorem eight_psi_le (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) {q : Fin 2 ⊕ Fin 6 → ℂ}
    (hq : ∀ j, (q j).im ≤ 0) (f : Site N → ℂ) :
    δ ^ 2 * vecSq ((eightSite_K s w a E δ q)⁻¹ *ᵥ f) ≤ vecSq f := by
  have hd := eight_K_det (s := s) (w := w) (E := E) ha hδ hq
  set ψ := (eightSite_K s w a E δ q)⁻¹ *ᵥ f
  have h1 := eight_K_ward (s := s) (w := w) (E := E) (δ := δ) ha q ψ
  rw [eight_inv_mulVec hd] at h1
  have h2 : 0 ≤ ∑ j, -(q j).im * ‖ψ (s j)‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hq j]) (sq_nonneg _)
  exact eight_ward_sq hδ (by
    linarith [neg_le_abs (star ψ ⬝ᵥ f).im, Complex.abs_im_le_norm (star ψ ⬝ᵥ f)])

private theorem eight_im_le (a b : ℂ) {V : ℝ} (ha : ‖a‖ ^ 2 ≤ V) (hb : ‖b‖ ^ 2 ≤ V) :
    |(star a * b).im| ≤ V := by
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

private theorem eight_entry_le (g : Site N → ℂ) (k : Site N) : ‖g k‖ ^ 2 ≤ vecSq g :=
  Finset.single_le_sum (f := fun j => ‖g j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- The Cauchy average over the two potentials on the pair, §39.3.2:
`E_X |Im(ψ̄_x ψ_y)| ≤ M · 4π² E_{z,w}|Im(v̄₁v₂)|`. -/
private theorem eight_X_int (hs : Function.Injective s) (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hE : |E| ≤ 4) (haP : ∀ i, a (s (Sum.inl i)) ≤ 1) {M : ℝ} (hM : 1 ≤ M)
    (f : Site N → ℂ) (ξ : Fin 6 → ℝ) :
    ∫⁻ X : ℝ × ℝ, ENNReal.ofReal |(star (((eightSite_K s w a E δ
        (Sum.elim (fun i => ((![X.1, X.2] : Fin 2 → ℝ) i : ℂ)) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f)
          (s (Sum.inl 0))) * ((eightSite_K s w a E δ
        (Sum.elim (fun i => ((![X.1, X.2] : Fin 2 → ℝ) i : ℂ)) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f)
          (s (Sum.inl 1))).im|
        ∂((gaussianReal 0 (Real.toNNReal M⁻¹)).prod (gaussianReal 0 (Real.toNNReal M⁻¹))) ≤
      ENNReal.ofReal (M * (4 * Real.pi ^ 2 * twoPhaseMean
        (1 + (2 * Complex.I) • eightSite_F s w a E δ ξ)
        (fun i => ((eightSite_K s w a E δ
          (Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f) (s (Sum.inl i))))) := by
  set S := 1 + (2 * Complex.I) • eightSite_F s w a E δ ξ
  set u : Fin 2 → ℂ := fun i => ((eightSite_K s w a E δ
    (Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f) (s (Sum.inl i))
  set k : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal |(star (twoPhaseV S u p.1 p.2 0) * twoPhaseV S u p.1 p.2 1).im|
  have hk : Measurable k := (eight_tpm_meas S u).ennreal_ofReal
  have hX : ∀ X : Fin 2 → ℝ,
      twoPhaseV S u (Real.pi - 2 * Real.arctan (X 0)) (Real.pi - 2 * Real.arctan (X 1)) =
        fun i => ((eightSite_K s w a E δ
          (Sum.elim (fun i => (X i : ℂ)) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f) (s (Sum.inl i)) :=
    fun X => eight_psi_twoPhase hs ha hδ hδ1 hE haP f ξ X
  have hint : ∀ X : ℝ × ℝ, ENNReal.ofReal |(star (((eightSite_K s w a E δ
        (Sum.elim (fun i => ((![X.1, X.2] : Fin 2 → ℝ) i : ℂ)) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f)
          (s (Sum.inl 0))) * ((eightSite_K s w a E δ
        (Sum.elim (fun i => ((![X.1, X.2] : Fin 2 → ℝ) i : ℂ)) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f)
          (s (Sum.inl 1))).im| =
      k (Real.pi - 2 * Real.arctan X.1, Real.pi - 2 * Real.arctan X.2) := by
    intro X
    have := hX ![X.1, X.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    simp only [k, this]
  simp_rw [hint]
  refine (eight_gauss_arc2 hM k hk).trans (le_of_eq ?_)
  have hbd : ∀ θ ∈ Set.Ioo 0 (2 * Real.pi), ∀ φ ∈ Set.Ioo 0 (2 * Real.pi),
      |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im| ≤ vecSq f / δ ^ 2 := by
    intro θ hθ φ hφ
    rw [← eight_arc_image] at hθ hφ
    obtain ⟨X0, -, rfl⟩ := hθ
    obtain ⟨X1, -, rfl⟩ := hφ
    have := hX ![X0, X1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    rw [this]
    set ψ := (eightSite_K s w a E δ (Sum.elim (fun i => ((![X0, X1] : Fin 2 → ℝ) i : ℂ))
      fun l => (ξ l : ℂ)))⁻¹ *ᵥ f
    have hψ : vecSq ψ ≤ vecSq f / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact eight_psi_le ha hδ (by rintro (i | l) <;> simp) f
    exact eight_im_le _ _ ((eight_entry_le ψ _).trans hψ) ((eight_entry_le ψ _).trans hψ)
  rw [eight_tpm hbd, ← ENNReal.ofReal_mul (by linarith)]

/-- The pointwise bound of §39.3.2 at fixed neighbouring potentials `ξ` with `P₀(ξ) ≠ 0`:
`E_{z,w}|Im(v̄₁v₂)| ≲ 𝔩² (1 + ‖ξ‖)⁹ ‖h‖² min(2δ⁻³, |P₀(ξ)|⁻¹)`. -/
private theorem eight_tpm_bound (hs : Function.Injective s)
    (hnb : ∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0)
    (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE : |E| ≤ 4)
    (haP : ∀ i, a (s (Sum.inl i)) ≤ 1) {f : Site N → ℂ} (hf : ∀ i, f (s i) = 0)
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (htp : ∀ (S : Matrix (Fin 2) (Fin 2) ℂ) (ϑ : ℝ), Sᵀ = S → 0 < ϑ → ϑ ≤ 1 / 2 →
      (∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) → ∀ u : Fin 2 → ℂ,
        twoPhaseMean S u ≤ C₂ * vecSq u / ϑ ^ 2 ∧
          ‖S 0 1‖ * twoPhaseMean S u ≤ C₂ * vecSq u * (1 + Real.log ϑ⁻¹) ^ 2)
    (ξ : Fin 6 → ℝ)
    (hP : MvPolynomial.eval (fun l => (ξ l : ℂ)) (eightSite_P0 s w a E δ) ≠ 0) :
    twoPhaseMean (1 + (2 * Complex.I) • eightSite_F s w a E δ ξ)
        (fun i => ((eightSite_K s w a E δ
          (Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f) (s (Sum.inl i))) ≤
      C₂ * 4 * 40320 * 24 ^ 7 * (1 + Real.log (δ / 65)⁻¹) ^ 2 *
        (193 * (1 + ‖ξ‖) ^ 9 *
          vecSq (fun l => ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ f) (s (Sum.inr l)))) *
        min (2 / δ ^ 3)
          ‖MvPolynomial.eval (fun l => (ξ l : ℂ)) (eightSite_P0 s w a E δ)‖⁻¹ := by
  set S := 1 + (2 * Complex.I) • eightSite_F s w a E δ ξ with hSdef
  set u : Fin 2 → ℂ := fun i => ((eightSite_K s w a E δ
    (Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f) (s (Sum.inl i))
  set R := eightSite_res s w (fun l => (ξ l : ℂ)) ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ f)
  set ρ := vecSq (fun l => ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ f) (s (Sum.inr l)))
  set B := 1 + ‖ξ‖ with hB
  set P := MvPolynomial.eval (fun l => (ξ l : ℂ)) (eightSite_P0 s w a E δ)
  set L := 1 + Real.log (δ / 65)⁻¹ with hL
  set T := twoPhaseMean S u
  have hB1 : 1 ≤ B := by linarith [norm_nonneg ξ]
  obtain ⟨hT, hS⟩ := eight_S (w := w) hs ha hδ hδ1 hE haP ξ
  have hϑ : 0 < δ / 65 := by positivity
  obtain ⟨h1, h2⟩ := htp S (δ / 65) hT hϑ (by linarith) hS u
  obtain ⟨hu1, hu2⟩ := eight_u_bounds (w := w) hs hnb ha hδ hδ1 hE haP hf ξ
  have hR : vecSq R ≤ 193 * B ^ 2 * ρ := eight_res_vecSq hs ξ _
  have hcof := eight_cofactor (w := w) (a := a) (E := E) hs hnb ha hδ
    (ζ := fun l => (ξ l : ℂ)) (fun l => by simp)
  set D := (eightSite_N s w a E δ fun l => (ξ l : ℂ)).det
  set F01 := (eightSite_K s w a E δ (Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ)))⁻¹
    (s (Sum.inl 0)) (s (Sum.inl 1))
  have hS01 : ‖S 0 1‖ = 2 * ‖F01‖ := by
    simp [hSdef, eightSite_F, F01, Matrix.add_apply]
  have hPn : ‖P‖ = ‖D‖ * ‖F01‖ := by rw [← norm_mul]; exact congrArg _ hcof.symm
  have hPpos : 0 < ‖P‖ := norm_pos_iff.2 hP
  have hu0 := eight_vecSq_nonneg u
  have hR0 := eight_vecSq_nonneg R
  have hρ0 : 0 ≤ ρ := eight_vecSq_nonneg _
  have hT0 : 0 ≤ T := by
    simp only [T, twoPhaseMean]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity)
      fun θ _ => intervalIntegral.integral_nonneg (by positivity) fun φ _ => abs_nonneg _)
  have hL1 : 1 ≤ L := by
    have : 0 ≤ Real.log (δ / 65)⁻¹ := Real.log_nonneg (by
      rw [one_le_inv₀ hϑ]; linarith)
    linarith
  set K₀ := C₂ * 4 * 40320 * 24 ^ 7
  have hA : (8 : ℝ) * (40320 * (24 * B) ^ 7) * C₂ = 2 * K₀ * B ^ 7 := by
    simp only [K₀]; ring
  -- the bound through `|P₀|`
  have hTP : T ≤ K₀ * L ^ 2 * B ^ 7 * vecSq R * ‖P‖⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hPpos, hPn]
    have h3 : 2 * ‖F01‖ * T ≤ C₂ * vecSq u * L ^ 2 := by rw [← hS01]; exact h2
    have h4 : ‖D‖ * (2 * ‖F01‖ * T) ≤ ‖D‖ * (C₂ * vecSq u * L ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    have h5 : C₂ * L ^ 2 * (‖D‖ * vecSq u) ≤ C₂ * L ^ 2 * (8 * (40320 * (24 * B) ^ 7) * vecSq R) :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  -- the bound through `δ`
  have hTδ : T ≤ K₀ * L ^ 2 * B ^ 7 * vecSq R * (1 / δ ^ 3) := by
    have h3 : T ≤ C₂ * 4225 * vecSq R / δ ^ 3 := by
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : δ * vecSq u ≤ vecSq R := hu1
      have e : (δ / 65) ^ 2 = δ ^ 2 / 4225 := by ring
      rw [e]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ C₂ * δ ^ 3 * 4225)]
    have hc : C₂ * 4225 ≤ K₀ * L ^ 2 * B ^ 7 := by
      have : (1 : ℝ) ≤ L ^ 2 * B ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1)
        (one_le_pow₀ hB1)
      simp only [K₀]
      nlinarith
    calc T ≤ C₂ * 4225 * vecSq R / δ ^ 3 := h3
      _ = C₂ * 4225 * vecSq R * (1 / δ ^ 3) := by ring
      _ ≤ K₀ * L ^ 2 * B ^ 7 * vecSq R * (1 / δ ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hR0) (by positivity)
  have hmin : T ≤ K₀ * L ^ 2 * B ^ 7 * vecSq R * min (2 / δ ^ 3) ‖P‖⁻¹ := by
    have hX : 0 ≤ K₀ * L ^ 2 * B ^ 7 * vecSq R := by positivity
    rw [mul_min_of_nonneg _ _ hX]
    refine le_min (hTδ.trans (mul_le_mul_of_nonneg_left ?_ hX)) hTP
    rw [div_le_div_iff_of_pos_right (by positivity)]; norm_num
  refine hmin.trans ?_
  have hm0 : 0 ≤ min (2 / δ ^ 3) ‖P‖⁻¹ := le_min (by positivity) (by positivity)
  have : K₀ * L ^ 2 * B ^ 7 * vecSq R ≤ K₀ * L ^ 2 * (193 * B ^ 9 * ρ) := by
    have : B ^ 7 * vecSq R ≤ B ^ 7 * (193 * B ^ 2 * ρ) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    calc K₀ * L ^ 2 * B ^ 7 * vecSq R = K₀ * L ^ 2 * (B ^ 7 * vecSq R) := by ring
      _ ≤ K₀ * L ^ 2 * (B ^ 7 * (193 * B ^ 2 * ρ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = K₀ * L ^ 2 * (193 * B ^ 9 * ρ) := by ring
  exact mul_le_mul_of_nonneg_right this hm0

/-- The response on the six neighbours controls the trial vector: for `|ξ_l| ≤ 2`,
`‖h|_Z‖² ≤ 768 Σ_{z ∈ Q} |ψ'_z|²` with `ψ' = (Ĥ - E - iD - i𝟙_Q - iδ)⁻¹ f`, §39.3.2. -/
private theorem eight_rho_le (hs : Function.Injective s)
    (hnb : ∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0)
    (ha : ∀ k, 0 ≤ a k) (hδ : 0 < δ) {f : Site N → ℂ} (hf : ∀ i, f (s i) = 0)
    {q : Fin 2 ⊕ Fin 6 → ℂ} (hq : ∀ j, (q j).im ≤ 0) {ξ : Fin 6 → ℝ}
    (hqξ : ∀ l, q (Sum.inr l) = (ξ l : ℂ) - Complex.I) (hξ : ∀ l, |ξ l| ≤ 2) :
    vecSq (fun l => ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ f) (s (Sum.inr l))) ≤
      768 * ∑ j, ‖((eightSite_K s w a E δ q)⁻¹ *ᵥ f) (s j)‖ ^ 2 := by
  have hdq := eight_K_det (s := s) (w := w) (E := E) ha hδ hq
  have hdf := eight_Kflat_det (s := s) (w := w) (E := E) ha hδ
  set ψ := (eightSite_K s w a E δ q)⁻¹ *ᵥ f
  have hKψ : eightSite_K s w a E δ q *ᵥ ψ = f := eight_inv_mulVec hdq f
  have hT := eight_flat_eq (w := w) (a := a) (E := E) (δ := δ) hs hnb q ψ
  have hff : eightSite_flat s f = f := by
    funext k
    simp only [eightSite_flat]
    split_ifs with hk
    · rcases hk with rfl | rfl <;> exact (hf _).symm
    · rfl
  rw [hKψ, hff] at hT
  set ρ' := eightSite_rho s w q ψ
  have hfl : eightSite_flat s ψ = (eightSite_Kflat s w a E δ)⁻¹ *ᵥ f -
      (eightSite_Kflat s w a E δ)⁻¹ *ᵥ eightSite_ext s (Sum.elim (fun _ => 0) ρ') := by
    rw [← Matrix.mulVec_sub, ← hT, eight_mulVec_inv hdf]
  set Z : Fin 6 → ℂ := fun l => ψ (s (Sum.inr l))
  have hz : (fun l => ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ f) (s (Sum.inr l))) =
      Z + eightSite_G s w a E δ *ᵥ ρ' := by
    funext l
    have h1 := congrFun hfl (s (Sum.inr l))
    have hflz : eightSite_flat s ψ (s (Sum.inr l)) = ψ (s (Sum.inr l)) := by
      simp only [eightSite_flat]
      rw [ite_eq_right]
      rintro (h0 | h0) <;> exact absurd (hs h0) (by simp)
    rw [hflz, Pi.sub_apply, eight_G_apply] at h1
    simp only [Pi.add_apply, Z, h1]
    ring
  set Pp := ‖ψ (s (Sum.inl 0))‖ ^ 2 + ‖ψ (s (Sum.inl 1))‖ ^ 2
  have hρl : ∀ l, ‖ρ' l‖ ^ 2 ≤ 8 * ‖Z l‖ ^ 2 + 64 * Pp := by
    intro l
    have e : ρ' l = (ξ l : ℂ) * Z l +
        (((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl 0)) : ℝ) : ℂ) * ψ (s (Sum.inl 0)) +
          ((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl 1)) : ℝ) : ℂ) * ψ (s (Sum.inl 1))) := by
      simp only [ρ', eightSite_rho, hqξ, Fin.sum_univ_two, Z]
      ring
    have hH : ∀ i : Fin 2, ‖((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl i)) : ℝ) : ℂ) *
        ψ (s (Sum.inl i))‖ ^ 2 ≤ 16 * ‖ψ (s (Sum.inl i))‖ ^ 2 := by
      intro i
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by
        have := eight_H0_C_le (w := w) hs (Sum.inr l) (Sum.inl i)
        nlinarith [norm_nonneg ((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl i)) : ℝ) : ℂ)])
        (sq_nonneg _)
    have hξl : ‖(ξ l : ℂ) * Z l‖ ^ 2 ≤ 4 * ‖Z l‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have := hξ l
      have : ξ l ^ 2 ≤ 4 := by nlinarith [abs_nonneg (ξ l), sq_abs (ξ l)]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    rw [e]
    have h1 := eight_norm_add_sq ((ξ l : ℂ) * Z l)
      ((((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl 0)) : ℝ) : ℂ) * ψ (s (Sum.inl 0)) +
          ((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl 1)) : ℝ) : ℂ) * ψ (s (Sum.inl 1))))
    have h2 := eight_norm_add_sq
      (((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl 0)) : ℝ) : ℂ) * ψ (s (Sum.inl 0)))
      (((eightSite_H0 s w (s (Sum.inr l)) (s (Sum.inl 1)) : ℝ) : ℂ) * ψ (s (Sum.inl 1)))
    have := hH 0
    have := hH 1
    simp only [Pp]
    linarith
  have hρ : vecSq ρ' ≤ 8 * vecSq Z + 384 * Pp := by
    unfold vecSq
    calc ∑ l, ‖ρ' l‖ ^ 2 ≤ ∑ l, (8 * ‖Z l‖ ^ 2 + 64 * Pp) := Finset.sum_le_sum fun l _ => hρl l
      _ = 8 * (∑ l, ‖Z l‖ ^ 2) + 384 * Pp := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  have hG := eight_G_contr (s := s) (w := w) (E := E) ha hδ ρ'
  have hsum : ∑ j, ‖ψ (s j)‖ ^ 2 = Pp + vecSq Z := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]; rfl
  rw [hz, hsum]
  have := eight_vecSq_add Z (eightSite_G s w a E δ *ᵥ ρ')
  have hZ0 := eight_vecSq_nonneg Z
  have hP0 : 0 ≤ Pp := by positivity
  linarith

/-- `scatResolvent` at the potential `r` on the eight sites and `w` elsewhere, with absorption
`a + β 𝟙_Q`, is `(eightSite_K (r - iβ))⁻¹`. -/
private theorem eight_resolvent (hs : Function.Injective s) (r : Fin 2 ⊕ Fin 6 → ℝ) (β : ℝ)
    {a' : Site N → ℝ} (ha' : ∀ z, a' z = a z + if z ∈ Finset.univ.image s then β else 0) :
    scatResolvent (torusHam N (Function.extend s r w)) a' E δ =
      (eightSite_K s w a E δ fun j => (r j : ℂ) - Complex.I * β)⁻¹ := by
  rw [scatResolvent]
  congr 1
  ext j k
  rw [eight_K_apply, eight_H0_apply]
  simp only [torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true, mul_one, ha', eightSite_c]
    by_cases hj : ∃ i, s i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hs.extend_apply, hs.extend_apply, eight_ext_apply hs]
      have : s i ∈ Finset.univ.image s := Finset.mem_image_of_mem s (Finset.mem_univ i)
      simp only [this, ite_true]
      push_cast
      ring
    · push Not at hj
      rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hj i hi,
        Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hj i hi, eight_ext_notin _ hj]
      have : j ∉ Finset.univ.image s := by simpa using hj
      simp only [this, ite_false, add_zero]
      push_cast
      ring
  · simp [hjk]

/-- The parametrization of the sampled potential by the six neighbouring and the two pair
values. -/
def eightSite_Phi (s : Fin 2 ⊕ Fin 6 → Site N) (w : Site N → ℝ) (p : (Fin 6 → ℝ) × (ℝ × ℝ)) :
    Site N → ℝ :=
  Function.extend s (Sum.elim ![p.2.1, p.2.2] p.1) w

omit [NeZero N] in
private theorem eight_Phi_cont (hs : Function.Injective s) : Continuous (eightSite_Phi s w) := by
  refine continuous_pi fun z => ?_
  by_cases hz : ∃ j, s j = z
  · obtain ⟨j, rfl⟩ := hz
    have e : (fun p => eightSite_Phi s w p (s j)) =
        fun p : (Fin 6 → ℝ) × (ℝ × ℝ) => Sum.elim ![p.2.1, p.2.2] p.1 j := by
      funext p; exact hs.extend_apply _ _ _
    rw [e]
    rcases j with i | l
    · fin_cases i
      · exact continuous_snd.fst
      · exact continuous_snd.snd
    · exact (continuous_apply l).comp continuous_fst
  · have e : (fun p => eightSite_Phi s w p z) = fun _ => w z := by
      funext p; exact Function.extend_apply' _ _ _ hz
    rw [e]; exact continuous_const

/-- The sampling law is the image of six neighbouring and two pair Gaussians under
`eightSite_Phi`. -/
private theorem eight_measure (hs : Function.Injective s) (M : ℝ) :
    Measure.pi (fun z : Site N => if z ∈ Finset.univ.image s then
        gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w z)) =
      Measure.map (eightSite_Phi s w)
        ((Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹)).prod
          ((gaussianReal 0 (Real.toNNReal M⁻¹)).prod (gaussianReal 0 (Real.toNNReal M⁻¹)))) := by
  set γ := gaussianReal 0 (Real.toNNReal M⁻¹)
  have : ∀ z : Site N, SigmaFinite (if z ∈ Finset.univ.image s then γ else Measure.dirac (w z)) :=
    fun z => by split_ifs <;> infer_instance
  refine Measure.pi_eq fun A hA => ?_
  rw [Measure.map_apply (eight_Phi_cont hs).measurable (MeasurableSet.univ_pi hA)]
  have hsplit : ∏ z, (if z ∈ Finset.univ.image s then γ else Measure.dirac (w z)) (A z) =
      (∏ j, γ (A (s j))) * ∏ z ∈ (Finset.univ.image s)ᶜ, Measure.dirac (w z) (A z) := by
    have e1 : ∏ z ∈ Finset.univ.image s,
        (if z ∈ Finset.univ.image s then γ else Measure.dirac (w z)) (A z) =
          ∏ j, γ (A (s j)) := by
      rw [Finset.prod_image (fun i _ j _ h => hs h)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [ite_eq_left (Finset.mem_image_of_mem s (Finset.mem_univ j))]
    have e2 : ∏ z ∈ (Finset.univ.image s)ᶜ,
        (if z ∈ Finset.univ.image s then γ else Measure.dirac (w z)) (A z) =
          ∏ z ∈ (Finset.univ.image s)ᶜ, Measure.dirac (w z) (A z) := by
      refine Finset.prod_congr rfl fun z hz => ?_
      rw [ite_eq_right (Finset.mem_compl.1 hz)]
    rw [← Finset.prod_mul_prod_compl (Finset.univ.image s), e1, e2]
  rw [hsplit]
  by_cases hw : ∀ z, (∀ j, s j ≠ z) → w z ∈ A z
  · have hpre : eightSite_Phi s w ⁻¹' Set.univ.pi A =
        (Set.univ.pi fun l => A (s (Sum.inr l))) ×ˢ (A (s (Sum.inl 0)) ×ˢ A (s (Sum.inl 1))) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, eightSite_Phi]
      constructor
      · intro h
        refine ⟨fun l => ?_, ?_, ?_⟩
        · have := h (s (Sum.inr l)); rwa [hs.extend_apply] at this
        · have := h (s (Sum.inl 0)); rwa [hs.extend_apply] at this
        · have := h (s (Sum.inl 1)); rwa [hs.extend_apply] at this
      · rintro ⟨h1, h2, h3⟩ z
        by_cases hz : ∃ j, s j = z
        · obtain ⟨j, rfl⟩ := hz
          rw [hs.extend_apply]
          rcases j with i | l
          · fin_cases i
            · exact h2
            · exact h3
          · exact h1 l
        · push Not at hz
          rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hz j hj]
          exact hw z hz
    have hcompl : ∏ z ∈ (Finset.univ.image s)ᶜ, Measure.dirac (w z) (A z) = 1 := by
      refine Finset.prod_eq_one fun z hz => ?_
      have hz' : ∀ j, s j ≠ z := by
        intro j hj; apply Finset.mem_compl.1 hz; rw [← hj]
        exact Finset.mem_image_of_mem s (Finset.mem_univ j)
      rw [Measure.dirac_apply' _ (hA z), Set.indicator_of_mem (hw z hz')]
      rfl
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, hcompl, mul_one,
      Fintype.prod_sum_type, Fin.prod_univ_two]
    ring
  · push Not at hw
    obtain ⟨z, hz, hwz⟩ := hw
    have hpre : eightSite_Phi s w ⁻¹' Set.univ.pi A = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨z, ?_⟩
      simp only [eightSite_Phi]
      rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hz j hj]
      exact hwz
    have hcompl : ∏ z ∈ (Finset.univ.image s)ᶜ, Measure.dirac (w z) (A z) = 0 := by
      refine Finset.prod_eq_zero (i := z) ?_ ?_
      · rw [Finset.mem_compl]
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact hz
      · rw [Measure.dirac_apply' _ (hA z), Set.indicator_of_notMem hwz]
    rw [hpre, measure_empty, hcompl, mul_zero]

private theorem eight_resolvent_meas (a' : Site N → ℝ) (E δ : ℝ) (f : Site N → ℂ) (z : Site N) :
    Measurable fun v : Site N → ℝ => (scatResolvent (torusHam N v) a' E δ *ᵥ f) z := by
  have hA : Continuous fun v : Site N → ℝ =>
      (torusHam N v).map (fun t => (t : ℂ)) - (E : ℂ) • 1 -
        Complex.I • Matrix.diagonal (fun x => ((a' x : ℝ) : ℂ)) - (Complex.I * δ) • 1 := by
    refine ((((Continuous.matrix_map ?_ Complex.continuous_ofReal).sub continuous_const).sub
      continuous_const).sub continuous_const)
    exact continuous_const.add (Continuous.matrix_diagonal continuous_id)
  simp only [scatResolvent, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ => (eight_meas_inv hA z k).mul measurable_const

/-- (39.12) for an injective labelling `s` of the eight sites with the pair `s (inl 0)`,
`s (inl 1)` adjacent and its neighbours among the eight sites. -/
private theorem eight_main (hs : Function.Injective s)
    (hnb : ∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0)
    (hxy : 1 ≤ (hopping N (s (Sum.inl 0)) (s (Sum.inl 1))).re)
    {C₂ C₆ : ℝ} (hC₂ : 0 < C₂) (hC₆ : 0 < C₆)
    (htp : ∀ (S : Matrix (Fin 2) (Fin 2) ℂ) (ϑ : ℝ), Sᵀ = S → 0 < ϑ → ϑ ≤ 1 / 2 →
      (∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) → ∀ u : Fin 2 → ℂ,
        twoPhaseMean S u ≤ C₂ * vecSq u / ϑ ^ 2 ∧
          ‖S 0 1‖ * twoPhaseMean S u ≤ C₂ * vecSq u * (1 + Real.log ϑ⁻¹) ^ 2)
    (hsg : ∀ M H : ℝ, 1 ≤ M → 2 ≤ H → ∀ P : MvPolynomial (Fin 6) ℂ,
      (∀ μ ∈ P.support, ∀ i, μ i ≤ 1) → (∃ μ, 1 / 92160 / (128 * 192 ^ 6) ≤ ‖P.coeff μ‖) →
        ∫ ξ, (1 + ‖ξ‖) ^ 9 * min H ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖⁻¹
            ∂(Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹)) ≤
          C₆ * M ^ 3 * (1 + Real.log H) ^ 6)
    {M : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE : |E| ≤ 4)
    (ha : ∀ z, 0 ≤ a z) (haQ : ∀ z ∈ Finset.univ.image s, a z ≤ 1)
    {f : Site N → ℂ} (hfQ : ∀ z ∈ Finset.univ.image s, f z = 0) :
    ∫ v, |(star ((scatResolvent (torusHam N v) a E δ *ᵥ f) (s (Sum.inl 0))) *
        (scatResolvent (torusHam N v) a E δ *ᵥ f) (s (Sum.inl 1))).im|
      ∂(Measure.pi fun z : Site N => if z ∈ Finset.univ.image s then
        gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w z)) ≤
    4 * Real.pi ^ 2 * (C₂ * 4 * 40320 * 24 ^ 7) * 65 ^ 2 * 193 * C₆ * 3 ^ 6 * 768 * (4 / 3) ^ 6 *
      M ^ 4 * (1 + Real.log δ⁻¹) ^ 8 *
      ∫ v, ∑ z ∈ Finset.univ.image s, ‖(scatResolvent (torusHam N v)
        (a + fun z => if z ∈ Finset.univ.image s then 1 else 0) E δ *ᵥ f) z‖ ^ 2
      ∂(Measure.pi fun z : Site N => if z ∈ Finset.univ.image s then
        gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w z)) := by
  set γ := gaussianReal 0 (Real.toNNReal M⁻¹)
  set μ := Measure.pi fun z : Site N => if z ∈ Finset.univ.image s then γ else Measure.dirac (w z)
  set P := (Measure.pi fun _ : Fin 6 => γ).prod (γ.prod γ)
  have hμ : μ = Measure.map (eightSite_Phi s w) P := eight_measure hs M
  have hΦ : Measurable (eightSite_Phi s w) := (eight_Phi_cont hs).measurable
  have hmemQ : ∀ j, s j ∈ Finset.univ.image s := fun j =>
    Finset.mem_image_of_mem s (Finset.mem_univ j)
  have hf : ∀ j, f (s j) = 0 := fun j => hfQ _ (hmemQ j)
  have haP : ∀ i, a (s (Sum.inl i)) ≤ 1 := fun i => haQ _ (hmemQ _)
  set ρ := vecSq (fun l => ((eightSite_Kflat s w a E δ)⁻¹ *ᵥ f) (s (Sum.inr l)))
  have hρ0 : 0 ≤ ρ := eight_vecSq_nonneg _
  set ℓ := 1 + Real.log δ⁻¹
  have hℓ : 1 ≤ ℓ := by
    have : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hδ]; exact hδ1)
    linarith
  set K₀ := C₂ * 4 * 40320 * 24 ^ 7
  have hK₀ : 0 < K₀ := by positivity
  set LB := M ^ 4 * (4 * Real.pi ^ 2 * K₀ * 65 ^ 2 * 193 * C₆ * 3 ^ 6) * ℓ ^ 8 * ρ
  -- the left-hand side
  have hL : ∫ v, |(star ((scatResolvent (torusHam N v) a E δ *ᵥ f) (s (Sum.inl 0))) *
      (scatResolvent (torusHam N v) a E δ *ᵥ f) (s (Sum.inl 1))).im| ∂μ ≤ LB := by
    obtain ⟨Fv, hFv⟩ : ∃ F : (Site N → ℝ) → ℝ, F = fun v =>
        |(star ((scatResolvent (torusHam N v) a E δ *ᵥ f) (s (Sum.inl 0))) *
          (scatResolvent (torusHam N v) a E δ *ᵥ f) (s (Sum.inl 1))).im| := ⟨_, rfl⟩
    have hFm : Measurable Fv := by
      rw [hFv]
      exact continuous_abs.measurable.comp (Complex.measurable_im.comp
        ((continuous_star.measurable.comp (eight_resolvent_meas a E δ f _)).mul
          (eight_resolvent_meas a E δ f _)))
    have hFeq : (fun v => |(star ((scatResolvent (torusHam N v) a E δ *ᵥ f) (s (Sum.inl 0))) *
        (scatResolvent (torusHam N v) a E δ *ᵥ f) (s (Sum.inl 1))).im|) = Fv := hFv.symm
    have hF0 : ∀ v, 0 ≤ Fv v := fun v => by rw [hFv]; exact abs_nonneg _
    have hLB0 : 0 ≤ LB := by positivity
    rw [hFeq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hLB0 ?_
    rw [hμ, lintegral_map hFm.ennreal_ofReal hΦ,
      show P = (Measure.pi fun _ : Fin 6 => γ).prod (γ.prod γ) from rfl,
      lintegral_prod (fun p => ENNReal.ofReal (Fv (eightSite_Phi s w p)))
        (hFm.ennreal_ofReal.comp hΦ).aemeasurable]
    -- the Cauchy average over the pair
    set tpm : (Fin 6 → ℝ) → ℝ := fun ξ => twoPhaseMean
      (1 + (2 * Complex.I) • eightSite_F s w a E δ ξ)
      (fun i => ((eightSite_K s w a E δ
        (Sum.elim (fun _ => -Complex.I) fun l => (ξ l : ℂ)))⁻¹ *ᵥ f) (s (Sum.inl i)))
    have hX : ∀ ξ : Fin 6 → ℝ, ∫⁻ X, ENNReal.ofReal (Fv (eightSite_Phi s w (ξ, X)))
        ∂(γ.prod γ) ≤ ENNReal.ofReal (M * (4 * Real.pi ^ 2 * tpm ξ)) := by
      intro ξ
      refine le_of_eq_of_le (lintegral_congr fun X => ?_)
        (eight_X_int hs ha hδ hδ1 hE haP hM f ξ)
      have hq : (fun j => ((Sum.elim ![X.1, X.2] ξ j : ℝ) : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) =
          Sum.elim (fun i => ((![X.1, X.2] : Fin 2 → ℝ) i : ℂ)) fun l => (ξ l : ℂ) := by
        funext j; rcases j with i | l <;> simp
      rw [hFv]
      simp only [eightSite_Phi]
      rw [eight_resolvent (a := a) hs _ 0 (a' := a) (fun z => by simp), hq]
    -- the zero set of `P₀`
    obtain ⟨μ₀, hμ₀⟩ := eight_coeff_lb (eightSite_P0 s w a E δ) eight_P0_affine (t := 192)
      (κ := 1 / 92160) (by norm_num) (by norm_num) (fun _ => -(192 : ℂ) * Complex.I)
      (fun i => by simp) (eight_P0_star hs ha hδ hxy)
    have hnull := eight_null hM (eightSite_P0 s w a E δ) eight_P0_affine
      (cs := 1 / 92160 / (128 * 192 ^ 6)) (by positivity) ⟨μ₀, hμ₀⟩
    set Lδ := 1 + Real.log (δ / 65)⁻¹
    set H := 2 / δ ^ 3
    set g : (Fin 6 → ℝ) → ℝ := fun ξ => (1 + ‖ξ‖) ^ 9 *
      min H ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) (eightSite_P0 s w a E δ)‖⁻¹
    set c₁ := M * (4 * Real.pi ^ 2) * K₀ * Lδ ^ 2 * 193 * ρ
    have hc₁ : 0 ≤ c₁ := by positivity
    have hpt : ∀ᵐ ξ ∂(Measure.pi fun _ : Fin 6 => γ),
        ENNReal.ofReal (M * (4 * Real.pi ^ 2 * tpm ξ)) ≤ ENNReal.ofReal (c₁ * g ξ) := by
      rw [ae_iff]
      refine measure_mono_null (fun ξ hξ => ?_) hnull
      simp only [Set.mem_ofPred_eq] at hξ ⊢
      by_contra hP
      apply hξ
      refine ENNReal.ofReal_le_ofReal ?_
      have := eight_tpm_bound (w := w) hs hnb ha hδ hδ1 hE haP hf hC₂ htp ξ hP
      have hMp : 0 ≤ M * (4 * Real.pi ^ 2) := by positivity
      calc M * (4 * Real.pi ^ 2 * tpm ξ) = M * (4 * Real.pi ^ 2) * tpm ξ := by ring
        _ ≤ M * (4 * Real.pi ^ 2) * (K₀ * Lδ ^ 2 * (193 * (1 + ‖ξ‖) ^ 9 * ρ) *
            min H ‖MvPolynomial.eval (fun l => (ξ l : ℂ)) (eightSite_P0 s w a E δ)‖⁻¹) :=
          mul_le_mul_of_nonneg_left this hMp
        _ = c₁ * g ξ := by simp only [c₁, g]; ring
    have hH : 2 ≤ H := by
      simp only [H]
      rw [le_div_iff₀ (by positivity)]
      have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ1
      linarith
    have hgi := (eight_six_integrable (M := M) (by linarith) (eightSite_P0 s w a E δ)).const_mul c₁
    have hg0 : ∀ ξ, 0 ≤ c₁ * g ξ := fun ξ => mul_nonneg hc₁ (mul_nonneg (by positivity)
      (le_min (by linarith) (inv_nonneg.2 (norm_nonneg _))))
    have hsix := hsg M H hM hH (eightSite_P0 s w a E δ) eight_P0_affine ⟨μ₀, hμ₀⟩
    have hlog65 : Real.log 65 ≤ 64 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 65 by norm_num); linarith
    have hlogδ : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hδ]; exact hδ1)
    have hLδ : Lδ ≤ 65 * ℓ := by
      have e : (δ / 65)⁻¹ = 65 * δ⁻¹ := by field_simp
      simp only [Lδ, ℓ]
      rw [e, Real.log_mul (by norm_num) (inv_ne_zero hδ.ne')]
      linarith
    have hLδ1 : 1 ≤ Lδ := by
      have : 0 ≤ Real.log (δ / 65)⁻¹ := Real.log_nonneg (by
        rw [one_le_inv₀ (by positivity)]; linarith)
      linarith
    have hlH : 1 + Real.log H ≤ 3 * ℓ := by
      have e : H = 2 * δ⁻¹ ^ 3 := by simp only [H]; field_simp
      rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      simp only [ℓ]; push_cast; linarith
    have hlH1 : 1 ≤ 1 + Real.log H := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ H by linarith); linarith
    calc ∫⁻ ξ, ∫⁻ X, ENNReal.ofReal (Fv (eightSite_Phi s w (ξ, X))) ∂(γ.prod γ)
          ∂(Measure.pi fun _ : Fin 6 => γ)
        ≤ ∫⁻ ξ, ENNReal.ofReal (M * (4 * Real.pi ^ 2 * tpm ξ)) ∂(Measure.pi fun _ : Fin 6 => γ) :=
          lintegral_mono hX
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (c₁ * g ξ) ∂(Measure.pi fun _ : Fin 6 => γ) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (∫ ξ, c₁ * g ξ ∂(Measure.pi fun _ : Fin 6 => γ)) :=
          (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)).symm
      _ ≤ ENNReal.ofReal LB := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul]
          calc c₁ * ∫ ξ, g ξ ∂(Measure.pi fun _ : Fin 6 => γ)
              ≤ c₁ * (C₆ * M ^ 3 * (1 + Real.log H) ^ 6) := mul_le_mul_of_nonneg_left hsix hc₁
            _ = M ^ 4 * (4 * Real.pi ^ 2 * K₀ * 193 * C₆) * ρ *
                (Lδ ^ 2 * (1 + Real.log H) ^ 6) := by
                simp only [c₁]; ring
            _ ≤ M ^ 4 * (4 * Real.pi ^ 2 * K₀ * 193 * C₆) * ρ * ((65 * ℓ) ^ 2 * (3 * ℓ) ^ 6) := by
                gcongr
            _ = LB := by simp only [LB]; ring
  -- the right-hand side
  have hR : ρ * (3 / 4) ^ 6 / 768 ≤ ∫ v, ∑ z ∈ Finset.univ.image s, ‖(scatResolvent
      (torusHam N v) (a + fun z => if z ∈ Finset.univ.image s then 1 else 0) E δ *ᵥ f) z‖ ^ 2
        ∂μ := by
    set a' : Site N → ℝ := a + fun z => if z ∈ Finset.univ.image s then 1 else 0
    obtain ⟨Gv, hGv⟩ : ∃ G : (Site N → ℝ) → ℝ, G = fun v => ∑ z ∈ Finset.univ.image s,
        ‖(scatResolvent (torusHam N v) a' E δ *ᵥ f) z‖ ^ 2 := ⟨_, rfl⟩
    have hGm : Measurable Gv := by
      rw [hGv]
      exact Finset.measurable_sum _ fun z _ => (eight_resolvent_meas a' E δ f z).norm.pow_const 2
    have hGΦ : ∀ p, Gv (eightSite_Phi s w p) = ∑ j, ‖((eightSite_K s w a E δ fun j =>
        ((Sum.elim ![p.2.1, p.2.2] p.1 j : ℝ) : ℂ) - Complex.I * ((1 : ℝ) : ℂ))⁻¹ *ᵥ f)
          (s j)‖ ^ 2 := by
      intro p
      simp only [hGv, eightSite_Phi]
      rw [eight_resolvent hs _ 1 (a' := a') (fun z => rfl),
        Finset.sum_image (fun i _ j _ h => hs h)]
    have hbound : ∀ p, Gv (eightSite_Phi s w p) ≤ 8 * (vecSq f / δ ^ 2) := by
      intro p
      rw [hGΦ]
      set ψ := (eightSite_K s w a E δ fun j =>
        ((Sum.elim ![p.2.1, p.2.2] p.1 j : ℝ) : ℂ) - Complex.I * ((1 : ℝ) : ℂ))⁻¹ *ᵥ f
      have hψ : vecSq ψ ≤ vecSq f / δ ^ 2 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact eight_psi_le ha hδ (fun j => by simp) f
      calc ∑ j, ‖ψ (s j)‖ ^ 2 ≤ ∑ _j : Fin 2 ⊕ Fin 6, vecSq f / δ ^ 2 :=
            Finset.sum_le_sum fun j _ => (eight_entry_le ψ _).trans hψ
        _ = 8 * (vecSq f / δ ^ 2) := by simp
    have hG0 : ∀ v, 0 ≤ Gv v := fun v => by
      rw [hGv]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hPprob : IsProbabilityMeasure P := by
      simp only [P]; infer_instance
    have hGΦmeas : Measurable (fun p => Gv (eightSite_Phi s w p)) := hGm.comp hΦ
    have hGΦm : AEStronglyMeasurable (fun p => Gv (eightSite_Phi s w p)) P :=
      hGΦmeas.aestronglyMeasurable
    have hint : Integrable (fun p => Gv (eightSite_Phi s w p)) P :=
      Integrable.of_bound hGΦm (8 * (vecSq f / δ ^ 2))
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]; exact hbound p)
    have hGeq : (fun v => ∑ z ∈ Finset.univ.image s,
        ‖(scatResolvent (torusHam N v) a' E δ *ᵥ f) z‖ ^ 2) = Gv := hGv.symm
    rw [hGeq, hμ, integral_map hΦ.aemeasurable hGm.aestronglyMeasurable]
    set B := (Set.univ.pi fun _ : Fin 6 => Set.Icc (-2 : ℝ) 2) ×ˢ (Set.univ : Set (ℝ × ℝ))
    have hBm : MeasurableSet B :=
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod MeasurableSet.univ
    have hind : B.indicator (fun _ => ρ / 768) ≤ fun p => Gv (eightSite_Phi s w p) := by
      intro p
      by_cases hp : p ∈ B
      · change B.indicator (fun _ => ρ / 768) p ≤ Gv (eightSite_Phi s w p)
        rw [Set.indicator_of_mem hp, hGΦ, div_le_iff₀ (by norm_num), mul_comm]
        have hξ : ∀ l, |p.1 l| ≤ 2 := fun l => abs_le.2 ((Set.mem_univ_pi.1 hp.1) l)
        exact eight_rho_le hs hnb ha hδ hf (fun j => by simp) (ξ := p.1) (fun l => by simp) hξ
      · change B.indicator (fun _ => ρ / 768) p ≤ Gv (eightSite_Phi s w p)
        rw [Set.indicator_of_notMem hp]; exact hG0 _
    have hPB : (3 / 4) ^ 6 ≤ P.real B := by
      have h1 : P B = (Measure.pi fun _ : Fin 6 => γ) (Set.univ.pi fun _ => Set.Icc (-2) 2) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
      rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), h1]
      exact eight_box hM
    calc ρ * (3 / 4) ^ 6 / 768 ≤ P.real B • (ρ / 768) := by
          rw [smul_eq_mul]
          have := mul_le_mul_of_nonneg_right hPB (by positivity : (0 : ℝ) ≤ ρ / 768)
          linarith
      _ = ∫ p, B.indicator (fun _ => ρ / 768) p ∂P := (integral_indicator_const _ hBm).symm
      _ ≤ ∫ p, Gv (eightSite_Phi s w p) ∂P :=
          integral_mono ((integrable_const _).indicator hBm) hint hind
  refine hL.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hR (by positivity)))
  simp only [LB, K₀]
  ring

/-! ### The labelling of the eight sites -/

/-- The integer offsets from `x` of the eight sites of the bond `x, x + (1, 0)`. -/
def eightSite_off : Fin 2 ⊕ Fin 6 → ℤ × ℤ :=
  Sum.elim ![(0, 0), (1, 0)] ![(-1, 0), (0, 1), (0, -1), (2, 0), (1, 1), (1, -1)]

/-- An integer vector as a vector of the torus. -/
def eightSite_cast (N : ℕ) (p : ℤ × ℤ) : Site N := ((p.1 : ZMod N), (p.2 : ZMod N))

omit [NeZero N] in
private theorem eight_zmod_eq (hN : 4 ≤ N) {m n : ℤ} (hm : -1 ≤ m ∧ m ≤ 2) (hn : -1 ≤ n ∧ n ≤ 2)
    (h : (m : ZMod N) = n) : m = n := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have h0 := Int.eq_zero_of_abs_lt_dvd h (by
    rw [abs_lt]; constructor <;> omega)
  omega

omit [NeZero N] in
private theorem eight_cast_inj (hN : 4 ≤ N) (x : Site N) {σ : ℤ × ℤ → ℤ × ℤ}
    (hσ : Function.Injective (σ ∘ eightSite_off))
    (hb : ∀ j, -1 ≤ (σ (eightSite_off j)).1 ∧ (σ (eightSite_off j)).1 ≤ 2 ∧
      -1 ≤ (σ (eightSite_off j)).2 ∧ (σ (eightSite_off j)).2 ≤ 2) :
    Function.Injective fun j => x + eightSite_cast N (σ (eightSite_off j)) := by
  intro i j h
  simp only [add_right_inj, eightSite_cast, Prod.mk.injEq] at h
  apply hσ
  obtain ⟨hi1, hi2, hi3, hi4⟩ := hb i
  obtain ⟨hj1, hj2, hj3, hj4⟩ := hb j
  exact Prod.ext (eight_zmod_eq hN ⟨hi1, hi2⟩ ⟨hj1, hj2⟩ h.1)
    (eight_zmod_eq hN ⟨hi3, hi4⟩ ⟨hj3, hj4⟩ h.2)

private theorem eight_hnb_of {s : Fin 2 ⊕ Fin 6 → Site N} {i : Fin 2}
    (h1 : ∃ j, s j = s (Sum.inl i) + (1, 0)) (h2 : ∃ j, s j = s (Sum.inl i) - (1, 0))
    (h3 : ∃ j, s j = s (Sum.inl i) + (0, 1)) (h4 : ∃ j, s j = s (Sum.inl i) - (0, 1))
    (k : Site N) (hk : ∀ j, s j ≠ k) : (hopping N (s (Sum.inl i)) k).re = 0 := by
  obtain ⟨j1, e1⟩ := h1
  obtain ⟨j2, e2⟩ := h2
  obtain ⟨j3, e3⟩ := h3
  obtain ⟨j4, e4⟩ := h4
  rw [eight_hop_re, ite_eq_right fun h => hk j1 (e1.trans h.symm),
    ite_eq_right fun h => hk j2 (e2.trans h.symm), ite_eq_right fun h => hk j3 (e3.trans h.symm),
    ite_eq_right fun h => hk j4 (e4.trans h.symm)]
  norm_num

/-- For `N ≥ 4` and `y = x + (1, 0)` or `y = x + (0, 1)` the eight sites of the bond have an
injective labelling with the bond first and all neighbours of the bond among them. -/
private theorem eight_geom (hN : 4 ≤ N) (x y : Site N) (hy : y = x + (1, 0) ∨ y = x + (0, 1)) :
    ∃ s : Fin 2 ⊕ Fin 6 → Site N, Function.Injective s ∧ s (Sum.inl 0) = x ∧
      s (Sum.inl 1) = y ∧ bondNbhd N x y = Finset.univ.image s ∧
      (∀ i k, (∀ j, s j ≠ k) → (hopping N (s (Sum.inl i)) k).re = 0) ∧
      1 ≤ (hopping N (s (Sum.inl 0)) (s (Sum.inl 1))).re := by
  rcases hy with rfl | rfl
  · have h0 : x + eightSite_cast N (id (eightSite_off (Sum.inl 0))) = x := by
      simp [eightSite_cast, eightSite_off]
    have h1 : x + eightSite_cast N (id (eightSite_off (Sum.inl 1))) = x + (1, 0) := by
      simp [eightSite_cast, eightSite_off]
    refine ⟨fun j => x + eightSite_cast N (id (eightSite_off j)),
      eight_cast_inj hN x (by decide) (by decide), h0, h1, ?_, ?_, ?_⟩
    · ext z
      simp only [bondNbhd, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, Sum.exists, Fin.exists_fin_succ, eightSite_off, eightSite_cast,
        Sum.elim_inl, Sum.elim_inr, IsEmpty.exists_iff, or_false, id]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
        Fin.succ_zero_eq_one, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        Prod.mk_zero_zero, add_zero, sub_eq_add_neg, Prod.neg_mk, neg_zero, add_assoc,
        Prod.mk_add_mk, one_add_one_eq_two, zero_add, add_neg_cancel, Prod.fst_zero,
        Prod.snd_zero, @eq_comm _ z]
      tauto
    · intro i
      fin_cases i
      · refine eight_hnb_of ⟨Sum.inl 1, ?_⟩ ⟨Sum.inr 0, ?_⟩ ⟨Sum.inr 1, ?_⟩ ⟨Sum.inr 2, ?_⟩ <;>
          simp [eightSite_cast, eightSite_off, sub_eq_add_neg]
      · refine eight_hnb_of ⟨Sum.inr 3, ?_⟩ ⟨Sum.inl 0, ?_⟩ ⟨Sum.inr 4, ?_⟩ ⟨Sum.inr 5, ?_⟩ <;>
          simp [eightSite_cast, eightSite_off, sub_eq_add_neg, add_assoc, one_add_one_eq_two]
    · simp only [h0, h1]
      rw [eight_hop_re, ite_eq_left rfl]
      split_ifs <;> norm_num
  · have h0 : x + eightSite_cast N (Prod.swap (eightSite_off (Sum.inl 0))) = x := by
      simp [eightSite_cast, eightSite_off]
    have h1 : x + eightSite_cast N (Prod.swap (eightSite_off (Sum.inl 1))) = x + (0, 1) := by
      simp [eightSite_cast, eightSite_off]
    refine ⟨fun j => x + eightSite_cast N (Prod.swap (eightSite_off j)),
      eight_cast_inj hN x (by decide) (by decide), h0, h1, ?_, ?_, ?_⟩
    · ext z
      simp only [bondNbhd, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, Sum.exists, Fin.exists_fin_succ, eightSite_off, eightSite_cast,
        Sum.elim_inl, Sum.elim_inr, IsEmpty.exists_iff, or_false, Prod.swap]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
        Fin.succ_zero_eq_one, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        Prod.mk_zero_zero, add_zero, sub_eq_add_neg, Prod.neg_mk, neg_zero, add_assoc,
        Prod.mk_add_mk, one_add_one_eq_two, zero_add, add_neg_cancel, Prod.fst_zero,
        Prod.snd_zero, @eq_comm _ z]
      tauto
    · intro i
      fin_cases i
      · refine eight_hnb_of ⟨Sum.inr 1, ?_⟩ ⟨Sum.inr 2, ?_⟩ ⟨Sum.inl 1, ?_⟩ ⟨Sum.inr 0, ?_⟩ <;>
          simp [eightSite_cast, eightSite_off, sub_eq_add_neg]
      · refine eight_hnb_of ⟨Sum.inr 4, ?_⟩ ⟨Sum.inr 5, ?_⟩ ⟨Sum.inr 3, ?_⟩ ⟨Sum.inl 0, ?_⟩ <;>
          simp [eightSite_cast, eightSite_off, sub_eq_add_neg, add_assoc, one_add_one_eq_two]
    · simp only [h0, h1]
      rw [eight_hop_re]
      simp only [ite_true]
      split_ifs <;> norm_num

end Eight

/-- (39.12) on a torus of side at least `4`: with the eight potentials i.i.d.
`N(0, M⁻¹)`, dampings in `[0, 1]` there, any other potentials and dampings `≥ 0`, a source off
the eight sites, regularizer `δ ∈ (0, 1]` and a bulk energy `|E| ≤ 4`,
`E |Im(v̄_x v_y)| ≤ C M⁴ (1 + log(1/δ))⁸ E ‖ũ_{P₂ ∪ Z}‖²`. -/
theorem eight_site :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → ∀ x y : Site N,
      (y = x + (1, 0) ∨ y = x + (0, 1)) → ∀ M δ E : ℝ, 1 ≤ M → 0 < δ → δ ≤ 1 → |E| ≤ 4 →
      ∀ w a : Site N → ℝ, (∀ z, 0 ≤ a z) → (∀ z ∈ bondNbhd N x y, a z ≤ 1) →
      ∀ f : Site N → ℂ, (∀ z ∈ bondNbhd N x y, f z = 0) →
        ∫ v, |(star ((scatResolvent (torusHam N v) a E δ *ᵥ f) x) *
            (scatResolvent (torusHam N v) a E δ *ᵥ f) y).im|
            ∂(Measure.pi fun z : Site N => if z ∈ bondNbhd N x y then
              gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w z)) ≤
          C * M ^ 4 * (1 + Real.log δ⁻¹) ^ 8 *
            ∫ v, ∑ z ∈ bondNbhd N x y, ‖(scatResolvent (torusHam N v)
              (a + fun z => if z ∈ bondNbhd N x y then 1 else 0) E δ *ᵥ f) z‖ ^ 2
            ∂(Measure.pi fun z : Site N => if z ∈ bondNbhd N x y then
              gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w z)) := by
  obtain ⟨C₂, hC₂, htp⟩ := two_phase
  obtain ⟨C₆, hC₆, hsg⟩ := six_gauss_poly (1 / 92160 / (128 * 192 ^ 6)) (by positivity)
  refine ⟨4 * Real.pi ^ 2 * (C₂ * 4 * 40320 * 24 ^ 7) * 65 ^ 2 * 193 * C₆ * 3 ^ 6 * 768 *
    (4 / 3) ^ 6, by positivity, ?_⟩
  intro N _ hN x y hy M δ E hM hδ hδ1 hE w a ha haQ f hfQ
  obtain ⟨s, hs, hx, hy', hQ, hnb, hxy⟩ := eight_geom hN x y hy
  subst hx hy'
  rw [hQ] at haQ hfQ ⊢
  exact eight_main hs hnb hxy hC₂ hC₆ htp hsg hM hδ hδ1 hE ha haQ hfQ

end Anderson2D.Sampling
