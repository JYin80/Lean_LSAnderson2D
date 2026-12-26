module

public import AndersonEdge.Layers.Compare
public import AndersonEdge.Pins.ArrayMoment

/-!
# Transmission between two layers

The estimate (50.6) [eq:P75]: the current of a near pair in the ring of the first array against the
central reading of the second array, over the whole pin box, §50.3 [sub:propagation-3].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Layers

open Readings Pins Anderson2D.Boundary

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `|Im (v̄_i v_j)|` for the first array at the real pins `t`. -/
def pairCur (r ε : ℝ) (p : Patch N κ) (Z₁ : Matrix (Site N) (Site N) ℂ) (q : Site N → ℂ) (i j : κ)
    (t : κ → ℝ) : ℝ :=
  let T := p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r)
  |(star (arrR (p.matOf ε Z₁) (p.colsOf T) (pinC t) q i) *
    arrR (p.matOf ε Z₁) (p.colsOf T) (pinC t) q j).im|

/-- `E_t |e_oᵀ G⁽²⁾(t) q|²` for the second array, at the real pins. -/
def cenPower (ε : ℝ) (p : Patch N κ) (Z₂ : Matrix (Site N) (Site N) ℂ) (q : Site N → ℂ)
    (a b : κ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (‖arrV (p.matOf ε Z₂) (p.colsOf Finset.univ) (pinC t) q
    fun x => p.h ^ 2 * p.o x‖ ^ 2) ∂boxLaw a b

/-! ### The common variables outside a radius -/

section Fold

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype V] [DecidableEq V] in
/-- An entry of the pencil. -/
private theorem main_pencil_apply (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (x y : V) :
    arrA A J z x y = A x y + ∑ m, (J x m : ℂ) * z m * J y m := by
  rw [arrA, Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, colC, Matrix.map_apply, Matrix.transpose_apply]

/-- Equal pencils have the same reading at a common column. -/
private theorem main_read_congr {A A' : Matrix V V ℂ} {J J' : Matrix V ι ℝ} {z z' : ι → ℂ}
    (h : arrA A J z = arrA A' J' z') {l : ι} (hl : ∀ x, J x l = J' x l) (q : V → ℂ) :
    arrR A J z q l = arrR A' J' z' q l := by
  simp only [arrR, arrV, arrG, h, hl]

end Fold

omit [NeZero N] [Fintype κ] in
/-- The column of a cell of `T`. -/
private theorem main_col (p : Patch N κ) (T : Finset κ) (x : Site N) (l : κ) :
    p.colsOf T x l = if l ∈ T then p.h ^ 2 * p.e l x else 0 := by
  rw [Patch.colsOf, Matrix.of_apply]

omit [Fintype κ] in
/-- The readings of the other cells are zero on a cell. -/
private theorem main_col_zero {C η : ℝ} {p : Patch N κ} (hp : IsPatch C η p) (T : Finset κ)
    {l m : κ} (hlm : l ≠ m) {x : Site N} (hx : x ∈ p.cell l) : p.colsOf T x m = 0 := by
  obtain ⟨Q, hQ, -, h0⟩ := (hp.read m).supp
  have h1 : p.e m x = 0 := h0 x fun h =>
    (Finset.disjoint_left.1 (hp.disj l m hlm) hx) (hQ h)
  rw [main_col, h1, mul_zero, ite_self]

/-- At fixed real pins outside `I` the readings of the cells in `T ∩ I` are those of an array with
the cells of `T ∩ I` only, in an exterior which contains the fixed pins, §50.3
[sub:propagation-3]. -/
private theorem main_fold {C η : ℝ} {p : Patch N κ} (hp : IsPatch C η p) {T I : Finset κ}
    {Z₁ : Matrix (Site N) (Site N) ℂ} (hZ : p.IsExt T 0 Z₁) (ε : ℝ) (s : κ → ℝ) :
    ∃ Z' : Matrix (Site N) (Site N) ℂ, p.IsExt (T ∩ I) 0 Z' ∧ ∀ z z' : κ → ℂ,
      (∀ m ∈ T, m ∉ I → z m = s m) → (∀ m ∈ T, m ∈ I → z' m = z m) → ∀ (q : Site N → ℂ),
        ∀ l ∈ T ∩ I, arrR (p.matOf ε Z₁) (p.colsOf T) z q l =
          arrR (p.matOf ε Z') (p.colsOf (T ∩ I)) z' q l := by
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Site N) (Site N) ℂ, ∀ x y, E x y =
      ∑ m, if m ∈ I then 0 else (p.colsOf T x m : ℂ) * s m * p.colsOf T y m :=
    ⟨Matrix.of fun x y => ∑ m, if m ∈ I then 0 else (p.colsOf T x m : ℂ) * s m * p.colsOf T y m,
      fun x y => by rw [Matrix.of_apply]⟩
  have hT : ∀ x y, E y x = E x y := fun x y => by
    rw [hE, hE]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rfl
    · ring
  have hH : ∀ x y, star (E y x) = E x y := fun x y => by
    rw [hE, hE, star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · exact star_zero _
    · simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
  refine ⟨Z₁ + E, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · ext x y
    rw [Matrix.transpose_apply, Matrix.add_apply, Matrix.add_apply, hT,
      ← Matrix.transpose_apply Z₁ x y, hZ.passive.symm]
  · have e : (Z₁ + E).conjTranspose - (Z₁ + E) = Z₁.conjTranspose - Z₁ := by
      ext x y
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
        Matrix.add_apply, star_add, hH, Matrix.conjTranspose_apply]
      ring
    rw [e]
    exact hZ.passive.height
  · rintro x ⟨l, hl, hx⟩ y
    obtain ⟨hl1, hl2⟩ := Finset.mem_inter.1 hl
    have h0 : E x y = 0 := by
      rw [hE]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hm
      · rfl
      · rw [main_col_zero hp T (fun h : l = m => hm (h ▸ hl2)) hx, Complex.ofReal_zero, zero_mul,
          zero_mul]
    rw [Matrix.add_apply, h0, add_zero]
    exact hZ.loc x ⟨l, hl1, hx⟩ y
  · intro z z' h1 h2 q l hl
    refine main_read_congr ?_ (fun x => ?_) q
    · ext x y
      rw [main_pencil_apply, main_pencil_apply, Patch.matOf, Patch.matOf, Matrix.sub_apply,
        Matrix.sub_apply, Matrix.add_apply, hE]
      have key : ∑ m, (p.colsOf T x m : ℂ) * z m * p.colsOf T y m =
          (∑ m, if m ∈ I then 0 else (p.colsOf T x m : ℂ) * s m * p.colsOf T y m) +
            ∑ m, (p.colsOf (T ∩ I) x m : ℂ) * z' m * p.colsOf (T ∩ I) y m := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hT : m ∈ T <;> by_cases hI : m ∈ I
        · simp [main_col, hT, hI, h2 m hT hI]
        · simp [main_col, hT, hI, h1 m hT hI]
        · simp [main_col, hT]
        · simp [main_col, hT]
      rw [key]
      ring
    · rw [main_col, main_col, ite_eq_left hl, ite_eq_left (Finset.mem_inter.1 hl).1]

/-! ### Averages over the pins inside a radius -/

section Marginal

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The law of a pin is a probability measure. -/
private theorem main_prob {w : ℝ} {a b : ι → ℝ} (h : PinBox w a b) (j : ι) :
    IsProbabilityMeasure (pinLaw (a j) (b j)) := by
  have h1 := (h.left j).2
  have h2 := (h.right j).1
  have h3 := h.pos
  constructor
  rw [pinLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top]

omit [Fintype ι] in
/-- The mean over the pins in `s` does not depend on these pins. -/
private theorem main_marg_update (μ : ι → Measure ℝ) (s : Finset ι) (F : (ι → ℝ) → ℝ≥0∞)
    (x : ι → ℝ) (y : s → ℝ) :
    lmarginal μ s F (Function.updateFinset x s y) = lmarginal μ s F x :=
  lmarginal_congr μ F fun l hl => by simp [Function.updateFinset, hl]

/-- The mean over the box is the mean of the means over the pins in `s`. -/
private theorem main_int_marg (μ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (μ l)] (s : Finset ι)
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, lmarginal μ s F t ∂Measure.pi μ = ∫⁻ t, F t ∂Measure.pi μ := by
  have h1 : lmarginal μ s (lmarginal μ s F) = lmarginal μ s F := by
    funext x
    conv_lhs => unfold lmarginal
    simp only [main_marg_update, lintegral_const, measure_univ, mul_one]
  have hu : s ∪ Finset.univ \ s = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ s)
  have hd : Disjoint s (Finset.univ \ s) := Finset.disjoint_sdiff
  have h3 := lmarginal_union' μ (lmarginal μ s F) (hF.lmarginal μ) hd
  have h4 := lmarginal_union' μ F hF hd
  rw [hu] at h3 h4
  have h := congrFun (h3.trans ((congrArg (lmarginal μ (Finset.univ \ s)) h1).trans h4.symm))
    fun _ => 0
  rwa [lmarginal_univ, lmarginal_univ] at h

/-- The mean over the pins in `s` of a function of these pins is its mean over the box. -/
private theorem main_marg_local (μ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (μ l)]
    (s : Finset ι) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hs : ∀ t t' : ι → ℝ, (∀ l ∈ s, t l = t' l) → F t = F t') (x : ι → ℝ) :
    lmarginal μ s F x = ∫⁻ t, F t ∂Measure.pi μ := by
  have h1 : ∀ t, lmarginal μ s F t = lmarginal μ s F x := fun t => by
    unfold lmarginal
    exact lintegral_congr fun y => hs _ _ fun l hl => by simp [Function.updateFinset, hl]
  rw [← main_int_marg μ s hF, lintegral_congr h1, lintegral_const, measure_univ, mul_one]

/-! ### Continuity in the real pins -/

omit [Fintype ι] in
/-- The damped coefficients are passive. -/
private theorem main_damp_im (t : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (S : Finset ι) (j : ι) :
    (dampAt t a S j).im ≤ 0 := by
  unfold dampAt
  split_ifs <;> simp [ha]

omit [Fintype ι] in
/-- The real pins are the coefficients without damping. -/
private theorem main_damp_empty (t : ι → ℝ) : dampAt t 0 ∅ = pinC t := by
  funext j
  simp [dampAt, pinC]

/-- The inverse at the damped coefficients depends continuously on the real pins. -/
private theorem main_inv_continuous {ε a₁ : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (ha : 0 ≤ a₁) (S : Finset ι) :
    Continuous fun t : ι → ℝ => arrG A J (dampAt t a₁ S) := by
  have hz : Continuous fun t : ι → ℝ => dampAt t a₁ S := by
    refine continuous_pi fun j => ?_
    unfold dampAt
    fun_prop
  have hM : Continuous fun t : ι → ℝ => arrA A J (dampAt t a₁ S) :=
    continuous_const.add ((continuous_const.matrix_mul hz.matrix_diagonal).matrix_mul
      continuous_const)
  have e : (fun t : ι → ℝ => arrG A J (dampAt t a₁ S)) = fun t =>
      (arrA A J (dampAt t a₁ S)).det⁻¹ • (arrA A J (dampAt t a₁ S)).adjugate := by
    funext t
    rw [arrG, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (hM.matrix_det.inv₀ fun t => (arr_isUnit hε h J (main_damp_im t ha S)).1.ne_zero).smul
    hM.matrix_adjugate

/-- The current of a pair is a measurable function of the real pins. -/
private theorem main_cur_measurable {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) (q : V → ℂ) (i j : ι) : Measurable fun t : ι → ℝ =>
      ENNReal.ofReal |(star (arrR A J (pinC t) q i) * arrR A J (pinC t) q j).im| := by
  have hc : ∀ l, Continuous fun t : ι → ℝ => arrR A J (pinC t) q l := fun l => by
    have h1 := main_inv_continuous hε h J le_rfl ∅
    simp only [main_damp_empty] at h1
    exact continuous_const.dotProduct (h1.matrix_mulVec continuous_const)
  exact (ENNReal.continuous_ofReal.comp
    (Complex.continuous_im.comp ((hc i).star.mul (hc j))).abs).measurable

/-- The success set is closed, §50.1 [sub:propagation-1]: the box is compact, and the layer
determinant is continuous. -/
private theorem main_success_closed {ε a₁ : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (ha : 0 ≤ a₁) (B : ℝ) (a b : ι → ℝ) (R P : Finset ι) :
    IsClosed (SuccessExt A J a₁ B a b R P) := by
  have hdet : Continuous fun t : ι → ℝ => layerDet A J a₁ R P t := by
    have h1 : Continuous fun t : ι → ℝ => arrY A J (dampAt t a₁ R) :=
      (continuous_const.matrix_mul (main_inv_continuous hε h J ha R)).matrix_mul continuous_const
    have h2 : Continuous fun t : ι → ℝ => blkOn (arrY A J (dampAt t a₁ R)) (P \ R) (P \ R) :=
      h1.matrix_submatrix _ _
    exact (continuous_const.sub (h2.const_smul ((a₁ : ℂ) * Complex.I))).matrix_det
  have hv : Continuous fun x : Set.Icc a b × (ι → ℝ) => (x.1 : ι → ℝ) := by fun_prop
  have hF : IsClosed {x : Set.Icc a b × (ι → ℝ) |
      (∀ j ∉ R, x.1.val j = x.2 j) ∧ ‖layerDet A J a₁ R P x.1.val‖ ≤ B} := by
    have h1 : IsClosed {x : Set.Icc a b × (ι → ℝ) | ‖layerDet A J a₁ R P x.1.val‖ ≤ B} :=
      isClosed_le (hdet.comp hv).norm continuous_const
    rw [Set.ofPred_and]
    refine IsClosed.inter ?_ h1
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply j).comp hv) (by fun_prop)
  have e : SuccessExt A J a₁ B a b R P = Prod.snd '' {x : Set.Icc a b × (ι → ℝ) |
      (∀ j ∉ R, x.1.val j = x.2 j) ∧ ‖layerDet A J a₁ R P x.1.val‖ ≤ B} := by
    ext t
    constructor
    · rintro ⟨t', h1, h2, h3⟩
      exact ⟨(⟨t', h1⟩, t), ⟨h2, h3⟩, rfl⟩
    · rintro ⟨⟨⟨t', h1⟩, u⟩, ⟨h2, h3⟩, rfl⟩
      exact ⟨t', h1, h2, h3⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hF

/-- The success set depends on the pins outside `R` only. -/
private theorem main_success_congr {A : Matrix V V ℂ} {J : Matrix V ι ℝ} {a₁ B : ℝ} {a b : ι → ℝ}
    {R P : Finset ι} {t t' : ι → ℝ} (h : ∀ j ∉ R, t j = t' j)
    (ht : t ∈ SuccessExt A J a₁ B a b R P) : t' ∈ SuccessExt A J a₁ B a b R P := by
  obtain ⟨u, h1, h2, h3⟩ := ht
  exact ⟨u, h1, fun j hj => (h2 j hj).trans (h j hj), h3⟩

end Marginal

/-! ### The bound by the height -/

section Height

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The square of a reading is at most the sum of the squares of the column times the square of the
reciprocal height times the square of the source. -/
private theorem main_read_le {ε B : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ m, (z m).im ≤ 0) (q : V → ℂ) {l : ι}
    (hB : ∑ x, J x l ^ 2 ≤ B) : ‖arrR A J z q l‖ ^ 2 ≤ B * (ε⁻¹ ^ 2 * vecSq q) := by
  have n : ∀ v : V → ℂ, vecSq v = ‖WithLp.toLp 2 v‖ ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq, vecSq]
  have h1 : vecSq (arrG A J z *ᵥ q) ≤ ε⁻¹ ^ 2 * vecSq q := by
    have h2 := (Matrix.l2_opNorm_mulVec (arrG A J z) (WithLp.toLp 2 q)).trans
      (mul_le_mul_of_nonneg_right (arr_isUnit hε h J hz).2 (norm_nonneg _))
    rw [n, n, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h3 : ‖arrR A J z q l‖ ≤ ∑ x, |J x l| * ‖(arrG A J z *ᵥ q) x‖ := by
    rw [arrR, arrV, dotProduct]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h4 := (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  simp only [sq_abs] at h4
  have h5 : 0 ≤ vecSq (arrG A J z *ᵥ q) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h4.trans (mul_le_mul hB h1 h5 ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hB))

end Height

omit [Fintype κ] in
/-- The sum of the squares of a column. -/
private theorem main_col_sq {C η : ℝ} {p : Patch N κ} (hp : IsPatch C η p) (hC : 0 ≤ C)
    (T : Finset κ) (l : κ) : ∑ x, p.colsOf T x l ^ 2 ≤ C ^ 2 := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  by_cases hl : l ∈ T
  · have h1 : p.h * (C / p.ρ) ≤ C := by
      rw [mul_div_assoc', div_le_iff₀ hρ, mul_comm]
      exact mul_le_mul_of_nonneg_left hp.mesh_le hC
    calc _ = p.h ^ 2 * Packet.latMass p.h (p.e l) := by
          simp only [main_col, ite_eq_left hl, mul_pow, ← Finset.mul_sum, Packet.latMass]
          ring
      _ ≤ p.h ^ 2 * (C / p.ρ) ^ 2 := by gcongr; exact (hp.read l).mass
      _ = (p.h * (C / p.ρ)) ^ 2 := by ring
      _ ≤ C ^ 2 := by gcongr
  · simp only [main_col, ite_eq_right hl]
    simp [sq_nonneg]

/-! ### Powers and exponentials -/

/-- A power of `r` is absorbed in the exponential of `η r^{0.9}`. -/
private theorem main_power (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
    r ^ K ≤ Real.exp (η * r ^ (0.9 : ℝ)) := by
  have h1 : (fun r : ℝ => K * Real.log r) =o[Filter.atTop] fun r : ℝ => r ^ (0.9 : ℝ) :=
    (isLittleO_log_rpow_atTop (by norm_num)).const_mul_left _
  obtain ⟨r₀, h2⟩ := Filter.eventually_atTop.1 (h1.bound hη)
  refine ⟨max r₀ 1, le_max_right _ _, fun r hr => ?_⟩
  have r0 : 0 < r := by linarith [(le_max_right r₀ 1).trans hr]
  have h3 := h2 r ((le_max_left _ _).trans hr)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg r0.le _)] at h3
  rw [Real.rpow_def_of_pos r0, mul_comm (Real.log r)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans h3)

omit [DecidableEq κ] in
/-- The width of a layer is positive and at least `r^{-Cn}`. -/
private theorem main_step {C Cg Cn r k : ℝ} {p : Patch N κ} (h : IsSquare C Cg Cn r k p)
    (hr : 1 ≤ r) (hCn : 1 ≤ Cn) : 0 < layerStep r p ∧ (layerStep r p)⁻¹ ≤ r ^ Cn := by
  have r0 : 0 < r := by linarith
  have hh := h.patch.mesh_pos
  have h1 : r ≤ r ^ Cn := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr hCn
  unfold layerStep
  split_ifs with hl
  · refine ⟨by linarith, ?_⟩
    rcases h.regime with ⟨h2, h3⟩ | ⟨-, h2, -⟩
    · have h4 : r ^ (-21 : ℝ) ≤ r ^ (-20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      have h5 : p.h = r ^ (-20 : ℝ) := hl.scale.symm.trans h2
      have h6 : r ^ (-20 : ℝ) = r ^ (-21 : ℝ) * r := by
        rw [← Real.rpow_add_one r0.ne']
        norm_num
      have h7 : r ≤ 1 := by
        have h8 := Real.rpow_pos_of_pos r0 (-21)
        rw [h5, h6] at h3
        exact le_of_mul_le_mul_left (by linarith) h8
      have h8 : r = 1 := le_antisymm h7 hr
      rw [h5, h8]
      norm_num
    · rw [Real.rpow_neg r0.le] at h2
      exact inv_le_of_inv_le₀ (Real.rpow_pos_of_pos r0 _) (by linarith)
  · exact ⟨inv_pos.2 r0, by rwa [inv_inv]⟩

/-- The current is bounded by the height at all real pins. -/
private theorem main_cap {C Cg Cn Cs Cq r k : ℝ} (hC : 0 ≤ C) {p : Patch N κ}
    (h : IsSquare C Cg Cn r k p) {Z₁ : Matrix (Site N) (Site N) ℂ}
    (hA : HasHeight (Real.exp (-(Cs * k)) * p.h ^ 2) (p.matOf (Real.exp (-(Cs * k))) Z₁))
    {q : Site N → ℂ} (hq : vecSq q ≤ Real.exp (Cq * k)) (i j : κ) (t : κ → ℝ) :
    pairCur r (Real.exp (-(Cs * k))) p Z₁ q i j t ≤
      C ^ 2 * Real.exp ((2 * Cs + 4 * Cn + Cq) * k) := by
  have hh := h.patch.mesh_pos
  have εh : 0 < Real.exp (-(Cs * k)) * p.h ^ 2 := by positivity
  have hv := fun l => main_read_le εh hA
    (p.colsOf (p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r))) (z := pinC t)
    (fun m => by simp [pinC]) q (main_col_sq h.patch hC _ l)
  have hm : p.h⁻¹ ≤ Real.exp (Cn * k) := by
    rw [← neg_neg (Cn * k), Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) h.mesh
  have hb : (Real.exp (-(Cs * k)) * p.h ^ 2)⁻¹ ^ 2 * vecSq q ≤
      Real.exp ((2 * Cs + 4 * Cn + Cq) * k) := by
    have q0 : 0 ≤ vecSq q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc _ = Real.exp (Cs * k) ^ 2 * p.h⁻¹ ^ 4 * vecSq q := by
          rw [mul_inv, ← Real.exp_neg, neg_neg]
          ring
      _ ≤ Real.exp (Cs * k) ^ 2 * Real.exp (Cn * k) ^ 4 * Real.exp (Cq * k) := by gcongr
      _ = _ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          exact congrArg Real.exp (by push_cast; ring)
  have hi := (hv i).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg C))
  have hj := (hv j).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg C))
  rw [pairCur]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖arrR (p.matOf (Real.exp (-(Cs * k))) Z₁)
    (p.colsOf (p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r))) (pinC t) q i‖ -
      ‖arrR (p.matOf (Real.exp (-(Cs * k))) Z₁)
        (p.colsOf (p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r))) (pinC t) q j‖)]

/-! ### The two estimates -/

/-- The estimate at one radius, on its successful exteriors. -/
theorem layer_average : ∀ C Cg Cn Cp : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → 1 ≤ Cp → ∃ W₀ : ℝ,
    ∀ W : ℝ, W₀ ≤ W → ∀ Cs Cq D η : ℝ, 0 < Cs → 0 < Cq → 0 < η → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ)
    [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (R : ℝ)
    (Z₁ Z₂ : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ) (a b : κ → ℝ) (q : Site N → ℂ) (i j : κ),
    r₀ ≤ r → IsSquare C Cg Cn r k p → 60 * Real.sqrt r ≤ R → R ≤ 70 * Real.sqrt r →
    TwoExt r W p z₀ Z₁ Z₂ → PinBox (r ^ (-W)) a b → NearPair Cp r p i j →
    (∀ x, p.radOf x < 80 * Real.sqrt r → q x = 0) → vecSq q ≤ Real.exp (Cq * k) →
    let ε := Real.exp (-(Cs * k))
    ∫⁻ t, (GoodExt r W Cn p (p.matOf ε Z₂) a b R).indicator
        (fun t => ENNReal.ofReal (pairCur r ε p Z₁ q i j t)) t ∂boxLaw a b ≤
      ENNReal.ofReal (Real.exp (η * r ^ (0.9 : ℝ))) * cenPower ε p Z₂ q a b +
        ENNReal.ofReal (Real.exp (-(D * k))) := by
  intro C Cg Cn Cp hC hCg hCn hCp
  obtain ⟨W₁, S⟩ := array_signed_pair C Cg Cn Cp hC hCg hCn hCp
  obtain ⟨W₂, G⟩ := layer_drive C Cg Cn hC hCg hCn
  refine ⟨max (max W₁ W₂) (Cn + 2), fun W hW Cs Cq D η hCs hCq hη => ?_⟩
  simp only [max_le_iff] at hW
  obtain ⟨⟨w1, w2⟩, w3⟩ := hW
  have h3 : 0 < η / 3 := by linarith
  obtain ⟨K, I⟩ := inner_compare C Cg Cn W hC hCg hCn w3
  obtain ⟨r₁, S⟩ := S W w1 Cs (η / 3) hCs h3
  obtain ⟨r₂, G⟩ := G W w2 Cs (η / 3) hCs h3
  obtain ⟨r₃, I⟩ := I Cs Cq (D + η) hCs hCq
  obtain ⟨r₄, r4, P⟩ := main_power K h3
  refine ⟨max (max r₁ r₂) (max r₃ r₄), ?_⟩
  intro r k N _ κ _ _ p R Z₁ Z₂ z₀ a b q i j hr hsq hR hR' hZ hB hij hq hq2 ε
  simp only [max_le_iff] at hr
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hr
  have r1 : 1 ≤ r := r4.trans g4
  have r0 : 0 < r := by linarith
  have hk : r ≤ k := hsq.range.2.1
  have hh := hsq.patch.mesh_pos
  have hL : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have ha : 0 ≤ layerA r W Cn := (mul_pos hB.pos (Real.rpow_pos_of_pos r0 _)).le
  have ε0 : 0 < ε := Real.exp_pos _
  have εh : 0 < ε * p.h ^ 2 := by positivity
  have hA1 : HasHeight (ε * p.h ^ 2) (p.matOf ε Z₁) := (ext_solves hsq.patch ε0 hZ.first).1
  have hA2 : HasHeight (ε * p.h ^ 2) (p.matOf ε Z₂) := (ext_solves hsq.patch ε0 hZ.second).1
  have : ∀ l, IsProbabilityMeasure (pinLaw (a l) (b l)) := main_prob hB
  obtain ⟨T, hT⟩ : ∃ T, T = p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r) := ⟨_, rfl⟩
  have hTR : T ∩ p.cellsIn R = p.cellsRing (20 * Real.sqrt r) R := by
    ext l
    simp only [hT, Finset.mem_inter, Patch.cellsRing, Patch.cellsIn, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h x hx => ⟨(h.1 x hx).1, h.2 x hx⟩, fun h => ⟨fun x hx => ⟨(h x hx).1,
      (h x hx).2.trans (by linarith)⟩, fun x hx => (h x hx).2⟩⟩
  have hring : ∀ l ∈ p.cellsRing (40 * Real.sqrt r) (56 * Real.sqrt r), l ∈ T ∩ p.cellsIn R :=
    fun l hl => by
      rw [hTR]
      simp only [Patch.cellsRing, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact fun x hx => ⟨by linarith [(hl x hx).1], by linarith [(hl x hx).2]⟩
  have hi := hring i hij.radii.1
  have hj := hring j hij.radii.2
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = GoodExt r W Cn p (p.matOf ε Z₂) a b R := ⟨_, rfl⟩
  have hSm : MeasurableSet S₀ := by
    rw [hS₀]
    exact (main_success_closed εh hA2 _ ha _ _ _ _ _).measurableSet
  have hSc : ∀ t t' : κ → ℝ, (∀ l ∉ p.cellsIn R, t l = t' l) → t ∈ S₀ → t' ∈ S₀ :=
    fun t t' h ht => by
      rw [hS₀] at ht ⊢
      exact main_success_congr h ht
  obtain ⟨X, hX⟩ : ∃ X : (κ → ℝ) → ℝ≥0∞, ∀ t, X t = ENNReal.ofReal
      |(star (arrR (p.matOf ε Z₁) (p.colsOf T) (pinC t) q i) *
        arrR (p.matOf ε Z₁) (p.colsOf T) (pinC t) q j).im| := ⟨_, fun _ => rfl⟩
  have hXm : Measurable X := by
    rw [funext hX]
    exact main_cur_measurable εh hA1 _ q i j
  have hXc : (fun t => ENNReal.ofReal (pairCur r ε p Z₁ q i j t)) = X := by
    funext t
    rw [hX, pairCur, hT]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (η / 3 * r ^ (0.9 : ℝ)) := ⟨_, rfl⟩
  have E0 : 0 < E := hE ▸ Real.exp_pos _
  -- the first array at fixed pins outside `R`
  have fib : ∀ s, lmarginal (fun l => pinLaw (a l) (b l)) (p.cellsIn R) (S₀.indicator X) s ≤
      S₀.indicator (fun t => ENNReal.ofReal
        (E * driveSq r W Cn p T (p.matOf ε Z₁) R q t)) s := by
    intro s
    have hup : ∀ y : p.cellsIn R → ℝ, ∀ l ∉ p.cellsIn R,
        s l = Function.updateFinset s (p.cellsIn R) y l := fun y l hl => by
      simp [Function.updateFinset, hl]
    by_cases hs : s ∈ S₀
    · obtain ⟨Z', hZ', F⟩ := main_fold hsq.patch (I := p.cellsIn R) (T := T) (hT ▸ hZ.first) ε s
      obtain ⟨Y, hY⟩ : ∃ Y : (κ → ℝ) → ℝ≥0∞, ∀ t, Y t = ENNReal.ofReal
          |(star (arrR (p.matOf ε Z') (p.colsOf (T ∩ p.cellsIn R)) (pinC t) q i) *
            arrR (p.matOf ε Z') (p.colsOf (T ∩ p.cellsIn R)) (pinC t) q j).im| :=
        ⟨_, fun _ => rfl⟩
      have hYm : Measurable Y := by
        rw [funext hY]
        exact main_cur_measurable εh (ext_solves hsq.patch ε0 hZ').1 _ q i j
      have e1 : lmarginal (fun l => pinLaw (a l) (b l)) (p.cellsIn R) (S₀.indicator X) s =
          lmarginal (fun l => pinLaw (a l) (b l)) (p.cellsIn R) Y s := by
        unfold lmarginal
        refine lintegral_congr fun y => ?_
        have h1 := F (pinC (Function.updateFinset s (p.cellsIn R) y))
          (pinC (Function.updateFinset s (p.cellsIn R) y))
          (fun m _ hm => by rw [pinC, ← hup y m hm]) (fun _ _ _ => rfl) q
        rw [Set.indicator_of_mem (hSc s _ (hup y) hs), hX, hY, h1 i hi, h1 j hj]
      have e2 : ∀ (t : κ → ℝ), ∀ l ∈ T ∩ p.cellsIn R,
          arrR (p.matOf ε Z') (p.colsOf (T ∩ p.cellsIn R)) (pinC t) q l =
            arrR (p.matOf ε Z₁) (p.colsOf T)
              (fun m => ((if m ∈ p.cellsIn R then t m else s m : ℝ) : ℂ)) q l := fun t l hl =>
        (F _ _ (fun m _ hm => by rw [ite_eq_right hm]) (fun m _ hm => by
          rw [ite_eq_left hm, pinC]) q l hl).symm
      have e3 : ∀ t t' : κ → ℝ, (∀ l ∈ p.cellsIn R, t l = t' l) → Y t = Y t' := fun t t' h => by
        have h1 : (fun m => ((if m ∈ p.cellsIn R then t m else s m : ℝ) : ℂ)) =
            fun m => ((if m ∈ p.cellsIn R then t' m else s m : ℝ) : ℂ) := by
          funext m
          by_cases hm : m ∈ p.cellsIn R
          · rw [ite_eq_left hm, ite_eq_left hm, h m hm]
          · rw [ite_eq_right hm, ite_eq_right hm]
        rw [hY, hY, e2 t i hi, e2 t j hj, e2 t' i hi, e2 t' j hj, h1]
      have e4 : vecSq (arrR (p.matOf ε Z') (p.colsOf (T ∩ p.cellsIn R))
          (dampAt 0 (layerA r W Cn) Finset.univ) q) =
            driveSq r W Cn p T (p.matOf ε Z₁) R q s := by
        rw [vecSq, driveSq]
        refine (Finset.sum_subset (Finset.subset_univ (T ∩ p.cellsIn R))
          fun l _ hl => ?_).symm.trans (Finset.sum_congr rfl fun l hl => ?_)
        · have h1 : ∀ x, p.colsOf (T ∩ p.cellsIn R) x l = 0 := fun x => by
            rw [main_col, ite_eq_right hl]
          simp only [arrR, arrV, h1, dotProduct, Complex.ofReal_zero, zero_mul,
            Finset.sum_const_zero, norm_zero]
          norm_num
        · rw [F (dampAt (fun m => if m ∈ p.cellsIn R then 0 else s m) (layerA r W Cn) (p.cellsIn R))
            (dampAt 0 (layerA r W Cn) Finset.univ) (fun m _ hm => by simp [dampAt, hm])
            (fun m _ hm => by simp [dampAt, hm]) q l hl]
      have h1 := S r k N κ p R Z' i j a b q g1 hsq hR hR' (hTR ▸ hZ') hB hij
        (fun x hx => hq x (by
          obtain ⟨l, hl, hx⟩ := hx
          simp only [Patch.cellsRing, Finset.mem_filter, Finset.mem_univ, true_and] at hl
          have := (hl x hx).2
          have : 0 < Real.sqrt r := Real.sqrt_pos.2 r0
          linarith))
      rw [← hTR, ← hE, ← layerA, e4] at h1
      rw [Set.indicator_of_mem hs, e1, main_marg_local _ _ hYm e3, lintegral_congr hY]
      exact h1
    · rw [Set.indicator_of_notMem hs]
      unfold lmarginal
      refine (lintegral_congr fun y => ?_).trans_le (lintegral_zero).le
      exact Set.indicator_of_notMem (fun h => hs (hSc _ s (fun l hl => (hup y l hl).symm) h)) _
  -- the second array
  have hD : ∀ t, S₀.indicator (fun t => ENNReal.ofReal
      (E * driveSq r W Cn p T (p.matOf ε Z₁) R q t)) t ≤
        ENNReal.ofReal (E * r ^ K) * S₀.indicator (fun t => ENNReal.ofReal
          (driveSq r W Cn p Finset.univ (p.matOf ε Z₂) R q t)) t +
            ENNReal.ofReal (E * Real.exp (-((D + η) * k))) := by
    intro t
    by_cases ht : t ∈ S₀
    · have h1 := I r k N κ p R Z₁ Z₂ z₀ q t g3 hsq hR hR' hZ hq hq2
      have rK := Real.rpow_nonneg r0.le K
      have d0 : 0 ≤ driveSq r W Cn p Finset.univ (p.matOf ε Z₂) R q t :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) d0) (by positivity), hT, mul_assoc,
        ← mul_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 E0.le)
    · rw [Set.indicator_of_notMem ht]
      exact zero_le
  have main := G r k N κ p R Z₂ z₀ a b q g2 hsq hR hR' hZ.second hZ.coeff.1 hZ.coeff.2 hB
  rw [← hE] at main
  have hprob : IsProbabilityMeasure (boxLaw a b) := by
    unfold boxLaw
    infer_instance
  rw [hXc, ← hS₀]
  calc ∫⁻ t, S₀.indicator X t ∂boxLaw a b
      = ∫⁻ t, lmarginal (fun l => pinLaw (a l) (b l)) (p.cellsIn R) (S₀.indicator X) t
          ∂boxLaw a b := (main_int_marg _ _ (hXm.indicator hSm)).symm
    _ ≤ _ := lintegral_mono fun t => (fib t).trans (hD t)
    _ = ENNReal.ofReal (E * r ^ K) * ∫⁻ t, S₀.indicator (fun t => ENNReal.ofReal
          (driveSq r W Cn p Finset.univ (p.matOf ε Z₂) R q t)) t ∂boxLaw a b +
            ENNReal.ofReal (E * Real.exp (-((D + η) * k))) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (E * r ^ K) * (ENNReal.ofReal E * cenPower ε p Z₂ q a b) +
          ENNReal.ofReal (E * Real.exp (-((D + η) * k))) := by
        rw [hS₀]
        exact add_le_add_left (mul_le_mul_right main _) _
    _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
          (ENNReal.ofReal_le_ofReal ?_)
        · have h1 := P r g4
          rw [← hE] at h1
          calc E * r ^ K * E ≤ E * E * E := by gcongr
            _ = _ := by
                rw [hE, ← Real.exp_add, ← Real.exp_add]
                exact congrArg Real.exp (by ring)
        · have h1 : r ^ (0.9 : ℝ) ≤ k := (Real.rpow_le_self_of_one_le r1 (by norm_num)).trans hk
          have h2 := mul_le_mul_of_nonneg_left h1 h3.le
          rw [hE, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_pos hη (r0.trans_le hk)]

/-- (50.6) [eq:P75]. The real pins are independent and uniform on the full intervals, common to the
two arrays; the first array is arbitrary inside the radius `20 √r`; both have the height
`e^{-Cs k}`. In §50 one has `r = k = u`. -/
theorem layer_transfer : ∀ C Cg Cn Cp : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → 1 ≤ Cp → ∃ W₀ : ℝ,
    ∀ W : ℝ, W₀ ≤ W → ∀ Cs Cq D η : ℝ, 0 < Cs → 0 < Cq → 0 < η → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ)
    [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ)
    (Z₁ Z₂ : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ) (a b : κ → ℝ) (q : Site N → ℂ) (i j : κ),
    r₀ ≤ r → IsSquare C Cg Cn r k p → TwoExt r W p z₀ Z₁ Z₂ → PinBox (r ^ (-W)) a b →
    NearPair Cp r p i j → (∀ x, p.radOf x < 80 * Real.sqrt r → q x = 0) →
    vecSq q ≤ Real.exp (Cq * k) →
    let ε := Real.exp (-(Cs * k))
    ∫⁻ t, ENNReal.ofReal (pairCur r ε p Z₁ q i j t) ∂boxLaw a b ≤
      ENNReal.ofReal (Real.exp (η * r ^ (0.9 : ℝ))) * cenPower ε p Z₂ q a b +
        ENNReal.ofReal (Real.exp (-(D * k))) := by
  intro C Cg Cn Cp hC hCg hCn hCp
  obtain ⟨W₀, H⟩ := layer_average C Cg Cn Cp hC hCg hCn hCp
  refine ⟨W₀, fun W hW Cs Cq D η hCs hCq hη => ?_⟩
  obtain ⟨r₁, H⟩ := H W hW Cs Cq (D + 1) (η / 2) hCs hCq (half_pos hη)
  obtain ⟨r₂, F⟩ := array_failure C Cg Cn W (2 * Cs + 4 * Cn + Cq + D + 1) hC hCg hCn
  obtain ⟨r₃, -, P₁⟩ := main_power (Cn + 2) (half_pos hη)
  obtain ⟨r₄, -, P₂⟩ := main_power (Cn + 3) one_pos
  refine ⟨max (max (max r₁ r₂) (max r₃ r₄)) (max 11 (C ^ 2)), ?_⟩
  intro r k N _ κ _ _ p Z₁ Z₂ z₀ a b q i j hr hsq hZ hB hij hq hq2 ε
  simp only [max_le_iff] at hr
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, g5, g6⟩ := hr
  have r1 : 1 ≤ r := by linarith
  have r0 : 0 < r := by linarith
  have hk : r ≤ k := hsq.range.2.1
  have hh := hsq.patch.mesh_pos
  have ha : 0 ≤ layerA r W Cn := (mul_pos hB.pos (Real.rpow_pos_of_pos r0 _)).le
  have ε0 : 0 < ε := Real.exp_pos _
  have εh : 0 < ε * p.h ^ 2 := by positivity
  have hA1 : HasHeight (ε * p.h ^ 2) (p.matOf ε Z₁) := (ext_solves hsq.patch ε0 hZ.first).1
  have hA2 : HasHeight (ε * p.h ^ 2) (p.matOf ε Z₂) := (ext_solves hsq.patch ε0 hZ.second).1
  obtain ⟨st, hst⟩ : ∃ st, st = layerStep r p := ⟨_, rfl⟩
  obtain ⟨st0, st1⟩ : 0 < st ∧ st⁻¹ ≤ r ^ Cn := hst ▸ main_step hsq r1 hCn
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊10 * Real.sqrt r / st⌋₊ + 1 := ⟨_, rfl⟩
  have hMup : ∀ m : ℕ, m < M ↔ 60 * Real.sqrt r + m * st ≤ 70 * Real.sqrt r := fun m => by
    rw [hM, Nat.lt_succ_iff, Nat.le_floor_iff (div_nonneg (by positivity) st0.le),
      le_div_iff₀ st0]
    constructor <;> intro h <;> linarith
  have hMr : (M : ℝ) ≤ r ^ (Cn + 2) := by
    have h1 : (M : ℝ) ≤ 10 * Real.sqrt r / st + 1 := by
      rw [hM, Nat.cast_add_one]
      exact add_le_add_left (Nat.floor_le (div_nonneg (by positivity) st0.le)) _
    have h2 : Real.sqrt r ≤ r := (Real.sqrt_le_sqrt (le_mul_of_one_le_left r0.le r1)).trans
      (Real.sqrt_mul_self r0.le).le
    have h3 : 1 ≤ r ^ Cn := Real.one_le_rpow r1 (by linarith)
    have h4 : r ^ (Cn + 2) = r ^ Cn * r * r := by
      rw [show Cn + 2 = Cn + 1 + 1 by ring, Real.rpow_add_one r0.ne', Real.rpow_add_one r0.ne']
    have h5 : 10 * Real.sqrt r / st ≤ 10 * r * r ^ Cn := by
      rw [div_eq_mul_inv]
      gcongr
    have h6 : 1 ≤ r ^ Cn * r := one_le_mul_of_one_le_of_one_le h3 r1
    rw [h4]
    nlinarith
  -- the current
  obtain ⟨X, hX⟩ : ∃ X : (κ → ℝ) → ℝ≥0∞, ∀ t, X t = ENNReal.ofReal (pairCur r ε p Z₁ q i j t) :=
    ⟨_, fun _ => rfl⟩
  have hXm : Measurable X := by
    rw [funext hX]
    exact main_cur_measurable εh hA1 _ q i j
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set (κ → ℝ), ∀ m, S m =
      GoodExt r W Cn p (p.matOf ε Z₂) a b (60 * Real.sqrt r + m * st) := ⟨_, fun _ => rfl⟩
  have hSm : ∀ m, MeasurableSet (S m) := fun m => by
    rw [hS]
    exact (main_success_closed εh hA2 _ ha _ _ _ _ _).measurableSet
  obtain ⟨Ev, hEv⟩ : ∃ Ev : Set (κ → ℝ), Ev = {t | ∀ m : ℕ,
      60 * Real.sqrt r + m * st ≤ 70 * Real.sqrt r → t ∉ S m} := ⟨_, rfl⟩
  have hfail : boxLaw a b Ev ≤
      ENNReal.ofReal (Real.exp (-((2 * Cs + 4 * Cn + Cq + D + 1) * k))) := by
    have h1 := F r k N κ p _ _ a b g2 hsq εh hA2 hB
    simp only [← hst, ← hS] at h1
    rwa [hEv]
  -- the bound by the height
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = C ^ 2 * Real.exp ((2 * Cs + 4 * Cn + Cq) * k) := ⟨_, rfl⟩
  have hcap : ∀ t, X t ≤ ENNReal.ofReal Bd := fun t => by
    rw [hX, hBd]
    exact ENNReal.ofReal_le_ofReal (main_cap (by linarith) hsq hA1 hq2 i j t)
  have hpt : ∀ t, X t ≤ (∑ m ∈ Finset.range M, (S m).indicator X t) +
      Ev.indicator (fun _ => ENNReal.ofReal Bd) t := fun t => by
    by_cases ht : t ∈ Ev
    · rw [Set.indicator_of_mem ht]
      exact (hcap t).trans le_add_self
    · rw [Set.indicator_of_notMem ht, add_zero]
      rw [hEv] at ht
      simp only [Set.mem_ofPred_eq, not_forall, not_not] at ht
      obtain ⟨m, hm, h1⟩ := ht
      refine le_trans (le_of_eq (Set.indicator_of_mem h1 X).symm)
        (Finset.single_le_sum (f := fun m => (S m).indicator X t) (fun _ _ => zero_le)
          (Finset.mem_range.2 ((hMup m).2 hm)))
  have hone : ∀ m ∈ Finset.range M, ∫⁻ t, (S m).indicator X t ∂boxLaw a b ≤
      ENNReal.ofReal (Real.exp (η / 2 * r ^ (0.9 : ℝ))) * cenPower ε p Z₂ q a b +
        ENNReal.ofReal (Real.exp (-((D + 1) * k))) := fun m hm => by
    have h1 := H r k N κ p (60 * Real.sqrt r + m * st) Z₁ Z₂ z₀ a b q i j g1 hsq
      (le_add_of_nonneg_right (by positivity)) ((hMup m).1 (Finset.mem_range.1 hm)) hZ hB hij hq hq2
    rw [hS, funext hX]
    exact h1
  have hk0 : 0 < k := r0.trans_le hk
  calc ∫⁻ t, ENNReal.ofReal (pairCur r ε p Z₁ q i j t) ∂boxLaw a b
      = ∫⁻ t, X t ∂boxLaw a b := lintegral_congr fun t => (hX t).symm
    _ ≤ ∫⁻ t, ((∑ m ∈ Finset.range M, (S m).indicator X t) +
          Ev.indicator (fun _ => ENNReal.ofReal Bd) t) ∂boxLaw a b := lintegral_mono hpt
    _ = (∑ m ∈ Finset.range M, ∫⁻ t, (S m).indicator X t ∂boxLaw a b) +
          ∫⁻ t, Ev.indicator (fun _ => ENNReal.ofReal Bd) t ∂boxLaw a b := by
        rw [lintegral_add_left (Finset.measurable_fun_sum _ fun m _ => hXm.indicator (hSm m)),
          lintegral_finsetSum _ fun m _ => hXm.indicator (hSm m)]
    _ ≤ M * (ENNReal.ofReal (Real.exp (η / 2 * r ^ (0.9 : ℝ))) * cenPower ε p Z₂ q a b +
          ENNReal.ofReal (Real.exp (-((D + 1) * k)))) + ENNReal.ofReal Bd *
            ENNReal.ofReal (Real.exp (-((2 * Cs + 4 * Cn + Cq + D + 1) * k))) := by
        refine add_le_add ?_ ((lintegral_indicator_const_le _ _).trans (by gcongr))
        refine (Finset.sum_le_card_nsmul _ _ _ hone).trans (le_of_eq ?_)
        rw [Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal (M * Real.exp (η / 2 * r ^ (0.9 : ℝ))) * cenPower ε p Z₂ q a b +
          ENNReal.ofReal (M * Real.exp (-((D + 1) * k)) +
            Bd * Real.exp (-((2 * Cs + 4 * Cn + Cq + D + 1) * k))) := by
        have hBd0 : 0 ≤ Bd := by
          rw [hBd]
          positivity
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul
          (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul hBd0,
          ENNReal.ofReal_natCast]
        ring
    _ ≤ _ := by
        refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
          (ENNReal.ofReal_le_ofReal ?_)
        · calc _ ≤ Real.exp (η / 2 * r ^ (0.9 : ℝ)) * Real.exp (η / 2 * r ^ (0.9 : ℝ)) := by
                gcongr
                exact hMr.trans (P₁ r g3)
            _ = _ := by
                rw [← Real.exp_add]
                exact congrArg Real.exp (by ring)
        · have h1 : Bd * Real.exp (-((2 * Cs + 4 * Cn + Cq + D + 1) * k)) =
              C ^ 2 * Real.exp (-((D + 1) * k)) := by
            rw [hBd, mul_assoc, ← Real.exp_add]
            exact congrArg (fun x => C ^ 2 * Real.exp x) (by ring)
          have h2 : (M : ℝ) + C ^ 2 ≤ r ^ (Cn + 3) := by
            have h3 : r ^ (Cn + 3) = r ^ (Cn + 2) * r := by
              rw [show Cn + 3 = Cn + 2 + 1 by ring, Real.rpow_add_one r0.ne']
            have h4 : r ≤ r ^ (Cn + 2) := by
              simpa using Real.rpow_le_rpow_of_exponent_le r1 (show (1 : ℝ) ≤ Cn + 2 by linarith)
            rw [h3]
            nlinarith
          have h5 : r ^ (Cn + 3) ≤ Real.exp k := (P₂ r g4).trans (Real.exp_le_exp.2 (by
            rw [one_mul]
            exact (Real.rpow_le_self_of_one_le r1 (by norm_num)).trans hk))
          rw [h1, ← add_mul]
          calc _ ≤ Real.exp k * Real.exp (-((D + 1) * k)) := by
                gcongr
                exact h2.trans h5
            _ = _ := by
                rw [← Real.exp_add]
                exact congrArg Real.exp (by ring)

end AndersonEdge.Layers
