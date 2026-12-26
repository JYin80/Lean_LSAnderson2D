module

public import AndersonEdge.Layers.LiteralPath
public import AndersonEdge.Layers.Undamp

/-!
# The two arrays

The readings of the second array against its central reading without damping, (50.5) [eq:P74], and
the readings of the first array against those of the second at zero real pins, §50.3
[sub:propagation-3].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Layers

open Readings Pins Anderson2D.Boundary

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `‖y_R‖²`: the readings of the cells in `T` inside the radius `R`, with the damping `-i a₁` and
zero real pins there, and the real pins `t` at the other cells. -/
def driveSq (r W Cn : ℝ) (p : Patch N κ) (T : Finset κ) (A : Matrix (Site N) (Site N) ℂ) (R : ℝ)
    (q : Site N → ℂ) (t : κ → ℝ) : ℝ :=
  ∑ l ∈ T ∩ p.cellsIn R, ‖arrR A (p.colsOf T) (dampAt (fun m => if m ∈ p.cellsIn R then 0 else t m)
    (layerA r W Cn) (p.cellsIn R)) q l‖ ^ 2

/-- The exteriors `Z₁`, `Z₂` of the two arrays agree off the square of radius `20 √r`, §50
[sec:propagation]; `Z₁` is arbitrary inside, and `Z₂` has the central term `z₀`. -/
structure TwoExt (r W : ℝ) (p : Patch N κ) (z₀ : ℂ) (Z₁ Z₂ : Matrix (Site N) (Site N) ℂ) :
    Prop where
  /-- The first array: readings between the radii `20 √r` and `76 √r`. -/
  first : p.IsExt (p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r)) 0 Z₁
  /-- The second array: readings in every cell. -/
  second : p.IsExt Finset.univ z₀ Z₂
  /-- The central coefficient. -/
  coeff : z₀.im ≤ 0 ∧ ‖z₀‖ ≤ r ^ (-W)
  /-- The common part. -/
  agree : ∀ x y, 20 * Real.sqrt r ≤ p.radOf x ∨ 20 * Real.sqrt r ≤ p.radOf y → Z₁ x y = Z₂ x y

/-! ### The success set is closed -/

section Success

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The damped coefficients are passive. -/
private theorem compare_damp_im (t : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (S : Finset ι) (j : ι) :
    (dampAt t a S j).im ≤ 0 := by
  unfold dampAt
  split_ifs <;> simp [ha]

/-- The inverse at the damped coefficients depends continuously on the real pins. -/
private theorem compare_inv_continuous {ε a₁ : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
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
  exact (hM.matrix_det.inv₀ fun t => (arr_isUnit hε h J (compare_damp_im t ha S)).1.ne_zero).smul
    hM.matrix_adjugate

/-- The success set is closed, §50.1 [sub:propagation-1]: the box is compact, and the layer
determinant is continuous. -/
private theorem compare_success_closed {ε a₁ : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (ha : 0 ≤ a₁) (B : ℝ) (a b : ι → ℝ) (R P : Finset ι) :
    IsClosed (SuccessExt A J a₁ B a b R P) := by
  have hdet : Continuous fun t : ι → ℝ => layerDet A J a₁ R P t := by
    have h1 : Continuous fun t : ι → ℝ => arrY A J (dampAt t a₁ R) :=
      (continuous_const.matrix_mul (compare_inv_continuous hε h J ha R)).matrix_mul
        continuous_const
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

omit [DecidableEq ι] in
/-- Almost every configuration lies in the box. -/
private theorem compare_ae_box {w : ℝ} {a b : ι → ℝ} (hB : PinBox w a b) :
    ∀ᵐ t ∂boxLaw a b, t ∈ Set.Icc a b := by
  have : ∀ j, IsProbabilityMeasure (pinLaw (a j) (b j)) := fun j => by
    have h1 := (hB.left j).2
    have h2 := (hB.right j).1
    have h3 := hB.pos
    constructor
    rw [pinLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top]
  have h : ∀ᵐ t ∂boxLaw a b, ∀ j, t j ∈ Set.Icc (a j) (b j) := ae_all_iff.2 fun j =>
    (measurePreserving_eval (fun j => pinLaw (a j) (b j)) j).quasiMeasurePreserving.ae
      (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _)
  filter_upwards [h] with t ht
  exact ⟨fun j => (ht j).1, fun j => (ht j).2⟩

end Success

/-! ### The matrix of the array -/

section Height

omit [NeZero N] [Fintype κ] [DecidableEq κ] in
/-- The pencil has the height `ε h²`. -/
private theorem compare_height (ε : ℝ) (p : Patch N κ) {Z : Matrix (Site N) (Site N) ℂ}
    (hZ : HasHeight 0 Z) : HasHeight (ε * p.h ^ 2) (p.matOf ε Z) := by
  refine ⟨by rw [Patch.matOf, Matrix.transpose_sub, hZ.symm, Matrix.transpose_smul,
    Matrix.transpose_one], ?_⟩
  have e : (2 * Complex.I)⁻¹ • ((p.matOf ε Z).conjTranspose - p.matOf ε Z) -
      ((ε * p.h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) =
        (2 * Complex.I)⁻¹ • (Z.conjTranspose - Z) -
          ((0 : ℝ) : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) := by
    rw [Patch.matOf, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_zero, zero_mul,
      sub_zero]
    have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    linear_combination (((ε * p.h ^ 2 : ℝ) : ℂ) * (1 : Matrix (Site N) (Site N) ℂ) x y) * hI
  rw [e]
  exact hZ.height

end Height

/-! ### The readings against the central reading -/

/-- The cost `18 r^{17 Cn}` is absorbed in the exponential. -/
private theorem compare_cost (Cn : ℝ) {η : ℝ} (hη : 0 < η) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
    18 * r ^ (17 * Cn) ≤ Real.exp (η * r ^ (0.9 : ℝ)) := by
  have h1 : (fun r : ℝ => Real.log 18 + 17 * Cn * Real.log r) =o[Filter.atTop]
      fun r : ℝ => r ^ (0.9 : ℝ) :=
    (Asymptotics.isLittleO_const_left.2 (Or.inr
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by norm_num))))).add
      ((isLittleO_log_rpow_atTop (by norm_num)).const_mul_left _)
  obtain ⟨r₀, h2⟩ := Filter.eventually_atTop.1 (h1.bound hη)
  refine ⟨max r₀ 1, le_max_right _ _, fun r hr => ?_⟩
  have r0 : 0 < r := by linarith [(le_max_right r₀ 1).trans hr]
  have h3 := h2 r ((le_max_left _ _).trans hr)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg r0.le _)] at h3
  calc _ = Real.exp (Real.log 18 + 17 * Cn * Real.log r) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos r0,
          mul_comm (Real.log r)]
    _ ≤ _ := Real.exp_le_exp.2 ((le_abs_self _).trans h3)

/-- `‖y_R‖²` against the readings with the real pins inside, at a point of the box. -/
private theorem compare_drive {r W Cn ε : ℝ} (hr : 1 ≤ r) (hCn : 0 ≤ Cn) (hε : 0 < ε)
    (p : Patch N κ) {A : Matrix (Site N) (Site N) ℂ} (hA : HasHeight ε A) (R : ℝ) (q : Site N → ℂ)
    {a b t : κ → ℝ} (hB : PinBox (r ^ (-W)) a b) (ht : t ∈ Set.Icc a b) :
    driveSq r W Cn p Finset.univ A R q t ≤ 9 * r ^ (16 * Cn) *
      ∑ l ∈ p.cellsIn R, ‖arrR A (p.colsOf Finset.univ)
        (dampAt t (layerA r W Cn) (p.cellsIn R)) q l‖ ^ 2 := by
  have r0 : 0 < r := by linarith
  have hw := hB.pos
  have ha : 0 < layerA r W Cn := mul_pos hw (Real.rpow_pos_of_pos r0 _)
  have h1 := drive_compare hε hw.le ha hA (p.colsOf Finset.univ) (R := p.cellsIn R) (t := t)
    (t' := fun m => if m ∈ p.cellsIn R then 0 else t m) (fun l hl => ite_eq_right hl) (fun l => by
      have h2 : |t l| ≤ 2 * r ^ (-W) :=
        abs_le.2 ⟨(hB.left l).1.trans (ht.1 l), (ht.2 l).trans (hB.right l).2⟩
      split_ifs
      · rwa [zero_sub, abs_neg]
      · rw [sub_self, abs_zero]
        positivity) q
  rw [driveSq, Finset.univ_inter]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h3 : 2 * r ^ (-W) / layerA r W Cn = 2 * r ^ (8 * Cn) := by
    rw [layerA, Real.rpow_neg r0.le (8 * Cn)]
    field_simp
  have h4 : 1 ≤ r ^ (8 * Cn) := Real.one_le_rpow hr (by positivity)
  have h5 : r ^ (16 * Cn) = (r ^ (8 * Cn)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul r0.le]
    exact congrArg (r ^ ·) (by push_cast; ring)
  rw [h3, h5]
  nlinarith

/-- (50.5) [eq:P74]: the second array on the successful exteriors against the undamped central
reading, for every source. -/
theorem layer_drive : ∀ C Cg Cn : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W →
    ∀ Cs η : ℝ, 0 < Cs → 0 < η → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ]
    [DecidableEq κ] (p : Patch N κ) (R : ℝ) (Z : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ)
    (a b : κ → ℝ) (q : Site N → ℂ), r₀ ≤ r → IsSquare C Cg Cn r k p → 60 * Real.sqrt r ≤ R →
    R ≤ 70 * Real.sqrt r → p.IsExt Finset.univ z₀ Z → z₀.im ≤ 0 → ‖z₀‖ ≤ r ^ (-W) →
    PinBox (r ^ (-W)) a b →
    let A := p.matOf (Real.exp (-(Cs * k))) Z
    ∫⁻ t, (GoodExt r W Cn p A a b R).indicator
        (fun t => ENNReal.ofReal (driveSq r W Cn p Finset.univ A R q t)) t ∂boxLaw a b ≤
      ENNReal.ofReal (Real.exp (η * r ^ (0.9 : ℝ))) *
        ∫⁻ t, ENNReal.ofReal (‖arrV A (p.colsOf Finset.univ) (pinC t) q
          fun x => p.h ^ 2 * p.o x‖ ^ 2) ∂boxLaw a b := by
  intro C Cg Cn hC hCg hCn
  obtain ⟨W₁, F⟩ := fine_last C Cg Cn hC hCg hCn
  obtain ⟨W₂, L⟩ := literal_last C Cg Cn hC hCg hCn
  obtain ⟨Cu, hCu, U⟩ := undamp_all
  obtain ⟨r₃, G⟩ := layer_factor Cu Cn hCu hCn
  refine ⟨max W₁ W₂, fun W hW Cs η hCs hη => ?_⟩
  obtain ⟨w1, w2⟩ := max_le_iff.1 hW
  obtain ⟨r₁, F⟩ := F W w1 Cs (η / 2) hCs (half_pos hη)
  obtain ⟨r₂, L⟩ := L W w2 Cs (η / 2) hCs (half_pos hη)
  obtain ⟨r₄, h4, E⟩ := compare_cost Cn (half_pos hη)
  refine ⟨max (max r₁ r₂) (max r₃ r₄), ?_⟩
  intro r k N _ κ _ _ p R Z z₀ a b q hr hsq hR hR' hZ hz hz' hB A
  simp only [max_le_iff] at hr
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hr
  have r1 : 1 ≤ r := h4.trans g4
  have r0 : 0 < r := by linarith
  have hh := hsq.patch.mesh_pos
  have hw := hB.pos
  have ha : 0 ≤ layerA r W Cn := (mul_pos hw (Real.rpow_pos_of_pos r0 _)).le
  have haw : layerA r W Cn ≤ r ^ (-W) := mul_le_of_le_one_right hw.le
    (Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith))
  have ε0 : 0 < Real.exp (-(Cs * k)) * p.h ^ 2 := by positivity
  have hA : HasHeight (Real.exp (-(Cs * k)) * p.h ^ 2) A := compare_height _ p hZ.passive
  obtain ⟨S, hS⟩ : ∃ S, S = GoodExt r W Cn p A a b R := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    rw [hS]
    exact (compare_success_closed ε0 hA _ ha _ _ _ _ _).measurableSet
  obtain ⟨f, hf⟩ : ∃ f : κ → (κ → ℝ) → ℝ≥0∞, ∀ l t, f l t = S.indicator (fun t => ENNReal.ofReal
      (‖arrR A (p.colsOf Finset.univ) (dampAt t (layerA r W Cn) (p.cellsIn R)) q l‖ ^ 2)) t :=
    ⟨_, fun _ _ => rfl⟩
  have hfm : ∀ l, Measurable (f l) := fun l => by
    rw [funext (hf l)]
    refine Measurable.indicator (Continuous.measurable ?_) hSm
    exact ENNReal.continuous_ofReal.comp (((continuous_const.dotProduct
      ((compare_inv_continuous ε0 hA _ ha _).matrix_mulVec continuous_const)).norm).pow 2)
  have hpin : ∀ l ∈ p.cellsIn R, ∫⁻ t, f l t ∂boxLaw a b ≤
      ENNReal.ofReal (Real.exp (η / 2 * r ^ (0.9 : ℝ))) * cenMean r W Cn p A a b R q :=
    fun l hl => by
      rw [lintegral_congr (hf l), hS]
      by_cases hp : p.IsLiteral
      · exact L r k N κ p R Z z₀ a b q l g2 hsq hp hR hR' hZ hz hz' hB hl
      · exact F r k N κ p R Z z₀ a b q l g1 hsq hp hR hR' hZ hz hz' hB hl
  have hn : ((p.cellsIn R).card : ℝ) ≤ r ^ Cn :=
    (Nat.cast_le.2 (Finset.card_le_univ _)).trans hsq.card
  have hcen : cenMean r W Cn p A a b R q ≤ ENNReal.ofReal 2 *
      ∫⁻ t, ENNReal.ofReal (‖arrV A (p.colsOf Finset.univ) (pinC t) q
        fun x => p.h ^ 2 * p.o x‖ ^ 2) ∂boxLaw a b :=
    (U (Site N) κ _ _ _ a b A (p.colsOf Finset.univ) (p.cellsIn R) q _ ε0 hA hB ha haw).trans
      (by gcongr; exact G r W _ g3 hn)
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ t, ENNReal.ofReal (‖arrV A (p.colsOf Finset.univ) (pinC t) q
        fun x => p.h ^ 2 * p.o x‖ ^ 2) ∂boxLaw a b := ⟨_, rfl⟩
  rw [← hI] at hcen ⊢
  have hpt : ∀ᵐ t ∂boxLaw a b, (GoodExt r W Cn p A a b R).indicator
      (fun t => ENNReal.ofReal (driveSq r W Cn p Finset.univ A R q t)) t ≤
        ENNReal.ofReal (9 * r ^ (16 * Cn)) * ∑ l ∈ p.cellsIn R, f l t := by
    filter_upwards [compare_ae_box hB] with t ht
    rw [← hS]
    simp only [hf]
    by_cases h1 : t ∈ S
    · simp only [Set.indicator_of_mem h1]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (compare_drive r1 (by linarith) ε0 p hA R q hB ht)
    · rw [Set.indicator_of_notMem h1]
      exact zero_le
  calc _ ≤ ∫⁻ t, ENNReal.ofReal (9 * r ^ (16 * Cn)) * ∑ l ∈ p.cellsIn R, f l t ∂boxLaw a b :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (9 * r ^ (16 * Cn)) * ∑ l ∈ p.cellsIn R, ∫⁻ t, f l t ∂boxLaw a b := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun l _ => hfm l]
    _ ≤ ENNReal.ofReal (9 * r ^ (16 * Cn)) * ((p.cellsIn R).card *
          (ENNReal.ofReal (Real.exp (η / 2 * r ^ (0.9 : ℝ))) * (ENNReal.ofReal 2 * I))) := by
        gcongr
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun l hl => (hpin l hl).trans (by gcongr)
    _ = ENNReal.ofReal (9 * r ^ (16 * Cn) * ((p.cellsIn R).card *
          (Real.exp (η / 2 * r ^ (0.9 : ℝ)) * 2))) * I := by
        rw [ENNReal.ofReal_mul (show 0 ≤ 9 * r ^ (16 * Cn) by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_natCast]
        ring
    _ ≤ _ := by
        gcongr
        have e1 : r ^ (17 * Cn) = r ^ (16 * Cn) * r ^ Cn := by
          rw [← Real.rpow_add r0]
          exact congrArg (r ^ ·) (by ring)
        have e2 : Real.exp (η * r ^ (0.9 : ℝ)) =
            Real.exp (η / 2 * r ^ (0.9 : ℝ)) * Real.exp (η / 2 * r ^ (0.9 : ℝ)) := by
          rw [← Real.exp_add]
          exact congrArg Real.exp (by ring)
        have h5 := E r g4
        rw [e1] at h5
        rw [e2]
        have p1 := Real.exp_pos (η / 2 * r ^ (0.9 : ℝ))
        have p2 := Real.rpow_pos_of_pos r0 (16 * Cn)
        calc _ ≤ 9 * r ^ (16 * Cn) * (r ^ Cn * (Real.exp (η / 2 * r ^ (0.9 : ℝ)) * 2)) := by gcongr
          _ = 18 * (r ^ (16 * Cn) * r ^ Cn) * Real.exp (η / 2 * r ^ (0.9 : ℝ)) := by ring
          _ ≤ _ := by gcongr

/-! ### Distances and cells -/

section Geometry

private theorem compare_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem compare_torus (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, compare_cyc, compare_cyc]

private theorem compare_self (h : ℝ) (x : Site N) : sdist h x x = 0 := by
  simp [sdist, compare_torus]

omit [NeZero N] in
private theorem compare_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  simp only [sdist, torusDist, cyclicDist, min_comm]

omit [NeZero N] in
private theorem compare_nonneg {h : ℝ} (hh : 0 < h) (x y : Site N) : 0 ≤ sdist h x y :=
  mul_nonneg hh.le (Nat.cast_nonneg _)

private theorem compare_tri {h : ℝ} (hh : 0 < h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  have h3 : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [compare_torus]
    omega
  have h4 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h3
  simp only [sdist]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h4 hh.le

private theorem compare_step {h : ℝ} (hh : 0 < h) {d : Site N} (hd : d = (1, 0) ∨ d = (0, 1))
    (x : Site N) : sdist h x (x + d) ≤ h := by
  have h1 : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod N).trans_le (Nat.mod_le _ _))
  have h2 : (-1 : ZMod N).valMinAbs.natAbs ≤ 1 := by rwa [ZMod.natAbs_valMinAbs_neg]
  have a : torusDist x (x + d) ≤ 1 := by
    rcases hd with rfl | rfl <;> simpa [compare_torus] using h2
  have b : (torusDist x (x + d) : ℝ) ≤ 1 := by exact_mod_cast a
  exact mul_le_of_le_one_right hh.le b

omit [NeZero N] in
/-- Two sites of a rectangle of scale `ρ` are at distance at most `C ρ`. -/
private theorem compare_diam {h ρ C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h ρ C Q)
    {x y : Site N} (hx : x ∈ Q) (hy : y ∈ Q) : sdist h x y ≤ C * ρ := by
  obtain ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩ := hQ
  have key : ∀ (c : ZMod N) (i j m : ℕ), i < m → j < m →
      cyclicDist (c + (i : ZMod N)) (c + (j : ZMod N)) ≤ m := by
    intro c i j m hi hj
    rw [cyclicDist, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    rcases le_total i j with hij | hij
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_right _ _).trans ((Nat.mod_le _ _).trans (by omega))
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  simp only [Packet.latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hy
  obtain ⟨i, ⟨i1, i2⟩, rfl⟩ := hx
  obtain ⟨j, ⟨j1, j2⟩, rfl⟩ := hy
  have h1 : (cyclicDist (a.1 + (i.1 : ZMod N)) (a.1 + (j.1 : ZMod N)) : ℝ) ≤ m₁ := by
    exact_mod_cast key a.1 _ _ _ i1 j1
  have h2 : (cyclicDist (a.2 + (i.2 : ZMod N)) (a.2 + (j.2 : ZMod N)) : ℝ) ≤ m₂ := by
    exact_mod_cast key a.2 _ _ _ i2 j2
  rw [sdist, torusDist, Nat.cast_max, mul_max_of_nonneg _ _ hh.le]
  exact max_le ((mul_le_mul_of_nonneg_left h1 hh.le).trans u1)
    ((mul_le_mul_of_nonneg_left h2 hh.le).trans u2)

omit [Fintype κ] [DecidableEq κ] in
/-- The radii of two sites differ by at most their distance. -/
private theorem compare_rad (p : Patch N κ) (hh : 0 < p.h) (x y : Site N) :
    p.radOf x ≤ sdist p.h x y + p.radOf y :=
  compare_tri hh x y 0

/-- A reading vanishes off its cell. -/
private theorem compare_supp {h ρ C η : ℝ} {Q : Finset (Site N)} {e : Site N → ℝ}
    (H : IsReading h ρ C η Q e) {x : Site N} (hx : e x ≠ 0) : x ∈ Q := by
  obtain ⟨Q', hQ, -, h1⟩ := H.supp
  by_contra h2
  exact hx (h1 x fun h3 => h2 (hQ h3))

omit [DecidableEq κ] in
/-- The sites between the radii `24 √r` and `36 √r` have distance at least `2 √r` from the outside
of the cells between the radii `20 √r` and `R`. -/
private theorem compare_away {C Cg Cn r k R : ℝ} {p : Patch N κ} (hsq : IsSquare C Cg Cn r k p)
    (hC : 1 ≤ C) (hL : C ≤ Real.sqrt r) (hR : 60 * Real.sqrt r ≤ R) {T : Finset κ}
    (hT : ∀ l, l ∈ T ↔ l ∈ p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r) ∧ l ∈ p.cellsIn R) :
    {x | 24 * Real.sqrt r ≤ p.radOf x ∧ p.radOf x ≤ 36 * Real.sqrt r} ⊆
      p.awayFrom (p.regionOf T)ᶜ (2 * Real.sqrt r) := by
  classical
  intro x hx y hy
  have hh := hsq.patch.mesh_pos
  by_contra hd
  rw [not_le] at hd
  refine hy ?_
  have h1 := compare_rad p hh x y
  have h2 := compare_rad p hh y x
  rw [compare_comm] at h2
  obtain ⟨l, -, hl⟩ := hsq.lower y (by linarith [hx.2])
  have h3 : ∀ z ∈ p.cell l, 20 * Real.sqrt r ≤ p.radOf z ∧ p.radOf z ≤ 60 * Real.sqrt r :=
    fun z hz => by
      have a1 := compare_diam hh (hsq.patch.box l) hz hl
      have a2 : C * p.ρ ≤ C := mul_le_of_le_one_right (by linarith) hsq.patch.scale_le
      have a3 := compare_rad p hh z y
      have a4 := compare_rad p hh y z
      rw [compare_comm] at a4
      constructor <;> linarith [hx.1, hx.2]
  refine ⟨l, (hT l).2 ⟨?_, ?_⟩, hl⟩
  · rw [Patch.cellsRing, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun z hz => ⟨(h3 z hz).1, by
      linarith [(h3 z hz).2, Real.sqrt_nonneg r]⟩⟩
  · rw [Patch.cellsIn, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun z hz => (h3 z hz).2.trans hR⟩

end Geometry

/-! ### The cutoff -/

section Cutoff

private theorem compare_clamp (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

omit [DecidableEq κ] in
/-- The cutoff of §50.3 [sub:propagation-3]: zero inside the radius `25 √r`, one outside `35 √r`,
and constant on the support of each reading. -/
private theorem compare_cutoff {C Cg Cn r k : ℝ} {p : Patch N κ} (hsq : IsSquare C Cg Cn r k p)
    (hC : 1 ≤ C) (hr : 1 < r) (hL : 2 * C + 2 * C ^ 3 ≤ Real.sqrt r) :
    ∃ χ : Site N → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, p.radOf x ≤ 25 * Real.sqrt r → χ x = 0) ∧
      (∀ x, 35 * Real.sqrt r ≤ p.radOf x → χ x = 1) ∧ (∀ x y, |χ x - χ y| ≤ sdist p.h x y) ∧
      ∀ l, ∃ c : ℝ, ∀ x, p.e l x ≠ 0 → χ x = c := by
  classical
  have hp := hsq.patch
  have hh := hp.mesh_pos
  obtain ⟨L, hLe⟩ : ∃ L, L = Real.sqrt r := ⟨_, rfl⟩
  rw [← hLe] at hL ⊢
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have L0 : 0 < L := by linarith
  have hρ : C * p.ρ ≤ C := mul_le_of_le_one_right (by linarith) hp.scale_le
  have hs : ∀ l, ∃ y, p.e l y ≠ 0 := fun l => by
    by_contra h1
    push Not at h1
    have h2 := (hp.read l).total
    have h3 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
    simp only [Packet.latPair, h1, zero_mul, Finset.sum_const_zero, mul_zero] at h2
    norm_num at h2
    linarith
  choose y hy using hs
  have diam : ∀ l x x', p.e l x ≠ 0 → p.e l x' ≠ 0 → sdist p.h x x' ≤ C * p.ρ :=
    fun l x x' h1 h2 => compare_diam hh (hp.box l) (compare_supp (hp.read l) h1)
      (compare_supp (hp.read l) h2)
  obtain ⟨I, hI⟩ : ∃ I : Finset (κ × Site N), ∀ i, i ∈ I ↔ p.e i.1 i.2 ≠ 0 :=
    ⟨Finset.univ.filter fun i => p.e i.1 i.2 ≠ 0, fun i => by simp⟩
  have hne : I.Nonempty := by
    obtain ⟨l, -⟩ := hsq.centre
    exact ⟨(l, y l), (hI _).2 (hy l)⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + 2 * C ^ 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  obtain ⟨f, hf⟩ : ∃ f : Site N → ℝ, ∀ x, f x =
      I.inf' hne fun i => p.radOf (y i.1) + M * sdist p.h x i.2 := ⟨_, fun _ => rfl⟩
  have up : ∀ x i, i ∈ I → f x ≤ p.radOf (y i.1) + M * sdist p.h x i.2 := fun x i hi => by
    rw [hf]
    exact Finset.inf'_le _ hi
  have lip : ∀ x x', f x ≤ f x' + M * sdist p.h x x' := fun x x' => by
    obtain ⟨i, hi, h1⟩ := Finset.exists_mem_eq_inf' hne
      fun i => p.radOf (y i.1) + M * sdist p.h x' i.2
    rw [hf x', h1]
    have h2 := mul_le_mul_of_nonneg_left (compare_tri hh x x' i.2) (zero_le_one.trans hM1)
    linarith [up x i hi]
  have low : ∀ x, p.radOf x - C ≤ f x := fun x => by
    rw [hf]
    refine Finset.le_inf' _ _ fun i hi => ?_
    have h1 := compare_rad p hh x i.2
    have h2 := compare_rad p hh i.2 (y i.1)
    have h3 := diam i.1 i.2 (y i.1) ((hI i).1 hi) (hy _)
    have h4 := le_mul_of_one_le_left (compare_nonneg hh x i.2) hM1
    linarith
  have high : ∀ x, p.radOf x ≤ 75 * L → f x ≤ p.radOf x + C + M * C := fun x hx => by
    obtain ⟨l, -, hl⟩ := hsq.lower x (by rwa [← hLe])
    have h1 := up x (l, y l) ((hI _).2 (hy l))
    have h2 := compare_diam hh (hp.box l) hl (compare_supp (hp.read l) (hy l))
    have h3 := compare_rad p hh (y l) x
    rw [compare_comm] at h3
    have h4 := mul_le_mul_of_nonneg_left (h2.trans hρ) (zero_le_one.trans hM1)
    simp only at h1
    linarith
  have flat : ∀ l x, p.e l x ≠ 0 → f x = p.radOf (y l) := fun l x hx => by
    refine le_antisymm ?_ ?_
    · have h1 := up x (l, x) ((hI _).2 hx)
      simp only at h1
      rwa [compare_self, mul_zero, add_zero] at h1
    · rw [hf]
      refine Finset.le_inf' _ _ fun i hi => ?_
      have hi' := (hI i).1 hi
      have d0 := compare_nonneg hh x i.2
      by_cases hil : i.1 = l
      · rw [hil]
        exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hM1) d0)
      · have h1 : i.2 ∉ p.cell l := fun h2 =>
          Finset.disjoint_left.1 (hp.disj _ _ hil) (compare_supp (hp.read i.1) hi') h2
        have h2 := (hp.read l).margin x hx i.2 h1
        rw [div_le_iff₀ (by linarith)] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C by linarith)
        have h4 := compare_rad p hh (y l) x
        have h5 := compare_rad p hh x i.2
        have h6 := compare_rad p hh i.2 (y i.1)
        have h7 := diam l (y l) x (hy l) hx
        have h8 := diam i.1 i.2 (y i.1) hi' (hy _)
        have h9 : M * sdist p.h x i.2 =
            sdist p.h x i.2 + 2 * C * (sdist p.h x i.2 * C) := by rw [hM]; ring
        rw [h9]
        linarith
  have hMC : M * C = C + 2 * C ^ 3 := by rw [hM]; ring
  have hML : M ≤ 8 * L := by
    have : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
    rw [hM]
    linarith
  refine ⟨fun x => max 0 (min 1 ((f x - 26 * L) / (8 * L))),
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun x hx => ?_,
    fun x hx => ?_, fun x x' => ?_, fun l =>
      ⟨max 0 (min 1 ((p.radOf (y l) - 26 * L) / (8 * L))), fun x hx => by simp only [flat l x hx]⟩⟩
  · refine max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ ?_))
    · linarith [high x (by linarith)]
    · linarith
  · have h1 : 1 ≤ (f x - 26 * L) / (8 * L) := by
      rw [le_div_iff₀ (by linarith)]
      linarith [low x]
    simp only [min_eq_left h1]
    exact max_eq_right zero_le_one
  · refine (compare_clamp _ _).trans ?_
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (show 0 < 8 * L by linarith),
      div_le_iff₀ (by linarith)]
    have h1 := lip x x'
    have h2 := lip x' x
    rw [compare_comm p.h x' x] at h2
    have h3 := mul_le_mul_of_nonneg_left hML (compare_nonneg hh x x')
    rw [abs_le]
    constructor <;> linarith

end Cutoff

/-! ### The commutator of the hopping and the cutoff -/

section Commutator

/-- One direction of the bond identity: the forcing is bounded by the local norms. -/
private theorem compare_bond {h : ℝ} (hh : 0 < h) {d : Site N} (hd : d = (1, 0) ∨ d = (0, 1))
    {χ : Site N → ℝ} {Y : Set (Site N)} (h1 : ∀ x y, |χ x - χ y| ≤ sdist h x y)
    (h2 : ∀ x, χ x ≠ χ (x + d) → x ∈ Y ∧ x + d ∈ Y) (u v : Site N → ℂ) :
    ‖∑ x, ((χ (x + d) - χ x : ℝ) : ℂ) * (u x * v (x + d) - u (x + d) * v x)‖ ^ 2 ≤
      (bondOn Y u + massOn h Y u) * (bondOn Y v + massOn h Y v) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : (Site N → ℂ) → Site N → ℝ, ∀ g x, F g x =
      if x ∈ Y ∧ x + d ∈ Y then ‖g (x + d) - g x‖ ^ 2 + h ^ 2 * ‖g x‖ ^ 2 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have F0 : ∀ g x, 0 ≤ F g x := fun g x => by
    rw [hF]
    split_ifs <;> positivity
  have sum : ∀ g, ∑ x, F g x ≤ bondOn Y g + massOn h Y g := fun g => by
    rw [bondOn, massOn, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have a1 : (if x ∈ Y ∧ x + d ∈ Y then ‖g (x + d) - g x‖ ^ 2 else 0) ≤
        (if x ∈ Y ∧ x + (1, 0) ∈ Y then ‖g (x + (1, 0)) - g x‖ ^ 2 else 0) +
          if x ∈ Y ∧ x + (0, 1) ∈ Y then ‖g (x + (0, 1)) - g x‖ ^ 2 else 0 := by
      rcases hd with rfl | rfl
      · refine le_add_of_nonneg_right ?_
        split_ifs <;> positivity
      · refine le_add_of_nonneg_left ?_
        split_ifs <;> positivity
    have a2 : (if x ∈ Y ∧ x + d ∈ Y then h ^ 2 * ‖g x‖ ^ 2 else 0) ≤
        h ^ 2 * if x ∈ Y then ‖g x‖ ^ 2 else 0 := by
      by_cases hx : x ∈ Y
      · rw [ite_eq_left hx]
        split_ifs <;> first | exact le_rfl | positivity
      · rw [ite_eq_right fun h' => hx h'.1, ite_eq_right hx, mul_zero]
    refine le_trans (le_of_eq ?_) (add_le_add a1 a2)
    rw [hF]
    split_ifs <;> simp
  have pt : ∀ x, ‖((χ (x + d) - χ x : ℝ) : ℂ) * (u x * v (x + d) - u (x + d) * v x)‖ ≤
      Real.sqrt (F u x) * Real.sqrt (F v x) := fun x => by
    by_cases hx : χ x = χ (x + d)
    · rw [hx, sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    · rw [← Real.sqrt_mul (F0 u x)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [hF, hF, ite_eq_left (h2 x hx), ite_eq_left (h2 x hx)]
      have b1 : |χ (x + d) - χ x| ≤ h := by
        rw [abs_sub_comm]
        exact (h1 x (x + d)).trans (compare_step hh hd x)
      have b2 : ‖u x * v (x + d) - u (x + d) * v x‖ ≤
          ‖u x‖ * ‖v (x + d) - v x‖ + ‖u (x + d) - u x‖ * ‖v x‖ := by
        rw [← norm_mul, ← norm_mul]
        refine le_trans (le_of_eq (congrArg _ ?_)) (norm_sub_le _ _)
        ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have b3 := mul_le_mul b1 b2 (norm_nonneg _) hh.le
      refine (pow_le_pow_left₀ (by positivity) b3 2).trans ?_
      nlinarith [sq_nonneg (‖v (x + d) - v x‖ * ‖u (x + d) - u x‖ - h ^ 2 * (‖u x‖ * ‖v x‖))]
  have c1 : ‖∑ x, ((χ (x + d) - χ x : ℝ) : ℂ) * (u x * v (x + d) - u (x + d) * v x)‖ ≤
      ∑ x, Real.sqrt (F u x) * Real.sqrt (F v x) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => pt x)
  refine (pow_le_pow_left₀ (norm_nonneg _) c1 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  simp only [Real.sq_sqrt (F0 _ _)]
  exact mul_le_mul (sum u) (sum v) (Finset.sum_nonneg fun x _ => F0 v x)
    ((Finset.sum_nonneg fun x _ => F0 u x).trans (sum u))

/-- The antisymmetric bond identity of §50.3 [sub:propagation-3]. -/
private theorem compare_antisymm (χ : Site N → ℝ) (u v : Site N → ℂ) :
    ∑ x, ∑ y, u x * (hopping N x y * ((χ y - χ x : ℝ) : ℂ) * v y) =
      (∑ x, ((χ (x + (1, 0)) - χ x : ℝ) : ℂ) * (u x * v (x + (1, 0)) - u (x + (1, 0)) * v x)) +
        ∑ x, ((χ (x + (0, 1)) - χ x : ℝ) : ℂ) *
          (u x * v (x + (0, 1)) - u (x + (0, 1)) * v x) := by
  have row : ∀ x, ∑ y, u x * (hopping N x y * ((χ y - χ x : ℝ) : ℂ) * v y) =
      (u x * (((χ (x + (1, 0)) - χ x : ℝ) : ℂ) * v (x + (1, 0))) +
        u x * (((χ (x - (1, 0)) - χ x : ℝ) : ℂ) * v (x - (1, 0)))) +
      (u x * (((χ (x + (0, 1)) - χ x : ℝ) : ℂ) * v (x + (0, 1))) +
        u x * (((χ (x - (0, 1)) - χ x : ℝ) : ℂ) * v (x - (0, 1)))) := fun x => by
    simp only [hopping, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul, mul_add, mul_ite,
      mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have shift : ∀ d : Site N, ∑ x, u x * (((χ (x - d) - χ x : ℝ) : ℂ) * v (x - d)) =
      ∑ x, u (x + d) * (((χ x - χ (x + d) : ℝ) : ℂ) * v x) := fun d => by
    rw [← Equiv.sum_comp (Equiv.addRight d)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  simp only [row, Finset.sum_add_distrib, shift]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

/-- The forcing of the cutoff against a test function. -/
private theorem compare_forcing {h : ℝ} (hh : 0 < h) {χ : Site N → ℝ} {Y : Set (Site N)}
    (h1 : ∀ x y, |χ x - χ y| ≤ sdist h x y)
    (h2 : ∀ d : Site N, d = (1, 0) ∨ d = (0, 1) → ∀ x, χ x ≠ χ (x + d) → x ∈ Y ∧ x + d ∈ Y)
    (u v : Site N → ℂ) :
    ‖∑ x, ∑ y, u x * (hopping N x y * ((χ y - χ x : ℝ) : ℂ) * v y)‖ ^ 2 ≤
      4 * ((bondOn Y u + massOn h Y u) * (bondOn Y v + massOn h Y v)) := by
  rw [compare_antisymm]
  have a := compare_bond hh (Or.inl rfl) h1 (h2 _ (Or.inl rfl)) u v
  have b := compare_bond hh (Or.inr rfl) h1 (h2 _ (Or.inr rfl)) u v
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ x, ((χ (x + (1, 0)) - χ x : ℝ) : ℂ) *
    (u x * v (x + (1, 0)) - u (x + (1, 0)) * v x) := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S, S = ∑ x, ((χ (x + (0, 1)) - χ x : ℝ) : ℂ) *
    (u x * v (x + (0, 1)) - u (x + (0, 1)) * v x) := ⟨_, rfl⟩
  rw [← hS] at a ⊢
  rw [← hS'] at b ⊢
  have c := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le S S') 2
  nlinarith [sq_nonneg (‖S‖ - ‖S'‖)]

end Commutator

/-! ### The two pencils -/

section Pencil

omit [NeZero N] in
/-- An entry of the pencil with the columns of the cells in `T`. -/
private theorem compare_pencil_apply (p : Patch N κ) (ε : ℝ) (Z : Matrix (Site N) (Site N) ℂ)
    (T : Finset κ) (z : κ → ℂ) (x y : Site N) :
    arrA (p.matOf ε Z) (p.colsOf T) z x y =
      Z x y - ((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * (1 : Matrix (Site N) (Site N) ℂ) x y +
        ∑ l, (p.colsOf T x l : ℂ) * z l * p.colsOf T y l := by
  rw [arrA, Matrix.add_apply, Patch.matOf, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, colC, Matrix.map_apply, Matrix.map_apply]

omit [NeZero N] in
private theorem compare_hop_symm (x y : Site N) [NeZero N] : hopping N x y = hopping N y x := by
  have e : ∀ d : Site N, (y = x + d) = (x = y - d) := fun d => by
    rw [eq_iff_iff, eq_sub_iff_add_eq, eq_comm]
  have e' : ∀ d : Site N, (y = x - d) = (x = y + d) := fun d => by
    rw [eq_iff_iff, eq_sub_iff_add_eq, eq_comm]
  simp only [hopping, Matrix.of_apply, e, e']
  ring

/-- `[L_h, χ]`: the first pencil on `χ v` against `χ` times the second one, where the two exteriors
agree and the cutoff is flat on the readings, §50.3 [sub:propagation-3]. -/
private theorem compare_commutator {C Cg Cn r k W ε : ℝ} {p : Patch N κ}
    (hsq : IsSquare C Cg Cn r k p) (hC : 1 ≤ C) (hL : C ≤ Real.sqrt r) {z₀ : ℂ}
    {Z₁ Z₂ : Matrix (Site N) (Site N) ℂ} (hZ : TwoExt r W p z₀ Z₁ Z₂) {χ : Site N → ℝ}
    (c0 : ∀ x, p.radOf x ≤ 25 * Real.sqrt r → χ x = 0)
    (c1 : ∀ x, 35 * Real.sqrt r ≤ p.radOf x → χ x = 1)
    (cf : ∀ l, ∃ c : ℝ, ∀ x, p.e l x ≠ 0 → χ x = c) (z : κ → ℂ) (x y : Site N) :
    arrA (p.matOf ε Z₁) (p.colsOf (p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r))) z x y * χ y -
      χ x * arrA (p.matOf ε Z₂) (p.colsOf Finset.univ) z x y =
        -(hopping N x y * ((χ y - χ x : ℝ) : ℂ)) := by
  classical
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hL0 : 0 < Real.sqrt r := by linarith
  have hρ : C * p.ρ ≤ C := mul_le_of_le_one_right (by linarith) hp.scale_le
  -- the columns
  have col : ∀ l, (p.colsOf (p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r)) x l : ℂ) * z l *
      p.colsOf (p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r)) y l * χ y -
        χ x * ((p.colsOf Finset.univ x l : ℂ) * z l * p.colsOf Finset.univ y l) = 0 := fun l => by
    simp only [Patch.colsOf, Matrix.of_apply, ite_eq_left (Finset.mem_univ l)]
    by_cases hl : l ∈ p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r)
    · simp only [ite_eq_left hl]
      obtain ⟨c, hc⟩ := cf l
      by_cases hx : p.e l x = 0
      · simp [hx]
      by_cases hy : p.e l y = 0
      · simp [hy]
      rw [hc x hx, hc y hy]
      ring
    · simp only [ite_eq_right hl]
      by_cases hx : p.e l x = 0
      · simp [hx]
      · have h1 : p.radOf x ≤ 25 * Real.sqrt r := by
          have hxl := compare_supp (hp.read l) hx
          by_contra h2
          refine hl ?_
          rw [Patch.cellsRing, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun w hw => ⟨?_, hsq.upper w ⟨l, Finset.mem_univ _, hw⟩⟩⟩
          have h3 := compare_rad p hh x w
          have h4 := compare_diam hh (hp.box l) hxl hw
          linarith
        simp [c0 x h1]
  -- the exteriors
  have ext : Z₁ x y * χ y - χ x * Z₂ x y = -(hopping N x y * ((χ y - χ x : ℝ) : ℂ)) := by
    by_cases hxy : χ x = χ y
    · rw [hxy, sub_self, Complex.ofReal_zero, mul_zero, neg_zero]
      by_cases h0 : χ y = 0
      · simp [h0]
      · have h1 : 20 * Real.sqrt r ≤ p.radOf y := by
          by_contra h2
          exact h0 (c0 y (by linarith))
        rw [hZ.agree x y (Or.inr h1)]
        ring
    · have h1 : 20 * Real.sqrt r ≤ p.radOf x ∨ 20 * Real.sqrt r ≤ p.radOf y := by
        by_contra h2
        rw [not_or, not_le, not_le] at h2
        exact hxy ((c0 x (by linarith)).trans (c0 y (by linarith)).symm)
      have h2 : p.radOf x ≤ 35 * Real.sqrt r ∨ p.radOf y ≤ 35 * Real.sqrt r := by
        by_contra h2
        rw [not_or, not_le, not_le] at h2
        exact hxy ((c1 x h2.1.le).trans (c1 y h2.2.le).symm)
      have hne : x ≠ y := fun h => hxy (h ▸ rfl)
      have ho : p.o x * p.o y = 0 := by
        by_contra h3
        obtain ⟨l, h4, h5⟩ := hsq.centre
        have h6 : ∀ w, p.o w ≠ 0 → χ w = 0 := fun w hw =>
          c0 w ((compare_diam hh (hp.box l) (compare_supp h5 hw) h4).trans (by linarith))
        exact hxy ((h6 x (left_ne_zero_of_mul h3)).trans (h6 y (right_ne_zero_of_mul h3)).symm)
      have key : ∀ a b, a ≠ b → p.o a * p.o b = 0 → p.radOf a ≤ 35 * Real.sqrt r →
          Z₂ a b = -hopping N a b := fun a b hab hoab ha => by
        rw [hZ.second.loc a (hsq.lower a (by linarith)) b, mul_assoc, hoab, latForm,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hab,
          Matrix.diagonal_apply_ne _ hab]
        simp
      have h3 : Z₂ x y = -hopping N x y := by
        rcases h2 with h2 | h2
        · exact key x y hne ho h2
        · have h4 := congrFun (congrFun hZ.second.passive.symm x) y
          rw [Matrix.transpose_apply] at h4
          rw [← h4, compare_hop_symm x y]
          exact key y x hne.symm (by rw [mul_comm]; exact ho) h2
      rw [hZ.agree x y h1, h3]
      push_cast
      ring
  have one : (1 : Matrix (Site N) (Site N) ℂ) x y * χ y -
      χ x * (1 : Matrix (Site N) (Site N) ℂ) x y = 0 := by
    by_cases hxy : x = y
    · rw [hxy]
      ring
    · rw [Matrix.one_apply_ne hxy]
      ring
  have col' := Finset.sum_eq_zero (s := Finset.univ) fun l _ => col l
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at col'
  rw [compare_pencil_apply, compare_pencil_apply]
  linear_combination ext + col' - ((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * one

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem compare_dot_symm {S : Matrix V V ℂ} (hS : S.transpose = S) (u v : V → ℂ) :
    (S.mulVec u) ⬝ᵥ v = u ⬝ᵥ S.mulVec v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS]

/-- `v₁ = χ v₂ - S₁⁻¹ [S, χ] v₂`, tested with `g`: symmetry replaces the adjoint, §50.3
[sub:propagation-3]. -/
private theorem compare_identity {S₁ S₂ : Matrix V V ℂ} (hS : S₁.transpose = S₁)
    (h1 : IsUnit S₁.det) (h2 : IsUnit S₂.det) {χ : V → ℂ} {q : V → ℂ} (hq : ∀ x, χ x * q x = q x)
    (g : V → ℂ) : g ⬝ᵥ S₁⁻¹.mulVec q = (g ⬝ᵥ fun x => χ x * S₂⁻¹.mulVec q x) -
      ∑ x, ∑ y, S₁⁻¹.mulVec g x * ((S₁ x y * χ y - χ x * S₂ x y) * S₂⁻¹.mulVec q y) := by
  obtain ⟨v, hv⟩ : ∃ v, v = S₂⁻¹.mulVec q := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = S₁⁻¹.mulVec g := ⟨_, rfl⟩
  have e1 : S₂.mulVec v = q := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h2, Matrix.one_mulVec]
  have e2 : S₁.mulVec u = g := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h1, Matrix.one_mulVec]
  have e3 : g ⬝ᵥ S₁⁻¹.mulVec q = u ⬝ᵥ q := by
    rw [hu, compare_dot_symm (by rw [Matrix.transpose_nonsing_inv, hS])]
  have e4 : (g ⬝ᵥ fun x => χ x * v x) = u ⬝ᵥ S₁.mulVec fun x => χ x * v x := by
    rw [← compare_dot_symm hS, e2]
  have e5 : ∑ x, ∑ y, u x * ((S₁ x y * χ y - χ x * S₂ x y) * v y) =
      (u ⬝ᵥ S₁.mulVec fun x => χ x * v x) - ∑ x, u x * (χ x * S₂.mulVec v x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [← hv, ← hu, e3, e4, e5, e1]
  simp only [hq, dotProduct]
  ring

end Pencil

/-! ### The transition region -/

section Collar

omit [Fintype κ] [DecidableEq κ] in
private theorem compare_patch_mono {C η η' : ℝ} {p : Patch N κ} (h : IsPatch C η p)
    (hη : η ≤ η') : IsPatch C η' p :=
  ⟨h.mesh_pos, h.mesh_le, h.scale_le, h.side, h.box, h.disj,
    fun l => ⟨(h.read l).toIsBump, (h.read l).total.trans hη, (h.read l).margin⟩,
    h.read_o.imp fun _ e => ⟨e.toIsBump, e.total.trans hη, e.margin⟩, h.room⟩

private theorem compare_guard_mono {C m₀ h : ℝ} {S S' : Set (Site N)} {V : Site N → ℝ}
    (hS : S' ⊆ S) (hg : GuardOK C m₀ h S V) : GuardOK C m₀ h S' V := by
  have key : ∀ f : Site N → ℝ, Packet.SuppIn S' f → Packet.SuppIn S f := fun f hf x hx =>
    hf x fun h' => hx (hS h')
  exact ⟨fun s h1 h2 a f hf => hg.small s h1 h2 a f fun x hx => hf x fun h' => hx ⟨hS h'.1, h'.2⟩,
    fun f hf => hg.lower f (key f hf), fun f g hf hg' => hg.upper f g (key f hf) (key g hg')⟩

private theorem compare_local_mono (h : ℝ) {S S' : Set (Site N)} (hS : S' ⊆ S)
    (v : Site N → ℂ) : bondOn S' v + massOn h S' v ≤ bondOn S v + massOn h S v := by
  have key : ∀ {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {a : ℝ}, (P' → P) → 0 ≤ a →
      (if P' then a else 0) ≤ if P then a else 0 := fun {P P' _ _ a} hP ha => by
    by_cases h' : P'
    · rw [ite_eq_left h', ite_eq_left (hP h')]
    · rw [ite_eq_right h']
      split_ifs
      exacts [ha, le_rfl]
  refine add_le_add (Finset.sum_le_sum fun x _ => add_le_add ?_ ?_)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _))
  · exact key (fun h' => ⟨hS h'.1, hS h'.2⟩) (sq_nonneg _)
  · exact key (fun h' => ⟨hS h'.1, hS h'.2⟩) (sq_nonneg _)
  · exact key (fun h' => hS h') (sq_nonneg _)

omit [Fintype κ] [DecidableEq κ] in
/-- On the cells in `P` only the readings of these cells act. -/
private theorem compare_restrict {C η ε : ℝ} {p : Patch N κ} (hp : IsPatch C η p) {z₀ : ℂ}
    {v φ : Site N → ℂ} {P T : Finset κ} (hPT : P ⊆ T) (h : p.SolvesCells T ε z₀ v φ) :
    p.SolvesCells P ε z₀ v φ := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨m, hm, hxm⟩ := hx
  have h1 : ∑ l ∈ T, a l * (p.e l x : ℂ) = ∑ l ∈ P, a l * p.e l x := by
    refine (Finset.sum_subset hPT fun l _ hl => ?_).symm
    have h2 : p.e l x = 0 := by
      by_contra h3
      have h4 : l ≠ m := fun h => hl (h ▸ hm)
      exact Finset.disjoint_left.1 (hp.disj l m h4) (compare_supp (hp.read l) h3) hxm
    rw [h2, Complex.ofReal_zero, mul_zero]
  rw [ha x ⟨m, hPT hm, hxm⟩, h1]

private theorem compare_local_nonneg (h : ℝ) (Y : Set (Site N)) (v : Site N → ℂ) :
    0 ≤ bondOn Y v + massOn h Y v := by
  classical
  refine add_nonneg (Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => ?_)) <;>
  · split_ifs <;> positivity

omit [Fintype κ] in
/-- The sum of the squares of a column. -/
private theorem compare_col_sq {C η : ℝ} {p : Patch N κ} (hp : IsPatch C η p) (hC : 0 ≤ C)
    (T : Finset κ) (l : κ) (g : Site N → ℂ) (hg : ∀ x, g x = (p.colsOf T x l : ℂ)) :
    vecSq g ≤ C ^ 2 := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have e : vecSq g = ∑ x, p.colsOf T x l ^ 2 := by
    rw [vecSq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e]
  by_cases hl : l ∈ T
  · have h1 : p.h * (C / p.ρ) ≤ C := by
      rw [mul_div_assoc', div_le_iff₀ hρ, mul_comm]
      exact mul_le_mul_of_nonneg_left hp.mesh_le hC
    calc _ = p.h ^ 2 * Packet.latMass p.h (p.e l) := by
          simp only [Patch.colsOf, Matrix.of_apply, ite_eq_left hl, mul_pow, ← Finset.mul_sum,
            Packet.latMass]
          ring
      _ ≤ p.h ^ 2 * (C / p.ρ) ^ 2 := by gcongr; exact (hp.read l).mass
      _ = (p.h * (C / p.ρ)) ^ 2 := by ring
      _ ≤ C ^ 2 := by gcongr
  · simp only [Patch.colsOf, Matrix.of_apply, ite_eq_right hl]
    simp [sq_nonneg]

omit [Fintype κ] [DecidableEq κ] in
/-- In the literal regime every site is a reading, and the local norms are bounded by the
readings. -/
private theorem compare_literal {p : Patch N κ} (hh : 0 < p.h) (hh1 : p.h ≤ 1) (hl : p.IsLiteral)
    {T : Finset κ} {Y : Set (Site N)} (hY : Y ⊆ p.regionOf T) (v : Site N → ℂ) :
    bondOn Y v + massOn p.h Y v ≤ 9 * ∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2 := by
  classical
  obtain ⟨y, hc, he, -⟩ := hl.site
  have hval : ∀ l, pairC p.h (p.e l) v = v (y l) := fun l => by
    have h2 : (p.h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hh.ne')
    rw [pairC, Finset.sum_eq_single (y l) (fun x _ hx => by simp [he, hx]) (by simp), he,
      ite_eq_left rfl]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  obtain ⟨F, hF⟩ : ∃ F : Site N → ℝ, ∀ x, F x = if x ∈ Y then ‖v x‖ ^ 2 else 0 := ⟨_, fun _ => rfl⟩
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    rw [hF]
    split_ifs <;> positivity
  have hsum : ∑ x, F x ≤ ∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2 := by
    calc ∑ x, F x = ∑ x ∈ Finset.univ.filter (· ∈ Y), ‖v x‖ ^ 2 := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun x _ => hF x
      _ ≤ ∑ x ∈ T.image y, ‖v x‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
          obtain ⟨l, hl, hx⟩ := hY (Finset.mem_filter.1 hx).2
          rw [hc, Finset.mem_singleton] at hx
          exact Finset.mem_image.2 ⟨l, hl, hx.symm⟩
      _ ≤ ∑ l ∈ T, ‖v (y l)‖ ^ 2 := Finset.sum_image_le_of_nonneg fun _ _ => sq_nonneg _
      _ = _ := Finset.sum_congr rfl fun l _ => by rw [hval]
  have key : ∀ d x, (if x ∈ Y ∧ x + d ∈ Y then ‖v (x + d) - v x‖ ^ 2 else 0) ≤
      2 * F (x + d) + 2 * F x := fun d x => by
    split_ifs with h
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v (x + d)) (v x)) 2
      rw [hF, hF, ite_eq_left h.1, ite_eq_left h.2]
      nlinarith [sq_nonneg (‖v (x + d)‖ - ‖v x‖)]
    · linarith [hF0 x, hF0 (x + d)]
  have shift : ∀ d, ∑ x, F (x + d) = ∑ x, F x := fun d => Equiv.sum_comp (Equiv.addRight d) F
  have h1 : bondOn Y v ≤ 8 * ∑ x, F x := by
    calc bondOn Y v ≤ ∑ x, ((2 * F (x + (1, 0)) + 2 * F x) + (2 * F (x + (0, 1)) + 2 * F x)) := by
          unfold bondOn
          refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_
          · convert key (1, 0) x
          · convert key (0, 1) x
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, shift]
          ring
  have h2 : massOn p.h Y v ≤ 1 * ∑ x, F x := by
    have e : massOn p.h Y v = p.h ^ 2 * ∑ x, F x := by
      rw [massOn]
      refine congrArg (p.h ^ 2 * ·) (Finset.sum_congr rfl fun x _ => ?_)
      rw [hF]
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_one₀ hh.le hh1) (Finset.sum_nonneg fun x _ => hF0 x)
  linarith

/-- The boundary term of (49.4) [eq:P68] at distance `2 √r`, on cells of scale `r^{-20}`. -/
private theorem compare_tail {K c S r k : ℝ} (hK : 0 < K) (hc : 0 < c) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hk : k ≤ r ^ (20 / 19 : ℝ)) (hS : (K + |S|) / (2 * c) ≤ r) :
    K * Real.exp (S * k - c * (2 * Real.sqrt r) / r ^ (-20 : ℝ)) ≤ 1 := by
  have r0 : 0 < r := by linarith
  have h1 : k ≤ r ^ 2 := hk.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num))
  have h2 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 hr
  have h3 : r ^ 3 ≤ r ^ 20 := pow_le_pow_right₀ hr (by norm_num)
  have h4 : c * (2 * Real.sqrt r) / r ^ (-20 : ℝ) = c * (2 * Real.sqrt r) * r ^ 20 := by
    rw [Real.rpow_neg r0.le, div_inv_eq_mul, ← Real.rpow_natCast]
    norm_num
  rw [div_le_iff₀ (by positivity)] at hS
  have h5 : S * k ≤ |S| * r ^ 2 := mul_le_mul (le_abs_self S) h1 (by linarith) (abs_nonneg S)
  have h6 : K + |S| * r ^ 2 ≤ (K + |S|) * r ^ 2 := by nlinarith [one_le_pow₀ hr (n := 2)]
  have h7 : (K + |S|) * r ^ 2 ≤ 2 * c * r ^ 3 := by nlinarith [pow_pos r0 2]
  have h8 : 2 * c * r ^ 3 ≤ c * (2 * Real.sqrt r) * r ^ 20 := by
    have h9 : r ^ 3 ≤ Real.sqrt r * r ^ 20 := h3.trans (le_mul_of_one_le_left (by positivity) h2)
    have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 2 * c by positivity)
    linarith
  calc _ ≤ Real.exp K * Real.exp (S * k - c * (2 * Real.sqrt r) / r ^ (-20 : ℝ)) := by
        gcongr
        linarith [Real.add_one_le_exp K]
    _ ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff, h4]
        linarith

/-- The local norms between the radii `24 √r` and `36 √r` against the readings of the cells between
`20 √r` and `R`, by (49.4) [eq:P68] in the fine regime. The power does not depend on the order. -/
private theorem compare_collar {C Cg : ℝ} (Cn : ℝ) (hC : 1 ≤ C) (hCg : 1 ≤ Cg) :
    ∃ K : ℝ, 0 < K ∧ ∀ B D : ℝ, ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ]
    [DecidableEq κ] (p : Patch N κ) (R ε : ℝ) (T : Finset κ) (z₀ : ℂ) (v : Site N → ℂ), r₀ ≤ r →
    IsSquare C Cg Cn r k p → 60 * Real.sqrt r ≤ R →
    (∀ l, l ∈ T ↔ l ∈ p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r) ∧ l ∈ p.cellsIn R) →
    0 ≤ ε → ε ≤ 1 → ‖z₀‖ ≤ r⁻¹ → p.SolvesCells T ε z₀ v 0 →
    massOn p.h Set.univ v ≤ Real.exp (B * k) →
    let Y := {x | 24 * Real.sqrt r ≤ p.radOf x ∧ p.radOf x ≤ 36 * Real.sqrt r}
    bondOn Y v + massOn p.h Y v ≤
      r ^ K * (∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2) + Real.exp (-(D * k)) := by
  obtain ⟨c₁, c, K, hc₁, hc, hK, H⟩ := interior_bound C Cg hC hCg
  refine ⟨20 * K + 1, by positivity, fun B D => ?_⟩
  refine ⟨max (max 9 K) (max (max c₁⁻¹ (C ^ 2)) ((K + |K * Cn + B + D|) / (2 * c))), ?_⟩
  intro r k N _ κ _ _ p R ε T z₀ v hr hsq hR hT hε hε1 hz₀ hv hB Y
  simp only [max_le_iff] at hr
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5⟩ := hr
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hY := compare_away hsq hC (Real.le_sqrt_of_sq_le g4) hR hT
  have hL : 0 < Real.sqrt r := Real.sqrt_pos.2 r0
  have hrK : r ^ (20 * K + 1) = r ^ (20 * K) * r := by rw [Real.rpow_add r0, Real.rpow_one]
  have hone : 1 ≤ r ^ (20 * K) := Real.one_le_rpow r1 (by positivity)
  have hs0 : 0 ≤ ∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hsq.regime with ⟨hρ, -⟩ | ⟨hl, -⟩
  · -- the fine regime
    have hrc : r⁻¹ ≤ c₁ := inv_le_of_inv_le₀ hc₁ g3
    have hm1 : 1 ≤ Real.sqrt (k / r) := by
      rw [Real.one_le_sqrt, one_le_div r0]
      exact hsq.range.2.1
    have hmρ : Real.sqrt (k / r) * p.ρ ≤ c₁ := by
      have h1 : Real.sqrt (k / r) ≤ r := by
        refine Real.sqrt_le_iff.2 ⟨r0.le, ?_⟩
        rw [div_le_iff₀ r0]
        calc k ≤ r ^ (20 / 19 : ℝ) := hsq.range.2.2
          _ ≤ r ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
          _ = _ := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc _ ≤ r * r ^ (-20 : ℝ) := by rw [hρ]; gcongr
        _ = r ^ (-19 : ℝ) := by
            nth_rewrite 1 [← Real.rpow_one r]
            rw [← Real.rpow_add r0]
            norm_num
        _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
        _ ≤ c₁ := by rwa [Real.rpow_neg_one]
    have hη : r⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos (by linarith)
    have hsub : p.regionOf T ⊆ p.regionOf Finset.univ := fun x hx => by
      obtain ⟨l, -, hl⟩ := hx
      exact ⟨l, Finset.mem_univ _, hl⟩
    have main := H N κ p (Real.sqrt (k / r)) T (compare_patch_mono hp hη) hm1
      (compare_guard_mono hsub hsq.guard) hmρ ε 0 z₀ v 0 hε hε1 (hz₀.trans hrc) hv le_rfl
      (fun g _ => by simp [pairC]) (2 * Real.sqrt r) (by positivity)
    refine (compare_local_mono p.h hY v).trans (main.trans (add_le_add ?_ ?_))
    · have h3 : p.ρ ^ (-K) = r ^ (20 * K) := by
        rw [hρ, ← Real.rpow_mul r0.le]
        exact congrArg (r ^ ·) (by ring)
      rw [h3, hrK, zero_pow two_ne_zero, add_zero, mul_comm K]
      gcongr
    · have h1 : p.h ^ (-K) ≤ Real.exp (K * Cn * k) := by
        calc p.h ^ (-K) = p.h⁻¹ ^ K := by rw [Real.rpow_neg hh.le, Real.inv_rpow hh.le]
          _ ≤ Real.exp (Cn * k) ^ K := by
              refine Real.rpow_le_rpow (inv_nonneg.2 hh.le) ?_ hK.le
              rw [← neg_neg (Cn * k), Real.exp_neg]
              exact inv_anti₀ (Real.exp_pos _) hsq.mesh
          _ = _ := by
              rw [← Real.exp_mul]
              exact congrArg Real.exp (by ring)
      have h2 := compare_tail hK hc r1 hsq.range.2.1 hsq.range.2.2 g5
      have h0 := Real.rpow_pos_of_pos hh (-K)
      have hD := Real.exp_pos (-(D * k))
      have hm0 : 0 ≤ massOn p.h Set.univ v :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by split_ifs <;> positivity)
      rw [hρ]
      calc _ ≤ K * Real.exp (K * Cn * k) *
            Real.exp (-(c * (2 * Real.sqrt r) / r ^ (-20 : ℝ))) * Real.exp (B * k) := by gcongr
        _ = K * Real.exp ((K * Cn + B + D) * k - c * (2 * Real.sqrt r) / r ^ (-20 : ℝ)) *
            Real.exp (-(D * k)) := by
            simp only [mul_assoc, ← Real.exp_add]
            exact congrArg (fun s => K * Real.exp s) (by ring)
        _ ≤ 1 * Real.exp (-(D * k)) := by gcongr
        _ = _ := one_mul _
  · -- the literal regime
    have hY' : Y ⊆ p.regionOf T := fun x hx => by
      by_contra h1
      have h2 := hY hx x h1
      rw [compare_self] at h2
      linarith
    refine (compare_literal hh (hp.mesh_le.trans hp.scale_le) hl hY' v).trans
      (le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le)
    rw [hrK]
    gcongr
    nlinarith

end Collar

/-! ### The comparison -/

section Compare

open scoped Matrix.Norms.L2Operator

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype V] in
/-- The pencil is symmetric. -/
private theorem compare_arr_symm {ε : ℝ} {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) (z : ι → ℂ) : (arrA A J z).transpose = arrA A J z := by
  rw [arrA, Matrix.transpose_add, h.symm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- The response to a source is bounded by the height. -/
private theorem compare_response {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (hA : HasHeight ε A) (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ m, (z m).im ≤ 0)
    (u : V → ℂ) : vecSq ((arrG A J z).mulVec u) ≤ ε⁻¹ ^ 2 * vecSq u := by
  have e : ∀ v : V → ℂ, vecSq v = ‖WithLp.toLp 2 v‖ ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq, vecSq]
  have h1 := (arr_isUnit hε hA J hz).2
  have h2 := (Matrix.l2_opNorm_mulVec (arrG A J z) (WithLp.toLp 2 u)).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  rw [e, e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- The readings of the response to a damped column cost `1 / a₁`, §50 [sec:propagation]. -/
private theorem compare_column {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) {A : Matrix V V ℂ}
    (hA : HasHeight ε A) (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ m, (z m).im ≤ 0) {P : Finset ι}
    (hP : ∀ m ∈ P, (z m).im ≤ -β) {j : ι} (hj : j ∈ P) :
    ∑ l ∈ P, ‖arrR A J z (fun x => (J x j : ℂ)) l‖ ^ 2 ≤ β⁻¹ ^ 2 := by
  have e : ∀ l, arrR A J z (fun x => (J x j : ℂ)) l = arrY A J z l j := fun l => by
    rw [arrR, arrV, arrY, Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.transpose_apply, colC, Matrix.map_apply]
    rfl
  have h1 := Matrix.l2_opNorm_mulVec (blkOn (arrY A J z) P P)
    (WithLp.toLp 2 (Pi.single (⟨j, hj⟩ : P) (1 : ℂ)))
  have h2 : ‖WithLp.toLp 2 ((blkOn (arrY A J z) P P).mulVec (Pi.single ⟨j, hj⟩ 1))‖ ^ 2 =
      ∑ l ∈ P, ‖arrY A J z l j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.mulVec_single_one]
    exact Finset.sum_coe_sort P fun l => ‖arrY A J z l j‖ ^ 2
  simp only [e]
  rw [← h2]
  refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans ?_) 2
  rw [PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one]
  exact (arr_blocks hε hA J hz hβ hP P).1

/-- The powers of `r` and the additive error in the comparison. -/
private theorem compare_powers {r k K₁ W Cn n X Y D₁ D₂ D K : ℝ} (hr : 18 ≤ r) (hrk : r ≤ k)
    (hK₁ : 0 < K₁) (hW : 0 ≤ W) (hCn : 0 ≤ Cn) (hK : K = 2 * K₁ + 2 * W + 17 * Cn + 1)
    (hn0 : 0 ≤ n) (hn : n ≤ r ^ Cn) (hD₂ : 0 ≤ D₂)
    (hX : X ≤ r ^ K₁ * (layerA r W Cn)⁻¹ ^ 2 + 1) (hY0 : 0 ≤ Y)
    (hY : Y ≤ r ^ K₁ * D₂ + Real.exp (-((D + K) * k))) (h : D₁ ≤ 2 * D₂ + n * (8 * (X * Y))) :
    D₁ ≤ r ^ K * D₂ + Real.exp (-(D * k)) := by
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have e1 : (layerA r W Cn)⁻¹ ^ 2 = r ^ (2 * W + 16 * Cn) := by
    rw [layerA, ← Real.rpow_add r0, ← Real.rpow_neg r0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul r0.le]
    exact congrArg (r ^ ·) (by push_cast; ring)
  have h1 : X ≤ 2 * r ^ (K₁ + 2 * W + 16 * Cn) := by
    have h2 : 1 ≤ r ^ (K₁ + 2 * W + 16 * Cn) := Real.one_le_rpow r1 (by positivity)
    rw [e1, ← Real.rpow_add r0, ← add_assoc] at hX
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = r ^ (K₁ + 2 * W + 17 * Cn) := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ rp _
  have h3 : n * (8 * (X * Y)) ≤ 16 * M * Y := by
    have h4 : r ^ Cn * r ^ (K₁ + 2 * W + 16 * Cn) = M := by
      rw [hM, ← Real.rpow_add r0]
      exact congrArg (r ^ ·) (by ring)
    calc _ ≤ r ^ Cn * (8 * (2 * r ^ (K₁ + 2 * W + 16 * Cn) * Y)) := by
          have := rp (K₁ + 2 * W + 16 * Cn)
          have a1 := mul_le_mul_of_nonneg_right h1 hY0
          have a2 : 0 ≤ 8 * (2 * r ^ (K₁ + 2 * W + 16 * Cn) * Y) := by positivity
          exact (mul_le_mul_of_nonneg_left (by linarith) hn0).trans
            (mul_le_mul_of_nonneg_right hn a2)
      _ = 16 * (r ^ Cn * r ^ (K₁ + 2 * W + 16 * Cn)) * Y := by ring
      _ = _ := by rw [h4]
  have e2 : r ^ K = M * r ^ K₁ * r := by
    nth_rewrite 3 [← Real.rpow_one r]
    rw [hM, ← Real.rpow_add r0, ← Real.rpow_add r0, hK]
    exact congrArg (r ^ ·) (by ring)
  have h5 : 1 ≤ r ^ K₁ := Real.one_le_rpow r1 hK₁.le
  have h6 : 1 ≤ M := hM ▸ Real.one_le_rpow r1 (by positivity)
  have h7 : 1 ≤ M * r ^ K₁ := one_le_mul_of_one_le_of_one_le h6 h5
  have h8 : 2 + 16 * M * r ^ K₁ ≤ r ^ K := by
    rw [e2]
    nlinarith
  have h9 : 16 * M ≤ r ^ K := by
    rw [e2]
    have : M ≤ M * r ^ K₁ := le_mul_of_one_le_right M0.le h5
    nlinarith
  have h10 : r ^ K * Real.exp (-((D + K) * k)) ≤ Real.exp (-(D * k)) := by
    have h11 : r ^ K ≤ Real.exp (K * k) := by
      rw [Real.rpow_def_of_pos r0, mul_comm]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ K0)
      linarith [Real.log_le_sub_one_of_pos r0]
    calc _ ≤ Real.exp (K * k) * Real.exp (-((D + K) * k)) := by gcongr
      _ = _ := by
          rw [← Real.exp_add]
          exact congrArg Real.exp (by ring)
  have h12 : 16 * M * Y ≤ 16 * M * r ^ K₁ * D₂ + 16 * M * Real.exp (-((D + K) * k)) := by
    calc _ ≤ 16 * M * (r ^ K₁ * D₂ + Real.exp (-((D + K) * k))) := by gcongr
      _ = _ := by ring
  have h13 := mul_le_mul_of_nonneg_right h8 hD₂
  have h14 := mul_le_mul_of_nonneg_right h9 (Real.exp_pos (-((D + K) * k))).le
  linarith

/-- The global norm of a response in terms of the source, the height and the mesh. -/
private theorem compare_global {C Cg Cn Cs B r k : ℝ} {p : Patch N κ}
    (hsq : IsSquare C Cg Cn r k p) {A : Matrix (Site N) (Site N) ℂ}
    (hA : HasHeight (Real.exp (-(Cs * k)) * p.h ^ 2) A) (J : Matrix (Site N) κ ℝ) {z : κ → ℂ}
    (hz : ∀ m, (z m).im ≤ 0) {q : Site N → ℂ} (hq : vecSq q ≤ Real.exp (B * k)) :
    massOn p.h Set.univ ((arrG A J z).mulVec q) ≤ Real.exp ((2 * Cn + 2 * Cs + B) * k) := by
  have hh := hsq.patch.mesh_pos
  have h1 := compare_response (by positivity) hA J hz q
  have h2 : p.h⁻¹ ≤ Real.exp (Cn * k) := by
    rw [← neg_neg (Cn * k), Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hsq.mesh
  have h3 : (Real.exp (-(Cs * k)))⁻¹ = Real.exp (Cs * k) := by rw [Real.exp_neg, inv_inv]
  have e : massOn p.h Set.univ ((arrG A J z).mulVec q) =
      p.h ^ 2 * vecSq ((arrG A J z).mulVec q) := by
    simp only [massOn, Set.mem_univ, ite_true, vecSq]
  rw [e]
  calc _ ≤ p.h ^ 2 * ((Real.exp (-(Cs * k)) * p.h ^ 2)⁻¹ ^ 2 * Real.exp (B * k)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = p.h⁻¹ ^ 2 * (Real.exp (-(Cs * k)))⁻¹ ^ 2 * Real.exp (B * k) := by field_simp
    _ ≤ Real.exp (Cn * k) ^ 2 * Real.exp (Cs * k) ^ 2 * Real.exp (B * k) := by
        rw [h3]
        gcongr
    _ = _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
        exact congrArg Real.exp (by push_cast; ring)

end Compare

/-- The comparison of the two damped arrays at zero real pins, at every value of the exterior pins,
§50.3 [sub:propagation-3]. The power `K` does not depend on the order `D`. -/
theorem inner_compare : ∀ C Cg Cn W : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → Cn + 2 ≤ W → ∃ K : ℝ,
    ∀ Cs Cq D : ℝ, 0 < Cs → 0 < Cq → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type)
    [Fintype κ] [DecidableEq κ] (p : Patch N κ) (R : ℝ) (Z₁ Z₂ : Matrix (Site N) (Site N) ℂ)
    (z₀ : ℂ) (q : Site N → ℂ) (t : κ → ℝ), r₀ ≤ r → IsSquare C Cg Cn r k p →
    60 * Real.sqrt r ≤ R → R ≤ 70 * Real.sqrt r → TwoExt r W p z₀ Z₁ Z₂ →
    (∀ x, p.radOf x < 80 * Real.sqrt r → q x = 0) → vecSq q ≤ Real.exp (Cq * k) →
    let ε := Real.exp (-(Cs * k))
    driveSq r W Cn p (p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r)) (p.matOf ε Z₁) R q t ≤
      r ^ K * driveSq r W Cn p Finset.univ (p.matOf ε Z₂) R q t + Real.exp (-(D * k)) := by
  intro C Cg Cn W hC hCg hCn hW
  obtain ⟨K₁, hK₁, H⟩ := compare_collar Cn hC hCg
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * K₁ + 2 * W + 17 * Cn + 1 := ⟨_, rfl⟩
  refine ⟨K, fun Cs Cq D hCs hCq => ?_⟩
  obtain ⟨r₁, H₁⟩ := H (2 * Cn + 2 * Cs + 1) 0
  obtain ⟨r₂, H₂⟩ := H (2 * Cn + 2 * Cs + Cq) (D + K)
  refine ⟨max (max r₁ r₂) (max 18 ((2 * C + 2 * C ^ 3) ^ 2)), ?_⟩
  intro r k N _ κ _ _ p R Z₁ Z₂ z₀ q t hr hsq hR hR' hZ hq hq2 ε
  simp only [max_le_iff] at hr
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hr
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have hrk := hsq.range.2.1
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hL := Real.le_sqrt_of_sq_le g4
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hL0 : C + 1 ≤ Real.sqrt r := by linarith
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have ha : 0 < layerA r W Cn :=
    mul_pos (Real.rpow_pos_of_pos r0 _) (Real.rpow_pos_of_pos r0 _)
  have hz₀ : ‖z₀‖ ≤ r⁻¹ := hZ.coeff.2.trans (by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le r1 (by linarith))
  obtain ⟨T, hTe⟩ : ∃ T, T = p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = T ∩ p.cellsIn R := ⟨_, rfl⟩
  have hQm : ∀ l, l ∈ Q ↔ l ∈ p.cellsRing (20 * Real.sqrt r) (76 * Real.sqrt r) ∧
      l ∈ p.cellsIn R := fun l => by rw [hQ, hTe, Finset.mem_inter]
  obtain ⟨z, hz⟩ : ∃ z, z = dampAt (fun m => if m ∈ p.cellsIn R then 0 else t m)
    (layerA r W Cn) (p.cellsIn R) := ⟨_, rfl⟩
  have hzi : ∀ m, (z m).im ≤ 0 := fun m => hz ▸ compare_damp_im _ ha.le _ m
  have hzP : ∀ m ∈ p.cellsIn R, (z m).im ≤ -layerA r W Cn := fun m hm => by
    simp [hz, dampAt, hm]
  obtain ⟨χ, χ1, c0, c1, cl, cf⟩ := compare_cutoff hsq hC (by linarith) hL
  obtain ⟨hA₁, S₁⟩ := ext_solves hp hε hZ.first
  obtain ⟨hA₂, S₂⟩ := ext_solves hp hε hZ.second
  rw [← hTe] at S₁
  obtain ⟨v, hv⟩ : ∃ v, v = (arrG (p.matOf ε Z₂) (p.colsOf Finset.univ) z).mulVec q := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : κ → Site N → ℂ, ∀ l x, g l x = (p.colsOf T x l : ℂ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : κ → Site N → ℂ, ∀ l, u l =
    (arrG (p.matOf ε Z₁) (p.colsOf T) z).mulVec (g l) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Set (Site N), Y =
    {x | 24 * Real.sqrt r ≤ p.radOf x ∧ p.radOf x ≤ 36 * Real.sqrt r} := ⟨_, rfl⟩
  -- the readings of the second array
  obtain ⟨D₂, hD₂⟩ : ∃ D₂, D₂ = driveSq r W Cn p Finset.univ (p.matOf ε Z₂) R q t := ⟨_, rfl⟩
  have hD₂' : D₂ = ∑ l ∈ p.cellsIn R,
      ‖arrR (p.matOf ε Z₂) (p.colsOf Finset.univ) z q l‖ ^ 2 := by
    rw [hD₂, driveSq, Finset.univ_inter, hz]
  have hq0 : ∀ x ∈ p.regionOf Finset.univ, q x = 0 := fun x hx =>
    hq x (by linarith [hsq.upper x hx])
  obtain ⟨sv, rv⟩ := S₂ z q hzi (Or.inl hq0)
  rw [← hv] at sv rv
  have sum₂ : ∑ l ∈ Q, ‖arrR (p.matOf ε Z₂) (p.colsOf Finset.univ) z q l‖ ^ 2 ≤ D₂ := by
    rw [hD₂']
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ((hQm l).1 hl).2)
      fun _ _ _ => sq_nonneg _
  have locv : bondOn Y v + massOn p.h Y v ≤ r ^ K₁ * D₂ + Real.exp (-((D + K) * k)) := by
    rw [hY]
    refine (H₂ r k N κ p R ε Q z₀ v g2 hsq hR hQm hε.le hε1 hz₀ ?_ ?_).trans ?_
    · exact compare_restrict hp (Finset.subset_univ Q) sv
    · rw [hv]
      exact compare_global hsq hA₂ _ hzi hq2
    · gcongr
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) sum₂
      rw [rv l (Finset.mem_univ l)]
  -- the responses to the columns of the first array
  have locu : ∀ l ∈ Q, bondOn Y (u l) + massOn p.h Y (u l) ≤
      r ^ K₁ * (layerA r W Cn)⁻¹ ^ 2 + 1 := fun l hl => by
    have hlT : l ∈ T := by rw [hTe]; exact ((hQm l).1 hl).1
    obtain ⟨su, ru⟩ := S₁ z (g l) hzi (Or.inr ⟨l, hlT, fun x => by
      rw [hg, Patch.colsOf, Matrix.of_apply, ite_eq_left hlT]⟩)
    rw [← hu] at su ru
    have h1 := H₁ r k N κ p R ε Q 0 (u l) g1 hsq hR hQm hε.le hε1
      (by rw [norm_zero]; positivity)
      (compare_restrict hp (fun m hm => by rw [hTe]; exact ((hQm m).1 hm).1) su) (by
        rw [hu]
        refine compare_global hsq hA₁ _ hzi ?_
        refine (compare_col_sq hp (by linarith) T l (g l) (hg l)).trans ?_
        rw [one_mul]
        have h2 : C ^ 2 ≤ (2 * C + 2 * C ^ 3) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith [Real.add_one_le_exp k])
    rw [zero_mul, neg_zero, Real.exp_zero, ← hY] at h1
    refine h1.trans ?_
    have hgl : g l = fun x => (p.colsOf T x l : ℂ) := funext (hg l)
    gcongr
    refine le_trans ?_ (compare_column (by positivity) ha hA₁ (p.colsOf T) hzi hzP
      ((hQm l).1 hl).2)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ((hQm m).1 hm).2)
        fun _ _ _ => sq_nonneg _)
    rw [ru m (by rw [hTe]; exact ((hQm m).1 hm).1), hgl]
  have h0 : 0 ≤ bondOn Y v + massOn p.h Y v := compare_local_nonneg _ _ _
  -- one reading of the first array
  have hstep : ∀ d : Site N, d = (1, 0) ∨ d = (0, 1) → ∀ x, χ x ≠ χ (x + d) →
      x ∈ Y ∧ x + d ∈ Y := fun d hd x hx => by
    have a1 := compare_step hh hd x
    have a2 := compare_rad p hh x (x + d)
    have a3 := compare_rad p hh (x + d) x
    rw [compare_comm] at a3
    have a4 : p.h ≤ 1 := hp.mesh_le.trans hp.scale_le
    have b1 : ¬ (p.radOf x ≤ 25 * Real.sqrt r ∧ p.radOf (x + d) ≤ 25 * Real.sqrt r) := fun h =>
      hx ((c0 _ h.1).trans (c0 _ h.2).symm)
    have b2 : ¬ (35 * Real.sqrt r ≤ p.radOf x ∧ 35 * Real.sqrt r ≤ p.radOf (x + d)) := fun h =>
      hx ((c1 _ h.1).trans (c1 _ h.2).symm)
    rw [hY]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra h1 <;> rw [not_le] at h1
    · exact b1 ⟨by linarith, by linarith⟩
    · exact b2 ⟨by linarith, by linarith⟩
    · exact b1 ⟨by linarith, by linarith⟩
    · exact b2 ⟨by linarith, by linarith⟩
  have one : ∀ l ∈ Q, ‖arrR (p.matOf ε Z₁) (p.colsOf T) z q l‖ ^ 2 ≤
      2 * ‖arrR (p.matOf ε Z₂) (p.colsOf Finset.univ) z q l‖ ^ 2 +
        8 * ((r ^ K₁ * (layerA r W Cn)⁻¹ ^ 2 + 1) * (bondOn Y v + massOn p.h Y v)) :=
    fun l hl => by
      have hlT : l ∈ T := by rw [hTe]; exact ((hQm l).1 hl).1
      have hgl : g l = fun x => (p.colsOf T x l : ℂ) := funext (hg l)
      have hgu : g l = fun x => (p.colsOf Finset.univ x l : ℂ) := funext fun x => by
        rw [hg, Patch.colsOf, Patch.colsOf, Matrix.of_apply, Matrix.of_apply, ite_eq_left hlT,
          ite_eq_left (Finset.mem_univ l)]
      obtain ⟨c, hc⟩ : ∃ c : ℝ, |c| ≤ 1 ∧ ∀ x, p.e l x ≠ 0 → χ x = c := by
        obtain ⟨c, hc⟩ := cf l
        by_cases h1 : ∃ x, p.e l x ≠ 0
        · obtain ⟨x, hx⟩ := h1
          exact ⟨c, by rw [← hc x hx, abs_of_nonneg (χ1 x).1]; exact (χ1 x).2, hc⟩
        · exact ⟨0, by simp, fun x hx => absurd ⟨x, hx⟩ h1⟩
      have id := compare_identity (S₁ := arrA (p.matOf ε Z₁) (p.colsOf T) z)
        (S₂ := arrA (p.matOf ε Z₂) (p.colsOf Finset.univ) z) (compare_arr_symm hA₁ _ _)
        (arr_isUnit (by positivity) hA₁ _ hzi).1 (arr_isUnit (by positivity) hA₂ _ hzi).1
        (χ := fun x => (χ x : ℂ)) (q := q) (fun x => by
          by_cases h1 : p.radOf x < 80 * Real.sqrt r
          · rw [hq x h1, mul_zero]
          · rw [c1 x (by linarith), Complex.ofReal_one, one_mul]) (g l)
      have com := fun x y => compare_commutator (ε := ε) hsq hC (by linarith) hZ c0 c1 cf z x y
      rw [← hTe] at com
      have hv' : (arrA (p.matOf ε Z₂) (p.colsOf Finset.univ) z)⁻¹.mulVec q = v := by rw [hv, arrG]
      have hu' : (arrA (p.matOf ε Z₁) (p.colsOf T) z)⁻¹.mulVec (g l) = u l := by rw [hu, arrG]
      rw [hv', hu'] at id
      simp only [com] at id
      have e1 : arrR (p.matOf ε Z₁) (p.colsOf T) z q l =
          g l ⬝ᵥ (arrA (p.matOf ε Z₁) (p.colsOf T) z)⁻¹.mulVec q := by
        rw [arrR, arrV, arrG, hgl]
      have e2 : (g l ⬝ᵥ fun x => (χ x : ℂ) * v x) =
          c * arrR (p.matOf ε Z₂) (p.colsOf Finset.univ) z q l := by
        rw [arrR, arrV, ← hv, ← hgu, dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : p.e l x = 0
        · rw [hg, Patch.colsOf, Matrix.of_apply, ite_eq_left hlT, hx, mul_zero,
            Complex.ofReal_zero, zero_mul, zero_mul, mul_zero]
        · rw [hc.2 x hx]
          ring
      have e3 : ∑ x, ∑ y, u l x * (-(hopping N x y * ((χ y - χ x : ℝ) : ℂ)) * v y) =
          -∑ x, ∑ y, u l x * (hopping N x y * ((χ y - χ x : ℝ) : ℂ) * v y) := by
        simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]
      rw [e2, e3, sub_neg_eq_add] at id
      rw [e1, id]
      have h2 := compare_forcing hh cl hstep (u l) v
      obtain ⟨E, hE⟩ : ∃ E, E = ∑ x, ∑ y,
        u l x * (hopping N x y * ((χ y - χ x : ℝ) : ℂ) * v y) := ⟨_, rfl⟩
      rw [← hE] at h2 ⊢
      obtain ⟨b, hb⟩ : ∃ b, b = arrR (p.matOf ε Z₂) (p.colsOf Finset.univ) z q l := ⟨_, rfl⟩
      rw [← hb]
      have h3 : ‖(c : ℂ) * b‖ ≤ ‖b‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hc.1
      have h4 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le ((c : ℂ) * b) E).trans
        (add_le_add_left h3 _)) 2
      have h5 := mul_le_mul_of_nonneg_right (locu l hl) h0
      nlinarith [sq_nonneg (‖b‖ - ‖E‖)]
  have total : driveSq r W Cn p T (p.matOf ε Z₁) R q t ≤
      2 * D₂ + Q.card * (8 * ((r ^ K₁ * (layerA r W Cn)⁻¹ ^ 2 + 1) *
        (bondOn Y v + massOn p.h Y v))) := by
    rw [driveSq, ← hQ, ← hz]
    refine (Finset.sum_le_sum one).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    linarith
  rw [← hTe, ← hD₂]
  refine compare_powers g3 hrk hK₁ (by linarith) (by linarith) hK (Nat.cast_nonneg _)
    ((Nat.cast_le.2 (Finset.card_le_univ Q)).trans hsq.card) ?_ le_rfl h0 locv total
  rw [hD₂']
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end AndersonEdge.Layers
