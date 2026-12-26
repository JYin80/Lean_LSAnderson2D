module

public import AndersonEdge.Shift.DiskSource
public import AndersonEdge.Shift.TileForms

/-!
# The regular part of the inverse at the contacts

(62.2) [disp:point-bridge:2]: the entries of the inverse at the contacts are the pairings of the
smooth sources `j_x`, plus one number on the diagonal, up to an error of the size of the disk.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Packet Anderson2D.Sampling

/-- `E - H = h² D` with `D = L_h + d - V/h`, §62.1 [ss:point-bridge:1]; `d = c_h - u`. -/
def sitePencil {N : ℕ} [NeZero N] (h d : ℝ) (V : Site N → ℝ) : Matrix (Site N) (Site N) ℝ :=
  (4 + h ^ 2 * d) • 1 - torusHam N fun x => h * V x

/-- The exact form of (62.2) [disp:point-bridge:2]: with `Q_x = 1_x - B f_x` one has
`B⁻¹ x y = f_y(x) + ⟨f_x, Q_y⟩ + ⟨Q_x, B⁻¹ Q_y⟩`. -/
theorem point_identity {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : Bᵀ = B)
    (hu : IsUnit B.det) (f : ι → ι → ℝ) (x y : ι) :
    let Q : ι → ι → ℝ := fun z => Pi.single z 1 - B *ᵥ f z
    B⁻¹ x y = f y x + f x ⬝ᵥ Q y + Q x ⬝ᵥ B⁻¹ *ᵥ Q y := by
  intro Q
  -- `B⁻¹ 1_y = f_y + B⁻¹ Q_y`
  have h1 : B⁻¹ *ᵥ Pi.single y 1 = f y + B⁻¹ *ᵥ Q y := by
    have e : Pi.single y 1 = B *ᵥ f y + Q y := (add_sub_cancel _ _).symm
    rw [e, mulVec_add, mulVec_mulVec, nonsing_inv_mul B hu, one_mulVec]
  have h2 : B⁻¹ x y = f y x + Pi.single x 1 ⬝ᵥ B⁻¹ *ᵥ Q y := by
    have e : B⁻¹ x y = (B⁻¹ *ᵥ Pi.single y 1) x := by rw [mulVec_single_one, col_apply]
    rw [e, h1, Pi.add_apply, single_one_dotProduct]
  -- `B` moves from `f_x` to `B⁻¹ Q_y`
  have h3 : (B *ᵥ f x) ⬝ᵥ B⁻¹ *ᵥ Q y = f x ⬝ᵥ Q y := by
    have e : B *ᵥ f x = f x ᵥ* B := by rw [← mulVec_transpose, hB]
    rw [e, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv B hu, one_mulVec]
  have h4 : (Pi.single x 1 : ι → ℝ) = B *ᵥ f x + Q x := (add_sub_cancel _ _).symm
  rw [h2, h4, add_dotProduct, h3, add_assoc]

/-! ### The pencil -/

section

variable {N : ℕ} [NeZero N]

/-- One row of `(E - H) g`. -/
private theorem pointSplit_row (h d : ℝ) (V g : Site N → ℝ) (x : Site N) :
    (sitePencil h d V *ᵥ g) x = latLap 1 g x + (h ^ 2 * d - h * V x) * g x := by
  have h2 : ((Anderson2D.hopping N).map Complex.re *ᵥ g) x =
      g (x + (1, 0)) + g (x - (1, 0)) + g (x + (0, 1)) + g (x - (0, 1)) := by
    have hre (p : Prop) [Decidable p] :
        (if p then (1 : ℂ) else 0).re = if p then (1 : ℝ) else 0 := by
      split_ifs <;> simp
    simp only [Matrix.mulVec, dotProduct, Anderson2D.hopping, Matrix.map_apply, Matrix.of_apply,
      Complex.add_re, hre, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold sitePencil torusHam latLap
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, h2]
  ring

/-- The pencil `E - H` of §62.1 [ss:point-bridge:1] is symmetric. -/
theorem pointSplit_symm (h d : ℝ) (V : Site N → ℝ) :
    (sitePencil h d V)ᵀ = sitePencil h d V := by
  have hsym (x y : Site N) : Anderson2D.hopping N y x = Anderson2D.hopping N x y := by
    have h1 (e : Site N) : (x = y + e) = (y = x - e) :=
      propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
    have h2 (e : Site N) : (x = y - e) = (y = x + e) :=
      propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
    simp only [Anderson2D.hopping, Matrix.of_apply, h1, h2]
    ring
  unfold sitePencil torusHam
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_add,
    Matrix.diagonal_transpose]
  refine congrArg _ (congrArg (· + _) (Matrix.ext fun x y => ?_))
  simp only [Matrix.transpose_apply, Matrix.map_apply, hsym x y]

/-- The quadratic form of the pencil `E - H = h² D`, §62.1 [ss:point-bridge:1]. -/
theorem pointSplit_form (h d : ℝ) (V f : Site N → ℝ) :
    f ⬝ᵥ sitePencil h d V *ᵥ f =
      latGrad f + d * latMass h f - latPair h f (fun x => V x / h * f x) := by
  have h1 : latGrad f = latPair 1 f (latLap 1 f) := by
    rw [latPair_latLap one_ne_zero]
    unfold latGrad
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  unfold latPair latMass dotProduct
  simp only [pointSplit_row]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp
  ring

/-! ### The periodic distance -/

private theorem pointSplit_cyclic (a b : ZMod N) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  by_cases h : a - b = 0
  · simp [h]
  · rw [ite_eq_right h]

omit [NeZero N] in
private theorem pointSplit_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

private theorem pointSplit_tri (x y z : Site N) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h (a b c : ZMod N) : cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
    have h1 := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h1
    simp only [pointSplit_cyclic]
    exact h1.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- One step changes the distance to a site by at most one. -/
private theorem pointSplit_step (x z : Site N) {e : Site N} (he : e = (1, 0) ∨ e = (0, 1)) :
    |(torusDist x (z + e) : ℝ) - torusDist x z| ≤ 1 := by
  have h1 : (1 : ZMod N).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have h2 : torusDist (z + e) z ≤ 1 := by
    rcases he with rfl | rfl <;> simp [torusDist, cyclicDist, h1]
  have h3 := pointSplit_tri x (z + e) z
  have h4 := pointSplit_tri x z (z + e)
  rw [pointSplit_comm z] at h4
  have h5 : (torusDist x (z + e) : ℝ) ≤ torusDist x z + 1 := by exact_mod_cast h4.trans (by omega)
  have h6 : (torusDist x z : ℝ) ≤ torusDist x (z + e) + 1 := by exact_mod_cast h3.trans (by omega)
  rw [abs_le]
  constructor <;> linarith

/-- The distance is at most the length of the representative of least absolute value. -/
private theorem pointSplit_len (x z : Site N) :
    (torusDist x z : ℝ) ≤ Readings.latLen (cen (z - x)) := by
  have h1 (w : Plane) : |(w.1 : ℝ)| ≤ Readings.latLen w :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (w.2 : ℝ)])
  have h2 (w : Plane) : |(w.2 : ℝ)| ≤ Readings.latLen w :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (w.1 : ℝ)])
  rw [pointSplit_comm]
  simp only [torusDist, pointSplit_cyclic, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  exact max_le (h1 (cen (z - x))) (h2 (cen (z - x)))

/-- A disk of radius `s` has at most `(2 s + 1)²` sites. -/
private theorem pointSplit_card (x : Site N) {s : ℝ} (hs : 0 ≤ s) :
    ((Finset.univ.filter fun z => (torusDist x z : ℝ) ≤ s).card : ℝ) ≤ (2 * s + 1) ^ 2 := by
  have hbox {c z : ZMod N} {K : ℕ} (h : cyclicDist c z ≤ K) :
      ∃ i < 2 * K + 1, c - K + (i : ZMod N) = z := by
    unfold cyclicDist at h
    rcases min_le_iff.1 h with h | h
    · refine ⟨K - (c - z).val, by omega, ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
    · refine ⟨K + (z - c).val, by omega, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  set K := ⌊s⌋₊
  have hsub : (Finset.univ.filter fun z => (torusDist x z : ℝ) ≤ s) ⊆
      (Finset.range (2 * K + 1) ×ˢ Finset.range (2 * K + 1)).image
        fun i => ((x.1 - K + (i.1 : ZMod N), x.2 - K + (i.2 : ZMod N)) : Site N) := by
    intro z hz
    have h1 : torusDist x z ≤ K := Nat.le_floor (Finset.mem_filter.1 hz).2
    obtain ⟨i, hi, hi'⟩ := hbox ((le_max_left _ _).trans h1)
    obtain ⟨j, hj, hj'⟩ := hbox ((le_max_right _ _).trans h1)
    exact Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨Finset.mem_range.2 hi,
      Finset.mem_range.2 hj⟩, Prod.ext hi' hj'⟩
  have h2 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_range] at h2
  have h3 : ((Finset.univ.filter fun z => (torusDist x z : ℝ) ≤ s).card : ℝ) ≤
      (2 * K + 1) * (2 * K + 1) := by exact_mod_cast h2
  have h4 : (K : ℝ) ≤ s := Nat.floor_le hs
  have h5 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  nlinarith

/-! ### Supports and norms -/

private theorem pointSplit_fun_zero {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {ρ : ℝ} (hρ : 0 < ρ)
    {x z : Site N} (h : 2 * ρ / 3 ≤ torusDist x z) : diskFun χ ρ x z = 0 := by
  have h1 := h.trans (pointSplit_len x z)
  have h2 : 2 / 3 ≤ Readings.latLen (cen (z - x)) / ρ := by
    rw [le_div_iff₀ hρ]
    linarith
  rw [diskFun, hχ.zero _ (h2.trans (le_abs_self _)), zero_mul]

private theorem pointSplit_src_zero {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {ρ : ℝ} (hρ : 3 ≤ ρ)
    (hN : 2 * ρ ≤ N) {x z : Site N} (h : 2 * ρ / 3 + 1 ≤ torusDist x z) :
    diskSrc χ ρ x z = 0 :=
  diskSrc_supp hχ hρ hN x z (Or.inr (h.trans (pointSplit_len x z)))

private theorem pointSplit_grad_nonneg (f : Site N → ℝ) : 0 ≤ latGrad f :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem pointSplit_mass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f :=
  mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The pairing against the masses. -/
private theorem pointSplit_pair_le (h : ℝ) (f g : Site N → ℝ) :
    |latPair h f g| ≤ Real.sqrt (latMass h f) * Real.sqrt (latMass h g) := by
  rw [← Real.sqrt_mul (pointSplit_mass_nonneg h f)]
  refine Real.abs_le_sqrt ?_
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  unfold latPair latMass
  calc (h ^ 2 * ∑ x, f x * g x) ^ 2 = h ^ 4 * (∑ x, f x * g x) ^ 2 := by ring
    _ ≤ h ^ 4 * ((∑ x, f x ^ 2) * ∑ x, g x ^ 2) := by gcongr
    _ = _ := by ring

end

/-- The point estimate (60.2) [disp:well:2] against the squared `H¹` norm, for `q h ≥ 1`. -/
private theorem pointSplit_sup : ∃ C : ℝ, 0 < C ∧ ∀ (N q : ℕ) [NeZero N] (h : ℝ), 1 ≤ q → q ≤ N →
    0 < h → 1 ≤ q * h → ∀ (g : Site N → ℝ) (x : Site N),
      g x ^ 2 ≤ C * (1 + Real.log q) * latH1 h g := by
  obtain ⟨C, hC, H⟩ := Well.sup_le_side
  refine ⟨C, hC, fun N q _ h hq hqN hh hqh g x => (H N q h hq hqN hh g x).trans ?_⟩
  have hl : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have h1 : ((h * q) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by rwa [mul_comm]))
  have h2 := mul_le_mul_of_nonneg_right h1 (pointSplit_mass_nonneg h g)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold latH1
  linarith

section

variable {χ : ℝ → ℝ}

/-- `‖j_x‖_{H⁻¹} ≤ C √k`, §62.1 [ss:point-bridge:1], from the point estimate
(60.2) [disp:well:2]. -/
theorem diskSrc_dual (hχ : IsDiskCutoff χ) : ∃ C : ℝ, 0 < C ∧ ∀ (N q : ℕ) [NeZero N] (h ρ : ℝ),
    1 ≤ q → q ≤ N → 0 < h → 1 ≤ q * h → 3 ≤ ρ → 2 * ρ ≤ N → ∀ (x : Site N) (g : Site N → ℝ),
      |∑ z, g z * diskSrc χ ρ x z| ≤ C * Real.sqrt (1 + Real.log q) * Real.sqrt (latH1 h g) := by
  obtain ⟨A, hA, hs⟩ := pointSplit_sup
  obtain ⟨C, hC, hj⟩ := diskSrc_le hχ
  refine ⟨C * Real.sqrt A, by positivity, fun N q _ h ρ hq hqN hh hqh hρ hN x g => ?_⟩
  have hl : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  set S := Real.sqrt A * Real.sqrt (1 + Real.log q) * Real.sqrt (latH1 h g) with hS
  have h1 (z : Site N) : |g z| ≤ S := by
    rw [hS, ← Real.sqrt_mul hA.le, ← Real.sqrt_mul (by positivity)]
    exact Real.abs_le_sqrt (hs N q h hq hqN hh hqh g z)
  calc |∑ z, g z * diskSrc χ ρ x z| ≤ ∑ z, |g z * diskSrc χ ρ x z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, S * |diskSrc χ ρ x z| := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (h1 z) (abs_nonneg _)
    _ = S * ∑ z, |diskSrc χ ρ x z| := (Finset.mul_sum _ _ _).symm
    _ ≤ S * C := mul_le_mul_of_nonneg_left (hj N ρ hρ hN x).2.1 (by positivity)
    _ = _ := by rw [hS]; ring

/-! ### A test function cut off on the doubled disk -/

/-- The cutoff on the doubled disk: one through the distance `ρ`, zero from `2 ρ` on. -/
def pointSplit_cut {N : ℕ} (ρ : ℝ) (x z : Site N) : ℝ :=
  min 1 (max 0 (2 - torusDist x z / ρ))

section

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem pointSplit_cut_mem (ρ : ℝ) (x z : Site N) :
    0 ≤ pointSplit_cut ρ x z ∧ pointSplit_cut ρ x z ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

omit [NeZero N] in
private theorem pointSplit_cut_one {ρ : ℝ} (hρ : 0 < ρ) {x z : Site N}
    (h : (torusDist x z : ℝ) ≤ ρ) : pointSplit_cut ρ x z = 1 := by
  have h1 : (torusDist x z : ℝ) / ρ ≤ 1 := (div_le_one hρ).2 h
  exact min_eq_left (le_max_of_le_right (by linarith))

omit [NeZero N] in
private theorem pointSplit_cut_zero {ρ : ℝ} (hρ : 0 < ρ) {x z : Site N}
    (h : 2 * ρ ≤ torusDist x z) : pointSplit_cut ρ x z = 0 := by
  have h1 : 2 ≤ (torusDist x z : ℝ) / ρ := (le_div_iff₀ hρ).2 h
  rw [pointSplit_cut, max_eq_left (by linarith), min_eq_right zero_le_one]

/-- First differences of the cutoff: at most `1/ρ`, and zero beyond the distance `2 ρ + 1`. -/
private theorem pointSplit_cut_step {ρ : ℝ} (hρ : 0 < ρ) (x z : Site N) {e : Site N}
    (he : e = (1, 0) ∨ e = (0, 1)) :
    (pointSplit_cut ρ x (z + e) - pointSplit_cut ρ x z) ^ 2 ≤
      if (torusDist x z : ℝ) ≤ 2 * ρ + 1 then (ρ ^ 2)⁻¹ else 0 := by
  have h1 := pointSplit_step x z he
  split_ifs with h
  · have h2 : |pointSplit_cut ρ x (z + e) - pointSplit_cut ρ x z| ≤ ρ⁻¹ := by
      have h3 : |(2 - (torusDist x (z + e) : ℝ) / ρ) - (2 - (torusDist x z : ℝ) / ρ)| ≤ ρ⁻¹ := by
        have e1 : (2 - (torusDist x (z + e) : ℝ) / ρ) - (2 - (torusDist x z : ℝ) / ρ) =
            -((torusDist x (z + e) : ℝ) - torusDist x z) * ρ⁻¹ := by ring
        rw [e1, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hρ)]
        exact mul_le_of_le_one_left (inv_pos.2 hρ).le h1
      refine le_trans ?_ h3
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero]
      refine max_le (abs_nonneg _) ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
      rw [sub_self, abs_zero]
      exact max_le (abs_nonneg _) le_rfl
    rw [← inv_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  · rw [not_le] at h
    have h2 := (abs_le.1 h1).1
    rw [pointSplit_cut_zero hρ (by linarith), pointSplit_cut_zero hρ (by linarith)]
    norm_num

/-- The local norm of a test function cut off on the doubled disk, §62.1 [ss:point-bridge:1]:
`A` bounds the squares of its values. -/
private theorem pointSplit_cut_norm {h r A : ℝ} (hh : 0 < h) (hr : 3 * h ≤ r) (x : Site N)
    {g : Site N → ℝ} (hg : ∀ z, g z ^ 2 ≤ A) :
    latGrad (fun z => pointSplit_cut (r / h) x z * g z) +
      (r ^ 2)⁻¹ * latMass h (fun z => pointSplit_cut (r / h) x z * g z) ≤
        2 * latGrad g + 125 * A := by
  have hr0 : 0 < r := by linarith
  set ρ := r / h with hρ
  have hρ3 : 3 ≤ ρ := (le_div_iff₀ hh).2 hr
  have hρ0 : 0 < ρ := by linarith
  set η := pointSplit_cut ρ x with hη
  set I : Site N → ℝ := fun z => if (torusDist x z : ℝ) ≤ 2 * ρ + 1 then (ρ ^ 2)⁻¹ else 0 with hI
  have hA : 0 ≤ A := (sq_nonneg _).trans (hg x)
  have hI0 (z : Site N) : 0 ≤ I z := by
    simp only [hI]
    split_ifs <;> positivity
  -- one difference of the product
  have hd (z e : Site N) (he : e = (1, 0) ∨ e = (0, 1)) :
      (η (z + e) * g (z + e) - η z * g z) ^ 2 ≤ 2 * (g (z + e) - g z) ^ 2 + 2 * (I z * A) := by
    have h1 : (η (z + e) * (g (z + e) - g z)) ^ 2 ≤ (g (z + e) - g z) ^ 2 := by
      rw [mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      exact pow_le_one₀ (pointSplit_cut_mem _ _ _).1 (pointSplit_cut_mem _ _ _).2
    have h2 : ((η (z + e) - η z) * g z) ^ 2 ≤ I z * A := by
      rw [mul_pow]
      exact mul_le_mul (pointSplit_cut_step hρ0 x z he) (hg z) (sq_nonneg _) (hI0 z)
    have e1 : η (z + e) * g (z + e) - η z * g z =
        η (z + e) * (g (z + e) - g z) + (η (z + e) - η z) * g z := by ring
    rw [e1]
    linarith [add_sq_le (a := η (z + e) * (g (z + e) - g z)) (b := (η (z + e) - η z) * g z)]
  have hm (z : Site N) : (ρ ^ 2)⁻¹ * (η z * g z) ^ 2 ≤ I z * A := by
    by_cases hz : (torusDist x z : ℝ) ≤ 2 * ρ + 1
    · have e1 : I z = (ρ ^ 2)⁻¹ := ite_eq_left hz
      rw [e1, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (pointSplit_cut_mem _ _ _).1 (pointSplit_cut_mem _ _ _).2)).trans (hg z)
    · rw [not_le] at hz
      have e1 : η z = 0 := pointSplit_cut_zero hρ0 (by linarith)
      rw [e1]
      simpa using mul_nonneg (hI0 z) hA
  have hsum : ∑ z, I z ≤ 25 := by
    have h1 : ∑ z, I z = (Finset.univ.filter fun z => (torusDist x z : ℝ) ≤ 2 * ρ + 1).card *
        (ρ ^ 2)⁻¹ := by
      simp only [hI]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 := pointSplit_card x (s := 2 * ρ + 1) (by linarith)
    rw [h1, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hG : latGrad (fun z => η z * g z) ≤ 2 * latGrad g + 4 * ((∑ z, I z) * A) := by
    unfold latGrad
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    linarith [hd z (1, 0) (Or.inl rfl), hd z (0, 1) (Or.inr rfl)]
  have hM : (r ^ 2)⁻¹ * latMass h (fun z => η z * g z) ≤ (∑ z, I z) * A := by
    have e1 : (r ^ 2)⁻¹ * latMass h (fun z => η z * g z) =
        ∑ z, (ρ ^ 2)⁻¹ * (η z * g z) ^ 2 := by
      unfold latMass
      have e2 : (r ^ 2)⁻¹ * h ^ 2 = (ρ ^ 2)⁻¹ := by
        rw [hρ]
        field_simp
      rw [← Finset.mul_sum, ← mul_assoc, e2]
    rw [e1, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => hm z
  have h5 := mul_le_mul_of_nonneg_right hsum hA
  linarith

end

/-- The radius `ρ = r/h` in sites, for `r ≤ 1 ≤ q h`: `3 ≤ ρ`, `2 ρ ≤ N` and `ρ ≤ q`. -/
private theorem pointSplit_scale {N q : ℕ} {h r : ℝ} (hh : 0 < h) (hqh : 1 ≤ q * h)
    (hr : 3 * h ≤ r) (hr1 : r ≤ 1) (hrN : 4 * r ≤ N * h) :
    3 ≤ r / h ∧ 2 * (r / h) ≤ N ∧ Real.log (r / h) ≤ Real.log q := by
  have hr0 : 0 < r := by linarith
  refine ⟨(le_div_iff₀ hh).2 hr, ?_, Real.log_le_log (by positivity) ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hh]
    linarith
  · rw [div_le_iff₀ hh]
    exact hr1.trans hqh

/-- `‖W f_x‖_{H⁻¹} ≤ C r κ³` with `W = D - L_h`, §62.1 [ss:point-bridge:1]. -/
theorem defect_dual (hχ : IsDiskCutoff χ) {C₀ : ℝ} (hC₀ : 0 < C₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (N q : ℕ) [NeZero N] (h r κ d : ℝ) (X : Finset (Site N)) (V : Site N → ℝ), 1 ≤ q → q ≤ N →
      0 < h → 1 ≤ q * h → 3 * h ≤ r → r ≤ 1 → 4 * r ≤ N * h → 1 + Real.log q ≤ κ → |d| ≤ κ ^ 2 →
      FormGood h r κ C₀ X V → ∀ x ∈ X, ∀ g : Site N → ℝ,
        |∑ z, g z * ((h ^ 2 * d - h * V z) * diskFun χ (r / h) x z)| ≤
          C * r * κ ^ 3 * Real.sqrt (latH1 h g) := by
  obtain ⟨A, hA, hs⟩ := pointSplit_sup
  obtain ⟨B, hB, hf⟩ := diskFun_le hχ
  refine ⟨Real.sqrt B + C₀ * Real.sqrt ((2 + 125 * A) * (2 * B)), by positivity,
    fun N q _ h r κ d X V hq hqN hh hqh hr hr1 hrN hκ hd H x hx g => ?_⟩
  have hr0 : 0 < r := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨hρ3, hρN, hρl⟩ := pointSplit_scale hh hqh hr hr1 hrN
  set ρ := r / h with hρ
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨-, hf2, hf3⟩ := hf N ρ hρ3 hρN x
  set f := diskFun χ ρ x with hfd
  have hG := pointSplit_grad_nonneg g
  have hM := pointSplit_mass_nonneg h g
  have hL : 0 ≤ latH1 h g := add_nonneg hM hG
  -- the mass of `f_x`
  have hfm : latMass h f ≤ B * r ^ 2 := by
    have e1 : B * r ^ 2 = h ^ 2 * (B * ρ ^ 2) := by
      rw [hρ]
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left hf2 (sq_nonneg h)
  -- the scalar part
  have h1 : |d * latPair h g f| ≤ Real.sqrt B * r * κ ^ 3 * Real.sqrt (latH1 h g) := by
    have h2 : Real.sqrt (latMass h f) ≤ Real.sqrt B * r := by
      refine (Real.sqrt_le_sqrt hfm).trans_eq ?_
      rw [Real.sqrt_mul hB.le, Real.sqrt_sq hr0.le]
    have h3 : Real.sqrt (latMass h g) ≤ Real.sqrt (latH1 h g) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right hG)
    have h4 : κ ^ 2 ≤ κ ^ 3 := pow_le_pow_right₀ hκ1 (by norm_num)
    rw [abs_mul]
    calc |d| * |latPair h g f| ≤ κ ^ 3 * (Real.sqrt (latH1 h g) * (Real.sqrt B * r)) := by
          refine mul_le_mul (hd.trans h4) ((pointSplit_pair_le h g f).trans ?_) (abs_nonneg _)
            (by positivity)
          exact mul_le_mul h3 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring
  -- the potential part, with the test function cut off on the doubled disk
  set u : Site N → ℝ := fun z => pointSplit_cut ρ x z * g z with hu
  have hfar (z : Site N) (hz : ¬ (torusDist x z : ℝ) ≤ 2 * r / h) :
      2 * ρ ≤ torusDist x z := by
    have e1 : 2 * r / h = 2 * ρ := by rw [hρ]; ring
    rw [e1, not_le] at hz
    exact hz.le
  have hpot : |latPair h g (fun z => V z / h * f z)| ≤
      C₀ * Real.sqrt ((2 + 125 * A) * (2 * B)) * r * κ ^ 3 * Real.sqrt (latH1 h g) := by
    have e1 : latPair h g (fun z => V z / h * f z) = latPair h u (fun z => V z / h * f z) := by
      unfold latPair
      refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
      rcases le_total (torusDist x z : ℝ) ρ with hz | hz
      · simp only [hu]
        rw [pointSplit_cut_one hρ0 hz, one_mul]
      · have e2 : f z = 0 := pointSplit_fun_zero hχ hρ0 (by linarith)
        simp only [e2, mul_zero]
    have h2 := H.disk x hx u f
      (fun z hz => by
        simp only [hu]
        rw [pointSplit_cut_zero hρ0 (hfar z hz), zero_mul])
      (fun z hz => pointSplit_fun_zero hχ hρ0 (by linarith [hfar z hz]))
    rw [e1]
    refine h2.trans ?_
    have h3 : latGrad u + (r ^ 2)⁻¹ * latMass h u ≤ (2 + 125 * A) * κ * latH1 h g := by
      refine (pointSplit_cut_norm hh hr x (hs N q h hq hqN hh hqh g)).trans ?_
      have h4 : A * (1 + Real.log q) * latH1 h g ≤ A * κ * latH1 h g := by gcongr
      have h5 : latGrad g ≤ κ * latH1 h g := by
        have h6 : latGrad g ≤ latH1 h g := le_add_of_nonneg_left hM
        nlinarith
      nlinarith
    have h4 : latGrad f + (r ^ 2)⁻¹ * latMass h f ≤ 2 * B * κ := by
      have h5 : (r ^ 2)⁻¹ * latMass h f ≤ B := by
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
      have h6 : B * (1 + Real.log ρ) ≤ B * κ := by gcongr; linarith
      nlinarith
    have h5 : Real.sqrt (latGrad u + (r ^ 2)⁻¹ * latMass h u) *
        Real.sqrt (latGrad f + (r ^ 2)⁻¹ * latMass h f) ≤
        Real.sqrt ((2 + 125 * A) * (2 * B)) * κ * Real.sqrt (latH1 h g) := by
      refine (mul_le_mul (Real.sqrt_le_sqrt h3) (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← Real.sqrt_mul (by positivity)]
      have e2 : (2 + 125 * A) * κ * latH1 h g * (2 * B * κ) =
          (2 + 125 * A) * (2 * B) * κ ^ 2 * latH1 h g := by ring
      rw [e2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hκ0.le]
    have h6 : κ ^ 2 ≤ κ ^ 3 := pow_le_pow_right₀ hκ1 (by norm_num)
    calc C₀ * r * κ * (Real.sqrt (latGrad u + (r ^ 2)⁻¹ * latMass h u) *
          Real.sqrt (latGrad f + (r ^ 2)⁻¹ * latMass h f))
        ≤ C₀ * r * κ * (Real.sqrt ((2 + 125 * A) * (2 * B)) * κ * Real.sqrt (latH1 h g)) := by
          gcongr
      _ = C₀ * Real.sqrt ((2 + 125 * A) * (2 * B)) * r * κ ^ 2 * Real.sqrt (latH1 h g) := by ring
      _ ≤ _ := by gcongr
  have e : ∑ z, g z * ((h ^ 2 * d - h * V z) * f z) =
      d * latPair h g f - latPair h g (fun z => V z / h * f z) := by
    unfold latPair
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    field_simp
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add h1 hpot).trans_eq ?_)
  ring

/-- (62.2) [disp:point-bridge:2] with an explicit error: `Γ` bounds the inverse of `D`, and `κ` is
the size of the form bounds. The sites of `X` have disjoint disks. -/
theorem point_split (hχ : IsDiskCutoff χ) {C₀ : ℝ} (hC₀ : 0 < C₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (N q : ℕ) [NeZero N] (h r κ d Γ : ℝ) (X : Finset (Site N)) (V : Site N → ℝ), 1 ≤ q → q ≤ N →
      0 < h → 1 ≤ q * h → 3 * h ≤ r → r ≤ 1 → 4 * r ≤ N * h → 1 + Real.log q ≤ κ → |d| ≤ κ ^ 2 →
      FormGood h r κ C₀ X V → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 * r ≤ h * torusDist x y) → 1 ≤ Γ →
      IsUnit (sitePencil h d V).det → h ^ 2 * ‖(sitePencil h d V)⁻¹‖ ≤ Γ → ∀ x ∈ X, ∀ y ∈ X,
        |(sitePencil h d V)⁻¹ x y -
          diskSrc χ (r / h) x ⬝ᵥ (sitePencil h d V)⁻¹ *ᵥ diskSrc χ (r / h) y -
          (if x = y then diskFun χ (r / h) x x + ∑ z, diskFun χ (r / h) x z * diskSrc χ (r / h) x z
            else 0)| ≤ C * Γ * r * κ ^ 8 := by
  obtain ⟨C₁, hC₁, H₁⟩ := diskSrc_dual hχ
  obtain ⟨C₂, hC₂, H₂⟩ := defect_dual hχ hC₀
  obtain ⟨B, hB, hf⟩ := diskFun_le hχ
  refine ⟨4 * (4 * C₀ + 3) * (2 * (C₁ * C₂) + C₂ ^ 2) + C₂ * Real.sqrt (2 * B), by positivity,
    fun N q _ h r κ d Γ X V hq hqN hh hqh hr hr1 hrN hκ hd H hX hΓ hu hΓ' x hx y hy => ?_⟩
  have hr0 : 0 < r := by linarith
  have hl : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨hρ3, hρN, hρl⟩ := pointSplit_scale hh hqh hr hr1 hrN
  set ρ := r / h with hρ
  have hρ0 : 0 < ρ := by linarith
  set M := sitePencil h d V with hM
  set f := diskFun χ ρ with hfd
  set j := diskSrc χ ρ with hjd
  set w : Site N → Site N → ℝ := fun z v => (h ^ 2 * d - h * V v) * f z v with hw
  -- the remainder `Q_z = j_z - W f_z`
  have hQ (z : Site N) : Pi.single z 1 - M *ᵥ f z = j z - w z := by
    funext v
    rw [Pi.sub_apply, Pi.sub_apply, hM, pointSplit_row, Pi.single_apply, hjd, diskSrc]
    ring
  have hid := point_identity (pointSplit_symm h d V) hu f x y
  simp only [← hM, hQ] at hid
  -- the pairings through the inverse
  set β := (4 * C₀ + 2) * κ ^ 2 with hβ
  have hc (g : Site N → ℝ) : 1 / 4 * latH1 h g ≤ g ⬝ᵥ M *ᵥ g + β * latMass h g := by
    have h1 := form_coercive H hκ1 (abs_le.1 hd).1 hβ.ge g
    rw [hM, pointSplit_form]
    linarith
  have hT₁ (z : Site N) (g : Site N → ℝ) :
      |g ⬝ᵥ j z| ≤ C₁ * κ * Real.sqrt (latH1 h g) := by
    refine (H₁ N q h ρ hq hqN hh hqh hρ3 hρN z g).trans ?_
    have h1 : Real.sqrt (1 + Real.log q) ≤ κ := by
      refine Real.sqrt_le_iff.2 ⟨hκ0.le, ?_⟩
      nlinarith
    gcongr
  have hT₂ (z : Site N) (hz : z ∈ X) (g : Site N → ℝ) :
      |g ⬝ᵥ w z| ≤ C₂ * r * κ ^ 3 * Real.sqrt (latH1 h g) :=
    H₂ N q h r κ d X V hq hqN hh hqh hr hr1 hrN hκ hd H z hz g
  have hβ0 : 0 ≤ β := by positivity
  have hK : 4 * (1 + β * Γ) ≤ 4 * (4 * C₀ + 3) * (κ ^ 2 * Γ) := by
    have h1 : 1 ≤ κ ^ 2 * Γ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ1) hΓ
    rw [hβ]
    linarith
  have hjw : |j x ⬝ᵥ M⁻¹ *ᵥ w y| ≤ 4 * (4 * C₀ + 3) * (C₁ * C₂) * (Γ * r * κ ^ 8) := by
    refine (inverse_dual hh hβ0 (pointSplit_symm h d V) hu hΓ' hc (hT₁ x) (hT₂ y hy)).trans ?_
    calc 4 * (1 + β * Γ) * (C₁ * κ * (C₂ * r * κ ^ 3))
        ≤ 4 * (4 * C₀ + 3) * (κ ^ 2 * Γ) * (C₁ * κ * (C₂ * r * κ ^ 3)) := by gcongr
      _ = 4 * (4 * C₀ + 3) * (C₁ * C₂) * (Γ * r * κ ^ 6) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hwj : |w x ⬝ᵥ M⁻¹ *ᵥ j y| ≤ 4 * (4 * C₀ + 3) * (C₁ * C₂) * (Γ * r * κ ^ 8) := by
    refine (inverse_dual hh hβ0 (pointSplit_symm h d V) hu hΓ' hc (hT₂ x hx) (hT₁ y)).trans ?_
    calc 4 * (1 + β * Γ) * (C₂ * r * κ ^ 3 * (C₁ * κ))
        ≤ 4 * (4 * C₀ + 3) * (κ ^ 2 * Γ) * (C₂ * r * κ ^ 3 * (C₁ * κ)) := by gcongr
      _ = 4 * (4 * C₀ + 3) * (C₁ * C₂) * (Γ * r * κ ^ 6) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hww : |w x ⬝ᵥ M⁻¹ *ᵥ w y| ≤ 4 * (4 * C₀ + 3) * C₂ ^ 2 * (Γ * r * κ ^ 8) := by
    refine (inverse_dual hh hβ0 (pointSplit_symm h d V) hu hΓ' hc (hT₂ x hx) (hT₂ y hy)).trans ?_
    calc 4 * (1 + β * Γ) * (C₂ * r * κ ^ 3 * (C₂ * r * κ ^ 3))
        ≤ 4 * (4 * C₀ + 3) * (κ ^ 2 * Γ) * (C₂ * r * κ ^ 3 * (C₂ * r * κ ^ 3)) := by gcongr
      _ = 4 * (4 * C₀ + 3) * C₂ ^ 2 * (Γ * (r * r) * κ ^ 8) := by ring
      _ ≤ _ := by
          have h1 : r * r ≤ r := mul_le_of_le_one_left hr0.le hr1
          gcongr
  -- the part without the inverse
  have hdiag : |f y x + f x ⬝ᵥ (j y - w y) - (if x = y then f x x + ∑ z, f x z * j x z else 0)| ≤
      C₂ * Real.sqrt (2 * B) * (Γ * r * κ ^ 8) := by
    by_cases hxy : x = y
    · subst hxy
      have e1 : f x x + f x ⬝ᵥ (j x - w x) - (if x = x then f x x + ∑ z, f x z * j x z else 0) =
          -(f x ⬝ᵥ w x) := by
        rw [ite_eq_left (rfl : x = x), dotProduct_sub]
        simp only [dotProduct]
        ring
      rw [e1, abs_neg]
      refine (hT₂ x hx (f x)).trans ?_
      obtain ⟨-, hf2, hf3⟩ := hf N ρ hρ3 hρN x
      have h1 : latH1 h (f x) ≤ 2 * B * κ ^ 2 := by
        have h2 : latMass h (f x) ≤ B * r ^ 2 := by
          have e2 : B * r ^ 2 = h ^ 2 * (B * ρ ^ 2) := by
            rw [hρ]
            field_simp
          rw [e2]
          exact mul_le_mul_of_nonneg_left hf2 (sq_nonneg h)
        have h3 : B * r ^ 2 ≤ B * κ ^ 2 := by gcongr; linarith
        have h4 : B * (1 + Real.log ρ) ≤ B * κ ^ 2 := by gcongr; nlinarith
        unfold latH1
        linarith
      have h2 : Real.sqrt (latH1 h (f x)) ≤ Real.sqrt (2 * B) * κ := by
        refine (Real.sqrt_le_sqrt h1).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hκ0.le]
      calc C₂ * r * κ ^ 3 * Real.sqrt (latH1 h (f x))
          ≤ C₂ * r * κ ^ 3 * (Real.sqrt (2 * B) * κ) := by gcongr
        _ = C₂ * Real.sqrt (2 * B) * (1 * r * κ ^ 4) := by ring
        _ ≤ _ := by gcongr; norm_num
    · have hsep : 2 * ρ ≤ torusDist x y := by
        rw [hρ, ← mul_div_assoc, div_le_iff₀ hh]
        linarith [hX x hx y hy hxy]
      have e1 : f y x = 0 := by
        refine pointSplit_fun_zero hχ hρ0 ?_
        rw [pointSplit_comm]
        linarith
      have e2 : f x ⬝ᵥ (j y - w y) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        rcases le_or_gt (2 * ρ / 3) (torusDist x z : ℝ) with hz | hz
        · have e3 : f x z = 0 := pointSplit_fun_zero hχ hρ0 hz
          rw [e3, zero_mul]
        · have h1 : (torusDist x y : ℝ) ≤ torusDist x z + torusDist y z := by
            rw [pointSplit_comm y z]
            exact_mod_cast pointSplit_tri x z y
          have e3 : j y z = 0 := pointSplit_src_zero hχ hρ3 hρN (by linarith)
          have e4 : f y z = 0 := pointSplit_fun_zero hχ hρ0 (by linarith)
          simp only [Pi.sub_apply, hw, e3, e4, mul_zero, sub_zero]
      rw [e1, e2, ite_eq_right hxy, add_zero, sub_zero, abs_zero]
      positivity
  have e : M⁻¹ x y - j x ⬝ᵥ M⁻¹ *ᵥ j y - (if x = y then f x x + ∑ z, f x z * j x z else 0) =
      (f y x + f x ⬝ᵥ (j y - w y) - (if x = y then f x x + ∑ z, f x z * j x z else 0)) -
        j x ⬝ᵥ M⁻¹ *ᵥ w y - w x ⬝ᵥ M⁻¹ *ᵥ j y + w x ⬝ᵥ M⁻¹ *ᵥ w y := by
    rw [hid, mulVec_sub, sub_dotProduct, dotProduct_sub (j x), dotProduct_sub (w x)]
    ring
  rw [e]
  rw [abs_le] at hdiag hjw hwj hww ⊢
  constructor <;> linarith [hdiag.1, hdiag.2, hjw.1, hjw.2, hwj.1, hwj.2, hww.1, hww.2]

end

end AndersonEdge
