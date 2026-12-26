module

public import AndersonEdge.Cuts.Inputs
public import AndersonEdge.Cuts.Means
public import AndersonEdge.Cuts.Schur
public import AndersonEdge.Mesh.Cells

/-!
# Block moments of the inverse at a fixed exterior field

The conditional estimate in the proof of (8.11) [disp:proxy:11]: the exterior field is arbitrary and
only the variables on `D` are averaged, so that the exterior may have any law.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open ProbabilityTheory
open scoped ENNReal NNReal

/-- `K_N` lies in the range of §4 [ext:3] with `λ = h`, `s = 1` and `κ = h⁻²`. -/
theorem isScale_mesh {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    IsScale h 1 (h ^ 2)⁻¹ ∧ scaleLen h 1 = formLen h := by
  have e : h * Real.sqrt 1 = h := by rw [Real.sqrt_one, mul_one]
  have hc : 1 / h ≤ formLen h := Nat.le_ceil _
  refine ⟨⟨hh, h1, le_rfl, by rwa [e], ?_, ?_⟩, by rw [scaleLen, e]⟩
  · rw [e, inv_mul_cancel₀ (pow_ne_zero 2 hh.ne')]
  · rw [e, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) hc 2

/-- `1 ≤ L₀` and `1 ≤ h L₀ ≤ 2` for `L₀ = ⌈h⁻¹⌉`. -/
private theorem inner_len {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    1 ≤ formLen h ∧ 1 ≤ h * formLen h ∧ h * formLen h ≤ 2 := by
  have hc : 1 / h ≤ formLen h := Nat.le_ceil _
  have hc' : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hc hh.le
    rwa [mul_one_div_cancel hh.ne'] at this
  · have := mul_le_mul_of_nonneg_left hc'.le hh.le
    rw [mul_add, mul_one_div_cancel hh.ne', mul_one] at this
    linarith

variable {N : ℕ} [NeZero N]

/-! ### Balls of the torus -/

/-- The triangle inequality for the torus distance. -/
private theorem inner_tri (x y z : Site N) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have c : ∀ a b : ZMod N, cyclicDist a b = (a - b).valMinAbs.natAbs := by
    intro a b
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have h : ∀ a b d : ZMod N, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [c]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- A site belongs to a ball exactly when it is within the radius of the centre. -/
private theorem inner_mem {x z : Site N} {r : ℕ} : z ∈ tball x r ↔ torusDist z x ≤ r := by
  simp [tball]

/-- A ball of radius `r` on a torus of side at least `2 r + 1` has `(2 r + 1)²` sites or more. -/
private theorem inner_card_ge (x : Site N) {r : ℕ} (hr : 2 * r + 1 ≤ N) :
    (2 * r + 1) ^ 2 ≤ (tball x r).card := by
  have near : ∀ (a : ZMod N) (k : ℕ), k < 2 * r + 1 →
      cyclicDist (a - (r : ZMod N) + (k : ZMod N)) a ≤ r := by
    intro a k hk
    rcases le_total r k with h | h
    · refine min_le_of_left_le ?_
      rw [show a - (r : ZMod N) + (k : ZMod N) - a = ((k - r : ℕ) : ZMod N) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · refine min_le_of_right_le ?_
      rw [show a - (a - (r : ZMod N) + (k : ZMod N)) = ((r - k : ℕ) : ZMod N) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
  have cast : ∀ a b : ℕ, a < 2 * r + 1 → b < 2 * r + 1 → (a : ZMod N) = (b : ZMod N) → a = b := by
    intro a b ha hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hle : (Finset.range (2 * r + 1) ×ˢ Finset.range (2 * r + 1)).card ≤ (tball x r).card := by
    refine Finset.card_le_card_of_injOn (fun p => ((x.1 - (r : ZMod N) + (p.1 : ZMod N),
      x.2 - (r : ZMod N) + (p.2 : ZMod N)) : Site N)) (fun p hp => ?_) fun p hp q hq h => ?_
    · have h := Finset.mem_product.1 hp
      exact inner_mem.2 (max_le (near _ _ (Finset.mem_range.1 h.1))
        (near _ _ (Finset.mem_range.1 h.2)))
    · have hp' := Finset.mem_product.1 hp
      have hq' := Finset.mem_product.1 hq
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext
        (cast _ _ (Finset.mem_range.1 hp'.1) (Finset.mem_range.1 hq'.1) h.1)
        (cast _ _ (Finset.mem_range.1 hp'.2) (Finset.mem_range.1 hq'.2) h.2)
  rwa [Finset.card_product, Finset.card_range, ← sq] at hle

/-- A ball of radius `r` on a torus of any side has at most `(2 r + 1)²` sites. -/
private theorem inner_card_le (x : Site N) (r : ℕ) : (tball x r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : ∀ a b : ZMod N, cyclicDist b a ≤ r →
      b ∈ (Finset.range (2 * r + 1)).image fun k : ℕ => a - (r : ZMod N) + (k : ZMod N) := by
    intro a b h
    refine Finset.mem_image.2 ?_
    rcases min_le_iff.1 h with h | h
    · refine ⟨r + (b - a).val, Finset.mem_range.2 (by omega), ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨r - (a - b).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
  have h2 : tball x r ⊆
      ((Finset.range (2 * r + 1)).image fun k : ℕ => x.1 - (r : ZMod N) + (k : ZMod N)) ×ˢ
        ((Finset.range (2 * r + 1)).image fun k : ℕ => x.2 - (r : ZMod N) + (k : ZMod N)) := by
    intro z hz
    have h := inner_mem.1 hz
    exact Finset.mem_product.2 ⟨h1 _ _ ((le_max_left _ _).trans h),
      h1 _ _ ((le_max_right _ _).trans h)⟩
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.card_product, sq]
  gcongr <;> exact Finset.card_image_le.trans (Finset.card_range _).le

/-! ### Dependence on the potential -/

/-- `K` is continuous in the potential. -/
private theorem inner_cont (sg lam κ E : ℝ) :
    Continuous fun V : Site N → ℝ => torusK sg lam κ E V := by
  refine continuous_matrix fun x y => ?_
  simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]
  by_cases h : x = y
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- A compression of `K` depends only on the potential on the set. -/
private theorem inner_compress_congr (sg lam κ E : ℝ) {D : Finset (Site N)} {V V' : Site N → ℝ}
    (h : ∀ x ∈ D, V x = V' x) :
    compress (torusK sg lam κ E V) D = compress (torusK sg lam κ E V') D := by
  ext x y
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply]
  by_cases hxy : (x : Site N) = y
  · rw [hxy, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, h _ y.property]
  · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hxy]

/-- The weight depends only on the potential on the set. -/
private theorem inner_box_congr (sg lam κ E : ℝ) {D : Finset (Site N)} {V V' : Site N → ℝ}
    (h : ∀ x ∈ D, V x = V' x) : boxWeight sg lam κ E D V = boxWeight sg lam κ E D V' := by
  simp only [boxWeight, inner_compress_congr sg lam κ E h]

/-- The weight is at least one. -/
private theorem inner_box_one (sg lam κ E : ℝ) (D : Finset (Site N)) (V : Site N → ℝ) :
    1 ≤ boxWeight sg lam κ E D V := (opWeight_spec _).1

/-- The weight with the mean over `D` removed is measurable in the potential. -/
private theorem inner_box_meas (sg lam κ E : ℝ) (B D : Finset (Site N)) :
    Measurable fun V : Site N → ℝ => boxWeight sg lam κ E B (centreOn D V) := by
  refine (opWeight_continuous (fun V : Site N → ℝ => compress_isHermitian
    (torusK_isHermitian sg lam κ E (centreOn D V)) B) ?_).measurable
  have h : Continuous fun V : Site N → ℝ => centreOn D V := by
    refine continuous_pi fun x => ?_
    unfold centreOn
    fun_prop
  exact ((inner_cont sg lam κ E).comp h).matrix_submatrix _ _

/-! ### The two inputs of §4 at the parameters of the mesh -/

/-- The interior trace estimate (4.4) [fmm:trace] for the Schur complement on `D`, in the ball of
radius `m L₀` inside `D`. -/
private theorem inner_trace : ∃ T : ℝ, 1 ≤ T ∧ ∀ (h u : ℝ) (N : ℕ) [NeZero N], 0 < h → h ≤ 1 →
    ∀ (x : Site N) (m : ℕ), 4 ≤ m → 2 * (m * formLen h) + 2 ≤ N → ∀ D : Finset (Site N),
    tball x (m * formLen h) ⊆ D → ∀ W V' : Site N → ℝ, (∀ z ∈ D, W z = V' z) →
      TraceGrowth (schurOn_isHermitian (meshK_isHermitian h u (withMean D 0 W)) D)
        (Finset.univ.filter fun s : D => torusDist (s : Site N) x ≤ (m - 4) * formLen h)
        (T * boxWeight 1 h (h ^ 2)⁻¹ (shiftedEdge h - h ^ 2 * u) (tball x (m * formLen h))
          (centreOn D V')) := by
  obtain ⟨C, -, htr⟩ := schur_traceGrowth
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro h u N _ hh h1 x m hm hN D hD W V' hW
  obtain ⟨hS, hlen⟩ := isScale_mesh hh h1
  have key := htr 1 h 1 (h ^ 2)⁻¹ (shiftedEdge h - h ^ 2 * u) (Or.inl rfl) hS N (withMean D 0 W)
    D x (m * formLen h) (by rw [hlen]; exact Nat.mul_le_mul_right _ hm) hN hD
  have hb : boxWeight 1 h (h ^ 2)⁻¹ (shiftedEdge h - h ^ 2 * u) (tball x (m * formLen h))
        (withMean D 0 W) =
      boxWeight 1 h (h ^ 2)⁻¹ (shiftedEdge h - h ^ 2 * u) (tball x (m * formLen h))
        (centreOn D V') := by
    refine inner_box_congr _ _ _ _ fun z hz => ?_
    have hz' := hD hz
    rw [withMean, ite_eq_left hz', zero_div, add_zero, centreOn, centreOn, hW z hz',
      Finset.sum_congr rfl hW]
  rw [hb] at key
  simp only [hlen, ← Nat.sub_mul] at key
  intro t ht
  exact (key t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (inner_box_one _ _ _ _ _ _)))
    (by linarith))

/-- The first moment of the weight of a ball of radius `m L₀` with the mean over `B` removed,
(D2) of §4.1 [ext:3.1] at `T = 1 + |u|`. -/
private theorem inner_weight : ∃ A : ℝ, 1 ≤ A ∧ ∀ (h u : ℝ) (N : ℕ) [NeZero N], 0 < h → h ≤ 1 →
    2 * formLen h ≤ N → ∀ (x : Site N) (m : ℕ), 1 ≤ m → ∀ B : Finset (Site N),
    formLen h ^ 2 ≤ B.card →
    ∫⁻ V, ENNReal.ofReal (boxWeight 1 h (h ^ 2)⁻¹ (shiftedEdge h - h ^ 2 * u)
        (tball x (m * formLen h)) (centreOn B V)) ∂noiseLaw N ≤
      ENNReal.ofReal (A * (m : ℝ) ^ 2 * (1 + |u|)) := by
  obtain ⟨C, hC⟩ := dirWeight_centred_moment
  refine ⟨max (C 1) 1, le_max_right _ _, ?_⟩
  intro h u N _ hh h1 hN x m hm B hB
  obtain ⟨hS, hlen⟩ := isScale_mesh hh h1
  have hE : shiftedEdge h ≤
      shiftedEdge h - h ^ 2 * u + (1 + |u| - 1) * (h * Real.sqrt 1) ^ 2 := by
    rw [Real.sqrt_one, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self u) (sq_nonneg h)]
  have hL1 := (inner_len hh h1).1
  have key := hC 1 h 1 (h ^ 2)⁻¹ (shiftedEdge h - h ^ 2 * u) (1 + |u|) (Or.inl rfl) hS
    (le_add_of_nonneg_right (abs_nonneg u)) hE N (by rwa [hlen]) x (m * formLen h)
    (by rw [hlen]; exact Nat.le_mul_of_pos_left _ hm) _ subset_rfl B (by rwa [hlen]) 1
  simp only [pow_one, hlen] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have e : ((m * formLen h : ℕ) : ℝ) / formLen h = m := by
    have : (formLen h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_mul, mul_div_assoc, div_self this, mul_one]
  rw [e, ← mul_assoc]
  gcongr
  exact le_max_left _ _

/-! ### The average over the variables on `D` -/

/-- A block of `(K + t 1_D)⁻¹` is a block of `(S + t)⁻¹`, `S` the Schur complement on `D`, and it
vanishes where `K + t 1_D` has no inverse, §4.2 [ext:3.2]. -/
private theorem inner_hs_le {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    {D X Y : Finset n} {Z : Finset D} (hF : IsUnit (compress K Dᶜ).det) (t : ℝ)
    (hX : X ⊆ Z.map (Function.Embedding.subtype _))
    (hY : Y ⊆ Z.map (Function.Embedding.subtype _)) :
    hsOn (addOn K D t)⁻¹ X Y ≤ hsOn (schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ))⁻¹ Z Z := by
  by_cases h : IsUnit (addOn K D t).det
  · rw [← (schurOn_inv hF t).2 h]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ x ∈ X, ∑ y ∈ Y, ‖(addOn K D t)⁻¹ x y‖ ^ 2
        ≤ ∑ x ∈ Z.map (Function.Embedding.subtype _), ∑ y ∈ Z.map (Function.Embedding.subtype _),
            ‖(addOn K D t)⁻¹ x y‖ ^ 2 :=
          (Finset.sum_le_sum fun x _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hY fun _ _ _ => sq_nonneg _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hX fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by
          simp only [Finset.sum_map]
          rfl
  · have h0 : hsOn (addOn K D t)⁻¹ X Y = 0 := by
      simp [hsOn, Matrix.nonsing_inv_apply_not_isUnit _ h]
    rw [h0]
    exact Real.sqrt_nonneg _

/-- The variables on `D` with their mean redrawn give `K + t 1_D` with `t = -g / (h √|D|)`,
§4.2 [ext:3.2]. -/
private theorem inner_shift (h u g : ℝ) (D : Finset (Site N)) (V V' : Site N → ℝ) :
    meshK h u (fun z => if z ∈ D then withMean D g V' z else V z) =
      addOn (meshK h u (withMean D 0 fun z => if z ∈ D then V' z else V z)) D
        (-(h⁻¹ / Real.sqrt D.card) * g) := by
  have h1 : (fun z => if z ∈ D then withMean D g V' z else V z) =
      withMean D g fun z => if z ∈ D then V' z else V z := by
    funext z
    by_cases hz : z ∈ D
    · have h2 : ∑ y ∈ D, (if y ∈ D then V' y else V y) = ∑ y ∈ D, V' y :=
        Finset.sum_congr rfl fun y hy => ite_eq_left hy
      simp only [withMean, centreOn, ite_eq_left hz, h2]
    · simp only [withMean, ite_eq_right hz]
  have h3 : (h ^ 2)⁻¹ * h = h⁻¹ := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · field_simp
  rw [h1, addOn]
  unfold meshK
  rw [torusK_withMean]
  congr 2
  funext x
  rw [h3, neg_mul]

/-- `x^q ≤ M^q + M^{q-1} x` for `0 < q < 1`. -/
private theorem inner_rpow_le {q M x : ℝ} (hq : 0 < q) (hq' : q < 1) (hM : 0 < M) (hx : 0 ≤ x) :
    x ^ q ≤ M ^ q + M ^ (q - 1) * x := by
  rcases le_or_gt x M with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow hx h hq.le) (by positivity)
  · have h1 : x ^ q = x ^ (q - 1) * x := by
      rw [Real.rpow_sub_one (hM.trans h).ne', div_mul_cancel₀ _ (hM.trans h).ne']
    rw [h1]
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ hx)
    exact Real.rpow_le_rpow_of_nonpos hM h.le (by linarith)

/-- The block moment when both blocks lie in a set `Z` of `D` with trace growth `U` of mean at most
`M`, proof of (8.11) [disp:proxy:11]; the shift has standard deviation `1 / (h √|D|)` and the
two-sided moment (4.6) [fmm:two] applies. -/
private theorem inner_core {q : ℝ} (hq : 0 < q) (hq' : q < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (h u : ℝ) (N : ℕ) [NeZero N] (D X Y : Finset (Site N)) (Z : Finset D) (V : Site N → ℝ)
      (U : (Site N → ℝ) → ℝ) (S M : ℝ), 0 < h → 1 ≤ h * Real.sqrt D.card →
    h * Real.sqrt D.card ≤ S → 1 ≤ M → IsUnit (compress (meshK h u V) Dᶜ).det →
    X ⊆ Z.map (Function.Embedding.subtype _) → Y ⊆ Z.map (Function.Embedding.subtype _) →
    (∀ V', 1 ≤ U V') →
    (∀ V', TraceGrowth (schurOn_isHermitian (meshK_isHermitian h u
      (withMean D 0 fun z => if z ∈ D then V' z else V z)) D) Z (U V')) →
    ∫⁻ V', ENNReal.ofReal (U V') ∂noiseLaw N ≤ ENNReal.ofReal M →
      ∫⁻ V', ENNReal.ofReal (hsOn (meshK h u fun z => if z ∈ D then V' z else V z)⁻¹ X Y ^ q)
        ∂noiseLaw N ≤ ENNReal.ofReal (C * S * M ^ q) := by
  obtain ⟨C, hC, hmom⟩ := shift_moment_two.{0} (k := 0) (σ₀ := 1) hq hq' le_rfl one_pos
  refine ⟨2 * C, by positivity, ?_⟩
  intro h u N _ D X Y Z V U S M hh hlow hup hM hF hX hY hU1 hTG hUint
  have : IsProbabilityMeasure (noiseLaw N) := by
    unfold noiseLaw
    infer_instance
  have hr : 0 < h * Real.sqrt D.card := by linarith
  have hsq : 0 < Real.sqrt D.card := pos_of_mul_pos_right hr hh.le
  have hS0 : 0 ≤ S := hr.le.trans hup
  have hM0 : 0 < M := by linarith
  set c : ℝ := -(h⁻¹ / Real.sqrt D.card) with hc
  have hc0 : c ≠ 0 := neg_ne_zero.2 (div_ne_zero (inv_ne_zero hh.ne') hsq.ne')
  set σ : ℝ≥0 := ⟨(h * Real.sqrt D.card)⁻¹, (inv_pos.2 hr).le⟩ with hσ
  have hσ0 : 0 < σ := by
    change (0 : ℝ) < (h * Real.sqrt D.card)⁻¹
    exact inv_pos.2 hr
  have hσ1 : (σ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ hlow
  have hlaw : gaussianReal (c * 0) (NNReal.mk (c ^ 2) (sq_nonneg _) * 1) =
      gaussianReal 0 (σ ^ 2) := by
    congr 1
    · exact mul_zero c
    · rw [mul_one]
      refine NNReal.eq ?_
      change c ^ 2 = ((h * Real.sqrt D.card)⁻¹) ^ 2
      rw [hc, neg_sq, mul_inv, div_eq_mul_inv]
  set F : (Site N → ℝ) → ℝ≥0∞ := fun V' => ENNReal.ofReal
    (hsOn (meshK h u fun z => if z ∈ D then V' z else V z)⁻¹ X Y ^ q) with hFdef
  have hFm : Measurable F := by
    have hW : Measurable fun (V' : Site N → ℝ) z => if z ∈ D then V' z else V z := by
      refine Measurable.of_eval fun z => ?_
      by_cases hz : z ∈ D
      · simp only [ite_eq_left hz]
        exact measurable_pi_apply z
      · simp only [ite_eq_right hz]
        exact measurable_const
    have he : ∀ a b : Site N, Measurable fun V' : Site N → ℝ =>
        (meshK h u fun z => if z ∈ D then V' z else V z)⁻¹ a b := fun a b =>
      matrix_inv_measurable (fun x y => (((continuous_apply_apply x y).comp
        (inner_cont _ _ _ _)).measurable).comp hW) a b
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ q)
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun b _ => (he a b).norm.pow_const 2)
  have hin : ∀ V', ∫⁻ g, F (withMean D g V') ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (C * S * U V' ^ q) := by
    intro V'
    have hF0 : IsUnit (compress
        (meshK h u (withMean D 0 fun z => if z ∈ D then V' z else V z)) Dᶜ).det := by
      have e : compress (meshK h u (withMean D 0 fun z => if z ∈ D then V' z else V z)) Dᶜ =
          compress (meshK h u V) Dᶜ := by
        refine inner_compress_congr _ _ _ _ fun z hz => ?_
        rw [withMean, ite_eq_right (Finset.mem_compl.1 hz), ite_eq_right (Finset.mem_compl.1 hz)]
      rwa [e]
    have hpt : ∀ g, F (withMean D g V') ≤ ENNReal.ofReal ((1 + |c * g|) ^ (0 : ℝ) *
        hsOn (schurOn (meshK h u (withMean D 0 fun z => if z ∈ D then V' z else V z)) D +
          ((c * g : ℝ) : ℂ) • (1 : Matrix D D ℂ))⁻¹ Z Z ^ q) := by
      intro g
      rw [Real.rpow_zero, one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.sqrt_nonneg _) ?_ hq.le)
      rw [inner_shift h u g D V V']
      exact inner_hs_le hF0 _ hX hY
    refine (lintegral_mono hpt).trans ?_
    rw [← (measurableEmbedding_mulLeft₀ hc0).lintegral_map (fun t => ENNReal.ofReal
        ((1 + |t|) ^ (0 : ℝ) *
          hsOn (schurOn (meshK h u (withMean D 0 fun z => if z ∈ D then V' z else V z)) D +
            (t : ℂ) • (1 : Matrix D D ℂ))⁻¹ Z Z ^ q)),
      gaussianReal_map_const_mul, hlaw]
    refine (hmom (schurOn_isHermitian (meshK_isHermitian h u _) D) Z (U V') (hU1 V') (hTG V')
      σ hσ0 hσ1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hU0 : 0 ≤ U V' := zero_le_one.trans (hU1 V')
    have e : (σ : ℝ)⁻¹ = h * Real.sqrt D.card := inv_inv _
    rw [e]
    gcongr
  change ∫⁻ V', F V' ∂noiseLaw N ≤ _
  rw [noise_split_mean D hFm]
  calc ∫⁻ V', ∫⁻ g, F (withMean D g V') ∂gaussianReal 0 1 ∂noiseLaw N
      ≤ ∫⁻ V', (ENNReal.ofReal (C * S * M ^ q) +
          ENNReal.ofReal (C * S * M ^ (q - 1)) * ENNReal.ofReal (U V')) ∂noiseLaw N := by
        refine lintegral_mono fun V' => (hin V').trans ?_
        have hU0 : 0 ≤ U V' := zero_le_one.trans (hU1 V')
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_left (inner_rpow_le hq hq' hM0 hU0)
          (mul_nonneg hC.le hS0)).trans (le_of_eq (by ring))
    _ = ENNReal.ofReal (C * S * M ^ q) + ENNReal.ofReal (C * S * M ^ (q - 1)) *
          ∫⁻ V', ENNReal.ofReal (U V') ∂noiseLaw N := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (C * S * M ^ q) +
          ENNReal.ofReal (C * S * M ^ (q - 1)) * ENNReal.ofReal M := by gcongr
    _ = ENNReal.ofReal (2 * C * S * M ^ q) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [Real.rpow_sub_one hM0.ne']
        field_simp
        ring

/-! ### The two positions of the centres -/

/-- Two centres at distance at most `32 L₀`: `D` is the ball of radius `50 L₀` about the first,
proof of (8.11) [disp:proxy:11]. -/
theorem inner_moment_one {q : ℝ} (hq : 0 < q) (hq' : q < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (h u : ℝ) (N : ℕ) [NeZero N], 0 < h → h ≤ 1 → 100 * formLen h + 2 ≤ N →
    ∀ x y : Site N, torusDist y x ≤ 32 * formLen h → ∀ V : Site N → ℝ,
      IsUnit (compress (meshK h u V) (tball x (50 * formLen h))ᶜ).det →
        ∫⁻ V', ENNReal.ofReal (hsOn (meshK h u
            fun z => if z ∈ tball x (50 * formLen h) then V' z else V z)⁻¹
              (tball x (10 * formLen h)) (tball y (10 * formLen h)) ^ q) ∂noiseLaw N ≤
          ENNReal.ofReal (C * (1 + |u|) ^ q) := by
  obtain ⟨C, hC, hcore⟩ := inner_core hq hq'
  obtain ⟨T, hT, htr⟩ := inner_trace
  obtain ⟨A, hA, hw⟩ := inner_weight
  set M : ℝ := T * A * 2500 with hM
  have hM1 : 1 ≤ M := by
    have : 1 ≤ T * A := one_le_mul_of_one_le_of_one_le hT hA
    rw [hM]
    linarith
  refine ⟨C * 201 * M ^ q, by positivity, ?_⟩
  intro h u N _ hh h1 hN x y hxy V hF
  obtain ⟨hL1, hhL, hhL'⟩ := inner_len hh h1
  set L := formLen h with hL
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hcard : (tball x (50 * L)).card = (100 * L + 1) ^ 2 := by
    rw [show 100 * L + 1 = 2 * (50 * L) + 1 by ring]
    exact le_antisymm (inner_card_le _ _) (inner_card_ge _ (by omega))
  have hsqrt : Real.sqrt (tball x (50 * L)).card = 100 * L + 1 := by
    rw [hcard]
    push_cast
    exact Real.sqrt_sq (by positivity)
  have hlow : 1 ≤ h * Real.sqrt (tball x (50 * L)).card := by
    rw [hsqrt]
    nlinarith
  have hup : h * Real.sqrt (tball x (50 * L)).card ≤ 201 := by
    rw [hsqrt]
    nlinarith
  have hZ : ∀ w : Site N, torusDist w x ≤ (50 - 4) * L →
      w ∈ (Finset.univ.filter fun s : tball x (50 * L) =>
        torusDist (s : Site N) x ≤ (50 - 4) * L).map (Function.Embedding.subtype _) := by
    intro w hw'
    have hmem : w ∈ tball x (50 * L) :=
      inner_mem.2 (hw'.trans (Nat.mul_le_mul_right _ (by norm_num)))
    exact Finset.mem_map.2
      ⟨⟨w, hmem⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw'⟩, rfl⟩
  have hX : tball x (10 * L) ⊆ _ := fun w hw' =>
    hZ w ((inner_mem.1 hw').trans (Nat.mul_le_mul_right _ (by norm_num)))
  have hY : tball y (10 * L) ⊆ _ := fun w hw' => by
    refine hZ w ((inner_tri w y x).trans ?_)
    have := inner_mem.1 hw'
    omega
  have hint : ∫⁻ V', ENNReal.ofReal (T * boxWeight 1 h (h ^ 2)⁻¹ (shiftedEdge h - h ^ 2 * u)
        (tball x (50 * L)) (centreOn (tball x (50 * L)) V')) ∂noiseLaw N ≤
      ENNReal.ofReal (M * (1 + |u|)) := by
    have hB : L ^ 2 ≤ (tball x (50 * L)).card := by
      rw [hcard]
      exact Nat.pow_le_pow_left (by omega) 2
    have hw1 := hw h u N hh h1 (by omega) x 50 (by norm_num) (tball x (50 * L)) hB
    simp only [ENNReal.ofReal_mul (zero_le_one.trans hT)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hw1 _).trans ?_
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hT)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hM]
    push_cast
    ring
  refine (hcore h u N (tball x (50 * L)) (tball x (10 * L)) (tball y (10 * L))
    (Finset.univ.filter fun s : tball x (50 * L) => torusDist (s : Site N) x ≤ (50 - 4) * L) V
    (fun V' => T * boxWeight 1 h (h ^ 2)⁻¹ (shiftedEdge h - h ^ 2 * u) (tball x (50 * L))
      (centreOn (tball x (50 * L)) V'))
    201 (M * (1 + |u|)) hh hlow hup
    (one_le_mul_of_one_le_of_one_le hM1 (le_add_of_nonneg_right (abs_nonneg u))) hF hX hY
    (fun V' => one_le_mul_of_one_le_of_one_le hT (inner_box_one _ _ _ _ _ _))
    (fun V' => htr h u N hh h1 x 50 (by norm_num) (by omega) (tball x (50 * L)) subset_rfl
      _ V' fun z hz => ite_eq_left hz) hint).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Real.mul_rpow (zero_le_one.trans hM1) (by positivity)]
  ring

/-- Two centres at distance more than `32 L₀`: `D` is the union of the balls of radius `14 L₀`,
proof of (8.11) [disp:proxy:11]. -/
theorem inner_moment_two {q : ℝ} (hq : 0 < q) (hq' : q < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (h u : ℝ) (N : ℕ) [NeZero N], 0 < h → h ≤ 1 → 28 * formLen h + 2 ≤ N →
    ∀ x y : Site N, 32 * formLen h < torusDist y x → ∀ V : Site N → ℝ,
      IsUnit (compress (meshK h u V)
        (tball x (14 * formLen h) ∪ tball y (14 * formLen h))ᶜ).det →
        ∫⁻ V', ENNReal.ofReal (hsOn (meshK h u fun z =>
            if z ∈ tball x (14 * formLen h) ∪ tball y (14 * formLen h) then V' z else V z)⁻¹
              (tball x (10 * formLen h)) (tball y (10 * formLen h)) ^ q) ∂noiseLaw N ≤
          ENNReal.ofReal (C * (1 + |u|) ^ q) := by
  obtain ⟨C, hC, hcore⟩ := inner_core hq hq'
  obtain ⟨T, hT, htr⟩ := inner_trace
  obtain ⟨A, hA, hw⟩ := inner_weight
  set M : ℝ := T * A * 392 with hM
  have hM1 : 1 ≤ M := by
    have : 1 ≤ T * A := one_le_mul_of_one_le_of_one_le hT hA
    rw [hM]
    linarith
  refine ⟨C * 81 * M ^ q, by positivity, ?_⟩
  intro h u N _ hh h1 hN x y _ V hF
  obtain ⟨hL1, hhL, hhL'⟩ := inner_len hh h1
  set L := formLen h with hL
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  set D := tball x (14 * L) ∪ tball y (14 * L) with hD
  have hcard : ∀ z : Site N, (tball z (14 * L)).card = (28 * L + 1) ^ 2 := by
    intro z
    rw [show 28 * L + 1 = 2 * (14 * L) + 1 by ring]
    exact le_antisymm (inner_card_le _ _) (inner_card_ge _ (by omega))
  have hge : (28 * L + 1) ^ 2 ≤ D.card := by
    rw [← hcard x]
    exact Finset.card_le_card Finset.subset_union_left
  have hle : D.card ≤ 2 * (28 * L + 1) ^ 2 := by
    refine (Finset.card_union_le _ _).trans (le_of_eq ?_)
    rw [hcard, hcard, two_mul]
  have hlow : 1 ≤ h * Real.sqrt D.card := by
    have h2 : (28 * L + 1 : ℝ) ≤ Real.sqrt D.card :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hge)
    have h3 := mul_le_mul_of_nonneg_left h2 hh.le
    nlinarith
  have hup : h * Real.sqrt D.card ≤ 81 := by
    have h2 : (D.card : ℝ) ≤ 2 * (28 * L + 1) ^ 2 := by exact_mod_cast hle
    have h3 : h * (28 * L + 1) ≤ 57 := by nlinarith
    have h4 : (h * Real.sqrt D.card) ^ 2 ≤ 81 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc h ^ 2 * (D.card : ℝ) ≤ h ^ 2 * (2 * (28 * L + 1) ^ 2) := by gcongr
        _ = 2 * (h * (28 * L + 1)) ^ 2 := by ring
        _ ≤ 2 * 57 ^ 2 := by gcongr
        _ ≤ 81 ^ 2 := by norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h4
  have hZ : ∀ z w : Site N, tball z (14 * L) ⊆ D → torusDist w z ≤ (14 - 4) * L →
      w ∈ (Finset.univ.filter fun s : D =>
        torusDist (s : Site N) z ≤ (14 - 4) * L).map (Function.Embedding.subtype _) := by
    intro z w hzD hw'
    have hmem : w ∈ D := hzD (inner_mem.2 (hw'.trans (Nat.mul_le_mul_right _ (by norm_num))))
    exact Finset.mem_map.2
      ⟨⟨w, hmem⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw'⟩, rfl⟩
  set Zx := Finset.univ.filter fun s : D => torusDist (s : Site N) x ≤ (14 - 4) * L with hZx
  set Zy := Finset.univ.filter fun s : D => torusDist (s : Site N) y ≤ (14 - 4) * L with hZy
  have hX : tball x (10 * L) ⊆ (Zx ∪ Zy).map (Function.Embedding.subtype _) := fun w hw' =>
    Finset.map_subset_map.2 Finset.subset_union_left
      (hZ x w Finset.subset_union_left (inner_mem.1 hw'))
  have hY : tball y (10 * L) ⊆ (Zx ∪ Zy).map (Function.Embedding.subtype _) := fun w hw' =>
    Finset.map_subset_map.2 Finset.subset_union_right
      (hZ y w Finset.subset_union_right (inner_mem.1 hw'))
  set W : Site N → (Site N → ℝ) → ℝ := fun z V' => T * boxWeight 1 h (h ^ 2)⁻¹
    (shiftedEdge h - h ^ 2 * u) (tball z (14 * L)) (centreOn D V') with hWdef
  have hW1 : ∀ z V', 1 ≤ W z V' := fun z V' =>
    one_le_mul_of_one_le_of_one_le hT (inner_box_one _ _ _ _ _ _)
  have hWint : ∀ z, ∫⁻ V', ENNReal.ofReal (W z V') ∂noiseLaw N ≤
      ENNReal.ofReal (T * (A * 196 * (1 + |u|))) := by
    intro z
    have hB : L ^ 2 ≤ D.card := (Nat.pow_le_pow_left (by omega) 2).trans hge
    have hw1 := hw h u N hh h1 (by omega) z 14 (by norm_num) D hB
    simp only [hWdef, ENNReal.ofReal_mul (zero_le_one.trans hT)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hw1 _).trans (le_of_eq ?_)
    congr 3
    push_cast
    ring
  have hint : ∫⁻ V', ENNReal.ofReal (W x V' + W y V') ∂noiseLaw N ≤
      ENNReal.ofReal (M * (1 + |u|)) := by
    have hm : Measurable fun V' : Site N → ℝ => ENNReal.ofReal (W x V') :=
      ENNReal.measurable_ofReal.comp ((inner_box_meas _ _ _ _ _ _).const_mul T)
    have h0 : ∀ z V', 0 ≤ W z V' := fun z V' => zero_le_one.trans (hW1 z V')
    have hT0 : 0 ≤ T := zero_le_one.trans hT
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    simp only [ENNReal.ofReal_add (h0 x _) (h0 y _)]
    rw [lintegral_add_left hm]
    refine (add_le_add (hWint x) (hWint y)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hM]
    ring
  refine (hcore h u N D (tball x (10 * L)) (tball y (10 * L)) (Zx ∪ Zy) V
    (fun V' => W x V' + W y V') 81 (M * (1 + |u|)) hh hlow hup
    (one_le_mul_of_one_le_of_one_le hM1 (le_add_of_nonneg_right (abs_nonneg u))) hF hX hY
    (fun V' => (hW1 x V').trans (le_add_of_nonneg_right (zero_le_one.trans (hW1 y V'))))
    (fun V' => (htr h u N hh h1 x 14 (by norm_num) (by omega) D Finset.subset_union_left
        _ V' fun z hz => ite_eq_left hz).union
      (htr h u N hh h1 y 14 (by norm_num) (by omega) D Finset.subset_union_right
        _ V' fun z hz => ite_eq_left hz)) hint).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Real.mul_rpow (zero_le_one.trans hM1) (by positivity)]
  ring

end AndersonEdge
