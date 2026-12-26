module

public import AndersonEdge.Cuts.Inputs
public import AndersonEdge.Window.Schur

/-!
# Densities with an exceptional event

(5.12) [pt:marked-density] and its case (5.2) [pt:marked]: the mean spectral mass of a ball on an
event of small probability, for every Borel set of energies and with no lower bound on its length.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The bound `φ(z) ≤ C a⁻¹ p^{1-ε/2} e^{-εz²/8}` in the proofs of (5.2) [pt:marked] and
(5.12) [pt:marked-density], for a probability `p` that is at least `a φ(|z| + 1)`. -/
theorem marked_gauss_le {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : ∃ C : ℝ, 0 < C ∧ ∀ z p a : ℝ, 0 < a →
    a ≤ 1 → p ≤ 1 → a * gaussianPDFReal 0 1 (|z| + 1) ≤ p →
      gaussianPDFReal 0 1 z ≤ C * a⁻¹ * p ^ (1 - ε / 2) * Real.exp (-(ε * z ^ 2 / 8)) := by
  refine ⟨Real.exp (2 / ε + 1 / 2), Real.exp_pos _, fun z p a ha ha1 _ hp => ?_⟩
  have hφ : ∀ t : ℝ, gaussianPDFReal 0 1 t =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) :=
    fun t => by simp [gaussianPDFReal, neg_div]
  rw [hφ] at hp ⊢
  have hc1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    linarith [Real.pi_gt_three]
  have hc0 : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  set c := (Real.sqrt (2 * Real.pi))⁻¹
  set r := 1 - ε / 2 with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r ≤ 1 := by linarith
  have h1 : a * (c * Real.exp (-((|z| + 1) ^ 2 / 2) * r)) ≤ p ^ r := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hp hr0.le)
    rw [Real.mul_rpow ha.le (by positivity), Real.mul_rpow hc0.le (Real.exp_pos _).le,
      ← Real.exp_mul]
    have h2 := Real.rpow_le_rpow_of_exponent_ge ha ha1 hr1
    have h3 := Real.rpow_le_rpow_of_exponent_ge hc0 hc1 hr1
    rw [Real.rpow_one] at h2 h3
    gcongr
  have h4 : -(z ^ 2 / 2) ≤ 2 / ε + 1 / 2 + -((|z| + 1) ^ 2 / 2) * r + -(ε * z ^ 2 / 8) := by
    have h5 : 2 / ε * (ε * |z| / 4 - 1) ^ 2 = ε * |z| ^ 2 / 8 + 2 / ε - |z| := by
      field_simp
      ring
    have h6 : 0 ≤ 2 / ε * (ε * |z| / 4 - 1) ^ 2 := by positivity
    have h7 : 0 ≤ ε * |z| := by positivity
    rw [h5] at h6
    rw [← sq_abs z, hr]
    nlinarith
  calc c * Real.exp (-(z ^ 2 / 2))
      ≤ c * Real.exp (2 / ε + 1 / 2 + -((|z| + 1) ^ 2 / 2) * r + -(ε * z ^ 2 / 8)) := by gcongr
    _ = Real.exp (2 / ε + 1 / 2) * a⁻¹ * (a * (c * Real.exp (-((|z| + 1) ^ 2 / 2) * r))) *
          Real.exp (-(ε * z ^ 2 / 8)) := by
        rw [Real.exp_add, Real.exp_add]
        field_simp
    _ ≤ _ := by gcongr


/-! ### Summation over shells -/

/-- Nonnegative numbers with linear growth of the partial sums, summed over the shells
`n ≤ |z| < n + 1` against `e^{-εz²/8}`, in the proof of (5.2) [pt:marked]. -/
private theorem marked_shells {ε : ℝ} (hε : 0 < ε) : ∃ S : ℝ, 0 < S ∧
    ∀ {ι : Type} [Fintype ι] (z a : ι → ℝ) (B : ℝ), (∀ i, 0 ≤ a i) → 0 ≤ B →
      (∀ T : ℝ, 0 ≤ T → ∑ i with |z i| ≤ T, a i ≤ B * (1 + T)) →
        ∑ i, Real.exp (-(ε * z i ^ 2 / 8)) * a i ≤ S * B := by
  have hsm : Summable fun n : ℕ => Real.exp (-(ε * (n : ℝ) ^ 2 / 8)) * ((n : ℝ) + 2) := by
    have h1 := ((summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul 1
      (r := ε / 8) (by positivity))).mul_left (Real.exp (ε / 4))
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have h3 : Real.exp (-(ε * (n : ℝ) ^ 2 / 8)) ≤
        Real.exp (ε / 4) * Real.exp (-(ε / 8) * ((n + 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith
    calc _ ≤ Real.exp (ε / 4) * Real.exp (-(ε / 8) * ((n + 2 : ℕ) : ℝ)) * ((n : ℝ) + 2) := by
          gcongr
      _ = _ := by push_cast; ring
  set S := ∑' n : ℕ, Real.exp (-(ε * (n : ℝ) ^ 2 / 8)) * ((n : ℝ) + 2) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨S + 1, by positivity, fun {ι} _ z a B ha hB h => ?_⟩
  set R := Finset.univ.image fun i => ⌊|z i|⌋₊ with hR
  have h0 : ∀ i, Real.exp (-(ε * z i ^ 2 / 8)) * a i ≤
      Real.exp (-(ε * (⌊|z i|⌋₊ : ℝ) ^ 2 / 8)) * a i := by
    intro i
    have h2 : (⌊|z i|⌋₊ : ℝ) ^ 2 ≤ z i ^ 2 := by
      rw [← sq_abs (z i)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (abs_nonneg _)) 2
    have := ha i
    gcongr
  refine (Finset.sum_le_sum fun i _ => h0 i).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := R) (g := fun i => ⌊|z i|⌋₊)
    fun i hi => Finset.mem_image_of_mem _ hi]
  calc _ ≤ ∑ n ∈ R, Real.exp (-(ε * (n : ℝ) ^ 2 / 8)) * ((n : ℝ) + 2) * B := by
        refine Finset.sum_le_sum fun n _ => ?_
        have h1 : ∑ i with ⌊|z i|⌋₊ = n, Real.exp (-(ε * (⌊|z i|⌋₊ : ℝ) ^ 2 / 8)) * a i =
            Real.exp (-(ε * (n : ℝ) ^ 2 / 8)) * ∑ i with ⌊|z i|⌋₊ = n, a i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
        rw [h1, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc _ ≤ ∑ i with |z i| ≤ (n : ℝ) + 1, a i := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => ha i
              have h3 := (Finset.mem_filter.1 hi).2
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              rw [← h3]
              exact (Nat.lt_floor_add_one _).le
          _ ≤ _ := h ((n : ℝ) + 1) (by positivity)
          _ = _ := by ring
    _ = (∑ n ∈ R, Real.exp (-(ε * (n : ℝ) ^ 2 / 8)) * ((n : ℝ) + 2)) * B := by
        rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        ((hsm.sum_le_tsum _ fun n _ => by positivity).trans (by linarith)) hB

/-! ### The exceptional event on one line -/

/-- A set of length `a` within distance one of `z` has probability at least `a φ(|z| + 1)`, in the
proof of (5.12) [pt:marked-density]. -/
private theorem marked_prob_ge {a z : ℝ} {Q : ℝ → Prop} (hQ : MeasurableSet {z' | Q z'})
    (h : ENNReal.ofReal a ≤ volume {z' | |z' - z| ≤ 1 ∧ Q z'}) :
    ENNReal.ofReal (a * gaussianPDFReal 0 1 (|z| + 1)) ≤ gaussianReal 0 1 {z' | Q z'} := by
  have hS : MeasurableSet {z' | |z' - z| ≤ 1 ∧ Q z'} :=
    
    (measurableSet_le (f := fun z' : ℝ => |z' - z|) (by fun_prop) measurable_const).inter hQ
  refine le_trans ?_ (measure_mono (fun z' hz' => hz'.2 :
    {z' | |z' - z| ≤ 1 ∧ Q z'} ⊆ {z' | Q z'}))
  rw [gaussianReal_apply 0 one_ne_zero, mul_comm, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  refine (mul_le_mul_right h _).trans ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono' hS fun z' hz' => ENNReal.ofReal_le_ofReal ?_
  simp only [gaussianPDFReal, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : |z'| ≤ |z| + 1 := by
    have := abs_add_le (z' - z) z
    rw [sub_add_cancel] at this
    linarith [hz'.1]
  have h2 : z' ^ 2 ≤ (|z| + 1) ^ 2 := by
    rw [← sq_abs z']
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  simp only [NNReal.coe_one, mul_one]
  linarith

/-- The bound of the Gaussian density for a probability with values in `[0, ∞]`. -/
private theorem marked_pdf_le {C z a r e : ℝ} {P : ℝ≥0∞} (hC : 0 < C) (ha : 0 < a) (hr : 0 ≤ r)
    (hP : P ≤ 1) (hp : ENNReal.ofReal (a * gaussianPDFReal 0 1 (|z| + 1)) ≤ P)
    (h : ∀ p : ℝ, p ≤ 1 → a * gaussianPDFReal 0 1 (|z| + 1) ≤ p →
      gaussianPDFReal 0 1 z ≤ C * a⁻¹ * p ^ r * Real.exp e) :
    gaussianPDF 0 1 z ≤ ENNReal.ofReal (C * a⁻¹) * P ^ r * ENNReal.ofReal (Real.exp e) := by
  have hPt : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  have h1 := h P.toReal (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one]))
    ((ENNReal.ofReal_le_iff_le_toReal hPt).1 hp)
  rw [gaussianPDF]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr, ENNReal.ofReal_toReal hPt]

/-! ### Hölder's inequality -/

/-- Hölder's inequality with the exponents `k` and `k / (k - 1)` for a weight with a moment of order
`k` and a probability on each line, in the proof of (5.2) [pt:marked]. -/
private theorem marked_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ} (hk : 1 < k)
    {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω) (hWm : Measurable W) {P : Ω → ℝ≥0∞} (hP : Measurable P)
    {c Q : ℝ} (hc : 1 ≤ c) (hQ : 0 ≤ Q)
    (h : ∫⁻ ω, ENNReal.ofReal (W ω ^ k) ∂μ ≤ ENNReal.ofReal (c * Q ^ k)) :
    ∫⁻ ω, ENNReal.ofReal (W ω) * P ω ^ (1 - (k : ℝ)⁻¹) ∂μ ≤
      ENNReal.ofReal (c * Q) * (∫⁻ ω, P ω ∂μ) ^ (1 - (k : ℝ)⁻¹) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hi : (k : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk'
  have hr : 0 < 1 - (k : ℝ)⁻¹ := by linarith
  have hpq : (k : ℝ).HolderConjugate (1 - (k : ℝ)⁻¹)⁻¹ := by
    rw [Real.holderConjugate_iff]
    exact ⟨hk', by rw [inv_inv]; ring⟩
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun ω => ENNReal.ofReal (W ω))
    (g := fun ω => P ω ^ (1 - (k : ℝ)⁻¹)) hWm.ennreal_ofReal.aemeasurable
    (hP.pow_const _).aemeasurable).trans ?_
  have h1 : ∀ ω, (P ω ^ (1 - (k : ℝ)⁻¹)) ^ (1 - (k : ℝ)⁻¹)⁻¹ = P ω := fun ω => by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]
  have h2 : ∀ ω, ENNReal.ofReal (W ω) ^ (k : ℝ) = ENNReal.ofReal (W ω ^ k) := fun ω => by
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (hW ω)]
  simp only [h1, h2, one_div, inv_inv]
  refine mul_le_mul_left ((ENNReal.rpow_le_rpow h (by positivity)).trans ?_) _
  have h3 : c * Q ^ k ≤ (c * Q) ^ k := by
    rw [mul_pow]
    have := le_self_pow₀ hc (by omega : k ≠ 0)
    gcongr
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h3) (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hk0.ne', ENNReal.rpow_one]

/-! ### Balls, the weight and the split -/

variable {l : ℕ} [NeZero l]

/-- The noise law is a probability measure. -/
private theorem marked_noise (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- A ball of radius `r` on a torus of side at least `2 r + 1` has `(2 r + 1)²` sites or more. -/
private theorem marked_card_ge (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    (2 * r + 1) ^ 2 ≤ (tball x r).card := by
  have near : ∀ (a : ZMod l) (k : ℕ), k < 2 * r + 1 →
      cyclicDist (a - (r : ZMod l) + (k : ZMod l)) a ≤ r := by
    intro a k hk
    rcases le_total r k with h | h
    · refine min_le_of_left_le ?_
      rw [show a - (r : ZMod l) + (k : ZMod l) - a = ((k - r : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · refine min_le_of_right_le ?_
      rw [show a - (a - (r : ZMod l) + (k : ZMod l)) = ((r - k : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
  have cast : ∀ a b : ℕ, a < 2 * r + 1 → b < 2 * r + 1 → (a : ZMod l) = (b : ZMod l) → a = b := by
    intro a b ha hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hle : (Finset.range (2 * r + 1) ×ˢ Finset.range (2 * r + 1)).card ≤ (tball x r).card := by
    refine Finset.card_le_card_of_injOn (fun p => ((x.1 - (r : ZMod l) + (p.1 : ZMod l),
      x.2 - (r : ZMod l) + (p.2 : ZMod l)) : Site l)) (fun p hp => ?_) fun p hp q hq h => ?_
    · have h := Finset.mem_product.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (near _ _ (Finset.mem_range.1 h.1))
        (near _ _ (Finset.mem_range.1 h.2))⟩
    · have hp' := Finset.mem_product.1 hp
      have hq' := Finset.mem_product.1 hq
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext
        (cast _ _ (Finset.mem_range.1 hp'.1) (Finset.mem_range.1 hq'.1) h.1)
        (cast _ _ (Finset.mem_range.1 hp'.2) (Finset.mem_range.1 hq'.2) h.2)
  rwa [Finset.card_product, Finset.card_range, ← sq] at hle

/-- A ball of radius `r` on a torus of any side has at most `(2 r + 1)²` sites. -/
private theorem marked_card_le (x : Site l) (r : ℕ) : (tball x r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : ∀ a b : ZMod l, cyclicDist b a ≤ r →
      b ∈ (Finset.range (2 * r + 1)).image fun k : ℕ => a - (r : ZMod l) + (k : ZMod l) := by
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
      ((Finset.range (2 * r + 1)).image fun k : ℕ => x.1 - (r : ZMod l) + (k : ZMod l)) ×ˢ
        ((Finset.range (2 * r + 1)).image fun k : ℕ => x.2 - (r : ZMod l) + (k : ZMod l)) := by
    intro z hz
    have h := (Finset.mem_filter.1 hz).2
    exact Finset.mem_product.2 ⟨h1 _ _ ((le_max_left _ _).trans h),
      h1 _ _ ((le_max_right _ _).trans h)⟩
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.card_product, sq]
  gcongr <;> exact Finset.card_image_le.trans (Finset.card_range _).le

/-- On `D` the potential with zero mean over `D` is the centred one, so the weights agree. -/
private theorem marked_weight_mean (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) :
    boxWeight sg lam κ E D (withMean D 0 V) = barWeight sg lam κ E D V := by
  have h : compress (torusK sg lam κ E (withMean D 0 V)) D =
      compress (torusK sg lam κ E (centreOn D V)) D := by
    ext x y
    simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply]
    by_cases hxy : (x : Site l) = y
    · rw [hxy, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      simp [withMean, y.property]
    · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hxy]
  simp only [barWeight, boxWeight, h]

/-- The weight with the mean removed is a Borel function of the energy and the potential. -/
private theorem marked_weight_measurable (sg lam κ : ℝ) (D : Finset (Site l)) :
    Measurable fun q : ℝ × (Site l → ℝ) => barWeight sg lam κ (sg * q.1) D q.2 := by
  refine (opWeight_continuous (fun q : ℝ × (Site l → ℝ) => compress_isHermitian
    (torusK_isHermitian sg lam κ (sg * q.1) (centreOn D q.2)) D) ?_).measurable
  refine continuous_matrix fun x y => ?_
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply]
  by_cases h : (x : Site l) = y
  · rw [h]
    simp only [Matrix.diagonal_apply_eq, centreOn]
    fun_prop
  · simp only [Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The weight with the mean removed is a Borel function of the potential at each energy. -/
private theorem marked_weight_right (sg lam κ E : ℝ) (D : Finset (Site l)) :
    Measurable fun V : Site l → ℝ => barWeight sg lam κ (sg * E) D V := by
  have h := (marked_weight_measurable sg lam κ D).comp (measurable_prodMk_left (x := E))
  simp only [Function.comp_def] at h
  exact h

/-- The weight is at least one. -/
private theorem marked_weight_one (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) :
    1 ≤ barWeight sg lam κ E D V := (opWeight_spec _).1

/-- The potential with a new mean is a Borel function of the potential and the mean. -/
private theorem marked_mean_measurable (D : Finset (Site l)) :
    Measurable fun p : (Site l → ℝ) × ℝ => withMean D p.2 p.1 := by
  refine Measurable.of_eval fun x => ?_
  unfold withMean centreOn
  split_ifs <;> fun_prop

/-- The mean mass on an event of the energy and the configuration, as an iterated integral over the
mean on `D` and the residual field, §5.1 [ext:4.1]. -/
private theorem marked_split {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {J : Set ℝ}
    (hJ : MeasurableSet J) {D : Finset (Site l)} (hD : D.Nonempty) (X : Finset (Site l))
    {F : ℝ → (Site l → ℝ) → ℝ≥0∞} (hF : Measurable fun p : ℝ × (Site l → ℝ) => F p.1 p.2) :
    ∫⁻ V, torusSum (invDisorder lam) J (fun e ψ => F e V * ENNReal.ofReal (vecOn ψ X ^ 2))
        (fun y => sg * V y) ∂noiseLaw l =
      ∫⁻ V, ∫⁻ z, torusSum (invDisorder lam) J
        (fun e ψ => F e (withMean D z V) * ENNReal.ofReal (vecOn ψ X ^ 2))
        (fun y => sg * withMean D z V y) ∂gaussianReal 0 1 ∂noiseLaw l := by
  have hM : 0 < invDisorder lam := by
    unfold invDisorder
    positivity
  have hsq : ∀ e : ℝ, sg * (sg * e) = e := fun e => by rcases hsg with rfl | rfl <;> simp
  have hmass : Measurable fun ψ : Site l → ℂ => ENNReal.ofReal (vecOn ψ X ^ 2) := by
    unfold vecOn
    fun_prop
  have hsgm := noiseLaw_sign (l := l) hsg
  set Φ : (Site l → ℝ) → ℝ≥0∞ := fun V => torusSum (invDisorder lam) J
    (fun e ψ => F e V * ENNReal.ofReal (vecOn ψ X ^ 2)) (fun y => sg * V y) with hΦ
  have hΦm : AEMeasurable Φ (noiseLaw l) := by
    have h1 := torusSum_mark_aemeasurable hM hJ
      (m := fun e W ψ => F e (fun x => sg * W x) * ENNReal.ofReal (vecOn ψ X ^ 2))
      ((hF.comp (measurable_fst.prodMk (hsgm.measurable.comp measurable_snd.fst))).mul
        (hmass.comp measurable_snd.snd))
      fun e W ψ c hc => by simp [vecOn, hc]
    refine (h1.comp_quasiMeasurePreserving hsgm.quasiMeasurePreserving).congr
      (ae_of_all _ fun V => ?_)
    simp only [Function.comp_def, hsq, hΦ]
  have hN : 0 < profNorm D fun _ => 1 := by
    simpa [profNorm] using hD
  have h1 := withProf_measurePreserving hN
  simp only [withProf_one] at h1
  have := marked_noise l
  have h2 : AEMeasurable Φ
      (((noiseLaw l).prod (gaussianReal 0 1)).map fun p => withMean D p.2 p.1) := by
    rw [h1.map_eq]
    exact hΦm
  conv_lhs => rw [← h1.map_eq]
  rw [lintegral_map' h2 h1.measurable.aemeasurable]
  exact lintegral_prod _ (h2.comp_measurable h1.measurable)

/-- The sum over the roots at a fixed energy and residual field: the bound of the Gaussian density
at a contributing root and the trace bound on shells, in the proof of (5.2) [pt:marked]. -/
private theorem marked_line {D : Finset (Site l)} {H : Matrix D D ℂ} (hH : H.IsHermitian)
    (X : Finset (Site l)) {ε a C S B r θ : ℝ} (ha : 0 < a) (hC : 0 < C) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hg : ∀ z p : ℝ, p ≤ 1 → a * gaussianPDFReal 0 1 (|z| + 1) ≤ p →
      gaussianPDFReal 0 1 z ≤ C * a⁻¹ * p ^ r * Real.exp (-(ε * z ^ 2 / 8)))
    (hsh : ∀ {ι : Type} [Fintype ι] (z a : ι → ℝ) (B : ℝ), (∀ i, 0 ≤ a i) → 0 ≤ B →
      (∀ T : ℝ, 0 ≤ T → ∑ i with |z i| ≤ T, a i ≤ B * (1 + T)) →
        ∑ i, Real.exp (-(ε * z i ^ 2 / 8)) * a i ≤ S * B)
    (htr : TraceGrowth hH (Finset.univ.filter fun y => (y : Site l) ∈ X) B)
    {A A' : Set (Site l → ℝ)} (hA' : MeasurableSet A') (V : Site l → ℝ)
    (hAA : ∀ z : ℝ, withMean D z V ∈ A →
      ENNReal.ofReal a ≤ volume {z' | |z' - z| ≤ 1 ∧ withMean D z' V ∈ A'}) :
    ∑ i : D, gaussianPDF 0 1 (hH.eigenvalues i / θ) *
        A.indicator 1 (withMean D (hH.eigenvalues i / θ) V) *
          ENNReal.ofReal (vecOn ⇑(hH.eigenvectorBasis i)
            (Finset.univ.filter fun y => (y : Site l) ∈ X) ^ 2) ≤
      ENNReal.ofReal (C * a⁻¹ * (S * B)) *
        gaussianReal 0 1 {z' | withMean D z' V ∈ A'} ^ r := by
  set P := gaussianReal 0 1 {z' | withMean D z' V ∈ A'} with hP
  set m : D → ℝ := fun i => vecOn ⇑(hH.eigenvectorBasis i)
    (Finset.univ.filter fun y => (y : Site l) ∈ X) ^ 2 with hm
  have h1 : ∀ i : D, gaussianPDF 0 1 (hH.eigenvalues i / θ) *
      A.indicator 1 (withMean D (hH.eigenvalues i / θ) V) * ENNReal.ofReal (m i) ≤
      ENNReal.ofReal (C * a⁻¹) * P ^ r * ENNReal.ofReal
        (Real.exp (-(ε * (hH.eigenvalues i / θ) ^ 2 / 8)) * m i) := by
    intro i
    by_cases hi : withMean D (hH.eigenvalues i / θ) V ∈ A
    · rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← mul_assoc]
      refine mul_le_mul_left (marked_pdf_le hC ha hr prob_le_one ?_ (hg _)) _
      exact marked_prob_ge (((marked_mean_measurable D).comp measurable_prodMk_left) hA')
        (hAA _ hi)
    · rw [Set.indicator_of_notMem hi, mul_zero, zero_mul]
      exact zero_le
  have h2 : ∑ i, Real.exp (-(ε * (hH.eigenvalues i / θ) ^ 2 / 8)) * m i ≤ S * B := by
    refine hsh _ m _ (fun i => sq_nonneg _) hB fun T hT => ?_
    have h4 : ∀ i, m i = ∑ y ∈ Finset.univ.filter (fun y : D => (y : Site l) ∈ X),
        ‖hH.eigenvectorBasis i y‖ ^ 2 := fun i =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h5 : ∀ i, |hH.eigenvalues i / θ| ≤ T ↔ |hH.eigenvalues i| ≤ θ * T := fun i => by
      rw [abs_div, abs_of_pos hθ, div_le_iff₀ hθ, mul_comm T]
    simp only [h4, h5]
    refine (htr (θ * T) (by positivity)).trans ?_
    gcongr
    exact mul_le_of_le_one_left hT hθ'
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (p := C * a⁻¹) (by positivity)]
  ring

/-- The mean of the weight times a power of a probability on each line, by Hölder's inequality and
the moment bound at a fixed energy, in the proof of (5.12) [pt:marked-density]. -/
private theorem marked_average {k : ℕ} (hk : 1 < k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ sg lam s κ E : ℝ,
    IsEdgeSign sg → IsScale lam s κ → 1 ≤ scaleLen lam s → ∀ (l : ℕ) [NeZero l] (x : Site l)
    (ρ : ℕ), scaleLen lam s ≤ ρ → 2 * (ρ + 4 * scaleLen lam s) + 2 ≤ l →
    ∀ P : (Site l → ℝ) → ℝ≥0∞, Measurable P →
      ∫⁻ V, ENNReal.ofReal (barWeight sg lam κ (sg * E) (tball x (ρ + 4 * scaleLen lam s)) V) *
          P V ^ (1 - (k : ℝ)⁻¹) ∂noiseLaw l ≤
        ENNReal.ofReal (C * ((ρ : ℝ) / scaleLen lam s) ^ 2) *
          (ENNReal.ofReal (1 + |(sg * E - shiftedEdge lam) / (lam * Real.sqrt s) ^ 2|) *
            (∫⁻ V, P V ∂noiseLaw l) ^ (1 - (k : ℝ)⁻¹)) := by
  obtain ⟨M, hM⟩ := dirWeight_centred_moment
  refine ⟨max 1 (M k) * 25, by linarith [le_max_left 1 (M k)], ?_⟩
  intro sg lam s κ E hsg hSc hL1 l _ x ρ hρ hρl P hP
  have hh0 : 0 < lam * Real.sqrt s :=
    mul_pos hSc.lam_pos (Real.sqrt_pos.2 (by linarith [hSc.one_le]))
  set T := 1 + |(sg * E - shiftedEdge lam) / (lam * Real.sqrt s) ^ 2| with hT
  have hT1 : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have hTE : shiftedEdge lam ≤ sg * E + (T - 1) * (lam * Real.sqrt s) ^ 2 := by
    have h1 : 0 < (lam * Real.sqrt s) ^ 2 := by positivity
    rw [hT, add_sub_cancel_left, abs_div, abs_of_pos h1, div_mul_cancel₀ _ h1.ne']
    linarith [neg_abs_le (sg * E - shiftedEdge lam)]
  have hN := marked_card_ge x (r := ρ + 4 * scaleLen lam s) (by omega)
  have h1 := hM sg lam s κ (sg * E) T hsg hSc hT1 hTE l (by omega) x (ρ + 4 * scaleLen lam s)
    (by omega) _ subset_rfl _ ((Nat.pow_le_pow_left (by omega) 2).trans hN) k
  have hL0 : (0 : ℝ) < scaleLen lam s := by exact_mod_cast hL1
  have h3 : ((ρ + 4 * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s ≤
      5 * ((ρ : ℝ) / scaleLen lam s) := by
    rw [← mul_div_assoc]
    gcongr
    have : (scaleLen lam s : ℝ) ≤ ρ := by exact_mod_cast hρ
    push_cast
    linarith
  have h4 : (((ρ + 4 * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s) ^ 2 ≤
      25 * ((ρ : ℝ) / scaleLen lam s) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (by ring)
  set Q := (((ρ + 4 * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s) ^ 2 * T with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hWm := marked_weight_right sg lam κ E (tball x (ρ + 4 * scaleLen lam s))
  have hc : M k * Q ^ k ≤ max 1 (M k) * Q ^ k :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hmom : ∫⁻ V, ENNReal.ofReal
      (barWeight sg lam κ (sg * E) (tball x (ρ + 4 * scaleLen lam s)) V ^ k) ∂noiseLaw l ≤
        ENNReal.ofReal (max 1 (M k) * Q ^ k) := h1.trans (ENNReal.ofReal_le_ofReal hc)
  have hW0 : ∀ V : Site l → ℝ,
      0 ≤ barWeight sg lam κ (sg * E) (tball x (ρ + 4 * scaleLen lam s)) V :=
    fun V => zero_le_one.trans (marked_weight_one _ _ _ _ _ V)
  have h2 := marked_holder (μ := noiseLaw l) hk
    hW0 hWm hP (le_max_left 1 (M k)) hQ0 hmom
  refine h2.trans ?_
  rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc max 1 (M k) * Q ≤ max 1 (M k) * (25 * ((ρ : ℝ) / scaleLen lam s) ^ 2 * T) := by
        rw [hQ]
        gcongr
    _ = _ := by ring

/-- Relations between `h`, `L`, the radius `ρ ≥ L` and the number `N` of sites of the ball of radius
`ρ + 4 L`: the scale of the shift along the mean is at most one, and `√N / λ` is at most
`22 √s h⁻² ρ / L`. -/
private theorem marked_sizes {lam s : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1) (hs : 1 ≤ s)
    (hh : lam * Real.sqrt s ≤ 1) {ρ N : ℕ} (hρ : scaleLen lam s ≤ ρ)
    (hN : (2 * (ρ + 4 * scaleLen lam s) + 1) ^ 2 ≤ N)
    (hN' : N ≤ (2 * (ρ + 4 * scaleLen lam s) + 1) ^ 2) :
    1 ≤ scaleLen lam s ∧ IsScale lam s ((lam * Real.sqrt s) ^ 2)⁻¹ ∧
      0 < ((lam * Real.sqrt s) ^ 2)⁻¹ * lam / Real.sqrt N ∧
      ((lam * Real.sqrt s) ^ 2)⁻¹ * lam / Real.sqrt N ≤ 1 ∧
      Real.sqrt N / lam ≤
        22 * (Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ * ((ρ : ℝ) / scaleLen lam s)) := by
  have hr1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hs
  have hh0 : 0 < lam * Real.sqrt s := by positivity
  have hL1 : 1 ≤ scaleLen lam s := Nat.one_le_ceil_iff.2 (by positivity)
  have hL : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hL' : 1 / (lam * Real.sqrt s) ≤ (scaleLen lam s : ℝ) := Nat.le_ceil _
  have hS : IsScale lam s ((lam * Real.sqrt s) ^ 2)⁻¹ := by
    refine ⟨hlam, hlam', hs, hh, (inv_mul_cancel₀ (by positivity)).ge, ?_⟩
    rw [← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) hL' 2
  have hNe : Real.sqrt N = 2 * (ρ + 4 * scaleLen lam s) + 1 := by
    rw [le_antisymm hN' hN]
    push_cast
    exact Real.sqrt_sq (by positivity)
  have hL1' : (1 : ℝ) ≤ scaleLen lam s := by exact_mod_cast hL1
  have hρ' : (scaleLen lam s : ℝ) ≤ ρ := by exact_mod_cast hρ
  rw [hNe]
  generalize (scaleLen lam s : ℝ) = L at *
  have hρ0 : (0 : ℝ) < ρ := by linarith
  refine ⟨hL1, hS, by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    calc ((lam * Real.sqrt s) ^ 2)⁻¹ * lam = 1 / (lam * Real.sqrt s) * (Real.sqrt s)⁻¹ := by
          field_simp
      _ ≤ 1 / (lam * Real.sqrt s) * 1 := by
          gcongr
          exact inv_le_one_of_one_le₀ hr1
      _ ≤ _ := by linarith
  · have h1 : L * (lam * Real.sqrt s) ≤ 2 := by
      have h3 := mul_le_mul_of_nonneg_right hL.le hh0.le
      rw [add_mul, one_div, inv_mul_cancel₀ hh0.ne'] at h3
      linarith
    have h2 : 22 * (Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ * ((ρ : ℝ) / L)) =
        11 * ρ * (2 / (L * (lam * Real.sqrt s))) / lam := by
      field_simp
      ring
    rw [h2]
    gcongr
    calc 2 * ((ρ : ℝ) + 4 * L) + 1 ≤ 11 * ρ * 1 := by linarith
      _ ≤ _ := by
          gcongr
          rwa [one_le_div (by positivity)]

/-- The probability of an event on the line through `V` is a Borel function of the energy and the
potential, and its mean is the probability of the event, §5.1 [ext:4.1]. -/
private theorem marked_line_prob (D : Finset (Site l)) {A : Set (ℝ × (Site l → ℝ))}
    (hA : MeasurableSet A) :
    (Measurable fun q : ℝ × (Site l → ℝ) =>
      gaussianReal 0 1 {z | withMean D z q.2 ∈ {V | (q.1, V) ∈ A}}) ∧
    ∀ E, ∫⁻ V, gaussianReal 0 1 {z | withMean D z V ∈ {V | (E, V) ∈ A}} ∂noiseLaw l =
      noiseLaw l {V | (E, V) ∈ A} := by
  have hw := marked_mean_measurable D
  refine ⟨measurable_measure_prodMk_left (ν := gaussianReal 0 1)
    (s := {q : (ℝ × (Site l → ℝ)) × ℝ | (q.1.1, withMean D q.2 q.1.2) ∈ A})
    ((measurable_fst.fst.prodMk (hw.comp (measurable_fst.snd.prodMk measurable_snd))) hA),
    fun E => ?_⟩
  have h1 : MeasurableSet {V : Site l → ℝ | (E, V) ∈ A} := measurable_prodMk_left hA
  rw [← lintegral_indicator_one h1, noise_split_mean D (measurable_one.indicator h1)]
  refine lintegral_congr fun V => ?_
  exact (lintegral_indicator_one ((hw.comp measurable_prodMk_left) h1)).symm

/-- The averaging rule (5.1) [pt:schur] with a bound `c G` of the sum over the roots: the mean mass
on the event is at most the integral of `c G` over the energy and the configuration. -/
private theorem marked_schur {sg lam κ : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (hκ : 0 < κ)
    {J : Set ℝ} (hJ : MeasurableSet J) {D X : Finset (Site l)} (hD : D.Nonempty) (hX : X ⊆ D)
    {A : Set (ℝ × (Site l → ℝ))} (hA : MeasurableSet A) (c : ℝ) {G : ℝ → (Site l → ℝ) → ℝ≥0∞}
    (hG : Measurable fun q : ℝ × (Site l → ℝ) => G q.1 q.2)
    (h : ∀ (V : Site l → ℝ), ∀ E ∈ J,
      let hS := schurOn_isHermitian (torusK_isHermitian sg lam κ (sg * E) (withMean D 0 V)) D
      ∑ i : D, gaussianPDF 0 1 (hS.eigenvalues i / (κ * lam / Real.sqrt D.card)) *
          Set.indicator {V | (E, V) ∈ A} 1
            (withMean D (hS.eigenvalues i / (κ * lam / Real.sqrt D.card)) V) *
          ENNReal.ofReal (vecOn ⇑(hS.eigenvectorBasis i)
            (Finset.univ.filter fun y => (y : Site l) ∈ X) ^ 2) ≤
        ENNReal.ofReal c * G E V) :
    ∫⁻ V, torusSum (invDisorder lam) J (fun e ψ => A.indicator
        (fun _ => ENNReal.ofReal (vecOn ψ X ^ 2)) (e, V)) (fun y => sg * V y) ∂noiseLaw l ≤
      ENNReal.ofReal (Real.sqrt D.card / lam) * (ENNReal.ofReal c *
        ∫⁻ E in J, ∫⁻ V, G E V ∂noiseLaw l) := by
  have := marked_noise l
  have hFm : Measurable fun p : ℝ × (Site l → ℝ) =>
      Set.indicator {V | (p.1, V) ∈ A} (1 : (Site l → ℝ) → ℝ≥0∞) p.2 :=
    measurable_one.indicator hA
  have hmark : ∀ V : Site l → ℝ, torusSum (invDisorder lam) J (fun e ψ => A.indicator
      (fun _ => ENNReal.ofReal (vecOn ψ X ^ 2)) (e, V)) (fun y => sg * V y) =
      torusSum (invDisorder lam) J (fun e ψ => Set.indicator {V | (e, V) ∈ A} 1 V *
        ENNReal.ofReal (vecOn ψ X ^ 2)) (fun y => sg * V y) := by
    intro V
    congr 1
    funext e ψ
    by_cases h : (e, V) ∈ A <;> simp [h]
  simp only [hmark]
  rw [marked_split hsg hlam hJ hD X
    (F := fun e V => Set.indicator {V | (e, V) ∈ A} (1 : (Site l → ℝ) → ℝ≥0∞) V) hFm]
  calc _ ≤ ∫⁻ V, (ENNReal.ofReal (Real.sqrt D.card / lam) * ∫⁻ E in J,
          ENNReal.ofReal c * G E V) ∂noiseLaw l := by
        refine lintegral_mono_ae ?_
        filter_upwards [window_schur_mass hsg hlam hκ hD] with V hV
        rw [hV _ hFm X hX J hJ]
        exact mul_le_mul_right (setLIntegral_mono' hJ fun E hE => h V E hE) _
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp only [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := c))]
        rw [lintegral_lintegral_swap]
        exact (hG.comp measurable_swap).aemeasurable

/-- (5.12) [pt:marked-density] for a ball of any radius `ρ ≥ L`, any `s ≥ 1`, both signs, and
events of the energy and the whole configuration, integrated over a Borel set `J` of energies `E`,
with `τ = (sg E - B_λ) / h²`. The constant depends on `ε` only. -/
theorem marked_density_le {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 → 1 ≤ s → lam * Real.sqrt s ≤ 1 →
    ∀ J : Set ℝ, MeasurableSet J → ∀ (l : ℕ) [NeZero l] (x : Site l) (ρ : ℕ),
      scaleLen lam s ≤ ρ → 2 * (ρ + 4 * scaleLen lam s) + 2 ≤ l → ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∀ A A' : Set (ℝ × (Site l → ℝ)), MeasurableSet A → MeasurableSet A' →
      (∀ E ∈ J, ∀ (V : Site l → ℝ) (z : ℝ),
        (E, withMean (tball x (ρ + 4 * scaleLen lam s)) z V) ∈ A → ENNReal.ofReal a ≤
          volume {z' | |z' - z| ≤ 1 ∧
            (E, withMean (tball x (ρ + 4 * scaleLen lam s)) z' V) ∈ A'}) →
        ∫⁻ V, torusSum (invDisorder lam) J (fun e ψ => A.indicator
            (fun _ => ENNReal.ofReal (vecOn ψ (tball x ρ) ^ 2)) (e, V)) (fun y => sg * V y)
            ∂noiseLaw l ≤
          ENNReal.ofReal (C * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ *
              ((ρ : ℝ) / scaleLen lam s) ^ 3 * a⁻¹) *
            ∫⁻ E in J, ENNReal.ofReal
                (1 + |(sg * E - shiftedEdge lam) / (lam * Real.sqrt s) ^ 2|) *
              noiseLaw l {V | (E, V) ∈ A'} ^ (1 - ε) := by
  set k := ⌈2 / ε⌉₊
  have hk1 : 2 / ε ≤ k := Nat.le_ceil _
  have hk2 : (2 : ℝ) < k := lt_of_lt_of_le ((lt_div_iff₀ hε).2 (by linarith)) hk1
  clear_value k
  have hk0 : (0 : ℝ) < k := by linarith
  have hkε : (k : ℝ)⁻¹ ≤ ε := by
    have h1 := (div_le_iff₀ hε).1 hk1
    rw [inv_le_iff_one_le_mul₀ hk0]
    linarith
  have hki : (k : ℝ)⁻¹ < 1 / 2 := by
    rw [inv_lt_comm₀ hk0 (by norm_num)]
    linarith
  obtain ⟨C₀, hC₀, hg⟩ := marked_gauss_le (ε := 2 * (k : ℝ)⁻¹) (by positivity) (by linarith)
  obtain ⟨S, hS, hsh⟩ := marked_shells (ε := 2 * (k : ℝ)⁻¹) (by positivity)
  obtain ⟨C₂, hC₂, htr⟩ := schur_traceGrowth
  obtain ⟨M, hM1, hM⟩ := marked_average (k := k) (by exact_mod_cast (by linarith : (1 : ℝ) < k))
  have hM0 : 0 < M := by linarith
  refine ⟨22 * (C₀ * (S * C₂)) * M, by positivity, ?_⟩
  intro sg lam s hsg hl hl1 hs hh J hJ l _ x ρ hρ hρl a ha ha1 A A' hA hA' hAA
  have := marked_noise l
  have hN := marked_card_ge x (r := ρ + 4 * scaleLen lam s) (by omega)
  have hD : (tball x (ρ + 4 * scaleLen lam s)).Nonempty :=
    Finset.card_pos.1 (lt_of_lt_of_le (by positivity) hN)
  have hX : tball x ρ ⊆ tball x (ρ + 4 * scaleLen lam s) := fun y hy =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2.trans (by omega)⟩
  obtain ⟨hL1, hSc, hθ0, hθ1, hpre⟩ := marked_sizes hl hl1 hs hh hρ hN (marked_card_le x _)
  have hκ : 0 < ((lam * Real.sqrt s) ^ 2)⁻¹ :=
    inv_pos.2 (pow_pos (mul_pos hl (Real.sqrt_pos.2 (by linarith))) 2)
  have hr0 : 0 ≤ 1 - (k : ℝ)⁻¹ := by linarith
  have hgr : ∀ z p : ℝ, p ≤ 1 → a * gaussianPDFReal 0 1 (|z| + 1) ≤ p → gaussianPDFReal 0 1 z ≤
      C₀ * a⁻¹ * p ^ (1 - (k : ℝ)⁻¹) * Real.exp (-(2 * (k : ℝ)⁻¹ * z ^ 2 / 8)) := by
    intro z p h1 h2
    have := hg z p a ha ha1 h1 h2
    rwa [show 1 - 2 * (k : ℝ)⁻¹ / 2 = 1 - (k : ℝ)⁻¹ by ring] at this
  obtain ⟨hPm, hPE⟩ := marked_line_prob (tball x (ρ + 4 * scaleLen lam s)) hA'
  have hWm := marked_weight_measurable sg lam ((lam * Real.sqrt s) ^ 2)⁻¹
    (tball x (ρ + 4 * scaleLen lam s))
  refine (marked_schur hsg hl hκ hJ hD hX hA (C₀ * a⁻¹ * (S * C₂))
    (G := fun E V => ENNReal.ofReal (barWeight sg lam ((lam * Real.sqrt s) ^ 2)⁻¹ (sg * E)
      (tball x (ρ + 4 * scaleLen lam s)) V) * gaussianReal 0 1
        {z | withMean (tball x (ρ + 4 * scaleLen lam s)) z V ∈ {V | (E, V) ∈ A'}} ^
          (1 - (k : ℝ)⁻¹))
    (hWm.ennreal_ofReal.mul (hPm.pow_const (1 - (k : ℝ)⁻¹)))
    fun V E hE => ?_).trans ?_
  · intro hH
    have h3 := htr sg lam s _ (sg * E) hsg hSc l (withMean (tball x (ρ + 4 * scaleLen lam s)) 0 V)
      _ x (ρ + 4 * scaleLen lam s) (by omega) (by omega) subset_rfl
    rw [marked_weight_mean, Nat.add_sub_cancel] at h3
    have h4 : (Finset.univ.filter fun y : tball x (ρ + 4 * scaleLen lam s) =>
        torusDist (y : Site l) x ≤ ρ) =
          Finset.univ.filter fun y : tball x (ρ + 4 * scaleLen lam s) => (y : Site l) ∈ tball x ρ :=
      Finset.filter_congr fun y _ => by simp [tball]
    rw [h4] at h3
    refine (marked_line hH (tball x ρ) (A' := {V | (E, V) ∈ A'}) ha hC₀ (mul_nonneg hC₂.le
      (zero_le_one.trans (marked_weight_one _ _ _ _ _ V))) hr0 hθ0 hθ1 hgr hsh h3
      (measurable_prodMk_left hA') V (hAA E hE V)).trans (le_of_eq ?_)
    rw [← mul_assoc S, ← mul_assoc (C₀ * a⁻¹), ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hmean : ∀ E, ∫⁻ V, ENNReal.ofReal (barWeight sg lam ((lam * Real.sqrt s) ^ 2)⁻¹ (sg * E)
        (tball x (ρ + 4 * scaleLen lam s)) V) *
          gaussianReal 0 1 {z | withMean (tball x (ρ + 4 * scaleLen lam s)) z V ∈
            {V | (E, V) ∈ A'}} ^ (1 - (k : ℝ)⁻¹) ∂noiseLaw l ≤
      ENNReal.ofReal (M * ((ρ : ℝ) / scaleLen lam s) ^ 2) *
        (ENNReal.ofReal (1 + |(sg * E - shiftedEdge lam) / (lam * Real.sqrt s) ^ 2|) *
          noiseLaw l {V | (E, V) ∈ A'} ^ (1 - ε)) := by
    intro E
    refine (hM sg lam s _ E hsg hSc hL1 l x ρ hρ hρl _
      (hPm.comp (measurable_prodMk_left (x := E)))).trans ?_
    refine mul_le_mul_right (mul_le_mul_right ?_ _) _
    refine (ENNReal.rpow_le_rpow (hPE E).le hr0).trans ?_
    exact ENNReal.rpow_le_rpow_of_exponent_ge prob_le_one (by linarith)
  refine (mul_le_mul_right (mul_le_mul_right (lintegral_mono fun E => hmean E) _) _).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc _ ≤ 22 * (Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ * ((ρ : ℝ) / scaleLen lam s)) *
        (C₀ * a⁻¹ * (S * C₂)) * (M * ((ρ : ℝ) / scaleLen lam s) ^ 2) := by gcongr
    _ = _ := by ring

/-- (5.2) [pt:marked]: an event `A` of the configuration alone, and an event `A'` that contains all
translates of `A` by at most one unit along the normalized constant vector on the enlarged ball. -/
theorem marked_le {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s T : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 → 1 ≤ s → lam * Real.sqrt s ≤ 1 → 1 ≤ T →
    ∀ J : Set ℝ, MeasurableSet J →
      (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * (lam * Real.sqrt s) ^ 2) →
      ∀ (l : ℕ) [NeZero l] (x : Site l) (ρ : ℕ), scaleLen lam s ≤ ρ →
      2 * (ρ + 4 * scaleLen lam s) + 2 ≤ l → ∀ A A' : Set (Site l → ℝ), MeasurableSet A →
      MeasurableSet A' → (∀ V ∈ A, ∀ u : ℝ, |u| ≤ 1 → (fun y => V y +
        if y ∈ tball x (ρ + 4 * scaleLen lam s) then
          u / Real.sqrt (tball x (ρ + 4 * scaleLen lam s)).card else 0) ∈ A') →
        ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => A.indicator
            (fun _ => ENNReal.ofReal (vecOn ψ (tball x ρ) ^ 2)) V) (fun y => sg * V y)
            ∂noiseLaw l ≤
          ENNReal.ofReal (C * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ *
              ((ρ : ℝ) / scaleLen lam s) ^ 3 * T) * volume J * noiseLaw l A' ^ (1 - ε) := by
  obtain ⟨C, hC, h⟩ := marked_density_le hε hε'
  refine ⟨C * 2, by positivity, ?_⟩
  intro sg lam s T hsg hl hl1 hs hh hT J hJ hE l _ x ρ hρ hρl A A' hA hA' hAA
  set D := tball x (ρ + 4 * scaleLen lam s) with hD
  have hh0 : 0 < (lam * Real.sqrt s) ^ 2 := by
    have := Real.sqrt_pos.2 (by linarith : 0 < s)
    positivity
  have h1 := h sg lam s hsg hl hl1 hs hh J hJ l x ρ hρ hρl 1 one_pos le_rfl
    (Prod.snd ⁻¹' A) (Prod.snd ⁻¹' A') (measurable_snd hA) (measurable_snd hA')
    fun E _ V z hz => by
      have h2 : Metric.closedBall z 1 ⊆ {z' | |z' - z| ≤ 1 ∧
          (E, withMean D z' V) ∈ (Prod.snd ⁻¹' A' : Set (ℝ × (Site l → ℝ)))} := by
        intro z' hz'
        rw [Metric.mem_closedBall, Real.dist_eq] at hz'
        refine ⟨hz', ?_⟩
        have h3 := hAA _ hz _ hz'
        have h4 : withMean D z' V = fun y => withMean D z V y +
            if y ∈ D then (z' - z) / Real.sqrt D.card else 0 := by
          funext y
          by_cases hy : y ∈ D
          · simp only [withMean, hy, ite_true]
            ring
          · simp [withMean, hy]
        rw [Set.mem_preimage, h4]
        exact h3
      refine le_trans ?_ (measure_mono h2)
      rw [Real.volume_closedBall]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (le_of_eq ?_).trans (h1.trans ?_)
  · rfl
  · simp only [Set.mem_preimage, Set.ofPred_mem_eq]
    have h2 : ∫⁻ E in J, ENNReal.ofReal
        (1 + |(sg * E - shiftedEdge lam) / (lam * Real.sqrt s) ^ 2|) * noiseLaw l A' ^ (1 - ε) ≤
        ENNReal.ofReal (2 * T) * noiseLaw l A' ^ (1 - ε) * volume J := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hJ fun E hEJ => ?_
      gcongr
      have h3 := (div_le_iff₀ hh0).2 (hE E hEJ)
      rw [abs_div, abs_of_pos hh0]
      linarith
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm]
    congr 3
    ring

end AndersonEdge
