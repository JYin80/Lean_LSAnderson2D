module

public import AndersonEdge.Chart.Form
public import AndersonEdge.Incident.Minors
public import AndersonEdge.Removal.CentralShift
public import Anderson2D.Boundary.DeletedArc

/-!
# Angular defect, old shifts and map accuracy

The three transfers of §47.4 [sub:incident-4]: from the angular defects to the size of the response,
from large old shifts to small ones, and from the literal pins to the pin maps.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace AndersonEdge.Incident

open Chart Anderson2D.Transmission

/-! ### The angular defects -/

/-- `min(1, 1/x) ≤ 2/(1 + x)` for `x ≥ 0`. -/
private lemma defect_min_le {x : ℝ} (hx : 0 ≤ x) : min 1 (1 / x) ≤ 2 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_or_gt x 1 with h | h
  · have h1 : min 1 (1 / x) * (1 + x) ≤ 1 * (1 + x) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
    linarith
  · have h1 : min 1 (1 / x) * (1 + x) ≤ 1 / x * (1 + x) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    have h2 : 1 / x * (1 + x) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
    exact h1.trans h2

/-- The two continuous defects `|μ|` and `|i + ξ A G|⁻²` are at most `C/(1 + A |G|)`, for a piece
of strength `σ β`, a cutoff `A` and `Im G ≥ σ β |G|²`; the mean is that of the removal experiment
in units of `σ` (§47.4). -/
theorem defect_le {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ σ β A : ℝ, 0 < σ → 0 < β → 0 < A → σ * β ≤ c * A →
      ∀ G : ℂ, σ * β * ‖G‖ ^ 2 ≤ G.im →
        ‖closeMean (shiftLaw χ (A / σ) β.toNNReal) β
            (1 + 2 * Complex.I * ((σ * β : ℝ) : ℂ) * G)‖ ≤ C / (1 + A * ‖G‖) ∧
          1 + A * ‖G‖ ≤ C * ‖Complex.I + ξ * A * G‖ ^ 2 := by
  obtain ⟨c₀, C₀, hc₀, hC₀, harc⟩ := Anderson2D.Boundary.deleted_arc hχ
  refine ⟨c₀, max (2 * C₀) (max (3 / 2) (1 / (2 * ξ ^ 2))), hc₀,
    lt_max_of_lt_left (by positivity), fun σ β A hσ hβ hA hsmall G hG => ?_⟩
  have hx : 0 ≤ A * ‖G‖ := by positivity
  have him : 0 ≤ G.im := le_trans (by positivity) hG
  constructor
  · have hbA : β / (A / σ) ≤ c₀ := by
      rw [div_div_eq_mul_div, div_le_iff₀ hA]
      linarith
    have hnorm : ‖(σ : ℂ) * G‖ = σ * ‖G‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    have hG' : β * ‖(σ : ℂ) * G‖ ^ 2 ≤ ((σ : ℂ) * G).im := by
      rw [hnorm, Complex.im_ofReal_mul]
      calc β * (σ * ‖G‖) ^ 2 = σ * (σ * β * ‖G‖ ^ 2) := by ring
        _ ≤ σ * G.im := mul_le_mul_of_nonneg_left hG hσ.le
    have h := harc β (A / σ) hβ (div_pos hA hσ) hbA _ hG'
    have hw : 1 + 2 * Complex.I * (β : ℂ) * ((σ : ℂ) * G) =
        1 + 2 * Complex.I * ((σ * β : ℝ) : ℂ) * G := by
      push_cast
      ring
    have hAG : A / σ * ‖(σ : ℂ) * G‖ = A * ‖G‖ := by
      rw [hnorm]
      field_simp
    rw [hw, hAG] at h
    refine h.trans ?_
    calc C₀ * min 1 (1 / (A * ‖G‖)) ≤ C₀ * (2 / (1 + A * ‖G‖)) :=
          mul_le_mul_of_nonneg_left (defect_min_le hx) hC₀.le
      _ = 2 * C₀ / (1 + A * ‖G‖) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _
  · set C := max (2 * C₀) (max (3 / 2) (1 / (2 * ξ ^ 2))) with hC
    have hC1 : 3 / 2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    have hC2 : 1 / 2 ≤ C * ξ ^ 2 := by
      have : 1 / (2 * ξ ^ 2) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hsq : 1 + ξ ^ 2 * (A * ‖G‖) ^ 2 ≤ ‖Complex.I + ξ * A * G‖ ^ 2 := by
      rw [mul_pow A, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring_nf
      nlinarith [mul_nonneg (mul_nonneg hξ.le hA.le) him]
    have h2 : 1 / 2 * (A * ‖G‖) ^ 2 ≤ C * ξ ^ 2 * (A * ‖G‖) ^ 2 :=
      mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
    calc 1 + A * ‖G‖ ≤ C * (1 + ξ ^ 2 * (A * ‖G‖) ^ 2) := by
          nlinarith [sq_nonneg (A * ‖G‖ - 1)]
      _ ≤ C * ‖Complex.I + ξ * A * G‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)

/-! ### The dissipation of a passive matrix -/

/-- The dissipation of a passive matrix dominates the source and the absorption at the centre, on
every vector (§47). -/
private lemma defect_passive_form {V : Type*} [Fintype V] [DecidableEq V] {B : Matrix V V ℂ}
    {o : V} {k : V → ℂ} {a : ℝ} (h : IsPassive B o k a) (x : V → ℂ) :
    ‖star k ⬝ᵥ x‖ ^ 2 + a * ‖x o‖ ^ 2 ≤ -(star x ⬝ᵥ (B *ᵥ x)).im := by
  have hp := h.passive.dotProduct_mulVec_nonneg x
  have h1 : star x ⬝ᵥ (Bᴴ *ᵥ x) = star (star x ⬝ᵥ (B *ᵥ x)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, star_dotProduct]
  have h3 : star x ⬝ᵥ (vecMulVec k (star k) *ᵥ x) =
      (star k ⬝ᵥ x) * star (star k ⬝ᵥ x) := by
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul, star_dotProduct x k]
    simp [mul_comm]
  have h4 : star x ⬝ᵥ (Matrix.single o o (1 : ℂ) *ᵥ x) = star (x o) * x o := by
    rw [Matrix.single_mulVec, one_mul]
    exact dotProduct_single _ _ _
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_sub, h1, h3, h4] at hp
  generalize star x ⬝ᵥ (B *ᵥ x) = w at hp ⊢
  generalize star k ⬝ᵥ x = z at hp ⊢
  have e1 : (2 * Complex.I)⁻¹ • (star w - w) = ((-w.im : ℝ) : ℂ) := by
    have : star w - w = (2 * Complex.I) * ((-w.im : ℝ) : ℂ) := by
      have := Complex.sub_conj w
      rw [Complex.star_def, ← neg_sub, this]
      push_cast
      ring
    rw [this, smul_eq_mul, inv_mul_cancel_left₀ (by simp)]
  have e2 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have e3 : star (x o) * x o = ((‖x o‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [e1, e2, e3, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub] at hp
  have hre := (Complex.le_def.1 hp).1
  rw [Complex.ofReal_re, Complex.zero_re] at hre
  linarith

/-! ### Large old shifts -/

/-- The entries of the resolvent are measurable in the real shift at the centre. -/
private lemma defect_meas {V : Type*} [Fintype V] [DecidableEq V] (B : Matrix V V ℂ)
    (o v w : V) : Measurable fun y : ℝ => (B + Matrix.single o o (y : ℂ))⁻¹ v w := by
  have hc : Continuous fun y : ℝ => B + Matrix.single o o (y : ℂ) := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  have : (fun y : ℝ => (B + Matrix.single o o (y : ℂ))⁻¹ v w) = fun y : ℝ =>
      (B + Matrix.single o o (y : ℂ)).det⁻¹ * (B + Matrix.single o o (y : ℂ)).adjugate v w := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [this]
  exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem v w).measurable

/-- The weight `a |bᵀ G k|²` of a passive matrix is at most `1/4` at every real shift. -/
private lemma defect_weight_le {V : Type*} [Fintype V] [DecidableEq V] {B : Matrix V V ℂ}
    {o : V} {k : V → ℂ} {a : ℝ} (h : IsPassive B o k a) (y : ℝ) :
    a * ‖∑ v, (B + Matrix.single o o (y : ℂ))⁻¹ o v * k v‖ ^ 2 ≤ 1 / 4 := by
  have hM : pinned B (fun _ : Unit => o) 1 (fun _ => y) = B + Matrix.single o o (y : ℂ) := by
    ext i j
    simp only [pinned, Matrix.add_apply, Matrix.diagonal_apply, Matrix.single_apply, one_mul,
      Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
    by_cases hij : i = j
    · subst hij
      simp
    · have : ¬(o = i ∧ o = j) := fun hc => hij (hc.1.symm.trans hc.2)
      simp [hij, this]
  have ht := (pinT_le_one h (fun _ : Unit => o) 1 (fun _ => y)).1
  rw [pinT, pinG, hM, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg a), Complex.norm_ofNat, mul_one] at ht
  have h2 := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow, mul_pow, Real.sq_sqrt h.nonneg, one_pow] at h2
  linarith

/-- Either the matrix is invertible at every real shift, or the weight vanishes at every real
shift. -/
private lemma defect_dichotomy {V : Type*} [Fintype V] [DecidableEq V] {B : Matrix V V ℂ}
    {o : V} {k : V → ℂ} {a : ℝ} (h : IsPassive B o k a) :
    (∀ y : ℝ, IsUnit (B + Matrix.single o o (y : ℂ)).det) ∨
      ∀ y : ℝ, a * ‖∑ v, (B + Matrix.single o o (y : ℂ))⁻¹ o v * k v‖ ^ 2 = 0 := by
  rcases h.nonneg.eq_or_lt with ha | ha
  · exact Or.inr fun y => by rw [← ha, zero_mul]
  by_cases hall : ∀ y : ℝ, IsUnit (B + Matrix.single o o (y : ℂ)).det
  · exact Or.inl hall
  refine Or.inr ?_
  obtain ⟨y₀, hy₀⟩ := not_forall.1 hall
  rw [isUnit_iff_ne_zero, not_not] at hy₀
  obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hy₀
  rw [Matrix.add_mulVec, Matrix.single_mulVec] at hx0
  have hxo : x o = 0 := by
    have hp := defect_passive_form h x
    have hq : (star x ⬝ᵥ (B *ᵥ x)).im = 0 := by
      have hBx : B *ᵥ x = -(Pi.single o ((y₀ : ℂ) * x o) : V → ℂ) :=
        eq_neg_of_add_eq_zero_left hx0
      rw [hBx, dotProduct_neg, dotProduct_single, Pi.star_apply,
        mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.neg_im, Complex.ofReal_im, neg_zero]
    rw [hq, neg_zero] at hp
    have h1 : a * ‖x o‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖star k ⬝ᵥ x‖]
    have h2 : ‖x o‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 ha) (sq_nonneg _)
    simpa using h2
  intro y
  have hdet : (B + Matrix.single o o (y : ℂ)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨x, hx, ?_⟩
    rw [hxo, mul_zero] at hx0
    rw [Matrix.add_mulVec, Matrix.single_mulVec, hxo, mul_zero]
    exact hx0
  have hG : (B + Matrix.single o o (y : ℂ))⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet])
  simp [hG]

/-- The rank-one identity of §47.4: the change of the response to the source between two real
shifts at the centre. -/
private lemma defect_rank_one {V : Type*} [Fintype V] [DecidableEq V] (B : Matrix V V ℂ)
    (o : V) (k : V → ℂ) {y z : ℝ} (hy : IsUnit (B + Matrix.single o o (y : ℂ)).det)
    (hz : IsUnit (B + Matrix.single o o (z : ℂ)).det) :
    ∑ v, (B + Matrix.single o o (y : ℂ))⁻¹ o v * k v =
      (1 - ((y - z : ℝ) : ℂ) * (B + Matrix.single o o (y : ℂ))⁻¹ o o) *
        ∑ v, (B + Matrix.single o o (z : ℂ))⁻¹ o v * k v := by
  have e : Matrix.single o o ((y - z : ℝ) : ℂ) =
      (B + Matrix.single o o (y : ℂ)) - (B + Matrix.single o o (z : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> push_cast <;> ring
  have hid : (B + Matrix.single o o (y : ℂ))⁻¹ = (B + Matrix.single o o (z : ℂ))⁻¹ -
      (B + Matrix.single o o (y : ℂ))⁻¹ * Matrix.single o o ((y - z : ℝ) : ℂ) *
        (B + Matrix.single o o (z : ℂ))⁻¹ := by
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hy, Matrix.mul_assoc _ _
      (B + Matrix.single o o (z : ℂ))⁻¹, Matrix.mul_nonsing_inv _ hz, Matrix.one_mul,
      Matrix.mul_one, sub_sub_cancel]
  have hent : ∀ v, (B + Matrix.single o o (y : ℂ))⁻¹ o v =
      (1 - ((y - z : ℝ) : ℂ) * (B + Matrix.single o o (y : ℂ))⁻¹ o o) *
        (B + Matrix.single o o (z : ℂ))⁻¹ o v := by
    intro v
    conv_lhs => rw [hid]
    rw [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_single o
      (fun j _ hj => by rw [Matrix.mul_single_apply_of_ne (hbj := hj), zero_mul])
      (fun hc => absurd (Finset.mem_univ o) hc), Matrix.mul_single_apply_same]
    ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hent v, mul_assoc]

/-- Large old shifts on the small responses, §47.4 [sub:incident-4]. For a passive matrix with the
real shift `y` at the centre, a shift law of the class (47.2) [eq:P52] of scale `σ` and cutoff `A`,
and `12 σ ≤ δ`: the mass of `|t|²` on `|y| > δ`, `|G_oo| ≤ Q` is relatively small. -/
theorem old_shift_le : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (B : Matrix V V ℂ)
    (o : V) (k : V → ℂ) (a σ A R δ Q : ℝ) (ν : Measure ℝ), IsPassive B o k a → 0 < σ → 0 < A →
    12 * σ ≤ δ → 0 ≤ Q → IsCentralShift 3 A σ R ν →
    let G := fun y : ℝ => (B + Matrix.single o o (y : ℂ))⁻¹
    let T := fun y : ℝ => a * ‖∑ v, G y o v * k v‖ ^ 2
    ∫ y in {y | δ < |y| ∧ ‖G y o o‖ ≤ Q}, T y ∂ν ≤
      C * (σ / δ + σ * A * Q ^ 2 + δ ^ 2 * Q ^ 2 * (σ / δ)) * ∫ y, T y ∂ν := by
  refine ⟨12, by norm_num, ?_⟩
  intro V _ _ B o k a σ A R δ Q ν h hσ hA hδ hQ hν G T
  have := hν.prob
  have hδ0 : 0 < δ := by linarith
  have hT0 : ∀ y, 0 ≤ T y := fun y => mul_nonneg h.nonneg (sq_nonneg _)
  rcases defect_dichotomy h with hu | hzero
  swap
  · have hT : ∀ y, T y = 0 := hzero
    simp only [hT, integral_zero, mul_zero, le_refl]
  have hGm : ∀ v w, Measurable fun y => G y v w := fun v w => defect_meas B o v w
  have hTm : Measurable T :=
    ((Finset.measurable_sum _ fun v _ => (hGm o v).mul_const _).norm.pow_const 2).const_mul a
  have hTi : Integrable T ν := Integrable.of_bound hTm.aestronglyMeasurable (1 / 4)
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hT0 y)]
      exact defect_weight_le h y)
  have htail : ν.real {y | δ < |y|} ≤ 3 * (σ / δ) :=
    (hν.tail δ hδ0).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hσδ : σ / δ ≤ 1 / 12 := by
    rw [div_le_iff₀ hδ0]
    linarith
  have hE : MeasurableSet {y : ℝ | δ < |y|} := measurableSet_lt measurable_const measurable_norm
  have hmass : 3 / 4 ≤ ν.real {y | δ < |y|}ᶜ := by
    rw [probReal_compl_eq_one_sub hE]
    linarith
  have hpt : ∀ y, ‖G y o o‖ ≤ Q →
      T y ≤ 4 * (1 + Q ^ 2 * y ^ 2 + Q ^ 2 * δ ^ 2) * ∫ z, T z ∂ν := by
    intro y hg
    have hcmp : ∀ z ∈ {y : ℝ | δ < |y|}ᶜ,
        T y ≤ 3 * (1 + Q ^ 2 * y ^ 2 + Q ^ 2 * δ ^ 2) * T z := by
      intro z hz
      have hz' : |z| ≤ δ := not_lt.1 hz
      have hn : ‖1 - ((y - z : ℝ) : ℂ) * G y o o‖ ≤ 1 + (|y| + δ) * Q := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        exact (abs_sub _ _).trans (by linarith)
      have hsq : ‖1 - ((y - z : ℝ) : ℂ) * G y o o‖ ^ 2 ≤
          3 * (1 + Q ^ 2 * y ^ 2 + Q ^ 2 * δ ^ 2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
        rw [← sq_abs y]
        nlinarith [sq_nonneg (1 - |y| * Q), sq_nonneg (1 - δ * Q), sq_nonneg (|y| * Q - δ * Q)]
      have hTy : T y = ‖1 - ((y - z : ℝ) : ℂ) * G y o o‖ ^ 2 * T z := by
        have hid : ∑ v, G y o v * k v =
            (1 - ((y - z : ℝ) : ℂ) * G y o o) * ∑ v, G z o v * k v :=
          defect_rank_one B o k (hu y) (hu z)
        change a * ‖∑ v, G y o v * k v‖ ^ 2 = _ * (a * ‖∑ v, G z o v * k v‖ ^ 2)
        rw [hid, norm_mul]
        ring
      exact hTy.le.trans (mul_le_mul_of_nonneg_right hsq (hT0 z))
    have h1 : ν.real {y | δ < |y|}ᶜ * T y ≤
        3 * (1 + Q ^ 2 * y ^ 2 + Q ^ 2 * δ ^ 2) * ∫ z in {y | δ < |y|}ᶜ, T z ∂ν := by
      have := setIntegral_mono_on (integrable_const (T y)).integrableOn
        (hTi.const_mul _).integrableOn hE.compl hcmp
      rwa [setIntegral_const, smul_eq_mul, integral_const_mul] at this
    have h2 : ∫ z in {y | δ < |y|}ᶜ, T z ∂ν ≤ ∫ z, T z ∂ν :=
      setIntegral_le_integral hTi (ae_of_all _ hT0)
    have h3 : 3 / 4 * T y ≤ ν.real {y | δ < |y|}ᶜ * T y :=
      mul_le_mul_of_nonneg_right hmass (hT0 y)
    have h4 := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ 3 * (1 + Q ^ 2 * y ^ 2 + Q ^ 2 * δ ^ 2) by positivity)
    linarith
  have hy2 : Integrable (fun y : ℝ => y ^ 2) ν :=
    Integrable.of_bound (by fun_prop) (R ^ 2) (hν.support.mono fun y hy => by
      rw [Real.norm_of_nonneg (sq_nonneg y), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
  have hI : 0 ≤ ∫ y, T y ∂ν := integral_nonneg hT0
  generalize hIdef : ∫ y, T y ∂ν = I at hI hpt ⊢
  have hF : Integrable (fun y : ℝ => 4 * (1 + Q ^ 2 * y ^ 2 + Q ^ 2 * δ ^ 2) * I) ν :=
    ((((integrable_const (1 : ℝ)).add (hy2.const_mul (Q ^ 2))).add
      (integrable_const (Q ^ 2 * δ ^ 2))).const_mul 4).mul_const I
  have hS : MeasurableSet {y : ℝ | δ < |y| ∧ ‖G y o o‖ ≤ Q} :=
    hE.inter (measurableSet_le (hGm o o).norm measurable_const)
  calc ∫ y in {y | δ < |y| ∧ ‖G y o o‖ ≤ Q}, T y ∂ν
      ≤ ∫ y in {y | δ < |y| ∧ ‖G y o o‖ ≤ Q},
          4 * (1 + Q ^ 2 * y ^ 2 + Q ^ 2 * δ ^ 2) * I ∂ν :=
        setIntegral_mono_on hTi.integrableOn hF.integrableOn hS fun y hy => hpt y hy.2
    _ ≤ ∫ y in {y | δ < |y|}, 4 * (1 + Q ^ 2 * y ^ 2 + Q ^ 2 * δ ^ 2) * I ∂ν :=
        setIntegral_mono_set hF.integrableOn
          (ae_of_all _ fun y => mul_nonneg (by positivity) hI)
          (ae_of_all _ fun y hy => hy.1)
    _ = 4 * I * ((1 + Q ^ 2 * δ ^ 2) * ν.real {y | δ < |y|} +
          Q ^ 2 * ∫ y in {y | δ < |y|}, y ^ 2 ∂ν) := by
        have : (fun y : ℝ => 4 * (1 + Q ^ 2 * y ^ 2 + Q ^ 2 * δ ^ 2) * I) =
            fun y => 4 * I * (1 + Q ^ 2 * δ ^ 2) + 4 * I * Q ^ 2 * y ^ 2 := by
          funext y
          ring
        rw [this, integral_add (integrable_const _) (hy2.const_mul _).integrableOn,
          setIntegral_const, integral_const_mul, smul_eq_mul]
        ring
    _ ≤ 4 * I * ((1 + Q ^ 2 * δ ^ 2) * (3 * (σ / δ)) + Q ^ 2 * (3 * σ * A)) := by
        have h2 : ∫ y in {y | δ < |y|}, y ^ 2 ∂ν ≤ 3 * σ * A :=
          (setIntegral_le_integral hy2 (ae_of_all _ fun y => sq_nonneg y)).trans hν.second
        gcongr
    _ = 12 * (σ / δ + σ * A * Q ^ 2 + δ ^ 2 * Q ^ 2 * (σ / δ)) * I := by ring

/-! ### Map accuracy -/

/-- The Euclidean norm `vlen` is the norm of `EuclideanSpace`. -/
private lemma defect_vlen_eq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vlen v = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- The Cauchy–Schwarz inequality for the bilinear sum. -/
private lemma defect_sum_mul_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ i, u i * v i‖ ≤ vlen u * vlen v := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A vector supported on `S` has the same norm as its restriction to `S`. -/
private lemma defect_vlen_restrict {V : Type*} [Fintype V] (S : Finset V) {y : V → ℂ}
    (hy : ∀ i ∉ S, y i = 0) : vlen (fun i : S => y i) = vlen y := by
  unfold vlen
  congr 1
  rw [Finset.sum_coe_sort S fun i => ‖y i‖ ^ 2]
  exact Finset.sum_subset S.subset_univ fun i _ hi => by simp [hy i hi]

/-- The bilinear sum against a vector supported on `S` is a sum over `S`. -/
private lemma defect_sum_restrict {V : Type*} [Fintype V] (S : Finset V) (x : V → ℂ) {y : V → ℂ}
    (hy : ∀ i ∉ S, y i = 0) : ∑ i, x i * y i = ∑ i : S, x i * y i := by
  rw [Finset.sum_coe_sort S fun i => x i * y i]
  exact (Finset.sum_subset S.subset_univ fun i _ hi => by simp [hy i hi]).symm

/-- The norm bound of the block of `G` on `S`, on vectors supported on `S`. -/
private lemma defect_block_le {V : Type*} [Fintype V] (S : Finset V) {G : Matrix V V ℂ} {L : ℝ}
    (hS : OpLe (G.submatrix (Subtype.val : S → V) (Subtype.val : S → V)) L) {y : V → ℂ}
    (hy : ∀ i ∉ S, y i = 0) :
    vlen (fun i : S => (G *ᵥ y) i) ≤ L * vlen (fun i : S => y i) := by
  have : G.submatrix (Subtype.val : S → V) (Subtype.val : S → V) *ᵥ (fun i : S => y i) =
      fun i : S => (G *ᵥ y) i := by
    funext i
    exact (defect_sum_restrict S (fun j => G i j) hy).symm
  rw [← this]
  exact hS _

/-- A matrix supported on `S` takes values supported on `S`. -/
private lemma defect_supp {V : Type*} [Fintype V] (S : Finset V) {D : Matrix V V ℂ}
    (hD : ∀ i j, (i ∉ S ∨ j ∉ S) → D i j = 0) (x : V → ℂ) : ∀ i ∉ S, (D *ᵥ x) i = 0 :=
  fun i hi => Finset.sum_eq_zero fun j _ => by
    change D i j * x j = 0
    rw [hD i j (Or.inl hi), zero_mul]

/-- A small matrix supported on `S` is small on the restrictions to `S`. -/
private lemma defect_small_le {V : Type*} [Fintype V] (S : Finset V) {D : Matrix V V ℂ} {ε : ℝ}
    (hD : ∀ i j, (i ∉ S ∨ j ∉ S) → D i j = 0) (hDε : OpLe D ε) (x : V → ℂ) :
    vlen (fun i : S => (D *ᵥ x) i) ≤ ε * vlen (fun i : S => x i) := by
  have hsupp : ∀ i ∉ S, (S : Set V).indicator x i = 0 := fun i hi =>
    Set.indicator_of_notMem (by simpa using hi) _
  have hDx : D *ᵥ x = D *ᵥ (S : Set V).indicator x := by
    funext i
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hj)]
    · change D i j * x j = D i j * _
      rw [hD i j (Or.inr hj), zero_mul, zero_mul]
  have hres : (fun i : S => (S : Set V).indicator x i) = fun i : S => x i := by
    funext i
    exact Set.indicator_of_mem (Finset.mem_coe.2 i.property) _
  rw [defect_vlen_restrict S (defect_supp S hD x), hDx, ← hres,
    defect_vlen_restrict S hsupp]
  exact hDε _

/-- A solution of `(B + D) h = f` with `L ε < 1/2`: the resolvent identity and the bounds on `S`. -/
private lemma defect_solve {V : Type*} [Fintype V] [DecidableEq V] {B D : Matrix V V ℂ}
    (S : Finset V) (hD : ∀ i j, (i ∉ S ∨ j ∉ S) → D i j = 0) {L ε : ℝ} (hL : 0 ≤ L)
    (hS : OpLe (B⁻¹.submatrix (Subtype.val : S → V) (Subtype.val : S → V)) L) (hDε : OpLe D ε)
    (hu : IsUnit B.det) (hsmall : L * ε < 1 / 2) {h f : V → ℂ} (hh : (B + D) *ᵥ h = f) :
    h = B⁻¹ *ᵥ f - B⁻¹ *ᵥ (D *ᵥ h) ∧
      vlen (fun i : S => h i) ≤ 2 * vlen (fun i : S => (B⁻¹ *ᵥ f) i) ∧
      vlen (fun i : S => (D *ᵥ h) i) ≤ ε * vlen (fun i : S => h i) := by
  have h1 : h = B⁻¹ *ᵥ f - B⁻¹ *ᵥ (D *ᵥ h) := by
    rw [← hh, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul B hu, Matrix.one_mulVec, add_sub_cancel_right]
  have h2 := defect_small_le S hD hDε h
  refine ⟨h1, ?_, h2⟩
  have h3 := defect_block_le S hS (defect_supp S hD h)
  have h4 : vlen (fun i : S => h i) ≤ vlen (fun i : S => (B⁻¹ *ᵥ f) i) +
      vlen (fun i : S => (B⁻¹ *ᵥ (D *ᵥ h)) i) := by
    have e : (fun i : S => h i) = (fun i : S => (B⁻¹ *ᵥ f) i) -
        fun i : S => (B⁻¹ *ᵥ (D *ᵥ h)) i := funext fun i => congrFun h1 i
    rw [e, defect_vlen_eq, defect_vlen_eq, defect_vlen_eq, WithLp.toLp_sub]
    exact norm_sub_le _ _
  have h0 : 0 ≤ vlen (fun i : S => h i) := Real.sqrt_nonneg _
  have h5 := mul_le_mul_of_nonneg_left h2 hL
  have h6 := mul_le_mul_of_nonneg_right hsmall.le h0
  linarith

/-- The passive identity `G k k^* G^* ⪯ Im G` on `S`: the response on `S` to the source has norm
at most `L^(1/2)`. -/
private lemma defect_source_le {V : Type*} [Fintype V] [DecidableEq V] {B : Matrix V V ℂ}
    {o : V} {k : V → ℂ} {a : ℝ} (h : IsPassive B o k a) (S : Finset V) {L : ℝ} (hL : 0 ≤ L)
    (hS : OpLe (B⁻¹.submatrix (Subtype.val : S → V) (Subtype.val : S → V)) L)
    (hu : IsUnit B.det) : vlen (fun i : S => (B⁻¹ *ᵥ k) i) ≤ Real.sqrt L := by
  have hGB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hu
  generalize B⁻¹ = G at hS hGB ⊢
  set g : V → ℂ := (S : Set V).indicator (G *ᵥ k) with hg
  have hsupp : ∀ i ∉ S, g i = 0 := fun i hi =>
    Set.indicator_of_notMem (by simpa using hi) _
  have hgS : (fun i : S => g i) = fun i : S => (G *ᵥ k) i := by
    funext i
    exact Set.indicator_of_mem (Finset.mem_coe.2 i.property) _
  set X : ℝ := vlen (fun i : S => (G *ᵥ k) i) with hX
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hp := defect_passive_form h (Gᴴ *ᵥ g)
  have h1 : star k ⬝ᵥ (Gᴴ *ᵥ g) = ((X ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    change ∑ i, star ((G *ᵥ k) i) * g i = _
    rw [defect_sum_restrict S _ hsupp, hX, vlen, Real.sq_sqrt (by positivity),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [congrFun hgS i, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have h2 : star (Gᴴ *ᵥ g) ⬝ᵥ (B *ᵥ (Gᴴ *ᵥ g)) = star (star g ⬝ᵥ (G *ᵥ g)) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec _ G B, hGB, Matrix.one_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, star_dotProduct]
  have h3 : ‖star g ⬝ᵥ (G *ᵥ g)‖ ≤ X * (L * X) := by
    have e : star g ⬝ᵥ (G *ᵥ g) = ∑ i : S, star (g i) * (G *ᵥ g) i := by
      change ∑ i, star (g i) * (G *ᵥ g) i = _
      simp only [mul_comm (star (g _))]
      exact defect_sum_restrict S (G *ᵥ g) (y := fun i => star (g i))
        fun i hi => by simp [hsupp i hi]
    have hstar : vlen (fun i : S => star (g i)) = X := by
      rw [hX, ← hgS]
      simp only [vlen, norm_star]
    have hb := defect_block_le S hS hsupp
    rw [hgS, ← hX] at hb
    rw [e]
    refine (defect_sum_mul_le _ _).trans ?_
    rw [hstar]
    exact mul_le_mul_of_nonneg_left hb hX0
  rw [h1, h2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg X), Complex.star_def,
    Complex.conj_im, neg_neg] at hp
  have h4 : (X ^ 2) ^ 2 ≤ L * X ^ 2 := by
    have h5 := (Complex.im_le_norm (star g ⬝ᵥ (G *ᵥ g))).trans h3
    have h6 : 0 ≤ a * ‖(Gᴴ *ᵥ g) o‖ ^ 2 := mul_nonneg h.nonneg (sq_nonneg _)
    linarith
  refine Real.le_sqrt_of_sq_le ?_
  rcases (sq_nonneg X).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hL
  · rw [sq (X ^ 2)] at h4
    exact le_of_mul_le_mul_right h4 h0

/-- The change of the diagonal entry and of the transmission when a matrix supported on `S` with
small norm is added to a passive matrix, §47.4 [sub:incident-4]. The inverse on `S` has norm at most
`L` and `L ε < 1/2`. -/
theorem perturb_response {V : Type*} [Fintype V] [DecidableEq V] {B D : Matrix V V ℂ} {o : V}
    {k : V → ℂ} {a : ℝ} (h : IsPassive B o k a) (S : Finset V) (ho : o ∈ S)
    (hD : ∀ i j, (i ∉ S ∨ j ∉ S) → D i j = 0) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hS : OpLe (B⁻¹.submatrix (Subtype.val : S → V) (Subtype.val : S → V)) L) (hDε : OpLe D ε)
    (hu : IsUnit B.det) (hsmall : L * ε < 1 / 2) :
    IsUnit (B + D).det ∧ ‖(B + D)⁻¹ o o - B⁻¹ o o‖ ≤ 2 * L ^ 2 * ε ∧
      2 * Real.sqrt a * ‖∑ v, ((B + D)⁻¹ o v - B⁻¹ o v) * k v‖ ≤
        4 * Real.sqrt a * L ^ (3 / 2 : ℝ) * ε := by
  have hu' : IsUnit (B + D).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨h1, h2, -⟩ := defect_solve S hD hL hS hDε hu hsmall hv0
    have hz : vlen (fun i : S => (B⁻¹ *ᵥ (0 : V → ℂ)) i) = 0 := by
      simp [vlen]
    rw [hz, mul_zero, defect_vlen_eq, norm_le_zero_iff, WithLp.toLp_eq_zero] at h2
    have hDv : D *ᵥ v = 0 := by
      funext i
      refine Finset.sum_eq_zero fun j _ => ?_
      change D i j * v j = 0
      by_cases hj : j ∈ S
      · have : v j = 0 := congrFun h2 ⟨j, hj⟩
        rw [this, mul_zero]
      · rw [hD i j (Or.inr hj), zero_mul]
    apply hv
    rw [h1, hDv]
    simp
  have hsym : ∀ j, B⁻¹ o j = B⁻¹ j o := by
    have : (B⁻¹)ᵀ = B⁻¹ := by rw [Matrix.transpose_nonsing_inv, h.symm]
    exact fun j => congrFun (congrFun this j) o
  have hsingle : ∀ i ∉ S, (Pi.single o 1 : V → ℂ) i = 0 := fun i hi =>
    Pi.single_eq_of_ne (fun hc => by
      subst hc
      exact hi ho) _
  have hone : vlen (fun i : S => (Pi.single o 1 : V → ℂ) i) = 1 := by
    rw [defect_vlen_restrict S hsingle, vlen, Finset.sum_eq_single o
      (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun hc => absurd (Finset.mem_univ o) hc)]
    simp
  have hcol : vlen (fun i : S => (B⁻¹ *ᵥ Pi.single o 1) i) ≤ L := by
    have := defect_block_le S hS hsingle
    rwa [hone, mul_one] at this
  have hrow : vlen (fun i : S => B⁻¹ o i) ≤ L := by
    have e : (fun i : S => B⁻¹ o i) = fun i : S => (B⁻¹ *ᵥ Pi.single o 1) i := by
      funext i
      rw [Matrix.mulVec_single_one, hsym]
      rfl
    rw [e]
    exact hcol
  have hmain : ∀ (f : V → ℂ) (M : ℝ), vlen (fun i : S => (B⁻¹ *ᵥ f) i) ≤ M →
      ‖((B + D)⁻¹ *ᵥ f) o - (B⁻¹ *ᵥ f) o‖ ≤ 2 * L * ε * M := by
    intro f M hM
    have hh : (B + D) *ᵥ ((B + D)⁻¹ *ᵥ f) = f := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu', Matrix.one_mulVec]
    obtain ⟨h1, h2, h3⟩ := defect_solve S hD hL hS hDε hu hsmall hh
    generalize (B + D)⁻¹ *ᵥ f = y at h1 h2 h3 ⊢
    have h4 : y o - (B⁻¹ *ᵥ f) o = -((B⁻¹ *ᵥ (D *ᵥ y)) o) := by
      conv_lhs => rw [congrFun h1 o]
      rw [Pi.sub_apply]
      ring
    have h5 : (B⁻¹ *ᵥ (D *ᵥ y)) o = ∑ i : S, B⁻¹ o i * (D *ᵥ y) i :=
      defect_sum_restrict S (fun i => B⁻¹ o i) (defect_supp S hD y)
    rw [h4, norm_neg, h5]
    refine (defect_sum_mul_le _ _).trans ?_
    have h6 : vlen (fun i : S => (D *ᵥ y) i) ≤ ε * (2 * M) :=
      h3.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hε)
    calc _ ≤ L * (ε * (2 * M)) :=
          mul_le_mul hrow h6 (Real.sqrt_nonneg _) hL
      _ = 2 * L * ε * M := by ring
  refine ⟨hu', ?_, ?_⟩
  · have := hmain (Pi.single o 1) L hcol
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
    calc _ ≤ 2 * L * ε * L := this
      _ = 2 * L ^ 2 * ε := by ring
  · have h1 := hmain k (Real.sqrt L) (defect_source_le h S hL hS hu)
    have h2 : ∑ v, ((B + D)⁻¹ o v - B⁻¹ o v) * k v = ((B + D)⁻¹ *ᵥ k) o - (B⁻¹ *ᵥ k) o := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rfl
    have h3 : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add_of_nonneg hL zero_le_one (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [h2, h3]
    calc _ ≤ 2 * Real.sqrt a * (2 * L * ε * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * Real.sqrt a * (L * Real.sqrt L) * ε := by ring

end AndersonEdge.Incident
