module

public import AndersonEdge.Rare.Distance
public import AndersonEdge.Rare.Root
public import AndersonEdge.Window.Schur

/-!
# The lower bound of the density

(5.4) [pt:lower] on tori, with thresholds in the place of sequences.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-! ### The trial data at a near level -/

/-- The trial data of §5.3 [ext:4.3] at the level `τ₀` are trial data at every level `τ` within `δ`
of `τ₀`, with `δ` added to the residual. -/
private theorem lower_trial {h τ₀ τ B B' res I δ : ℝ} {r : ℕ} {f : Plane → ℂ} {U : Plane → ℝ}
    (hf : TrialData h τ₀ r B res I f U) (hB : B ≤ B') (hres : 0 < res) (hδ : 0 < δ)
    (hτ : |τ - τ₀| ≤ δ) : TrialData h τ r B' (res + δ) I f U := by
  refine ⟨hf.unit, hf.supp, hf.supp_pot, hf.kin_le.trans hB,
    fun y => ⟨(hf.pot y).1, (hf.pot y).2.trans hB⟩, ?_, hf.cost⟩
  set a : Plane → ℂ := fun y => (((h ^ 2)⁻¹ : ℝ) : ℂ) * (4 * f y -
    (f (y + (1, 0)) + f (y - (1, 0)) + f (y + (0, 1)) + f (y - (0, 1)))) +
      ((τ₀ - U y : ℝ) : ℂ) * f y with ha
  have h0 : ∀ y ∉ cbox (r + 1), a y = 0 := by
    intro y hy
    have hz : ∀ z : Plane, planeDist z y ≤ 1 → f z = 0 := by
      intro z hz
      by_contra h
      have h1 := hf.supp z h
      refine hy ?_
      simp only [cbox, square, Finset.mem_product, Finset.mem_Ico]
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at h1 hz
      push_cast
      omega
    simp only [ha]
    rw [hz y (by simp [planeDist]), hz (y + (1, 0)) (by simp [planeDist]),
      hz (y - (1, 0)) (by simp [planeDist]), hz (y + (0, 1)) (by simp [planeDist]),
      hz (y - (0, 1)) (by simp [planeDist])]
    simp
  have sa : Summable fun y => ‖a y‖ ^ 2 :=
    summable_of_ne_finset_zero (s := cbox (r + 1)) fun y hy => by simp [h0 y hy]
  have sf : Summable fun y => ‖f y‖ ^ 2 := by
    by_contra hn
    have h1 := hf.unit.2
    rw [tsum_eq_zero_of_not_summable hn] at h1
    exact zero_ne_one h1
  have hpt : ∀ y, ‖(((h ^ 2)⁻¹ : ℝ) : ℂ) * (4 * f y -
      (f (y + (1, 0)) + f (y - (1, 0)) + f (y + (0, 1)) + f (y - (0, 1)))) +
        ((τ - U y : ℝ) : ℂ) * f y‖ ^ 2 ≤
      (1 + δ / res) * ‖a y‖ ^ 2 + (1 + res / δ) * δ ^ 2 * ‖f y‖ ^ 2 := by
    intro y
    have e : (((h ^ 2)⁻¹ : ℝ) : ℂ) * (4 * f y -
        (f (y + (1, 0)) + f (y - (1, 0)) + f (y + (0, 1)) + f (y - (0, 1)))) +
          ((τ - U y : ℝ) : ℂ) * f y = a y + ((τ - τ₀ : ℝ) : ℂ) * f y := by
      simp only [ha]
      push_cast
      ring
    have h1 : ‖((τ - τ₀ : ℝ) : ℂ) * f y‖ ≤ δ * ‖f y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
    rw [e]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add_right h1 _)) 2).trans ?_
    have h2 : (1 + δ / res) * ‖a y‖ ^ 2 + (1 + res / δ) * δ ^ 2 * ‖f y‖ ^ 2 -
        (‖a y‖ + δ * ‖f y‖) ^ 2 = δ / res * (‖a y‖ - res * ‖f y‖) ^ 2 := by
      field_simp
      ring
    have h3 : 0 ≤ δ / res * (‖a y‖ - res * ‖f y‖) ^ 2 := by positivity
    linarith
  have hs := (sa.mul_left (1 + δ / res)).add (sf.mul_left ((1 + res / δ) * δ ^ 2))
  refine ((hs.of_nonneg_of_le (fun _ => sq_nonneg _) hpt).tsum_le_tsum hpt hs).trans ?_
  rw [(sa.mul_left _).tsum_add (sf.mul_left _), tsum_mul_left, tsum_mul_left, hf.unit.2]
  have h4 : ∑' y, ‖a y‖ ^ 2 ≤ res ^ 2 := hf.residual
  refine (add_le_add_left (mul_le_mul_of_nonneg_left h4 (by positivity)) _).trans_eq ?_
  field_simp
  ring

/-! ### The translation -/

section Torus

variable {l : ℕ} [NeZero l]

/-- The ball of radius `R` about `x` in the coordinates of the square of radius `R`. -/
private theorem lower_chart (x : Site l) {R : ℕ} (hR : 2 * R + 1 ≤ l) :
    ∃ q : Site l → Plane, Function.Injective q ∧ (∀ z ∈ tball x R, q z ∈ cbox R) ∧
      ∀ p ∈ cbox R, ((x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l)) : Site l) ∈ tball x R ∧
        q (x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l)) = p := by
  have hc : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := by
    intro a b
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have hbox : ∀ p : Plane, p ∈ cbox R ↔ p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R := by
    intro p
    simp only [cbox, square, Finset.mem_product, Finset.mem_Ico]
    push_cast
    omega
  have hball : ∀ z : Site l, z ∈ tball x R ↔
      (z.1 - x.1).valMinAbs.natAbs ≤ R ∧ (z.2 - x.2).valMinAbs.natAbs ≤ R := by
    intro z
    simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and, torusDist, max_le_iff, hc]
  have hback : ∀ k : ℤ, k.natAbs ≤ R → ((k : ZMod l)).valMinAbs = k := fun k hk =>
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
  refine ⟨fun z => ((z.1 - x.1).valMinAbs, (z.2 - x.2).valMinAbs), fun z w h => ?_,
    fun z hz => (hbox _).2 ((hball z).1 hz), fun p hp => ?_⟩
  · simp only [Prod.mk.injEq, ZMod.valMinAbs_inj, sub_left_inj] at h
    exact Prod.ext h.1 h.2
  · have hp' := (hbox p).1 hp
    have h1 := hback _ hp'.1
    have h2 := hback _ hp'.2
    refine ⟨(hball _).2 ?_, ?_⟩
    · simp only [add_sub_cancel_left, h1, h2]
      exact hp'
    · simp only [add_sub_cancel_left, h1, h2]

/-- An embedded ball has at least one and at most `(2R+1)²` sites. -/
private theorem lower_card (x : Site l) {R : ℕ} (hR : 2 * R + 1 ≤ l) :
    0 < (tball x R).card ∧ (tball x R).card ≤ (2 * R + 1) ^ 2 := by
  obtain ⟨q, hq, h1, h2⟩ := lower_chart x hR
  have hb : (cbox R).card = (2 * R + 1) ^ 2 := by
    have h : (-(R : ℤ) + ((2 * R + 1 : ℕ) : ℤ) - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    rw [cbox, square, Finset.card_product, Int.card_Ico, sq]
    simp only [h]
  refine ⟨Finset.card_pos.2 ⟨_, (h2 0 ?_).1⟩, ?_⟩
  · simp only [cbox, square, Finset.mem_product, Finset.mem_Ico, Prod.fst_zero, Prod.snd_zero]
    push_cast
    omega
  · rw [← hb]
    exact Finset.card_le_card_of_injOn q h1 hq.injOn

/-- The residual field does not change when a constant is added on the set. -/
private theorem lower_mean_const {D : Finset (Site l)} {f g : Site l → ℝ} {c : ℝ}
    (hD : ∀ y ∈ D, f y = g y + c) (hD' : ∀ y ∉ D, f y = g y) :
    withMean D 0 f = withMean D 0 g := by
  funext y
  by_cases hy : y ∈ D
  · have h0 : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨y, hy⟩).ne'
    simp only [withMean, hy, ite_true, centreOn]
    rw [Finset.sum_congr rfl hD, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hD y hy,
      add_div, mul_div_cancel_left₀ _ h0]
    ring
  · simp only [withMean, hy, ite_false, hD' y hy]

/-- The translation of §5.3 [ext:4.3]: for the potential `w U` on the ball of radius `R` about `x`,
`b` is the part without mean and `g` is the component along the normalized constant. The squares add
up exactly. The residual field translated by `b`, with the component `g`, is the sum of the residual
field of the difference and of `w U`. -/
private theorem lower_translate (x : Site l) {R : ℕ} (hR : 2 * R + 1 ≤ l) {U : Plane → ℝ}
    (hU : ∀ y, 0 ≤ U y) (hs : Summable fun y => U y ^ 2) {w : ℝ} (hw : 0 ≤ w) :
    ∃ (b : Site l → ℝ) (g : ℝ), 0 ≤ g ∧ (∑ y, b y ^ 2) + g ^ 2 ≤ w ^ 2 * ∑' y, U y ^ 2 ∧
      ∀ V, ∀ p ∈ cbox R, torusPull x (withMean (tball x R) g V) p =
        torusPull x (withMean (tball x R) 0 fun y => V y - b y) p + w * U p := by
  obtain ⟨q, hq, -, h2⟩ := lower_chart x hR
  have hcard := (lower_card x hR).1
  set D := tball x R with hD
  have hn : 0 < (D.card : ℝ) := by exact_mod_cast hcard
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (∑ y ∈ D, w * U (q y)) / D.card := ⟨_, rfl⟩
  have hm' : ∑ y ∈ D, w * U (q y) = D.card * m := by
    rw [hm, mul_div_cancel₀ _ hn.ne']
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg hw (hU _)) hn.le
  have hsum0 : ∑ y ∈ D, (if y ∈ D then w * U (q y) - m else 0) = 0 := by
    rw [Finset.sum_congr rfl fun y hy => ite_eq_left hy, Finset.sum_sub_distrib, hm',
      Finset.sum_const, nsmul_eq_mul, sub_self]
  refine ⟨fun y => if y ∈ D then w * U (q y) - m else 0, Real.sqrt D.card * m,
    mul_nonneg (Real.sqrt_nonneg _) hm0, ?_, fun V p hp => ?_⟩
  · have h3 : ∑ y, (if y ∈ D then w * U (q y) - m else 0) ^ 2 =
        (∑ y ∈ D, (w * U (q y)) ^ 2) - D.card * m ^ 2 := by
      simp only [ite_pow, zero_pow two_ne_zero, Finset.sum_ite_mem, Finset.univ_inter]
      have h4 : ∀ y ∈ D, (w * U (q y) - m) ^ 2 =
          (w * U (q y)) ^ 2 - 2 * m * (w * U (q y)) + m ^ 2 := fun y _ => by ring
      rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hm', Finset.sum_const, nsmul_eq_mul]
      ring
    have h5 : ∑ y ∈ D, U (q y) ^ 2 ≤ ∑' y, U y ^ 2 := by
      rw [← Finset.sum_image (f := fun p => U p ^ 2) hq.injOn]
      exact hs.sum_le_tsum _ fun _ _ => sq_nonneg _
    rw [h3, mul_pow, Real.sq_sqrt hn.le, sub_add_cancel]
    simp only [mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h5 (sq_nonneg w)
  · obtain ⟨h3, h4⟩ := h2 p hp
    have h6 : Real.sqrt D.card * m / Real.sqrt D.card = m :=
      mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hn).ne'
    simp only [torusPull, withMean, h3, ite_true, centreOn, h4, h6]
    rw [Finset.sum_sub_distrib, hsum0]
    ring

/-- The event of §5.3 [ext:4.3]: the residual field, translated by `b`, admits the gauge of (3.2)
[gauge:close]. It is measurable, it does not depend on the mean of the field on the ball, and its
probability is at least the Gaussian cost of the translation. -/
private theorem lower_event {lam s ζ β : ℝ} (hs : 1 ≤ s) (x : Site l) {R : ℕ}
    (H : ∀ b : Site l → ℝ, ∑ y, b y ^ 2 ≤ β →
      1 / 2 ≤ noiseLaw l {V | FormClose lam (lam * Real.sqrt s) ζ (cbox R)
        (torusPull x (withMean (tball x R) 0 V)) ∧ |∑ y, b y * V y| ≤ s ^ (1 / 4 : ℝ)})
    {b : Site l → ℝ} (hb : ∑ y, b y ^ 2 ≤ β * s) :
    MeasurableSet {V : Site l → ℝ | FormClose lam (lam * Real.sqrt s) ζ (cbox R)
        (torusPull x (withMean (tball x R) 0 fun y => V y - b y))} ∧
      (∀ z V, withMean (tball x R) z V ∈ {V : Site l → ℝ | FormClose lam (lam * Real.sqrt s) ζ
        (cbox R) (torusPull x (withMean (tball x R) 0 fun y => V y - b y))} ↔
          V ∈ {V : Site l → ℝ | FormClose lam (lam * Real.sqrt s) ζ
            (cbox R) (torusPull x (withMean (tball x R) 0 fun y => V y - b y))}) ∧
      ENNReal.ofReal
          (Real.exp (-(∑ y, b y ^ 2) / 2 - Real.sqrt s * s ^ (1 / 4 : ℝ)) * (1 / 2)) ≤
        noiseLaw l {V : Site l → ℝ | FormClose lam (lam * Real.sqrt s) ζ (cbox R)
          (torusPull x (withMean (tball x R) 0 fun y => V y - b y))} := by
  have hs0 : 0 < s := by linarith
  have hq0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hG₀ : MeasurableSet {V : Site l → ℝ | FormClose lam (lam * Real.sqrt s) ζ (cbox R)
      (torusPull x (withMean (tball x R) 0 V))} := by
    have hcont : Continuous fun V : Site l → ℝ => torusPull x (withMean (tball x R) 0 V) := by
      refine continuous_pi fun p => ?_
      simp only [torusPull, withMean, centreOn]
      split_ifs <;> fun_prop
    exact ((formClose_isClosed (cbox R)).preimage hcont).measurableSet
  refine ⟨hG₀.preimage (by fun_prop : Measurable fun (V : Site l → ℝ) y => V y - b y),
    fun z V => ?_, ?_⟩
  · have h1 : withMean (tball x R) 0 (fun y => withMean (tball x R) z V y - b y) =
        withMean (tball x R) 0 fun y => V y - b y :=
      lower_mean_const (c := z / Real.sqrt (tball x R).card -
          (∑ y ∈ tball x R, V y) / (tball x R).card)
        (fun y hy => by simp only [withMean, hy, ite_true, centreOn]; ring)
        fun y hy => by simp only [withMean, hy, ite_false]
    simp only [Set.mem_ofPred_eq, h1]
  · refine le_trans ?_ (noise_translate_ge b hG₀ (Real.sqrt s * s ^ (1 / 4 : ℝ)))
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    have h1 := H (fun y => b y / Real.sqrt s) (by
      simp only [div_pow, Real.sq_sqrt hs0.le]
      rwa [← Finset.sum_div, div_le_iff₀ hs0])
    refine (le_of_eq ?_).trans (h1.trans (measure_mono fun V hV => ⟨hV.1, ?_⟩))
    · rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    · have h2 : ∑ y, b y * V y = Real.sqrt s * ∑ y, b y / Real.sqrt s * V y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp
      have h3 : |∑ y, b y / Real.sqrt s * V y| ≤ s ^ (1 / 4 : ℝ) := hV.2
      rw [Set.mem_ofPred_eq, h2, abs_mul, abs_of_pos hq0]
      exact mul_le_mul_of_nonneg_left h3 hq0.le

/-! ### The root in the coordinates of the window -/

/-- A common shift on the set shifts the Schur complement. -/
private theorem lower_schur_shift (K : Matrix (Site l) (Site l) ℂ) (D : Finset (Site l)) (t : ℝ) :
    schurOn (K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0) D =
      algebraMap ℝ (Matrix D D ℂ) t + schurOn K D := by
  have hne : ∀ (x : D) (y : (Dᶜ : Finset (Site l))), (x : Site l) ≠ y := fun x y h =>
    Finset.mem_compl.1 y.property (h ▸ x.property)
  have h1 : compress (K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0) D =
      algebraMap ℝ (Matrix D D ℂ) t + compress K D := by
    ext x y
    by_cases h : x = y
    · subst h
      simp [compress, Matrix.algebraMap_matrix_apply, add_comm]
    · simp [compress, Matrix.algebraMap_matrix_apply, h, Subtype.coe_injective.ne h]
  have h2 : (K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0).submatrix
      (fun x : D => (x : Site l)) (fun y : (Dᶜ : Finset (Site l)) => (y : Site l)) =
        K.submatrix (fun x : D => (x : Site l)) fun y : (Dᶜ : Finset (Site l)) => (y : Site l) := by
    ext x y
    simp [Matrix.diagonal_apply_ne _ (hne x y)]
  have h3 : (K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0).submatrix
      (fun x : (Dᶜ : Finset (Site l)) => (x : Site l)) (fun y : D => (y : Site l)) =
        K.submatrix (fun x : (Dᶜ : Finset (Site l)) => (x : Site l)) fun y : D => (y : Site l) := by
    ext x y
    simp [Matrix.diagonal_apply_ne _ (hne y x).symm]
  have h4 : compress (K + Matrix.diagonal fun x => if x ∈ D then (t : ℂ) else 0) Dᶜ =
      compress K Dᶜ := by
    ext x y
    by_cases h : x = y
    · subst h
      simp [compress, Finset.mem_compl.1 x.property]
    · simp [compress, Subtype.coe_injective.ne h]
  rw [schurOn, h1, h2, h3, h4, schurOn, add_sub_assoc]

/-- For the constant profile an eigenvalue of the Schur complement at the field with the component
`g` along the constant gives the eigenvalue of (5.1) [pt:schur] shifted by `κ λ g / √|D|`. -/
private theorem lower_window_root (sg lam κ E : ℝ) (D : Finset (Site l)) (g : ℝ) (V : Site l → ℝ)
    (i : D) : ∃ j, windowRoot sg lam κ E D (fun _ => 1) V j =
      (schurOn_isHermitian (torusK_isHermitian sg lam κ (sg * E) (withMean D g V)) D).eigenvalues i
        + κ * lam / Real.sqrt D.card * g := by
  have h1 := (schurOn_isHermitian (torusK_isHermitian sg lam κ (sg * E) (withMean D g V))
    D).eigenvalues_mem_spectrum_real i
  set μ := (schurOn_isHermitian (torusK_isHermitian sg lam κ (sg * E) (withMean D g V))
    D).eigenvalues i
  have h2 : schurW (torusK sg lam κ (sg * E) (withProf D (fun _ => 1) 0 V)) D (fun _ => 1) =
      schurOn (torusK sg lam κ (sg * E) (withMean D 0 V)) D := by
    ext x y
    simp [schurW, withProf_one]
  rw [torusK_withMean, lower_schur_shift, ← sub_add_cancel μ (-(κ * lam / Real.sqrt D.card * g)),
    spectrum.add_mem_add_iff, ← h2, (schurW_isHermitian (torusK_isHermitian sg lam κ (sg * E)
      (withProf D (fun _ => 1) 0 V)) D fun _ => 1).spectrum_real_eq_range_eigenvalues] at h1
  obtain ⟨j, hj⟩ := h1
  exact ⟨j, hj.trans (sub_neg_eq_add _ _)⟩

/-! ### The density -/

/-- The end of the proof of (5.4) [pt:lower]: an event of the residual field on which the Schur
complement has a root at distance at most `r` gives a lower bound of the density. The states count
with their mass on `D`, and the mean of this mass is the density at every site. -/
private theorem lower_density {sg lam κ : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (hκ : 0 < κ)
    (hl : 0 < l) {D : Finset (Site l)} (hD : D.Nonempty) {J : Set ℝ} (hJ : MeasurableSet J)
    {G : Set (Site l → ℝ)} (hG : MeasurableSet G) (hG' : ∀ z V, withMean D z V ∈ G ↔ V ∈ G) {r : ℝ}
    (h : ∀ E ∈ J, ∀ V ∈ G,
      ∃ i, |windowRoot sg lam κ E D (fun _ => 1) V i| ≤ κ * lam / Real.sqrt D.card * r) :
    ENNReal.ofReal (Real.sqrt D.card / lam) *
        (ProbabilityTheory.gaussianPDF 0 1 r * noiseLaw l G * volume J) ≤
      D.card * (Space.torus l hl).total (invDisorder lam) J fun _ => 1 := by
  classical
  have hM : 0 < invDisorder lam := by
    unfold invDisorder
    positivity
  have hN : profNorm D (fun _ => 1) = Real.sqrt D.card := by simp [profNorm]
  have key := window_root_ge hsg hlam hκ hD (a := fun _ => 1) (fun _ _ => one_pos) hJ
    (G := fun _ V => G.indicator 1 V) ((measurable_one.indicator hG).comp measurable_snd)
    (fun E z V => by
      rw [withProf_one]
      simp only [Set.indicator_apply, hG' z V, Pi.one_apply])
    (r := fun _ => r) measurable_const fun E hE => ae_of_all _ fun V hV => by
      rw [hN]
      exact h E hE V (Set.mem_of_indicator_ne_zero hV)
  rw [hN, lintegral_const, Measure.restrict_apply_univ, lintegral_indicator_one hG] at key
  refine key.trans ?_
  have hsgm := noiseLaw_sign (l := l) hsg
  set F : Site l → (Site l → ℝ) → ENNReal := fun x =>
    torusSum (invDisorder lam) J fun _ ψ => ‖ψ x‖ₑ ^ 2 * 1 with hF
  have hFm : ∀ x, AEMeasurable (F x) (noiseLaw l) := fun x =>
    aemeasurable_torusSum hM hJ (by fun_prop) fun e ψ c hc => by
      simp [eNorm_eq_nnNorm, show ‖c‖₊ = 1 from NNReal.eq hc]
  have hsite : ∀ x, ∫⁻ V, F x (fun y => sg * V y) ∂noiseLaw l =
      (Space.torus l hl).total (invDisorder lam) J fun _ => 1 := by
    intro x
    have h1 : ∫⁻ ω, F x ω ∂noiseLaw l = ∫⁻ V, F x (fun y => sg * V y) ∂noiseLaw l := by
      conv_lhs => rw [← hsgm.map_eq]
      exact lintegral_map' (by rw [hsgm.map_eq]; exact hFm x) hsgm.measurable.aemeasurable
    rw [← h1, hF]
    exact lintegral_torusSum_site hM hJ measurable_const (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) x
  have hpt : ∀ V : Site l → ℝ, torusSum (invDisorder lam) J
      (fun _ ψ => G.indicator 1 V * ENNReal.ofReal (profMass (fun _ => 1) D ψ))
        (fun y => sg * V y) ≤ ∑ x ∈ D, F x fun y => sg * V y := by
    intro V
    simp only [hF, torusSum]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
    have h2 : G.indicator (1 : (Site l → ℝ) → ENNReal) V ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le) V
    have h3 : ENNReal.ofReal (profMass (fun _ => 1) D ψ) = ∑ x ∈ D, ‖ψ x‖ₑ ^ 2 * 1 := by
      rw [profMass, ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [one_mul, mul_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine (mul_le_mul_left h2 _).trans ?_
    rw [one_mul, h3]
    refine Finset.sum_le_sum fun x _ => ?_
    exact le_iSup₂ (f := fun (ψ : Site l → ℂ)
      (_ : e ∈ J ∧ TorusState (invDisorder lam) (fun y => sg * V y) e ψ) => ‖ψ x‖ₑ ^ 2 * 1) ψ hψ
  have hFs : ∀ x ∈ D, AEMeasurable (fun V : Site l → ℝ => F x fun y => sg * V y) (noiseLaw l) :=
    fun x _ => (hFm x).comp_quasiMeasurePreserving hsgm.quasiMeasurePreserving
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_finsetSum' _ hFs,
    Finset.sum_congr rfl fun x _ => hsite x, Finset.sum_const, nsmul_eq_mul]

end Torus

/-! ### The exponent -/

/-- The prefactor and the exponent of (5.4) [pt:lower]. The square is completed exactly: the part
`P` of the translation without mean and the component `g` along the constant together cost at most
`2s(I + η)`, and the error `Λ√s` of the root enters to first order. -/
private theorem lower_rate {I ε η a Λ A n lam s P g : ℝ} (hη : η ≤ ε / 8) (hη1 : η ≤ 1)
    (hε : 0 < ε) (ha : 0 ≤ a) (ha2 : a ^ 2 = 2 * (I + 1)) (hΛ : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (hΛε : 8 * (a + 1) * Λ ≤ ε) (hA : 1 ≤ A) (hn : 0 < n) (hlam : 0 < lam) (hs : 1 ≤ s)
    (hnA : lam * Real.sqrt s * n ≤ 17 * A) (hs1 : (8 / ε) ^ 4 ≤ s)
    (hs2 : 8 / ε * Real.log (86 * A) ≤ s) (hP : 0 ≤ P) (hPg : P + g ^ 2 ≤ 2 * s * (I + η)) :
    n ^ 2 * Real.exp (-((I + ε) * s)) ≤ n / lam *
      (ProbabilityTheory.gaussianPDFReal 0 1 (g + Λ * Real.sqrt s) *
        (Real.exp (-P / 2 - Real.sqrt s * s ^ (1 / 4 : ℝ)) * (1 / 2))) := by
  have hs0 : 0 < s := by linarith
  have hq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  have hq1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hs
  -- the linear term of the event
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos hs0 _
  have hu4 : u ^ 4 = s := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  have hu2 : Real.sqrt s = u ^ 2 := by
    rw [← hu4, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hu8 : 8 ≤ ε * u := by
    rw [← hu4] at hs1
    have h1 := le_of_pow_le_pow_left₀ (by norm_num) hu0.le hs1
    rw [div_le_iff₀ hε] at h1
    linarith
  have hlin : Real.sqrt s * u ≤ ε * s / 8 := by
    rw [hu2, ← hu4]
    have := mul_le_mul_of_nonneg_right hu8 (pow_pos hu0 3).le
    nlinarith
  -- the component along the constant
  have hg : g ≤ a * Real.sqrt s := by
    refine le_of_sq_le_sq ?_ (mul_nonneg ha (Real.sqrt_nonneg _))
    rw [mul_pow, ha2, hq]
    nlinarith
  have hexp : P / 2 + (g + Λ * Real.sqrt s) ^ 2 / 2 + Real.sqrt s * u ≤
      (I + ε) * s - ε * s / 8 := by
    have h1 : g * (Λ * Real.sqrt s) ≤ a * Λ * s := by
      have := mul_le_mul_of_nonneg_right hg (mul_nonneg hΛ (Real.sqrt_nonneg s))
      calc g * (Λ * Real.sqrt s) ≤ a * Real.sqrt s * (Λ * Real.sqrt s) := this
        _ = a * Λ * Real.sqrt s ^ 2 := by ring
        _ = a * Λ * s := by rw [hq]
    have h2 : (Λ * Real.sqrt s) ^ 2 ≤ Λ * s := by
      rw [mul_pow, hq]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hs0.le
    have h3 := mul_le_mul_of_nonneg_right hΛε hs0.le
    have h4 := mul_le_mul_of_nonneg_right hη hs0.le
    have h5 := mul_nonneg hΛ hs0.le
    nlinarith
  -- the prefactor
  have hpre : 86 * A ≤ Real.exp (ε * s / 8) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hs2
    linarith
  have hpi : Real.sqrt (2 * Real.pi) ≤ 252 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_d2]
  have hpi0 : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hnl : n * lam ≤ 17 * A := by
    refine le_trans ?_ hnA
    nlinarith [mul_pos hn hlam]
  have e1 : ProbabilityTheory.gaussianPDFReal 0 1 (g + Λ * Real.sqrt s) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((g + Λ * Real.sqrt s) ^ 2 / 2)) := by
    simp [ProbabilityTheory.gaussianPDFReal, neg_div]
  rw [e1, ← hu]
  have h6 : n * lam * (2 * Real.sqrt (2 * Real.pi)) * Real.exp (-((I + ε) * s)) ≤
      Real.exp (-((g + Λ * Real.sqrt s) ^ 2 / 2)) * Real.exp (-P / 2 - Real.sqrt s * u) := by
    have h7 : n * lam * (2 * Real.sqrt (2 * Real.pi)) ≤ Real.exp (ε * s / 8) := by
      refine le_trans ?_ hpre
      calc n * lam * (2 * Real.sqrt (2 * Real.pi)) ≤ 17 * A * (2 * (252 / 100)) :=
            mul_le_mul hnl (by linarith) (by positivity) (by positivity)
        _ ≤ 86 * A := by linarith
    refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have h8 := mul_le_mul_of_nonneg_left h6
    (show 0 ≤ n / lam * ((Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2)) by positivity)
  refine (le_of_eq ?_).trans (h8.trans_eq (by ring))
  field_simp

/-- The accuracies `k` and `η` of the proof of (5.4) [pt:lower], chosen after the constant `C` of
(5.5) [pt:res]. -/
private theorem lower_constants {ε C a : ℝ} (hε : 0 < ε) (hC : 0 < C) (ha : 0 ≤ a) :
    ∃ k η : ℝ, 0 < k ∧ 51 * C * k ≤ 1 ∧ 8 * (a + 1) * (51 * C * k) ≤ ε ∧
      0 < η ∧ η ≤ ε / 8 ∧ η ≤ k ∧ η ≤ 1 / 2 := by
  obtain ⟨k, hk0, hk1, hk2⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 1 / (51 * C) ∧
      k ≤ ε / (8 * (a + 1) * (51 * C)) :=
    ⟨min (1 / (51 * C)) (ε / (8 * (a + 1) * (51 * C))), by positivity, min_le_left _ _,
      min_le_right _ _⟩
  rw [le_div_iff₀ (by positivity)] at hk1 hk2
  exact ⟨k, min (ε / 8) (min k (1 / 2)), hk0, by linarith, by linarith, by positivity,
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- The square of radius `R = (A + 3) L` of §5.3 [ext:4.3], with `L = ⌈1/h⌉`: it contains the
support of the trial vector with a margin, it is embedded in the torus, and `h (2R + 1) ≤ 17 A`. -/
private theorem lower_geometry {lam s : ℝ} {A l : ℕ} (hh : 0 < lam * Real.sqrt s)
    (hh1 : lam * Real.sqrt s ≤ 1) (hA : 1 ≤ A) (hl : 4 * (A : ℝ) + 14 ≤ l * (lam * Real.sqrt s)) :
    ∃ R : ℕ, scaleLen lam s ≤ R ∧ (R : ℝ) ≤ (A + 3) * scaleLen lam s ∧ 2 * R + 2 ≤ l ∧
      A * scaleLen lam s + scaleLen lam s + 2 ≤ R ∧
        lam * Real.sqrt s * (2 * R + 1) ≤ 17 * A := by
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = lam * Real.sqrt s := ⟨_, rfl⟩
  have hL1 : 1 ≤ scaleLen lam s := Nat.one_le_ceil_iff.2 (by positivity)
  have hL2 : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [← hhdef] at hh hh1 hl hL2 ⊢
  generalize scaleLen lam s = L at hL1 hL2 ⊢
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hLh : L * h ≤ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hL2.le hh.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hh.ne'] at h3
    linarith
  have hRh : (A + 3) * L * h ≤ 2 * (A + 3) := by
    have h4 := mul_le_mul_of_nonneg_left hLh (show (0 : ℝ) ≤ A + 3 by linarith)
    linarith
  refine ⟨(A + 3) * L, Nat.le_mul_of_pos_left _ (by omega), by push_cast; exact le_rfl, ?_, ?_, ?_⟩
  · have h1 : (2 * ((A + 3) * L) + 2) * h ≤ l * h := by linarith
    exact_mod_cast le_of_mul_le_mul_right h1 hh
  · rw [add_mul]
    omega
  · push_cast
    linarith

/-- The division by the number `n²` of sites at the end of the proof of (5.4) [pt:lower]. -/
private theorem lower_assemble {c : ℕ} {n lam e r q : ℝ} {P v N : ENNReal} (hn2 : n ^ 2 = c)
    (hn : 0 < n) (hq : 0 ≤ q)
    (hrate : n ^ 2 * e ≤ n / lam * (ProbabilityTheory.gaussianPDFReal 0 1 r * q))
    (hP : ENNReal.ofReal q ≤ P)
    (hN : ENNReal.ofReal (n / lam) * (ProbabilityTheory.gaussianPDF 0 1 r * P * v) ≤ c * N) :
    ENNReal.ofReal e * v ≤ N := by
  have hc : (c : ENNReal) = ENNReal.ofReal (n ^ 2) := by rw [hn2, ENNReal.ofReal_natCast]
  have hc0 : (c : ENNReal) ≠ 0 := by
    rw [hc]
    exact (ENNReal.ofReal_pos.2 (pow_pos hn 2)).ne'
  refine (ENNReal.mul_le_mul_iff_right hc0 (ENNReal.natCast_ne_top _)).1 (le_trans ?_ hN)
  rw [hc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg n)]
  refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal hrate).trans ?_) _
  rw [ENNReal.ofReal_mul' (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) hq),
    ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  exact mul_le_mul_right (mul_le_mul_right hP _) _

/-- (5.4) [pt:lower]. The factor `h²` of the paper is contained in the length of the physical window
`J`. -/
theorem packet_lower {h₀ τ₀ ε : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hε : 0 < ε) :
    ∃ δ s₀ S : ℝ, 0 < δ ∧ ∀ (sg lam s : ℝ) (J : Set ℝ) (l : ℕ) (hl : 0 < l),
      WindowAt h₀ τ₀ δ s₀ S sg lam s J l →
        ENNReal.ofReal (Real.exp (-((meshRate h₀ τ₀ + ε) * s))) * volume J ≤
          (Space.torus l hl).total (invDisorder lam) J fun _ => 1 := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = meshRate h₀ τ₀ := ⟨_, rfl⟩
  have hI0 : 0 < I := by
    rw [hI]
    linarith [(meshRate_bounds hh₀ hτ₀).1]
  obtain ⟨B, hB, htrial⟩ := trial_exists hh₀ hh₀' hτ₀
  rw [← hI] at htrial ⊢
  -- the constants, in the order `C`, `k`, `η`, `A`, `ζ`, `δ`
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = max B (τ₀ + 1) := ⟨_, rfl⟩
  have hBB : B ≤ B₁ := hB₁ ▸ le_max_left _ _
  have hBτ : τ₀ + 1 ≤ B₁ := hB₁ ▸ le_max_right _ _
  obtain ⟨C, hC, hroot⟩ := root_near (hB.trans hBB)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt (2 * (I + 1)) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 2 * (I + 1) := by
    rw [ha]
    exact Real.sq_sqrt (by linarith)
  obtain ⟨k, η, hk0, hk1, hk2, hη0, hηε, hηk, hη2⟩ := lower_constants hε hC ha0
  obtain ⟨A, hA, δA, hδA, htrial⟩ := htrial η hη0
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hA0 : (0 : ℝ) < A := by linarith
  obtain ⟨ζ, hζ0, hζk, hζ4⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ k / A ∧ ζ ≤ 1 / 4 :=
    ⟨min (k / A) (1 / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, hδ0, hδδ, hδk, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δA ∧ δ ≤ k / A ∧ δ ≤ 1 / 2 :=
    ⟨min δA (min (k / A) (1 / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨sb, -, hbase⟩ := base_event_prob hζ0 (B := max (A + 3) (2 * I + 1))
    ((by linarith : (1 : ℝ) ≤ A + 3).trans (le_max_left _ _))
  refine ⟨δ, max sb (max ((8 / ε) ^ 4) (8 / ε * Real.log (86 * A))), 4 * A + 14, hδ0, ?_⟩
  intro sg lam s J l hl hw
  have : NeZero l := ⟨hl.ne'⟩
  have hs1 := hw.one_le
  have hs0 : 0 < s := by linarith
  have hlam := hw.lam_pos
  have hss := hw.s_ge
  simp only [max_le_iff] at hss
  obtain ⟨hsb, hs4, hsl⟩ := hss
  have hq1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hs1
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = lam * Real.sqrt s := ⟨_, rfl⟩
  have hh : 0 < h := by rw [hhdef]; positivity
  have hh1 : h ≤ 1 := hhdef ▸ hw.h_le
  have hhsq : h ^ 2 = lam ^ 2 * s := by rw [hhdef, mul_pow, Real.sq_sqrt hs0.le]
  have hlam1 : lam ≤ 1 := (le_mul_of_one_le_right hlam.le hq1).trans hw.h_le
  obtain ⟨R, hLR, hRL, hRl, hrR, hRA⟩ := lower_geometry (hhdef ▸ hh) hw.h_le hA hw.side
  rw [← hhdef] at hRA
  have hrR' : A * formLen h + scaleLen lam s + 2 ≤ R := by
    rw [hhdef]
    exact hrR
  obtain ⟨x⟩ : Nonempty (Site l) := ⟨0⟩
  obtain ⟨hc0, hc1⟩ := lower_card x (R := R) (by omega)
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Real.sqrt (tball x R).card := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn]
    exact Real.sqrt_pos.2 (by exact_mod_cast hc0)
  have hn2 : n ^ 2 = (tball x R).card := by
    rw [hn]
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hnR : n ≤ 2 * R + 1 := by
    rw [hn, Real.sqrt_le_left (by positivity)]
    exact_mod_cast hc1
  have hnA : h * n ≤ 17 * A := (mul_le_mul_of_nonneg_left hnR hh.le).trans hRA
  -- the trial data at the level `τ₀`
  obtain ⟨f, U, hf⟩ := htrial h τ₀ hh hh1 (hhdef ▸ hw.h_near.trans hδδ) (by simpa using hδA.le)
  have hUs : Summable fun y => U y ^ 2 :=
    summable_of_ne_finset_zero (s := cbox (2 * (A * formLen h))) fun y hy => by
      have h0 : U y = 0 := by
        by_contra h0
        have h1 := hf.supp_pot y h0
        refine hy ?_
        simp only [cbox, square, Finset.mem_product, Finset.mem_Ico]
        simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at h1
        push_cast
        omega
      rw [h0, zero_pow two_ne_zero]
  -- the translation
  obtain ⟨b, g, hg0, hbg, htrans⟩ := lower_translate x (R := R) (by omega) (fun y => (hf.pot y).1)
    hUs (w := lam * s) (by positivity)
  have hPg : (∑ y, b y ^ 2) + g ^ 2 ≤ 2 * s * (I + η) := by
    refine hbg.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hf.cost hs0.le
    rw [hhsq] at h1
    linarith
  have hP0 : 0 ≤ ∑ y, b y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the event
  set D := tball x R with hD
  obtain ⟨G, hG⟩ : ∃ G : Set (Site l → ℝ), G = {V | FormClose lam (lam * Real.sqrt s) ζ (cbox R)
      (torusPull x (withMean D 0 fun y => V y - b y))} := ⟨_, rfl⟩
  have hRB : (R : ℝ) ≤ max ((A : ℝ) + 3) (2 * I + 1) * scaleLen lam s :=
    hRL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have hbs : ∑ y, b y ^ 2 ≤ max ((A : ℝ) + 3) (2 * I + 1) * s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hs0.le)
    nlinarith [sq_nonneg g]
  obtain ⟨hGm, hGi, hprob⟩ := lower_event hs1 x
    (hbase lam s hlam hsb hw.h_le l x R hLR hRB (by omega)) hbs
  rw [← hG] at hGm hprob
  -- the error of the root
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 17 * C * A * (η / A + δ + ζ) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hΛk : Λ ≤ 51 * C * k := by
    have h1 : A * (η / A + δ + ζ) ≤ 3 * k := by
      rw [le_div_iff₀ hA0] at hζk hδk
      rw [mul_add, mul_add, mul_div_cancel₀ _ hA0.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 17 * C by positivity)
    rw [hΛ]
    linarith
  -- the density
  have hdens := lower_density (l := l) (sg := sg) (κ := (h ^ 2)⁻¹) hw.sign hlam (by positivity) hl
    (Finset.card_pos.1 hc0) hw.meas hGm (fun z V => by
      rw [hG]
      exact hGi z V)
    (r := g + Λ * Real.sqrt s) (fun E hE V hV => by
      obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (sg * E - shiftedEdge lam) / h ^ 2 := ⟨_, rfl⟩
      have hh2 : 0 < h ^ 2 := by positivity
      have hEτ : shiftedEdge lam + h ^ 2 * τ = sg * E := by
        rw [hτ, mul_div_cancel₀ _ hh2.ne']
        ring
      have hττ : |τ - τ₀| ≤ δ := by
        have h1 := hw.energy E hE
        rw [← hhsq, ← hEτ, show shiftedEdge lam + h ^ 2 * τ - (shiftedEdge lam + τ₀ * h ^ 2) =
          (τ - τ₀) * h ^ 2 by ring, abs_mul, abs_of_pos hh2] at h1
        exact le_of_mul_le_mul_right h1 hh2
      have hτB : |τ| ≤ B₁ := by
        have h1 := abs_le.1 hττ
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hres0 : 0 < η / A := by positivity
      have hres1 : η / A + δ ≤ 1 := by
        have h1 : η / A ≤ η := div_le_self hη0.le hA'
        linarith
      rw [hG] at hV
      have h1 := hroot sg lam s hw.sign hlam hlam1 hs1 hw.h_le l x R hRl τ (η / A + δ) (I + η) ζ
        (A * formLen h) f U hτB (hhdef ▸ lower_trial hf hBB hres0 hδ0 hττ) (by positivity) hres1
        hζ0 hζ4 hrR' _ (withMean D g V) hV fun p hp => htrans V p hp
      rw [← hhdef, hEτ] at h1
      obtain ⟨i, hi⟩ := h1
      obtain ⟨j, hj⟩ := lower_window_root sg lam (h ^ 2)⁻¹ E D g V i
      refine ⟨j, ?_⟩
      rw [hj, ← hn]
      have h2 : 0 ≤ (h ^ 2)⁻¹ * lam / n * g := by positivity
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg h2, mul_add, add_comm]
      refine add_le_add_right (hi.trans ?_) _
      have h3 : (h ^ 2)⁻¹ * lam / n * (Λ * Real.sqrt s) =
          C * (η / A + δ + ζ) * (17 * A / (h * n)) := by
        rw [hΛ, show (h ^ 2)⁻¹ * lam / n * (17 * C * A * (η / A + δ + ζ) * Real.sqrt s) =
          (h ^ 2)⁻¹ * (lam * Real.sqrt s) / n * (17 * C * A * (η / A + δ + ζ)) by ring, ← hhdef]
        field_simp
      rw [h3]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).2 hnA))
  rw [← hn] at hdens
  have hrate := lower_rate hηε (by linarith) hε ha0 ha2 hΛ0 (hΛk.trans hk1)
    ((mul_le_mul_of_nonneg_left hΛk (by positivity)).trans hk2) hA' hn0 hlam hs1 (hhdef ▸ hnA)
    hs4 hsl hP0 hPg
  exact lower_assemble hn2 hn0 (by positivity) hrate hprob hdens

end AndersonEdge
