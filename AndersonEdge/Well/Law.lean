module

public import AndersonEdge.Well.Frame
public import AndersonEdge.Well.Site
public import AndersonEdge.Well.Slice

/-!
# The law of the well

The claim of §60: a law of the core and of the labels with bounded density, carried by all mask
tests, by the form bounds and by a witness of (45.2) [eq:P42] at size `k`.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Well

open Packet

/-- The tuning variable, uniform on `[-L, L]` (§60.2 [ss:well:2]). -/
def tuneLaw (L : ℝ) : Measure ℝ := (ENNReal.ofReal (2 * L))⁻¹ • volume.restrict (Set.Icc (-L) L)

/-- The set of fields and tuning variables with a trial state about `z` that is at least `1/2` at
the origin and has tuned energy at most `ε`, §60.2 [ss:well:2]. -/
def tunedSet {N : ℕ} [NeZero N] (C B k ε : ℝ) (q : ℕ) (z : Site N) : Set ((Site N → ℝ) × ℝ) :=
  {p | ∃ a φ χ, IsTrial C B k q z p.1 a φ χ ∧ 1 / 2 ≤ |φ 0| ∧ |a + p.2| ≤ ε}

/-! ### The laws and the tuned set -/

/-- The standard Gaussian vector has a probability law. -/
private theorem law_gauss_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- The mass of an interval inside `[-L, L]` under the law of the tuning variable. -/
private theorem law_tune_Icc {L a b : ℝ} (hL : 0 < L) (ha : -L ≤ a) (hb : b ≤ L) :
    tuneLaw L (Set.Icc a b) = ENNReal.ofReal ((b - a) / (2 * L)) := by
  rw [tuneLaw, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.2 (Set.Icc_subset_Icc ha hb), Real.volume_Icc,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.div_eq_inv_mul]

private theorem law_tune_prob {L : ℝ} (hL : 0 < L) : IsProbabilityMeasure (tuneLaw L) := by
  have h : tuneLaw L Set.univ = tuneLaw L (Set.Icc (-L) L) := by
    simp only [tuneLaw, smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Measure.restrict_apply measurableSet_Icc, Set.univ_inter, Set.inter_self]
  refine ⟨?_⟩
  rw [h, law_tune_Icc hL le_rfl le_rfl, show (L - -L) / (2 * L) = 1 by field_simp; ring,
    ENNReal.ofReal_one]

/-- The tuning variable is almost surely in `[-L, L]`. -/
private theorem law_tune_ae (L : ℝ) : ∀ᵐ s ∂tuneLaw L, |s| ≤ L := by
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact abs_le.2 hs

variable {N : ℕ} [NeZero N]

private theorem law_tuned_closed (C B k ε : ℝ) {q : ℕ} (hq : 1 ≤ q) (z : Site N) :
    IsClosed (tunedSet C B k ε q z) :=
  trial_isClosed C B k ε hq z

/-- The success probability before the tests, §60.2 [ss:well:2]: a set of fields of probability `w`
with a trial state has mass at least `w ε/(C + 2)` after the tuning. -/
theorem tuned_mass {N : ℕ} [NeZero N] {C B k ε w : ℝ} {q : ℕ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (z : Site N)
    (hw : ENNReal.ofReal w ≤ stdGauss (Site N)
      {V | ∃ a φ χ, IsTrial C B k q z V a φ χ ∧ 1 / 2 ≤ |φ 0|}) :
    ENNReal.ofReal (w * ε / (C + 2)) ≤
      ((stdGauss (Site N)).prod (tuneLaw (C + 2))) (tunedSet C B k ε q z) := by
  have hL : 0 < C + 2 := by linarith
  have := law_gauss_prob (Site N)
  have := law_tune_prob hL
  have hm : MeasurableSet (tunedSet C B k ε q z) := (law_tuned_closed C B k ε hq z).measurableSet
  set c := ENNReal.ofReal (ε / (C + 2)) with hc
  have hsub : {V | ∃ a φ χ, IsTrial C B k q z V a φ χ ∧ 1 / 2 ≤ |φ 0|} ⊆
      {V | c ≤ tuneLaw (C + 2) (Prod.mk V ⁻¹' tunedSet C B k ε q z)} := by
    rintro V ⟨a, φ, χ, h, h0⟩
    have ha := abs_le.1 h.level
    have h1 : Set.Icc (-a - ε) (-a + ε) ⊆ Prod.mk V ⁻¹' tunedSet C B k ε q z := fun s hs =>
      ⟨a, φ, χ, h, h0, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    refine le_trans (le_of_eq ?_) (measure_mono h1)
    rw [law_tune_Icc hL (by linarith) (by linarith), hc]
    congr 1
    field_simp
    ring
  rw [Measure.prod_apply hm]
  refine le_trans ?_ (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hm) c)
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (hw.trans (measure_mono hsub)) c)
  rw [hc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ### The slice -/

private theorem law_mem_box {q : ℕ} {x z : ZMod N} (h : cyclicDist x z ≤ q) :
    ∃ i < 2 * q + 1, z - q + (i : ZMod N) = x := by
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h | h
  · refine ⟨q + (x - z).val, by omega, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · refine ⟨q - (z - x).val, by omega, ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    ring

/-- A square of radius `q ≥ 1` has at most `(3 q)²` sites. -/
private theorem law_ball_card {q : ℕ} (hq : 1 ≤ q) (z : Site N) (S : Finset (Site N))
    (hS : ∀ x ∈ S, torusDist x z ≤ q) : Real.sqrt S.card ≤ 3 * q := by
  have h1 : S ⊆ latBox (z - ((q : ZMod N), (q : ZMod N))) (2 * q + 1) (2 * q + 1) := by
    intro x hx
    obtain ⟨i, hi, h1⟩ := law_mem_box ((le_max_left _ _).trans (hS x hx))
    obtain ⟨j, hj, h2⟩ := law_mem_box ((le_max_right _ _).trans (hS x hx))
    rw [latBox, Finset.mem_image]
    exact ⟨(i, j), by simp [hi, hj], Prod.ext h1 h2⟩
  have h2 : S.card ≤ (3 * q) ^ 2 := by
    refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_range, ← pow_two]
    exact Nat.pow_le_pow_left (by omega) 2
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  exact_mod_cast h2

/-- The mass of a trial state off the mask is at least `1/2`, §60.3 [ss:well:3]. -/
private theorem law_off_mask {C B k a : ℝ} {q : ℕ} {z : Site N} {V φ χ : Site N → ℝ}
    (h : IsTrial C B k q z V a φ χ) (F : Finset (Site N))
    (hF : B * k ^ 3 * (((q : ℝ)⁻¹) ^ 2 * F.card) ≤ 1 / 2) :
    1 / 2 ≤ ((q : ℝ)⁻¹) ^ 2 *
      ∑ x ∈ Finset.univ.filter (fun x => torusDist x z ≤ q ∧ x ∉ F), φ x ^ 2 := by
  classical
  have h1 : ((q : ℝ)⁻¹) ^ 2 * ∑ x, φ x ^ 2 = 1 := h.ground.norm
  have h2 : ∑ x, φ x ^ 2 ≤
      (∑ x ∈ Finset.univ.filter (fun x => torusDist x z ≤ q ∧ x ∉ F), φ x ^ 2) +
        ∑ x ∈ F, φ x ^ 2 := by
    rw [Finset.sum_filter, ← Finset.univ_inter F, ← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ F
    · simp [hx]
    · by_cases hd : torusDist x z ≤ q
      · simp [hx, hd]
      · have h3 : φ x = 0 := h.ground.supp x hd
        simp [h3]
  have h3 : ∑ x ∈ F, φ x ^ 2 ≤ F.card * (B * k ^ 3) := by
    refine (Finset.sum_le_sum fun x _ => h.sup x).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 _))
    (sq_nonneg (q : ℝ)⁻¹)
  rw [h1, mul_add] at h4
  linarith

/-- The retest on the slice, §60.3 [ss:well:3]: at a fixed tuning variable, for a set `E` of fields
and labels that depends on the field on the mask `F` only, the tuned set costs the factor `12 ε`
when the mask has mass at most `1/2` for every trial state. -/
theorem tuned_slice {N : ℕ} [NeZero N] {Υ : Type} [MeasurableSpace Υ] (π : Measure Υ)
    [IsProbabilityMeasure π] {C B k ε : ℝ} {q : ℕ} (hq : 1 ≤ q) (hε : 0 ≤ ε) (z : Site N)
    (F : Finset (Site N)) (hF : B * k ^ 3 * (((q : ℝ)⁻¹) ^ 2 * F.card) ≤ 1 / 2)
    {E : Set ((Site N → ℝ) × Υ)} (hE : MeasurableSet E)
    (hEF : ∀ X X' Y, (∀ x ∈ F, X x = X' x) → ((X, Y) ∈ E ↔ (X', Y) ∈ E)) (s : ℝ) :
    ((stdGauss (Site N)).prod π) {w | (w.1, s) ∈ tunedSet C B k ε q z ∧ w ∈ E} ≤
      ENNReal.ofReal (12 * ε) * ((stdGauss (Site N)).prod π) E := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set J := Finset.univ.filter (fun x : Site N => torusDist x z ≤ q ∧ x ∉ F) with hJ
  set R : Set ((Site N → ℝ) × Υ) := {w | (w.1, s) ∈ tunedSet C B k ε q z} with hR
  have hRm : MeasurableSet R :=
    (measurable_fst.prodMk measurable_const) (law_tuned_closed C B k ε hq z).measurableSet
  have hset : {w : (Site N → ℝ) × Υ | (w.1, s) ∈ tunedSet C B k ε q z ∧ w ∈ E} = R ∩ E := by
    ext w
    exact Iff.rfl
  rw [hset]
  rcases J.eq_empty_or_nonempty with h0 | hne
  · have h1 : R ∩ E = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨a, φ, χ, h, -⟩ := hw.1
      have h2 := law_off_mask h F hF
      rw [← hJ, h0, Finset.sum_empty, mul_zero] at h2
      norm_num at h2
    rw [h1, measure_empty]
    exact zero_le
  · have hsl := slice_prob π hne (ℓ := 4 * ε / q) (by positivity) hRm hE ?_ ?_
    · refine hsl.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have hc := law_ball_card hq z J fun x hx => (Finset.mem_filter.1 hx).2.1
      have hpi : 1 ≤ Real.sqrt (2 * Real.pi) :=
        Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
      refine (div_le_self (by positivity) hpi).trans ?_
      refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    · rintro X Y t ht ⟨a, φ, χ, h, -, h1⟩ ⟨a', φ', χ', h', -, h1'⟩
      have hlow := h.ground.lower (S := J) (c := q * t) h'.ground fun x _ => by
        simp only [wellPot]
        split_ifs <;> ring
      have hoff := law_off_mask h F hF
      rw [← hJ] at hoff
      have h2 := mul_le_mul_of_nonneg_left hoff (by positivity : (0 : ℝ) ≤ q * t)
      have h3 := (abs_le.1 h1).2
      have h4 := (abs_le.1 h1').1
      simp only at h3 h4
      rw [le_div_iff₀ hq0]
      linarith
    · intro X Y t h
      refine (hEF _ _ Y fun x hx => ?_).1 h
      have hxJ : x ∉ J := fun h2 => (Finset.mem_filter.1 h2).2.2 hx
      rw [ite_eq_right hxJ, add_zero]

/-! ### The selection -/

/-- A bound at almost every value of the tuning variable is a bound for the joint law. -/
private theorem law_fubini {ι Υ : Type} [Fintype ι] [MeasurableSpace Υ] (π : Measure Υ)
    [IsProbabilityMeasure π] (ζ : Measure ℝ) [IsProbabilityMeasure ζ]
    {S : Set ((ι → ℝ) × Υ × ℝ)} (hS : MeasurableSet S) {c : ℝ≥0∞}
    (h : ∀ᵐ s ∂ζ, ((stdGauss ι).prod π) {w | (w.1, w.2, s) ∈ S} ≤ c) :
    ((stdGauss ι).prod (π.prod ζ)) S ≤ c := by
  have := law_gauss_prob ι
  have hmp := measurePreserving_prodAssoc (stdGauss ι) π ζ
  rw [← hmp.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (hmp.measurable hS)]
  refine (lintegral_mono_ae h).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The selection of §60.3 [ss:well:3] with all losses: the tests after the translation, a bad set
of fields, and the cut of the likelihood. -/
private theorem law_select {ι Υ T : Type} [Fintype ι] [MeasurableSpace Υ] [Fintype T]
    (π : Measure Υ) [IsProbabilityMeasure π] {v : ℝ → ι → ℝ} (hv : Measurable v)
    {L l s₀ p b w : ℝ} (hL : 0 < L) (hw : 0 < w) (hp : 0 ≤ p) (hb : 0 ≤ b) (hs₀ : 0 < s₀)
    (hl : s₀ / 2 ≤ l) {D : Set ((ι → ℝ) × ℝ)} (hD : MeasurableSet D)
    (hDw : ENNReal.ofReal w ≤ ((stdGauss ι).prod (tuneLaw L)) D)
    {test : T → Set ((ι → ℝ) × Υ)} (htest : ∀ a, MeasurableSet (test a))
    (hslice : ∀ a s, |s| ≤ L → ((stdGauss ι).prod π)
      {w | (w.1, s) ∈ D ∧ (w.1 + v s, w.2) ∉ test a} ≤ ENNReal.ofReal p)
    {Bad : Set (ι → ℝ)} (hBad : stdGauss ι Bad ≤ ENNReal.ofReal b)
    (hvs : ∀ s, |s| ≤ L → ∑ i, v s i ^ 2 ≤ s₀)
    (hsum : Fintype.card T * p + b + Real.exp (-((l - s₀ / 2) ^ 2 / (2 * s₀))) ≤ w / 2) :
    ∃ β : Measure ((ι → ℝ) × Υ), IsProbabilityMeasure β ∧
      β ≤ ENNReal.ofReal (Real.exp l / (w / 2)) • (stdGauss ι).prod π ∧
      ∀ G : Set ((ι → ℝ) × Υ), MeasurableSet G →
        (∀ X Y s, (X, s) ∈ D → (∀ a, (X + v s, Y) ∈ test a) → X ∉ Bad → |s| ≤ L →
          (X + v s, Y) ∈ G) → β Gᶜ = 0 := by
  have := law_gauss_prob ι
  have := law_tune_prob hL
  set ζ := tuneLaw L with hζ
  set μ := (stdGauss ι).prod (π.prod ζ) with hμ
  set e := Real.exp (-((l - s₀ / 2) ^ 2 / (2 * s₀))) with he
  set Bm := toMeasurable (stdGauss ι) Bad with hBm
  have hvm : Measurable fun r : (ι → ℝ) × Υ × ℝ => v r.2.2 :=
    hv.comp (measurable_snd.comp measurable_snd)
  have hvi : ∀ i, Measurable fun r : (ι → ℝ) × Υ × ℝ => v r.2.2 i := fun i =>
    (measurable_pi_apply i).comp hvm
  have hmove : Measurable fun r : (ι → ℝ) × Υ × ℝ => (r.1 + v r.2.2, r.2.1) :=
    (measurable_fst.add hvm).prodMk (measurable_fst.comp measurable_snd)
  have hproj : Measurable fun r : (ι → ℝ) × Υ × ℝ => (r.1, r.2.2) := by fun_prop
  set D' : Set ((ι → ℝ) × Υ × ℝ) := {r | (r.1, r.2.2) ∈ D} with hD'
  have hDm : MeasurableSet D' := hproj hD
  set P : Set ((ι → ℝ) × Υ × ℝ) := {r | ∀ a, (r.1 + v r.2.2, r.2.1) ∈ test a} with hP
  have hPm : MeasurableSet P := by
    rw [hP, Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => hmove (htest a)
  set Q : Set ((ι → ℝ) × Υ × ℝ) := {r | r.1 ∈ Bm} with hQ
  have hQm : MeasurableSet Q := measurable_fst (measurableSet_toMeasurable _ _)
  set K : Set ((ι → ℝ) × Υ × ℝ) :=
    {r | (∑ i, v r.2.2 i * r.1 i) + (∑ i, v r.2.2 i ^ 2) / 2 ≤ l} with hK
  have hKm : MeasurableSet K := by
    refine measurableSet_le (Measurable.add ?_ (Measurable.div_const ?_ 2)) measurable_const
    · exact Finset.measurable_sum _ fun i _ =>
        (hvi i).mul ((measurable_pi_apply i).comp measurable_fst)
    · exact Finset.measurable_sum _ fun i _ => (hvi i).pow_const 2
  set I : Set ((ι → ℝ) × Υ × ℝ) := {r | |r.2.2| ≤ L} with hI
  have hIm : MeasurableSet I :=
    measurableSet_le (by fun_prop) measurable_const
  set R := D' ∩ P ∩ Qᶜ ∩ K ∩ I with hR
  have hRm : MeasurableSet R := (((hDm.inter hPm).inter hQm.compl).inter hKm).inter hIm
  have hae := law_tune_ae L
  rw [← hζ] at hae
  have hDμ : ENNReal.ofReal w ≤ μ D' := by
    refine hDw.trans (le_of_eq ?_)
    have h1 := (MeasurePreserving.id (stdGauss ι)).prod (measurePreserving_snd (μ := π) (ν := ζ))
    exact (h1.measure_preimage hD.nullMeasurableSet).symm
  have hcover : D' ⊆ R ∪ ((⋃ a, D' ∩ {r | (r.1 + v r.2.2, r.2.1) ∉ test a}) ∪ Q ∪ Kᶜ ∪ Iᶜ) := by
    intro r hr
    by_cases h1 : r ∈ P
    · by_cases h2 : r ∈ Q
      · exact Or.inr (Or.inl (Or.inl (Or.inr h2)))
      by_cases h3 : r ∈ K
      · by_cases h4 : r ∈ I
        · exact Or.inl ⟨⟨⟨⟨hr, h1⟩, h2⟩, h3⟩, h4⟩
        · exact Or.inr (Or.inr h4)
      · exact Or.inr (Or.inl (Or.inr h3))
    · obtain ⟨a, ha⟩ := not_forall.1 h1
      exact Or.inr (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨a, hr, ha⟩))))
  have l1 : μ (⋃ a, D' ∩ {r | (r.1 + v r.2.2, r.2.1) ∉ test a}) ≤
      ENNReal.ofReal (Fintype.card T * p) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal p) fun a _ => ?_).trans ?_
    · refine law_fubini π ζ (hDm.inter (hmove (htest a)).compl) ?_
      filter_upwards [hae] with s hs
      exact hslice a s hs
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast]
  have l2 : μ Q ≤ ENNReal.ofReal b := by
    refine le_trans (le_of_eq ?_) hBad
    rw [← measure_toMeasurable (μ := stdGauss ι) Bad, hμ]
    exact (measurePreserving_fst (μ := stdGauss ι) (ν := π.prod ζ)).measure_preimage
      (measurableSet_toMeasurable _ _).nullMeasurableSet
  have l3 : μ Kᶜ ≤ ENNReal.ofReal e := by
    refine law_fubini π ζ hKm.compl ?_
    filter_upwards [hae] with s hs
    have h1 := likelihood_tail (v s) hs₀ (hvs s hs) hl
    have h2 : {X : ι → ℝ | l < (∑ i, v s i * X i) + (∑ i, v s i ^ 2) / 2} =
        {X | ¬ (∑ i, v s i * X i) + (∑ i, v s i ^ 2) / 2 ≤ l} := by
      simp only [not_le]
    have h3 : MeasurableSet {X : ι → ℝ | l < (∑ i, v s i * X i) + (∑ i, v s i ^ 2) / 2} :=
      measurableSet_lt measurable_const (by fun_prop)
    have h4 := (measurePreserving_fst (μ := stdGauss ι) (ν := π)).measure_preimage
      h3.nullMeasurableSet
    have h5 : {w : (ι → ℝ) × Υ | (w.1, w.2, s) ∈ Kᶜ} =
        Prod.fst ⁻¹' {X : ι → ℝ | l < (∑ i, v s i * X i) + (∑ i, v s i ^ 2) / 2} := by
      ext w
      simp only [hK, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, not_le]
    rw [h5, h4]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 h1
  have l4 : μ Iᶜ = 0 := by
    refine le_antisymm (law_fubini π ζ hIm.compl ?_) zero_le
    filter_upwards [hae] with s hs
    have h1 : {w : (ι → ℝ) × Υ | (w.1, w.2, s) ∈ Iᶜ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => hw hs
    rw [h1, measure_empty]
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hTp : 0 ≤ Fintype.card T * p := by positivity
  have hmass : ENNReal.ofReal (w / 2) ≤ μ R := by
    have h1 : ENNReal.ofReal w ≤ μ R + ENNReal.ofReal (w / 2) := by
      refine hDμ.trans ((measure_mono hcover).trans ((measure_union_le _ _).trans ?_))
      refine add_le_add_right ?_ _
      refine (measure_union_le _ _).trans ?_
      rw [l4, add_zero]
      refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
        (add_le_add l1 l2)) l3).trans ?_)
      rw [← ENNReal.ofReal_add hTp hb, ← ENNReal.ofReal_add (by positivity) he0]
      exact ENNReal.ofReal_le_ofReal hsum
    have h2 : ENNReal.ofReal w = ENNReal.ofReal (w / 2) + ENNReal.ofReal (w / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [h2] at h1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  obtain ⟨β, h1, h2, h3⟩ := translate_select π ζ hv hRm (l := l) (half_pos hw) hmass
    fun r hr => hr.1.2
  refine ⟨β, h1, h2, fun G hG h => h3 G hG fun r hr => ?_⟩
  exact h r.1 r.2.1 r.2.2 hr.1.1.1.1 hr.1.1.1.2
    (fun h4 => hr.1.1.2 (subset_toMeasurable _ _ h4)) hr.2

/-! ### The maximum of the field -/

/-- The union bound for the maximum of a standard Gaussian vector. -/
private theorem law_field_max {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 < r) :
    stdGauss ι {V | ¬ ∀ x, |V x| ≤ r} ≤
      ENNReal.ofReal (Fintype.card ι * (2 * Real.exp (-(r ^ 2 / 2)))) := by
  classical
  have := law_gauss_prob ι
  have hone : ∀ (x : ι) (c : ℝ), c ^ 2 = r ^ 2 →
      stdGauss ι {V | r ^ 2 < c * V x} ≤ ENNReal.ofReal (Real.exp (-(r ^ 2 / 2))) := by
    intro x c hc
    have e1 : ∑ i, (Pi.single x c : ι → ℝ) i ^ 2 = r ^ 2 := by
      rw [Finset.sum_eq_single x (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same, hc]
    have h := likelihood_tail (Pi.single x c : ι → ℝ) (s := r ^ 2) (l := 3 * r ^ 2 / 2)
      (by positivity) e1.le (by nlinarith)
    have e2 : ∀ V : ι → ℝ, ∑ i, (Pi.single x c : ι → ℝ) i * V i = c * V x := fun V => by
      rw [Finset.sum_eq_single x (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same]
    have e3 : (3 * r ^ 2 / 2 - r ^ 2 / 2) ^ 2 / (2 * r ^ 2) = r ^ 2 / 2 := by
      field_simp
      ring
    simp only [e1, e2, e3] at h
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2
      (le_trans ?_ h)
    refine measureReal_mono fun V hV => ?_
    have hV : r ^ 2 < c * V x := hV
    change 3 * r ^ 2 / 2 < c * V x + r ^ 2 / 2
    linarith
  have hsub : {V : ι → ℝ | ¬ ∀ x, |V x| ≤ r} ⊆
      ⋃ x, ({V | r ^ 2 < r * V x} ∪ {V | r ^ 2 < -r * V x}) := by
    intro V hV
    obtain ⟨x, hx⟩ := not_forall.1 hV
    refine Set.mem_iUnion.2 ⟨x, ?_⟩
    rcases lt_abs.1 (not_le.1 hx) with h | h
    · exact Or.inl (show r ^ 2 < r * V x by nlinarith)
    · exact Or.inr (show r ^ 2 < -r * V x by nlinarith)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun x _ => (measure_union_le _ _).trans
    (add_le_add (hone x r rfl) (hone x (-r) (neg_sq r)))).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]

/-! ### The form bounds after the translation -/

/-- The square of side `N` is the whole torus. -/
private theorem law_box_univ (f : Site N → ℝ) :
    SuppIn (latBox (0 : Site N) N N : Set (Site N)) f := by
  intro x hx
  refine absurd ?_ hx
  rw [Finset.mem_coe, latBox, Finset.mem_image]
  exact ⟨(x.1.val, x.2.val), by simp [ZMod.val_lt], Prod.ext (by simp) (by simp)⟩

private theorem law_mass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f := by
  unfold latMass
  positivity

private theorem law_grad_nonneg (f : Site N → ℝ) : 0 ≤ latGrad f := by
  unfold latGrad
  positivity

/-- The form of a bounded potential. -/
private theorem law_bounded_form {h D : ℝ} {d : Site N → ℝ} (hd : ∀ x, |d x| ≤ D)
    (f g : Site N → ℝ) :
    |latPair h f fun x => d x * g x| ≤
      D * (Real.sqrt (latMass h f) * Real.sqrt (latMass h g)) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hd 0)
  have h1 : |∑ x, f x * (d x * g x)| ≤
      D * (Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ x, g x ^ 2)) := by
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => |f x|) fun x => |g x|
    simp only [sq_abs] at h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hD)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right (hd x) (mul_nonneg (abs_nonneg (f x)) (abs_nonneg (g x)))
    linarith
  rw [latPair, latMass, latMass, Real.sqrt_mul (sq_nonneg h), Real.sqrt_mul (sq_nonneg h),
    abs_mul, abs_of_nonneg (sq_nonneg h)]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans (le_of_eq ?_)
  have h3 : Real.sqrt (h ^ 2) * Real.sqrt (h ^ 2) = h ^ 2 := Real.mul_self_sqrt (sq_nonneg h)
  linear_combination -D * Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ x, g x ^ 2) * h3

/-- The form bounds of (45.2) [eq:P42] for the translated field, from (60.1) [disp:well:1] on the
core for the field and a bound of the translation. -/
private theorem law_form {q : ℕ} {k u C₁ C₂ τ D : ℝ} (hq : 1 ≤ q) (hN : N = 16 * q + 1)
    (hk : 1 ≤ k) (hkq : k ≤ 4 * (q : ℝ) ^ 2) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hτ : 0 ≤ τ)
    (hS : 1 + (C₁ * (4 * τ ^ 2 + τ) + 17 * C₂ * τ + D) +
      |Real.log q / (2 * Real.pi) - u| ≤ k ^ 6 / 2) {V v : Site N → ℝ}
    (h1 : ∀ (f : Site N → ℝ) (ε : ℝ), SuppIn (latBox (0 : Site N) N N : Set (Site N)) f → 0 < ε →
      |latPair (q : ℝ)⁻¹ f (fun x => V x / (q : ℝ)⁻¹ * f x)| ≤ ε * latGrad f +
        C₁ * (τ ^ 2 / ε + τ / ((q : ℝ)⁻¹ * N)) * latMass (q : ℝ)⁻¹ f)
    (h2 : ∀ f g : Site N → ℝ, SuppIn (latBox (0 : Site N) N N : Set (Site N)) f →
      SuppIn (latBox (0 : Site N) N N : Set (Site N)) g →
      |latPair (q : ℝ)⁻¹ f (fun x => V x / (q : ℝ)⁻¹ * g x)| ≤ C₂ * ((q : ℝ)⁻¹ * N) * τ *
        (Real.sqrt (latGrad f + (((q : ℝ)⁻¹ * N) ^ 2)⁻¹ * latMass (q : ℝ)⁻¹ f) *
          Real.sqrt (latGrad g + (((q : ℝ)⁻¹ * N) ^ 2)⁻¹ * latMass (q : ℝ)⁻¹ g)))
    (hv : ∀ x, |v x| ≤ D / q) :
    FormOK (3 / 4) (k ^ 6 / 2) ((q : ℝ) ^ 2) (wellD q k) (wellX q k u (V + v)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hqv : ∀ x, |q * v x| ≤ D := fun x => by
    rw [abs_mul, abs_of_pos hq0, mul_comm]
    exact (le_div_iff₀ hq0).1 (hv x)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hqv 0)
  set r : ℝ := (q : ℝ)⁻¹ * N with hr
  have hr1 : 1 ≤ r ∧ r ≤ 17 := by
    have e : (N : ℝ) = 16 * q + 1 := by
      rw [hN]
      push_cast
      ring
    rw [hr, e, inv_mul_eq_div, le_div_iff₀ hq0, div_le_iff₀ hq0]
    constructor <;> linarith
  have hsplit : ∀ f g : Site N → ℝ, latPair (q : ℝ)⁻¹ f (fun x => q * (V + v) x * g x) =
      latPair (q : ℝ)⁻¹ f (fun x => V x / (q : ℝ)⁻¹ * g x) +
        latPair (q : ℝ)⁻¹ f fun x => q * v x * g x := by
    intro f g
    simp only [latPair, div_inv_eq_mul]
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [Pi.add_apply]
    ring
  have hr2 : (r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr1.1)
  refine frame_form hq hk hkq (by positivity) hS (fun f => ?_) fun f g => ?_
  · have hm := law_mass_nonneg (q : ℝ)⁻¹ f
    have h3 := h1 f (1 / 4) (law_box_univ f) (by norm_num)
    have h4 := law_bounded_form (h := (q : ℝ)⁻¹) hqv f f
    rw [Real.mul_self_sqrt hm] at h4
    have h5 : τ ^ 2 / (1 / 4) + τ / r ≤ 4 * τ ^ 2 + τ := by
      have := div_le_self hτ hr1.1
      linarith
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC₁) hm
    have h7 : 0 ≤ 17 * C₂ * τ * latMass (q : ℝ)⁻¹ f := by positivity
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have hH : ∀ φ : Site N → ℝ, latGrad φ + (r ^ 2)⁻¹ * latMass (q : ℝ)⁻¹ φ ≤
        latH1 (q : ℝ)⁻¹ φ ∧ latMass (q : ℝ)⁻¹ φ ≤ latH1 (q : ℝ)⁻¹ φ := fun φ => by
      have hm := law_mass_nonneg (q : ℝ)⁻¹ φ
      have hg := law_grad_nonneg φ
      have := mul_le_mul_of_nonneg_right hr2 hm
      unfold latH1
      constructor <;> linarith
    set X := Real.sqrt (latH1 (q : ℝ)⁻¹ f) * Real.sqrt (latH1 (q : ℝ)⁻¹ g) with hX
    have hX0 : 0 ≤ X := by positivity
    have h3 : |latPair (q : ℝ)⁻¹ f (fun x => V x / (q : ℝ)⁻¹ * g x)| ≤ 17 * C₂ * τ * X := by
      refine (h2 f g (law_box_univ f) (law_box_univ g)).trans (mul_le_mul ?_
        (mul_le_mul (Real.sqrt_le_sqrt (hH f).1) (Real.sqrt_le_sqrt (hH g).1)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity) (by positivity))
      have := mul_le_mul_of_nonneg_left hr1.2 (mul_nonneg hC₂ hτ)
      linarith
    have h4 := (law_bounded_form (h := (q : ℝ)⁻¹) hqv f g).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt (hH f).2) (Real.sqrt_le_sqrt (hH g).2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hD)
    have h5 : 0 ≤ C₁ * (4 * τ ^ 2 + τ) * X := by positivity
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    linarith

/-! ### Closed sets of fields -/

omit [NeZero N] in
private theorem law_op_continuous (M d : ℝ) (x : Site N) :
    Continuous fun p : (Site N → ℝ) × (Site N → ℝ) => packOp M d p.1 p.2 x := by
  unfold packOp latLap
  fun_prop

/-- The fields with the form bounds are a closed set. -/
private theorem law_form_closed (a b M d : ℝ) : IsClosed {X : Site N → ℝ | FormOK a b M d X} := by
  have hc : ∀ f g : Site N → ℝ,
      Continuous fun X : Site N → ℝ => latPair (packH M d) f (packOp M d X g) := fun f g => by
    have h1 : ∀ x, Continuous fun X : Site N → ℝ => packOp M d X g x := fun x =>
      (law_op_continuous M d x).comp (continuous_id.prodMk continuous_const)
    unfold latPair
    fun_prop
  simp only [FormOK, Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => (isClosed_le continuous_const (hc f f)).inter
      (isClosed_le (hc f g).abs continuous_const)

/-- The fields with a witness are a closed set: the witnesses range over a compact set. -/
private theorem law_witness_closed (t : ℝ) {M d : ℝ} (hh : 0 < packH M d) :
    IsClosed {X : Site N → ℝ | ∃ ψ, IsWitness t M d X ψ} := by
  set b : ℝ := edgeU M (4 - d) ^ 6 / packH M d with hb
  have hb0 : 0 ≤ b := by positivity
  let K : Set (Site N → ℝ) := Set.univ.pi fun _ => Set.Icc (-b) b
  have hK : CompactSpace K :=
    isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_Icc)
  have hbd : ∀ X ψ : Site N → ℝ, IsWitness t M d X ψ → ψ ∈ K := by
    intro X ψ h x _
    refine abs_le.1 (abs_le_of_sq_le_sq ?_ hb0)
    have h1 : packH M d ^ 2 * ψ x ^ 2 ≤ latMass (packH M d) ψ :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => ψ y ^ 2)
        (fun y _ => sq_nonneg _) (Finset.mem_univ x)) (sq_nonneg _)
    have h2 : latMass (packH M d) ψ ≤ latH1 (packH M d) ψ :=
      le_add_of_nonneg_right (law_grad_nonneg ψ)
    rw [hb, div_pow, le_div_iff₀ (by positivity), mul_comm]
    exact h1.trans (h2.trans h.2.2.1)
  have hcl : IsClosed {p : K × (Site N → ℝ) | IsWitness t M d p.2 p.1} := by
    have hψ : ∀ x, Continuous fun p : K × (Site N → ℝ) => (p.1 : Site N → ℝ) x := fun x =>
      (continuous_apply x).comp (continuous_subtypeVal.comp continuous_fst)
    have hop : ∀ x, Continuous fun p : K × (Site N → ℝ) => packOp M d p.2 (p.1 : Site N → ℝ) x :=
      fun x => (law_op_continuous M d x).comp
        (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))
    simp only [IsWitness, SuppIn, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (hψ x)
      continuous_const).inter ((isClosed_eq (hψ 0) continuous_const).inter
        ((isClosed_le ?_ continuous_const).inter (isClosed_le ?_ continuous_const)))
    · unfold latH1 latMass latGrad
      fun_prop
    · unfold latMass
      fun_prop
  have himg := isClosedMap_snd_of_compactSpace _ hcl
  convert himg using 1
  ext X
  constructor
  · rintro ⟨ψ, h⟩
    exact ⟨(⟨ψ, hbd X ψ h⟩, X), h, rfl⟩
  · rintro ⟨p, h, rfl⟩
    exact ⟨_, h⟩

/-! ### The sizes for large `k` -/

/-- The mesh `q = ⌈e^{Ak}⌉` and the side `16 q + 1` of the core. -/
private theorem law_mesh {A k : ℝ} (hA : 0 < A) (hk : 1 ≤ k) (hk6 : 6 / A ^ 2 ≤ k) :
    1 ≤ meshInv A k ∧ 3 * k ≤ meshInv A k ∧ 0 ≤ Real.log (meshInv A k) ∧
      Real.log (meshInv A k) ≤ 1 + A * k ∧
      Real.log ((16 * meshInv A k + 1 : ℕ) : ℝ) ≤ 4 + A * k := by
  have h1 : 1 ≤ meshInv A k := Nat.ceil_pos.2 (Real.exp_pos _)
  have h1' : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast h1
  have h2 : Real.exp (A * k) ≤ meshInv A k := Nat.le_ceil _
  have h3 : (meshInv A k : ℝ) < Real.exp (A * k) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h4 : 1 ≤ Real.exp (A * k) := Real.one_le_exp (by positivity)
  have h5 : (meshInv A k : ℝ) ≤ Real.exp 1 * Real.exp (A * k) := by
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have h6 : Real.log (meshInv A k) ≤ 1 + A * k := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    exact h5
  refine ⟨h1, ?_, Real.log_nonneg h1', h6, ?_⟩
  · have h7 := Real.quadratic_le_exp_of_nonneg (x := A * k) (by positivity)
    rw [div_le_iff₀ (by positivity)] at hk6
    have h8 : 0 ≤ A * k := by positivity
    nlinarith
  · have h7 : (17 : ℝ) ≤ Real.exp 3 := by
      have h8 := Real.exp_one_gt_d9
      have h9 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      have h10 := pow_le_pow_left₀ (by norm_num) (show (2.6 : ℝ) ≤ Real.exp 1 by linarith) 3
      rw [h9]
      linarith
    have h8 : ((16 * meshInv A k + 1 : ℕ) : ℝ) ≤ 17 * meshInv A k := by
      push_cast
      linarith
    have h9 : (0 : ℝ) < ((16 * meshInv A k + 1 : ℕ) : ℝ) := by positivity
    rw [Real.log_le_iff_le_exp h9, show 4 + A * k = 3 + (1 + A * k) by ring, Real.exp_add 3,
      Real.exp_add 1]
    exact h8.trans (mul_le_mul h7 h5 (by positivity) (by positivity))

open Filter in
/-- The factor `e^{-k^{0.3}}` is smaller than the success mass, §60.3 [ss:well:3]. -/
private theorem law_large {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (a : ℝ) :
    ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k → a ≤ k ∧ 1 ≤ k ∧ 2 ≤ k ^ (0.025 : ℝ) ∧
      Real.exp (-k ^ (0.3 : ℝ)) ≤ c * k ^ (-3 : ℝ) * Real.exp (-k ^ (0.012 : ℝ)) / L / 16 := by
  have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.025 by norm_num)).eventually
    (eventually_ge_atTop 2)
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.2 by norm_num)).eventually
    (eventually_ge_atTop (31 + |Real.log (16 * L / c)|))
  obtain ⟨k₀, h⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max k₀ (max a 1), fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := h k ((le_max_left _ _).trans hk)
  have hk1 : 1 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hk0 : 0 < k := by linarith
  refine ⟨(le_max_left _ _).trans ((le_max_right _ _).trans hk), hk1, h1, ?_⟩
  set y := k ^ (0.1 : ℝ) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hk1 (by norm_num)
  have h3 : k ^ (0.012 : ℝ) ≤ y := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have h4 : Real.log k ≤ 10 * y := by
    refine (Real.log_le_rpow_div hk0.le (show (0 : ℝ) < 0.1 by norm_num)).trans (le_of_eq ?_)
    rw [← hy]
    ring
  have h5 : k ^ (0.3 : ℝ) = k ^ (0.2 : ℝ) * y := by
    rw [hy, ← Real.rpow_add hk0]
    norm_num
  have h6 : k ^ (-3 : ℝ) = Real.exp (-3 * Real.log k) := by
    rw [Real.rpow_def_of_pos hk0]
    ring_nf
  have h7 : c * k ^ (-3 : ℝ) * Real.exp (-k ^ (0.012 : ℝ)) / L / 16 =
      Real.exp (-3 * Real.log k - k ^ (0.012 : ℝ) - Real.log (16 * L / c)) := by
    rw [Real.exp_sub, Real.exp_log (by positivity), h6, sub_eq_add_neg, Real.exp_add]
    field_simp
  rw [h7, h5]
  refine Real.exp_le_exp.2 ?_
  have h8 := le_abs_self (Real.log (16 * L / c))
  have h9 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ y)
  have h10 := le_mul_of_one_le_right (abs_nonneg (Real.log (16 * L / c))) hy1
  linarith

omit [NeZero N] in
/-- The translation is at most `(|u| + m² + |s|) h` at every site. -/
private theorem law_shift_le (m : ℝ) (q : ℕ) (z : Site N) {u s L : ℝ} (hs : |s| ≤ L) (x : Site N) :
    |wellShift m q z u s x| ≤ (|u| + m ^ 2 + L) / q := by
  have hL : 0 ≤ L := (abs_nonneg s).trans hs
  unfold wellShift
  split_ifs
  · rw [abs_div, abs_neg, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q)
    have h1 : |wellTrap m q z x| ≤ m ^ 2 := by
      unfold wellTrap
      split_ifs
      · rw [abs_zero]
        positivity
      · rw [abs_of_nonneg (sq_nonneg m)]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_right h1 _)) hs)
  · rw [abs_zero]
    positivity

omit [NeZero N] in
private theorem law_shift_measurable (m : ℝ) (q : ℕ) (z : Site N) (u : ℝ) :
    Measurable fun s x => wellShift m q z u s x := by
  refine Measurable.of_eval fun x => ?_
  unfold wellShift
  split_ifs <;> fun_prop

/-- The powers of `k` that bound the translation. -/
private theorem law_powers {k u : ℝ} (hk : 1 ≤ k) (hu : |u| ≤ k ^ (0.4 : ℝ)) :
    |u| ≤ k ∧ u ^ 2 ≤ k ∧ (k ^ (0.04 : ℝ)) ^ 2 ≤ k ∧ (k ^ (0.04 : ℝ)) ^ 4 ≤ k ^ (0.3 : ℝ) ∧
      k ^ (0.3 : ℝ) ≤ k := by
  have hk0 : 0 ≤ k := by linarith
  have e : ∀ a : ℝ, a ≤ 1 → k ^ a ≤ k := fun a ha => by
    have := Real.rpow_le_rpow_of_exponent_le hk ha
    rwa [Real.rpow_one] at this
  refine ⟨hu.trans (e _ (by norm_num)), ?_, ?_, ?_, e _ (by norm_num)⟩
  · rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg u) hu 2).trans ?_
    rw [← Real.rpow_mul_natCast hk0]
    exact e _ (by norm_num)
  · rw [← Real.rpow_mul_natCast hk0]
    exact e _ (by norm_num)
  · rw [← Real.rpow_mul_natCast hk0]
    exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)

/-- The bad fields of the core: a large value, or a failure of (60.1) [disp:well:1] or of its
bilinear form at the level `e^{-k}`. -/
private theorem law_bad {C₁ C₂ : ℝ}
    (h1 : ∀ (N : ℕ) [NeZero N] (a : Site N) (m : ℕ) (h p : ℝ), 1 ≤ m → m ≤ N → 0 < h → 1 ≤ p →
      stdGauss (Site N) {V | ¬ ∀ (f : Site N → ℝ) (ε : ℝ),
        SuppIn (latBox a m m : Set (Site N)) f → 0 < ε →
        |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f +
          C₁ * ((1 + Real.log m + p) ^ 2 / ε + (1 + Real.log m + p) / (h * m)) * latMass h f} ≤
        ENNReal.ofReal (Real.exp (-p)))
    (h2 : ∀ (N : ℕ) [NeZero N] (a : Site N) (m : ℕ) (h p : ℝ), 1 ≤ m → m ≤ N → 0 < h → 1 ≤ p →
      stdGauss (Site N) {V | ¬ ∀ f g : Site N → ℝ, SuppIn (latBox a m m : Set (Site N)) f →
        SuppIn (latBox a m m : Set (Site N)) g →
        |latPair h f (fun x => V x / h * g x)| ≤ C₂ * (h * m) * (1 + Real.log m + p) *
          (Real.sqrt (latGrad f + ((h * m) ^ 2)⁻¹ * latMass h f) *
            Real.sqrt (latGrad g + ((h * m) ^ 2)⁻¹ * latMass h g))} ≤
        ENNReal.ofReal (Real.exp (-p)))
    {k h : ℝ} (hk : 2 ≤ k) (hh : 0 < h)
    (hN : (N : ℝ) * N * (2 * Real.exp (-((k ^ 2 - 1) ^ 2 / 2))) ≤ Real.exp (-k)) :
    ∃ Bad : Set (Site N → ℝ), stdGauss (Site N) Bad ≤ ENNReal.ofReal (3 * Real.exp (-k)) ∧
      ∀ V ∉ Bad, (∀ x, |V x| ≤ k ^ 2 - 1) ∧
        (∀ (f : Site N → ℝ) (ε : ℝ), SuppIn (latBox (0 : Site N) N N : Set (Site N)) f → 0 < ε →
          |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f +
            C₁ * ((1 + Real.log N + k) ^ 2 / ε + (1 + Real.log N + k) / (h * N)) * latMass h f) ∧
        ∀ f g : Site N → ℝ, SuppIn (latBox (0 : Site N) N N : Set (Site N)) f →
          SuppIn (latBox (0 : Site N) N N : Set (Site N)) g →
          |latPair h f (fun x => V x / h * g x)| ≤ C₂ * (h * N) * (1 + Real.log N + k) *
            (Real.sqrt (latGrad f + ((h * N) ^ 2)⁻¹ * latMass h f) *
              Real.sqrt (latGrad g + ((h * N) ^ 2)⁻¹ * latMass h g)) := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have b1 := h1 N 0 N h k hN1 le_rfl hh (by linarith)
  have b2 := h2 N 0 N h k hN1 le_rfl hh (by linarith)
  have b3 := law_field_max (ι := Site N) (r := k ^ 2 - 1) (by nlinarith)
  have hcard : (Fintype.card (Site N) : ℝ) = N * N := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rw [hcard] at b3
  refine ⟨_, (measure_union_le _ _).trans ((add_le_add (b3.trans (ENNReal.ofReal_le_ofReal hN))
    ((measure_union_le _ _).trans (add_le_add b1 b2))).trans (le_of_eq ?_)), fun V hV => ?_⟩
  · have he := (Real.exp_pos (-k)).le
    rw [← ENNReal.ofReal_add he he, ← ENNReal.ofReal_add he (by positivity)]
    congr 1
    ring
  · exact ⟨not_not.1 fun h => hV (Or.inl h), not_not.1 fun h => hV (Or.inr (Or.inl h)),
      not_not.1 fun h => hV (Or.inr (Or.inr h))⟩

/-- The failure of a test under the translation at a fixed tuning variable, together with the slice,
§60.3 [ss:well:3]. -/
private theorem law_test_loss {Υ : Type} [MeasurableSpace Υ] (π : Measure Υ)
    [IsProbabilityMeasure π] {C B k ε p : ℝ} {q : ℕ} (hq : 1 ≤ q) (hε : 0 ≤ ε) (hp : 0 ≤ p)
    (z : Site N) (F : Finset (Site N)) (hF : B * k ^ 3 * (((q : ℝ)⁻¹) ^ 2 * F.card) ≤ 1 / 2)
    {t : Set ((Site N → ℝ) × Υ)} (ht : MeasurableSet t)
    (htF : ∀ X X' Y, (∀ x ∈ F, X x = X' x) → ((X, Y) ∈ t ↔ (X', Y) ∈ t))
    (htp : ((stdGauss (Site N)).prod π) tᶜ ≤ ENNReal.ofReal (p ^ 2)) (s : ℝ) {v : Site N → ℝ}
    (hv : ∑ x ∈ F, v x ^ 2 ≤ 1) :
    ((stdGauss (Site N)).prod π) {w | (w.1, s) ∈ tunedSet C B k ε q z ∧ (w.1 + v, w.2) ∉ t} ≤
      ENNReal.ofReal (12 * ε * (2 * p)) := by
  have := law_gauss_prob (Site N)
  have hmove : Measurable fun w : (Site N → ℝ) × Υ => (w.1 + v, w.2) := by fun_prop
  have h1 := tuned_slice (C := C) (B := B) (k := k) π hq hε z F hF
    (E := {w | (w.1 + v, w.2) ∈ tᶜ}) (hmove ht.compl)
    (fun X X' Y h => not_congr (htF _ _ Y fun x hx => by
      simp only [Pi.add_apply, h x hx])) s
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul (p := 12 * ε) (by positivity)]
  refine mul_le_mul_right ?_ _
  have h2 := shift_test π F v ht.compl fun X X' Y h => not_congr (htF X X' Y h)
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (h2.trans ?_)
  have h3 : ((stdGauss (Site N)).prod π).real tᶜ ≤ p ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (sq_nonneg p) htp
  have h4 : Real.sqrt (((stdGauss (Site N)).prod π).real tᶜ) ≤ p :=
    (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq hp)
  have h5 : Real.exp ((∑ x ∈ F, v x ^ 2) / 2) ≤ 2 := by
    refine (Real.exp_le_exp.2 (show _ ≤ (1 / 2 : ℝ) by linarith)).trans ?_
    have h6 := Real.exp_one_lt_d9
    have h7 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  calc _ ≤ p * 2 := mul_le_mul h4 h5 (Real.exp_pos _).le hp
    _ = 2 * p := mul_comm _ _

/-- The conclusions of §60.2 [ss:well:2] for one translated field: the maximum, the form bounds and
the witness of (45.2) [eq:P42] at size `k`. -/
private theorem law_good {Cw C₁ C₂ B A k u s : ℝ} {q : ℕ} {z : Site N} (hA : 0 < A) (hB : 0 < B)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hq : 1 ≤ q) (hqk : 3 * k ≤ q) (hN : N = 16 * q + 1)
    (hlq : 0 ≤ Real.log q ∧ Real.log q ≤ 1 + A * k) (hlN : Real.log N ≤ 4 + A * k)
    (hz : 20 * torusDist 0 z ≤ 9 * q) (hk : 32 ≤ k) (hk2 : 2 ≤ k ^ (0.025 : ℝ))
    (hkL : |Cw + 2| ≤ k)
    (hkS : 2 * (C₁ * (4 * (A + 6) ^ 2 + (A + 6)) + 17 * C₂ * (A + 6) + A + 6) ≤ k)
    (hkB : 4 + 4 * B ≤ k) (hu : |u| ≤ k ^ (0.4 : ℝ)) (hs : |s| ≤ Cw + 2) {V : Site N → ℝ}
    (hV : (V, s) ∈ tunedSet Cw B k (Real.exp (-k ^ (0.012 : ℝ))) q z)
    (h0 : ∀ x, |V x| ≤ k ^ 2 - 1)
    (h1 : ∀ (f : Site N → ℝ) (ε : ℝ), SuppIn (latBox (0 : Site N) N N : Set (Site N)) f → 0 < ε →
      |latPair (q : ℝ)⁻¹ f (fun x => V x / (q : ℝ)⁻¹ * f x)| ≤ ε * latGrad f +
        C₁ * ((1 + Real.log N + k) ^ 2 / ε + (1 + Real.log N + k) / ((q : ℝ)⁻¹ * N)) *
          latMass (q : ℝ)⁻¹ f)
    (h2 : ∀ f g : Site N → ℝ, SuppIn (latBox (0 : Site N) N N : Set (Site N)) f →
      SuppIn (latBox (0 : Site N) N N : Set (Site N)) g →
      |latPair (q : ℝ)⁻¹ f (fun x => V x / (q : ℝ)⁻¹ * g x)| ≤
        C₂ * ((q : ℝ)⁻¹ * N) * (1 + Real.log N + k) *
          (Real.sqrt (latGrad f + (((q : ℝ)⁻¹ * N) ^ 2)⁻¹ * latMass (q : ℝ)⁻¹ f) *
            Real.sqrt (latGrad g + (((q : ℝ)⁻¹ * N) ^ 2)⁻¹ * latMass (q : ℝ)⁻¹ g))) :
    (∀ x, |(V + wellShift (k ^ (0.04 : ℝ)) q z u s) x| ≤ k ^ 2) ∧
      FormOK (3 / 4) (k ^ 6 / 2) ((q : ℝ) ^ 2) (wellD q k)
        (wellX q k u (V + wellShift (k ^ (0.04 : ℝ)) q z u s)) ∧
      ∃ ψ, IsWitness (Real.exp (-k ^ (0.005 : ℝ))) ((q : ℝ) ^ 2) (wellD q k)
        (wellX q k u (V + wellShift (k ^ (0.04 : ℝ)) q z u s)) ψ := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨p1, -, p3, -, -⟩ := law_powers hk1 hu
  have hkL' := (abs_le.1 hkL).2
  have hkq : k ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
  have hv := law_shift_le (k ^ (0.04 : ℝ)) q z (u := u) hs
  set D := |u| + (k ^ (0.04 : ℝ)) ^ 2 + (Cw + 2) with hD
  have hDk : D ≤ 3 * k := by linarith
  have hv1 : ∀ x, |wellShift (k ^ (0.04 : ℝ)) q z u s x| ≤ 1 := fun x =>
    (hv x).trans ((div_le_one hq0).2 (hDk.trans hqk))
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have := h0 x
    have := hv1 x
    rw [Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have hlN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hτ0 : 0 ≤ 1 + Real.log N + k := by linarith
    refine law_form hq hN hk1 hkq hC₁.le hC₂.le hτ0 ?_ h1 h2 hv
    have hτ : 1 + Real.log N + k ≤ (A + 6) * k := by linarith
    set τ := 1 + Real.log N + k with hτd
    have hkk : k ≤ k ^ 2 := by nlinarith
    have t1 : τ ^ 2 ≤ (A + 6) ^ 2 * k ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hτ0 hτ 2
    have t2 : τ ≤ (A + 6) * k ^ 2 := hτ.trans (mul_le_mul_of_nonneg_left hkk (by linarith))
    have t3 : C₁ * (4 * τ ^ 2 + τ) ≤ C₁ * (4 * (A + 6) ^ 2 + (A + 6)) * k ^ 2 := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₁.le
      linarith
    have t4 : 17 * C₂ * τ ≤ 17 * C₂ * (A + 6) * k ^ 2 := by
      rw [mul_assoc _ (A + 6)]
      exact mul_le_mul_of_nonneg_left t2 (by positivity)
    have t5 : |Real.log q / (2 * Real.pi) - u| ≤ 1 + A * k + k := by
      have hpi := Real.pi_gt_three
      have h3 : Real.log q / (2 * Real.pi) ≤ 1 + A * k :=
        (div_le_self hlq.1 (by linarith)).trans hlq.2
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (div_nonneg hlq.1 (by positivity))]
      linarith
    have t6 : A * k ≤ A * k ^ 2 := mul_le_mul_of_nonneg_left hkk hA.le
    have t7 := mul_le_mul_of_nonneg_right hkS (sq_nonneg k)
    have t8 : k * k ^ 2 ≤ k ^ 6 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hk1 (by norm_num)
    linarith
  · obtain ⟨a, φ, χ, h, h3, h4⟩ := hV
    obtain ⟨ψ, w1, w2, w3, w4, w5⟩ := h.witness (u := u) hq hB.le h3 hz h4
    refine ⟨ψ, frame_witness hq hk1 hkq w1 w2 w3 w4 ?_ ?_⟩
    · have t1 : k ≤ k ^ 3 := le_self_pow₀ hk1 (by norm_num)
      have t2 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ hk1 (by norm_num)
      have t3 : k * k ^ 3 ≤ (k ^ 6) ^ 2 := by
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ hk1 (by norm_num)
      have t4 := mul_le_mul_of_nonneg_right hkB (by positivity : 0 ≤ k ^ 3)
      have t5 := mul_le_mul_of_nonneg_left t2 hB.le
      linarith
    · have e : (fun x => latLap (q : ℝ)⁻¹ ψ x + (Real.log q / (2 * Real.pi) - u -
          q * (V + wellShift (k ^ (0.04 : ℝ)) q z u s) x) * ψ x) = fun x =>
          latLap (q : ℝ)⁻¹ ψ x +
            (wellPot q (V + wellShift (k ^ (0.04 : ℝ)) q z u s) x - u) * ψ x := by
        funext x
        rw [wellPot]
        ring
      rw [e]
      refine w5.trans ?_
      set y := k ^ (0.005 : ℝ) with hy
      have y1 : y ≤ k ^ (0.012 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
      have y2 : 2 * y ≤ k ^ (0.03 : ℝ) := by
        have : k ^ (0.03 : ℝ) = k ^ (0.025 : ℝ) * y := by
          rw [hy, ← Real.rpow_add hk0]
          norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_right hk2 (Real.rpow_nonneg hk0.le _)
      have e1 : Real.exp (-k ^ (0.012 : ℝ)) ^ 2 ≤ Real.exp (-y) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) 2
      have e2 : Real.exp (-k ^ (0.03 : ℝ)) ≤ Real.exp (-y) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith
      have e3 := mul_le_mul_of_nonneg_right hk (sq_nonneg (Real.exp (-y)))
      linarith

/-- The tail of the maximum of the field on the core against `e^{-k}`. -/
private theorem law_max_size {A k : ℝ} {n : ℕ} (hn : 1 ≤ n) (hA : 0 < A)
    (hk : 10 * (A + 2) ≤ k) (hl : Real.log n ≤ 4 + A * k) :
    (n : ℝ) * n * (2 * Real.exp (-((k ^ 2 - 1) ^ 2 / 2))) ≤ Real.exp (-k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ Real.exp (4 + A * k) := (Real.log_le_iff_le_exp hn0).1 hl
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (n : ℝ) * n ≤ Real.exp (4 + A * k) * Real.exp (4 + A * k) :=
    mul_le_mul h1 h1 hn0.le (Real.exp_pos _).le
  have h4 : Real.exp (4 + A * k) * Real.exp (4 + A * k) *
      (Real.exp 1 * Real.exp (-((k ^ 2 - 1) ^ 2 / 2))) =
        Real.exp (9 + 2 * (A * k) - (k ^ 2 - 1) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  refine (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity)
    (by positivity)).trans ?_
  rw [h4]
  refine Real.exp_le_exp.2 ?_
  have hk20 : 20 ≤ k := by linarith
  have h5 : A * k ≤ k * k / 10 := by nlinarith
  have h6 : 400 ≤ k ^ 2 := by nlinarith
  have h7 : 399 * (k ^ 2 - 1) ≤ (k ^ 2 - 1) ^ 2 := by nlinarith
  nlinarith

/-- The four losses of §60.3 [ss:well:3] against the success mass `w = c k⁻³ ε / L`: the tests, the
field with (60.1) [disp:well:1], and the cut of the likelihood. -/
private theorem law_losses {Ct L c k ε S n : ℝ} (hL : 1 ≤ L) (hc : 0 < c)
    (hk : 1 ≤ k) (hε : 0 < ε) (hn : n ≤ Ct * k ^ (41 : ℝ)) (hkT : 192 * Ct * L / c ≤ k)
    (hS : k ^ (0.3 : ℝ) ≤ S)
    (hexp : Real.exp (-k ^ (0.3 : ℝ)) ≤ c * k ^ (-3 : ℝ) * ε / L / 16) :
    n * (12 * ε * (2 * k ^ (-100 : ℝ))) + 3 * Real.exp (-k) +
      Real.exp (-((54 * L ^ 2 * S - 27 * L ^ 2 * S / 2) ^ 2 / (2 * (27 * L ^ 2 * S)))) ≤
        c * k ^ (-3 : ℝ) * ε / L / 2 := by
  have hk0 : 0 < k := by linarith
  have hL0 : 0 < L := by linarith
  have hk3 : 0 < k ^ (0.3 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hS0 : 0 < S := hk3.trans_le hS
  set w := c * k ^ (-3 : ℝ) * ε / L with hw
  have hw0 : 0 < w := by positivity
  have l1 : n * (12 * ε * (2 * k ^ (-100 : ℝ))) ≤ w / 8 := by
    have h1 := mul_le_mul_of_nonneg_right hn
      (by positivity : 0 ≤ 12 * ε * (2 * k ^ (-100 : ℝ)))
    have h2 : k ^ (41 : ℝ) * k ^ (-100 : ℝ) = k ^ (-3 : ℝ) * k ^ (-56 : ℝ) := by
      rw [← Real.rpow_add hk0, ← Real.rpow_add hk0]
      norm_num
    have h3 : k * k ^ (-56 : ℝ) ≤ 1 := by
      rw [← Real.rpow_one_add' hk0.le (by norm_num)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
    have h4 : 192 * Ct * L ≤ k * c := (div_le_iff₀ hc).1 hkT
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ k ^ (-56 : ℝ))
    have h6 : 24 * Ct * k ^ (-56 : ℝ) ≤ c / L / 8 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h3 hc.le
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ k ^ (-3 : ℝ) * ε)
    have h8 : Ct * k ^ (41 : ℝ) * (12 * ε * (2 * k ^ (-100 : ℝ))) =
        24 * Ct * k ^ (-56 : ℝ) * (k ^ (-3 : ℝ) * ε) := by
      linear_combination 24 * Ct * ε * h2
    have h9 : c / L / 8 * (k ^ (-3 : ℝ) * ε) = w / 8 := by
      rw [hw]
      ring
    linarith
  have l2 : Real.exp (-k) ≤ w / 16 := by
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans hexp
    have := Real.rpow_le_rpow_of_exponent_le hk (show (0.3 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have l3 : Real.exp (-((54 * L ^ 2 * S - 27 * L ^ 2 * S / 2) ^ 2 /
      (2 * (27 * L ^ 2 * S)))) ≤ w / 16 := by
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans hexp
    have h1 : (54 * L ^ 2 * S - 27 * L ^ 2 * S / 2) ^ 2 / (2 * (27 * L ^ 2 * S)) =
        243 / 8 * L ^ 2 * S := by
      field_simp
      ring
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ 243 / 8 * L ^ 2 by nlinarith) hS0.le
    linarith
  linarith

/-- The powers of the mask: its mass for a trial state, and the translation on it. -/
private theorem law_mask_size {B L u a k : ℝ} (hk : 32 ≤ k) (hkB : 4 + 4 * B ≤ k)
    (hkL : L ^ 2 ≤ k) (hu : |u| ≤ k ^ (0.4 : ℝ)) (ha0 : 0 ≤ a)
    (ha : a ≤ k ^ (-61 : ℝ)) :
    B * k ^ 3 * a ≤ 1 / 2 ∧ 3 * (u ^ 2 + (k ^ (0.04 : ℝ)) ^ 4 + L ^ 2) * a ≤ 1 := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  obtain ⟨-, p2, -, p4, p5⟩ := law_powers hk1 hu
  have hk61 : k ^ 4 * k ^ (-61 : ℝ) ≤ 1 := by
    rw [← Real.rpow_natCast k 4, ← Real.rpow_add hk0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  have hk4 := (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ k ^ 4)).trans hk61
  constructor
  · have h2 := mul_le_mul_of_nonneg_right (show 2 * B ≤ k by linarith)
      (by positivity : 0 ≤ k ^ 3 * a)
    have h3 : k * (k ^ 3 * a) = k ^ 4 * a := by ring
    linarith
  · refine (mul_le_mul_of_nonneg_right ?_ ha0).trans hk4
    have h2 : (32 : ℝ) ^ 3 ≤ k ^ 3 := pow_le_pow_left₀ (by norm_num) hk 3
    have h3 := mul_le_mul_of_nonneg_left h2 hk0.le
    have h4 : k * k ^ 3 = k ^ 4 := by ring
    linarith

/-- The translated fields with all tests, the bound of the maximum, the form bounds and a witness
form a measurable set. -/
private theorem law_good_measurable {Υ T : Type} [MeasurableSpace Υ] [Finite T] (q : ℕ) (k u : ℝ)
    (hh : 0 < packH ((q : ℝ) ^ 2) (wellD q k)) {test : T → Set ((Site N → ℝ) × Υ)}
    (htest : ∀ a, MeasurableSet (test a)) (t : ℝ) :
    MeasurableSet {w : (Site N → ℝ) × Υ | (∀ a, w ∈ test a) ∧ (∀ x, |w.1 x| ≤ k ^ 2) ∧
      FormOK (3 / 4) (k ^ 6 / 2) ((q : ℝ) ^ 2) (wellD q k) (wellX q k u w.1) ∧
      ∃ ψ, IsWitness t ((q : ℝ) ^ 2) (wellD q k) (wellX q k u w.1) ψ} := by
  have hX : Continuous fun V : Site N → ℝ => wellX q k u V := by
    unfold wellX
    fun_prop
  have hXm : Measurable fun w : (Site N → ℝ) × Υ => wellX q k u w.1 :=
    hX.measurable.comp measurable_fst
  have h1 : MeasurableSet {w : (Site N → ℝ) × Υ | ∀ a, w ∈ test a} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter htest
  have h2 : MeasurableSet {w : (Site N → ℝ) × Υ | ∀ x, |w.1 x| ≤ k ^ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => measurableSet_le (by fun_prop) measurable_const
  exact h1.inter (h2.inter ((hXm (law_form_closed _ _ _ _).measurableSet).inter
    (hXm (law_witness_closed t hh).measurableSet)))

/-- The claim of §60 on a core of side `16 q + 1`, from the success probability at the site `z` and
the sizes of `k`. -/
private theorem law_main {Cw C₁ C₂ A B c Ct k u : ℝ} {q : ℕ} {z : Site N} (hCw : 1 ≤ Cw)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (hf₁ : ∀ (N : ℕ) [NeZero N] (a : Site N) (m : ℕ) (h p : ℝ), 1 ≤ m → m ≤ N → 0 < h → 1 ≤ p →
      stdGauss (Site N) {V | ¬ ∀ (f : Site N → ℝ) (ε : ℝ),
        SuppIn (latBox a m m : Set (Site N)) f → 0 < ε →
        |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f +
          C₁ * ((1 + Real.log m + p) ^ 2 / ε + (1 + Real.log m + p) / (h * m)) * latMass h f} ≤
        ENNReal.ofReal (Real.exp (-p)))
    (hf₂ : ∀ (N : ℕ) [NeZero N] (a : Site N) (m : ℕ) (h p : ℝ), 1 ≤ m → m ≤ N → 0 < h → 1 ≤ p →
      stdGauss (Site N) {V | ¬ ∀ f g : Site N → ℝ, SuppIn (latBox a m m : Set (Site N)) f →
        SuppIn (latBox a m m : Set (Site N)) g →
        |latPair h f (fun x => V x / h * g x)| ≤ C₂ * (h * m) * (1 + Real.log m + p) *
          (Real.sqrt (latGrad f + ((h * m) ^ 2)⁻¹ * latMass h f) *
            Real.sqrt (latGrad g + ((h * m) ^ 2)⁻¹ * latMass h g))} ≤
        ENNReal.ofReal (Real.exp (-p)))
    (hq : 1 ≤ q) (hqk : 3 * k ≤ q) (hN : N = 16 * q + 1)
    (hlq : 0 ≤ Real.log q ∧ Real.log q ≤ 1 + A * k) (hlN : Real.log N ≤ 4 + A * k)
    (hz : 20 * torusDist 0 z ≤ 9 * q)
    (hsucc : ENNReal.ofReal (c * k ^ (-3 : ℝ)) ≤ stdGauss (Site N)
      {V | ∃ a φ χ, IsTrial Cw B k q z V a φ χ ∧ 1 / 2 ≤ |φ 0|})
    (hk : 32 ≤ k) (hk2 : 2 ≤ k ^ (0.025 : ℝ)) (hkA : 10 * (A + 2) ≤ k)
    (hkL : (Cw + 2) ^ 2 ≤ k) (hkB : 4 + 4 * B ≤ k)
    (hkS : 2 * (C₁ * (4 * (A + 6) ^ 2 + (A + 6)) + 17 * C₂ * (A + 6) + A + 6) ≤ k)
    (hkT : 192 * Ct * (Cw + 2) / c ≤ k)
    (hexp : Real.exp (-k ^ (0.3 : ℝ)) ≤
      c * k ^ (-3 : ℝ) * Real.exp (-k ^ (0.012 : ℝ)) / (Cw + 2) / 16)
    (hu : |u| ≤ k ^ (0.4 : ℝ)) (mask : Finset (Site N))
    (hmask : ((q : ℝ)⁻¹) ^ 2 * mask.card ≤ k ^ (-61 : ℝ))
    {Υ T : Type} [MeasurableSpace Υ] (π : Measure Υ) [IsProbabilityMeasure π] [Fintype T]
    {test : T → Set ((Site N → ℝ) × Υ)} (hcard : (Fintype.card T : ℝ) ≤ Ct * k ^ (41 : ℝ))
    (htest : ∀ a, MeasurableSet (test a))
    (hdep : ∀ a X X' Y, (∀ x ∈ mask, X x = X' x) → ((X, Y) ∈ test a ↔ (X', Y) ∈ test a))
    (hfail : ∀ a, ((stdGauss (Site N)).prod π) (test a)ᶜ ≤ ENNReal.ofReal (k ^ (-200 : ℝ))) :
    ∃ β : Measure ((Site N → ℝ) × Υ), IsProbabilityMeasure β ∧
      β ≤ ENNReal.ofReal
          (Real.exp ((54 * (Cw + 2) ^ 2 + 1) * (1 + u ^ 2 + k ^ (0.3 : ℝ)))) •
          (stdGauss (Site N)).prod π ∧
      ∀ᵐ w ∂β, (∀ a, w ∈ test a) ∧ (∀ x, |w.1 x| ≤ k ^ 2) ∧
        FormOK (3 / 4) (k ^ 6 / 2) ((q : ℝ) ^ 2) (wellD q k) (wellX q k u w.1) ∧
        ∃ ψ, IsWitness (Real.exp (-k ^ (0.005 : ℝ))) ((q : ℝ) ^ 2) (wellD q k)
          (wellX q k u w.1) ψ := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set L := Cw + 2 with hL
  have hL3 : 3 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLk : |L| ≤ k := by
    rw [abs_of_pos hL0]
    nlinarith
  obtain ⟨-, -, -, p4, -⟩ := law_powers hk1 hu
  obtain ⟨hmaskB, hmaskv⟩ := law_mask_size hk hkB hkL hu (by positivity) hmask
  set S := 1 + u ^ 2 + k ^ (0.3 : ℝ) with hS
  have hSk : k ^ (0.3 : ℝ) ≤ S := by
    rw [hS]
    linarith [sq_nonneg u]
  have hS0 : 0 < S := (Real.rpow_pos_of_pos hk0 _).trans_le hSk
  set m := k ^ (0.04 : ℝ) with hm
  have hsq : ∀ s, |s| ≤ L → ∑ x, wellShift m q z u s x ^ 2 ≤ 27 * L ^ 2 * S := fun s hs => by
    refine (wellShift_sq hq hs (by linarith) z).1.trans ?_
    rw [← hL]
    have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ L ^ 2 by nlinarith)
      (show 0 ≤ u ^ 2 + k ^ (0.3 : ℝ) by positivity)
    rw [hS]
    linarith
  set ε := Real.exp (-k ^ (0.012 : ℝ)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hmass := tuned_mass hq (by linarith) hε0 hε1 z hsucc
  rw [← hL] at hmass
  obtain ⟨Bad, hBad, hgood⟩ := law_bad (N := N) hf₁ hf₂ (k := k) (h := (q : ℝ)⁻¹)
    (by linarith) (by positivity)
    (law_max_size (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) hA hkA hlN)
  have hp200 : k ^ (-200 : ℝ) = (k ^ (-100 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hk0.le]
    norm_num
  rw [hp200] at hfail
  have hl : 27 * L ^ 2 * S / 2 ≤ 54 * L ^ 2 * S := by
    have : 0 < L ^ 2 * S := by positivity
    linarith
  obtain ⟨β, b1, b2, b3⟩ := law_select π (law_shift_measurable m q z u) hL0
    (by positivity) (by positivity) (by positivity) (by positivity) hl
    (law_tuned_closed Cw B k ε hq z).measurableSet hmass htest
    (fun a s hs => law_test_loss π hq hε0.le (by positivity) z mask hmaskB (htest a) (hdep a)
      (hfail a) s (((wellShift_sq hq hs (by linarith) z).2 mask).trans hmaskv)) hBad hsq
    (law_losses (by linarith) hc hk1 hε0 hcard hkT hSk hexp)
  refine ⟨β, b1, b2.trans (Measure.le_iff.2 fun s _ => ?_), ?_⟩
  · rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [div_le_iff₀ (by positivity)]
    have h1 : Real.exp (-S) ≤ c * k ^ (-3 : ℝ) * ε / L / 2 := by
      have h2 := (Real.exp_le_exp.2 (neg_le_neg hSk)).trans hexp
      have h3 : 0 < c * k ^ (-3 : ℝ) * ε / L := by positivity
      linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    congr 1
    ring
  · have hkq : k ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
    have hh : 0 < packH ((q : ℝ) ^ 2) (wellD q k) := by
      rw [(frame_size hq hk0 hkq).2.1]
      positivity
    refine mem_ae_iff.2 (b3 _ (law_good_measurable q k u hh htest _) fun X Y s h1 h2 h3 h4 => ?_)
    obtain ⟨g1, g2, g3⟩ := hgood X h3
    exact ⟨h2, law_good hA hB hC₁ hC₂ hq hqk hN hlq hlN hz hk hk2 hLk hkS hkB hu h4 h1 g1 g2 g3⟩

/-- The claim of §60, for `|u| ≤ k^{0.4}`: for every mask `F` of area at most `k^{-60}` in the mesh
`η = h √k` and every family of at most `Ct k^41` tests on the mask and the labels, each of failure
at most `k^{-200}` under the prior, there is a law `β` of the core and of the labels with density at
most `exp (C (1 + u² + k^{0.3}))`, carried by all tests, by `|V| ≤ k²`, by the form bounds and by a
witness of (45.2) [eq:P42] at size `k`. The constant `C` precedes `A` and `Ct`. -/
theorem well_law : ∃ C : ℝ, 0 < C ∧ ∀ A Ct : ℝ, 0 < A → 0 < Ct → ∃ k₀ : ℝ, ∀ k u : ℝ, k₀ ≤ k →
    |u| ≤ k ^ (0.4 : ℝ) →
    let q := meshInv A k
    let M := (q : ℝ) ^ 2
    ∀ mask : Finset (Site (coreSide M)),
      packH M (wellD q k) ^ 2 * mask.card ≤ k ^ (-60 : ℝ) →
    ∀ (Υ : Type) [MeasurableSpace Υ] (π : Measure Υ) [IsProbabilityMeasure π]
      (T : Type) [Fintype T] (test : T → Set ((Site (coreSide M) → ℝ) × Υ)),
      (Fintype.card T : ℝ) ≤ Ct * k ^ (41 : ℝ) → (∀ a, MeasurableSet (test a)) →
      (∀ a X X' Y, (∀ x ∈ mask, X x = X' x) → ((X, Y) ∈ test a ↔ (X', Y) ∈ test a)) →
      (∀ a, ((stdGauss (Site (coreSide M))).prod π) (test a)ᶜ ≤
        ENNReal.ofReal (k ^ (-200 : ℝ))) →
      ∃ β : Measure ((Site (coreSide M) → ℝ) × Υ), IsProbabilityMeasure β ∧
        β ≤ ENNReal.ofReal (Real.exp (C * (1 + u ^ 2 + k ^ (0.3 : ℝ)))) •
            (stdGauss (Site (coreSide M))).prod π ∧
        ∀ᵐ w ∂β, (∀ a, w ∈ test a) ∧ (∀ x, |w.1 x| ≤ k ^ 2) ∧
          FormOK (3 / 4) (k ^ 6 / 2) M (wellD q k) (wellX q k u w.1) ∧
          ∃ ψ, IsWitness (Real.exp (-k ^ (0.005 : ℝ))) M (wellD q k) (wellX q k u w.1) ψ := by
  obtain ⟨Cw, hCw, hsite⟩ := trial_site
  obtain ⟨C₁, hC₁, hf₁⟩ := crude_form
  obtain ⟨C₂, hC₂, hf₂⟩ := crude_form_side
  refine ⟨54 * (Cw + 2) ^ 2 + 1, by positivity, fun A Ct hA hCt => ?_⟩
  obtain ⟨B, c, k₁, hB, hc, hsite⟩ := hsite A hA
  set G := 2 * (C₁ * (4 * (A + 6) ^ 2 + (A + 6)) + 17 * C₂ * (A + 6) + A + 6) with hG
  have hG0 : 0 < G := by positivity
  have hT0 : 0 < 192 * Ct * (Cw + 2) / c := by positivity
  have hA2 : 0 < 6 / A ^ 2 := by positivity
  have hL2 : 0 < (Cw + 2) ^ 2 := by positivity
  obtain ⟨k₂, hlarge⟩ := law_large hc (show 0 < Cw + 2 by linarith)
    (32 + 10 * (A + 2) + (Cw + 2) ^ 2 + (4 + 4 * B) + G + 192 * Ct * (Cw + 2) / c + 6 / A ^ 2)
  refine ⟨max k₁ k₂, fun k u hk hu => ?_⟩
  intro q M mask hmask Υ _ π _ T _ test hcard htest hdep hfail
  obtain ⟨hkM, hk1, hk025, hexp⟩ := hlarge k ((le_max_right _ _).trans hk)
  have hk0 : 0 < k := by linarith
  obtain ⟨hq, hqk, hlq0, hlq1, hlN⟩ := law_mesh hA hk1 (by linarith)
  have hq1 : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast hq
  have hkq : k ≤ 4 * (meshInv A k : ℝ) ^ 2 := by nlinarith
  obtain ⟨-, hH, hN⟩ := frame_size hq hk0 hkq
  rw [← hN] at hlN
  obtain ⟨z, hz, hsucc⟩ := hsite k (coreSide ((meshInv A k : ℝ) ^ 2)) ((le_max_left _ _).trans hk)
    (by omega)
  have harea : ((meshInv A k : ℝ)⁻¹) ^ 2 * mask.card ≤ k ^ (-61 : ℝ) := by
    have h1 : (Real.sqrt k / (meshInv A k : ℝ)) ^ 2 * mask.card ≤ k ^ (-60 : ℝ) := hH ▸ hmask
    rw [div_pow, Real.sq_sqrt hk0.le] at h1
    have e : k ^ (-61 : ℝ) = k⁻¹ * k ^ (-60 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hk0]
      norm_num
    rw [e]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
    field_simp
  exact law_main hCw hC₁ hC₂ hA hB hc hf₁ hf₂ hq hqk hN ⟨hlq0, hlq1⟩ hlN hz hsucc (by linarith)
    hk025 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hexp hu mask harea
    π hcard htest hdep hfail

end AndersonEdge.Well
