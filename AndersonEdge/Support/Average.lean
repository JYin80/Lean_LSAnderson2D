module

public import AndersonEdge.Gap.Main
public import AndersonEdge.Support.Local
public import AndersonEdge.Support.Match
public import AndersonEdge.Volume.Couple
public import Mathlib.Probability.ConditionalProbability

/-!
# The average over the tuning variable

The energy of the trial state is moved to `v` by a uniform variable `z` that is independent of the
field. The failures are estimated for each fixed `z`; the mixture estimate then gives the lower
bound for the centered event in the original law, §71.4 [ss:support:4].
-/

@[expose] public section

open AndersonEdge.Packet AndersonEdge.Well MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The ground energy of `latLap h + P` on `D`. -/
def groundLevel (h : ℝ) (D : Set (Site l)) (P : Site l → ℝ) : ℝ :=
  Classical.epsilon fun a => ∃ φ, IsGround h D P a φ

/-! ### The ground energy -/

/-- The form at a ground state is the ground energy. -/
private lemma average_ground_form {h a : ℝ} {D : Set (Site l)} {P φ : Site l → ℝ}
    (H : IsGround h D P a φ) : potForm h P φ = a := by
  have : potForm h P φ = a * latMass h φ := by
    unfold potForm latPair latMass
    rw [mul_left_comm a, Finset.mul_sum Finset.univ _ a]
    refine congrArg (h ^ 2 * ·) (Finset.sum_congr rfl fun x _ => ?_)
    by_cases hx : x ∈ D
    · linear_combination φ x * H.eqn x hx
    · rw [H.supp x hx]; ring
  rw [this, H.norm, mul_one]

/-- The minimum for `P`, tested with the ground state for `P'`. -/
private lemma average_low {h a a' t : ℝ} {D : Set (Site l)} {P P' φ φ' : Site l → ℝ}
    (hφ : IsGround h D P a φ) (hφ' : IsGround h D P' a' φ') (hP : ∀ x, |P x - P' x| ≤ t) :
    a ≤ a' + t := by
  have k1 := hφ.min φ' hφ'.supp
  rw [hφ'.norm, mul_one] at k1
  have k2 : potForm h P φ' = potForm h P' φ' + h ^ 2 * ∑ x, (P x - P' x) * φ' x ^ 2 := by
    unfold potForm latPair
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (h ^ 2 * ·) (Finset.sum_congr rfl fun x _ => by ring)
  have k3 : h ^ 2 * ∑ x, (P x - P' x) * φ' x ^ 2 ≤ t := by
    calc _ ≤ h ^ 2 * ∑ x, t * φ' x ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hP x)) (sq_nonneg _)) (sq_nonneg h)
      _ = t * latMass h φ' := by unfold latMass; rw [← Finset.mul_sum]; ring
      _ = t := by rw [hφ'.norm, mul_one]
  rw [average_ground_form hφ'] at k2
  linarith

/-- The ground energy is attained, is unique and has Lipschitz constant one in the potential. -/
theorem groundLevel_spec {h : ℝ} (hh : 0 < h) {D : Set (Site l)} (hD : D.Nonempty) :
    (∀ P, ∃ φ, IsGround h D P (groundLevel h D P) φ) ∧
      (∀ P a φ, IsGround h D P a φ → a = groundLevel h D P) ∧
        ∀ (P P' : Site l → ℝ) (t : ℝ), (∀ x, |P x - P' x| ≤ t) →
          |groundLevel h D P - groundLevel h D P'| ≤ t := by
  have h1 : ∀ P, ∃ φ, IsGround h D P (groundLevel h D P) φ := fun P =>
    Classical.epsilon_spec (exists_ground hh hD P)
  refine ⟨h1, fun P a φ hφ => ?_, fun P P' t hP => ?_⟩
  · obtain ⟨φ', hφ'⟩ := h1 P
    have z : ∀ x, |P x - P x| ≤ 0 := fun x => by simp
    have b1 := average_low hφ hφ' z
    have b2 := average_low hφ' hφ z
    linarith
  · obtain ⟨φ, hφ⟩ := h1 P
    obtain ⟨φ', hφ'⟩ := h1 P'
    have b1 := average_low hφ hφ' hP
    have b2 := average_low hφ' hφ fun x => by rw [abs_sub_comm]; exact hP x
    exact abs_le.2 ⟨by linarith, by linarith⟩

omit [NeZero l] in
/-- The square about `p` contains `p`. -/
private lemma average_ne (p : Site l) (n : ℕ) : (boxSet p n).Nonempty :=
  ⟨p, by simp [boxSet, torusDist, cyclicDist]⟩

/-- The ground energy of the potential with the barrier is continuous in the field. -/
private lemma average_cont {h : ℝ} (hh : 0 < h) (b d m : ℝ) (p : Site l) (n : ℕ) :
    Continuous fun U : Site l → ℝ => groundLevel h (boxSet p n) (trialPot h b d m p U) := by
  refine (LipschitzWith.of_dist_le_mul (K := (1 / h).toNNReal) fun U U' => ?_).continuous
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  refine (groundLevel_spec hh (average_ne p n)).2.2 _ _ _ fun x => ?_
  have e : trialPot h b d m p U x - trialPot h b d m p U' x = -((U x - U' x) * (1 / h)) := by
    unfold trialPot latPot; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / h), mul_comm, ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist U U' x) (by positivity)

/-! ### The uniform variable -/

/-- The uniform law on `[-z₀, z₀]` is a probability measure. -/
private lemma average_isProb {z₀ : ℝ} (hz₀ : 0 < z₀) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Icc (-z₀) z₀)) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc, Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

/-- The probability of a window of half length `w` inside `[-z₀, z₀]`. -/
private lemma average_window {z₀ c w : ℝ} (hz₀ : 0 < z₀) (hc : |c| + w ≤ z₀) :
    ProbabilityTheory.cond volume (Set.Icc (-z₀) z₀) {z | |z - c| ≤ w} =
      ENNReal.ofReal (w / z₀) := by
  have e : {z : ℝ | |z - c| ≤ w} = Set.Icc (c - w) (c + w) := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have hc' := abs_le.1 (show |c| ≤ z₀ - w by linarith)
  rw [ProbabilityTheory.cond_apply measurableSet_Icc, e, Set.inter_eq_right.2
    (Set.Icc_subset_Icc (by linarith [hc'.1]) (by linarith [hc'.2])), Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by
      rw [inv_nonneg]; linarith)]
  congr 1
  field_simp
  ring

/-- The event that `z` moves the energy `a` into the window has probability at least
`q / (10 z₀ R)` in the product law. -/
private lemma average_prod {S : Set (Site l → ℝ)} (hSm : MeasurableSet S) {a : (Site l → ℝ) → ℝ}
    (ha : Continuous a) {A v q R z₀ : ℝ} (hR : 20 ≤ R) (hq : 0 < q) (hA : 0 ≤ A)
    (hz₀ : z₀ = |v| + A + 2) (hS : ∀ U ∈ S, |a U| ≤ A) (hSq : ENNReal.ofReal q ≤ noiseLaw l S) :
    ENNReal.ofReal (q / (10 * z₀) / R) ≤
      ∫⁻ z, noiseLaw l {U | U ∈ S ∧ |a U + z - v| ≤ 1 / (10 * R)}
        ∂ProbabilityTheory.cond volume (Set.Icc (-z₀) z₀) := by
  have hz : 0 < z₀ := by rw [hz₀]; positivity
  have := average_isProb hz
  have : IsProbabilityMeasure (noiseLaw l) := by unfold noiseLaw; infer_instance
  set π := ProbabilityTheory.cond volume (Set.Icc (-z₀) z₀) with hπ
  set T : Set (ℝ × (Site l → ℝ)) := {w | w.2 ∈ S ∧ |a w.2 + w.1 - v| ≤ 1 / (10 * R)} with hT
  have hTm : MeasurableSet T := (hSm.preimage measurable_snd).inter
    (measurableSet_le (_root_.continuous_abs.measurable.comp (((ha.measurable.comp
      measurable_snd).add measurable_fst).sub_const v)) measurable_const)
  have e : ∫⁻ z, noiseLaw l {U | U ∈ S ∧ |a U + z - v| ≤ 1 / (10 * R)} ∂π =
      (π.prod (noiseLaw l)) T := by
    rw [Measure.prod_apply hTm]
    refine lintegral_congr fun z => congrArg (noiseLaw l) ?_
    ext U
    simp only [hT, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [e, Measure.prod_apply_symm hTm]
  calc _ = ENNReal.ofReal (1 / (10 * R) / z₀) * ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    _ ≤ ENNReal.ofReal (1 / (10 * R) / z₀) * noiseLaw l S := by gcongr
    _ = ∫⁻ U, S.indicator (fun _ => ENNReal.ofReal (1 / (10 * R) / z₀)) U ∂noiseLaw l := by
        rw [lintegral_indicator_const hSm]
    _ ≤ _ := by
        refine lintegral_mono fun U => ?_
        by_cases hU : U ∈ S
        · have e1 : (fun z => (z, U)) ⁻¹' T = {z | |z - (v - a U)| ≤ 1 / (10 * R)} := by
            ext z
            have : a U + z - v = z - (v - a U) := by ring
            simp only [hT, Set.mem_preimage, Set.mem_ofPred_eq, hU, true_and, this]
          have k1 := hS U hU
          have k2 : 1 / (10 * R) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          have k3 := abs_sub v (a U)
          rw [Set.indicator_of_mem hU, e1, hπ, average_window hz (by linarith)]
        · rw [Set.indicator_of_notMem hU]; exact zero_le

/-- An error that is bounded for each fixed `z` is subtracted from the average. -/
private lemma average_sub {z₀ c e : ℝ} (hz₀ : 0 < z₀) (he : 0 ≤ e) {f g : ℝ → ℝ≥0∞}
    (hf : ENNReal.ofReal c ≤ ∫⁻ z, f z ∂ProbabilityTheory.cond volume (Set.Icc (-z₀) z₀))
    (hfg : ∀ z ∈ Set.Icc (-z₀) z₀, f z ≤ g z + ENNReal.ofReal e) :
    ENNReal.ofReal (c - e) ≤ ∫⁻ z, g z ∂ProbabilityTheory.cond volume (Set.Icc (-z₀) z₀) := by
  have := average_isProb hz₀
  rw [ENNReal.ofReal_sub _ he, tsub_le_iff_right]
  refine hf.trans ((lintegral_mono_ae
    (ProbabilityTheory.ae_cond_of_forall_mem measurableSet_Icc hfg)).trans (le_of_eq ?_))
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-! ### The constants -/

/-- The square of the logarithm is small against `R`. -/
private lemma average_log (K : ℝ) : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → K * Real.log R ^ 2 ≤ R := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show (0 : ℝ) < (|K| + 1)⁻¹ by positivity)
  obtain ⟨R₀, h⟩ := Filter.eventually_atTop.1 h
  refine ⟨max R₀ 0, fun R hR => ?_⟩
  have h1 := h R ((le_max_left _ _).trans hR)
  have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
  rw [id, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hR0, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at h1
  nlinarith [le_abs_self K, sq_nonneg (Real.log R)]

/-- Half of the main term is kept after the failures are subtracted. -/
private lemma average_half {q z₀ C R : ℝ} (hq : 0 < q) (hz₀ : 0 < z₀) (hR : 0 < R)
    (h : 20 * z₀ * C / q ≤ R) :
    q / (20 * z₀) / R ≤ q / (10 * z₀) / R - C * R ^ (-2 : ℝ) := by
  have h6 : C * R ^ (-2 : ℝ) ≤ q / (20 * z₀) / R := by
    rw [div_le_iff₀ hq] at h
    rw [Real.rpow_neg hR.le, Real.rpow_two, ← div_eq_mul_inv, div_div, div_le_div_iff₀
      (by positivity) (by positivity)]
    nlinarith
  have h7 : q / (10 * z₀) / R = q / (20 * z₀) / R + q / (20 * z₀) / R := by field_simp; ring
  linarith

/-- The square of scaled half side `d + 4` fits into the torus and into the range of the local
event. -/
private lemma average_side {h d : ℝ} {k : ℕ} (hh : 0 < h) (hh1 : h ≤ 1) (hd : 0 < d)
    (hk : 2 * d + 9 ≤ k * h) : 2 * ⌊(d + 4) / h⌋₊ + 1 ≤ k ∧
      ((2 * ⌊(d + 4) / h⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * d + 9) * formLen h := by
  have hM : (⌊(d + 4) / h⌋₊ : ℝ) * h ≤ d + 4 :=
    (le_div_iff₀ hh).1 (Nat.floor_le (by positivity))
  constructor
  · have : ((2 * ⌊(d + 4) / h⌋₊ + 1 : ℕ) : ℝ) * h ≤ k * h := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_right this hh
  · have f1 : 1 / h ≤ formLen h := Nat.le_ceil _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left f1 (by positivity))
    rw [mul_one_div, le_div_iff₀ hh]
    push_cast
    linarith

/-- The size of `W_z` for `|z| ≤ z₀` and `|b| ≤ β`. -/
private lemma average_size {z b z₀ β A₁ L : ℝ} (hz : |z| ≤ z₀) (hb : |b| ≤ β) (hL : 1 ≤ L) :
    |z| + |b| + (A₁ * L) ^ 2 ≤ (z₀ + β + A₁ ^ 2) * L ^ 2 := by
  have : 1 ≤ L ^ 2 := one_le_pow₀ hL
  nlinarith [abs_nonneg z, abs_nonneg b]

/-! ### The estimate for one value of the tuning variable -/

/-- For one fixed `z` the failures of the gap, of the patches and of the scalar bound have
probability at most `C R⁻²`, §71.4 [ss:support:4]. -/
private lemma average_fixed {h R d b m z B₀ G Cg Cp : ℝ} (hGR : GapRange h R R l)
    (hs : R ≤ l * h) (hd : 0 < d) (hL : 4 ≤ Real.log R) (hCg : 0 < Cg) (hCp : 0 < Cp)
    (hB : |z| + |b| + m ^ 2 ≤ B₀) (hBR : (2 * d + 9) ^ 2 * B₀ ≤ R)
    (b1 : ∀ Z : Site l → ℝ, (∀ x, |Z x| ≤ R) →
      noiseLaw l {V | LowGap (gapK_isHermitian 1 h Z V) R (R ^ (-G))} ≤
        ENNReal.ofReal (Cg * R ^ (-5 : ℝ)))
    (b2 : noiseLaw l {V | ¬PatchBound h R V} ≤ ENNReal.ofReal (Cp * R ^ (-5 : ℝ)))
    {F E : Set (Site l → ℝ)}
    (hF : ∀ U ∈ F, (∀ x, FormGE (scaledK 1 h 0 U) (R ^ 2) (tball x ⌈1 / h⌉₊)) →
      ¬LowGap (gapK_isHermitian 1 h (trialDiag h b d m z 0) U) R (R ^ (-G)) →
        |centreScalar h (trialDiag h b d m z 0) U| ≤ 2 * Real.log R / R → U ∈ E) :
    noiseLaw l F ≤ noiseLaw l E + ENNReal.ofReal ((Cg + Cp + 2) * R ^ (-2 : ℝ)) := by
  have hR20 := hGR.R_ge
  have hR0 : 0 < R := by linarith
  obtain ⟨w1, w2, -⟩ := trialDiag_bounds hGR.h_pos hGR.h_le hd hB (0 : Site l)
  set W := trialDiag h b d m z (0 : Site l) with hW
  have hB0 : 0 ≤ B₀ := le_trans (by positivity) hB
  have hWR : ∀ x, |W x| ≤ R := fun x => (w1 x).trans
    ((le_mul_of_one_le_left hB0 (one_le_pow₀ (by linarith))).trans hBR)
  have hmean : |(∑ x, W x) / (l : ℝ) ^ 2| ≤ 2 * Real.log R / R / 2 := by
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ 2)]
    refine ((div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
      w2).trans ?_
    calc _ ≤ R / R ^ 2 := by gcongr
      _ = 1 / R := by field_simp
      _ ≤ 2 * Real.log R / R / 2 := by rw [div_right_comm]; gcongr; linarith
  have b3 := centreScalar_tail hGR.h_pos (by positivity : 0 < 2 * Real.log R / R) W hmean
  have hsub : F ⊆ ((E ∪ {V | LowGap (gapK_isHermitian 1 h W V) R (R ^ (-G))}) ∪
      {V | ¬PatchBound h R V}) ∪ {U | 2 * Real.log R / R < |centreScalar h W U|} := by
    intro U hU
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hcon
    exact c1 (hF U hU (patch_formGE hGR (Or.inl rfl) (not_not.1 c3)) c2 (not_lt.1 c4))
  have p1 : R ^ (-5 : ℝ) ≤ R ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
    (by norm_num)
  have p2 : Real.exp (-((l * h * (2 * Real.log R / R)) ^ 2 / 8)) ≤ R ^ (-2 : ℝ) := by
    rw [Real.rpow_def_of_pos hR0]
    refine Real.exp_le_exp.2 ?_
    have : 2 * Real.log R ≤ l * h * (2 * Real.log R / R) := by
      rw [mul_div_assoc', le_div_iff₀ hR0]; nlinarith
    nlinarith
  calc noiseLaw l F ≤ noiseLaw l E + ENNReal.ofReal (Cg * R ^ (-5 : ℝ)) +
        ENNReal.ofReal (Cp * R ^ (-5 : ℝ)) + ENNReal.ofReal (2 * R ^ (-2 : ℝ)) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add le_rfl (b1 W hWR))) b2)) (b3.trans (ENNReal.ofReal_le_ofReal ?_))))
        linarith
    _ = noiseLaw l E + ENNReal.ofReal (Cg * R ^ (-5 : ℝ) + Cp * R ^ (-5 : ℝ) +
        2 * R ^ (-2 : ℝ)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), add_assoc, add_assoc, add_assoc]
    _ ≤ _ := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left p1 hCg.le, mul_le_mul_of_nonneg_left p1 hCp.le]

/-! ### The average -/

/-- The barrier, the box and the offset are fixed and `z` is uniform on `[-z₀, z₀]`: with
probability at least `c / R` the centered translated field has a state with energy close to `v` and
the two concentration inequalities, §71.4 [ss:support:4]. -/
theorem trial_average (v : ℝ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ d α β z₀ A₁ c R₀ : ℝ, 0 < d ∧ 0 < α ∧ α < 1 / 8 ∧ 0 ≤ β ∧ 0 < z₀ ∧ 0 < A₁ ∧ 0 < c ∧
      20 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∃ b : ℝ, |b| ≤ β ∧ ∀ (l : ℕ) [NeZero l], R ≤ l * h → l * h ≤ 2 * R →
          ENNReal.ofReal (c / R) ≤ ∫⁻ z, noiseLaw l {U : Site l → ℝ |
            CentredGood h (3 * Real.log R / R) v r₁ r₂ (2 * α) (centreOn Finset.univ
              fun x => U x - h * trialDiag h b d (A₁ * Real.log R) z 0 x)}
            ∂ProbabilityTheory.cond volume (Set.Icc (-z₀) z₀) := by
  obtain ⟨d, α, A, ε, hd, hα, hα8, hA, hε, hε', H1⟩ := trial_matched h₁ h₂
  obtain ⟨β, q, h₃, hβ, hq, hh₃, H2⟩ := local_event_torus (a₀ := 2 * d + 9) (by linarith) hε
  obtain ⟨G, Cg, hG, hCg, H3⟩ := gap_fact 5
  obtain ⟨Cp, hCp, H4⟩ := patchBound_prob 5
  obtain ⟨z₀, hz₀d⟩ : ∃ z₀ : ℝ, z₀ = |v| + A + 2 := ⟨_, rfl⟩
  have hz₀ : 0 < z₀ := by rw [hz₀d]; positivity
  obtain ⟨A₁, R₁, hA₁, hR₁, H1⟩ := H1 G β z₀ hG.le hβ.le hz₀.le
  obtain ⟨R₂, hR₂⟩ := average_log ((2 * d + 9) ^ 2 * (z₀ + β + A₁ ^ 2))
  refine ⟨d, α, β, z₀, A₁, q / (20 * z₀), max (max R₁ R₂) (max (max (Real.exp 4) (2 * d + 9))
    (20 * z₀ * (Cg + Cp + 2) / q)), hd, hα, hα8, hβ.le, hz₀, hA₁, by positivity,
    hR₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun R hR => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5⟩ := hR
  have hR20 : 20 ≤ R := hR₁.trans g1
  have hR0 : 0 < R := by linarith
  have hL4 : 4 ≤ Real.log R := (Real.le_log_iff_exp_le hR0).2 g3
  obtain ⟨h₀, hh₀, H1⟩ := H1 R g1
  refine ⟨min h₀ (min h₃ 1), by positivity, (min_le_right _ _).trans (min_le_right _ _),
    fun h hh hhh => ?_⟩
  simp only [le_min_iff] at hhh
  obtain ⟨i1, i2, i3⟩ := hhh
  obtain ⟨b, hb, H2⟩ := H2 h hh i2
  refine ⟨b, hb, fun l _ hl1 hl2 => ?_⟩
  have hGR : GapRange h R R l := ⟨hh, i3, hR20, le_rfl, by linarith, by linarith⟩
  obtain ⟨hml, hma⟩ := average_side hh i3 hd (g4.trans hl1)
  obtain ⟨hSm, hSp⟩ := H2 l 0 (-(⌊(d + 4) / h⌋₊ : ℤ), -(⌊(d + 4) / h⌋₊ : ℤ)) _ hml hma
  have H1 := H1 h hh i1 l hl1 0 b
  have hr : ∀ V : Site l → ℝ, residual false V = V := fun V => by
    simp only [residual, Bool.cond_false]
  have b1 := H3 h R R l hGR 1 (Or.inl rfl) false
  have b2 := H4 h R R l hGR false
  simp only [hr] at b1 b2
  have hg := (groundLevel_spec hh (average_ne (0 : Site l) ⌊(d + 4) / h⌋₊)).1
  refine (ENNReal.ofReal_le_ofReal (average_half hq hz₀ hR0 g5)).trans (average_sub hz₀
    (by positivity) (average_prod hSm (average_cont hh b d (A₁ * Real.log R) 0 ⌊(d + 4) / h⌋₊)
      hR20 hq (zero_le_one.trans hA) hz₀d (fun U hU => ?_) hSp) fun z hz => ?_)
  · obtain ⟨φ, hφ⟩ := hg (trialPot h b d (A₁ * Real.log R) 0 U)
    obtain ⟨a1, a2⟩ := (H1 0 U hb (by rw [abs_zero]; exact hz₀.le) hU _ φ hφ).1
    exact abs_le.2 ⟨by linarith, a2⟩
  · refine average_fixed hGR hl1 hd hL4 hCg hCp (average_size (L := Real.log R) (abs_le.2 hz) hb
      (by linarith))
      (by rw [← mul_assoc]; exact hR₂ R g2) b1 b2 fun U hU c1 c2 c3 => ?_
    obtain ⟨φ, hφ⟩ := hg (trialPot h b d (A₁ * Real.log R) 0 U)
    exact (H1 z U hb (abs_le.2 hz) hU.1 _ φ hφ).2 c1 c2 v hU.2 c3

/-! ### The original law -/

/-- The law of the field is the law of a standard Gaussian vector. -/
private lemma average_law : noiseLaw l = Anderson2D.Grid.stdGauss (Site l) := by
  unfold noiseLaw Anderson2D.Grid.stdGauss
  rfl

/-- A lower bound for the square of the average gives one for the law itself. -/
private lemma average_undo {p B : ℝ} (hp : 0 ≤ p) {I P : ℝ≥0∞} (h1 : ENNReal.ofReal p ≤ I)
    (h2 : I ^ 2 ≤ ENNReal.ofReal (Real.exp B) * P) :
    ENNReal.ofReal (p ^ 2 * Real.exp (-B)) ≤ P := by
  calc ENNReal.ofReal (p ^ 2 * Real.exp (-B)) =
        ENNReal.ofReal (Real.exp (-B)) * ENNReal.ofReal p ^ 2 := by
        rw [← ENNReal.ofReal_pow hp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    _ ≤ ENNReal.ofReal (Real.exp (-B)) * (ENNReal.ofReal (Real.exp B) * P) := by
        gcongr
        exact (pow_le_pow_left' h1 2).trans h2
    _ = P := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- The centered event in the original law, §71.4 [ss:support:4]. -/
theorem centred_prob (v : ℝ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ α c C R₀ : ℝ, 0 < α ∧ α < 1 / 8 ∧ 0 < c ∧ 0 < C ∧ 20 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ (l : ℕ) [NeZero l],
        R ≤ l * h → l * h ≤ 2 * R →
          ENNReal.ofReal (c / R ^ 2 * Real.exp (-(C * Real.log R ^ 4))) ≤ noiseLaw l
            {V : Site l → ℝ | CentredGood h (3 * Real.log R / R) v r₁ r₂ (2 * α)
              (centreOn Finset.univ V)} := by
  obtain ⟨d, α, β, z₀, A₁, c, R₀, hd, hα, hα8, hβ, hz₀, hA₁, hc, hR₀, H⟩ := trial_average v h₁ h₂
  refine ⟨α, c ^ 2, (2 * d + 9) ^ 2 * (z₀ + β + A₁ ^ 2) ^ 2, R₀, hα, hα8, by positivity,
    by positivity, hR₀, fun R hR => ?_⟩
  obtain ⟨h₀, hh₀, hh₀1, H⟩ := H R hR
  refine ⟨h₀, hh₀, hh₀1, fun h hh hhh l _ hl1 hl2 => ?_⟩
  obtain ⟨b, hb, H⟩ := H h hh hhh
  have hP := H l hl1 hl2
  have hR0 : 0 < R := by linarith
  have hL1 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR0]
    linarith [Real.exp_one_lt_d9]
  have := average_isProb hz₀
  set E : Set (Site l → ℝ) := {V | CentredGood h (3 * Real.log R / R) v r₁ r₂ (2 * α)
    (centreOn Finset.univ V)} with hE
  have hmix := mixture_le (ProbabilityTheory.cond volume (Set.Icc (-z₀) z₀))
    (fun z (x : Site l) => -(h * trialDiag h b d (A₁ * Real.log R) z 0 x))
    (B := (2 * d + 9) ^ 2 * (z₀ + β + A₁ ^ 2) ^ 2 * Real.log R ^ 4)
    (ProbabilityTheory.ae_cond_of_forall_mem measurableSet_Icc fun z hz => by
      have h5 := (trialDiag_bounds hh (hhh.trans hh₀1) hd
        (average_size (A₁ := A₁) (abs_le.2 hz) hb hL1) (0 : Site l)).2.2
      simp only [neg_sq]
      exact h5.trans (le_of_eq (by ring))) E
  rw [← average_law] at hmix
  have e : ∀ z : ℝ, {U : Site l → ℝ | CentredGood h (3 * Real.log R / R) v r₁ r₂ (2 * α)
      (centreOn Finset.univ fun x => U x - h * trialDiag h b d (A₁ * Real.log R) z 0 x)} =
      {U | U + (fun x => -(h * trialDiag h b d (A₁ * Real.log R) z 0 x)) ∈ E} := by
    intro z
    ext U
    have e1 : (U + fun x => -(h * trialDiag h b d (A₁ * Real.log R) z 0 x)) =
        fun x => U x - h * trialDiag h b d (A₁ * Real.log R) z 0 x := by
      funext x; rw [Pi.add_apply, sub_eq_add_neg]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, e1, hE, Set.mem_ofPred_eq]
  simp only [e] at hP
  have h4 := average_undo (by positivity) hP hmix
  rwa [div_pow] at h4

end AndersonEdge
