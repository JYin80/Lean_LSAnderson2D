module

public import AndersonEdge.Count.MarkLaw
public import AndersonEdge.Count.Tail
public import AndersonEdge.Plane.Total
public import AndersonEdge.Tube.Arcs
public import AndersonEdge.Tube.Marked
public import AndersonEdge.Tube.Project

/-!
# The upper bound of the density

The upper half of (73.1) [tube:dos] on tori and on the plane by directional packets, §73.6
[tube:packets].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### One vector -/

/-- Bessel's inequality for the vectors that extend an orthonormal basis of `D` off `D`, against a
vector of norm at most one supported on `D`, §73.6 [tube:packets]. -/
private theorem upper_bessel {l : ℕ} [NeZero l] (K : Matrix (Site l) (Site l) ℂ)
    (D : Finset (Site l)) {t : Site l → ℂ} (ht : ∀ x ∉ D, t x = 0) (ht' : ∑ x, ‖t x‖ ^ 2 ≤ 1)
    (b : OrthonormalBasis D ℂ (EuclideanSpace ℂ D)) :
    ∑ i, ‖∑ x, star (t x) * crossVecW K D (fun _ => 1) (⇑(b i)) x‖ ^ 2 ≤ 1 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : EuclideanSpace ℂ D, τ = WithLp.toLp 2 fun y : D => t y := ⟨_, rfl⟩
  have h1 : ∀ i, ∑ x, star (t x) * crossVecW K D (fun _ => 1) (⇑(b i)) x = inner ℂ τ (b i) := by
    intro i
    rw [← Finset.sum_subset (Finset.subset_univ D) fun x _ hx => by
      rw [ht x hx, star_zero, zero_mul], ← Finset.sum_coe_sort D, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [crossVecW, crossVec, hτ, mul_comm]
  have h2 : ‖τ‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, hτ]
    exact (Finset.sum_coe_sort D fun x => ‖t x‖ ^ 2).le.trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans ht')
  simp only [h1, norm_inner_symm τ]
  exact (b.orthonormal.sum_inner_products_le τ).trans h2

/-- The mean of the squared overlaps with one vector supported on `D` has density at most `λ √|D|`
in the scaled energy, from (73.10) [tube:schur], §73.6 [tube:packets]. No condition on the window
or on the side. -/
theorem tube_overlap_le {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {I : Set ℝ}
    (hI : MeasurableSet I) {l : ℕ} [NeZero l] (D : Finset (Site l)) {t : Site l → ℂ}
    (ht : ∀ x ∉ D, t x = 0) (ht' : ∑ x, ‖t x‖ ^ 2 ≤ 1) :
    ∫⁻ V, torusSum (invDisorder lam) (branchSet sg lam I)
        (fun _ ψ => ENNReal.ofReal (‖∑ x, star (t x) * ψ x‖ ^ 2)) V ∂noiseLaw l ≤
      ENNReal.ofReal (lam * Real.sqrt D.card) * volume I := by
  classical
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hJ : MeasurableSet (branchSet sg lam I) := (measurableSet_branchSet_iff hsg hlam _).2 hI
  rcases D.eq_empty_or_nonempty with hD | hD
  · have h0 : ∀ x, t x = 0 := fun x => ht x (by simp [hD])
    simp [torusSum, h0]
  obtain ⟨m, hm⟩ : ∃ m : (Site l → ℂ) → ℝ≥0∞,
      m = fun ψ => ENNReal.ofReal (‖∑ x, star (t x) * ψ x‖ ^ 2) := ⟨_, rfl⟩
  have hmm : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => m p.2.2 := by
    simp only [hm]; fun_prop
  have hmark : StateMark D m := by
    refine ⟨fun c ψ => ?_, fun ψ h => ?_⟩
    · simp only [hm, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, norm_mul,
        mul_pow]
      exact ENNReal.ofReal_mul (by positivity)
    · have : ∑ x, star (t x) * ψ x = 0 := Finset.sum_eq_zero fun x _ => by
        by_cases hx : x ∈ D
        · rw [h x hx, mul_zero]
        · rw [ht x hx, star_zero, zero_mul]
      simp only [hm, this, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  have hph : ∀ c : ℂ, ‖c‖ = 1 → ∀ ψ, m (c • ψ) = m ψ := fun c hc ψ => by
    rw [hmark.smul, hc, one_pow, ENNReal.ofReal_one, one_mul]
  have goal : ∫⁻ V, torusSum (invDisorder lam) (branchSet sg lam I) (fun _ ψ => m ψ) V
      ∂noiseLaw l ≤ ENNReal.ofReal (lam * Real.sqrt D.card) * volume I := by
    have : IsProbabilityMeasure (noiseLaw l) := by unfold noiseLaw; infer_instance
    have hae := torusSum_mark_aemeasurable (l := l) hM hJ (m := fun _ _ ψ => m ψ) hmm
      fun _ _ ψ c hc => hph c hc ψ
    have hs' := noiseLaw_sign (l := l) hsg
    obtain ⟨F, hFdef⟩ : ∃ F : (Site l → ℝ) → ℝ≥0∞, F = fun V =>
        torusSum (invDisorder lam) (branchSet sg lam I) (fun _ ψ => m ψ) (fun x => sg * V x) :=
      ⟨_, rfl⟩
    have hF : AEMeasurable F (noiseLaw l) := by
      rw [hFdef]; exact hae.comp_quasiMeasurePreserving hs'.quasiMeasurePreserving
    have e1 : ∫⁻ V, torusSum (invDisorder lam) (branchSet sg lam I) (fun _ ψ => m ψ) V
        ∂noiseLaw l = ∫⁻ V, F V ∂noiseLaw l := by
      rw [← hs'.map_eq] at hae
      have h := lintegral_map' hae hs'.measurable.aemeasurable
      rw [hs'.map_eq] at h
      rw [h, hFdef]
    have hN : 0 < profNorm D (fun _ : Site l => (1 : ℝ)) := by
      simpa [profNorm] using hD.card_pos
    have hp : profNorm D (fun _ : Site l => (1 : ℝ)) = Real.sqrt D.card := by simp [profNorm]
    have hw := withProf_measurePreserving (a := fun _ => (1 : ℝ)) hN
    have e2 : ∫⁻ V, F V ∂noiseLaw l = ∫⁻ V, ∫⁻ z, F (withProf D (fun _ => 1) z V)
        ∂ProbabilityTheory.gaussianReal 0 1 ∂noiseLaw l := by
      have hFw := hF.comp_quasiMeasurePreserving hw.quasiMeasurePreserving
      have hF' := hF
      rw [← hw.map_eq] at hF'
      have h := lintegral_map' hF' hw.measurable.aemeasurable
      rw [hw.map_eq] at h
      rw [h]
      exact lintegral_prod _ hFw
    rw [e1, e2]
    refine le_trans (lintegral_mono_ae
      (g := fun _ => ENNReal.ofReal (lam * Real.sqrt D.card) * volume I) ?_)
      (by rw [lintegral_const, measure_univ, mul_one])
    filter_upwards [window_schur (l := l) hsg hlam one_pos hD (a := fun _ => (1 : ℝ))
      (fun _ _ => one_pos)] with V hV
    simp only [hFdef]
    rw [hV (fun _ _ ψ => m ψ) hmm (fun _ _ => hmark) _ hJ]
    refine (mul_le_mul_right (setLIntegral_mono' hJ fun E _ =>
      show _ ≤ (1 : ℝ≥0∞) from ?_) _).trans (le_of_eq ?_)
    · have hpdf : ∀ x, ProbabilityTheory.gaussianPDF 0 1 x ≤ 1 := by
        intro x
        rw [ProbabilityTheory.gaussianPDF, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ProbabilityTheory.gaussianPDFReal]
        refine (mul_le_mul (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_))
          (Real.exp_le_one_iff.2 ?_) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
        · push_cast; linarith [Real.pi_gt_three]
        · push_cast
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by norm_num)
      refine (Finset.sum_le_sum fun i _ => (mul_le_mul_left (hpdf _) _).trans
        (le_of_eq (one_mul _))).trans ?_
      simp only [hm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold windowVec
      exact upper_bessel _ D ht ht' _
    · have e3 : Real.sqrt D.card / lam * lam ^ 2 = lam * Real.sqrt D.card := by field_simp
      rw [setLIntegral_one, volume_branchSet hsg hlam, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), hp, e3]
  simpa only [hm] using goal

/-! ### The side and the states of one potential -/

/-- On a window strictly between the edges the disorder is at most one. -/
private theorem upper_lam_le_one {lam u : ℝ} (h0 : 0 < lam) (hu : 1 < u) (h : u ≤ edgeShift lam) :
    lam ≤ 1 := by
  by_contra hc
  push Not at hc
  have h1 : Real.log (invDisorder lam) ≤ 0 := by
    apply Real.log_nonpos (by unfold invDisorder; positivity)
    unfold invDisorder
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hc.le)
  have h2 : edgeShift lam ≤ 0 := by
    unfold edgeShift
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
  linarith

/-- In the range of Theorem 31 [tube:thm] the side is at least `u`. -/
private theorem upper_side_large {ds u₀ lam u : ℝ} {n : ℕ} (hu₀ : 1 ≤ u₀)
    (hr : TubeRange ds u₀ lam u n) : u ≤ n := by
  have h0 := hr.lam_pos
  have hu : 1 ≤ u := hu₀.trans hr.u_ge
  have hp := Real.pi_gt_three
  have h1 : 4 * Real.pi * u ≤ Real.log (invDisorder lam) := by
    have h := hr.u_le
    unfold edgeShift at h
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  have h2 : Real.log (invDisorder lam) = -(2 * Real.log lam) := by
    unfold invDisorder; rw [Real.log_inv, Real.log_pow]; norm_num
  have h3 : lam ≤ Real.exp (-u) := by
    rw [← Real.log_le_iff_le_exp h0]; nlinarith
  have h4 : lam * u ≤ 1 := by
    calc lam * u ≤ Real.exp (-u) * Real.exp u := by
          gcongr; linarith [Real.add_one_le_exp u]
      _ = 1 := by rw [← Real.exp_add]; simp
  exact le_of_mul_le_mul_left (h4.trans hr.b_ge) h0

/-- A range of §73.4 [tube:annulus] with `d_* ≤ 1` lies in the range with `d_* = 1` and a smaller
threshold. -/
private theorem upper_range_one {ds u₀ u₁ lam u : ℝ} {n : ℕ} (h : TubeRange ds u₀ lam u n)
    (hd : ds ≤ 1) (hu : u₁ ≤ u₀) : TubeRange 1 u₁ lam u n where
  lam_pos := h.lam_pos
  u_ge := hu.trans h.u_ge
  u_le := h.u_le
  b_ge := h.b_ge
  b_le := h.b_le.trans (by gcongr)

/-- The side `n = ⌊d √u / (λ log² u)⌋` of §73.6 [tube:packets]: it is in the range, with `b` at
least half of the largest value. -/
private theorem upper_side_choice {ds : ℝ} (hds : 0 < ds) (u₁ : ℝ) : ∃ u₀ : ℝ, 32 ≤ u₀ ∧ u₁ ≤ u₀ ∧
    ∀ lam u : ℝ, u₀ ≤ u → u ≤ edgeShift lam → 0 < lam →
      TubeRange ds u₁ lam u ⌊ds * Real.sqrt u / Real.log u ^ 2 / lam⌋₊ ∧
        ds * Real.sqrt u / Real.log u ^ 2 / 2 ≤
          lam * ⌊ds * Real.sqrt u / Real.log u ^ 2 / lam⌋₊ := by
  have e : ∀ᶠ u : ℝ in Filter.atTop, 2 ≤ ds * Real.sqrt u / Real.log u ^ 2 := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (Real.sqrt_pos.2 (by positivity : 0 < ds / 2))
    filter_upwards [h, Filter.eventually_gt_atTop 1] with u hu h1
    have hu0 : 0 < u := by linarith
    have hl : 0 < Real.log u := Real.log_pos h1
    rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by positivity)] at hu
    rw [le_div_iff₀ (by positivity)]
    have h2 : Real.log u ^ 2 ≤ ds / 2 * Real.sqrt u := by
      calc Real.log u ^ 2 ≤ (Real.sqrt (ds / 2) * u ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
        _ = _ := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (u ^ _),
            ← Real.rpow_mul hu0.le, Real.sqrt_eq_rpow]
          norm_num
    linarith
  obtain ⟨u₂, h2⟩ := Filter.eventually_atTop.1 e
  refine ⟨max 32 (max u₁ u₂), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro lam u hu hu' h0
  have h32 : 32 ≤ u := (le_max_left _ _).trans hu
  have hb := h2 u (((le_max_right _ _).trans (le_max_right _ _)).trans hu)
  set β := ds * Real.sqrt u / Real.log u ^ 2 with hβ
  have hlam := upper_lam_le_one h0 (by linarith) hu'
  have h3 := Nat.floor_le (a := β / lam) (by positivity)
  have h4 := Nat.lt_floor_add_one (β / lam)
  rw [le_div_iff₀ h0] at h3
  rw [div_lt_iff₀ h0] at h4
  have h5 : β / 2 ≤ lam * ⌊β / lam⌋₊ := by nlinarith
  exact ⟨⟨h0, ((le_max_left _ _).trans (le_max_right _ _)).trans hu, hu', by linarith,
    by linarith⟩, h5⟩

/-- The sites of a square of side `n ≤ l` are distinct on the torus. -/
private theorem upper_cast_inj {l n : ℕ} (hnl : n ≤ l) {s t : ℤ} (h1 : 0 ≤ s) (h2 : s < n)
    (h3 : 0 ≤ t) (h4 : t < n) (h : (s : ZMod l) = t) : s = t := by
  have h5 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
  omega

/-- The map from the square of side `n` with corner `x` to the torus is injective for `n ≤ l`. -/
private theorem upper_corner_inj {l n : ℕ} [NeZero l] [NeZero n] (hnl : n ≤ l) (x : Site l) :
    Function.Injective fun q : Site n =>
      ((x.1 + (((0 : ℤ) + q.1.val : ℤ) : ZMod l), x.2 + (((0 : ℤ) + q.2.val : ℤ) : ZMod l)) :
        Site l) := by
  intro a b hab
  simp only [Prod.mk.injEq, add_right_inj] at hab
  have h1 := ZMod.val_lt a.1
  have h2 := ZMod.val_lt a.2
  have h3 := ZMod.val_lt b.1
  have h4 := ZMod.val_lt b.2
  have k1 := upper_cast_inj hnl (by omega) (by omega) (by omega) (by omega) hab.1
  have k2 := upper_cast_inj hnl (by omega) (by omega) (by omega) (by omega) hab.2
  exact Prod.ext (ZMod.val_injective n (by omega)) (ZMod.val_injective n (by omega))

/-- The removal of the alternating sign keeps the modulus, §73.1 [tube:fourier]. -/
private theorem upper_stagger_norm (sg : ℝ) (y : Plane) : ‖stagger sg y‖ = 1 := by
  unfold stagger
  split_ifs <;> simp

/-- The test vector on the torus that reads the overlap of `χ w` with the vector `a` at the corner
`x`, §73.6 [tube:packets]. -/
private theorem upper_test_vector {l n : ℕ} [NeZero l] [NeZero n] (sg : ℝ) (hnl : n ≤ l)
    (x : Site l) {a : Site n → ℂ} {S : Finset (Site n)} (hS : ∀ q ∉ S, a q = 0)
    (ha : ∑ q, ‖a q‖ ^ 2 ≤ 1)
    (hχ : ∀ q : Site n, 0 ≤ tubeChi (3 / 16) q ∧ tubeChi (3 / 16) q ≤ 1) :
    ∃ (τ : Site l → ℂ) (D : Finset (Site l)), D.card ≤ S.card ∧ (∀ s ∉ D, τ s = 0) ∧
      ∑ s, ‖τ s‖ ^ 2 ≤ 1 ∧ ∀ ψ : Site l → ℂ, ∑ s, star (τ s) * ψ s =
        ∑ q : Site n, star (a q) * ((tubeChi (3 / 16) q : ℂ) * tubeRead n 0 (fun y : Plane =>
          stagger sg y * ψ (x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l))) q) := by
  classical
  obtain ⟨φ, hφdef⟩ : ∃ φ : Site n → Site l, φ = fun q =>
      (x.1 + (((0 : ℤ) + q.1.val : ℤ) : ZMod l), x.2 + (((0 : ℤ) + q.2.val : ℤ) : ZMod l)) :=
    ⟨_, rfl⟩
  have hφ : Function.Injective φ := by rw [hφdef]; exact upper_corner_inj hnl x
  obtain ⟨τ, hτ⟩ : ∃ τ : Site l → ℂ, τ = fun s => ∑ q : Site n, if φ q = s then
      a q * (tubeChi (3 / 16) q : ℂ) * star (stagger sg (0 + q.1.val, 0 + q.2.val)) else 0 :=
    ⟨_, rfl⟩
  have hval : ∀ q, τ (φ q) =
      a q * (tubeChi (3 / 16) q : ℂ) * star (stagger sg (0 + q.1.val, 0 + q.2.val)) := by
    intro q
    simp only [hτ]
    rw [Finset.sum_eq_single q]
    · exact ite_eq_left rfl
    · intro b _ hb; exact ite_eq_right fun h => hb (hφ h)
    · intro h; exact absurd (Finset.mem_univ q) h
  have hoff : ∀ s, (∀ q, φ q ≠ s) → τ s = 0 := fun s h => by
    simp only [hτ]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right (h q)
  refine ⟨τ, S.image φ, Finset.card_image_le, fun s hs => ?_, ?_, fun ψ => ?_⟩
  · by_cases h : ∃ q, φ q = s
    · obtain ⟨q, rfl⟩ := h
      rw [hval, hS q fun hq => hs (Finset.mem_image_of_mem φ hq), zero_mul, zero_mul]
    · exact hoff s fun q hq => h ⟨q, hq⟩
  · calc ∑ s, ‖τ s‖ ^ 2 = ∑ s ∈ Finset.univ.image φ, ‖τ s‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
          rw [hoff s fun q hq => hs (Finset.mem_image.2 ⟨q, Finset.mem_univ _, hq⟩), norm_zero,
            zero_pow two_ne_zero]
      _ = ∑ q, ‖τ (φ q)‖ ^ 2 := Finset.sum_image fun _ _ _ _ h => hφ h
      _ ≤ ∑ q, ‖a q‖ ^ 2 := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [hval, norm_mul, norm_mul, norm_star, upper_stagger_norm, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (hχ q).1, mul_pow]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (hχ q).1 (hχ q).2)
      _ ≤ 1 := ha
  · simp only [hτ, star_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [apply_ite star, star_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, star_mul', tubeRead, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj, hφdef]
    simp only [Prod.fst_zero, Prod.snd_zero]
    ring

/-- The plateau of the cutoff has at least `n²/16` sites, §73.2 [tube:aux]. -/
private theorem upper_plateau {n : ℕ} [NeZero n] (hn : 32 ≤ n) :
    (n : ℝ) ^ 2 / 16 ≤ ∑ q : Site n, tubeChi (3 / 16) q ^ 2 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Finset ℤ,
      M = (Finset.Ico (0 : ℤ) n).filter fun a => (n : ℤ) ≤ 4 * a ∧ 4 * a ≤ 3 * n := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ × ℤ → Site n, φ = fun a => ((a.1 : ZMod n), (a.2 : ZMod n)) :=
    ⟨_, rfl⟩
  have hnR : (0 : ℝ) < n := by
    have : (32 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have mem : ∀ i ∈ M, (0 ≤ i ∧ i < n) ∧ (n : ℤ) ≤ 4 * i ∧ 4 * i ≤ 3 * n := by
    intro i hi
    simp only [hM, Finset.mem_filter, Finset.mem_Ico] at hi
    exact hi
  have hv : ∀ i ∈ M, 4⁻¹ ≤ ((((i : ZMod n)).val : ℕ) / n : ℝ) ∧
      ((((i : ZMod n)).val : ℕ) / n : ℝ) ≤ 3 / 4 := by
    intro i hi
    have h := mem i hi
    have h1 : (((i : ZMod n)).val : ℤ) = i := by
      rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt h.1.1 h.1.2
    have h2 : ((((i : ZMod n)).val : ℕ) : ℝ) = i := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) h1
    have h3 : (n : ℝ) ≤ 4 * i := by exact_mod_cast h.2.1
    have h4 : 4 * (i : ℝ) ≤ 3 * n := by exact_mod_cast h.2.2
    rw [h2, le_div_iff₀ hnR, div_le_iff₀ hnR]
    constructor <;> linarith
  have hinj : Set.InjOn φ (M ×ˢ M : Finset (ℤ × ℤ)) := by
    intro a ha b hb hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at ha hb
    simp only [hφ, Prod.mk.injEq] at hab
    have a1 := (mem _ ha.1).1
    have a2 := (mem _ ha.2).1
    have b1 := (mem _ hb.1).1
    have b2 := (mem _ hb.2).1
    exact Prod.ext (upper_cast_inj le_rfl a1.1 a1.2 b1.1 b1.2 hab.1)
      (upper_cast_inj le_rfl a2.1 a2.2 b2.1 b2.2 hab.2)
  have hcard : n ≤ 4 * M.card := by
    have h : Finset.Ico ((n + 3 : ℤ) / 4) ((3 * n : ℤ) / 4 + 1) ⊆ M := by
      intro a ha
      simp only [Finset.mem_Ico] at ha
      simp only [hM, Finset.mem_filter, Finset.mem_Ico]
      omega
    have := Finset.card_le_card h
    rw [Int.card_Ico] at this
    omega
  have hcR : (n : ℝ) ≤ 4 * M.card := by exact_mod_cast hcard
  calc (n : ℝ) ^ 2 / 16 ≤ ((M ×ˢ M).card : ℝ) * 1 := by
        rw [Finset.card_product]; push_cast; nlinarith
    _ = ∑ a ∈ M ×ˢ M, tubeChi (3 / 16) (φ a) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_product] at ha
        have h1 := hv _ ha.1
        have h2 := hv _ ha.2
        rw [hφ]
        rw [(tubeChi_facts n hn _).2.1 h1.1 h1.2 h2.1 h2.2, one_pow]
    _ = ∑ q ∈ (M ×ˢ M).image φ, tubeChi (3 / 16) q ^ 2 :=
        (Finset.sum_image (f := fun q => tubeChi (3 / 16) q ^ 2) hinj).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity

/-- Parseval for the transform at order zero. -/
private theorem upper_sob_zero {n : ℕ} [NeZero n] (f : Site n → ℂ) :
    tubeSob 0 f ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  rw [tubeSob, Real.sq_sqrt (by positivity)]
  simp

/-- One state: the corners with a bad square and the overlaps with the test vectors, §73.6
[tube:packets]. The constant of (73.13) [tube:project] is `1/16`. -/
private theorem upper_one_state {l n : ℕ} [NeZero l] [NeZero n] {sg : ℝ} (hnl : n ≤ l)
    (hn : 32 ≤ n) {N : ℕ} {k μ Ce C : ℝ} {m : ℕ} (hC : 0 ≤ C) {w : Fin m → Site n → ℂ}
    (ht : ∀ f : Site n → ℂ, ∑ p, ‖tubeRing N k μ Ce f p‖ ^ 2 ≤
      C * (Real.sqrt k / n ^ 2) * ∑ i, ∑ y, ‖∑ x, star (w i (x - y)) * tubeInv f x‖ ^ 2)
    {τ : Site l → Fin m → Site n → Site l → ℂ}
    {B : Site l → Prop} {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (hτ : ∀ x i y, ∑ s, star (τ x i y s) * ψ s =
      ∑ q : Site n, star (w i (q - y)) * ((tubeChi (3 / 16) q : ℂ) * tubeRead n 0 (fun z : Plane =>
        stagger sg z * ψ (x.1 + (z.1 : ZMod l), x.2 + (z.2 : ZMod l))) q))
    (hgood : ∀ x, ¬B x →
      let v : Plane → ℂ := fun y =>
        stagger sg y * ψ (x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l))
      let f := tubeCutHat n (3 / 16) 0 v
      tubeSob 0 (f - tubeRing N k μ Ce f) ≤ 1 / 16 * Real.sqrt (tubeMass n 0 v)) :
    (n : ℝ) ^ 2 / 32 ≤ ∑ x : Site l, (2 * (C * (Real.sqrt k / n ^ 2)) *
        (∑ i, ∑ y, ‖∑ s, star (τ x i y s) * ψ s‖ ^ 2) +
      {x | B x}.indicator (fun x => vecOn ψ (tball x n) ^ 2) x) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨v, hvdef⟩ : ∃ v : Site l → Plane → ℂ, v = fun x y =>
      stagger sg y * ψ (x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Site l → Site n → Site l, φ = fun x q =>
      (x.1 + (((0 : ℤ) + q.1.val : ℤ) : ZMod l), x.2 + (((0 : ℤ) + q.2.val : ℤ) : ZMod l)) :=
    ⟨_, rfl⟩
  have hread : ∀ x q, ‖tubeRead n 0 (v x) q‖ = ‖ψ (φ x q)‖ := by
    intro x q
    simp only [tubeRead, hvdef, hφ, norm_mul, upper_stagger_norm, one_mul, Prod.fst_zero,
      Prod.snd_zero]
  -- the mass of a square
  have hmass : ∀ x, tubeMass n 0 (v x) = ∑ q, ‖ψ (φ x q)‖ ^ 2 := by
    intro x
    rw [tubeMass]
    symm
    refine Finset.sum_bij (fun (q : Site n) _ => ((0 : ℤ) + q.1.val, (0 : ℤ) + q.2.val)) ?_ ?_ ?_ ?_
    · intro q _
      have h1 := ZMod.val_lt q.1
      have h2 := ZMod.val_lt q.2
      simp only [square, Finset.mem_product, Finset.mem_Ico, Prod.fst_zero, Prod.snd_zero]
      omega
    · intro a _ b _ h
      simp only [Prod.mk.injEq, add_right_inj, Nat.cast_inj] at h
      exact Prod.ext (ZMod.val_injective n h.1) (ZMod.val_injective n h.2)
    · intro y hy
      simp only [square, Finset.mem_product, Finset.mem_Ico, Prod.fst_zero, Prod.snd_zero,
        zero_add] at hy
      refine ⟨((y.1 : ZMod n), (y.2 : ZMod n)), Finset.mem_univ _, ?_⟩
      ext
      · simp only [ZMod.val_intCast, zero_add]; exact Int.emod_eq_of_lt hy.1.1 hy.1.2
      · simp only [ZMod.val_intCast, zero_add]; exact Int.emod_eq_of_lt hy.2.1 hy.2.2
    · intro q _
      simp only [hvdef, hφ, norm_mul, upper_stagger_norm, one_mul]
  have hcut : ∀ x, ∑ p, ‖tubeCutHat n (3 / 16) 0 (v x) p‖ ^ 2 =
      ∑ q, tubeChi (3 / 16) q ^ 2 * ‖ψ (φ x q)‖ ^ 2 := by
    intro x
    rw [tubeCutHat, (tubeHat_inv _).2.2]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [norm_mul, mul_pow, hread, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hle : ∀ q : Site n, tubeChi (3 / 16) q ^ 2 ≤ 1 := fun q =>
    pow_le_one₀ ((tubeChi_facts n hn q).1 _).1 ((tubeChi_facts n hn q).1 _).2
  have hcm : ∀ x, ∑ p, ‖tubeCutHat n (3 / 16) 0 (v x) p‖ ^ 2 ≤ tubeMass n 0 (v x) := by
    intro x
    rw [hcut, hmass]
    exact Finset.sum_le_sum fun q _ => mul_le_of_le_one_left (by positivity) (hle q)
  -- translation of the corner
  have hshift : ∀ q, ∑ x, ‖ψ (φ x q)‖ ^ 2 = 1 := by
    intro q
    rw [← hψ, hφ]
    exact Equiv.sum_comp (Equiv.addRight (((((0 : ℤ) + q.1.val : ℤ) : ZMod l)),
      ((((0 : ℤ) + q.2.val : ℤ) : ZMod l)))) fun y => ‖ψ y‖ ^ 2
  have hsum1 : (n : ℝ) ^ 2 / 16 ≤ ∑ x, ∑ p, ‖tubeCutHat n (3 / 16) 0 (v x) p‖ ^ 2 := by
    simp only [hcut]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hshift, mul_one]
    exact upper_plateau hn
  have hsum2 : ∑ x, tubeMass n 0 (v x) = (n : ℝ) ^ 2 := by
    simp only [hmass]
    rw [Finset.sum_comm]
    simp only [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  -- one corner
  have hone : ∀ x, ∑ p, ‖tubeCutHat n (3 / 16) 0 (v x) p‖ ^ 2 ≤ 1 / 32 * tubeMass n 0 (v x) +
      (2 * (C * (Real.sqrt k / n ^ 2)) * (∑ i, ∑ y, ‖∑ s, star (τ x i y s) * ψ s‖ ^ 2) +
      {x | B x}.indicator (fun x => vecOn ψ (tball x n) ^ 2) x) := by
    intro x
    have hm0 : 0 ≤ tubeMass n 0 (v x) := by unfold tubeMass; positivity
    have hS0 : 0 ≤ 2 * (C * (Real.sqrt k / n ^ 2)) *
        (∑ i, ∑ y, ‖∑ s, star (τ x i y s) * ψ s‖ ^ 2) := by positivity
    by_cases hB : B x
    · rw [Set.indicator_of_mem (show x ∈ {x | B x} from hB)]
      have hmv : tubeMass n 0 (v x) ≤ vecOn ψ (tball x n) ^ 2 := by
        rw [hmass, vecOn, Real.sq_sqrt (by positivity),
          ← Finset.sum_image (f := fun s => ‖ψ s‖ ^ 2) (g := φ x) fun _ _ _ _ h => by
            rw [hφ] at h; exact upper_corner_inj hnl x h]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun _ _ _ => by positivity
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hs
        have h1 := ZMod.val_lt q.1
        have h2 := ZMod.val_lt q.2
        have hd : ∀ (a : ZMod l) (i : ℕ), cyclicDist (a + (((0 : ℤ) + i : ℤ) : ZMod l)) a ≤ i := by
          intro a i
          refine (min_le_left _ _).trans ?_
          rw [add_sub_cancel_left, zero_add, Int.cast_natCast, ZMod.val_natCast]
          exact Nat.mod_le _ _
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [hφ]
        exact max_le ((hd _ _).trans h1.le) ((hd _ _).trans h2.le)
      linarith [hcm x]
    · rw [Set.indicator_of_notMem (show x ∉ {x | B x} from hB), add_zero]
      have h1 : tubeSob 0 (tubeCutHat n (3 / 16) 0 (v x) -
          tubeRing N k μ Ce (tubeCutHat n (3 / 16) 0 (v x))) ≤
            1 / 16 * Real.sqrt (tubeMass n 0 (v x)) := by
        simpa only [hvdef] using hgood x hB
      have h2 := ht (tubeCutHat n (3 / 16) 0 (v x))
      set f := tubeCutHat n (3 / 16) 0 (v x) with hf
      have h3 : ∀ i y, ∑ q, star (w i (q - y)) * tubeInv f q = ∑ s, star (τ x i y s) * ψ s := by
        intro i y
        rw [hτ, hf, tubeCutHat, (tubeHat_inv _).1, hvdef]
      simp only [h3] at h2
      have h4 : ∑ p, ‖(f - tubeRing N k μ Ce f) p‖ ^ 2 ≤ 1 / 256 * tubeMass n 0 (v x) := by
        rw [← upper_sob_zero]
        have h5 : 0 ≤ tubeSob 0 (f - tubeRing N k μ Ce f) := Real.sqrt_nonneg _
        calc _ ≤ (1 / 16 * Real.sqrt (tubeMass n 0 (v x))) ^ 2 := by gcongr
          _ = _ := by rw [mul_pow, Real.sq_sqrt hm0]; norm_num
      have h6 : ∑ p, ‖f p‖ ^ 2 ≤ ∑ p, (2 * ‖(f - tubeRing N k μ Ce f) p‖ ^ 2 +
          2 * ‖tubeRing N k μ Ce f p‖ ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h7 : f p = (f - tubeRing N k μ Ce f) p + tubeRing N k μ Ce f p := by simp
        have h8 := norm_add_le ((f - tubeRing N k μ Ce f) p) (tubeRing N k μ Ce f p)
        rw [← h7] at h8
        nlinarith [norm_nonneg (f p),
          sq_nonneg (‖(f - tubeRing N k μ Ce f) p‖ - ‖tubeRing N k μ Ce f p‖)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h6
      nlinarith
  have htot := hsum1.trans (Finset.sum_le_sum fun x _ => hone x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum2] at htot
  linarith

/-! ### The means and the numbers -/

/-- The mean number of states, when each state is counted by overlaps and by marks on `l²` corners,
§73.6 [tube:packets]. -/
private theorem upper_mean {l n : ℕ} [NeZero l] [NeZero n] {M sg a κ : ℝ} {J : Set ℝ} {m : ℕ}
    {ov : Site l → Fin m → Site n → (Site l → ℂ) → ℝ≥0∞}
    {mk : Site l → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞} {R₁ R₂ : ℝ≥0∞}
    (hstate : ∀ (V : Site l → ℝ) e ψ, e ∈ J → TorusState M (fun y => sg * V y) e ψ →
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal a *
        ∑ x, (ENNReal.ofReal κ * (∑ i, ∑ y, ov x i y ψ) + mk x V ψ))
    (hov : ∀ x i y, AEMeasurable (fun V => torusSum M J (fun _ ψ => ov x i y ψ)
      (fun y => sg * V y)) (noiseLaw l))
    (hmk : ∀ x, AEMeasurable (fun V => torusSum M J (fun _ ψ => mk x V ψ)
      (fun y => sg * V y)) (noiseLaw l))
    (p1 : ∀ x i y, ∫⁻ V, torusSum M J (fun _ ψ => ov x i y ψ) (fun y => sg * V y)
      ∂noiseLaw l ≤ R₁)
    (p2 : ∀ x, ∫⁻ V, torusSum M J (fun _ ψ => mk x V ψ) (fun y => sg * V y) ∂noiseLaw l ≤ R₂) :
    ∫⁻ V, torusSum M J (fun _ (_ : Site l → ℂ) => 1) (fun y => sg * V y) ∂noiseLaw l ≤
      ENNReal.ofReal a * ((l : ℝ≥0∞) ^ 2 *
        (ENNReal.ofReal κ * ((m : ℝ≥0∞) * ((n : ℝ≥0∞) ^ 2 * R₁)) + R₂)) := by
  have hcount : ∀ V : Site l → ℝ,
      torusSum M J (fun _ (_ : Site l → ℂ) => 1) (fun y => sg * V y) ≤
      ENNReal.ofReal a * ∑ x, (ENNReal.ofReal κ *
        (∑ i, ∑ y, torusSum M J (fun _ ψ => ov x i y ψ) (fun y => sg * V y)) +
        torusSum M J (fun _ ψ => mk x V ψ) (fun y => sg * V y)) := by
    intro V
    unfold torusSum
    simp only [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      ← ENNReal.tsum_mul_left]
    rw [Finset.sum_congr rfl fun x _ => (CompleteLattice.summable.tsum_add
      CompleteLattice.summable).symm, ← Summable.tsum_finsetSum fun _ _ =>
      CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
    refine (hstate V e ψ hψ.1 hψ.2).trans ?_
    gcongr with x _ i _ y _
    · exact le_iSup₂_of_le ψ hψ le_rfl
    · exact le_iSup₂_of_le ψ hψ le_rfl
  refine (lintegral_mono hcount).trans ?_
  have a1 : ∀ x, AEMeasurable (fun V => ∑ i, ∑ y,
      torusSum M J (fun _ ψ => ov x i y ψ) (fun y => sg * V y)) (noiseLaw l) :=
    fun x => Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun y _ =>
      hov x i y
  have a5 : ∀ x, AEMeasurable (fun V => ENNReal.ofReal κ *
      (∑ i, ∑ y, torusSum M J (fun _ ψ => ov x i y ψ) (fun y => sg * V y)) +
      torusSum M J (fun _ ψ => mk x V ψ) (fun y => sg * V y)) (noiseLaw l) :=
    fun x => ((a1 x).const_mul _).add (hmk x)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun x _ => a5 x]
  refine mul_le_mul_right ((Finset.sum_le_card_nsmul _ _
    (ENNReal.ofReal κ * ((m : ℝ≥0∞) * ((n : ℝ≥0∞) ^ 2 * R₁)) + R₂)
    fun x _ => ?_).trans (le_of_eq ?_)) _
  · rw [lintegral_add_right' _ (hmk x), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun y _ => hov x i y]
    have a3 : ∀ i, ∫⁻ V, ∑ y, torusSum M J (fun _ ψ => ov x i y ψ)
        (fun y => sg * V y) ∂noiseLaw l ≤ (n : ℝ≥0∞) ^ 2 * R₁ := by
      intro i
      rw [lintegral_finsetSum' _ fun y _ => hov x i y]
      refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => p1 x i y).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast; rw [sq]
    refine add_le_add (mul_le_mul_right ?_ _) (p2 x)
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => a3 i).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ZMod.card]; push_cast; ring

/-- The numbers of the upper half of (73.1) [tube:dos], §73.6 [tube:packets]: the main term has
size `λ² k^{3/4} / b`, and `u` is within `1/2` of `v`. -/
private theorem upper_num {ds C C' : ℝ} (hds : 0 < ds) (hC : 0 < C) (hC' : 0 < C') : ∃ C'' : ℝ,
    0 < C'' ∧ ∀ (lam u v : ℝ) (n : ℕ), 0 < lam → 4 ≤ u → 1 ≤ lam * n → |v - u| ≤ 1 / 2 →
      ds * Real.sqrt u / Real.log u ^ 2 / 2 ≤ lam * n →
      32 / (n : ℝ) ^ 2 * (2 * (C * (Real.sqrt (lam * n * Real.sqrt u) / n ^ 2)) *
          (C * Real.sqrt (lam * n * Real.sqrt u) * (n ^ 2 * (lam * Real.sqrt
            (C * (n ^ 2 / Real.sqrt (lam * n * Real.sqrt u)))))) + C') ≤
        lam ^ 2 * (C'' * v ^ (1 / 4 : ℝ) * Real.sqrt (Real.log v)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 64 * C ^ 2 * Real.sqrt C * (2 / ds) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨4 * K + 32 * C', by positivity, ?_⟩
  intro lam u v n h0 hu hb1 hv hb2
  have hu0 : 0 < u := by linarith
  have hn : (0 : ℝ) < n := by
    by_contra hc
    have h : (n : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
    rw [h] at hb1; norm_num at hb1
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have hv3 : 3 ≤ v := by linarith
  have hlv : 1 ≤ Real.log v := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hlu : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]; linarith [Real.exp_one_lt_d9]
  obtain ⟨b, hb⟩ : ∃ b, b = lam * n := ⟨_, rfl⟩
  rw [← hb] at hb1 hb2 ⊢
  have hb0 : 0 < b := by linarith
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  obtain ⟨k, hk⟩ : ∃ k, k = b * Real.sqrt u := ⟨_, rfl⟩
  rw [← hk]
  have hk0 : 0 < k := by rw [hk]; positivity
  -- the main term
  have m1 : 32 / (n : ℝ) ^ 2 * (2 * (C * (Real.sqrt k / n ^ 2)) *
      (C * Real.sqrt k * (n ^ 2 * (lam * Real.sqrt (C * (n ^ 2 / Real.sqrt k)))))) =
        lam ^ 2 * (64 * C ^ 2 * Real.sqrt C * (k ^ (3 / 4 : ℝ) / b)) := by
    have e1 : Real.sqrt (C * (n ^ 2 / Real.sqrt k)) = Real.sqrt C * (n / k ^ (1 / 4 : ℝ)) := by
      rw [Real.sqrt_mul hC.le, Real.sqrt_div (by positivity), Real.sqrt_sq hn.le,
        Real.sqrt_eq_rpow (Real.sqrt k), Real.sqrt_eq_rpow k, ← Real.rpow_mul hk0.le]
      norm_num
    have e2 : Real.sqrt k * Real.sqrt k = k ^ (3 / 4 : ℝ) * k ^ (1 / 4 : ℝ) := by
      rw [Real.mul_self_sqrt hk0.le, ← Real.rpow_add hk0]; norm_num
    have h4 : 0 < k ^ (1 / 4 : ℝ) := by positivity
    calc _ = 64 * C ^ 2 * Real.sqrt C * (Real.sqrt k * Real.sqrt k) * lam /
          (n * k ^ (1 / 4 : ℝ)) := by
          rw [e1]; field_simp; ring
      _ = 64 * C ^ 2 * Real.sqrt C * k ^ (3 / 4 : ℝ) * lam / n := by rw [e2]; field_simp
      _ = _ := by rw [hb]; field_simp
  have m2 : k ^ (3 / 4 : ℝ) / b ≤ (2 / ds) ^ (1 / 4 : ℝ) * (u ^ (1 / 4 : ℝ) *
      Real.sqrt (Real.log u)) := by
    have e1 : k ^ (3 / 4 : ℝ) / b = b ^ (-(1 / 4) : ℝ) * u ^ (3 / 8 : ℝ) := by
      rw [hk, Real.mul_rpow hb0.le hsu.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le,
        div_eq_mul_inv, ← Real.rpow_neg_one b, mul_right_comm, ← Real.rpow_add hb0]
      norm_num
    have e2 : b ^ (-(1 / 4) : ℝ) ≤ (2 / ds) ^ (1 / 4 : ℝ) * (u ^ (-(1 / 8) : ℝ) *
        Real.sqrt (Real.log u)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hb2 (by norm_num)).trans (le_of_eq ?_)
      have : ds * Real.sqrt u / Real.log u ^ 2 / 2 =
          (2 / ds * (u ^ (-(1 / 2) : ℝ) * Real.log u ^ (2 : ℝ)))⁻¹ := by
        rw [Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow, Real.rpow_two]; field_simp
      rw [this, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hu0.le, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow (Real.log u)]
      norm_num
    rw [e1]
    calc _ ≤ (2 / ds) ^ (1 / 4 : ℝ) * (u ^ (-(1 / 8) : ℝ) * Real.sqrt (Real.log u)) *
          u ^ (3 / 8 : ℝ) := by gcongr
      _ = (2 / ds) ^ (1 / 4 : ℝ) * (u ^ (-(1 / 8) : ℝ) * u ^ (3 / 8 : ℝ) *
          Real.sqrt (Real.log u)) := by ring
      _ = _ := by rw [← Real.rpow_add hu0]; norm_num
  -- from `u` to `v`
  have hu2 : u ≤ 2 * v := by linarith
  have m3 : u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u) ≤
      4 * (v ^ (1 / 4 : ℝ) * Real.sqrt (Real.log v)) := by
    have e1 : u ^ (1 / 4 : ℝ) ≤ 2 * v ^ (1 / 4 : ℝ) := by
      refine (Real.rpow_le_rpow hu0.le hu2 (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      gcongr
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have e2 : Real.sqrt (Real.log u) ≤ 2 * Real.sqrt (Real.log v) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have h1 := Real.log_le_log hu0 hu2
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have h2 : Real.log 2 ≤ Real.log v := Real.log_le_log two_pos (by linarith)
      linarith
    calc _ ≤ 2 * v ^ (1 / 4 : ℝ) * (2 * Real.sqrt (Real.log v)) := by gcongr
      _ = _ := by ring
  have m4 : 1 ≤ v ^ (1 / 4 : ℝ) * Real.sqrt (Real.log v) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by norm_num))
      (Real.one_le_sqrt.2 hlv)
  have m5 : 32 / (n : ℝ) ^ 2 ≤ lam ^ 2 * 32 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ b ^ 2 := one_le_pow₀ hb1
    rw [hb] at this; nlinarith
  rw [mul_add, m1]
  calc _ ≤ lam ^ 2 * (64 * C ^ 2 * Real.sqrt C * ((2 / ds) ^ (1 / 4 : ℝ) *
          (4 * (v ^ (1 / 4 : ℝ) * Real.sqrt (Real.log v))))) + lam ^ 2 * 32 * C' := by
        gcongr; exact m2.trans (by gcongr)
    _ ≤ lam ^ 2 * (64 * C ^ 2 * Real.sqrt C * ((2 / ds) ^ (1 / 4 : ℝ) *
          (4 * (v ^ (1 / 4 : ℝ) * Real.sqrt (Real.log v))))) + lam ^ 2 * 32 * C' *
          (v ^ (1 / 4 : ℝ) * Real.sqrt (Real.log v)) := by
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) m4)
    _ = _ := by rw [hK]; ring

/-! ### Tori -/

/-- The upper half of (73.1) [tube:dos] on tori. -/
theorem tube_upper_torus : ∃ C u₀ : ℝ, 0 < C ∧ 1 < u₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg,
    IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam), MeasurableSet I → ∀ (l : ℕ) (hl : 0 < l),
      (∀ u ∈ I, (Space.torus l hl).SideGE (4 * Real.sqrt u / lam)) →
        (Space.torus l hl).total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) ≤
          ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I,
            ENNReal.ofReal (C * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)) := by
  -- the constants, in the order (73.13), the tests, (73.14), the scales
  obtain ⟨A, hp⟩ := tube_project
  obtain ⟨Ce, u₁, hCe, hu₁, hp⟩ := hp A le_rfl (1 / 16) (by norm_num)
  obtain ⟨C, k₀, hC, hk₀, hr⟩ := tube_ring_tests A (c₁ := 1 / 2) (C₁ := 2) (by norm_num) Ce
  obtain ⟨ds, c, C', u₂, hds, hds1, hc, hC', hu₂, hbad⟩ := tube_bad_torus A
  obtain ⟨u₃, hu₃, hs⟩ := tube_scales A k₀ (c₀ := 1) one_pos
  obtain ⟨K, hK, hnum⟩ := upper_num hds hC hC'
  obtain ⟨u₀, hu32, hu₀, hside⟩ := upper_side_choice hds (max u₁ (max u₂ u₃))
  refine ⟨K, u₀, hK, by linarith, ?_⟩
  intro lam h0 sg hsg I hI hIm l hl hX
  have : NeZero l := ⟨hl.ne'⟩
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hJm : ∀ {I : Set ℝ}, MeasurableSet I → MeasurableSet (branchSet sg lam I) :=
    fun h => (measurableSet_branchSet_iff hsg h0 _).2 h
  have hq : Measurable fun u : ℝ =>
      ENNReal.ofReal (K * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)) := by fun_prop
  have hl20 : ENNReal.ofReal (lam ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨ρ, hρm, -, hρ⟩ := (Space.torus l hl).exists_density hM
  have htot : ∀ S : Set ℝ, MeasurableSet S →
      (Space.torus l hl).total (invDisorder lam) (branchSet sg lam S) (fun _ => 1) =
        ENNReal.ofReal (lam ^ 2) * ∫⁻ v in S, ρ (branchEnergy sg lam v) := by
    intro S hS
    rw [hρ _ _ (hJm hS) measurable_const, lintegral_branchSet hsg h0]
    simp only [one_mul]
  rw [htot I hIm]
  refine mul_le_mul_right ?_ _
  -- small intervals of energies suffice
  have key := tube_le_of_cells (Λ := volume.withDensity fun v => ρ (branchEnergy sg lam v))
    (ν := volume.withDensity fun u => ENNReal.ofReal
      (K * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)))
    (S := I) (r := 1 / 2) (by norm_num) (fun u hu S hSI hSm hd => by
      rw [withDensity_apply _ hSm, withDensity_apply _ hSm]
      refine (ENNReal.mul_le_mul_iff_right hl20 ENNReal.ofReal_ne_top).1 ?_
      rw [← htot S hSm]
      -- the side and the scales
      have hu4 : 32 ≤ u := hu32.trans (hI hu).1
      have hlogu : 1 ≤ Real.log u := by
        rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
      obtain ⟨n, hr0, hblow⟩ : ∃ n : ℕ, TubeRange ds (max u₁ (max u₂ u₃)) lam u n ∧
          ds * Real.sqrt u / Real.log u ^ 2 / 2 ≤ lam * n :=
        ⟨_, hside lam u (hI hu).1 (hI hu).2 h0⟩
      have hun : u ≤ n := upper_side_large (hu₁.le.trans (le_max_left _ _)) hr0
      have hn32 : 32 ≤ n := by
        have : (32 : ℝ) ≤ n := hu4.trans hun
        exact_mod_cast this
      have : NeZero n := ⟨by omega⟩
      have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
      have hr1 := upper_range_one hr0 hds1 (le_max_left u₁ (max u₂ u₃))
      have hr3 := upper_range_one hr0 hds1
        ((le_max_right u₂ u₃).trans (le_max_right u₁ _))
      have hr2 : TubeRange ds u₂ lam u n :=
        ⟨h0, ((le_max_left _ _).trans (le_max_right _ _)).trans hr0.u_ge, hr0.u_le, hr0.b_ge,
          hr0.b_le⟩
      obtain ⟨s1, s2, s3, s4, s5, -, -⟩ := hs lam u n hr3
      have hb1 := hr0.b_ge
      have hbu : lam * n ≤ Real.sqrt u := by
        refine hr0.b_le.trans ?_
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ Real.log u ^ 2 := one_le_pow₀ hlogu
        nlinarith [mul_le_mul_of_nonneg_right hds1 (Real.sqrt_nonneg u),
          mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg u)]
      have hd' : ∀ v ∈ S, |v - u| ≤ Real.sqrt u / (2 * (lam * n)) := fun v hv => by
        refine (hd v hv).trans ?_
        have hsu1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 (by linarith)
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hlu : 4 * Real.sqrt u ≤ lam * l := by
        have h : 4 * Real.sqrt u / lam ≤ l := hX u hu
        rw [div_le_iff₀ h0] at h; linarith
      have hnl : n ≤ l := by
        have h : lam * n ≤ lam * l := by linarith [Real.sqrt_nonneg u]
        exact_mod_cast le_of_mul_le_mul_left h h0
      set k := tubeFreq lam n u with hk
      have hk0 : 0 < k := by linarith
      obtain ⟨m, w, T, hm, hw, ht⟩ := hr n k (tubeMu n lam u) s1 s3 (by linarith) s5
      have htest : ∀ (x : Site l) (i : Fin m) (y : Site n), ∃ (τ : Site l → ℂ)
          (D : Finset (Site l)), D.card ≤ ((T i).image fun q => q + y).card ∧
          (∀ s ∉ D, τ s = 0) ∧ ∑ s, ‖τ s‖ ^ 2 ≤ 1 ∧
          ∀ ψ : Site l → ℂ, ∑ s, star (τ s) * ψ s =
            ∑ q : Site n, star (w i (q - y)) * ((tubeChi (3 / 16) q : ℂ) *
              tubeRead n 0 (fun z : Plane =>
                stagger sg z * ψ (x.1 + (z.1 : ZMod l), x.2 + (z.2 : ZMod l))) q) := by
        intro x i y
        obtain ⟨-, w2, w3⟩ := hw i
        refine upper_test_vector sg hnl x (a := fun q => w i (q - y))
          (S := (T i).image fun q => q + y) (fun q hq => w2 _ fun h => hq
            (Finset.mem_image.2 ⟨q - y, h, by simp⟩))
          (le_of_eq ((Equiv.sum_comp (Equiv.subRight y) fun q => ‖w i q‖ ^ 2).trans w3))
          fun q => (tubeChi_facts n hn32 q).1 _
      choose τ D hD1 hD2 hD3 hD4 using htest
      set κ := 2 * (C * (Real.sqrt k / n ^ 2)) with hκ
      have hκ0 : 0 ≤ κ := by positivity
      set Bad := tubeBad n A lam u u (1 / 8) with hBad
      have hBadm : MeasurableSet Bad := (tubeBad_isOpen n A lam u u (1 / 8)).measurableSet
      set J := branchSet sg lam S with hJdef
      have hJ : MeasurableSet J := hJm hSm
      obtain ⟨ov, hov⟩ : ∃ ov : Site l → Fin m → Site n → (Site l → ℂ) → ℝ≥0∞,
          ov = fun x i y ψ => ENNReal.ofReal (‖∑ s, star (τ x i y s) * ψ s‖ ^ 2) := ⟨_, rfl⟩
      obtain ⟨mk, hmk⟩ : ∃ mk : Site l → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞,
          mk = fun x V ψ => Bad.indicator (fun _ => ENNReal.ofReal (vecOn ψ (tball x n) ^ 2))
            (tubeRead n 0 (torusPull x V)) := ⟨_, rfl⟩
      have hss : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
      have hs' := noiseLaw_sign (l := l) hsg
      -- a state of the cell
      have hstate : ∀ (V : Site l → ℝ) e ψ, e ∈ J →
          TorusState (invDisorder lam) (fun y => sg * V y) e ψ →
          (1 : ℝ≥0∞) ≤ ENNReal.ofReal (32 / (n : ℝ) ^ 2) *
            ∑ x, (ENNReal.ofReal κ * (∑ i, ∑ y, ov x i y ψ) + mk x V ψ) := by
        rintro V _ ψ ⟨v, hv, rfl⟩ hψ
        have h := upper_one_state (sg := sg) (μ := tubeMu n lam u) (B := fun x =>
          tubeRead n 0 (torusPull x V) ∈ Bad) hnl hn32 hC.le ht (τ := τ) hψ.2
          (fun x i y => hD4 x i y ψ) fun x hx =>
            hp lam u v n hr1 (hd' v hv) 0 _ _ hx (tubeEq_of_torus hsg h0 hψ n 0 x)
        have h1 : (1 : ℝ) ≤ 32 / (n : ℝ) ^ 2 * ∑ x : Site l, (κ *
            (∑ i, ∑ y, ‖∑ s, star (τ x i y s) * ψ s‖ ^ 2) +
          {x | tubeRead n 0 (torusPull x V) ∈ Bad}.indicator
            (fun x => vecOn ψ (tball x n) ^ 2) x) := by
          have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32 / (n : ℝ) ^ 2)
          refine le_trans (le_of_eq ?_) h2
          field_simp
        have ind0 : ∀ x : Site l, 0 ≤ {x | tubeRead n 0 (torusPull x V) ∈ Bad}.indicator
            (fun x => vecOn ψ (tball x n) ^ 2) x := fun x =>
          Set.indicator_nonneg (fun _ _ => by positivity) _
        have hterm : ∀ x : Site l, ENNReal.ofReal (κ *
            (∑ i, ∑ y, ‖∑ s, star (τ x i y s) * ψ s‖ ^ 2) +
              {x | tubeRead n 0 (torusPull x V) ∈ Bad}.indicator
                (fun x => vecOn ψ (tball x n) ^ 2) x) =
            ENNReal.ofReal κ * (∑ i, ∑ y, ov x i y ψ) + mk x V ψ := by
          intro x
          have e2 : ENNReal.ofReal ({x | tubeRead n 0 (torusPull x V) ∈ Bad}.indicator
              (fun x => vecOn ψ (tball x n) ^ 2) x) = mk x V ψ := by
            simp only [hmk]
            by_cases hx : tubeRead n 0 (torusPull x V) ∈ Bad
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem
                (show x ∈ {x : Site l | tubeRead n 0 (torusPull x V) ∈ Bad} from hx)]
            · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
                (show x ∉ {x : Site l | tubeRead n 0 (torusPull x V) ∈ Bad} from hx),
                ENNReal.ofReal_zero]
          rw [ENNReal.ofReal_add (by positivity) (ind0 x), ENNReal.ofReal_mul hκ0, e2,
            ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
          simp only [hov, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        rw [← ENNReal.ofReal_one]
        refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun x _ =>
          add_nonneg (by positivity) (ind0 x)]
        simp only [hterm]
      -- measurability of the marks after the change of sign
      have hphase : ∀ c : ℂ, ‖c‖ = 1 → ∀ x i y ψ, ov x i y (c • ψ) = ov x i y ψ := by
        intro c hc x i y ψ
        simp only [hov, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, norm_mul,
          hc, one_mul]
      have hovm : ∀ x i y, AEMeasurable
          (fun V => torusSum (invDisorder lam) J (fun _ ψ => ov x i y ψ) V) (noiseLaw l) :=
        fun x i y => torusSum_mark_aemeasurable hM hJ (m := fun _ _ ψ => ov x i y ψ)
          (by simp only [hov]; fun_prop) fun _ _ ψ c hc => hphase c hc x i y ψ
      have hovs : ∀ x i y, AEMeasurable (fun V => torusSum (invDisorder lam) J
          (fun _ ψ => ov x i y ψ) (fun y => sg * V y)) (noiseLaw l) ∧
          ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => ov x i y ψ) (fun y => sg * V y)
              ∂noiseLaw l =
            ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => ov x i y ψ) V ∂noiseLaw l := by
        intro x i y
        have h := hovm x i y
        refine ⟨h.comp_quasiMeasurePreserving hs'.quasiMeasurePreserving, ?_⟩
        rw [← hs'.map_eq] at h
        have h2 := lintegral_map' h hs'.measurable.aemeasurable
        rw [hs'.map_eq] at h2
        exact h2.symm
      have hmkm : ∀ x, AEMeasurable (fun V => torusSum (invDisorder lam) J (fun _ ψ => mk x V ψ)
          (fun y => sg * V y)) (noiseLaw l) := by
        intro x
        have h := torusSum_mark_aemeasurable (l := l) hM hJ
          (m := fun _ V ψ => mk x (fun y => sg * V y) ψ) (by
            have hr : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
                tubeRead n 0 (torusPull x fun y => sg * p.2.1 y) :=
              measurable_pi_iff.2 fun q => measurable_const.mul
                ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
            have hv : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
                ENNReal.ofReal (vecOn p.2.2 (tball x n) ^ 2) := by
              unfold vecOn; fun_prop
            simp only [hmk]
            exact hv.indicator (hr hBadm)) (fun _ V ψ c hc => by
            simp only [hmk, vecOn, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])
        refine (h.comp_quasiMeasurePreserving hs'.quasiMeasurePreserving).congr
          (Filter.Eventually.of_forall fun V => ?_)
        have e : (fun y => sg * (sg * V y)) = V := by
          funext y; rw [← mul_assoc, hss, one_mul]
        simp only [Function.comp_apply, e]
      -- the two means
      set R := lam * Real.sqrt (C * (n ^ 2 / Real.sqrt k)) with hR
      have hR0 : 0 ≤ R := by positivity
      have p1 : ∀ x i y, ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => ov x i y ψ)
          (fun y => sg * V y) ∂noiseLaw l ≤ ENNReal.ofReal R * volume S := by
        intro x i y
        rw [(hovs x i y).2]
        have h := tube_overlap_le hsg h0 hSm (D x i y) (hD2 x i y) (hD3 x i y)
        simp only [hov]
        refine h.trans ?_
        rw [hR]
        gcongr
        refine le_trans ?_ (hw i).1
        exact_mod_cast (hD1 x i y).trans Finset.card_image_le
      have p2 : ∀ x, ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => mk x V ψ)
          (fun y => sg * V y) ∂noiseLaw l ≤ ENNReal.ofReal C' * volume S := by
        intro x
        simp only [hmk]
        refine (hbad lam u n hr2 sg hsg S hSm hd' l (by linarith [Real.sqrt_nonneg u]) x).trans ?_
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hSm fun v hv => ENNReal.ofReal_le_ofReal ?_
        have hv0 : 0 ≤ v := by linarith [(hI (hSI hv)).1]
        have : Real.exp (-c * v ^ (3 / 4 : ℝ) / Real.sqrt (lam * n)) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_mul, neg_div]
          exact neg_nonpos.2 (by positivity)
        nlinarith
      have hint := upper_mean hstate (fun x i y => (hovs x i y).1) hmkm p1 p2
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ * (C * Real.sqrt k * (n ^ 2 * R)) + C' := ⟨_, rfl⟩
      have hQm : ENNReal.ofReal κ * ((m : ℝ≥0∞) * ((n : ℝ≥0∞) ^ 2 *
          (ENNReal.ofReal R * volume S))) + ENNReal.ofReal C' * volume S ≤
          ENNReal.ofReal Q * volume S := by
        have hm' : (m : ℝ≥0∞) ≤ ENNReal.ofReal (C * Real.sqrt k) := by
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hm
        have e : ENNReal.ofReal Q = ENNReal.ofReal κ * (ENNReal.ofReal (C * Real.sqrt k) *
            ((n : ℝ≥0∞) ^ 2 * ENNReal.ofReal R)) + ENNReal.ofReal C' := by
          rw [hQ, ENNReal.ofReal_add (by positivity) hC'.le, ENNReal.ofReal_mul hκ0,
            ENNReal.ofReal_mul (p := C * Real.sqrt k) (by positivity),
            ENNReal.ofReal_mul (p := (n : ℝ) ^ 2) (by positivity),
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
        rw [e, add_mul]
        refine add_le_add ?_ le_rfl
        simp only [mul_assoc]
        gcongr
      have hlast : ENNReal.ofReal (32 / (n : ℝ) ^ 2) * (ENNReal.ofReal Q * volume S) ≤
          ENNReal.ofReal (lam ^ 2) * ∫⁻ v in S,
            ENNReal.ofReal (K * v ^ (1 / 4 : ℝ) * Real.sqrt (Real.log v)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← setLIntegral_const,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hSm fun v hv => ?_
        rw [← ENNReal.ofReal_mul (by positivity), hQ]
        exact ENNReal.ofReal_le_ofReal
          (hnum lam u v n h0 (by linarith) hb1 (hd v hv) hblow)
      -- the count per site
      have hsign : ∫⁻ ω, torusSum (invDisorder lam) J (fun _ (_ : Site l → ℂ) => 1) ω
          ∂noiseLaw l =
          ∫⁻ V, torusSum (invDisorder lam) J (fun _ (_ : Site l → ℂ) => 1)
            (fun y => sg * V y) ∂noiseLaw l := by
        have hae := torusSum_mark_aemeasurable (l := l) hM hJ (m := fun _ _ _ => 1)
          measurable_const fun _ _ _ _ _ => rfl
        rw [← hs'.map_eq] at hae
        have h := lintegral_map' hae hs'.measurable.aemeasurable
        rwa [hs'.map_eq] at h
      have hl2 : ((l : ℝ≥0∞) ^ 2) ≠ 0 := by simp [hl.ne']
      have hl3 : ((l : ℝ≥0∞) ^ 2) ≠ ⊤ := by simp
      simp only [Space.total, Space.intensity]
      rw [hsign, ENNReal.div_le_iff hl2 hl3]
      refine hint.trans ?_
      calc _ ≤ ENNReal.ofReal (32 / (n : ℝ) ^ 2) *
              ((l : ℝ≥0∞) ^ 2 * (ENNReal.ofReal Q * volume S)) := by gcongr
        _ = ENNReal.ofReal (32 / (n : ℝ) ^ 2) * (ENNReal.ofReal Q * volume S) *
              (l : ℝ≥0∞) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_left hlast _)
    (Set.Subset.refl I) hIm
  rwa [withDensity_apply _ hIm, withDensity_apply _ hIm] at key

/-! ### The plane -/

/-- The scaled energy of the energy `±(B_λ - λ² v)` is `v`, §2.1 [sec:intro]. -/
private theorem upper_scaled_branch {sg lam : ℝ} (hs : IsEdgeSign sg) (h0 : 0 < lam) (u : ℝ) :
    invDisorder lam * (shiftedEdge lam - sg * branchEnergy sg lam u) = u := by
  have h2 : sg * sg = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h3 : lam ^ 2 ≠ 0 := by positivity
  unfold branchEnergy invDisorder
  rw [← mul_assoc sg, h2]; field_simp; ring

/-- A torus of side at least `4 √b / λ` is large enough at every energy `u ≤ b`. -/
private theorem upper_side_ok {lam : ℝ} (h0 : 0 < lam) {l : ℕ} (hl : 0 < l) {b : ℝ}
    (hlb : ⌈4 * Real.sqrt b / lam⌉₊ ≤ l) {u : ℝ} (hu : u ≤ b) :
    (Space.torus l hl).SideGE (4 * Real.sqrt u / lam) := by
  have h1 := (Nat.le_ceil (4 * Real.sqrt b / lam)).trans (Nat.cast_le.2 hlb)
  refine le_trans ?_ h1
  have := Real.sqrt_le_sqrt hu
  gcongr

/-- The end points of a window carry no length. -/
private theorem upper_cut_ae {a b : ℝ} {I : Set ℝ} (hI : I ⊆ Set.Icc a b) :
    (I ∩ Set.Ioo a b : Set ℝ) =ᵐ[volume] I := by
  refine ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 Set.inter_subset_left, measure_empty], ?_⟩
  refine measure_mono_null (t := {a, b}) (fun u hu => ?_) ((Set.toFinite _).measure_zero _)
  have h := hI hu.1
  by_contra hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  exact hu.2 ⟨hu.1, lt_of_le_of_ne h.1 (Ne.symm hc.1), lt_of_le_of_ne h.2 hc.2⟩

/-- The upper half of (73.1) [tube:dos] on the plane. -/
theorem tube_upper_plane : ∃ C u₀ : ℝ, 0 < C ∧ 1 < u₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg,
    IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam), MeasurableSet I →
      Space.plane.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) ≤
        ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I,
          ENNReal.ofReal (C * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)) := by
  obtain ⟨C, u₀, hC, hu₀, h⟩ := tube_upper_torus
  refine ⟨C, u₀, hC, hu₀, fun lam h0 sg hs I hI hIm => ?_⟩
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hm : ∀ {S : Set ℝ}, MeasurableSet S → MeasurableSet (branchSet sg lam S) :=
    fun h => (measurableSet_branchSet_iff hs h0 _).2 h
  set b := edgeShift lam with hb
  obtain ⟨sc, hsc⟩ : ∃ sc : ℝ → ℝ, sc = fun E => invDisorder lam * (shiftedEdge lam - sg * E) :=
    ⟨_, rfl⟩
  have hscc : Continuous sc := by rw [hsc]; fun_prop
  have hscb : ∀ u, sc (branchEnergy sg lam u) = u := fun u => by
    rw [hsc]; exact upper_scaled_branch hs h0 u
  have hmem : ∀ (S : Set ℝ) E, E ∈ branchSet sg lam S ↔ sc E ∈ S := fun S E => by
    rw [hsc]; exact mem_branchSet_iff hs h0 S E
  have hopen : IsOpen (branchSet sg lam (Set.Ioo u₀ b)) := by
    have e : branchSet sg lam (Set.Ioo u₀ b) = sc ⁻¹' Set.Ioo u₀ b := Set.ext (hmem _)
    rw [e]; exact isOpen_Ioo.preimage hscc
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → ℝ≥0∞, w = fun e =>
      ENNReal.ofReal (C * sc e ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (sc e))) := ⟨_, rfl⟩
  have hw : Measurable w := by
    have := hscc.measurable
    rw [hwdef]; fun_prop
  have hwJ : ∀ S : Set ℝ, ∫⁻ e in branchSet sg lam S, w e = ENNReal.ofReal (lam ^ 2) *
      ∫⁻ u in S, ENNReal.ofReal (C * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)) := by
    intro S
    rw [lintegral_branchSet hs h0]
    simp only [hwdef, hscb]
  have key := total_le_of_tori hM hopen hw
    (fun K hK hKG => by
      have hc : ∫⁻ _ in K, ENNReal.ofReal (C * b ^ (1 / 4 : ℝ) * Real.sqrt (Real.log b)) ≠ ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_ne_top
      refine ne_top_of_le_ne_top hc (setLIntegral_mono' hK.measurableSet fun e he => ?_)
      have := (hmem _ _).1 (hKG he)
      have p : 0 < sc e := by linarith [this.1]
      simp only [hwdef]
      refine ENNReal.ofReal_le_ofReal ?_
      have q := this.2.le
      have q0 : 0 ≤ C * b ^ (1 / 4 : ℝ) := by have := p.trans_le q; positivity
      gcongr)
    ⌈4 * Real.sqrt b / lam⌉₊ (fun l hl hlb J hJ hJm => by
      have e : branchSet sg lam (branchEnergy sg lam ⁻¹' J) = J := branchSet_preimage hs h0 J
      have hp : branchEnergy sg lam ⁻¹' J ⊆ Set.Ioo u₀ b := by
        intro u hu
        have := (hmem _ _).1 (hJ hu)
        rwa [hscb] at this
      have hpm : MeasurableSet (branchEnergy sg lam ⁻¹' J) :=
        (by unfold branchEnergy; fun_prop : Measurable (branchEnergy sg lam)) hJm
      have t := h lam h0 sg hs _ (hp.trans Set.Ioo_subset_Icc_self) hpm l hl
        fun u hu => upper_side_ok h0 hl hlb (hp hu).2.le
      rw [e, ← hwJ, e] at t
      exact t)
    (J := branchSet sg lam (I ∩ Set.Ioo u₀ b)) (Set.image_mono Set.inter_subset_right)
    (hm (hIm.inter measurableSet_Ioo))
  -- the end points carry no state
  have hae : (I ∩ Set.Ioo u₀ b : Set ℝ) =ᵐ[volume] I := upper_cut_ae hI
  have hbr : branchSet sg lam (I ∩ Set.Ioo u₀ b) =ᵐ[volume] branchSet sg lam I := by
    have h1 : volume (branchSet sg lam (I \ (I ∩ Set.Ioo u₀ b))) = 0 := by
      rw [volume_branchSet hs h0, (ae_eq_set.1 hae).2, mul_zero]
    refine ae_eq_set.2 ⟨?_, measure_mono_null ?_ h1⟩
    · rw [Set.sdiff_eq_empty.2 (show branchSet sg lam (I ∩ Set.Ioo u₀ b) ⊆ branchSet sg lam I from
        Set.image_mono Set.inter_subset_left), measure_empty]
    · rintro _ ⟨⟨u, hu, rfl⟩, hn⟩
      exact ⟨u, ⟨hu, fun h => hn ⟨u, h, rfl⟩⟩, rfl⟩
  obtain ⟨ρ, -, -, hρ⟩ := Space.plane.exists_density hM
  have htot : Space.plane.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) =
      Space.plane.total (invDisorder lam) (branchSet sg lam (I ∩ Set.Ioo u₀ b)) (fun _ => 1) := by
    rw [hρ _ _ (hm hIm) measurable_const,
      hρ _ _ (hm (hIm.inter measurableSet_Ioo)) measurable_const]
    exact (setLIntegral_congr hbr).symm
  rw [htot]
  refine key.trans (le_of_eq ?_)
  rw [hwJ, setLIntegral_congr hae]

/-! ### Both kinds of space -/

/-- The upper half of (73.1) [tube:dos] on tori and on the plane, with one set of constants. -/
theorem tube_upper : ∃ C u₀ : ℝ, 0 < C ∧ 1 < u₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg,
    IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam), MeasurableSet I → ∀ X : Space,
      (∀ u ∈ I, X.SideGE (4 * Real.sqrt u / lam)) →
        X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) ≤
          ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I,
            ENNReal.ofReal (C * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)) := by
  obtain ⟨C₁, u₁, hC₁, hu₁, h⟩ := tube_upper_torus
  obtain ⟨C₂, u₂, hC₂, hu₂, h'⟩ := tube_upper_plane
  refine ⟨max C₁ C₂, max u₁ u₂, lt_max_of_lt_left hC₁, lt_max_of_lt_left hu₁, ?_⟩
  intro lam h0 sg hs I hI hIm X hX
  have key : ∀ C ≤ max C₁ C₂, ENNReal.ofReal (lam ^ 2) *
      ∫⁻ u in I, ENNReal.ofReal (C * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)) ≤
      ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I,
        ENNReal.ofReal (max C₁ C₂ * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)) := by
    intro C hC
    gcongr ENNReal.ofReal (lam ^ 2) * ?_
    refine setLIntegral_mono' hIm fun u hu => ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ u ^ (1 / 4 : ℝ) :=
      Real.rpow_nonneg (by linarith [(le_max_left u₁ u₂).trans (hI hu).1]) _
    gcongr
  cases X with
  | plane =>
    exact (h' lam h0 sg hs I (fun u hu => ⟨(le_max_right _ _).trans (hI hu).1, (hI hu).2⟩)
      hIm).trans (key _ (le_max_right _ _))
  | torus l hl =>
    exact (h lam h0 sg hs I (fun u hu => ⟨(le_max_left _ _).trans (hI hu).1, (hI hu).2⟩)
      hIm l hl hX).trans (key _ (le_max_left _ _))

end AndersonEdge
