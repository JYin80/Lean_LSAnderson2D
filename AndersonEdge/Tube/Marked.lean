module

public import AndersonEdge.Count.Branch
public import AndersonEdge.Plane.Transfer
public import AndersonEdge.Tube.Event
public import AndersonEdge.Window.Marked

/-!
# The spectral weight of bad squares

(73.14) [tube:bad] on tori and on the plane, for the energies in one interval on which the bad event
is fixed. The variable `V` is the potential after the change of sign at the lower edge.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {sg lam : ℝ}

/-! ### (73.14) [tube:bad] on tori -/

/-- Residues modulo `l` are injective on `[0, n)` for `n ≤ l`, §73.4 [tube:annulus]. -/
private theorem marked_cast_inj {l n : ℕ} (hnl : n ≤ l) {s t : ℤ} (h1 : 0 ≤ s) (h2 : s < n)
    (h3 : 0 ≤ t) (h4 : t < n) (h : (s : ZMod l) = t) : s = t := by
  have h5 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
  omega

/-- An event of one square has the same probability on every torus that contains the square,
§73.4 [tube:annulus]. -/
private theorem marked_read_law {l n : ℕ} [NeZero l] [NeZero n] (hnl : n ≤ l) (x : Site l)
    {B : Set (Site n → ℝ)} (hB : MeasurableSet B) :
    noiseLaw l {V | tubeRead n 0 (torusPull x V) ∈ B} = noiseLaw n B := by
  have hr : Measurable fun ω : Plane → ℝ => tubeRead n 0 ω :=
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  have hF : Measurable fun ω : Plane → ℝ => B.indicator (fun _ => (1 : ℝ≥0∞)) (tubeRead n 0 ω) :=
    (measurable_const.indicator hB).comp hr
  have hD : ∀ ω ω' : Plane → ℝ, (∀ y ∈ square 0 n, ω y = ω' y) →
      B.indicator (fun _ => (1 : ℝ≥0∞)) (tubeRead n 0 ω) =
        B.indicator (fun _ => (1 : ℝ≥0∞)) (tubeRead n 0 ω') := by
    intro ω ω' h
    have : tubeRead n 0 ω = tubeRead n 0 ω' := by
      funext q
      refine h _ ?_
      have h1 := ZMod.val_lt q.1
      have h2 := ZMod.val_lt q.2
      simp only [square, Finset.mem_product, Finset.mem_Ico, Prod.fst_zero, Prod.snd_zero]
      omega
    rw [this]
  have hp : ∀ {l : ℕ} [NeZero l] (x : Site l), Measurable fun V : Site l → ℝ =>
      tubeRead n 0 (torusPull x V) := fun x =>
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  have h1 := lintegral_torusPull x hnl hF hD
  have h2 := lintegral_torusPull (0 : Site n) le_rfl hF hD
  have h3 : ∀ W : Site n → ℝ, tubeRead n 0 (torusPull (0 : Site n) W) = W := by
    intro W; funext q
    simp [tubeRead, torusPull]
  simp only [h3] at h2
  rw [← h2] at h1
  have e1 := lintegral_indicator_one (μ := noiseLaw l) (hp x hB)
  have e2 := lintegral_indicator_one (μ := noiseLaw n) hB
  exact (e1.symm.trans h1).trans e2

/-- A step along the normalized constant vector of a set restricts to a vector of norm at most one
on the square of side `n`, before (73.12) [tube:prob]. -/
private theorem marked_step_sum {l n : ℕ} [NeZero l] [NeZero n] (hnl : n ≤ l) (x : Site l)
    (D : Finset (Site l)) {t : ℝ} (ht : |t| ≤ 1) :
    ∑ q : Site n, (tubeRead n 0 (torusPull x fun y =>
      if y ∈ D then t / Real.sqrt D.card else 0) q) ^ 2 ≤ 1 := by
  classical
  let φ : Site n → Site l := fun q =>
    (x.1 + (((0 : ℤ) + q.1.val : ℤ) : ZMod l), x.2 + (((0 : ℤ) + q.2.val : ℤ) : ZMod l))
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ, Prod.mk.injEq, add_right_inj] at hab
    have h1 := ZMod.val_lt a.1
    have h2 := ZMod.val_lt a.2
    have h3 := ZMod.val_lt b.1
    have h4 := ZMod.val_lt b.2
    have k1 := marked_cast_inj hnl (by omega) (by omega) (by omega) (by omega) hab.1
    have k2 := marked_cast_inj hnl (by omega) (by omega) (by omega) (by omega) hab.2
    exact Prod.ext (ZMod.val_injective n (by omega)) (ZMod.val_injective n (by omega))
  have e : ∀ q : Site n, tubeRead n 0 (torusPull x fun y =>
      if y ∈ D then t / Real.sqrt D.card else 0) q =
        if φ q ∈ D then t / Real.sqrt D.card else 0 := fun q => by
    simp only [tubeRead, torusPull, φ, Prod.fst_zero, Prod.snd_zero]
  simp only [e]
  calc ∑ q : Site n, (if φ q ∈ D then t / Real.sqrt D.card else 0) ^ 2
      = ∑ y ∈ Finset.univ.image φ, (if y ∈ D then t / Real.sqrt D.card else 0) ^ 2 :=
        (Finset.sum_image (f := fun y => (if y ∈ D then t / Real.sqrt D.card else 0) ^ 2)
          fun _ _ _ _ h => hφ h).symm
    _ ≤ ∑ y, (if y ∈ D then t / Real.sqrt D.card else 0) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = D.card * (t / Real.sqrt D.card) ^ 2 := by
        simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        rcases Nat.eq_zero_or_pos D.card with h | h
        · simp [h]
        · have : (0 : ℝ) < D.card := by exact_mod_cast h
          rw [mul_div_cancel₀ _ this.ne']
          exact (sq_le_one_iff_abs_le_one t).2 ht

/-- A cube is absorbed by `e^{c√u}`, the absorption in the proof of (73.14) [tube:bad]. -/
private theorem marked_poly_exp {c : ℝ} (hc : 0 < c) {K : ℝ} (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧
    ∀ u : ℝ, 0 ≤ u → K * u ^ 3 ≤ C * Real.exp (c * Real.sqrt u) := by
  refine ⟨K * (720 / c ^ 6), by positivity, fun u hu => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * Real.sqrt u) (by positivity) 6
  have h1 : Real.sqrt u ^ 6 = u ^ 3 := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hu]
  rw [mul_pow, h1, show ((Nat.factorial 6 : ℕ) : ℝ) = 720 by norm_num [Nat.factorial],
    div_le_iff₀ (by norm_num)] at h
  rw [mul_assoc]
  gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The scales of the ball of radius `n + 4L₁` used in the proof of (73.14) [tube:bad]. -/
private theorem marked_ball_scales {ds u₀ u : ℝ} {n l : ℕ} (hds : ds ≤ 1) (hu₀ : 9 ≤ u₀)
    (hr : TubeRange ds u₀ lam u n) (hl : 3 * Real.sqrt u ≤ lam * l) :
    lam ≤ 1 ∧ lam * Real.sqrt u ≤ 1 ∧ scaleLen lam u ≤ n ∧
      2 * (n + 4 * scaleLen lam u) + 2 ≤ l ∧ (n : ℝ) / scaleLen lam u ≤ u := by
  have h0 := hr.lam_pos
  have hu : 9 ≤ u := hu₀.trans hr.u_ge
  have hsq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ u)
  have hs3 : 3 ≤ Real.sqrt u := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hl2 : 2 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    refine le_trans ?_ hu
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have hb : 4 * (lam * n) ≤ Real.sqrt u := by
    have h1 := hr.b_le
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 4 ≤ Real.log u ^ 2 := by nlinarith
    have h3 : 0 ≤ lam * n := by linarith [hr.b_ge]
    nlinarith [mul_le_mul_of_nonneg_left h2 h3,
      mul_le_mul_of_nonneg_right hds (Real.sqrt_nonneg u)]
  have hlam : lam * Real.sqrt u ≤ 1 ∧ lam ≤ 1 := by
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
    have h4 : Real.sqrt u ≤ Real.exp u := by
      have := Real.add_one_le_exp u
      nlinarith
    constructor
    · calc lam * Real.sqrt u ≤ Real.exp (-u) * Real.exp u := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    · exact h3.trans (Real.exp_le_one_iff.2 (by linarith))
  have hh : 0 < lam * Real.sqrt u := by positivity
  have hL : scaleLen lam u = ⌈1 / (lam * Real.sqrt u)⌉₊ := by simp only [scaleLen, formLen]
  have hL1 : 1 / (lam * Real.sqrt u) ≤ scaleLen lam u := hL ▸ Nat.le_ceil _
  have hL2 : (scaleLen lam u : ℝ) ≤ 1 / (lam * Real.sqrt u) + 1 := by
    rw [hL]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hL0 : (0 : ℝ) < scaleLen lam u := lt_of_lt_of_le (by positivity) hL1
  refine ⟨hlam.2, hlam.1, ?_, ?_, ?_⟩
  · rw [hL, Nat.ceil_le, div_le_iff₀ hh]
    nlinarith [hr.b_ge]
  · have h1 : lam * scaleLen lam u ≤ 1 / Real.sqrt u + lam := by
      calc lam * scaleLen lam u ≤ lam * (1 / (lam * Real.sqrt u) + 1) := by gcongr
        _ = _ := by field_simp
    have h2 : 1 / Real.sqrt u ≤ 1 / 3 := by gcongr
    have h3 : lam * (2 * (n + 4 * scaleLen lam u) + 2) ≤ lam * l := by
      have h9 : lam ≤ 1 / 3 := by
        have := hlam.1
        rw [le_div_iff₀ (by norm_num)]
        nlinarith
      nlinarith
    exact_mod_cast le_of_mul_le_mul_left h3 h0
  · rw [div_le_iff₀ hL0]
    calc (n : ℝ) = lam * n * Real.sqrt u * (1 / (lam * Real.sqrt u)) := by field_simp
      _ ≤ Real.sqrt u * Real.sqrt u * scaleLen lam u := by
          gcongr
          linarith [hr.b_ge]
      _ = u * scaleLen lam u := by rw [Real.mul_self_sqrt (by linarith)]

/-- The range of Theorem 31 [tube:thm] with `d_* ≤ 1` lies in the range with the constant one and a
smaller threshold. -/
private theorem marked_range_one {ds u₀ u₁ u : ℝ} {n : ℕ} (h : TubeRange ds u₀ lam u n)
    (hd : ds ≤ 1) (hu : u₁ ≤ u₀) : TubeRange 1 u₁ lam u n where
  lam_pos := h.lam_pos
  u_ge := hu.trans h.u_ge
  u_le := h.u_le
  b_ge := h.b_ge
  b_le := h.b_le.trans (by gcongr)

/-- The indicator of the preimage of an event, at a point. Used for (73.14) [tube:bad]. -/
private theorem marked_indicator_preimage {α β : Type*} (f : α → β) (B : Set β) (c : ℝ≥0∞) (a : α) :
    {a | f a ∈ B}.indicator (fun _ => c) a = B.indicator (fun _ => c) (f a) := by
  classical
  simp [Set.indicator_apply]

/-- (73.14) [tube:bad] on tori, on a ball that contains the square, for both edges. -/
theorem tube_bad_torus (A : ℕ) : ∃ ds c C u₀ : ℝ, 0 < ds ∧ ds ≤ 1 ∧ 0 < c ∧ 0 < C ∧ 1 < u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange ds u₀ lam u n → ∀ sg, IsEdgeSign sg →
      ∀ I : Set ℝ, MeasurableSet I → (∀ v ∈ I, |v - u| ≤ Real.sqrt u / (2 * (lam * n))) →
      ∀ (l : ℕ) [NeZero l], 3 * Real.sqrt u ≤ lam * l → ∀ x : Site l,
        ∫⁻ V, torusSum (invDisorder lam) (branchSet sg lam I) (fun _ ψ =>
            (tubeBad n A lam u u (1 / 8)).indicator
              (fun _ => ENNReal.ofReal (vecOn ψ (tball x n) ^ 2)) (tubeRead n 0 (torusPull x V)))
            (fun y => sg * V y) ∂noiseLaw l ≤
          ∫⁻ v in I, ENNReal.ofReal
            (C * Real.exp (-c * v ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) := by
  obtain ⟨c₀, u₁, hc₀, -, -, hsh⟩ := tubeBad_shift A
  obtain ⟨ds, c, C, u₂, hds, hds1, hc, hC, -, hp⟩ := tubeBad_prob A hc₀
  obtain ⟨Cm, hCm, hm⟩ := marked_le (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, hpoly⟩ := marked_poly_exp (c := c / 4) (by positivity)
    (K := Cm * 2 * Real.sqrt C) (by positivity)
  refine ⟨ds, c / 8, C₃, max 9 (max u₁ u₂), hds, hds1, by positivity, hC₃,
    lt_max_of_lt_left (by norm_num), ?_⟩
  intro lam u n _ hr sg hs I hIm hI l _ hl x
  have h0 := hr.lam_pos
  have h9 : 9 ≤ u := (le_max_left _ _).trans hr.u_ge
  have hu : 0 < u := by linarith
  have hsq := Real.sq_sqrt hu.le
  have hsp := Real.sqrt_pos.2 hu
  obtain ⟨g1, g2, g4, g5, g6⟩ := marked_ball_scales hds1 (le_max_left _ _) hr hl
  have hnl : n ≤ l := by omega
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hJ : MeasurableSet (branchSet sg lam I) := (measurableSet_branchSet_iff hs h0 _).2 hIm
  have hss : sg * sg = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hb1 : Real.sqrt u / (2 * (lam * n)) ≤ Real.sqrt u / 2 := by
    have := hr.b_ge
    gcongr; linarith
  have hv : ∀ v ∈ I, 0 ≤ v ∧ v ≤ 2 * u := fun v hv => by
    have h := abs_le.1 ((hI v hv).trans hb1)
    have : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 (by linarith)
    constructor <;> nlinarith [h.1, h.2]
  obtain ⟨B, hB⟩ : ∃ B, B = tubeBad n A lam u u (1 / 8) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = tubeBad n A lam u (c₀ * u) (1 / 16) := ⟨_, rfl⟩
  have hBm : MeasurableSet B := hB ▸ (tubeBad_isOpen n A lam u _ _).measurableSet
  have hB'm : MeasurableSet B' := hB' ▸ (tubeBad_isOpen n A lam u _ _).measurableSet
  rw [← hB]
  have hpm : ∀ {S : Set (Site n → ℝ)}, MeasurableSet S →
      MeasurableSet {V : Site l → ℝ | tubeRead n 0 (torusPull x V) ∈ S} := fun h =>
    (measurable_pi_iff.2 fun q => measurable_pi_apply _ :
      Measurable fun V : Site l → ℝ => tubeRead n 0 (torusPull x V)) h
  have hP : noiseLaw l {V : Site l → ℝ | tubeRead n 0 (torusPull x V) ∈ B'} ≤
      ENNReal.ofReal (C * Real.exp (-c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) := by
    rw [marked_read_law hnl x hB'm, hB']
    exact hp lam u n ⟨h0, ((le_max_right _ _).trans (le_max_right _ _)).trans hr.u_ge, hr.u_le,
      hr.b_ge, hr.b_le⟩
  have key := hm sg lam u 2 hs h0 g1 (by linarith) g2 (by norm_num) _ hJ (by
    rintro _ ⟨v, hvI, rfl⟩
    have : sg * branchEnergy sg lam v - shiftedEdge lam = -(lam ^ 2 * v) := by
      unfold branchEnergy; rw [← mul_assoc, hss]; ring
    rw [this, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (hv v hvI).1), mul_pow, hsq]
    nlinarith [(hv v hvI).2, mul_le_mul_of_nonneg_left (hv v hvI).2 (sq_nonneg lam)])
    l x n g4 g5 {V | tubeRead n 0 (torusPull x V) ∈ B} {V | tubeRead n 0 (torusPull x V) ∈ B'}
    (hpm hBm) (hpm hB'm)
    (fun V hV t ht => by
      have h := hsh lam u n (marked_range_one hr hds1 ((le_max_left _ _).trans (le_max_right _ _)))
        _ (hB ▸ hV) _ (marked_step_sum hnl x (tball x (n + 4 * scaleLen lam u)) ht)
      rw [← hB'] at h
      have e : (tubeRead n 0 (torusPull x fun y => V y +
          if y ∈ tball x (n + 4 * scaleLen lam u) then
            t / Real.sqrt (tball x (n + 4 * scaleLen lam u)).card else 0)) =
          fun q => tubeRead n 0 (torusPull x V) q + tubeRead n 0 (torusPull x fun y =>
            if y ∈ tball x (n + 4 * scaleLen lam u) then
              t / Real.sqrt (tball x (n + 4 * scaleLen lam u)).card else 0) q := by
        funext q
        simp only [tubeRead, torusPull]
      rw [Set.mem_ofPred_eq, e]
      exact h)
  have hind : ∀ (ψ : Site l → ℂ) (V : Site l → ℝ),
      {V : Site l → ℝ | tubeRead n 0 (torusPull x V) ∈ B}.indicator
          (fun _ => ENNReal.ofReal (vecOn ψ (tball x n) ^ 2)) V =
        B.indicator (fun _ => ENNReal.ofReal (vecOn ψ (tball x n) ^ 2))
          (tubeRead n 0 (torusPull x V)) := fun ψ V =>
    marked_indicator_preimage (fun V : Site l → ℝ => tubeRead n 0 (torusPull x V)) B _ V
  simp only [hind] at key
  refine key.trans ?_
  -- the numbers
  obtain ⟨X, hX⟩ : ∃ X, X = u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n) := ⟨_, rfl⟩
  have hb0 : 0 < lam * n := by linarith [hr.b_ge]
  have hbu : lam * n ≤ Real.sqrt u := by
    have hlog : 1 ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu]; linarith [Real.exp_one_lt_d9]
    refine hr.b_le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ Real.log u ^ 2 := one_le_pow₀ hlog
    nlinarith [mul_le_mul_of_nonneg_right hds1 hsp.le, mul_le_mul_of_nonneg_left this hsp.le]
  have hXu : Real.sqrt u ≤ X := by
    rw [hX, le_div_iff₀ (Real.sqrt_pos.2 hb0)]
    calc Real.sqrt u * Real.sqrt (lam * n) ≤ Real.sqrt u * Real.sqrt (Real.sqrt u) := by gcongr
      _ = u ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
        norm_num
  have hP2 : noiseLaw l {V : Site l → ℝ | tubeRead n 0 (torusPull x V) ∈ B'} ^ (1 - 1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt C * Real.exp (-(c / 2) * X)) := by
    refine (ENNReal.rpow_le_rpow hP (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_mul hC.le,
      Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
    congr 3
    rw [hX]; ring
  rw [volume_branchSet hs h0]
  have hnum : Cm * Real.sqrt u * ((lam * Real.sqrt u) ^ 2)⁻¹ * ((n : ℝ) / scaleLen lam u) ^ 3 * 2 *
      lam ^ 2 * (Real.sqrt C * Real.exp (-(c / 2) * X)) ≤ C₃ * Real.exp (-(c / 4) * X) := by
    have h1 : Cm * Real.sqrt u * ((lam * Real.sqrt u) ^ 2)⁻¹ * ((n : ℝ) / scaleLen lam u) ^ 3 * 2 *
        lam ^ 2 = Cm * 2 * (Real.sqrt u / u) * ((n : ℝ) / scaleLen lam u) ^ 3 := by
      rw [mul_pow, hsq]; field_simp
    have h2 : Real.sqrt u / u ≤ 1 := by
      rw [div_le_one hu]
      have : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 (by linarith)
      nlinarith
    calc _ ≤ Cm * 2 * 1 * u ^ 3 * (Real.sqrt C * Real.exp (-(c / 2) * X)) := by
          rw [h1]; gcongr
      _ = Cm * 2 * Real.sqrt C * u ^ 3 * Real.exp (-(c / 2) * X) := by ring
      _ ≤ C₃ * Real.exp (c / 4 * Real.sqrt u) * Real.exp (-(c / 2) * X) := by
          exact mul_le_mul_of_nonneg_right (hpoly u hu.le) (Real.exp_pos _).le
      _ ≤ C₃ * Real.exp (c / 4 * X) * Real.exp (-(c / 2) * X) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc _ ≤ ENNReal.ofReal (Cm * Real.sqrt u * ((lam * Real.sqrt u) ^ 2)⁻¹ *
          ((n : ℝ) / scaleLen lam u) ^ 3 * 2) * (ENNReal.ofReal (lam ^ 2) * volume I) *
          ENNReal.ofReal (Real.sqrt C * Real.exp (-(c / 2) * X)) := by gcongr
    _ = ENNReal.ofReal (Cm * Real.sqrt u * ((lam * Real.sqrt u) ^ 2)⁻¹ *
          ((n : ℝ) / scaleLen lam u) ^ 3 * 2 * lam ^ 2 *
            (Real.sqrt C * Real.exp (-(c / 2) * X))) * volume I := by
        rw [ENNReal.ofReal_mul (q := Real.sqrt C * Real.exp (-(c / 2) * X)) (by positivity),
          ENNReal.ofReal_mul (q := lam ^ 2) (by positivity)]
        ring
    _ ≤ ENNReal.ofReal (C₃ * Real.exp (-(c / 4) * X)) * volume I := by gcongr
    _ = ∫⁻ _ in I, ENNReal.ofReal (C₃ * Real.exp (-(c / 4) * X)) := (setLIntegral_const _ _).symm
    _ ≤ _ := by
        refine setLIntegral_mono' hIm fun v hvI => ENNReal.ofReal_le_ofReal ?_
        have h1 : v ^ (3 / 4 : ℝ) ≤ 2 * u ^ (3 / 4 : ℝ) := by
          refine (Real.rpow_le_rpow (hv v hvI).1 (hv v hvI).2 (by norm_num)).trans ?_
          rw [Real.mul_rpow (by norm_num) hu.le]
          gcongr
          calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have h2 : v ^ (3 / 4 : ℝ) / Real.sqrt (lam * n) ≤ 2 * X := by
          rw [hX, ← mul_div_assoc]; gcongr
        gcongr C₃ * Real.exp ?_
        rw [neg_mul (c / 8), neg_div, mul_div_assoc]
        nlinarith

/-! ### The local mark -/

/-- A local mark for the passage to the plane, §73.6 [tube:packets]: the mass on the square times
the indicator of an open event of the potential on it. -/
theorem tube_localMark (n : ℕ) [NeZero n] {S : Set (Site n → ℝ)} (hS : IsOpen S) (sg : ℝ) :
    LocalMark (square 0 n) fun (ω : Plane → ℝ) (ψ : Plane → ℂ) =>
      S.indicator (fun _ => ∑ x ∈ square 0 n, ‖ψ x‖ₑ ^ 2) (tubeRead n 0 fun x => sg * ω x) := by
  have hmem : ∀ q : Site n, ((0 : Plane).1 + (q.1.val : ℤ), (0 : Plane).2 + (q.2.val : ℤ)) ∈
      square 0 n := fun q => by
    have h1 := ZMod.val_lt q.1
    have h2 := ZMod.val_lt q.2
    simp only [square, Finset.mem_product, Finset.mem_Ico, Prod.fst_zero, Prod.snd_zero]
    omega
  refine ⟨?_, fun ω ω' ψ ψ' hω hψ => ?_, fun ω => ?_, fun ω c ψ => ?_, 1, fun ω ψ => ?_⟩
  · have hr : Measurable fun p : (Plane → ℝ) × (Plane → ℂ) =>
        tubeRead n 0 fun x => sg * p.1 x :=
      measurable_pi_iff.2 fun q =>
        measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)
    have hsum : Measurable fun p : (Plane → ℝ) × (Plane → ℂ) =>
        ∑ x ∈ square 0 n, ‖p.2 x‖ₑ ^ 2 :=
      Finset.measurable_sum _ fun x _ =>
        ((measurable_pi_apply x).comp measurable_snd).eNorm.pow_const 2
    have e : (fun p : (Plane → ℝ) × (Plane → ℂ) =>
        S.indicator (fun _ => ∑ x ∈ square 0 n, ‖p.2 x‖ₑ ^ 2) (tubeRead n 0 fun x => sg * p.1 x)) =
        {p : (Plane → ℝ) × (Plane → ℂ) | (tubeRead n 0 fun x => sg * p.1 x) ∈ S}.indicator
          fun p => ∑ x ∈ square 0 n, ‖p.2 x‖ₑ ^ 2 := by
      classical
      funext p
      simp [Set.indicator_apply]
    rw [e]
    exact hsum.indicator (hr hS.measurableSet)
  · have h1 : (tubeRead n 0 fun x => sg * ω x) = tubeRead n 0 fun x => sg * ω' x := by
      funext q
      simp only [tubeRead]
      rw [hω _ (hmem q)]
    have h2 : ∑ x ∈ square 0 n, ‖ψ x‖ₑ ^ 2 = ∑ x ∈ square 0 n, ‖ψ' x‖ₑ ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [hψ x hx]
    simp only [h1, h2]
  · by_cases h : (tubeRead n 0 fun x => sg * ω x) ∈ S
    · simp only [Set.indicator_of_mem h]
      exact (continuous_finsetSum _ fun x _ =>
        (ENNReal.continuous_pow 2).comp (continuous_apply x).eNorm).lowerSemicontinuous
    · simp only [Set.indicator_of_notMem h]
      exact lowerSemicontinuous_const
  · by_cases h : (tubeRead n 0 fun x => sg * ω x) ∈ S
    · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_pow]
      rw [← Finset.mul_sum, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · simp only [Set.indicator_of_notMem h, mul_zero]
  · rw [ENNReal.coe_one, one_mul]
    exact Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le

/-! ### (73.14) [tube:bad] on the plane -/

/-- The set `J_±(S)` of an open set of scaled energies is open, §2.1 [sec:intro]. -/
private theorem marked_branch_open (hs : IsEdgeSign sg) (h0 : 0 < lam) {S : Set ℝ} (hS : IsOpen S) :
    IsOpen (branchSet sg lam S) := by
  have : branchSet sg lam S =
      (fun E => invDisorder lam * (shiftedEdge lam - sg * E)) ⁻¹' S := by
    ext E; exact mem_branchSet_iff hs h0 S E
  rw [this]; exact hS.preimage (by fun_prop)

/-- The scaled energy of the energy `±(B_λ - λ² v)` of §2.1 [sec:intro] is `v`. -/
private theorem marked_sc_branch (hs : IsEdgeSign sg) (h0 : 0 < lam) (v : ℝ) :
    invDisorder lam * (shiftedEdge lam - sg * branchEnergy sg lam v) = v := by
  have hsq : sg * sg = 1 := by rcases hs with rfl | rfl <;> norm_num
  unfold branchEnergy invDisorder
  rw [← mul_assoc sg sg, hsq, one_mul, sub_sub_cancel,
    inv_mul_cancel_left₀ (pow_ne_zero 2 h0.ne')]

/-- The end points of an interval of scaled energies are Lebesgue null, §73.6 [tube:packets]. -/
private theorem marked_cut_ae {a b : ℝ} {I : Set ℝ} (hI : I ⊆ Set.Icc a b) :
    (I ∩ Set.Ioo a b : Set ℝ) =ᵐ[volume] I := by
  refine ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 Set.inter_subset_left, measure_empty], ?_⟩
  refine measure_mono_null (t := {a, b}) (fun u hu => ?_) ((Set.toFinite _).measure_zero _)
  have h := hI hu.1
  by_contra hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  exact hu.2 ⟨hu.1, lt_of_le_of_ne h.1 (Ne.symm hc.1), lt_of_le_of_ne h.2 hc.2⟩

/-- The mass on the square of a state read periodically is at most its mass on the ball of radius
`n` of the torus, (73.14) [tube:bad] on the plane. -/
private theorem marked_pull_mass {l n : ℕ} [NeZero l] (hn : n ≤ l) (ψ : Site l → ℂ) :
    ∑ x ∈ square 0 n, ‖pullOn ψ x‖ₑ ^ 2 ≤ ENNReal.ofReal (vecOn ψ (tball 0 n) ^ 2) := by
  have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hv : ∀ a : ℤ, 0 ≤ a → a < n → ((a : ZMod l)).val = a.toNat := by
    intro a h1 h2
    lift a to ℕ using h1
    rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Int.toNat_natCast]
  simp_rw [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [vecOn, Real.sq_sqrt (by positivity)]
  simp only [pullOn]
  have mem : ∀ x ∈ square 0 n, (0 ≤ x.1 ∧ x.1 < n) ∧ 0 ≤ x.2 ∧ x.2 < n := by
    intro x hx; simpa [square] using hx
  rw [← Finset.sum_image (f := fun y => ‖ψ y‖ ^ 2) (s := square 0 n)
    (g := fun x : Plane => ((x.1 : ZMod l), (x.2 : ZMod l)))]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have h := mem x hx
    have h1 := hv _ h.1.1 h.1.2
    have h2 := hv _ h.2.1 h.2.2
    simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and, torusDist, cyclicDist,
      Prod.fst_zero, Prod.snd_zero, sub_zero, h1, h2]
    omega
  · intro x hx y hy hxy
    have h := mem x hx
    have h' := mem y hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := congrArg ZMod.val hxy.1
    have h2 := congrArg ZMod.val hxy.2
    rw [hv _ h.1.1 h.1.2, hv _ h'.1.1 h'.1.2] at h1
    rw [hv _ h.2.1 h.2.2, hv _ h'.2.1 h'.2.2] at h2
    ext <;> omega

/-- The mean of a local mark on a torus after the change of sign of the potential, §73.6
[tube:packets]. -/
private theorem marked_sign_mean {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) (hs : IsEdgeSign sg)
    {J : Set ℝ} (hJ : MeasurableSet J) {B : Finset Plane}
    {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞} (hg : LocalMark B g) :
    ∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) => g (torusPull 0 V) (pullOn ψ)) V ∂noiseLaw l =
      ∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) =>
        g (torusPull 0 fun y => sg * V y) (pullOn ψ)) (fun y => sg * V y) ∂noiseLaw l := by
  have hpull : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
      ((torusPull 0 p.2.1, pullOn p.2.2) : (Plane → ℝ) × (Plane → ℂ)) :=
    (measurable_pi_iff.2 fun x => (measurable_pi_apply _).comp
      (measurable_fst.comp measurable_snd)).prodMk
      (measurable_pi_iff.2 fun x => (measurable_pi_apply _).comp
        (measurable_snd.comp measurable_snd))
  have hae := torusSum_mark_aemeasurable (l := l) hM hJ
    (m := fun _ V ψ => g (torusPull 0 V) (pullOn ψ)) (hg.meas.comp hpull) fun _ V ψ c hc => by
      have h1 : pullOn (c • ψ) = c • pullOn ψ := by
        funext x; simp only [pullOn, Pi.smul_apply]
      rw [h1, hg.smul, hc, one_pow, ENNReal.ofReal_one, one_mul]
  have hs' := noiseLaw_sign (l := l) hs
  rw [← hs'.map_eq] at hae
  have := lintegral_map' hae hs'.measurable.aemeasurable
  rw [hs'.map_eq] at this
  exact this

/-- The energies of a cell are positive, (73.14) [tube:bad]. -/
private theorem marked_cell_pos {ds u₀ u : ℝ} {n : ℕ} (hu₀ : 1 < u₀) (hr : TubeRange ds u₀ lam u n)
    {v : ℝ} (h : u - Real.sqrt u / (2 * (lam * n)) < v) : 0 < v := by
  have h1 : Real.sqrt u / (2 * (lam * n)) ≤ Real.sqrt u / 2 := by
    have := hr.b_ge
    gcongr
    linarith
  have h2 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 (hu₀.le.trans hr.u_ge)
  have h3 := Real.sq_sqrt (by linarith [hr.u_ge] : 0 ≤ u)
  nlinarith

/-- The end points of a window carry no state of the plane, §73.6 [tube:packets]. -/
private theorem marked_plane_cut_le {M a b : ℝ} (hM : 0 < M) {I : Set ℝ} (hI : I ⊆ Set.Icc a b)
    (g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞) :
    ∫⁻ ω, planeSum M (branchSet sg lam I) (fun _ ψ => g ω ψ) ω ∂planeLaw ≤
      ∫⁻ ω, planeSum M (branchSet sg lam (I ∩ Set.Ioo a b)) (fun _ ψ => g ω ψ) ω ∂planeLaw := by
  refine lintegral_mono_ae ?_
  filter_upwards [averaging_plane_not_eigen hM (branchEnergy sg lam a),
    averaging_plane_not_eigen hM (branchEnergy sg lam b)] with ω ha hb
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
  obtain ⟨⟨v, hv, rfl⟩, hs⟩ := hψ
  have h := hI hv
  have h1 : v ≠ a := by rintro rfl; exact ha ψ hs.1
  have h2 : v ≠ b := by rintro rfl; exact hb ψ hs.1
  exact le_iSup₂_of_le ψ ⟨⟨v, ⟨hv, lt_of_le_of_ne h.1 h1.symm, lt_of_le_of_ne h.2 h2⟩, rfl⟩, hs⟩
    le_rfl

/-- (73.14) [tube:bad] on the plane, on the square itself, for both edges. -/
theorem tube_bad_plane (A : ℕ) : ∃ ds c C u₀ : ℝ, 0 < ds ∧ ds ≤ 1 ∧ 0 < c ∧ 0 < C ∧ 1 < u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange ds u₀ lam u n → ∀ sg, IsEdgeSign sg →
      ∀ I : Set ℝ, MeasurableSet I → (∀ v ∈ I, |v - u| ≤ Real.sqrt u / (2 * (lam * n))) →
        ∫⁻ ω, planeSum (invDisorder lam) (branchSet sg lam I) (fun _ ψ =>
            (tubeBad n A lam u u (1 / 8)).indicator (fun _ => ∑ x ∈ square 0 n, ‖ψ x‖ₑ ^ 2)
              (tubeRead n 0 fun x => sg * ω x)) ω ∂planeLaw ≤
          ∫⁻ v in I, ENNReal.ofReal
            (C * Real.exp (-c * v ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) := by
  obtain ⟨ds, c, C, u₀, hds, hds1, hc, hC, hu₀, h⟩ := tube_bad_torus A
  refine ⟨ds, c, C, u₀, hds, hds1, hc, hC, hu₀, fun lam u n _ hr sg hs I hIm hI => ?_⟩
  have h0 := hr.lam_pos
  have hl2 : (0 : ℝ) < lam ^ 2 := by positivity
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hmm : ∀ {S : Set ℝ}, MeasurableSet S → MeasurableSet (branchSet sg lam S) :=
    fun h => (measurableSet_branchSet_iff hs h0 _).2 h
  obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt u / (2 * (lam * n)) := ⟨_, rfl⟩
  have hIc : I ⊆ Set.Icc (u - r) (u + r) := fun v hv => by
    have := abs_le.1 (hI v hv); constructor <;> linarith
  have hg := tube_localMark n (tubeBad_isOpen n A lam u u (1 / 8)) sg
  let q : ℝ → ℝ := fun v => C * Real.exp (-c * v ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))
  let sc : ℝ → ℝ := fun E => invDisorder lam * (shiftedEdge lam - sg * E)
  have hsc : ∀ v, sc (branchEnergy sg lam v) = v := fun v => marked_sc_branch hs h0 v
  have hsm : ∀ {S : Set ℝ} {E : ℝ}, E ∈ branchSet sg lam S → sc E ∈ S := fun h =>
    (mem_branchSet_iff hs h0 _ _).1 h
  let w : ℝ → ℝ≥0∞ := fun e => (ENNReal.ofReal (lam ^ 2))⁻¹ * ENNReal.ofReal (q (sc e))
  have hw : Measurable w := by fun_prop
  have hwJ : ∀ S : Set ℝ, ∫⁻ e in branchSet sg lam S, w e =
      ∫⁻ v in S, ENNReal.ofReal (q v) := by
    intro S
    rw [lintegral_branchSet hs h0]
    simp only [w, hsc]
    rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc, ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.2 hl2).ne' ENNReal.ofReal_ne_top, one_mul]
  have hss : sg * sg = 1 := by rcases hs with rfl | rfl <;> norm_num
  have key := local_mark_le hM
    (marked_branch_open hs h0 (isOpen_Ioo (a := u - r) (b := u + r))) hg hw
    (fun K hK hKG => by
      have hc' : ∫⁻ _ in K, (ENNReal.ofReal (lam ^ 2))⁻¹ * ENNReal.ofReal C ≠ ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2
          (ENNReal.ofReal_pos.2 hl2).ne') ENNReal.ofReal_ne_top) hK.measure_ne_top
      refine ne_top_of_le_ne_top hc' (setLIntegral_mono' hK.measurableSet fun e he => ?_)
      have hv := hsm (hKG he)
      have p : 0 < sc e := marked_cell_pos hu₀ hr (hrdef ▸ hv.1)
      have p2 : Real.exp (-c * sc e ^ (3 / 4 : ℝ) / Real.sqrt (lam * n)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul, neg_div]
        exact neg_nonpos.2 (by positivity)
      have p3 : q (sc e) ≤ C := by
        simp only [q]
        nlinarith
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal p3) _)
    (max n ⌈3 * Real.sqrt u / lam⌉₊) (fun l _ hl J hJ hJm => by
      have e : branchSet sg lam (branchEnergy sg lam ⁻¹' J) = J := branchSet_preimage hs h0 J
      have hp : branchEnergy sg lam ⁻¹' J ⊆ Set.Ioo (u - r) (u + r) := by
        intro v hv
        have := hsm (hJ hv)
        rwa [hsc] at this
      have hpm : MeasurableSet (branchEnergy sg lam ⁻¹' J) :=
        (by unfold branchEnergy; fun_prop : Measurable (branchEnergy sg lam)) hJm
      have hl3 : 3 * Real.sqrt u ≤ lam * l := by
        have := (Nat.le_ceil (3 * Real.sqrt u / lam)).trans
          (Nat.cast_le.2 ((le_max_right n _).trans hl))
        rw [div_le_iff₀ h0] at this
        linarith
      have t := h lam u n hr sg hs _ hpm
        (fun v hv => abs_le.2 ⟨by linarith [(hp hv).1], by linarith [(hp hv).2]⟩) l hl3 0
      rw [e] at t
      rw [marked_sign_mean hM hs hJm hg]
      refine (lintegral_mono fun V => ?_).trans (t.trans (le_of_eq ?_))
      · refine tsum_le_tsum fun e => iSup₂_mono fun ψ _ => ?_
        have hread : (tubeRead n 0 fun x => sg * torusPull 0 (fun y => sg * V y) x) =
            tubeRead n 0 (torusPull (0 : Site l) V) := by
          funext y; simp only [tubeRead, torusPull, ← mul_assoc, hss, one_mul]
        simp only [hread]
        exact Set.indicator_le_indicator (marked_pull_mass ((le_max_left _ _).trans hl) ψ)
      · rw [← hwJ, e])
    (J := branchSet sg lam (I ∩ Set.Ioo (u - r) (u + r))) (Set.image_mono Set.inter_subset_right)
    (hmm (hIm.inter measurableSet_Ioo))
  rw [hwJ, setLIntegral_congr (marked_cut_ae hIc)] at key
  exact (marked_plane_cut_le hM hIc _).trans key

end AndersonEdge
