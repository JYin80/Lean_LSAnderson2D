module

public import AndersonEdge.Decay.Local
public import AndersonEdge.Window.Schur
public import AndersonEdge.Window.Test

/-!
# The density at bounded scaled energies

(5.9) [pt:localdos] on tori for every `s ≥ 1`, and its lower half for a fixed exterior, which is
(12.1) [eq:S5].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Balls of the torus -/

/-- The sites within distance `r` of `a` on a circle are `a + k` with `|k| ≤ r`. -/
private theorem density_cyclic {l : ℕ} [NeZero l] {a b : ZMod l} {r : ℕ} :
    cyclicDist b a ≤ r ↔ ∃ k : ℤ, k.natAbs ≤ r ∧ b = a + (k : ZMod l) := by
  constructor
  · intro h
    rcases min_le_iff.1 h with h | h
    · refine ⟨((b - a).val : ℤ), by rw [Int.natAbs_natCast]; exact h, ?_⟩
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
    · refine ⟨-((a - b).val : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact h, ?_⟩
      rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
  · rintro ⟨k, hk, rfl⟩
    rcases Int.natAbs_eq k with hk' | hk'
    · refine min_le_of_left_le ?_
      rw [show a + (k : ZMod l) - a = ((k.natAbs : ℕ) : ZMod l) by
        rw [← Int.cast_natCast, show (k.natAbs : ℤ) = k by omega]; ring, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans hk
    · refine min_le_of_right_le ?_
      rw [show a - (a + (k : ZMod l)) = ((k.natAbs : ℕ) : ZMod l) by
        rw [← Int.cast_natCast, show (k.natAbs : ℤ) = -k by omega, Int.cast_neg]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans hk

/-- The centred square of the plane in coordinates. -/
private theorem density_cbox {r : ℕ} {y : Plane} :
    y ∈ cbox r ↔ y.1.natAbs ≤ r ∧ y.2.natAbs ≤ r := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico]
  omega

/-- The centred square of radius `r` has `(2 r + 1)²` sites. -/
private theorem density_cbox_card (r : ℕ) : (cbox r).card = (2 * r + 1) ^ 2 := by
  simp only [cbox, square, Finset.card_product, Int.card_Ico, sq]
  rw [show (-(r : ℤ) + ((2 * r + 1 : ℕ) : ℤ) - -(r : ℤ)).toNat = 2 * r + 1 by omega]

/-- A ball of the torus is the image of the centred square of the plane. -/
private theorem density_ball {l : ℕ} [NeZero l] (x : Site l) (r : ℕ) :
    tball x r = (cbox r).image fun y : Plane =>
      ((x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)) : Site l) := by
  ext z
  rw [tball, Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, torusDist, max_le_iff, density_cyclic]
  constructor
  · rintro ⟨⟨a, ha, h1⟩, b, hb, h2⟩
    exact ⟨(a, b), density_cbox.2 ⟨ha, hb⟩, Prod.ext h1.symm h2.symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y.1, (density_cbox.1 hy).1, rfl⟩, y.2, (density_cbox.1 hy).2, rfl⟩

/-- A ball of radius `r` that embeds in the torus has `(2 r + 1)²` sites. -/
private theorem density_card {l : ℕ} [NeZero l] (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    (tball x r).card = (2 * r + 1) ^ 2 := by
  have key : ∀ a b : ℤ, a.natAbs ≤ r → b.natAbs ≤ r → (a : ZMod l) = b → a = b := by
    intro a b ha hb h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).1 h
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  rw [density_ball, ← density_cbox_card, Finset.card_image_of_injOn]
  intro y hy z hz h
  have hy' := density_cbox.1 (Finset.mem_coe.1 hy)
  have hz' := density_cbox.1 (Finset.mem_coe.1 hz)
  simp only [Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (key _ _ hy'.1 hz'.1 h.1) (key _ _ hy'.2 hz'.2 h.2)

/-- A ball has at most `(2 r + 1)²` sites on a torus of any side. -/
private theorem density_card_le {l : ℕ} [NeZero l] (x : Site l) (r : ℕ) :
    (tball x r).card ≤ (2 * r + 1) ^ 2 := by
  rw [density_ball, ← density_cbox_card]
  exact Finset.card_image_le

/-- The length `L = ⌈1/h⌉` of §3 [ext:2] for `0 < h ≤ 1`. -/
private theorem density_len {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    1 ≤ formLen h ∧ 1 ≤ h * formLen h ∧ h * formLen h ≤ 2 := by
  have h1 : 1 / h ≤ formLen h := Nat.le_ceil _
  have h2 : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), ?_, ?_⟩
  · have h3 := mul_le_mul_of_nonneg_left h1 hh.le
    rwa [mul_one_div_cancel hh.ne'] at h3
  · have h3 := mul_lt_mul_of_pos_left h2 hh
    rw [mul_add, mul_one_div_cancel hh.ne', mul_one] at h3
    linarith

/-! ### The mean mass on a ball -/

/-- The mean mass on a set `X` is the number of its sites times the density of states, as in
(2.4) [eq:intensity]: the sum over all translates of the mass of a unit state on `X` is `|X|`. -/
private theorem density_mean {l : ℕ} [NeZero l] (hl : 0 < l) {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (X : Finset (Site l)) :
    ∫⁻ V, torusSum M J (fun _ ψ => ENNReal.ofReal (vecOn ψ X ^ 2)) V ∂noiseLaw l =
      X.card * (Space.torus l hl).total M J (fun _ => 1) := by
  have hv : ∀ ψ : Site l → ℂ, vecOn ψ X ^ 2 = ∑ x ∈ X, ‖ψ x‖ ^ 2 := fun ψ =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htr := torusSum_translates (l := l) hM hJ
    (m := fun _ _ ψ => ENNReal.ofReal (vecOn ψ X ^ 2))
    (by
      simp only [hv]
      fun_prop)
    (fun _ _ ψ c hc => by
      simp only [hv, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])
  have hsum : ∀ V : Site l → ℝ,
      torusSum M J (fun _ ψ => ∑ z, ENNReal.ofReal (vecOn (fun y => ψ (z + y)) X ^ 2)) V =
        (X.card : ℝ≥0∞) * torusSum M J (fun _ _ => 1) V := by
    intro V
    rw [torusSum, torusSum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun e => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun ψ => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun h => ?_
    have h1 : ∑ z, vecOn (fun y => ψ (z + y)) X ^ 2 = X.card := by
      simp only [hv]
      rw [Finset.sum_comm]
      have h2 : ∀ y ∈ X, ∑ z, ‖ψ (z + y)‖ ^ 2 = 1 := fun y _ => by
        rw [← h.2.2]
        exact Equiv.sum_comp (Equiv.addRight y) fun z => ‖ψ z‖ ^ 2
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [mul_one, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, h1,
      ENNReal.ofReal_natCast]
  simp only [hsum] at htr
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)] at htr
  have hl2 : (l : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.ne')
  have hl3 : (l : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have htot : (Space.torus l hl).total M J (fun _ => 1) =
      (∫⁻ V, torusSum M J (fun _ _ => 1) V ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 := by
    simp only [Space.total, Space.intensity]
  rw [htot, div_eq_mul_inv, ← mul_assoc, htr, mul_comm ((l : ℝ≥0∞) ^ 2), mul_assoc,
    ENNReal.mul_inv_cancel hl2 hl3, mul_one]

/-- The upper half of (5.9) [pt:localdos] for every `s ≥ 1`. In units of `h²` the window `J` has
the length `|J| / h²`, so the factor `h²` of the paper is contained in `|J|`. -/
theorem density_le : ∃ (r₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ sg lam s T : ℝ, IsEdgeSign sg → 0 < lam →
    lam ≤ 1 → 1 ≤ s → lam * Real.sqrt s ≤ 1 → 1 ≤ T → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, shiftedEdge lam ≤ sg * E + T * (lam * Real.sqrt s) ^ 2) → ∀ (l : ℕ) (hl : 0 < l),
    r₀ * scaleLen lam s ≤ l →
      (Space.torus l hl).total (invDisorder lam) J (fun _ => 1) ≤
        ENNReal.ofReal (C * Real.sqrt s * T) * volume J := by
  obtain ⟨C, hC, h⟩ := local_mass_le
  refine ⟨12, C, hC, ?_⟩
  intro sg lam s T hsg hlam hlam1 hs hh1 hT J hJ hE l hl hlen
  have : NeZero l := ⟨hl.ne'⟩
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 (by linarith))
  obtain ⟨hL1, hLh, -⟩ := density_len hh hh1
  have hsl : scaleLen lam s = formLen (lam * Real.sqrt s) := rfl
  rw [← hsl] at hL1 hLh
  set L := scaleLen lam s with hL
  have hM : 0 < invDisorder lam := inv_pos.2 (by positivity)
  have h1 := h sg lam s (T + 1) hsg hlam hlam1 hs hh1 (by linarith) J hJ
    (by simpa only [add_sub_cancel_right] using hE) l (0 : Site l) L le_rfl (by omega)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [div_self hL0, one_pow, mul_one, density_mean hl hM hJ] at h1
  have hB : (tball (0 : Site l) L).card = (2 * L + 1) ^ 2 := density_card _ (by omega)
  have hB0 : ((tball (0 : Site l) L).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (by rw [hB]; exact pow_ne_zero _ (by omega))
  refine (ENNReal.mul_le_mul_iff_right hB0 (ENNReal.natCast_ne_top _)).1 (h1.trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hB]
  refine ENNReal.ofReal_le_ofReal ?_
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have h2 : ((lam * Real.sqrt s) ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 := by
    refine inv_le_of_inv_le₀ (by positivity) ?_
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow]
    exact one_le_pow₀ hLh
  have h3 : ((lam * Real.sqrt s) ^ 2)⁻¹ * (T + 1) ≤ (((2 * L + 1) ^ 2 : ℕ) : ℝ) * T := by
    refine (mul_le_mul h2 (by linarith : T + 1 ≤ 2 * T) (by linarith) (by positivity)).trans ?_
    push_cast
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) ^ 2 + 4 * L + 1)
      (by linarith : (0 : ℝ) ≤ T)]
  calc C * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ * (T + 1)
      = C * Real.sqrt s * (((lam * Real.sqrt s) ^ 2)⁻¹ * (T + 1)) := by ring
    _ ≤ C * Real.sqrt s * ((((2 * L + 1) ^ 2 : ℕ) : ℝ) * T) := by gcongr
    _ = _ := by ring

/-! ### The trial vector -/

/-- The product of two tent functions of half-width `2 L` is a unit vector with a support of radius
less than `2 L` and a bounded form `d_h`, for the lower half of (5.9) [pt:localdos]. -/
private theorem density_trial {h : ℝ} (hh : 0 < h) {L : ℕ} (hL : 1 ≤ L) (hhL : 1 ≤ h * L) :
    ∃ f : Plane → ℂ, IsUnitVec f ∧ (∀ y, f y ≠ 0 → planeDist y 0 + 1 ≤ 2 * L) ∧
      kinetic h f ≤ 4 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set g : ℤ → ℝ := fun t => max 0 (2 * (L : ℝ) - |(t : ℝ)|) with hg
  set I : Finset ℤ := Finset.Icc (-(2 * L : ℤ) - 1) (2 * L + 1) with hI
  set S : ℝ := ∑ t ∈ I, g t ^ 2 with hS
  set Δ : ℝ := ∑ t ∈ I, (g (t + 1) - g t) ^ 2 with hΔ
  have g0 : ∀ t : ℤ, 2 * (L : ℤ) ≤ |t| → g t = 0 := by
    intro t ht
    have : 2 * (L : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast ht
    exact max_eq_left (by linarith)
  have gout : ∀ t ∉ I, g t = 0 ∧ g (t + 1) = 0 := by
    intro t ht
    simp only [hI, Finset.mem_Icc, not_and_or, not_le] at ht
    refine ⟨g0 _ (le_abs.2 ?_), g0 _ (le_abs.2 ?_)⟩ <;> omega
  have gne : ∀ t : ℤ, g t ≠ 0 → t.natAbs < 2 * L := by
    intro t ht
    by_contra hc
    exact ht (g0 t (le_abs.2 (by omega)))
  have hS1 : 2 * (L : ℝ) ^ 3 ≤ S := by
    have hsub : Finset.Icc (-(L : ℤ)) L ⊆ I := Finset.Icc_subset_Icc (by omega) (by omega)
    have h1 : ∀ t ∈ Finset.Icc (-(L : ℤ)) L, (L : ℝ) ^ 2 ≤ g t ^ 2 := by
      intro t ht
      have ht' : |t| ≤ (L : ℤ) := abs_le.2 (Finset.mem_Icc.1 ht)
      have ht'' : |(t : ℝ)| ≤ L := by exact_mod_cast ht'
      have : (L : ℝ) ≤ g t := le_max_of_le_right (by linarith)
      exact pow_le_pow_left₀ (by positivity) this 2
    have h2 := (Finset.card_nsmul_le_sum _ _ _ h1).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
    rw [Int.card_Icc, show ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 by omega,
      nsmul_eq_mul] at h2
    refine le_trans ?_ h2
    push_cast
    nlinarith [sq_nonneg (L : ℝ)]
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS1
  have hΔ1 : Δ ≤ 4 * L := by
    have h1 : ∀ t ∈ I, (g (t + 1) - g t) ^ 2 ≤
        if t ∈ Finset.Ico (-(2 * L : ℤ)) (2 * L) then (1 : ℝ) else 0 := by
      intro t _
      split_ifs with ht
      · have h2 : |g (t + 1) - g t| ≤ 1 := by
          simp only [hg, max_comm (0 : ℝ)]
          refine (abs_max_sub_max_le_abs _ _ _).trans ?_
          rw [sub_sub_sub_cancel_left]
          refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
          push_cast
          rw [sub_add_cancel_left, abs_neg, abs_one]
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rwa [sq_abs, one_pow] at h3
      · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at ht
        rw [g0 t (le_abs.2 (by omega)), g0 (t + 1) (le_abs.2 (by omega)), sub_self,
          zero_pow two_ne_zero]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4 : (I ∩ Finset.Ico (-(2 * L : ℤ)) (2 * L)).card ≤ 4 * L := by
      refine (Finset.card_le_card Finset.inter_subset_right).trans_eq ?_
      rw [Int.card_Ico]
      omega
    exact_mod_cast h4
  set f : Plane → ℂ := fun y => ((g y.1 * g y.2 / S : ℝ) : ℂ) with hf
  have hnorm : ∀ r : ℝ, ‖(r : ℂ)‖ ^ 2 = r ^ 2 := fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have fsupp : ∀ y ∉ I ×ˢ I, f y = 0 := by
    intro y hy
    rw [Finset.mem_product, not_and_or] at hy
    rcases hy with hy | hy <;> simp [hf, (gout _ hy).1]
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine memℓp_gen (summable_of_ne_finset_zero (s := I ×ˢ I) fun y hy => ?_)
    rw [fsupp y hy, norm_zero, Real.zero_rpow (by norm_num)]
  · rw [tsum_eq_sum (s := I ×ˢ I) fun y hy => by rw [fsupp y hy, norm_zero, zero_pow two_ne_zero]]
    have h1 : ∀ y : Plane, ‖f y‖ ^ 2 = g y.1 ^ 2 * g y.2 ^ 2 / S ^ 2 := fun y => by
      simp only [hf, hnorm]
      ring
    simp only [h1]
    rw [← Finset.sum_div, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, ← hS, ← sq, div_self (pow_ne_zero _ hS0.ne')]
  · intro y hy
    have h1 : g y.1 ≠ 0 := fun h0 => hy (by simp [hf, h0])
    have h2 : g y.2 ≠ 0 := fun h0 => hy (by simp [hf, h0])
    have := gne _ h1
    have := gne _ h2
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
    omega
  · have h1 : ∀ x : Plane, ‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2 =
        (g (x.1 + 1) - g x.1) ^ 2 * g x.2 ^ 2 / S ^ 2 +
          g x.1 ^ 2 * (g (x.2 + 1) - g x.2) ^ 2 / S ^ 2 := by
      intro x
      simp only [hf, Prod.fst_add, Prod.snd_add, add_zero, ← Complex.ofReal_sub, hnorm]
      ring
    have h2 : ∀ x ∉ I ×ˢ I,
        ‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2 = 0 := by
      intro x hx
      rw [Finset.mem_product, not_and_or] at hx
      rw [h1]
      rcases hx with hx | hx <;> simp [(gout _ hx).1, (gout _ hx).2]
    rw [kinetic, tsum_eq_sum h2]
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_product,
      Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← hS, ← hΔ]
    have h3 : Δ * S / S ^ 2 + S * Δ / S ^ 2 = 2 * Δ / S := by
      field_simp
      ring
    rw [h3, inv_mul_le_iff₀ (by positivity), div_le_iff₀ hS0]
    have h4 : (L : ℝ) ≤ (h * L) ^ 2 * L :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hhL)
    have h5 : h ^ 2 * (2 * (L : ℝ) ^ 3) ≤ h ^ 2 * S := mul_le_mul_of_nonneg_left hS1 (by positivity)
    nlinarith

/-! ### The forms on the good event -/

/-- An admissible weight of (3.3) [gauge:moment-form] gives the lower bound and the polarized upper
bound of the test for the Schur complement at every `τ` with `|τ| ≤ T`, proof of the lower half of
(5.9) [pt:localdos]. -/
private theorem density_test {lam h τ T M : ℝ} (hh : h ≠ 0) (hT : 1 ≤ T) (hτ : |τ| ≤ T)
    (ω : Plane → ℝ) {D : Finset Plane} (hW : FormWeight lam h D ω M) {f : Plane → ℂ}
    (hf : IsUnitVec f) (hfD : ∀ y ∉ D, f y = 0) (hfk : kinetic h f ≤ 4) :
    ∃ Y : Plane → ℝ, (∀ y ∈ D, |Y y| ≤ 2 * M) ∧
      (∀ v : Plane → ℂ, (∀ y ∉ D, v y = 0) → (2 * M)⁻¹ * kinetic h v - 2 * M * T * mass v ≤
          localForm lam h ω (gaugeMul Y v) + τ * mass (gaugeMul Y v)) ∧
      ∀ v : Plane → ℂ, (∀ y ∉ D, v y = 0) →
        ‖localPair lam h τ ω (gaugeMul Y f) (gaugeMul Y v)‖ ≤
          3 * M * Real.sqrt (kinetic h v + mass v) + M * T * Real.sqrt (mass v) := by
  obtain ⟨hM1, Y, hY, -, hforms⟩ := hW
  have hM0 : 0 < M := by linarith
  have mass_eq : ∀ u : Plane → ℂ, (∀ y ∉ D, u y = 0) → mass u = ∑ x ∈ D, ‖u x‖ ^ 2 :=
    fun u hu => tsum_eq_sum fun x hx => by rw [hu x hx, norm_zero, zero_pow two_ne_zero]
  have supp : ∀ u : Plane → ℂ, (∀ y ∉ D, u y = 0) → ∀ y ∉ D, gaugeMul Y u y = 0 :=
    fun u hu y hy => by rw [gaugeMul, hu y hy, mul_zero]
  have mass0 : ∀ u : Plane → ℂ, 0 ≤ mass u := fun u => tsum_nonneg fun _ => sq_nonneg _
  have kin0 : ∀ u : Plane → ℂ, 0 ≤ kinetic h u := fun u =>
    mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  have gmass : ∀ u : Plane → ℂ, (∀ y ∉ D, u y = 0) → mass (gaugeMul Y u) ≤ M * mass u := by
    intro u hu
    rw [mass_eq _ (supp u hu), mass_eq u hu, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [gaugeMul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.2 ?_) (hY x hx)) (sq_nonneg _)
    push_cast
    linarith [le_abs_self (Y x)]
  refine ⟨Y, fun y hy => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := (Real.add_one_le_exp (2 * |Y y|)).trans (hY y hy)
    linarith [abs_nonneg (Y y)]
  · have h1 := (hforms v hv).1
    have h2 := gmass v hv
    have h3 : -(T * (M * mass v)) ≤ τ * mass (gaugeMul Y v) := by
      have h4 := mul_le_mul_of_nonneg_right (abs_le.1 hτ).1 (mass0 (gaugeMul Y v))
      have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ T)
      linarith
    have h6 : (2 * M)⁻¹ * kinetic h v ≤ M⁻¹ * kinetic h v :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hM0 (by linarith)) (kin0 v)
    have h7 : M * mass v ≤ M * T * mass v :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM0.le hT) (mass0 v)
    linarith
  · have split : localPair lam h τ ω (gaugeMul Y f) (gaugeMul Y v) =
        localPair lam h 0 ω (gaugeMul Y f) (gaugeMul Y v) +
          (τ : ℂ) * ∑ x ∈ D, star (gaugeMul Y f x) * gaugeMul Y v x := by
      have h0 : ∀ τ' : ℝ, localPair lam h τ' ω (gaugeMul Y f) (gaugeMul Y v) =
          (((h ^ 2)⁻¹ : ℝ) : ℂ) * ∑ x ∈ D, star (gaugeMul Y f x) *
            (((shiftedEdge lam + h ^ 2 * τ' : ℝ) : ℂ) * gaugeMul Y v x -
              planeApply (invDisorder lam) ω (gaugeMul Y v) x) := fun τ' => by
        rw [localPair, tsum_eq_sum (s := D) fun x hx => by
          rw [supp f hfD x hx, star_zero, zero_mul]]
      rw [h0, h0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
      push_cast
      field_simp
      ring
    have hpol := localPair_polar (c := 0) (ε := M) hh (lam := lam) (ω := ω) (Y := Y) (D := D)
      (fun u hu => by rw [zero_mul, sub_zero]; exact (hforms u hu).2) hfD hv
    rw [Complex.ofReal_zero, zero_mul, sub_zero] at hpol
    have hfm : mass f = 1 := hf.2
    have h1 : Real.sqrt (kinetic h f + mass f) ≤ 3 := by
      rw [hfm, Real.sqrt_le_left (by norm_num)]
      linarith
    have h2 : ‖localPair lam h 0 ω (gaugeMul Y f) (gaugeMul Y v)‖ ≤
        3 * M * Real.sqrt (kinetic h v + mass v) := by
      refine hpol.trans ?_
      calc M * (Real.sqrt (kinetic h f + mass f) * Real.sqrt (kinetic h v + mass v))
          ≤ M * (3 * Real.sqrt (kinetic h v + mass v)) := by gcongr
        _ = _ := by ring
    have h3 : ‖∑ x ∈ D, star (gaugeMul Y f x) * gaugeMul Y v x‖ ≤ M * Real.sqrt (mass v) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_star]
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      rw [← mass_eq _ (supp f hfD), ← mass_eq _ (supp v hv)]
      have h4 := gmass f hfD
      rw [hfm, mul_one] at h4
      refine (mul_le_mul (Real.sqrt_le_sqrt h4) (Real.sqrt_le_sqrt (gmass v hv))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_mul hM0.le, ← mul_assoc, Real.mul_self_sqrt hM0.le]
    rw [split]
    refine (norm_add_le _ _).trans (add_le_add h2 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |τ| * ‖∑ x ∈ D, star (gaugeMul Y f x) * gaugeMul Y v x‖
        ≤ T * (M * Real.sqrt (mass v)) := by gcongr
      _ = _ := by ring

/-! ### The good event of the residual field -/

/-- The noise law is a probability measure. -/
private theorem density_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- Functions of the potential on a set of sites and off it are independent. -/
private theorem density_indep {l : ℕ} [NeZero l] (p : Site l → Prop)
    {F H : (Site l → ℝ) → ℝ≥0∞} (hF : Measurable F) (hH : Measurable H)
    (hFD : ∀ V W : Site l → ℝ, (∀ y, p y → V y = W y) → F V = F W)
    (hHD : ∀ V W : Site l → ℝ, (∀ y, ¬p y → V y = W y) → H V = H W) :
    ∫⁻ V, F V * H V ∂noiseLaw l = (∫⁻ V, F V ∂noiseLaw l) * ∫⁻ V, H V ∂noiseLaw l := by
  classical
  have he := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) p
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site l => ℝ) p with hedef
  set f : ({y // p y} → ℝ) → ℝ≥0∞ := fun a => F (e.symm (a, 0)) with hf
  set g : ({y // ¬p y} → ℝ) → ℝ≥0∞ := fun b => H (e.symm (0, b)) with hg
  have hfm : Measurable f :=
    hF.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hgm : Measurable g :=
    hH.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have h1 : ∀ V, F V = f (e V).1 := fun V => hFD _ _ fun y hy => by
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hy]
  have h2 : ∀ V, H V = g (e V).2 := fun V => hHD _ _ fun y hy => by
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hy]
  have key : ∀ (a : ({y // p y} → ℝ) → ℝ≥0∞) (b : ({y // ¬p y} → ℝ) → ℝ≥0∞),
      Measurable a → Measurable b →
        ∫⁻ V, a (e V).1 * b (e V).2 ∂noiseLaw l =
          (∫⁻ u, a u ∂Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1) *
            ∫⁻ u, b u ∂Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1 := by
    intro a b ha hb
    rw [← lintegral_prod_mul ha.aemeasurable hb.aemeasurable]
    exact he.lintegral_comp_emb e.measurableEmbedding fun q => a q.1 * b q.2
  have hF' := key f (fun _ => 1) hfm measurable_const
  have hH' := key (fun _ => 1) g measurable_const hgm
  simp only [mul_one, one_mul, lintegral_one, measure_univ] at hF' hH'
  simp only [h1, h2]
  rw [key f g hfm hgm, hF', hH']

/-- The second moment of a standard Gaussian variable. -/
private theorem density_gauss :
    ∫⁻ g, ENNReal.ofReal (1 + g ^ 2) ∂ProbabilityTheory.gaussianReal 0 1 = ENNReal.ofReal 2 := by
  have h2 : Integrable (fun g : ℝ => g ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have h1 : ∫ g, g ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
    rw [← ProbabilityTheory.variance_of_integral_eq_zero (X := fun g : ℝ => g) aemeasurable_id
      ProbabilityTheory.integral_id_gaussianReal, ProbabilityTheory.variance_fun_id_gaussianReal]
    simp
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).fun_add h2)
    (ae_of_all _ fun _ => by positivity), integral_add (integrable_const 1) h2, h1]
  norm_num

/-- The residual field does not change when the mean over `D` is replaced first, §4.2 [ext:3.2]. -/
private theorem density_centre {l : ℕ} [NeZero l] {D : Finset (Site l)} (hD : D.Nonempty) (g : ℝ)
    (V : Site l → ℝ) : withMean D 0 (withMean D g V) = withMean D 0 V := by
  have hc : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD.card_pos.ne'
  have h0 : ∑ y ∈ D, centreOn D V y = 0 := by
    simp only [centreOn, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hc, sub_self]
  have h1 : ∑ y ∈ D, withMean D g V y = D.card * (g / Real.sqrt D.card) := by
    rw [Finset.sum_congr rfl fun y hy => show withMean D g V y =
      centreOn D V y + g / Real.sqrt D.card by simp only [withMean, ite_eq_left hy],
      Finset.sum_add_distrib, h0, zero_add, Finset.sum_const, nsmul_eq_mul]
  funext y
  by_cases hy : y ∈ D
  · have h2 : centreOn D (withMean D g V) y = centreOn D V y := by
      rw [centreOn, h1, mul_div_cancel_left₀ _ hc]
      simp only [withMean, ite_eq_left hy]
      ring
    simp only [withMean, ite_eq_left hy] at h2 ⊢
    rw [h2]
  · simp only [withMean, ite_eq_right hy]

/-- The least weight of (3.3) [gauge:moment-form] depends only on the potential on the set. -/
private theorem density_weight_congr {lam h : ℝ} (hh : 0 < h) (D : Finset Plane) {ω ω' : Plane → ℝ}
    (hω : ∀ y ∈ D, ω' y = ω y) : formWeight lam h D ω' = formWeight lam h D ω := by
  have h1 := formWeight_shift_le (lam := lam) hh D (ω := ω) (ω' := ω') (c := 0) fun y hy => by
    rw [add_zero, hω y hy]
  have h2 := formWeight_shift_le (lam := lam) hh D (ω := ω') (ω' := ω) (c := 0) fun y hy => by
    rw [add_zero, hω y hy]
  rw [mul_zero, abs_zero, zero_div, add_zero, one_mul] at h1 h2
  exact le_antisymm h1 h2

/-- With a fixed probability at least `1/2` the residual field on the ball has a bounded weight of
(3.3) [gauge:moment-form], uniformly down to `s = 1`, proof of the lower half of
(5.9) [pt:localdos]. -/
private theorem density_event : ∃ M : ℝ, 1 ≤ M ∧ ∀ lam s : ℝ, 0 < lam → lam ≤ 1 → 1 ≤ s →
    lam * Real.sqrt s ≤ 1 → ∀ (l : ℕ) [NeZero l] (x : Site l) (R : ℕ),
    R = 8 * scaleLen lam s → 2 * R + 2 ≤ l →
    ∃ good : Set (Site l → ℝ), MeasurableSet good ∧
      (∀ V ∈ good, formWeight lam (lam * Real.sqrt s) (cbox R)
        (torusPull x (withMean (tball x R) 0 V)) ≤ M) ∧
      (∀ V W : Site l → ℝ, (∀ y ∈ tball x R, V y = W y) → (V ∈ good ↔ W ∈ good)) ∧
      (∀ (z : ℝ) (V : Site l → ℝ), withMean (tball x R) z V ∈ good ↔ V ∈ good) ∧
      2⁻¹ ≤ noiseLaw l good := by
  obtain ⟨C, hC⟩ := localForm_weight (a₀ := 17) (by norm_num)
  set B := max (C 2) 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  refine ⟨4 + B, by linarith, ?_⟩
  intro lam s hlam hlam1 hs hh1 l _ x R hR hl
  have := density_prob l
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 (by linarith))
  obtain ⟨hL1, hLh, -⟩ := density_len hh hh1
  have hsl : scaleLen lam s = formLen (lam * Real.sqrt s) := rfl
  rw [hsl] at hR
  set L := formLen (lam * Real.sqrt s) with hL
  set D := tball x R with hD
  have hDcard : D.card = (2 * R + 1) ^ 2 := density_card x (by omega)
  have hDne : D.Nonempty := Finset.card_pos.1 (by rw [hDcard]; exact pow_pos (by omega) 2)
  set W : (Site l → ℝ) → ℝ := fun V =>
    formWeight lam (lam * Real.sqrt s) (cbox R) (torusPull x V) with hW
  have hmem : ∀ y ∈ cbox R,
      ((x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)) : Site l) ∈ D := fun y hy => by
    rw [hD, density_ball]
    exact Finset.mem_image_of_mem _ hy
  have hpull : Measurable fun V : Site l → ℝ => torusPull x V :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hWm : Measurable W := (formWeight_isClosed hh (cbox R) 0).2.comp hpull
  have hcm : ∀ g : (Site l → ℝ) → ℝ, Measurable g →
      Measurable fun V : Site l → ℝ => withMean D (g V) V := fun g hg =>
    Measurable.of_eval fun y => by
      unfold withMean centreOn
      split_ifs <;> fun_prop
  have hW0m : Measurable fun V => W (withMean D 0 V) :=
    hWm.comp (hcm (fun _ => 0) measurable_const)
  have hW1 : ∀ V, 1 ≤ W V := fun V => ((formWeight_spec hh _ _).2 le_rfl).1
  refine ⟨{V | W (withMean D 0 V) ≤ 4 + B}, hW0m measurableSet_Iic, fun V hV => hV, ?_, ?_, ?_⟩
  · intro V V' h
    have h1 : W (withMean D 0 V) = W (withMean D 0 V') := by
      refine density_weight_congr hh _ fun y hy => ?_
      have hsum : ∑ z ∈ D, V' z = ∑ z ∈ D, V z := Finset.sum_congr rfl fun z hz => (h z hz).symm
      simp only [torusPull, withMean, ite_eq_left (hmem y hy), centreOn, hsum, h _ (hmem y hy)]
    simp only [Set.mem_ofPred_eq, h1]
  · intro z V
    simp only [Set.mem_ofPred_eq, density_centre hDne]
  · -- The shift by the mean is at most a factor `1 + |g|`.
    have hsqrt : (L : ℝ) ≤ Real.sqrt D.card := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hDcard]
      exact_mod_cast Nat.pow_le_pow_left (by omega : L ≤ 2 * R + 1) 2
    have hshift : ∀ (V : Site l → ℝ) (g : ℝ),
        W (withMean D 0 V) ≤ (1 + |g|) * W (withMean D g V) := by
      intro V g
      refine (formWeight_shift_le hh (cbox R) (c := -(g / Real.sqrt D.card))
        (ω := torusPull x (withMean D g V)) fun y hy => ?_).trans
        (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (hW1 _)))
      · simp only [torusPull, withMean, ite_eq_left (hmem y hy), zero_div, add_zero]
        ring
      · have h1 : 1 ≤ lam * Real.sqrt s * Real.sqrt D.card :=
          hLh.trans (mul_le_mul_of_nonneg_left hsqrt hh.le)
        have h2 : 0 < Real.sqrt D.card := by
          have : (0 : ℝ) < L := by exact_mod_cast hL1
          linarith
        have h3 : lam ≤ lam * Real.sqrt s :=
          le_mul_of_one_le_right hlam.le (Real.one_le_sqrt.2 hs)
        have h4 : lam ≤ (lam * Real.sqrt s) ^ 2 * Real.sqrt D.card := by
          refine h3.trans ?_
          rw [sq, mul_assoc]
          exact le_mul_of_one_le_right hh.le h1
        gcongr
        rw [div_le_iff₀ (by positivity), mul_neg, abs_neg, abs_mul, abs_of_pos hlam, abs_div,
          abs_of_pos h2, mul_div_assoc', div_le_iff₀ h2, mul_assoc, mul_comm lam]
        exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    have hmp : MeasurePreserving (fun p : (Site l → ℝ) × ℝ => withMean D p.2 p.1)
        ((noiseLaw l).prod (ProbabilityTheory.gaussianReal 0 1)) (noiseLaw l) := by
      have hN : 0 < profNorm D (fun _ => 1) := by
        rw [profNorm]
        refine Real.sqrt_pos.2 (Finset.sum_pos (fun _ _ => by norm_num) hDne)
      simpa only [withProf_one] using withProf_measurePreserving (l := l) hN
    have hsq : ∫⁻ V, ENNReal.ofReal (W V ^ 2) ∂noiseLaw l ≤ ENNReal.ofReal B := by
      have h1 := lintegral_torusPull (l := l) x (a := (-(R : ℤ), -(R : ℤ))) (m := 2 * R + 1)
        (by omega) (F := fun ω =>
          ENNReal.ofReal (formWeight lam (lam * Real.sqrt s) (cbox R) ω ^ 2))
        ((formWeight_isClosed hh (cbox R) 0).2.pow_const 2).ennreal_ofReal
        (fun ω ω' h => by
          rw [density_weight_congr hh (cbox R) fun y hy => (h y hy).symm])
      rw [hW]
      refine h1.trans_le ?_
      refine (hC lam s hlam hlam1 hs hh1 _ (2 * R + 1) ?_ 2).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      rw [← hL]
      have : (2 * R + 1 : ℕ) ≤ 17 * L := by omega
      exact_mod_cast this
    have hE : ∫⁻ V, ENNReal.ofReal (W (withMean D 0 V)) ∂noiseLaw l ≤
        ENNReal.ofReal (4 + B) * 2⁻¹ := by
      have h1 : ∫⁻ V, ENNReal.ofReal (W (withMean D 0 V)) ∂noiseLaw l =
          ∫⁻ p, ENNReal.ofReal (W (withMean D 0 p.1))
            ∂(noiseLaw l).prod (ProbabilityTheory.gaussianReal 0 1) :=
        (measurePreserving_fst.lintegral_comp hW0m.ennreal_ofReal).symm
      have h2 : ∀ p : (Site l → ℝ) × ℝ, ENNReal.ofReal (W (withMean D 0 p.1)) ≤
          ENNReal.ofReal (1 + p.2 ^ 2) +
            ENNReal.ofReal 2⁻¹ * ENNReal.ofReal (W (withMean D p.2 p.1) ^ 2) := by
        intro p
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((hshift p.1 p.2).trans ?_)
        nlinarith [sq_nonneg (1 + |p.2| - W (withMean D p.2 p.1)), sq_nonneg (1 - |p.2|),
          sq_abs p.2]
      rw [h1]
      refine (lintegral_mono h2).trans ?_
      have hm1 : Measurable fun p : (Site l → ℝ) × ℝ => ENNReal.ofReal (1 + p.2 ^ 2) := by
        fun_prop
      rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h3 : ∫⁻ p, ENNReal.ofReal (1 + p.2 ^ 2)
          ∂(noiseLaw l).prod (ProbabilityTheory.gaussianReal 0 1) = ENNReal.ofReal 2 := by
        rw [← density_gauss]
        exact measurePreserving_snd.lintegral_comp
          (f := fun g : ℝ => ENNReal.ofReal (1 + g ^ 2)) (by fun_prop)
      have h4 : ∫⁻ p, ENNReal.ofReal (W (withMean D p.2 p.1) ^ 2)
          ∂(noiseLaw l).prod (ProbabilityTheory.gaussianReal 0 1) ≤ ENNReal.ofReal B := by
        refine le_of_eq_of_le ?_ hsq
        exact hmp.lintegral_comp (f := fun V => ENNReal.ofReal (W V ^ 2))
          (hWm.pow_const 2).ennreal_ofReal
      rw [h3]
      refine (add_le_add le_rfl (mul_le_mul' le_rfl h4)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity),
        show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      ring
    have hmk := (mul_meas_ge_le_lintegral₀ hW0m.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal (4 + B))).trans hE
    rw [ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top] at hmk
    have hgood : MeasurableSet {V | W (withMean D 0 V) ≤ 4 + B} := hW0m measurableSet_Iic
    have hcompl : noiseLaw l {V | W (withMean D 0 V) ≤ 4 + B}ᶜ ≤ 2⁻¹ := by
      refine le_trans (measure_mono fun V hV => ?_) hmk
      exact ENNReal.ofReal_le_ofReal (not_le.1 hV).le
    have h1 := prob_add_prob_compl (μ := noiseLaw l) hgood
    refine ENNReal.le_of_add_le_add_right (a := 2⁻¹) (by simp) ?_
    rw [ENNReal.inv_two_add_inv_two, ← h1]
    exact add_le_add le_rfl hcompl

/-! ### The lower bound for a fixed exterior -/

/-- Equal self-adjoint matrices have the same eigenvalues. -/
private theorem density_eig {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues = hB.eigenvalues := by
  subst h
  rfl

/-- (12.1) [eq:S5] and the lower half of (5.9) [pt:localdos] before the average over the exterior:
the mean mass on a ball `D`, with any weight `G` of the energy and of the potential off `D`. The
cost is `e^{-C s T²}`. -/
theorem exterior_density_ge : ∃ (r₀ : ℕ) (c C : ℝ), 1 ≤ r₀ ∧ 0 < c ∧ 0 < C ∧ ∀ sg lam s T : ℝ,
    IsEdgeSign sg → 0 < lam → lam ≤ 1 → 1 ≤ s → lam * Real.sqrt s ≤ 1 → 1 ≤ T → ∀ J : Set ℝ,
    MeasurableSet J → (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * (lam * Real.sqrt s) ^ 2) →
    ∀ (l : ℕ) [NeZero l] (x : Site l), 2 * (r₀ * scaleLen lam s) + 2 ≤ l →
    ∀ G : ℝ → (Site l → ℝ) → ℝ≥0∞, (Measurable fun p : ℝ × (Site l → ℝ) => G p.1 p.2) →
    (∀ E V V', (∀ y ∉ tball x (r₀ * scaleLen lam s), V y = V' y) → G E V = G E V') →
      ENNReal.ofReal (c * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ *
          Real.exp (-(C * s * T ^ 2))) * ∫⁻ E in J, ∫⁻ V, G E V ∂noiseLaw l ≤
        ∫⁻ V, torusSum (invDisorder lam) J (fun e ψ => G e V *
          ENNReal.ofReal (vecOn ψ (tball x (r₀ * scaleLen lam s)) ^ 2)) (fun y => sg * V y)
          ∂noiseLaw l := by
  obtain ⟨M, hM, hev⟩ := density_event
  obtain ⟨Cr, hCr, hroot⟩ := torus_root_near (C₀ := 2 * M) (by linarith)
  set K : ℝ := Cr * (9 * M ^ 2 + 4 * M) with hK
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < K := by positivity
  refine ⟨8, 8 * (Real.sqrt (2 * Real.pi))⁻¹, (34 * K) ^ 2 / 2, by norm_num, by positivity,
    by positivity, ?_⟩
  intro sg lam s T hsg hlam hlam1 hs hh1 hT J hJ hE l _ x hl G hG hGloc
  have := density_prob l
  have hs0 : 0 < s := by linarith
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 hs0)
  obtain ⟨hL1, hLh, hLh'⟩ := density_len hh hh1
  have hsl : scaleLen lam s = formLen (lam * Real.sqrt s) := rfl
  rw [← hsl] at hL1 hLh hLh'
  obtain ⟨good, hgm, hgW, hgD, hgz, hhalf⟩ :=
    hev lam s hlam hlam1 hs hh1 l x (8 * scaleLen lam s) rfl hl
  set L := scaleLen lam s with hL
  set R := 8 * L with hR
  set D := tball x R with hD
  have hDcard : D.card = (2 * R + 1) ^ 2 := density_card x (by omega)
  have hDne : D.Nonempty := Finset.card_pos.1 (by rw [hDcard]; exact pow_pos (by omega) 2)
  have hN : profNorm D (fun _ => 1) = 2 * (R : ℝ) + 1 := by
    have : profNorm D (fun _ => 1) = Real.sqrt D.card := by simp [profNorm]
    rw [this, hDcard]
    push_cast
    exact Real.sqrt_sq (by positivity)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hRL : (R : ℝ) = 8 * L := by rw [hR]; push_cast; ring
  set χ : (Site l → ℝ) → ℝ≥0∞ := good.indicator 1 with hχ
  have hχm : Measurable χ := measurable_one.indicator hgm
  have hG' : Measurable fun p : ℝ × (Site l → ℝ) => G p.1 p.2 * χ p.2 :=
    hG.mul (hχm.comp measurable_snd)
  have hχz : ∀ (z : ℝ) (V : Site l → ℝ), χ (withMean D z V) = χ V := fun z V => by
    classical
    simp only [hχ, Set.indicator_apply, hgz, Pi.one_apply]
  have hinv : ∀ (E z : ℝ) (V : Site l → ℝ),
      G E (withProf D (fun _ => 1) z V) * χ (withProf D (fun _ => 1) z V) = G E V * χ V := by
    intro E z V
    have h1 : G E (withProf D (fun _ => 1) z V) = G E V :=
      hGloc E _ _ fun y hy => by simp only [withProf, ite_eq_right hy]
    rw [h1, withProf_one, hχz]
  have hr : ∀ E ∈ J, ∀ᵐ V ∂noiseLaw l, G E V * χ V ≠ 0 →
      ∃ i, |windowRoot sg lam ((lam * Real.sqrt s) ^ 2)⁻¹ E D (fun _ => 1) V i| ≤
        ((lam * Real.sqrt s) ^ 2)⁻¹ * lam / profNorm D (fun _ => 1) *
          (34 * K * T * Real.sqrt s) := by
    intro E hEJ
    refine ae_of_all _ fun V hV => ?_
    have hVg : V ∈ good := by
      by_contra hc
      exact hV (by rw [hχ, Set.indicator_of_notMem hc, mul_zero])
    set τ : ℝ := (sg * E - shiftedEdge lam) / (lam * Real.sqrt s) ^ 2 with hτ
    have hτT : |τ| ≤ T := by
      rw [hτ, abs_div, abs_of_pos (pow_pos hh 2), div_le_iff₀ (pow_pos hh 2)]
      exact hE E hEJ
    have hW : FormWeight lam (lam * Real.sqrt s) (cbox R) (torusPull x (withMean D 0 V)) M :=
      (formWeight_spec hh _ _).2 (hgW V hVg)
    obtain ⟨f, hf, hfsupp, hfk⟩ := density_trial hh hL1 hLh
    have hfD : ∀ y ∉ cbox R, f y = 0 := fun y hy => by
      by_contra h0
      have h1 := hfsupp y h0
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at h1
      exact hy (density_cbox.2 (by omega))
    obtain ⟨Y, hY, hlow, hup⟩ := density_test hh.ne' hT hτT _ hW hf hfD hfk
    have hfs : ∀ y, f y ≠ 0 → planeDist y 0 + scaleLen lam s + 2 ≤ R := fun y hy => by
      have h1 := hfsupp y hy
      rw [← hL]
      omega
    obtain ⟨i, hi⟩ := hroot sg lam s hsg hlam hlam1 hs hh1 l x R hl (withMean D 0 V) Y f τ T
      (3 * M) (M * T) hT (by positivity) (by positivity) hY hf hfs hlow hup
    have hmat : schurW (torusK sg lam ((lam * Real.sqrt s) ^ 2)⁻¹ (sg * E)
          (withProf D (fun _ => 1) 0 V)) D (fun _ => 1) =
        schurOn (torusK sg lam ((lam * Real.sqrt s) ^ 2)⁻¹
          (shiftedEdge lam + (lam * Real.sqrt s) ^ 2 * τ) (withMean D 0 V)) D := by
      have hE' : shiftedEdge lam + (lam * Real.sqrt s) ^ 2 * τ = sg * E := by
        rw [hτ, mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne')]
        ring
      rw [withProf_one, hE']
      ext a b
      simp [schurW]
    refine ⟨i, ?_⟩
    have heig := density_eig hmat
      (schurW_isHermitian (torusK_isHermitian sg lam _ _ _) D (fun _ => 1))
      (schurOn_isHermitian (torusK_isHermitian sg lam _ _ _) D)
    unfold windowRoot
    rw [heig]
    refine hi.trans ?_
    have h1 : max ((3 * M) ^ 2) (max (3 * M * Real.sqrt T) (M * T)) ≤
        (9 * M ^ 2 + 4 * M) * T := by
      have hsT : Real.sqrt T ≤ T := by
        rw [Real.sqrt_le_left (by linarith)]
        exact le_self_pow₀ hT two_ne_zero
      have h2 : 9 * M ^ 2 ≤ 9 * M ^ 2 * T := le_mul_of_one_le_right (by positivity) hT
      have h3 : 3 * M * Real.sqrt T ≤ 3 * M * T := by gcongr
      have h4 : 0 ≤ M * T := mul_nonneg hM0.le (by linarith)
      have h5 : 0 ≤ M ^ 2 * T := mul_nonneg (sq_nonneg M) (by linarith)
      refine max_le ?_ (max_le ?_ ?_) <;> nlinarith
    have h2 : K * T ≤ ((lam * Real.sqrt s) ^ 2)⁻¹ * lam / profNorm D (fun _ => 1) *
        (34 * K * T * Real.sqrt s) := by
      have e : ((lam * Real.sqrt s) ^ 2)⁻¹ * lam / (2 * (R : ℝ) + 1) *
          (34 * K * T * Real.sqrt s) =
            K * T * (34 / (lam * Real.sqrt s * (2 * (R : ℝ) + 1))) := by
        have : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs0).ne'
        have : lam ≠ 0 := hlam.ne'
        field_simp
      rw [hN, e]
      refine le_mul_of_one_le_right (mul_nonneg hK0.le (by linarith)) ?_
      rw [one_le_div (by positivity), hRL]
      nlinarith
    calc Cr * max ((3 * M) ^ 2) (max (3 * M * Real.sqrt T) (M * T))
        ≤ Cr * ((9 * M ^ 2 + 4 * M) * T) := by gcongr
      _ = K * T := by rw [hK]; ring
      _ ≤ _ := h2
  have hw := window_root_ge hsg hlam (κ := ((lam * Real.sqrt s) ^ 2)⁻¹)
    (inv_pos.2 (pow_pos hh 2)) hDne (a := fun _ => 1) (fun _ _ => one_pos) hJ
    (G := fun E V => G E V * χ V) hG' hinv (r := fun _ => 34 * K * T * Real.sqrt s)
    measurable_const hr
  refine le_trans ?_ (hw.trans (lintegral_mono fun V => ?_))
  · have hind : ∀ E, (∫⁻ V, G E V ∂noiseLaw l) * 2⁻¹ ≤ ∫⁻ V, G E V * χ V ∂noiseLaw l := by
      intro E
      have hGE : Measurable (G E) := hG.comp (measurable_const.prodMk measurable_id)
      have h1 := density_indep (· ∈ D) (F := χ) (H := G E) hχm hGE
        (fun V W h => by
          classical
          simp only [hχ, Set.indicator_apply, hgD V W h, Pi.one_apply])
        (fun V W h => hGloc E V W h)
      have h2 : ∫⁻ V, χ V ∂noiseLaw l = noiseLaw l good := lintegral_indicator_one hgm
      calc (∫⁻ V, G E V ∂noiseLaw l) * 2⁻¹
          ≤ noiseLaw l good * ∫⁻ V, G E V ∂noiseLaw l := by
            rw [mul_comm]; exact mul_le_mul' hhalf le_rfl
        _ = ∫⁻ V, G E V * χ V ∂noiseLaw l := by
            rw [← h2, ← h1]
            exact lintegral_congr fun V => mul_comm _ _
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hcoef : ENNReal.ofReal (8 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt s *
          ((lam * Real.sqrt s) ^ 2)⁻¹ * Real.exp (-((34 * K) ^ 2 / 2 * s * T ^ 2))) ≤
        ENNReal.ofReal (profNorm D (fun _ => 1) / lam) *
          (ProbabilityTheory.gaussianPDF 0 1 (34 * K * T * Real.sqrt s) * 2⁻¹) := by
      rw [ProbabilityTheory.gaussianPDF, h2,
        ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul (by rw [hN]; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : -(34 * K * T * Real.sqrt s - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) =
          -((34 * K) ^ 2 / 2 * s * T ^ 2) := by
        rw [sub_zero, mul_pow, Real.sq_sqrt hs0.le, NNReal.coe_one]
        ring
      rw [ProbabilityTheory.gaussianPDFReal, hexp, NNReal.coe_one, mul_one, hN]
      have h3 : 16 * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ ≤ (2 * (R : ℝ) + 1) / lam := by
        have e : 16 * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ =
            16 / (lam * Real.sqrt s) / lam := by
          have : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs0).ne'
          have : lam ≠ 0 := hlam.ne'
          field_simp
        rw [e]
        refine div_le_div_of_nonneg_right ?_ hlam.le
        rw [div_le_iff₀ hh, hRL]
        nlinarith
      set P := (Real.sqrt (2 * Real.pi))⁻¹
      set X := Real.exp (-((34 * K) ^ 2 / 2 * s * T ^ 2))
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ P * X * 2⁻¹)
      calc 8 * P * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ * X
          = 16 * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ * (P * X * 2⁻¹) := by ring
        _ ≤ (2 * (R : ℝ) + 1) / lam * (P * X * 2⁻¹) := h4
        _ = _ := by ring
    have hpdf : ProbabilityTheory.gaussianPDF 0 1 (34 * K * T * Real.sqrt s) ≠ ∞ :=
      ENNReal.ofReal_ne_top
    refine (mul_le_mul' hcoef le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [mul_assoc, lintegral_const_mul' _ _ hpdf]
    refine mul_le_mul' le_rfl ?_
    rw [mul_comm, ← lintegral_mul_const' _ _ (by simp)]
    exact lintegral_mono fun E => hind E
  · refine tsum_le_tsum fun e => iSup₂_mono fun ψ _ => ?_
    have h1 : profMass (fun _ => 1) D ψ = vecOn ψ D ^ 2 := by
      rw [vecOn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [profMass, one_mul]
    have h2 : χ V ≤ 1 := by
      rw [hχ]
      exact Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one
    dsimp only
    rw [h1]
    exact mul_le_mul' (mul_le_of_le_one_right' h2) le_rfl

/-- (5.9) [pt:localdos] at `h = λ`, `s = 1`: the window is `|sg E - B_λ| ≤ T λ²`, the density is per
unit of energy, and the side of the torus is at least a constant over `λ`. -/
theorem local_density : ∃ r₀ c C : ℝ, 0 < r₀ ∧ 0 < c ∧ 0 < C ∧ ∀ sg lam T : ℝ, IsEdgeSign sg →
    0 < lam → lam ≤ 1 / 4 → 1 ≤ T → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * lam ^ 2) → ∀ (l : ℕ) (hl : 0 < l), r₀ / lam ≤ l →
      ENNReal.ofReal (c * Real.exp (-(C * T ^ 2))) * volume J ≤
          (Space.torus l hl).total (invDisorder lam) J (fun _ => 1) ∧
        (Space.torus l hl).total (invDisorder lam) J (fun _ => 1) ≤
          ENNReal.ofReal (C * T) * volume J := by
  obtain ⟨r₁, C₁, hC₁, hup⟩ := density_le
  obtain ⟨r₂, c₂, C₂, -, hc₂, hC₂, hlo⟩ := exterior_density_ge
  refine ⟨2 * r₁ + 4 * r₂ + 4, c₂ / (4 * r₂ + 1) ^ 2, max C₁ C₂, by positivity, by positivity,
    lt_max_of_lt_left hC₁, ?_⟩
  intro sg lam T hsg hlam hlam4 hT J hJ hE l hl hlen
  have : NeZero l := ⟨hl.ne'⟩
  have := density_prob l
  have hlam1 : lam ≤ 1 := by linarith
  have h1 : lam * Real.sqrt 1 = lam := by rw [Real.sqrt_one, mul_one]
  obtain ⟨-, -, hLh⟩ := density_len hlam hlam1
  have hsl : scaleLen lam 1 = formLen lam := by rw [scaleLen, h1]
  rw [← hsl] at hLh
  set L := scaleLen lam 1 with hL
  have hlen' : 2 * (r₁ : ℝ) + 4 * r₂ + 4 ≤ l * lam := (div_le_iff₀ hlam).1 hlen
  have hr₁ : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg _
  have hr₂ : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg _
  have hside₁ : r₁ * L ≤ l := by
    have h2 := mul_le_mul_of_nonneg_left hLh hr₁
    have : ((r₁ * L : ℕ) : ℝ) * lam ≤ l * lam := by
      push_cast
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right this hlam
  have hside₂ : 2 * (r₂ * L) + 2 ≤ l := by
    have h2 := mul_le_mul_of_nonneg_left hLh hr₂
    have : ((2 * (r₂ * L) + 2 : ℕ) : ℝ) * lam ≤ l * lam := by
      push_cast
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right this hlam
  have hupper := hup sg lam 1 T hsg hlam hlam1 le_rfl (by rw [h1]; exact hlam1) hT J hJ
    (fun E hEJ => by
      rw [h1]
      have := (abs_le.1 (hE E hEJ)).1
      linarith) l hl hside₁
  rw [Real.sqrt_one, mul_one] at hupper
  refine ⟨?_, hupper.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))) le_rfl)⟩
  have hlower := hlo sg lam 1 T hsg hlam hlam1 le_rfl (by rw [h1]; exact hlam1) hT J hJ
    (fun E hEJ => by rw [h1]; exact hE E hEJ) l (0 : Site l) hside₂ (fun _ _ => 1)
    measurable_const (fun _ _ _ _ => rfl)
  have hM : 0 < invDisorder lam := inv_pos.2 (by positivity)
  have hsg' : MeasurableEmbedding fun (V : Site l → ℝ) y => sg * V y := by
    rcases hsg with rfl | rfl
    · simp only [one_mul]
      exact MeasurableEmbedding.id
    · simp only [neg_one_mul]
      exact (MeasurableEquiv.neg (Site l → ℝ)).measurableEmbedding
  have hrhs := (noiseLaw_sign (l := l) hsg).lintegral_comp_emb hsg'
    (torusSum (invDisorder lam) J fun _ ψ =>
      ENNReal.ofReal (vecOn ψ (tball (0 : Site l) (r₂ * L)) ^ 2))
  simp only [one_mul (ENNReal.ofReal _)] at hlower
  rw [← hL, hrhs, density_mean hl hM hJ] at hlower
  simp only [Real.sqrt_one, mul_one, lintegral_one, measure_univ,
    Measure.restrict_apply_univ] at hlower
  set B := (tball (0 : Site l) (r₂ * L)).card with hB
  have hB0 : (B : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [torusDist, cyclicDist]⟩⟩).ne'
  refine (ENNReal.mul_le_mul_iff_right hB0 (ENNReal.natCast_ne_top _)).1 (le_trans ?_ hlower)
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hBle : (B : ℝ) ≤ (4 * r₂ + 1) ^ 2 * (lam ^ 2)⁻¹ := by
    have h2 : (B : ℝ) ≤ (2 * ((r₂ : ℝ) * L) + 1) ^ 2 := by
      have := density_card_le (0 : Site l) (r₂ * L)
      exact_mod_cast this
    have h3 : 2 * ((r₂ : ℝ) * L) + 1 ≤ (4 * r₂ + 1) / lam := by
      rw [le_div_iff₀ hlam]
      have := mul_le_mul_of_nonneg_left hLh hr₂
      nlinarith
    refine h2.trans ((pow_le_pow_left₀ (by positivity) h3 2).trans_eq ?_)
    rw [div_pow, div_eq_mul_inv]
  have hexp : Real.exp (-(max C₁ C₂ * T ^ 2)) ≤ Real.exp (-(C₂ * T ^ 2)) :=
    Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  have hr0 : (0 : ℝ) < (4 * r₂ + 1) ^ 2 := by positivity
  calc (B : ℝ) * (c₂ / (4 * r₂ + 1) ^ 2 * Real.exp (-(max C₁ C₂ * T ^ 2)))
      ≤ ((4 * r₂ + 1) ^ 2 * (lam ^ 2)⁻¹) *
          (c₂ / (4 * r₂ + 1) ^ 2 * Real.exp (-(C₂ * T ^ 2))) := by gcongr
    _ = c₂ * (lam ^ 2)⁻¹ * Real.exp (-(C₂ * T ^ 2)) := by
        field_simp

end AndersonEdge
