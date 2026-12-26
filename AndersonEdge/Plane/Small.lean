module

public import AndersonEdge.Count.Tail
public import AndersonEdge.Plane.Transfer
public import AndersonEdge.Window.Small

/-!
# Bounded scaled energies, on tori and on the plane

(5.9) [pt:localdos], (5.10) [pt:smallcores] and (5.11) [pt:compactdos] for every space. A small
radius is a closed condition, so on the plane (5.10) is proved from (6.1) [plane:transport] and the
transfer of the mass on a bad ball.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The length unit and balls -/

/-- The length unit `L = ⌈1/λ⌉` at `s = 1`: `1 ≤ λ L`, and `L ≥ 4` for `λ ≤ 1/4`. -/
private theorem planeSmall_len {lam : ℝ} (hlam : 0 < lam) (hlam4 : lam ≤ 1 / 4) :
    1 ≤ lam * scaleLen lam 1 ∧ 4 ≤ scaleLen lam 1 := by
  have h : 1 ≤ lam * scaleLen lam 1 := by
    rw [scaleLen, Real.sqrt_one, mul_one, mul_comm]
    exact (div_le_iff₀ hlam).1 (Nat.le_ceil (1 / lam))
  refine ⟨h, ?_⟩
  have h2 : (scaleLen lam 1 : ℝ) * lam ≤ scaleLen lam 1 * (1 / 4) := by gcongr
  have h3 : (4 : ℝ) ≤ scaleLen lam 1 := by linarith
  exact_mod_cast h3

/-- The centred square of the plane in coordinates. -/
private theorem planeSmall_cbox {r : ℕ} {y : Plane} :
    y ∈ cbox r ↔ y.1.natAbs ≤ r ∧ y.2.natAbs ≤ r := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico]
  omega

/-- A ball of the plane is a finite set with `(2 r + 1)²` sites. -/
private theorem planeSmall_ball (x : Plane) (r : ℕ) :
    ∃ D : Finset Plane, (∀ z, z ∈ D ↔ planeDist z x ≤ r) ∧ D.card = (2 * r + 1) ^ 2 := by
  refine ⟨square (x.1 - r, x.2 - r) (2 * r + 1), fun z => ?_, ?_⟩
  · simp only [square, Finset.mem_product, Finset.mem_Ico, planeDist]
    omega
  · simp only [square, Finset.card_product, Int.card_Ico, sq, add_sub_cancel_left,
      Int.toNat_natCast]

/-- The number of sites of the centred square of radius `r`. -/
private theorem planeSmall_card (r : ℕ) : (cbox r).card = (2 * r + 1) ^ 2 := by
  simp only [cbox, square, Finset.card_product, Int.card_Ico, sq]
  rw [show (-(r : ℤ) + ((2 * r + 1 : ℕ) : ℤ) - -(r : ℤ)).toNat = 2 * r + 1 by omega]

/-- The periodic distance is at most the absolute value of any integer difference. -/
private theorem planeSmall_dist_le {l : ℕ} [NeZero l] (b : ZMod l) (k : ℤ) :
    cyclicDist (b + (k : ZMod l)) b ≤ k.natAbs := by
  have h : ∀ n : ℕ, ((n : ZMod l)).val ≤ n := fun n => by
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _
  rcases Int.natAbs_eq k with hk | hk
  · refine min_le_of_left_le (le_trans (le_of_eq (congrArg ZMod.val ?_)) (h k.natAbs))
    rw [add_sub_cancel_left, ← Int.cast_natCast, ← hk]
  · refine min_le_of_right_le (le_trans (le_of_eq (congrArg ZMod.val ?_)) (h k.natAbs))
    rw [sub_add_cancel_left, ← Int.cast_natCast, ← Int.cast_neg]
    exact congrArg _ (by omega)

/-- On a torus of side at least `2 r + 1` the centred square of radius `r`, read from the site `x`,
is mapped injectively into the ball of radius `r` about `x`. -/
private theorem planeSmall_embed {l : ℕ} [NeZero l] (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    Set.InjOn (fun y : Plane => ((x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)) : Site l)) (cbox r) ∧
      ∀ y ∈ cbox r, ((x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)) : Site l) ∈ tball x r := by
  have key : ∀ a b : ℤ, a.natAbs ≤ r → b.natAbs ≤ r → (a : ZMod l) = b → a = b := by
    intro a b ha hb h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).1 h
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  refine ⟨fun y hy z hz h => ?_, fun y hy => ?_⟩
  · have hy' := planeSmall_cbox.1 (Finset.mem_coe.1 hy)
    have hz' := planeSmall_cbox.1 (Finset.mem_coe.1 hz)
    simp only [Prod.mk.injEq, add_right_inj] at h
    exact Prod.ext (key _ _ hy'.1 hz'.1 h.1) (key _ _ hy'.2 hz'.2 h.2)
  · have hy' := planeSmall_cbox.1 hy
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le
      ((planeSmall_dist_le _ _).trans hy'.1) ((planeSmall_dist_le _ _).trans hy'.2)⟩

/-! ### The least weight on a square of the torus -/

/-- The least weight of (3.3) [gauge:moment-form] on a square is Borel in the potential of a torus
that is read periodically. -/
private theorem planeSmall_weight_meas {l : ℕ} {lam : ℝ} (hlam : 0 < lam) (x : Site l) (r : ℕ) :
    Measurable fun V : Site l → ℝ => formWeight lam lam (cbox r) (torusPull x V) :=
  (formWeight_isClosed hlam _ 0).2.comp (Measurable.of_eval fun _ => measurable_pi_apply _)

/-- Two potentials that agree on a square have the same least weight there. -/
private theorem planeSmall_weight_congr {lam : ℝ} (hlam : 0 < lam) (D : Finset Plane)
    {ω ω' : Plane → ℝ} (h : ∀ y ∈ D, ω y = ω' y) :
    formWeight lam lam D ω = formWeight lam lam D ω' := by
  have h1 := formWeight_shift_le (lam := lam) hlam D (ω := ω) (ω' := ω') (c := 0)
    fun y hy => by rw [add_zero, h y hy]
  have h2 := formWeight_shift_le (lam := lam) hlam D (ω := ω') (ω' := ω) (c := 0)
    fun y hy => by rw [add_zero, h y hy]
  rw [mul_zero, abs_zero, zero_div, add_zero, one_mul] at h1 h2
  exact le_antisymm h2 h1

/-- Markov's inequality for the least weight on an embedded square of the torus, from a moment on
the plane, proof of (5.10) [pt:smallcores]. -/
private theorem planeSmall_tail {l : ℕ} [NeZero l] {lam : ℝ} (hlam : 0 < lam) (x : Site l) {r : ℕ}
    (hr : 2 * r + 1 ≤ l) (k : ℕ) {t K : ℝ} (ht : 0 < t)
    (hK : ∫⁻ ω, ENNReal.ofReal (formWeight lam lam (cbox r) ω ^ k) ∂planeLaw ≤ ENNReal.ofReal K) :
    noiseLaw l {V | t < formWeight lam lam (cbox r) (torusPull x V)} ≤
      ENNReal.ofReal (K / t ^ k) := by
  have hm : Measurable fun ω => ENNReal.ofReal (formWeight lam lam (cbox r) ω ^ k) :=
    ((formWeight_isClosed hlam (cbox r) 0).2.pow_const k).ennreal_ofReal
  rw [← lintegral_torusPull (l := l) x (a := (-(r : ℤ), -(r : ℤ))) (m := 2 * r + 1) hr hm
    fun ω ω' h => by rw [planeSmall_weight_congr hlam (cbox r) h]] at hK
  have h1 := meas_ge_le_lintegral_div (μ := noiseLaw l)
    ((planeSmall_weight_meas hlam x r).pow_const k).ennreal_ofReal.aemeasurable
    (ε := ENNReal.ofReal (t ^ k)) (ne_of_gt (ENNReal.ofReal_pos.2 (pow_pos ht k)))
    ENNReal.ofReal_ne_top
  refine (measure_mono fun V hV => ?_).trans (h1.trans ?_)
  · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le (le_of_lt hV) k)
  · rw [ENNReal.ofReal_div_of_pos (pow_pos ht k)]
    exact ENNReal.div_le_div_right hK _

/-- A translation of the potential by at most one unit along the normalized constant on the ball of
radius `5 L` keeps half of the least weight on the square of radius `2 L`, proof of
(5.10) [pt:smallcores]. -/
private theorem planeSmall_shift {l : ℕ} [NeZero l] {lam : ℝ} (hlam : 0 < lam) (x : Site l) {L : ℕ}
    (hL1 : 1 ≤ L) (hLlam : 1 ≤ lam * L) (hl : 2 * (5 * L) + 1 ≤ l) {t : ℝ} {V : Site l → ℝ}
    (hV : t < formWeight lam lam (cbox (2 * L)) (torusPull x V)) {u : ℝ} (hu : |u| ≤ 1) :
    t / 2 < formWeight lam lam (cbox (2 * L)) (torusPull x fun z => V z +
      if z ∈ tball x (5 * L) then u / Real.sqrt (tball x (5 * L)).card else 0) := by
  obtain ⟨hinj, hmem⟩ := planeSmall_embed x hl
  have hcard : (L : ℝ) ^ 2 ≤ (tball x (5 * L)).card := by
    have h := Finset.card_le_card_of_injOn _ hmem hinj
    rw [planeSmall_card] at h
    exact_mod_cast (Nat.pow_le_pow_left (by omega : L ≤ 2 * (5 * L) + 1) 2).trans h
  have hsq : (L : ℝ) ≤ Real.sqrt (tball x (5 * L)).card := Real.le_sqrt_of_sq_le hcard
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  obtain ⟨c, hc⟩ : ∃ c, c = u / Real.sqrt (tball x (5 * L)).card := ⟨_, rfl⟩
  rw [← hc]
  have hcl : |c| ≤ lam := by
    rw [hc, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (hL0.trans_le hsq)]
    exact hu.trans (hLlam.trans (mul_le_mul_of_nonneg_left hsq hlam.le))
  have hshift : ∀ w ∈ cbox (2 * L), torusPull x V w =
      torusPull x (fun z => V z + if z ∈ tball x (5 * L) then c else 0) w + -c := by
    intro w hw
    have hw' := planeSmall_cbox.1 hw
    simp only [torusPull]
    rw [ite_eq_left (hmem w (planeSmall_cbox.2 ⟨by omega, by omega⟩))]
    ring
  have h2 := formWeight_shift_le (lam := lam) hlam (cbox (2 * L)) hshift
  have hfac : |lam * -c| / lam ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity), abs_mul, abs_neg, abs_of_pos hlam, sq]
    exact mul_le_mul_of_nonneg_left hcl hlam.le
  have hW0 : 0 ≤ formWeight lam lam (cbox (2 * L))
      (torusPull x (fun z => V z + if z ∈ tball x (5 * L) then c else 0)) :=
    zero_le_one.trans ((formWeight_spec hlam _ _).2 le_rfl).1
  have h3 := lt_of_lt_of_le hV (h2.trans (mul_le_mul_of_nonneg_right
    (by linarith : 1 + |lam * -c| / lam ^ 2 ≤ 2) hW0))
  linarith

open Classical in
/-- The mean mass on a ball of radius `L` around which the least weight exceeds `y^{-1/8}`, proof of
(5.10) [pt:smallcores] on tori. The constant depends on `m` only. -/
theorem bad_mass_le (m : ℕ) : ∃ (r₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ sg lam T y : ℝ, IsEdgeSign sg →
    0 < lam → lam ≤ 1 / 4 → 1 ≤ T → 0 < y → y ≤ 1 → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * lam ^ 2) → ∀ (l : ℕ) [NeZero l],
    r₀ * scaleLen lam 1 ≤ l → ∀ x : Site l,
      ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
          if y ^ (-(1 / 8) : ℝ) <
              formWeight lam lam (cbox (2 * scaleLen lam 1)) (torusPull x fun z => sg * V z) then
            ENNReal.ofReal (vecOn ψ (tball x (scaleLen lam 1)) ^ 2) else 0) V ∂noiseLaw l ≤
        ENNReal.ofReal (C * T * y ^ m * (scaleLen lam 1 : ℝ) ^ 2) * volume J := by
  obtain ⟨C₂, hC₂, hmk⟩ := marked_le (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨CW, hCW⟩ := localForm_weight (a₀ := 5) (by norm_num)
  obtain ⟨K, hK0, hKC⟩ : ∃ K : ℝ, 0 < K ∧ CW (16 * m) ≤ K :=
    ⟨max (CW (16 * m)) 1, lt_max_of_lt_right one_pos, le_max_left _ _⟩
  refine ⟨11, C₂ * (Real.sqrt K * 2 ^ (8 * m)), by positivity, ?_⟩
  intro sg lam T y hsg hlam hlam4 hT hy0 _ J hJ hE l _ hl x
  obtain ⟨hLlam, hL4⟩ := planeSmall_len hlam hlam4
  have h1 : lam * Real.sqrt 1 = lam := by rw [Real.sqrt_one, mul_one]
  have hLf : scaleLen lam 1 = formLen lam := by rw [scaleLen, h1]
  obtain ⟨L, hL⟩ : ∃ L, scaleLen lam 1 = L := ⟨_, rfl⟩
  rw [hL] at hl hLlam hL4 ⊢
  have hlam1 : lam ≤ 1 := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = y ^ (-(1 / 8) : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact Real.rpow_pos_of_pos hy0 _
  rw [← ht]
  obtain ⟨A, hA⟩ : ∃ A : ℝ → Set (Site l → ℝ),
      ∀ a, A a = {V | a < formWeight lam lam (cbox (2 * L)) (torusPull x V)} := ⟨_, fun _ => rfl⟩
  have hAm : ∀ a, MeasurableSet (A a) := fun a => by
    rw [hA]
    exact measurableSet_lt measurable_const (planeSmall_weight_meas hlam x _)
  -- the mean bound for the bad event
  have h := hmk sg lam 1 T hsg hlam hlam1 le_rfl (by rw [h1]; exact hlam1) hT J hJ
    (fun E hEJ => by
      rw [h1]
      exact hE E hEJ) l x L hL.le (by rw [hL]; omega) (A t) (A (t / 2)) (hAm t) (hAm _) (by
      intro V hV u hu
      rw [hA] at hV ⊢
      rw [hL, show L + 4 * L = 5 * L by ring]
      exact planeSmall_shift hlam x (by omega) hLlam (by omega) hV hu)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [h1, Real.sqrt_one, mul_one, hL, div_self hL0, one_pow, mul_one] at h
  -- the probability of the enlarged event
  have hmoment : ∫⁻ ω, ENNReal.ofReal (formWeight lam lam (cbox (2 * L)) ω ^ (16 * m)) ∂planeLaw ≤
      ENNReal.ofReal K := by
    have h := hCW lam 1 hlam hlam1 le_rfl (by rw [h1]; exact hlam1)
      (-((2 * L : ℕ) : ℤ), -((2 * L : ℕ) : ℤ)) (2 * (2 * L) + 1) (by
        rw [h1, ← hLf, hL]
        have : (4 : ℝ) ≤ L := by exact_mod_cast hL4
        push_cast
        linarith) (16 * m)
    rw [h1] at h
    exact h.trans (ENNReal.ofReal_le_ofReal hKC)
  have hprob : noiseLaw l (A (t / 2)) ^ (1 - 1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt K * 2 ^ (8 * m) * y ^ m) := by
    have htail := planeSmall_tail hlam x (r := 2 * L) (by omega) (16 * m) (half_pos ht0) hmoment
    rw [← hA] at htail
    have ht16 : t ^ (16 * m) = (y ^ (2 * m))⁻¹ := by
      rw [ht, ← Real.rpow_natCast (_ ^ (-(1 / 8) : ℝ)), ← Real.rpow_mul hy0.le,
        ← Real.rpow_natCast y (2 * m), ← Real.rpow_neg hy0.le]
      exact congrArg (fun e : ℝ => y ^ e) (by push_cast; ring)
    have hK2 : K / (t / 2) ^ (16 * m) = K * (2 ^ (8 * m) * y ^ m) ^ 2 := by
      have e1 : ((2 : ℝ) ^ (8 * m)) ^ 2 = 2 ^ (16 * m) := by
        rw [← pow_mul]
        exact congrArg (fun n : ℕ => (2 : ℝ) ^ n) (by omega)
      have e2 : (y ^ m) ^ 2 = y ^ (2 * m) := by rw [← pow_mul, mul_comm]
      rw [div_pow, ht16, mul_pow, e1, e2, div_div_eq_mul_div, div_inv_eq_mul, mul_assoc]
    refine (ENNReal.rpow_le_rpow htail (by norm_num)).trans (le_of_eq ?_)
    rw [hK2, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hK0.le, Real.sqrt_sq (by positivity), mul_assoc]
  -- the reflection of the noise
  have hsg2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hflip : ∀ V : Site l → ℝ, (fun z => sg * (sg * V z)) = V := fun V =>
    funext fun z => by rw [← mul_assoc, hsg2, one_mul]
  have hsgm : MeasurableEmbedding fun (V : Site l → ℝ) z => sg * V z := by
    rcases hsg with rfl | rfl
    · simp only [one_mul]
      exact MeasurableEmbedding.id
    · simp only [neg_one_mul]
      exact (MeasurableEquiv.neg (Site l → ℝ)).measurableEmbedding
  rw [← (noiseLaw_sign (l := l) hsg).lintegral_comp_emb hsgm]
  refine le_trans (le_of_eq (lintegral_congr fun V => ?_)) ((h.trans
    (mul_le_mul' le_rfl hprob)).trans ?_)
  · refine congrArg (fun g => torusSum (invDisorder lam) J g fun z => sg * V z) ?_
    funext _ ψ
    rw [hflip, Set.indicator_apply, hA, Set.mem_ofPred_eq]
  have hinv : (lam ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow, mul_comm]
    exact one_le_pow₀ hLlam
  rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  calc C₂ * (lam ^ 2)⁻¹ * T * (Real.sqrt K * 2 ^ (8 * m) * y ^ m)
      ≤ C₂ * (L : ℝ) ^ 2 * T * (Real.sqrt K * 2 ^ (8 * m) * y ^ m) := by gcongr
    _ = _ := by ring

/-! ### The bad balls of a state on the plane -/

/-- The mass of a ball of the plane is a finite sum. -/
private theorem planeSmall_block (ψ : Plane → ℂ) {x : Plane} {r : ℕ} {D : Finset Plane}
    (hD : ∀ z, z ∈ D ↔ planeDist z x ≤ r) : planeBlock ψ x r ^ 2 = ∑ z ∈ D, ‖ψ z‖ ^ 2 := by
  rw [planeBlock, Real.sq_sqrt (tsum_nonneg fun a => by split_ifs <;> positivity),
    tsum_eq_sum (s := D) fun a ha => ite_eq_right (mt (hD a).2 ha)]
  exact Finset.sum_congr rfl fun a ha => ite_eq_left ((hD a).1 ha)

/-- The mass of a ball read from the site `x` is the mass of the translated ball. -/
private theorem planeSmall_block_shift {φ ψ : Plane → ℂ} {x : Plane}
    (h : ∀ w, ‖φ w‖ = ‖ψ (x + w)‖) (c : Plane) (r : ℕ) :
    planeBlock φ (c - x) r = planeBlock ψ c r := by
  rw [planeBlock, planeBlock,
    ← (Equiv.addLeft x).tsum_eq fun z => if planeDist z c ≤ r then ‖ψ z‖ ^ 2 else 0]
  refine congrArg Real.sqrt (tsum_congr fun w => ?_)
  have hd : planeDist (x + w) c = planeDist w (c - x) := by
    simp only [planeDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    omega
  simp only [Equiv.coe_addLeft, hd, h]

/-- A unit vector of the plane has half of its mass in a ball of radius `R` when its radius is at
most `R`, (2.3) [eq:radius]. -/
private theorem planeSmall_half {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) {R : ℕ}
    (hR : planeRadius ψ ≤ R) : ∃ c : Plane, 1 / 2 ≤ planeBlock ψ c R ^ 2 := by
  have h : planeHalfMassWithin ψ R := by
    by_contra h
    exact absurd ((planeRadius_tests hψ R).2.2 h) (not_lt.2 (Nat.cast_le.2 hR))
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [planeBlock, Real.sq_sqrt (tsum_nonneg fun a => by split_ifs <;> positivity)]
  simpa only [Nat.cast_le] using hc

/-- The alternating sign has absolute value one. -/
private theorem planeSmall_stagger_norm (sg : ℝ) (y : Plane) : ‖stagger sg y‖ = 1 := by
  unfold stagger
  split_ifs <;> simp

/-- The alternating sign changes by the factor `sg` along a bond. -/
private theorem planeSmall_stagger {sg : ℝ} (hsg : IsEdgeSign sg) {y w : Plane}
    (h : (y.1 - w.1).natAbs + (y.2 - w.2).natAbs = 1) :
    stagger sg w = (sg : ℂ) * stagger sg y := by
  rcases hsg with rfl | rfl
  · simp [stagger, show (1 : ℝ) ≠ -1 by norm_num]
  · have hp : Odd (w.1 + w.2) ↔ ¬Odd (y.1 + y.2) := by
      simp only [Int.odd_iff]
      omega
    simp only [stagger, true_and, hp]
    split_ifs <;> simp

/-- An eigenvector at the energy `sg v`, read from the site `x` with the alternating sign removed,
solves the equation at the energy `v` for the potential `sg ω(x + ·)`. -/
private theorem planeSmall_eq {M sg v : ℝ} (hsg : IsEdgeSign sg) {ω : Plane → ℝ} {ψ : Plane → ℂ}
    (h : ∀ y, planeApply M ω ψ y = ((sg * v : ℝ) : ℂ) * ψ y) (x y : Plane) :
    planeApply M (fun z => sg * ω (x + z)) (planeLift sg x ψ) y =
      (v : ℂ) * planeLift sg x ψ y := by
  have hn : ∀ w : Plane, (y.1 - w.1).natAbs + (y.2 - w.2).natAbs = 1 →
      planeLift sg x ψ w = (sg : ℂ) * stagger sg y * ψ (x + w) := fun w hw => by
    rw [planeLift, planeSmall_stagger hsg hw]
  have hs : (sg : ℂ) * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have h1 := h (x + y)
  rw [planeApply] at h1 ⊢
  rw [hn (y + (1, 0)) (by simp), hn (y - (1, 0)) (by simp), hn (y + (0, 1)) (by simp),
    hn (y - (0, 1)) (by simp), planeLift, ← add_assoc, ← add_assoc, ← add_sub_assoc,
    ← add_sub_assoc]
  push_cast at h1 ⊢
  linear_combination ((sg : ℂ) * stagger sg y) * h1 + (stagger sg y * ψ (x + y) * v) * hs

/-- The bad balls of a state with a small radius on the plane, as on tori, proof of
(5.10) [pt:smallcores]. -/
theorem plane_small_bad : ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ sg lam T u : ℝ, IsEdgeSign sg → 0 < lam →
    lam ≤ 1 / 4 → 1 ≤ T → u ≤ T → ∀ (ω : Plane → ℝ) (ψ : Plane → ℂ),
    PlaneState (invDisorder lam) ω (sg * (shiftedEdge lam - u * lam ^ 2)) ψ →
    ∀ R : ℕ, planeRadius ψ ≤ R → lam * (R + 1) * Real.sqrt T ≤ y₀ → ∃ c : Plane, ∀ x : Plane,
      2 * planeDist x c ≤ scaleLen lam 1 → 1 / 2 ≤ planeBlock ψ x (scaleLen lam 1) ^ 2 ∧
        (lam * (R + 1) * Real.sqrt T) ^ (-(1 / 8) : ℝ) <
          formWeight lam lam (cbox (2 * scaleLen lam 1)) fun z => sg * ω (x + z) := by
  obtain ⟨C₀, hC₀, hcore⟩ := core_mass_le
  have h4C : 0 < 4 * C₀ := by linarith
  refine ⟨min (1 / 4) ((4 * C₀) ^ (-(8 / 5) : ℝ)),
    lt_min (by norm_num) (Real.rpow_pos_of_pos h4C _), ?_⟩
  intro sg lam T u hsg hlam hlam4 hT huT ω ψ hψ R hR hy
  have hsT : 1 ≤ Real.sqrt T := Real.one_le_sqrt.2 hT
  have hlam1 : lam ≤ 1 := by linarith
  have hLf : scaleLen lam 1 = formLen lam := by rw [scaleLen, Real.sqrt_one, mul_one]
  have hLlam := (planeSmall_len hlam hlam4).1
  obtain ⟨L, hL⟩ : ∃ L, scaleLen lam 1 = L := ⟨_, rfl⟩
  rw [hL] at hLlam ⊢
  have hRL : 4 * (R + 1) ≤ L := by
    have h1 : lam * ((R : ℝ) + 1) ≤ 1 / 4 :=
      (le_mul_of_one_le_right (by positivity) hsT).trans (hy.trans (min_le_left _ _))
    have h2 : lam * (4 * ((R : ℝ) + 1)) ≤ lam * L := by linarith
    exact_mod_cast le_of_mul_le_mul_left h2 hlam
  obtain ⟨c, hc⟩ := planeSmall_half hψ.2 hR
  refine ⟨c, fun x hx => ⟨?_, ?_⟩⟩
  · -- the ball of radius `L` about `x` contains the half-mass ball
    obtain ⟨B, hB, -⟩ := planeSmall_ball c R
    obtain ⟨B', hB', -⟩ := planeSmall_ball x L
    rw [planeSmall_block ψ hB] at hc
    rw [planeSmall_block ψ hB']
    refine hc.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
      fun _ _ _ => sq_nonneg _)
    have h1 := (hB z).1 hz
    refine (hB' z).2 ?_
    simp only [planeDist] at h1 hx ⊢
    omega
  by_contra hW
  rw [not_lt] at hW
  obtain ⟨W, hWdef⟩ : ∃ W, formWeight lam lam (cbox (2 * L)) (fun z => sg * ω (x + z)) = W :=
    ⟨_, rfl⟩
  have hnorm : ∀ w, ‖planeLift sg x ψ w‖ = ‖ψ (x + w)‖ := fun w => by
    rw [planeLift, norm_mul, planeSmall_stagger_norm, one_mul]
  have hm : mass (planeLift sg x ψ) ≤ 1 := by
    simp only [mass, hnorm]
    exact (((Equiv.addLeft x).tsum_eq fun y => ‖ψ y‖ ^ 2).trans hψ.2.2).le
  have hℓ : Memℓp (planeLift sg x ψ) 2 := by
    refine memℓp_gen ?_
    have h1 := (Equiv.addLeft x).summable_iff.2 (hψ.2.1.summable (by norm_num))
    simpa [Function.comp_def, hnorm] using h1
  obtain ⟨D, hD, -⟩ := planeSmall_ball (c - x) (R + L)
  have hDbox : ∀ a ∈ D, a ∈ cbox (2 * L) := fun a ha => by
    have h1 := (hD a).1 ha
    simp only [planeDist, Prod.fst_sub, Prod.snd_sub] at h1 hx
    refine planeSmall_cbox.2 ⟨?_, ?_⟩ <;> omega
  obtain ⟨Y, hY⟩ := coreGauge_of_weight (lam := lam) hlam (cbox (2 * L)) fun z => sg * ω (x + z)
  have hW1 : 1 ≤ W := hWdef ▸ ((formWeight_spec hlam _ _).2 le_rfl).1
  rw [hWdef] at hW hY
  have hG : CoreGauge lam lam W D (fun z => sg * ω (x + z)) Y :=
    ⟨fun a ha => hY.1 a (hDbox a ha), fun v hv => hY.2 v fun a ha => hv a (mt (hDbox a) ha)⟩
  have hest := hcore lam lam W T u hlam hlam hlam1 hW1 hT huT _ Y (c - x) R D
    (fun a ha => (hD a).2 (by rw [← hLf, hL] at ha; exact ha)) hG _ hℓ hm
    fun a _ => planeSmall_eq hsg hψ.1.2.2 x a
  rw [planeSmall_block_shift hnorm] at hest
  -- the two bounds of the mass contradict each other
  obtain ⟨y, hydef⟩ : ∃ y, lam * (R + 1) * Real.sqrt T = y := ⟨_, rfl⟩
  rw [hydef] at hy hW hest
  have hy0 : 0 < y := by
    rw [← hydef]
    positivity
  have h58 : y * (y ^ (-(1 / 8) : ℝ)) ^ 3 = y ^ (5 / 8 : ℝ) := by
    rw [← Real.rpow_natCast (_ ^ (-(1 / 8) : ℝ)), ← Real.rpow_mul hy0.le]
    nth_rewrite 1 [← Real.rpow_one y]
    rw [← Real.rpow_add hy0]
    norm_num
  have hsmall : y ^ (5 / 8 : ℝ) ≤ (4 * C₀)⁻¹ := by
    refine (Real.rpow_le_rpow hy0.le (hy.trans (min_le_right _ _)) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul h4C.le, show (-(8 / 5) : ℝ) * (5 / 8) = -1 by norm_num,
      Real.rpow_neg_one]
  have hfin : (1 : ℝ) / 2 ≤ 1 / 4 :=
    calc (1 : ℝ) / 2 ≤ C₀ * y * W ^ 3 := hc.trans hest
      _ ≤ C₀ * y * (y ^ (-(1 / 8) : ℝ)) ^ 3 := by gcongr
      _ = C₀ * y ^ (5 / 8 : ℝ) := by rw [mul_assoc, h58]
      _ ≤ C₀ * (4 * C₀)⁻¹ := mul_le_mul_of_nonneg_left hsmall hC₀.le
      _ = 1 / 4 := by field_simp
  norm_num at hfin

/-! ### Bounded scaled energies on every space -/

/-- The disorder parameter is positive. -/
private theorem planeSmall_inv_pos {lam : ℝ} (h : 0 < lam) : 0 < invDisorder lam := by
  unfold invDisorder
  positivity

/-- The open window of half width `2 T λ²` at the shifted edge (2.1) [eq:shift]. -/
private theorem planeSmall_window_open (sg lam T : ℝ) :
    IsOpen {E : ℝ | |sg * E - shiftedEdge lam| < 2 * T * lam ^ 2} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The energies of the closed window of half width `T λ²` are in the open one of twice the
width. -/
private theorem planeSmall_window_sub {sg lam T : ℝ} (hlam : 0 < lam) (hT : 1 ≤ T) {J : Set ℝ}
    (hE : ∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * lam ^ 2) :
    J ⊆ {E : ℝ | |sg * E - shiftedEdge lam| < 2 * T * lam ^ 2} := fun E hEJ => by
  have : 0 < T * lam ^ 2 := by positivity
  exact (hE E hEJ).trans_lt (by linarith)

/-- A condition on the side with a larger bound implies the one with a smaller bound. -/
private theorem planeSmall_side {X : Space} {S S' : ℝ} (h : X.SideGE S) (hS : S' ≤ S) :
    X.SideGE S' := by
  cases X with
  | plane => trivial
  | torus l hl => exact hS.trans h

/-- (5.9) [pt:localdos] on tori and on the plane. -/
theorem space_local_density : ∃ r₀ c C : ℝ, 0 < r₀ ∧ 0 < c ∧ 0 < C ∧ ∀ sg lam T : ℝ,
    IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 → 1 ≤ T → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * lam ^ 2) → ∀ X : Space, X.SideGE (r₀ / lam) →
      ENNReal.ofReal (c * Real.exp (-(C * T ^ 2))) * volume J ≤
          X.total (invDisorder lam) J (fun _ => 1) ∧
        X.total (invDisorder lam) J (fun _ => 1) ≤ ENNReal.ofReal (C * T) * volume J := by
  obtain ⟨r₀, c, C, hr, hc, hC, h⟩ := local_density
  refine ⟨r₀, c, 4 * C, hr, hc, by linarith, fun sg lam T hsg hl hl4 hT J hJ hE X hX => ?_⟩
  cases X with
  | torus l hl0 =>
    obtain ⟨h1, h2⟩ := h sg lam T hsg hl hl4 hT J hJ hE l hl0 hX
    refine ⟨le_trans ?_ h1, h2.trans ?_⟩
    · gcongr
      nlinarith [sq_nonneg T]
    · gcongr
      linarith
  | plane =>
    refine total_of_tori (planeSmall_inv_pos hl) (planeSmall_window_open sg lam T)
      ENNReal.ofReal_ne_top ⌈r₀ / lam⌉₊ (fun l hl0 hll J' hJ' hm => ?_)
      (planeSmall_window_sub hl hT hE) hJ
    obtain ⟨h1, h2⟩ := h sg lam (2 * T) hsg hl hl4 (by linarith) J' hm (fun E hEJ => (hJ' hEJ).le)
      l hl0 (Nat.ceil_le.1 hll)
    refine ⟨le_trans (le_of_eq ?_) h1, h2.trans ?_⟩
    · rw [show 4 * C * T ^ 2 = C * (2 * T) ^ 2 by ring]
    · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      nlinarith

/-! ### The mass on a bad ball as a local mark -/

/-- The mass on the centred square of radius `L` times the indicator that the least weight on the
square of radius `2 L` exceeds `t` is a local mark in the sense of §6.1 [ext:5.1]; for fixed
disorder it is continuous in the state. -/
private theorem planeSmall_mark {lam : ℝ} (hlam : 0 < lam) (sg t : ℝ) (L : ℕ) :
    LocalMark (cbox (2 * L)) fun ω ψ =>
      {ω : Plane → ℝ | t < formWeight lam lam (cbox (2 * L)) fun z => sg * ω z}.indicator
        (fun _ => ∑ y ∈ cbox L, ‖ψ y‖ₑ ^ 2) ω := by
  have hsub : cbox L ⊆ cbox (2 * L) := fun y hy => by
    have := planeSmall_cbox.1 hy
    exact planeSmall_cbox.2 ⟨by omega, by omega⟩
  have hB : MeasurableSet
      {ω : Plane → ℝ | t < formWeight lam lam (cbox (2 * L)) fun z => sg * ω z} :=
    measurableSet_lt measurable_const ((formWeight_isClosed hlam _ 0).2.comp (by fun_prop))
  refine ⟨?_, fun ω ω' ψ ψ' hω hψ => ?_, fun ω => ?_, fun ω c ψ => ?_, 1, fun ω ψ => ?_⟩
  · classical
    simp only [Set.indicator_apply]
    exact Measurable.ite (measurable_fst hB) (by fun_prop) measurable_const
  · have h1 := planeSmall_weight_congr hlam (cbox (2 * L)) (ω := fun z => sg * ω z)
      (ω' := fun z => sg * ω' z) fun y hy => by rw [hω y hy]
    have h2 : ∑ y ∈ cbox L, ‖ψ y‖ₑ ^ 2 = ∑ y ∈ cbox L, ‖ψ' y‖ₑ ^ 2 :=
      Finset.sum_congr rfl fun y hy => by rw [hψ y (hsub hy)]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, h1, h2]
  · by_cases h : ω ∈ {ω : Plane → ℝ | t < formWeight lam lam (cbox (2 * L)) fun z => sg * ω z}
    · simp only [Set.indicator_of_mem h]
      exact Continuous.lowerSemicontinuous (by fun_prop)
    · simp only [Set.indicator_of_notMem h]
      exact lowerSemicontinuous_const
  · have h : ∑ y ∈ cbox L, ‖(c • ψ) y‖ₑ ^ 2 =
        ENNReal.ofReal (‖c‖ ^ 2) * ∑ y ∈ cbox L, ‖ψ y‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [Pi.smul_apply, eNorm_smul, mul_pow]
    simp only [h, Set.indicator_apply]
    split_ifs
    · rfl
    · rw [mul_zero]
  · refine (Set.indicator_le_self' (fun _ _ => bot_le) ω).trans ?_
    rw [ENNReal.coe_one, one_mul]
    exact Finset.sum_le_sum_of_subset hsub

/-- The sum of the squared moduli over a finite set in extended nonnegative numbers. -/
private theorem planeSmall_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ENNReal.ofReal (∑ y ∈ s, ‖f y‖ ^ 2) = ∑ y ∈ s, ‖f y‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun y _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

open Classical in
/-- On a torus of side at least `2 L + 1` the local mark, read periodically at the origin, is at
most the mass on the ball of radius `L` around the origin times the indicator of the bad event. -/
private theorem planeSmall_mark_torus {l : ℕ} [NeZero l] {L : ℕ} (hl : 2 * L + 1 ≤ l)
    (lam sg t : ℝ) (V : Site l → ℝ) (ψ : Site l → ℂ) :
    {ω : Plane → ℝ | t < formWeight lam lam (cbox (2 * L)) fun z => sg * ω z}.indicator
        (fun _ => ∑ y ∈ cbox L, ‖pullOn ψ y‖ₑ ^ 2) (torusPull 0 V) ≤
      if t < formWeight lam lam (cbox (2 * L)) (torusPull 0 fun z => sg * V z) then
        ENNReal.ofReal (vecOn ψ (tball 0 L) ^ 2) else 0 := by
  obtain ⟨hinj, hmem⟩ := planeSmall_embed (0 : Site l) hl
  have hpull : (fun z => sg * torusPull 0 V z) = torusPull 0 fun z => sg * V z := by
    funext z
    simp only [torusPull]
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, hpull]
  split_ifs
  · rw [vecOn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), planeSmall_ofReal]
    have h : ∀ y : Plane, pullOn ψ y =
        ψ ((0 : Site l).1 + (y.1 : ZMod l), (0 : Site l).2 + (y.2 : ZMod l)) := fun y => by
      rw [Prod.fst_zero, Prod.snd_zero, zero_add, zero_add, pullOn]
    simp only [h]
    rw [← Finset.sum_image (f := fun z => ‖ψ z‖ₑ ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hmem)
  · exact le_rfl

/-- A state on the plane whose radius is at most `R`, so that there are bad balls about all sites
within `L/2` of a centre, is counted by the sum of the local marks over the sites, proof of
(5.10) [pt:smallcores]. -/
private theorem planeSmall_cover {lam sg t : ℝ} {L : ℕ} (hL : 1 ≤ L) {ω : Plane → ℝ}
    {ψ : Plane → ℂ} {c : Plane} (hc : ∀ x : Plane, 2 * planeDist x c ≤ L →
      1 / 2 ≤ planeBlock ψ x L ^ 2 ∧
        t < formWeight lam lam (cbox (2 * L)) fun z => sg * ω (x + z)) :
    1 ≤ ENNReal.ofReal (2 / (L : ℝ) ^ 2) * ∑' i : Plane,
      {ω : Plane → ℝ | t < formWeight lam lam (cbox (2 * L)) fun z => sg * ω z}.indicator
        (fun _ => ∑ y ∈ cbox L, ‖ψ (y + i)‖ₑ ^ 2) fun y => ω (y + i) := by
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ≥0∞, ∀ i, F i =
      {ω : Plane → ℝ | t < formWeight lam lam (cbox (2 * L)) fun z => sg * ω z}.indicator
        (fun _ => ∑ y ∈ cbox L, ‖ψ (y + i)‖ₑ ^ 2) fun y => ω (y + i) := ⟨_, fun _ => rfl⟩
  simp only [← hF]
  obtain ⟨D, hD, hDc⟩ := planeSmall_ball c (L / 2)
  have hN : ∀ i ∈ D, ENNReal.ofReal (1 / 2) ≤ F i := by
    intro i hi
    obtain ⟨hmass, hw⟩ := hc i (by
      have := (hD i).1 hi
      omega)
    have hcomm : (fun z => sg * ω (z + i)) = fun z => sg * ω (i + z) := by
      funext z
      rw [add_comm]
    rw [hF, Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, hcomm]; exact hw), ← planeSmall_ofReal]
    refine ENNReal.ofReal_le_ofReal (hmass.trans (le_of_eq ?_))
    obtain ⟨B, hB, -⟩ := planeSmall_ball i L
    rw [planeSmall_block ψ hB]
    refine (Finset.sum_bij (fun y _ => y + i) (fun y hy => ?_) (fun _ _ _ _ h => add_right_cancel h)
      (fun z hz => ⟨z - i, ?_, sub_add_cancel z i⟩) fun _ _ => rfl).symm
    · have := planeSmall_cbox.1 hy
      refine (hB _).2 ?_
      simp only [planeDist, Prod.fst_add, Prod.snd_add]
      omega
    · have := (hB z).1 hz
      simp only [planeDist] at this
      refine planeSmall_cbox.2 ?_
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
  have hcard : L ^ 2 ≤ D.card := by
    rw [hDc]
    exact Nat.pow_le_pow_left (by omega) 2
  have hsum : ENNReal.ofReal ((L : ℝ) ^ 2 * (1 / 2)) ≤ ∑' i, F i := by
    refine le_trans ?_ (sum_le_tsum D)
    refine le_trans ?_ (Finset.sum_le_sum hN)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' ?_ le_rfl
    rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact_mod_cast hcard
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hsum)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← ENNReal.ofReal_mul (by positivity),
    show 2 / (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (1 / 2)) = 1 by field_simp, ENNReal.ofReal_one]

/-- The transport step of (5.10) [pt:smallcores] on the plane: if every state with energy in `J` and
the condition `F` is counted by the sum of the translates of a local mark, its intensity is at most
the mean of the mark. -/
private theorem planeSmall_transport {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {B : Finset Plane} {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞} (hg : LocalMark B g)
    {F : ℝ → ℕ → Prop} {a : ℝ}
    (h : ∀ ω e ψ, e ∈ J → PlaneState M ω e ψ → F e (planeRadius ψ) →
      1 ≤ ENNReal.ofReal a * ∑' i : Plane, g (fun y => ω (y + i)) fun y => ψ (y + i)) :
    Space.plane.intensity M J (Space.ind F) ≤
      ENNReal.ofReal a * ∫⁻ ω, planeSum M J (fun _ ψ => g ω ψ) ω ∂planeLaw := by
  have ht := plane_transport hM hJ (w := fun _ ω ψ => g ω ψ) (hg.meas.comp measurable_snd)
    (fun _ ω ψ c hc => by rw [hg.smul, hc, one_pow, ENNReal.ofReal_one, one_mul]) one_pos
  have hsq : square (0 : Plane) 1 = {0} := by
    ext y
    simp only [square, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero]
    omega
  simp only [hsq, Finset.sum_singleton, one_smul] at ht
  rw [← ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  simp only [planeSum]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
  refine le_trans ?_ (mul_le_mul' le_rfl (le_iSup₂_of_le ψ hψ le_rfl))
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  unfold Space.ind
  split_ifs with hF
  · exact h ω e ψ hψ.1 hψ.2 hF
  · exact bot_le

/-- The mean of the local mark on the plane, by the transfer of §6.1 [ext:5.1] from the bound of the
mean mass on a bad ball of a torus. -/
private theorem planeSmall_mean {m r₀ : ℕ} {C sg lam T y : ℝ} (hlam : 0 < lam) (hT : 1 ≤ T)
    (h : ∀ J : Set ℝ, MeasurableSet J → (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ 2 * T * lam ^ 2) →
      ∀ (l : ℕ) [NeZero l], r₀ * scaleLen lam 1 ≤ l →
        ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
          open Classical in if y ^ (-(1 / 8) : ℝ) <
              formWeight lam lam (cbox (2 * scaleLen lam 1)) (torusPull 0 fun z => sg * V z) then
            ENNReal.ofReal (vecOn ψ (tball 0 (scaleLen lam 1)) ^ 2) else 0) V ∂noiseLaw l ≤
        ENNReal.ofReal (C * (2 * T) * y ^ m * (scaleLen lam 1 : ℝ) ^ 2) * volume J)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hE : ∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * lam ^ 2) :
    ∫⁻ ω, planeSum (invDisorder lam) J (fun _ ψ =>
      {ω : Plane → ℝ | y ^ (-(1 / 8) : ℝ) <
        formWeight lam lam (cbox (2 * scaleLen lam 1)) fun z => sg * ω z}.indicator
          (fun _ => ∑ y ∈ cbox (scaleLen lam 1), ‖ψ y‖ₑ ^ 2) ω) ω ∂planeLaw ≤
      ENNReal.ofReal (C * (2 * T) * y ^ m * (scaleLen lam 1 : ℝ) ^ 2) * volume J := by
  rw [← setLIntegral_const]
  refine local_mark_le (planeSmall_inv_pos hlam) (planeSmall_window_open sg lam T)
    (planeSmall_mark hlam sg _ _) measurable_const (fun K hK _ => ?_)
    (r₀ * scaleLen lam 1 + (2 * scaleLen lam 1 + 1)) (fun l _ hl J' hJ' hm => ?_)
    (planeSmall_window_sub hlam hT hE) hJ
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
  · rw [setLIntegral_const]
    refine le_trans (lintegral_mono fun V => tsum_le_tsum fun e => iSup₂_mono fun ψ _ => ?_)
      (h J' hm (fun E hEJ => (hJ' hEJ).le) l (by omega))
    exact planeSmall_mark_torus (by omega) lam sg _ V ψ

/-- (5.10) [pt:smallcores] on tori and on the plane: the constant depends on `m` only. -/
theorem space_small_cores {m : ℕ} (hm : 1 ≤ m) : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ sg lam T : ℝ,
    IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 → 1 ≤ T → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * lam ^ 2) → ∀ X : Space, X.SideGE (r₀ / lam) →
    ∀ R : ℝ, 0 ≤ R →
      X.intensity (invDisorder lam) J (Space.ind fun _ r => (r : ℝ) ≤ R) ≤
        ENNReal.ofReal (C * T * (lam * (R + 1) * Real.sqrt T) ^ m) * volume J := by
  obtain ⟨y₀, hy₀, hbad⟩ := plane_small_bad
  obtain ⟨r₁, C₁, hr₁, hC₁, htori⟩ := small_cores_le hm
  obtain ⟨r₂, _, C₂, -, -, hC₂, hdens⟩ := space_local_density
  obtain ⟨r₃, C₃, hC₃, hmean⟩ := bad_mass_le m
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = min y₀ 1 := ⟨_, rfl⟩
  have hy₁0 : 0 < y₁ := by
    rw [hy₁]
    exact lt_min hy₀ one_pos
  refine ⟨r₁, max C₁ (max (C₂ / y₁ ^ m) (4 * C₃)), hr₁, lt_max_of_lt_left hC₁,
    fun sg lam T hsg hlam hlam4 hT J hJ hE X hX R hR => ?_⟩
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 (by linarith)
  cases X with
  | torus l hl =>
    refine (htori sg lam T hsg hlam hlam4 hT J hJ hE l hl hX R hR).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    gcongr
    exact le_max_left _ _
  | plane =>
    have hM := planeSmall_inv_pos hlam
    rcases lt_or_ge y₁ (lam * (R + 1) * Real.sqrt T) with hbig | hsmall
    · -- a large value of `λ (R + 1) √T`: the upper density bound
      have htot : Space.plane.intensity (invDisorder lam) J (Space.ind fun _ r => (r : ℝ) ≤ R) ≤
          Space.plane.total (invDisorder lam) J fun _ => 1 := by
        refine le_trans (lintegral_mono fun ω => tsum_le_tsum fun e =>
          iSup₂_mono fun ψ _ => mul_le_mul' le_rfl ?_)
          (Space.plane.intensity_le_total hM hJ measurable_const)
        unfold Space.ind
        split_ifs <;> simp
      refine htot.trans ((hdens sg lam T hsg hlam hlam4 hT J hJ hE Space.plane trivial).2.trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
      calc C₂ * T = C₂ / y₁ ^ m * T * y₁ ^ m := by field_simp
        _ ≤ _ := by
            gcongr
            exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨R', hR'⟩ : ∃ R' : ℕ, ⌊R⌋₊ = R' := ⟨_, rfl⟩
    have hR'R : (R' : ℝ) ≤ R := by
      rw [← hR']
      exact Nat.floor_le hR
    obtain ⟨y, hydef⟩ : ∃ y, y = lam * (R' + 1) * Real.sqrt T := ⟨_, rfl⟩
    have hy0 : 0 < y := by
      rw [hydef]
      positivity
    have hyY : y ≤ lam * (R + 1) * Real.sqrt T := by
      rw [hydef]
      gcongr
    have hyy₁ := hyY.trans hsmall
    have hsg2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have hL4 := (planeSmall_len hlam hlam4).2
    have hL0 : (scaleLen lam 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h1 := planeSmall_transport hM hJ (F := fun _ r => (r : ℝ) ≤ R)
      (a := 2 / (scaleLen lam 1 : ℝ) ^ 2)
      (planeSmall_mark hlam sg (y ^ (-(1 / 8) : ℝ)) (scaleLen lam 1)) fun ω e ψ heJ hψ hr => by
        obtain ⟨u, hu⟩ : ∃ u, u = (shiftedEdge lam - sg * e) / lam ^ 2 := ⟨_, rfl⟩
        have huT : u ≤ T := by
          rw [hu, div_le_iff₀ (by positivity)]
          linarith [(abs_le.1 (hE e heJ)).1]
        have he : sg * (shiftedEdge lam - u * lam ^ 2) = e := by
          rw [hu, div_mul_cancel₀ _ (by positivity), sub_sub_cancel, ← mul_assoc, hsg2, one_mul]
        obtain ⟨c, hc⟩ := hbad sg lam T u hsg hlam hlam4 hT huT ω ψ (by rw [he]; exact hψ) R'
          (hR' ▸ Nat.le_floor hr) (by
            rw [← hydef]
            exact hyy₁.trans (hy₁.le.trans (min_le_left _ _)))
        rw [← hydef] at hc
        exact planeSmall_cover (by omega) hc
    have h2 := planeSmall_mean (m := m) (r₀ := r₃) (C := C₃) (y := y) hlam hT
      (fun J' hJ' hE' l _ hl => hmean sg lam (2 * T) y hsg hlam hlam4 (by linarith) hy0
        (hyy₁.trans (hy₁.le.trans (min_le_right _ _))) J' hJ' hE' l hl 0) hJ hE
    refine h1.trans ((mul_le_mul' le_rfl h2).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    calc 2 / (scaleLen lam 1 : ℝ) ^ 2 * (C₃ * (2 * T) * y ^ m * (scaleLen lam 1 : ℝ) ^ 2)
        = 4 * C₃ * T * y ^ m := by
          field_simp
          ring
      _ ≤ _ := by
          gcongr
          exact (le_max_right _ _).trans (le_max_right _ _)

/-- (5.11) [pt:compactdos] on tori and on the plane. -/
theorem space_compact {T q : ℝ} (hT : 1 ≤ T) (hq : 0 < q) : ∃ b c C r₀ lam₀ : ℝ, 0 < b ∧ 0 < c ∧
    0 < C ∧ 0 < r₀ ∧ 0 < lam₀ ∧ ∀ sg lam : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ lam₀ →
    ∀ J : Set ℝ, MeasurableSet J → (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * lam ^ 2) →
    ∀ X : Space, X.SideGE (r₀ / lam) →
      ENNReal.ofReal c * volume J ≤ X.total (invDisorder lam) J (fun _ => 1) ∧
        X.total (invDisorder lam) J (fun _ => 1) ≤ ENNReal.ofReal C * volume J ∧
        X.intensity (invDisorder lam) J (Space.ind fun _ r => lam * r ≤ b) ≤
          ENNReal.ofReal q * X.total (invDisorder lam) J fun _ => 1 := by
  obtain ⟨r₀, c, C, hr, hc, hC, h⟩ := space_local_density
  obtain ⟨r₁, C₁, hr₁, hC₁, h₁⟩ := space_small_cores (m := 1) le_rfl
  have hT0 : 0 < Real.sqrt T := Real.sqrt_pos.2 (by linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = c * Real.exp (-(C * T ^ 2)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = q * a / (C₁ * T * Real.sqrt T) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  refine ⟨κ / 2, a, C * T, max r₀ r₁, min (1 / 4) (κ / 2), by positivity, ha0, by positivity,
    lt_max_of_lt_left hr, by positivity, fun sg lam hsg hl hl' J hJ hE X hX => ?_⟩
  have hl4 := hl'.trans (min_le_left _ _)
  have hlκ := hl'.trans (min_le_right _ _)
  obtain ⟨h2, h3⟩ := h sg lam T hsg hl hl4 hT J hJ hE X
    (planeSmall_side hX (div_le_div_of_nonneg_right (le_max_left _ _) hl.le))
  rw [← ha] at h2
  refine ⟨h2, h3, ?_⟩
  have h4 := h₁ sg lam T hsg hl hl4 hT J hJ hE X
    (planeSmall_side hX (div_le_div_of_nonneg_right (le_max_right _ _) hl.le)) (κ / 2 / lam)
    (by positivity)
  have e : (fun (_ : ℝ) (r : ℕ) => (r : ℝ) ≤ κ / 2 / lam) =
      fun _ (r : ℕ) => lam * (r : ℝ) ≤ κ / 2 := by
    funext e r
    rw [le_div_iff₀ hl, mul_comm]
  rw [e] at h4
  refine h4.trans (le_trans ?_ (mul_le_mul' le_rfl h2))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hq.le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h5 : lam * (κ / 2 / lam + 1) ≤ κ := by
    rw [mul_add, mul_div_cancel₀ _ hl.ne']
    linarith
  calc C₁ * T * (lam * (κ / 2 / lam + 1) * Real.sqrt T) ^ 1
      ≤ C₁ * T * (κ * Real.sqrt T) := by
        rw [pow_one]
        gcongr
    _ = q * a := by
        rw [hκ]
        field_simp

end AndersonEdge
