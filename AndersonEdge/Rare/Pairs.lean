module

public import AndersonEdge.Decay.Corr
public import AndersonEdge.Rare.Upper

/-!
# A single packet

The sum over pairs of active balls of §5.4 [ext:4.4], near and far, and the conclusion that a state
outside a small exceptional intensity has almost all of its mass in one ball of radius `O(L)`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Balls of the torus -/

section Balls

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least representative of the difference. -/
private theorem pairs_cyclic (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem pairs_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem pairs_tri (x y z : Site l) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [pairs_cyclic]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- Membership in a ball. -/
private theorem pairs_mem {x z : Site l} {r : ℕ} : z ∈ tball x r ↔ torusDist z x ≤ r := by
  simp [tball]

/-- Membership in the square of radius `R` of the plane. -/
private theorem pairs_cbox {R : ℕ} {p : Plane} :
    p ∈ cbox R ↔ p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico]
  push_cast
  omega

/-- The number of sites of the square of radius `R` of the plane. -/
private theorem pairs_cbox_card (R : ℕ) : (cbox R).card = (2 * R + 1) ^ 2 := by
  have h : (-(R : ℤ) + ((2 * R + 1 : ℕ) : ℤ) - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [cbox, square, Finset.card_product, Int.card_Ico, sq]
  simp only [h]

/-- A step of `k` sites moves a coordinate by at most `|k|`. -/
private theorem pairs_step (a : ZMod l) (k : ℤ) : cyclicDist (a + (k : ZMod l)) a ≤ k.natAbs := by
  rw [pairs_cyclic, add_sub_cancel_left]
  exact ZMod.natAbs_min_of_le_div_two l _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- The square of radius `R` of the plane covers the ball of radius `R` of the torus. -/
private theorem pairs_ball_image (x : Site l) (R : ℕ) :
    tball x R = (cbox R).image fun p => (x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l)) := by
  ext z
  rw [pairs_mem, Finset.mem_image]
  constructor
  · intro h
    refine ⟨((z.1 - x.1).valMinAbs, (z.2 - x.2).valMinAbs), ?_, ?_⟩
    · rw [pairs_cbox, ← pairs_cyclic, ← pairs_cyclic]
      exact max_le_iff.1 h
    · simp
  · rintro ⟨p, hp, rfl⟩
    have hp' := pairs_cbox.1 hp
    exact max_le ((pairs_step _ _).trans hp'.1) ((pairs_step _ _).trans hp'.2)

omit [NeZero l] in
/-- The sites of a square of side at most `l` are distinct on the torus. -/
private theorem pairs_embed (x : Site l) {R : ℕ} (hR : 2 * R + 1 ≤ l) :
    Set.InjOn (fun p : Plane => ((x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l)) : Site l))
      (cbox R : Set Plane) := by
  have key : ∀ a b : ℤ, a.natAbs ≤ R → b.natAbs ≤ R → (a : ZMod l) = b → a = b := by
    intro a b ha hb h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).1 h
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  intro p hp q hq h
  have hp' := pairs_cbox.1 (Finset.mem_coe.1 hp)
  have hq' := pairs_cbox.1 (Finset.mem_coe.1 hq)
  simp only [Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (key _ _ hp'.1 hq'.1 h.1) (key _ _ hp'.2 hq'.2 h.2)

/-- The number of sites of an embedded ball. -/
private theorem pairs_card (x : Site l) {R : ℕ} (hR : 2 * R + 1 ≤ l) :
    (tball x R).card = (2 * R + 1) ^ 2 := by
  rw [pairs_ball_image, Finset.card_image_of_injOn (pairs_embed x hR), pairs_cbox_card]

/-- The number of sites of a ball. -/
private theorem pairs_card_le (x : Site l) (R : ℕ) : (tball x R).card ≤ (2 * R + 1) ^ 2 := by
  rw [pairs_ball_image, ← pairs_cbox_card]
  exact Finset.card_image_le

/-- The number of sites of a ball does not depend on the centre. -/
private theorem pairs_card_eq (x y : Site l) (R : ℕ) : (tball x R).card = (tball y R).card := by
  refine Finset.card_equiv (Equiv.addRight (y - x)) fun z => ?_
  have h : z + (y - x) - y = z - x := by abel
  have h' : y - (z + (y - x)) = x - z := by abel
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have h3 := congrArg Prod.fst h'
  have h4 := congrArg Prod.snd h'
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
  rw [pairs_mem, pairs_mem, Equiv.coe_addRight, torusDist, torusDist, cyclicDist, cyclicDist,
    cyclicDist, cyclicDist, h1, h2, h3, h4]

/-- A ball contains its centre. -/
private theorem pairs_card_pos (x : Site l) (R : ℕ) : 0 < (tball x R).card :=
  Finset.card_pos.2 ⟨x, pairs_mem.2 (by simp [torusDist, cyclicDist])⟩

omit [NeZero l] in
/-- The square of the block norm. -/
private theorem pairs_vecOn {m : Type*} (ψ : m → ℂ) (X : Finset m) :
    vecOn ψ X ^ 2 = ∑ y ∈ X, ‖ψ y‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The fraction of the mass on a ball is not negative. -/
private theorem pairs_frac_nonneg (ρ : ℕ) (ψ : Site l → ℂ) (x : Site l) : 0 ≤ ballFrac ρ ψ x :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- The averages over the balls with centres within `R` of `z` add up to at most the mass within
`R + ρ` of `z`. -/
private theorem pairs_ball_sum (ρ R : ℕ) (ψ : Site l → ℂ) (z : Site l) :
    ∑ x ∈ tball z R, ballFrac ρ ψ x ≤ vecOn ψ (tball z (R + ρ)) ^ 2 := by
  have h0 : (0 : ℝ) < (tball z ρ).card := Nat.cast_pos.2 (pairs_card_pos z ρ)
  rw [pairs_vecOn]
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℝ, f = fun y => if y ∈ tball z (R + ρ) then ‖ψ y‖ ^ 2 else 0 :=
    ⟨_, rfl⟩
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    rw [hf]
    dsimp only
    split_ifs <;> positivity
  have h1 : ∀ x ∈ tball z R, ballFrac ρ ψ x = (∑ y ∈ tball x ρ, f y) / (tball z ρ).card := by
    intro x hx
    rw [ballFrac, pairs_vecOn, pairs_card_eq x z]
    refine congrArg (· / _) (Finset.sum_congr rfl fun y hy => ?_)
    have h2 := pairs_tri y x z
    have h3 := pairs_mem.1 hx
    have h4 := pairs_mem.1 hy
    rw [hf]
    exact (ite_eq_left (pairs_mem.2 (by omega))).symm
  have h2 : ∑ x, ∑ y ∈ tball x ρ, f y = (tball z ρ).card * ∑ y, f y := by
    have h : ∀ x : Site l, ∑ y ∈ tball x ρ, f y = ∑ y, if x ∈ tball y ρ then f y else 0 := by
      intro x
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp [pairs_mem, pairs_symm x y]
    rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, pairs_card_eq y z]
  have h3 : ∑ y, f y = ∑ y ∈ tball z (R + ρ), ‖ψ y‖ ^ 2 := by
    rw [hf, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, div_le_iff₀ h0, ← h3, mul_comm, ← h2]
  exact Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun y _ => hf0 y

end Balls

/-! ### Sums over the states -/

section States

variable {l : ℕ} [NeZero l]

/-- The sum over the states (2.4) [eq:intensity] is monotone in the mark on the states. -/
private theorem pairs_mono {M : ℝ} {J : Set ℝ} {g g' : ℝ → (Site l → ℂ) → ℝ≥0∞} {ω : Site l → ℝ}
    (h : ∀ e ψ, e ∈ J → TorusState M ω e ψ → g e ψ ≤ g' e ψ) :
    torusSum M J g ω ≤ torusSum M J g' ω :=
  tsum_le_tsum fun e => iSup₂_mono fun ψ hψ => h e ψ hψ.1 hψ.2

/-- A constant factor of the mark is a factor of the sum over states, (2.4) [eq:intensity]. -/
private theorem pairs_const_mul (M : ℝ) (J : Set ℝ) (c : ℝ≥0∞) (g : ℝ → (Site l → ℂ) → ℝ≥0∞)
    (ω : Site l → ℝ) : torusSum M J (fun e ψ => c * g e ψ) ω = c * torusSum M J g ω := by
  rw [torusSum, torusSum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun e => by simp only [ENNReal.mul_iSup]

/-- The sum over the states (2.4) [eq:intensity] is subadditive in the mark. -/
private theorem pairs_sum_le {ι : Type*} (S : Finset ι) (M : ℝ) (J : Set ℝ)
    (g : ι → ℝ → (Site l → ℂ) → ℝ≥0∞) (ω : Site l → ℝ) :
    torusSum M J (fun e ψ => ∑ i ∈ S, g i e ψ) ω ≤ ∑ i ∈ S, torusSum M J (g i) ω := by
  simp only [torusSum]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact tsum_le_tsum fun e => iSup₂_le fun ψ h => Finset.sum_le_sum fun i _ =>
    le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M ω e ψ) => g i e ψ) ψ h

/-- A change of sign of the potential does not change a mean. -/
private theorem pairs_sign {sg : ℝ} (hsg : IsEdgeSign sg) (F : (Site l → ℝ) → ℝ≥0∞) :
    ∫⁻ V, F (fun y => sg * V y) ∂noiseLaw l = ∫⁻ V, F V ∂noiseLaw l := by
  have hsgm := noiseLaw_sign (l := l) hsg
  have hinv : Function.Involutive fun (V : Site l → ℝ) x => sg * V x := fun V => by
    funext x
    rcases hsg with rfl | rfl <;> simp
  exact hsgm.lintegral_comp_emb
    (MeasurableEquiv.ofInvolutive _ hinv hsgm.measurable).measurableEmbedding F

end States

/-! ### Two disjoint squares -/

section Squares

variable {l : ℕ} [NeZero l]

/-- The distance of §5.4 [ext:4.4] at `x` depends on the potential on the ball of radius `R` about
`x` only. -/
private theorem pairs_dist_congr (lam s ζ : ℝ) {R : ℕ} {x : Site l} {V V' : Site l → ℝ}
    (h : ∀ y ∈ tball x R, V y = V' y) :
    rareDist lam s ζ R (torusPull x V) = rareDist lam s ζ R (torusPull x V') := by
  have h1 : (fun p : cbox R => torusPull x V p) = fun p : cbox R => torusPull x V' p := by
    funext p
    refine h _ ?_
    rw [pairs_ball_image]
    exact Finset.mem_image_of_mem _ p.property
  unfold rareDist
  rw [h1]

/-- The distance of §5.4 [ext:4.4] is a Borel function of the potential on the torus. -/
private theorem pairs_dist_measurable (lam s ζ : ℝ) (R : ℕ) (x : Site l) :
    Measurable fun V : Site l → ℝ => rareDist lam s ζ R (torusPull x V) := by
  refine Continuous.measurable ?_
  exact (Metric.continuous_infDist_pt _).comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p : cbox R => continuous_apply _))

/-- A translation of the potential by `u` along the normalized constant vector of a set changes the
distance of §5.4 [ext:4.4] by at most `|u|`. -/
private theorem pairs_dist_shift (lam s ζ : ℝ) {R : ℕ} (hR : 2 * R + 1 ≤ l)
    (x : Site l) (D : Finset (Site l)) (V : Site l → ℝ) (u : ℝ) :
    rareDist lam s ζ R (torusPull x V) - |u| ≤ rareDist lam s ζ R
      (torusPull x fun y => V y + if y ∈ D then u / Real.sqrt D.card else 0) := by
  have h1 := rareDist_sub_le lam s ζ R (torusPull x V)
    (torusPull x fun y => V y + if y ∈ D then u / Real.sqrt D.card else 0)
  have h2 : ∑ p ∈ cbox R, (torusPull x V p -
      torusPull x (fun y => V y + if y ∈ D then u / Real.sqrt D.card else 0) p) ^ 2 =
      ∑ y ∈ tball x R, (if y ∈ D then u / Real.sqrt D.card else 0) ^ 2 := by
    rw [pairs_ball_image, Finset.sum_image (pairs_embed x hR)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [torusPull]
    ring
  have h3 : ∑ y ∈ tball x R, (if y ∈ D then u / Real.sqrt D.card else 0) ^ 2 ≤ u ^ 2 := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg _).trans ?_
    simp only [ite_pow, zero_pow two_ne_zero, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg D.card)]
    rcases Nat.eq_zero_or_pos D.card with h | h
    · rw [h, Nat.cast_zero, zero_mul]
      positivity
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h.ne')]
  rw [h2] at h1
  have h4 := (h1.trans (Real.sqrt_le_sqrt h3)).trans_eq (Real.sqrt_sq_eq_abs u)
  linarith [(abs_le.1 h4).2]

/-- Two events that depend on the potential on disjoint sets of sites are independent. -/
private theorem pairs_indep {S T : Finset (Site l)} (hST : Disjoint S T) {E F : Set (Site l → ℝ)}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hES : ∀ V V' : Site l → ℝ, (∀ y ∈ S, V y = V' y) → V ∈ E → V' ∈ E)
    (hFT : ∀ V V' : Site l → ℝ, (∀ y ∈ T, V y = V' y) → V ∈ F → V' ∈ F) :
    noiseLaw l (E ∩ F) = noiseLaw l E * noiseLaw l F := by
  have key : ∀ (S : Finset (Site l)) (E : Set (Site l → ℝ)), MeasurableSet E →
      (∀ V V' : Site l → ℝ, (∀ y ∈ S, V y = V' y) → V ∈ E → V' ∈ E) →
      ∃ E' : Set (S → ℝ), MeasurableSet E' ∧ (fun (V : Site l → ℝ) (y : S) => V y) ⁻¹' E' = E := by
    intro S E hE h
    have hm : Measurable fun (v : S → ℝ) (y : Site l) => if hy : y ∈ S then v ⟨y, hy⟩ else 0 := by
      refine Measurable.of_eval fun y => ?_
      by_cases hy : y ∈ S
      · simpa only [hy, dite_true] using measurable_pi_apply (⟨y, hy⟩ : S)
      · simpa only [hy, dite_false] using measurable_const
    refine ⟨_, hm hE, ?_⟩
    ext V
    simp only [Set.mem_preimage]
    exact ⟨h _ _ fun y hy => by simp [hy], h _ _ fun y hy => by simp [hy]⟩
  obtain ⟨E', hE', rfl⟩ := key S E hE hES
  obtain ⟨F', hF', rfl⟩ := key T F hF hFT
  exact (ProbabilityTheory.iIndepFun.indepFun_finset S T hST
    (ProbabilityTheory.iIndepFun_pi (X := fun (_ : Site l) (a : ℝ) => a)
      (μ := fun _ => ProbabilityTheory.gaussianReal 0 1) fun _ => aemeasurable_id)
    fun i => measurable_pi_apply i).measure_inter_preimage_eq_mul E' F' hE' hF'

/-- Balls about two sites whose distance exceeds the sum of the radii are disjoint. -/
private theorem pairs_disjoint {x y : Site l} {r r' : ℕ} (h : r + r' < torusDist y x) :
    Disjoint (tball x r) (tball y r') := by
  refine Finset.disjoint_left.2 fun z hz hz' => ?_
  have h1 := pairs_mem.1 hz
  have h2 := pairs_mem.1 hz'
  have h3 := pairs_tri y z x
  rw [pairs_symm y z] at h3
  omega

end Squares

/-- The numbers of the scale `L = ⌈1/h⌉`. -/
private theorem pairs_len {lam s : ℝ} (hh : 0 < lam * Real.sqrt s) (hh' : lam * Real.sqrt s ≤ 1) :
    1 ≤ scaleLen lam s ∧ 1 ≤ scaleLen lam s * (lam * Real.sqrt s) ∧
      scaleLen lam s * (lam * Real.sqrt s) ≤ 2 := by
  have h1 : 1 / (lam * Real.sqrt s) ≤ (scaleLen lam s : ℝ) := Nat.le_ceil _
  have h2 : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), (div_le_iff₀ hh).1 h1, ?_⟩
  have h3 := mul_le_mul_of_nonneg_right h2.le hh.le
  rw [add_mul, one_div, inv_mul_cancel₀ hh.ne'] at h3
  linarith

/-- A torus of side at least `(2a + b) / h` has side at least `a L + b`. -/
private theorem pairs_side {lam s : ℝ} (hh : 0 < lam * Real.sqrt s) (hh' : lam * Real.sqrt s ≤ 1)
    {a b l : ℕ} (h : (2 * a + b : ℝ) ≤ l * (lam * Real.sqrt s)) :
    a * scaleLen lam s + b ≤ l := by
  obtain ⟨-, -, h2⟩ := pairs_len hh hh'
  have h1 : (a * scaleLen lam s + b : ℝ) * (lam * Real.sqrt s) ≤ l * (lam * Real.sqrt s) := by
    refine le_trans ?_ h
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) a)
    have h4 := mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) b)
    linarith
  exact_mod_cast le_of_mul_le_mul_right h1 hh

/-- The exponent and the prefactor of the near pairs: with `q = √s` large the prefactor `K q⁵` and
the terms of first order in `q` cost `η q²`. -/
private theorem pairs_rate {r η K c q : ℝ} (hr : 0 < r) (hη : 0 < η) (hη' : η < 1) (hc : 0 ≤ c)
    (hq : 0 ≤ q) (h1 : 4 * c * r / η ≤ q) (h2 : 48 * K / η ^ 3 ≤ q) :
    K * q ^ 5 * Real.exp (-(r * q - c) ^ 2 * (1 - η)) ≤
      Real.exp (-(((1 - η) * r ^ 2 - η) * q ^ 2)) := by
  rw [div_le_iff₀ hη] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : K * q ^ 5 ≤ Real.exp (η * q ^ 2 / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) 3)
    have h4 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hq 5)
    rw [le_div_iff₀ (by positivity)]
    norm_num [Nat.factorial]
    nlinarith
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h4 : 2 * (c * r * q) ≤ η * q ^ 2 / 2 := by nlinarith
  have h5 : (1 - η) * (2 * (c * r * q)) ≤ 2 * (c * r * q) :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hη'.le) (sq_nonneg c)]

/-- (5.2) [pt:marked] for the intersection of the events `𝒜(D, r)` of §5.4 [ext:4.4] at two centres
at distance more than `20BL`: the translation acts on the first square only, and the probability is
the product of the two probabilities. -/
private theorem pairs_one {r η ζ T : ℝ} (hη : 0 < η) (hη' : η < 1) (hζ : 0 < ζ)
    (hζ' : ζ < 1) (hT : 1 ≤ T) {B : ℕ} (hB : 10 ≤ B) {c : ℝ}
    (hc : c = 1 + Real.sqrt (2 * Real.log 2)) : ∃ s₁ C : ℝ, 0 < C ∧
    ∀ sg lam s : ℝ, IsEdgeSign sg → 0 < lam → 1 ≤ s → s₁ ≤ s → c ≤ r * Real.sqrt s →
    lam * Real.sqrt s ≤ 1 → ∀ J : Set ℝ,
    MeasurableSet J → (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * (lam ^ 2 * s)) →
    ∀ (l : ℕ) [NeZero l], 4 * (B * scaleLen lam s) + 2 ≤ l → ∀ x x' : Site l,
      20 * (B * scaleLen lam s) < torusDist x' x →
      ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
          {V | rareAt lam s ζ r (2 * B * scaleLen lam s) x V ∧
              rareAt lam s ζ r (2 * B * scaleLen lam s) x' V}.indicator
            (fun _ => ENNReal.ofReal (vecOn ψ (tball x (B * scaleLen lam s)) ^ 2)) V)
          (fun y => sg * V y) ∂noiseLaw l ≤
        ENNReal.ofReal (C * Real.sqrt s * (scaleLen lam s : ℝ) ^ 2 * (B : ℝ) ^ 3 * T *
          Real.exp (-(r * Real.sqrt s - c) ^ 2 * (1 - η))) * volume J := by
  obtain ⟨C, hC, hmark⟩ := marked_le hη hη'
  obtain ⟨s₁, -, htail⟩ := rareDist_tail hζ hζ' (B := 2 * B)
    (by exact_mod_cast (by omega : 1 ≤ 2 * B))
  refine ⟨s₁, C, hC, ?_⟩
  intro sg lam s hsg hlam hs1 hs2 hcr hh J hJ hE l _ hside x x' hxx
  have hq1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hs1
  have hqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
  have hh0 : 0 < lam * Real.sqrt s := by positivity
  have hlam1 : lam ≤ 1 := (le_mul_of_one_le_right hlam.le hq1).trans hh
  obtain ⟨hL, hL1, hL2⟩ := pairs_len hh0 hh
  set L := scaleLen lam s with hLdef
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hR : 2 * B * L = 2 * (B * L) := by ring
  have hBL : 10 * L ≤ B * L := Nat.mul_le_mul_right L hB
  have hsq := Real.sqrt_nonneg (2 * Real.log 2)
  -- the event and its enlargement
  have hd := pairs_dist_measurable (l := l) lam s ζ (2 * B * L) x
  have hd' := pairs_dist_measurable (l := l) lam s ζ (2 * B * L) x'
  have hA := measurableSet_lt (measurable_const (a := r * Real.sqrt s)) hd
  have hA' := measurableSet_lt (measurable_const (a := r * Real.sqrt s)) hd'
  have hA1 := measurableSet_lt (measurable_const (a := r * Real.sqrt s - 1)) hd
  have hm := hmark sg lam s T hsg hlam hlam1 hs1 hh hT J hJ
    (fun E hEJ => (hE E hEJ).trans_eq (by rw [mul_pow, hqs])) l x (B * L)
    (by omega) (by omega) _ _ (hA.inter hA') (hA1.inter hA')
    fun V hV u hu => by
      refine ⟨lt_of_lt_of_le ?_ (pairs_dist_shift lam s ζ (by omega) x
        (tball x (B * L + 4 * L)) V u), ?_⟩
      · have h2 : r * Real.sqrt s < rareDist lam s ζ (2 * B * L) (torusPull x V) := hV.1
        linarith
      · have h2 : r * Real.sqrt s < rareDist lam s ζ (2 * B * L) (torusPull x' V) := hV.2
        refine h2.trans_eq (pairs_dist_congr lam s ζ fun y hy => ?_)
        have h3 := Finset.disjoint_right.1 (pairs_disjoint (x := x) (y := x')
          (r := B * L + 4 * L) (r' := 2 * B * L) (by omega)) hy
        rw [ite_eq_right h3, add_zero]
  -- the probability
  have hP := (htail lam s hlam hs2 hh (2 * B * L) (by push_cast; exact le_rfl)
    (r * Real.sqrt s - 1) (by linarith)).2 l x (by omega)
  have hP' := (htail lam s hlam hs2 hh (2 * B * L) (by push_cast; exact le_rfl)
    (r * Real.sqrt s) (by linarith)).2 l x' (by omega)
  have hind := pairs_indep (pairs_disjoint (x := x) (y := x') (r := 2 * B * L)
    (r' := 2 * B * L) (by omega)) hA1 hA'
    (fun V V' h hV => lt_of_lt_of_eq hV (pairs_dist_congr lam s ζ h))
    (fun V V' h hV => lt_of_lt_of_eq hV (pairs_dist_congr lam s ζ h))
  have hprob : noiseLaw l ({V | r * Real.sqrt s - 1 < rareDist lam s ζ (2 * B * L)
      (torusPull x V)} ∩ {V | r * Real.sqrt s < rareDist lam s ζ (2 * B * L) (torusPull x' V)}) ^
      (1 - η) ≤ ENNReal.ofReal (Real.exp (-(r * Real.sqrt s - c) ^ 2 * (1 - η))) := by
    rw [hind]
    refine (ENNReal.rpow_le_rpow (mul_le_mul' hP hP') (by linarith)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [max_eq_left (by linarith), max_eq_left (by linarith),
      show r * Real.sqrt s - 1 - Real.sqrt (2 * Real.log 2) = r * Real.sqrt s - c by
        rw [hc]; ring]
    have h1 : r * Real.sqrt s - c ≤ r * Real.sqrt s - Real.sqrt (2 * Real.log 2) := by
      linarith
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ r * Real.sqrt s - c) h1 2
    linarith
  refine (hm.trans (mul_le_mul_right hprob _)).trans ?_
  rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h4 : ((lam * Real.sqrt s) ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow]
    exact one_le_pow₀ hL1
  have h6 : ((B * L : ℕ) : ℝ) / L = B := by
    push_cast
    exact mul_div_cancel_right₀ _ (by positivity)
  rw [h6]
  gcongr

open Classical in
/-- The near pairs of §5.4 [ext:4.4]: centres at distance between `20BL` and `D s L`. Two disjoint
squares are active, so the rate is `(1 - η) r²`, up to `η`. -/
theorem near_pairs_le {r η ζ T : ℝ} (hr : 0 < r) (hη : 0 < η) (hη' : η < 1) (hζ : 0 < ζ)
    (hζ' : ζ < 1) (hT : 1 ≤ T) {B : ℕ} (hB : 10 ≤ B) (D : ℕ) : ∃ s₀ S : ℝ, 1 ≤ s₀ ∧
    ∀ sg lam s : ℝ, IsEdgeSign sg → 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ 1 → ∀ J : Set ℝ,
    MeasurableSet J → (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * (lam ^ 2 * s)) →
    ∀ (l : ℕ) [NeZero l], S ≤ l * (lam * Real.sqrt s) →
      ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => ∑ x : Site l, ∑ x' : Site l,
          if rareAt lam s ζ r (2 * B * scaleLen lam s) x V ∧
              rareAt lam s ζ r (2 * B * scaleLen lam s) x' V ∧
              20 * B * scaleLen lam s < torusDist x' x ∧
              (torusDist x' x : ℝ) ≤ D * s * scaleLen lam s then
            ENNReal.ofReal (ballFrac (B * scaleLen lam s) ψ x *
              ballFrac (B * scaleLen lam s) ψ x') else 0) (fun y => sg * V y) ∂noiseLaw l ≤
        ENNReal.ofReal ((l : ℝ) ^ 2 * Real.exp (-(((1 - η) * r ^ 2 - η) * s))) * volume J := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + Real.sqrt (2 * Real.log 2) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by
    rw [hc]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  obtain ⟨s₁, C, hC, hone⟩ := pairs_one hη hη' hζ hζ' hT hB hc
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * T * (2 * D + 1) ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  have p1 : 0 ≤ 4 * c * r / η := by positivity
  have p2 : 0 ≤ 48 * K / η ^ 3 := by positivity
  have p3 : 0 ≤ c / r := by positivity
  refine ⟨max (max 1 s₁) ((4 * c * r / η + 48 * K / η ^ 3 + c / r) ^ 2), 8 * B + 2,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro sg lam s hsg hlam hs hh J hJ hE l _ hl
  have hs1 : 1 ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hs2 : s₁ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hq : 4 * c * r / η + 48 * K / η ^ 3 + c / r ≤ Real.sqrt s :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hs)
  have hq1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hs1
  have hqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
  have hh0 : 0 < lam * Real.sqrt s := by positivity
  have hM : 0 < invDisorder lam := by
    unfold invDisorder
    positivity
  obtain ⟨hL, -, -⟩ := pairs_len hh0 hh
  have hside : 4 * B * scaleLen lam s + 2 ≤ l := pairs_side hh0 hh (by push_cast; linarith)
  have hcr : c ≤ r * Real.sqrt s := by
    have h1 : c / r ≤ Real.sqrt s := by linarith
    rw [div_le_iff₀ hr] at h1
    linarith
  have hone' := hone sg lam s hsg hlam hs1 hs2 hcr hh J hJ hE l (by rw [← mul_assoc]; exact hside)
  set L := scaleLen lam s with hLdef
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hside' : 4 * (B * L) + 2 ≤ l := by rw [← mul_assoc]; exact hside
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (-(r * Real.sqrt s - c) ^ 2 * (1 - η)) := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ Real.exp_pos _
  rw [← he] at hone'
  -- the averages on the ball about the second centre are at most `1 / |ball|`
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (2 * (B * L) + 1) ^ 2 := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn]
    positivity
  have hcard : ∀ x : Site l, ((tball x (B * L)).card : ℝ) = n := fun x => by
    rw [pairs_card x (by omega), hn]
    push_cast
    ring
  -- the pairs in the range
  obtain ⟨P, hP⟩ : ∃ P : Finset (Site l × Site l), P = Finset.univ.filter fun p =>
      20 * B * L < torusDist p.2 p.1 ∧ (torusDist p.2 p.1 : ℝ) ≤ D * s * L := ⟨_, rfl⟩
  have hPcard : (P.card : ℝ) ≤ (l : ℝ) ^ 2 * ((2 * D + 1) * s * L) ^ 2 := by
    have h1 : P ⊆ Finset.univ.biUnion fun x : Site l =>
        (tball x ⌊D * s * L⌋₊).image fun x' => (x, x') := by
      intro p hp
      rw [hP] at hp
      refine Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _, Finset.mem_image.2 ⟨p.2, ?_, rfl⟩⟩
      exact pairs_mem.2 (Nat.le_floor (Finset.mem_filter.1 hp).2.2)
    have h2 : P.card ≤ l ^ 2 * (2 * ⌊D * s * L⌋₊ + 1) ^ 2 := by
      refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_sum fun x _ =>
        Finset.card_image_le.trans (pairs_card_le x _)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, sq l]
    have h3 : (⌊D * s * L⌋₊ : ℝ) ≤ D * s * L := Nat.floor_le (by positivity)
    have h4 : (P.card : ℝ) ≤ (l : ℝ) ^ 2 * (2 * ⌊D * s * L⌋₊ + 1) ^ 2 := by exact_mod_cast h2
    refine h4.trans ?_
    have h5 : 1 ≤ s * L := one_le_mul_of_one_le_of_one_le hs1 hL0
    gcongr
    linarith
  -- the sum over the pairs
  have hpt : ∀ V : Site l → ℝ, torusSum (invDisorder lam) J (fun _ ψ =>
      ∑ x : Site l, ∑ x' : Site l, if rareAt lam s ζ r (2 * B * L) x V ∧
          rareAt lam s ζ r (2 * B * L) x' V ∧ 20 * B * L < torusDist x' x ∧
          (torusDist x' x : ℝ) ≤ D * s * L then
        ENNReal.ofReal (ballFrac (B * L) ψ x * ballFrac (B * L) ψ x') else 0)
      (fun y => sg * V y) ≤ ∑ p ∈ P, ENNReal.ofReal (n ^ 2)⁻¹ *
        torusSum (invDisorder lam) J (fun _ ψ => {V | rareAt lam s ζ r (2 * B * L) p.1 V ∧
          rareAt lam s ζ r (2 * B * L) p.2 V}.indicator
            (fun _ => ENNReal.ofReal (vecOn ψ (tball p.1 (B * L)) ^ 2)) V)
          (fun y => sg * V y) := by
    intro V
    simp only [← pairs_const_mul]
    refine le_trans (pairs_mono fun e ψ _ hψ => ?_) (pairs_sum_le P _ _ _ _)
    rw [← Fintype.sum_prod_type', hP, Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : rareAt lam s ζ r (2 * B * L) p.1 V ∧ rareAt lam s ζ r (2 * B * L) p.2 V ∧
        20 * B * L < torusDist p.2 p.1 ∧ (torusDist p.2 p.1 : ℝ) ≤ D * s * L
    · rw [ite_eq_left h, ite_eq_left h.2.2, Set.indicator_of_mem
        (show V ∈ {V | rareAt lam s ζ r (2 * B * L) p.1 V ∧
          rareAt lam s ζ r (2 * B * L) p.2 V} from ⟨h.1, h.2.1⟩),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ballFrac, ballFrac, hcard, hcard]
      have h1 : vecOn ψ (tball p.2 (B * L)) ^ 2 ≤ 1 := by
        rw [pairs_vecOn, ← hψ.2]
        exact Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg _
      calc vecOn ψ (tball p.1 (B * L)) ^ 2 / n * (vecOn ψ (tball p.2 (B * L)) ^ 2 / n)
          = (n ^ 2)⁻¹ * vecOn ψ (tball p.1 (B * L)) ^ 2 * vecOn ψ (tball p.2 (B * L)) ^ 2 := by
            field_simp
        _ ≤ (n ^ 2)⁻¹ * vecOn ψ (tball p.1 (B * L)) ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
    · rw [ite_eq_right h]
      exact bot_le
  refine (lintegral_mono hpt).trans ?_
  -- measurability of one term
  have hsgm := noiseLaw_sign (l := l) hsg
  have hsq : ∀ e : ℝ, sg * (sg * e) = e := fun e => by rcases hsg with rfl | rfl <;> simp
  have hmeas : ∀ p : Site l × Site l, AEMeasurable (fun V => torusSum (invDisorder lam) J
      (fun _ ψ => {V | rareAt lam s ζ r (2 * B * L) p.1 V ∧
        rareAt lam s ζ r (2 * B * L) p.2 V}.indicator
          (fun _ => ENNReal.ofReal (vecOn ψ (tball p.1 (B * L)) ^ 2)) V)
      (fun y => sg * V y)) (noiseLaw l) := by
    intro p
    have hb : Measurable fun ψ : Site l → ℂ =>
        ENNReal.ofReal (vecOn ψ (tball p.1 (B * L)) ^ 2) := by
      unfold vecOn
      fun_prop
    have hA : MeasurableSet {V : Site l → ℝ | rareAt lam s ζ r (2 * B * L) p.1 V ∧
        rareAt lam s ζ r (2 * B * L) p.2 V} :=
      (measurableSet_lt measurable_const (pairs_dist_measurable lam s ζ (2 * B * L) p.1)).inter
        (measurableSet_lt measurable_const (pairs_dist_measurable lam s ζ (2 * B * L) p.2))
    have h3 := torusSum_mark_aemeasurable hM hJ
      (m := fun _ W ψ => if (fun y => sg * W y) ∈ {V : Site l → ℝ |
          rareAt lam s ζ r (2 * B * L) p.1 V ∧ rareAt lam s ζ r (2 * B * L) p.2 V} then
        ENNReal.ofReal (vecOn ψ (tball p.1 (B * L)) ^ 2) else 0)
      (Measurable.ite ((hsgm.measurable.comp measurable_snd.fst) hA)
        (hb.comp measurable_snd.snd) measurable_const)
      fun e W ψ c hc => by simp [vecOn, hc]
    refine (h3.comp_quasiMeasurePreserving hsgm.quasiMeasurePreserving).congr
      (ae_of_all _ fun V => ?_)
    simp only [Function.comp_def, hsq, Set.indicator]
  rw [lintegral_finsetSum' _ fun p _ => (hmeas p).const_mul _]
  have hterm : ∀ p ∈ P, ∫⁻ V, ENNReal.ofReal (n ^ 2)⁻¹ *
      torusSum (invDisorder lam) J (fun _ ψ => {V | rareAt lam s ζ r (2 * B * L) p.1 V ∧
        rareAt lam s ζ r (2 * B * L) p.2 V}.indicator
          (fun _ => ENNReal.ofReal (vecOn ψ (tball p.1 (B * L)) ^ 2)) V)
        (fun y => sg * V y) ∂noiseLaw l ≤ ENNReal.ofReal ((n ^ 2)⁻¹ *
          (C * Real.sqrt s * (L : ℝ) ^ 2 * (B : ℝ) ^ 3 * T * e)) * volume J := by
    intro p hp
    rw [hP] at hp
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity),
      mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _)]
    refine mul_le_mul_right (hone' p.1 p.2 ?_) _
    rw [← mul_assoc]
    exact (Finset.mem_filter.1 hp).2.1
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h3 := pairs_rate (K := K) hr hη hη' (by linarith : 0 ≤ c) (Real.sqrt_nonneg s)
    (by linarith) (by linarith)
  rw [hqs, ← he] at h3
  have h5 : (n ^ 2)⁻¹ ≤ ((B : ℝ) ^ 3 * L ^ 4)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [hn, ← pow_mul]
    calc (B : ℝ) ^ 3 * L ^ 4 ≤ (B : ℝ) ^ 4 * L ^ 4 := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB0 (by norm_num)) (by positivity)
      _ = ((B : ℝ) * L) ^ 4 := by ring
      _ ≤ (2 * ((B : ℝ) * L) + 1) ^ (2 * 2) := by
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          nlinarith [mul_pos (by linarith : (0 : ℝ) < B) (by linarith : (0 : ℝ) < L)]
  calc (P.card : ℝ) * ((n ^ 2)⁻¹ * (C * Real.sqrt s * (L : ℝ) ^ 2 * (B : ℝ) ^ 3 * T * e))
      ≤ (l : ℝ) ^ 2 * ((2 * D + 1) * s * L) ^ 2 * (((B : ℝ) ^ 3 * L ^ 4)⁻¹ *
          (C * Real.sqrt s * (L : ℝ) ^ 2 * (B : ℝ) ^ 3 * T * e)) := by gcongr
    _ = (l : ℝ) ^ 2 * (K * (Real.sqrt s * s ^ 2) * e) := by
        rw [hK]
        field_simp
    _ = (l : ℝ) ^ 2 * (K * Real.sqrt s ^ 5 * e) := by
        rw [show Real.sqrt s ^ 5 = Real.sqrt s * (Real.sqrt s ^ 2) ^ 2 by ring, hqs]
    _ ≤ _ := by gcongr

/-! ### The far pairs -/

section Far

variable {l : ℕ} [NeZero l]

/-- An exponential sum over the residues. -/
private theorem pairs_exp_val {a : ℝ} (ha : 0 < a) :
    ∑ u : ZMod l, Real.exp (-(a * u.val)) ≤ 1 + 1 / a := by
  have h0 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 := hasSum_geometric_of_lt_one (Real.exp_pos _).le h0
  have h2 : ∀ u : ZMod l, Real.exp (-(a * u.val)) = Real.exp (-a) ^ u.val := fun u => by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h3 : ∑ u : ZMod l, Real.exp (-(a * u.val)) ≤ (1 - Real.exp (-a))⁻¹ := by
    rw [Finset.sum_congr rfl fun u _ => h2 u,
      ← Finset.sum_image (f := fun n : ℕ => Real.exp (-a) ^ n) (g := fun u : ZMod l => u.val)
        fun u _ v _ h => ZMod.val_injective l h, ← h1.tsum_eq]
    exact h1.summable.sum_le_tsum _ fun n _ => pow_nonneg (Real.exp_pos _).le n
  refine h3.trans ?_
  have h4 : Real.exp (-a) ≤ (1 + a)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp a])
  have h5 : a / (1 + a) ≤ 1 - Real.exp (-a) := by
    have : a / (1 + a) = 1 - (1 + a)⁻¹ := by
      field_simp
      ring
    linarith
  refine (inv_anti₀ (by positivity) h5).trans_eq ?_
  field_simp
  ring

/-- An exponential sum over a cycle. -/
private theorem pairs_exp_cyclic {a : ℝ} (ha : 0 < a) (x : ZMod l) :
    ∑ u : ZMod l, Real.exp (-(a * cyclicDist u x)) ≤ 2 * (1 + 1 / a) := by
  have h1 : ∀ u : ZMod l, Real.exp (-(a * cyclicDist u x)) ≤
      Real.exp (-(a * (u - x).val)) + Real.exp (-(a * (x - u).val)) := by
    intro u
    rcases min_choice (u - x).val (x - u).val with h | h
    · rw [cyclicDist, h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [cyclicDist, h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun u _ => h1 u).trans ?_
  have h2 := (Equiv.subRight x).sum_comp fun u : ZMod l => Real.exp (-(a * u.val))
  have h3 := (Equiv.subLeft x).sum_comp fun u : ZMod l => Real.exp (-(a * u.val))
  simp only [Equiv.subRight_apply, Equiv.subLeft_apply] at h2 h3
  rw [Finset.sum_add_distrib, h2, h3]
  linarith [pairs_exp_val (l := l) ha]

/-- An exponential sum over the torus. -/
private theorem pairs_exp_sum {b : ℝ} (hb : 0 < b) (x : Site l) :
    ∑ x' : Site l, Real.exp (-(b * torusDist x' x)) ≤ (2 * (1 + 2 / b)) ^ 2 := by
  have h1 : ∀ x' : Site l, Real.exp (-(b * torusDist x' x)) ≤
      Real.exp (-(b / 2 * cyclicDist x'.1 x.1)) * Real.exp (-(b / 2 * cyclicDist x'.2 x.2)) := by
    intro x'
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : (cyclicDist x'.1 x.1 : ℝ) ≤ torusDist x' x := Nat.cast_le.2 (le_max_left _ _)
    have h3 : (cyclicDist x'.2 x.2 : ℝ) ≤ torusDist x' x := Nat.cast_le.2 (le_max_right _ _)
    nlinarith
  refine (Finset.sum_le_sum fun x' _ => h1 x').trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h4 : 1 + 1 / (b / 2) = 1 + 2 / b := by rw [one_div_div]
  have h5 := pairs_exp_cyclic (half_pos hb) x.1
  have h6 := pairs_exp_cyclic (half_pos hb) x.2
  rw [h4] at h5 h6
  rw [sq]
  exact mul_le_mul h5 h6 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)

/-- The centres of the balls of radius `10L` that cover a ball of radius `BL` about `x`. -/
private theorem pairs_cover (x : Site l) (B L : ℕ) (hL : 1 ≤ L) :
    ∃ a : Plane → Site l, (∀ p ∈ cbox B, torusDist (a p) x ≤ B * L) ∧
      ∀ y ∈ tball x (B * L), ∃ p ∈ cbox B, torusDist y (a p) ≤ 10 * L := by
  refine ⟨fun p => (x.1 + ((p.1 * L : ℤ) : ZMod l), x.2 + ((p.2 * L : ℤ) : ZMod l)),
    fun p hp => ?_, fun y hy => ?_⟩
  · have h := pairs_cbox.1 hp
    refine max_le ((pairs_step _ _).trans ?_) ((pairs_step _ _).trans ?_)
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right L h.1
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right L h.2
  · rw [pairs_ball_image, Finset.mem_image] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    have h := pairs_cbox.1 hk
    have key : ∀ (u : ZMod l) (k : ℤ), k.natAbs ≤ B * L → (k.tdiv L).natAbs ≤ B ∧
        cyclicDist (u + (k : ZMod l)) (u + ((k.tdiv L * L : ℤ) : ZMod l)) ≤ 10 * L := by
      intro u k hk
      constructor
      · rw [Int.natAbs_tdiv, Int.natAbs_natCast]
        exact Nat.div_le_of_le_mul (by rwa [mul_comm])
      · have h1 : u + (k : ZMod l) =
            u + ((k.tdiv L * L : ℤ) : ZMod l) + ((k.tmod L : ℤ) : ZMod l) := by
          rw [add_assoc, ← Int.cast_add, mul_comm, Int.mul_tdiv_add_tmod]
        rw [h1]
        refine (pairs_step _ _).trans ?_
        rw [Int.natAbs_tmod, Int.natAbs_natCast]
        exact (Nat.mod_lt _ hL).le.trans (by omega)
    exact ⟨(k.1.tdiv L, k.2.tdiv L), pairs_cbox.2 ⟨(key x.1 _ h.1).1, (key x.2 _ h.2).1⟩,
      max_le (key x.1 _ h.1).2 (key x.2 _ h.2).2⟩

/-- The square of the norm on a ball of the torus. -/
private theorem pairs_block (ψ : Site l → ℂ) (a : Site l) (R : ℕ) :
    torusBlock ψ a R ^ 2 = ∑ y, if torusDist y a ≤ R then ‖ψ y‖ ^ 2 else 0 :=
  Real.sq_sqrt (Finset.sum_nonneg fun y _ => by split_ifs <;> positivity)

/-- The mass of a unit vector on a ball of radius `BL` is at most the sum of the norms on the balls
of the cover. -/
private theorem pairs_mass_cover {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {x : Site l}
    {B L : ℕ} {a : Plane → Site l}
    (ha : ∀ y ∈ tball x (B * L), ∃ p ∈ cbox B, torusDist y (a p) ≤ 10 * L) :
    vecOn ψ (tball x (B * L)) ^ 2 ≤ ∑ p ∈ cbox B, torusBlock ψ (a p) (10 * L) := by
  have h1 : ∀ p ∈ cbox B, torusBlock ψ (a p) (10 * L) ^ 2 ≤ torusBlock ψ (a p) (10 * L) := by
    intro p _
    have h0 : 0 ≤ torusBlock ψ (a p) (10 * L) := Real.sqrt_nonneg _
    have h2 : torusBlock ψ (a p) (10 * L) ^ 2 ≤ 1 := by
      rw [pairs_block, ← hψ]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs
      · exact le_rfl
      · positivity
    nlinarith [(sq_le_one_iff₀ h0).1 h2]
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [pairs_vecOn, Finset.sum_congr rfl fun p _ => pairs_block ψ (a p) (10 * L), Finset.sum_comm]
  have h3 : ∀ y p, 0 ≤ if torusDist y (a p) ≤ 10 * L then ‖ψ y‖ ^ 2 else 0 := fun y p => by
    split_ifs <;> positivity
  refine (Finset.sum_le_sum fun y hy => ?_).trans (Finset.sum_le_univ_sum_of_nonneg
    (s := tball x (B * L)) fun y => Finset.sum_nonneg fun p _ => h3 y p)
  obtain ⟨p, hp, h⟩ := ha y hy
  refine le_trans ?_ (Finset.single_le_sum (fun p _ => h3 y p) hp)
  rw [ite_eq_left h]

end Far

open Classical in
/-- The far pairs of §5.4 [ext:4.4], from (4.2) [fmm:corr]: the rate `c D` grows with the distance
`D s L`, and `c` does not depend on `B`. No power of `h` is lost. -/
theorem far_pairs_le {τ₁ : ℝ} (hτ₁ : 0 < τ₁) : ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, 1 ≤ B →
    ∃ s₀ S C : ℝ, 1 ≤ s₀ ∧ 0 < C ∧ ∀ sg lam s : ℝ, IsEdgeSign sg → 0 < lam → s₀ ≤ s →
    lam * Real.sqrt s ≤ 1 → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, τ₁ * (lam ^ 2 * s) ≤ sg * E - shiftedEdge lam) → ∀ (l : ℕ) [NeZero l],
    S ≤ l * (lam * Real.sqrt s) → ∀ D : ℕ,
      ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => ∑ x : Site l, ∑ x' : Site l,
          if D * s * scaleLen lam s < torusDist x' x then
            ENNReal.ofReal (ballFrac (B * scaleLen lam s) ψ x *
              ballFrac (B * scaleLen lam s) ψ x') else 0) V ∂noiseLaw l ≤
        ENNReal.ofReal ((l : ℝ) ^ 2 * (C * (1 + s) ^ C * Real.exp (-(c * D * s)))) *
          volume J := by
  obtain ⟨s₀, c, C, hs₀, hc, hC, hcorr⟩ := corr_torus hτ₁
  refine ⟨c / 2, half_pos hc, fun B hB => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 64 * (1 + 4 / c) ^ 2 * Real.exp (2 * B * c) := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  refine ⟨s₀, 1000 + 4 * B + 2, max C (C * K), hs₀, lt_max_of_lt_left hC, ?_⟩
  intro sg lam s hsg hlam hs hh J hJ hE l _ hl D
  have hs1 : 1 ≤ s := hs₀.trans hs
  have hh0 : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 (by linarith))
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hM : 0 < invDisorder lam := by
    unfold invDisorder
    positivity
  obtain ⟨hL, -, -⟩ := pairs_len hh0 hh
  have hside1 : 500 * scaleLen lam s + 0 ≤ l := pairs_side hh0 hh (by push_cast; linarith)
  have hside2 : 2 * B * scaleLen lam s + 2 ≤ l := pairs_side hh0 hh (by push_cast; linarith)
  have hcorr' := hcorr lam s hlam hs hh sg hsg J hJ hE l hside1
  set L := scaleLen lam s with hLdef
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [mul_assoc] at hside2
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (2 * (B * L) + 1) ^ 2 := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn]
    positivity
  have hcard : ∀ x : Site l, ((tball x (B * L)).card : ℝ) = n := fun x => by
    rw [pairs_card x (by omega), hn]
    push_cast
    ring
  choose a ha1 ha2 using fun x : Site l => pairs_cover x B L hL
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = c / (2 * L) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (n ^ 2)⁻¹ * (C * (1 + s) ^ C * (L : ℝ) ^ 2 *
      (Real.exp (2 * B * c) * Real.exp (-(c / 2 * D * s)))) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    positivity
  -- the pairs in the range, with two balls of the covers
  obtain ⟨P, hP⟩ : ∃ P : Finset (Site l × Site l), P = Finset.univ.filter fun p =>
      D * s * L < torusDist p.2 p.1 := ⟨_, rfl⟩
  have hpt : ∀ V : Site l → ℝ, torusSum (invDisorder lam) J (fun _ ψ =>
      ∑ x : Site l, ∑ x' : Site l, if D * s * L < torusDist x' x then
        ENNReal.ofReal (ballFrac (B * L) ψ x * ballFrac (B * L) ψ x') else 0) V ≤
      ∑ i ∈ P ×ˢ (cbox B ×ˢ cbox B), ENNReal.ofReal (n ^ 2)⁻¹ *
        torusSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal
          (torusBlock ψ (a i.1.1 i.2.1) (10 * L) * torusBlock ψ (a i.1.2 i.2.2) (10 * L))) V := by
    intro V
    simp only [← pairs_const_mul]
    refine le_trans (pairs_mono fun e ψ _ hψ => ?_) (pairs_sum_le _ _ _ _ _)
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, ← hP, Finset.sum_product]
    refine Finset.sum_le_sum fun p _ => ?_
    have h0 : ∀ z, 0 ≤ torusBlock ψ z (10 * L) := fun z => Real.sqrt_nonneg _
    simp only [← ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg n))]
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (by positivity)
      (mul_nonneg (h0 _) (h0 _)), ← Finset.mul_sum, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ballFrac, ballFrac, hcard, hcard]
    calc vecOn ψ (tball p.1 (B * L)) ^ 2 / n * (vecOn ψ (tball p.2 (B * L)) ^ 2 / n)
        = (n ^ 2)⁻¹ * (vecOn ψ (tball p.1 (B * L)) ^ 2 * vecOn ψ (tball p.2 (B * L)) ^ 2) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (pairs_mass_cover hψ.2 (ha2 p.1))
          (pairs_mass_cover hψ.2 (ha2 p.2)) (sq_nonneg _)
          (Finset.sum_nonneg fun q _ => h0 _)) (by positivity)
  refine (lintegral_mono hpt).trans ?_
  have hmeas : ∀ z z' : Site l, AEMeasurable (torusSum (invDisorder lam) J (fun _ ψ =>
      ENNReal.ofReal (torusBlock ψ z (10 * L) * torusBlock ψ z' (10 * L)))) (noiseLaw l) := by
    intro z z'
    refine aemeasurable_torusSum hM hJ ?_ fun e ψ u hu => by simp [torusBlock, hu]
    have hb : ∀ z : Site l, Measurable fun ψ : Site l → ℂ => torusBlock ψ z (10 * L) := by
      intro z
      unfold torusBlock
      refine Real.continuous_sqrt.measurable.comp (Finset.measurable_fun_sum _ fun y _ => ?_)
      split_ifs <;> fun_prop
    exact (((hb z).mul (hb z')).ennreal_ofReal).comp measurable_snd
  rw [lintegral_finsetSum' _ fun i _ => (hmeas _ _).const_mul _]
  have hterm : ∀ i ∈ P ×ˢ (cbox B ×ˢ cbox B), ∫⁻ V, ENNReal.ofReal (n ^ 2)⁻¹ *
      torusSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal
        (torusBlock ψ (a i.1.1 i.2.1) (10 * L) * torusBlock ψ (a i.1.2 i.2.2) (10 * L))) V
        ∂noiseLaw l ≤
      ENNReal.ofReal (A * Real.exp (-(b * torusDist i.1.2 i.1.1))) * volume J := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_product.1 hi
    obtain ⟨hi3, hi4⟩ := Finset.mem_product.1 hi2
    rw [hP] at hi1
    have hd := (Finset.mem_filter.1 hi1).2
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hcorr' _ _) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [hA, mul_assoc ((n ^ 2)⁻¹), mul_assoc (C * (1 + s) ^ C * (L : ℝ) ^ 2), ← Real.exp_add,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (by positivity)) (by positivity)
    -- the distance of the centres of the covers
    have h1 : torusDist i.1.2 i.1.1 ≤ torusDist (a i.1.1 i.2.1) (a i.1.2 i.2.2) + 2 * (B * L) := by
      have e1 := ha1 i.1.1 _ hi3
      have e2 := ha1 i.1.2 _ hi4
      have e3 := pairs_tri i.1.2 (a i.1.2 i.2.2) i.1.1
      have e4 := pairs_tri (a i.1.2 i.2.2) (a i.1.1 i.2.1) i.1.1
      rw [pairs_symm] at e2
      rw [pairs_symm (a i.1.2 i.2.2) (a i.1.1 i.2.1)] at e4
      omega
    have h2 : (torusDist i.1.2 i.1.1 : ℝ) ≤
        torusDist (a i.1.1 i.2.1) (a i.1.2 i.2.2) + 2 * (B * L) := by exact_mod_cast h1
    rw [div_le_iff₀ (by linarith), hb]
    have h3 : (2 * B * c + -(c / 2 * D * s) + -(c / (2 * L) * (torusDist i.1.2 i.1.1 : ℝ))) * L =
        c * (2 * (B * L)) - c / 2 * (D * s * L) - c / 2 * torusDist i.1.2 i.1.1 := by
      field_simp
      ring
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_left hd.le hc.le]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hsum : ∑ p ∈ P, Real.exp (-(b * torusDist p.2 p.1)) ≤
      (l : ℝ) ^ 2 * (2 * (L * (1 + 4 / c))) ^ 2 := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun p => (Real.exp_pos _).le).trans ?_
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun x _ => pairs_exp_sum hb0 x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul, ← sq (l : ℝ)]
    have h1 : 1 + 2 / b ≤ L * (1 + 4 / c) := by
      have h2 : 2 / b = L * (4 / c) := by
        rw [hb]
        field_simp
        ring
      rw [h2]
      linarith
    gcongr
  rw [Finset.sum_product]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.card_product, pairs_cbox_card]
  have hcov : (2 * B + 1 : ℝ) ^ 4 * (L : ℝ) ^ 4 ≤ 16 * n ^ 2 := by
    have h1 : (2 * B + 1 : ℝ) * L ≤ 2 * (2 * (B * L) + 1) := by nlinarith
    calc (2 * B + 1 : ℝ) ^ 4 * (L : ℝ) ^ 4 = ((2 * B + 1 : ℝ) * L) ^ 4 := by ring
      _ ≤ (2 * (2 * ((B : ℝ) * L) + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = _ := by
        rw [hn]
        ring
  obtain ⟨E, hE'⟩ : ∃ E : ℝ, E = Real.exp (-(c / 2 * D * s)) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE' ▸ Real.exp_pos _
  have hpow : (1 + s) ^ C ≤ (1 + s) ^ max C (C * K) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  rw [← hE'] at hA ⊢
  calc (((2 * B + 1) ^ 2 * (2 * B + 1) ^ 2 : ℕ) : ℝ) *
        (A * ∑ p ∈ P, Real.exp (-(b * torusDist p.2 p.1)))
      ≤ (((2 * B + 1) ^ 2 * (2 * B + 1) ^ 2 : ℕ) : ℝ) *
        (A * ((l : ℝ) ^ 2 * (2 * (L * (1 + 4 / c))) ^ 2)) := by gcongr
    _ = ((2 * B + 1 : ℝ) ^ 4 * (L : ℝ) ^ 4 * (n ^ 2)⁻¹) * ((l : ℝ) ^ 2 * (4 * C *
          (1 + 4 / c) ^ 2 * Real.exp (2 * B * c) * (1 + s) ^ C * E)) := by
        rw [hA]
        push_cast
        ring
    _ ≤ 16 * ((l : ℝ) ^ 2 * (4 * C *
          (1 + 4 / c) ^ 2 * Real.exp (2 * B * c) * (1 + s) ^ C * E)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    _ = (l : ℝ) ^ 2 * (C * K * (1 + s) ^ C * E) := by
        rw [hK]
        ring
    _ ≤ _ := by
        have := le_max_right C (C * K)
        gcongr

/-- The choice of the centre in §5.4 [ext:4.4]: if the inactive balls and the far pairs of active
balls have small sums, one ball of radius `21ρ` has mass at least `1 - 3β`. -/
theorem packet_of_pairs {l : ℕ} [NeZero l] {ρ : ℕ} {ψ : Site l → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 10) {N : Finset (Site l)}
    (h1 : ∑ x ∈ Nᶜ, ballFrac ρ ψ x ≤ β)
    (h2 : ∑ x ∈ N, ∑ x' ∈ N, (if 20 * ρ < torusDist x' x then
      ballFrac ρ ψ x * ballFrac ρ ψ x' else 0) ≤ β) :
    ∃ z, 1 - 3 * β ≤ vecOn ψ (tball z (21 * ρ)) ^ 2 := by
  by_contra! hc
  have h3 := Finset.sum_add_sum_compl N (ballFrac ρ ψ)
  rw [ballFrac_sum, hψ] at h3
  have h4 : ∀ z ∈ N, ballFrac ρ ψ z * (2 * β) ≤ ∑ x' ∈ N, (if 20 * ρ < torusDist x' z then
      ballFrac ρ ψ z * ballFrac ρ ψ x' else 0) := by
    intro z _
    have h5 : ∑ x' ∈ N with ¬20 * ρ < torusDist x' z, ballFrac ρ ψ x' ≤
        vecOn ψ (tball z (21 * ρ)) ^ 2 := by
      have h6 := pairs_ball_sum ρ (20 * ρ) ψ z
      rw [show 20 * ρ + ρ = 21 * ρ by ring] at h6
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
        fun x _ _ => pairs_frac_nonneg ρ ψ x) h6
      exact pairs_mem.2 (not_lt.1 (Finset.mem_filter.1 hx).2)
    have h7 := Finset.sum_filter_add_sum_filter_not N (fun x' => 20 * ρ < torusDist x' z)
      (ballFrac ρ ψ)
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith [hc z]) (pairs_frac_nonneg ρ ψ z)
  have h8 := (Finset.sum_le_sum h4).trans h2
  rw [← Finset.sum_mul] at h8
  nlinarith

/-! ### The single packet -/

/-- The sum over the states (2.4) [eq:intensity] of the sum of two marks. -/
private theorem pairs_add_le {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ)
    (g g' : ℝ → (Site l → ℂ) → ℝ≥0∞) (ω : Site l → ℝ) :
    torusSum M J (fun e ψ => g e ψ + g' e ψ) ω ≤ torusSum M J g ω + torusSum M J g' ω := by
  simp only [torusSum]
  rw [← tsum_add]
  exact tsum_le_tsum fun e => iSup₂_le fun ψ h => add_le_add
    (le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M ω e ψ) => g e ψ) ψ h)
    (le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M ω e ψ) => g' e ψ) ψ h)

/-- A power of `1 + s` against an exponential. -/
private theorem pairs_power (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → C * (1 + s) ^ C * Real.exp (-s) ≤ a := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C 1 one_pos).const_mul
    (C * Real.exp 1)
  rw [mul_zero] at h1
  obtain ⟨s₀, h2⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds ha))
  refine ⟨s₀, fun s hs => ?_⟩
  have h3 := h2 (1 + s) (by linarith)
  have h4 : Real.exp (-s) = Real.exp 1 * Real.exp (-1 * (1 + s)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h4]
  linarith

open Classical in
/-- The single packet of §5.4 [ext:4.4]. The exceptional rate `c` depends neither on the mass `β`
nor on the scale `B`, which may be arbitrarily large. -/
theorem single_packet {h₀ τ₀ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 < β → β ≤ 1 / 10 → ∃ B₀ : ℕ, 10 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
    ∃ δ s₀ S : ℝ, 0 < δ ∧ ∀ (sg lam s : ℝ) (J : Set ℝ) (l : ℕ) [NeZero l],
      WindowAt h₀ τ₀ δ s₀ S sg lam s J l →
        ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
            if ∃ z, 1 - 3 * β ≤ vecOn ψ (tball z (21 * (B * scaleLen lam s))) ^ 2 then 0 else 1) V
            ∂noiseLaw l ≤
          ENNReal.ofReal ((l : ℝ) ^ 2 * Real.exp (-((meshRate h₀ τ₀ + c) * s))) * volume J := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = meshRate h₀ τ₀ := ⟨_, rfl⟩
  have hI0 : 0 < I := by
    rw [hI]
    linarith [(meshRate_bounds hh₀ hτ₀).1]
  rw [← hI]
  -- the level `r` and the loss `η`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (7 * I / 4) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = 7 * I / 4 := by
    rw [hr]
    exact Real.sq_sqrt (by linarith)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 14) (I / 8) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by norm_num) (by linarith)
  have hη1 : η ≤ 1 / 14 := hη.trans_le (min_le_left _ _)
  have hη2 : η ≤ I / 8 := hη.trans_le (min_le_right _ _)
  have hrate : 3 * I / 2 ≤ (1 - η) * r ^ 2 - η := by
    rw [hr2]
    nlinarith [mul_le_mul_of_nonneg_right hη1 hI0.le]
  obtain ⟨ζ, g, δ, hζ, hζ', hg, hδ, hgap⟩ :=
    packet_gap hh₀ hh₀' hτ₀ hr0.le (by rw [hr2, ← hI]; linarith)
  obtain ⟨cf, hcf, hfar⟩ := far_pairs_le (half_pos hτ₀)
  obtain ⟨D, hD⟩ := exists_nat_ge ((I + 2) / cf)
  rw [div_le_iff₀ hcf] at hD
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (I / 4) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min one_pos (by linarith)
  have hc1 : c ≤ 1 := hc.trans_le (min_le_left _ _)
  have hc2 : c ≤ I / 4 := hc.trans_le (min_le_right _ _)
  refine ⟨c, hc0, fun β hβ hβ' => ?_⟩
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge (max 10 (8 / (g * β)))
  have hB10 : (10 : ℝ) ≤ B₀ := (le_max_left _ _).trans hB₀
  refine ⟨B₀, by exact_mod_cast hB10, fun B hB => ?_⟩
  have hB1 : 10 ≤ B := le_trans (by exact_mod_cast hB10) hB
  have hBr : (B₀ : ℝ) ≤ B := by exact_mod_cast hB
  have hBg : 8 ≤ β * (g * B ^ 2) := by
    have h1 := ((le_max_right _ _).trans hB₀).trans hBr
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith [mul_pos hg hβ]
  obtain ⟨s₁, S₁, -, hnear⟩ := near_pairs_le (T := max 1 (2 * τ₀)) hr0 hη0 (by linarith) hζ
    (by linarith) (le_max_left _ _) hB1 D
  obtain ⟨s₂, S₂, C, -, hC, hfar⟩ := hfar B (by omega)
  obtain ⟨s₃, hs₃⟩ := pairs_power C (half_pos hβ)
  refine ⟨min δ (τ₀ / 2), max (max s₁ s₂) (max s₃ (4 * Real.log (2 / β) / I)),
    max (max S₁ S₂) (8 * B + 2), lt_min hδ (half_pos hτ₀), ?_⟩
  intro sg lam s J l _ hw
  have hs1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hw.s_ge
  have hs2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hw.s_ge
  have hs3 := ((le_max_left _ _).trans (le_max_right _ _)).trans hw.s_ge
  have hs4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hw.s_ge
  have hS1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hw.side
  have hS2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hw.side
  have hS3 := (le_max_right _ _).trans hw.side
  have hs : 0 < s := one_pos.trans_le hw.one_le
  have hh : 0 < lam * Real.sqrt s := mul_pos hw.lam_pos (Real.sqrt_pos.2 hs)
  have hh2 : (lam * Real.sqrt s) ^ 2 = lam ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hs.le]
  have hw0 : 0 < lam ^ 2 * s := hh2 ▸ pow_pos hh 2
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hw.lam_pos 2)
  have hside : 4 * B * scaleLen lam s + 2 ≤ l := pairs_side hh hw.h_le (by push_cast; linarith)
  obtain ⟨hL, hL1, -⟩ := pairs_len hh hw.h_le
  have hE1 : ∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ max 1 (2 * τ₀) * (lam ^ 2 * s) := by
    intro E hE
    have h1 := abs_le.1 (hw.energy E hE)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (2 * τ₀)) hw0.le
    have h3 := mul_le_mul_of_nonneg_right (min_le_right δ (τ₀ / 2)) hw0.le
    have h4 := mul_pos hτ₀ hw0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hE2 : ∀ E ∈ J, τ₀ / 2 * (lam ^ 2 * s) ≤ sg * E - shiftedEdge lam := by
    intro E hE
    have h1 := abs_le.1 (hw.energy E hE)
    have h3 := mul_le_mul_of_nonneg_right (min_le_right δ (τ₀ / 2)) hw0.le
    linarith
  have hnear' := hnear sg lam s hw.sign hw.lam_pos hs1 hw.h_le J hw.meas hE1 l hS1
  have hfar' := hfar sg lam s hw.sign hw.lam_pos hs2 hw.h_le J hw.meas hE2 l hS2 D
  set L := scaleLen lam s with hLdef
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [mul_assoc] at hside
  -- the two marks
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞, m₁ = fun V ψ =>
      ∑ x : Site l, ∑ x' : Site l, if rareAt lam s ζ r (2 * B * L) x V ∧
          rareAt lam s ζ r (2 * B * L) x' V ∧ 20 * B * L < torusDist x' x ∧
          (torusDist x' x : ℝ) ≤ D * s * L then
        ENNReal.ofReal (ballFrac (B * L) ψ x * ballFrac (B * L) ψ x') else 0 := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : (Site l → ℂ) → ℝ≥0∞, m₂ = fun ψ =>
      ∑ x : Site l, ∑ x' : Site l, if D * s * L < torusDist x' x then
        ENNReal.ofReal (ballFrac (B * L) ψ x * ballFrac (B * L) ψ x') else 0 := ⟨_, rfl⟩
  have hnear2 : ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => m₁ V ψ) (fun y => sg * V y)
      ∂noiseLaw l ≤
        ENNReal.ofReal ((l : ℝ) ^ 2 * Real.exp (-(((1 - η) * r ^ 2 - η) * s))) * volume J := by
    rw [hm₁]
    exact hnear'
  have hfar2 : ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => m₂ ψ) V ∂noiseLaw l ≤
      ENNReal.ofReal ((l : ℝ) ^ 2 * (C * (1 + s) ^ C * Real.exp (-(cf * D * s)))) * volume J := by
    rw [hm₂]
    exact hfar'
  -- a state without a packet has a large pair sum
  have hstate : ∀ (V : Site l → ℝ) (e : ℝ) (ψ : Site l → ℂ), e ∈ J →
      TorusState (invDisorder lam) (fun y => sg * V y) e ψ →
      (if ∃ z, 1 - 3 * β ≤ vecOn ψ (tball z (21 * (B * L))) ^ 2 then (0 : ℝ≥0∞) else 1) ≤
        ENNReal.ofReal β⁻¹ * (m₁ V ψ + m₂ ψ) := by
    intro V e ψ he hψ
    by_cases hz : ∃ z, 1 - 3 * β ≤ vecOn ψ (tball z (21 * (B * L))) ^ 2
    · rw [ite_eq_left hz]
      exact bot_le
    rw [ite_eq_right hz]
    obtain ⟨N, hN⟩ : ∃ N : Finset (Site l),
        N = Finset.univ.filter fun x => rareAt lam s ζ r (2 * B * L) x V := ⟨_, rfl⟩
    have hNm : ∀ x, x ∈ N ↔ rareAt lam s ζ r (2 * B * L) x V := fun x => by simp [hN]
    -- the inactive balls
    have h1 : ∑ x ∈ Nᶜ, ballFrac (B * L) ψ x ≤ β := by
      have h2 : ∑ x ∈ Nᶜ, ballFrac (B * L) ψ x ≤
          8 * ((lam * Real.sqrt s) ^ 2)⁻¹ / (g * (B * L : ℕ) ^ 2) := by
        refine inactive_mass_le hw.sign hw.lam_pos (by positivity) hg
          (Nat.mul_pos (by omega) hL) hside hψ fun x hx => ?_
        have h2 := not_lt.1 (mt (hNm x).2 (Finset.mem_compl.1 hx))
        have h3 : shiftedEdge lam + (lam * Real.sqrt s) ^ 2 *
            ((sg * e - shiftedEdge lam) / (lam * Real.sqrt s) ^ 2) = sg * e := by
          rw [mul_div_cancel₀ _ (pow_pos hh 2).ne', add_sub_cancel]
        rw [← h3, ← Nat.mul_assoc]
        refine hasGap_of_local hw.sign hw.lam_pos hh
          (by rw [Nat.mul_assoc, ← Nat.mul_assoc 2 2]; exact hside)
          (hgap lam s ζ _ hw.lam_pos hw.one_le hw.h_le hζ le_rfl
            (hw.h_near.trans (min_le_left _ _)) ?_ _ _ h2)
        rw [div_sub' (pow_pos hh 2).ne', abs_div, abs_of_pos (pow_pos hh 2),
          div_le_iff₀ (pow_pos hh 2), hh2]
        refine ((le_of_eq ?_).trans (hw.energy e he)).trans
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hw0.le)
        ring_nf
      refine h2.trans ?_
      have h5 : 1 ≤ (L * (lam * Real.sqrt s)) ^ 2 := one_le_pow₀ hL1
      rw [div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_le_iff₀ (pow_pos hh 2)]
      push_cast
      calc (8 : ℝ) ≤ β * (g * B ^ 2) * 1 := by rw [mul_one]; exact hBg
        _ ≤ β * (g * B ^ 2) * (L * (lam * Real.sqrt s)) ^ 2 := by gcongr
        _ = _ := by ring
    -- the pairs of active balls
    have h2 := lt_of_not_ge fun h => hz (packet_of_pairs hψ.2 hβ hβ' h1 h)
    have h0 : ∀ x x' : Site l, 0 ≤ if 20 * (B * L) < torusDist x' x then
        ballFrac (B * L) ψ x * ballFrac (B * L) ψ x' else 0 := fun x x' => by
      split_ifs
      · exact mul_nonneg (pairs_frac_nonneg _ _ _) (pairs_frac_nonneg _ _ _)
      · exact le_rfl
    have h3 : ENNReal.ofReal β ≤ m₁ V ψ + m₂ ψ := by
      refine (ENNReal.ofReal_le_ofReal h2.le).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun x' _ => h0 x x', hm₁, hm₂]
      simp only [← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum fun x hx => ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ N))
      rw [ENNReal.ofReal_sum_of_nonneg fun x' _ => h0 x x']
      refine (Finset.sum_le_sum fun x' hx' => ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ N))
      by_cases hd : 20 * (B * L) < torusDist x' x
      · rw [ite_eq_left hd]
        rcases le_or_gt (torusDist x' x : ℝ) (D * s * L) with hd' | hd'
        · rw [ite_eq_left ⟨(hNm x).1 hx, (hNm x').1 hx', by rw [mul_assoc]; exact hd, hd'⟩]
          exact le_self_add
        · rw [ite_eq_left hd']
          exact le_add_self
      · rw [ite_eq_right hd, ENNReal.ofReal_zero]
        exact bot_le
    calc (1 : ℝ≥0∞) = ENNReal.ofReal β⁻¹ * ENNReal.ofReal β := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hβ.le), inv_mul_cancel₀ hβ.ne', ENNReal.ofReal_one]
      _ ≤ _ := mul_le_mul_right h3 _
  -- the mean
  have hsgm := noiseLaw_sign (l := l) hw.sign
  have hmeas : AEMeasurable (fun V => torusSum (invDisorder lam) J (fun _ ψ => m₂ ψ)
      (fun y => sg * V y)) (noiseLaw l) := by
    have hb : Measurable m₂ := by
      rw [hm₂]
      refine Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun x' _ => ?_
      refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
      unfold ballFrac vecOn
      fun_prop
    exact (aemeasurable_torusSum hM hw.meas (hb.comp measurable_snd) fun e ψ u hu => by
      simp [hm₂, ballFrac, vecOn, hu]).comp_quasiMeasurePreserving hsgm.quasiMeasurePreserving
  rw [← pairs_sign hw.sign]
  calc ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
          if ∃ z, 1 - 3 * β ≤ vecOn ψ (tball z (21 * (B * L))) ^ 2 then 0 else 1)
          (fun y => sg * V y) ∂noiseLaw l
      ≤ ∫⁻ V, ENNReal.ofReal β⁻¹ *
          (torusSum (invDisorder lam) J (fun _ ψ => m₁ V ψ) (fun y => sg * V y) +
            torusSum (invDisorder lam) J (fun _ ψ => m₂ ψ) (fun y => sg * V y)) ∂noiseLaw l := by
        refine lintegral_mono fun V => ?_
        refine (pairs_mono (hstate V)).trans ?_
        rw [pairs_const_mul]
        exact mul_le_mul_right (pairs_add_le _ _ _ _ _) _
    _ = ENNReal.ofReal β⁻¹ *
          (∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => m₁ V ψ) (fun y => sg * V y) ∂noiseLaw l +
            ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => m₂ ψ) V ∂noiseLaw l) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ hmeas,
          pairs_sign hw.sign]
    _ ≤ _ := mul_le_mul_right (add_le_add hnear2 hfar2) _
    _ ≤ _ := by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [← mul_add, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [inv_mul_le_iff₀ hβ]
        -- the rate of the near pairs
        have e1 : Real.exp (-(((1 - η) * r ^ 2 - η) * s)) ≤
            β / 2 * Real.exp (-((I + c) * s)) := by
          have h1 : 2 / β ≤ Real.exp (I * s / 4) := by
            rw [← Real.log_le_iff_le_exp (by positivity)]
            rw [div_le_iff₀ hI0] at hs4
            linarith
          have h2 : 1 ≤ β / 2 * Real.exp (I * s / 4) := by
            rw [div_le_iff₀ hβ] at h1
            linarith
          calc Real.exp (-(((1 - η) * r ^ 2 - η) * s))
              ≤ β / 2 * Real.exp (I * s / 4) * Real.exp (-(3 * I / 2 * s)) :=
                (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hrate hs.le))).trans
                  (le_mul_of_one_le_left (Real.exp_pos _).le h2)
            _ = β / 2 * Real.exp (I * s / 4 + -(3 * I / 2 * s)) := by rw [Real.exp_add, mul_assoc]
            _ ≤ _ := by
                gcongr
                nlinarith [mul_le_mul_of_nonneg_right hc2 hs.le]
        -- the rate of the far pairs
        have e2 : C * (1 + s) ^ C * Real.exp (-(cf * D * s)) ≤
            β / 2 * Real.exp (-((I + c) * s)) := by
          calc C * (1 + s) ^ C * Real.exp (-(cf * D * s))
              ≤ C * (1 + s) ^ C * (Real.exp (-s) * Real.exp (-((I + c) * s))) := by
                rw [← Real.exp_add]
                gcongr
                nlinarith [mul_le_mul_of_nonneg_right hD hs.le,
                  mul_le_mul_of_nonneg_right hc1 hs.le]
            _ = C * (1 + s) ^ C * Real.exp (-s) * Real.exp (-((I + c) * s)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hs₃ s hs3) (Real.exp_pos _).le
        linarith

end AndersonEdge
