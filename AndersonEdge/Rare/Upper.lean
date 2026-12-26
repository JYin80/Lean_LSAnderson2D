module

public import AndersonEdge.Rare.Gap
public import AndersonEdge.Window.Marked

/-!
# The upper bound of the density

(5.7) [pt:upper] on tori, the mean mass on a ball in the event `𝒜(D, r)` with the exact power of the
probability, and the mass of a state on the inactive balls. The averages are over all balls of one
radius in the place of a tiling.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The mass of a state on the ball of radius `ρ` about `x` over the number of sites of the ball, in
the place of the masses `a_i` of the tiles in §5.4 [ext:4.4]. -/
def ballFrac {l : ℕ} [NeZero l] (ρ : ℕ) (ψ : Site l → ℂ) (x : Site l) : ℝ :=
  vecOn ψ (tball x ρ) ^ 2 / (tball x ρ).card

/-- The event that the ball of radius `R` about `x` is active, §5.4 [ext:4.4]: the distance of the
potential to the fields with a gauge at the precision `ζ` exceeds `r √s`. -/
def rareAt {l : ℕ} (lam s ζ r : ℝ) (R : ℕ) (x : Site l) (V : Site l → ℝ) : Prop :=
  r * Real.sqrt s < rareDist lam s ζ R (torusPull x V)

/-! ### Balls of the torus -/

section Balls

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least representative of the difference. -/
private theorem upper_cyclic (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem upper_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem upper_tri (x y z : Site l) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [upper_cyclic]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- Membership in a ball. -/
private theorem upper_mem {x z : Site l} {r : ℕ} : z ∈ tball x r ↔ torusDist z x ≤ r := by
  simp [tball]

/-- Membership in the square of radius `R` of the plane. -/
private theorem upper_cbox {R : ℕ} {p : Plane} :
    p ∈ cbox R ↔ p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico]
  push_cast
  omega

/-- The square of radius `R` of the plane covers the ball of radius `R` of the torus. -/
private theorem upper_ball_image (x : Site l) (R : ℕ) :
    tball x R = (cbox R).image fun p => (x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l)) := by
  have hle : ∀ (a : ZMod l) (k : ℤ), cyclicDist (a + (k : ZMod l)) a ≤ k.natAbs := fun a k => by
    rw [upper_cyclic, add_sub_cancel_left]
    exact ZMod.natAbs_min_of_le_div_two l _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  ext z
  rw [upper_mem, Finset.mem_image]
  constructor
  · intro h
    refine ⟨((z.1 - x.1).valMinAbs, (z.2 - x.2).valMinAbs), ?_, ?_⟩
    · rw [upper_cbox, ← upper_cyclic, ← upper_cyclic]
      exact max_le_iff.1 h
    · simp
  · rintro ⟨p, hp, rfl⟩
    have hp' := upper_cbox.1 hp
    exact max_le ((hle _ _).trans hp'.1) ((hle _ _).trans hp'.2)

omit [NeZero l] in
/-- The sites of a square of side at most `l` are distinct on the torus. -/
private theorem upper_embed (x : Site l) {R : ℕ} (hR : 2 * R + 1 ≤ l) :
    Set.InjOn (fun p : Plane => ((x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l)) : Site l))
      (cbox R : Set Plane) := by
  have key : ∀ a b : ℤ, a.natAbs ≤ R → b.natAbs ≤ R → (a : ZMod l) = b → a = b := by
    intro a b ha hb h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).1 h
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  intro p hp q hq h
  have hp' := upper_cbox.1 (Finset.mem_coe.1 hp)
  have hq' := upper_cbox.1 (Finset.mem_coe.1 hq)
  simp only [Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (key _ _ hp'.1 hq'.1 h.1) (key _ _ hp'.2 hq'.2 h.2)

/-- The number of sites of an embedded ball. -/
private theorem upper_card (x : Site l) {R : ℕ} (hR : 2 * R + 1 ≤ l) :
    (tball x R).card = (2 * R + 1) ^ 2 := by
  rw [upper_ball_image, Finset.card_image_of_injOn (upper_embed x hR), cbox, square,
    Finset.card_product, Int.card_Ico, sq]
  congr 1 <;> simp only <;> omega

/-- The number of sites of a ball does not depend on the centre. -/
private theorem upper_card_eq (x y : Site l) (R : ℕ) : (tball x R).card = (tball y R).card := by
  refine Finset.card_equiv (Equiv.addRight (y - x)) fun z => ?_
  have h : z + (y - x) - y = z - x := by abel
  have h' : y - (z + (y - x)) = x - z := by abel
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have h3 := congrArg Prod.fst h'
  have h4 := congrArg Prod.snd h'
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
  rw [upper_mem, upper_mem, Equiv.coe_addRight, torusDist, torusDist, cyclicDist, cyclicDist,
    cyclicDist, cyclicDist, h1, h2, h3, h4]

/-- A ball contains its centre. -/
private theorem upper_card_pos (x : Site l) (R : ℕ) : 0 < (tball x R).card :=
  Finset.card_pos.2 ⟨x, upper_mem.2 (by simp [torusDist, cyclicDist])⟩

/-- The sum over the centres of the masses on the balls of one radius. -/
private theorem upper_ball_sum (R : ℕ) (f : Site l → ℝ) (x₀ : Site l) :
    ∑ x, ∑ y ∈ tball x R, f y = (tball x₀ R).card * ∑ y, f y := by
  have h : ∀ x : Site l, ∑ y ∈ tball x R, f y = ∑ y, if x ∈ tball y R then f y else 0 := by
    intro x
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp [upper_mem, upper_symm x y]
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, upper_card_eq y x₀]

omit [NeZero l] in
/-- The square of the block norm. -/
private theorem upper_vecOn (ψ : Site l → ℂ) (X : Finset (Site l)) :
    vecOn ψ X ^ 2 = ∑ y ∈ X, ‖ψ y‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The fraction of the mass on a ball is not negative. -/
private theorem upper_frac_nonneg (ρ : ℕ) (ψ : Site l → ℂ) (x : Site l) : 0 ≤ ballFrac ρ ψ x :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

end Balls

/-- The averages over balls of one radius add up to the mass, in the place of the sum over the tiles
of §5.4 [ext:4.4]. -/
theorem ballFrac_sum {l : ℕ} [NeZero l] (ρ : ℕ) (ψ : Site l → ℂ) :
    ∑ x, ballFrac ρ ψ x = ∑ x, ‖ψ x‖ ^ 2 := by
  have h0 : ((tball (0 : Site l) ρ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (upper_card_pos 0 ρ).ne'
  have h : ∀ x, ballFrac ρ ψ x = (∑ y ∈ tball x ρ, ‖ψ y‖ ^ 2) / (tball (0 : Site l) ρ).card :=
    fun x => by rw [ballFrac, upper_vecOn, upper_card_eq x 0]
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.sum_div, upper_ball_sum ρ _ 0,
    mul_div_cancel_left₀ _ h0]

/-! ### The mass on the inactive balls -/

open ComplexOrder in
/-- A lower bound of the eigenvalues bounds the form from below. -/
private theorem upper_form_ge {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) {g : ℝ} (h : ∀ i, g ≤ hA.eigenvalues i) (v : m → ℂ) :
    g * ∑ x, ‖v x‖ ^ 2 ≤ (∑ x, star (v x) * A.mulVec v x).re := by
  have hU : (hA.eigenvectorUnitary : Matrix m m ℂ) *
      (hA.eigenvectorUnitary : Matrix m m ℂ).conjTranspose = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hs : A - (g : ℂ) • (1 : Matrix m m ℂ) = (hA.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun i => ((hA.eigenvalues i - g : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix m m ℂ).conjTranspose := by
    have h1 : Matrix.diagonal (fun i => ((hA.eigenvalues i - g : ℝ) : ℂ)) =
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) - (g : ℂ) • (1 : Matrix m m ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    have h2 := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h2
    rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
    exact congrArg (· - (g : ℂ) • (1 : Matrix m m ℂ)) h2
  have hp : (A - (g : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
    rw [hs]
    refine (Matrix.PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same _
    exact Complex.zero_le_real.2 (sub_nonneg.2 (h i))
  have h3 : 0 ≤ (star v ⬝ᵥ (A - (g : ℂ) • (1 : Matrix m m ℂ)).mulVec v).re :=
    (Complex.le_def.1 (hp.dotProduct_mulVec_nonneg v)).1
  have h4 : star v ⬝ᵥ (A - (g : ℂ) • (1 : Matrix m m ℂ)).mulVec v =
      (∑ x, star (v x) * A.mulVec v x) - ((g * ∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    congr 1
    rw [dotProduct, smul_eq_mul]
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    exact Complex.conj_mul' (v x)
  rw [h4, Complex.sub_re, Complex.ofReal_re] at h3
  linarith

section Cut

variable {l : ℕ} [NeZero l]

/-- The gap on `D` for a vector supported in `D`. -/
private theorem upper_gap_form {sg lam κ E g : ℝ} {D : Finset (Site l)} {V : Site l → ℝ}
    (hg : HasGap sg lam κ E g D V) {u : Site l → ℂ} (hu : ∀ x ∉ D, u x = 0) :
    g * ∑ x, ‖u x‖ ^ 2 ≤ (∑ x, star (u x) * (torusK sg lam κ E V).mulVec u x).re := by
  have hs : ∀ {R : Type} [AddCommMonoid R] (F : Site l → R), (∀ x ∉ D, F x = 0) →
      ∑ x, F x = ∑ x : D, F x := fun F hF => by
    rw [Finset.sum_coe_sort D F]
    exact (Finset.sum_subset (Finset.subset_univ D) fun x _ hx => hF x hx).symm
  have h := upper_form_ge _ hg fun x : D => u x
  rw [hs (fun x => ‖u x‖ ^ 2) fun x hx => by simp [hu x hx],
    hs (fun x => star (u x) * (torusK sg lam κ E V).mulVec u x) fun x hx => by simp [hu x hx]]
  refine h.trans_eq (congrArg Complex.re (Finset.sum_congr rfl fun x _ => congrArg _ ?_))
  exact (hs (fun y => torusK sg lam κ E V x y * u y) fun y hy => by simp [hu y hy]).symm

/-- A site has four steps, counted with multiplicity. -/
private theorem upper_hop_row (x : Site l) : ∑ y, ‖hopping l x y‖ ≤ 4 := by
  have h (a : Site l) : ∑ y, ‖(if y = a then (1 : ℂ) else 0)‖ = 1 := by simp [apply_ite]
  refine (Finset.sum_le_sum (g := fun y => ‖(if y = x + (1, 0) then (1 : ℂ) else 0)‖ +
    ‖(if y = x - (1, 0) then (1 : ℂ) else 0)‖ + ‖(if y = x + (0, 1) then (1 : ℂ) else 0)‖ +
    ‖(if y = x - (0, 1) then (1 : ℂ) else 0)‖) fun y _ => ?_).trans ?_
  · exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  · simp only [Finset.sum_add_distrib, h]
    norm_num

/-- A step of the hopping has length at most one. -/
private theorem upper_hop_step {x y : Site l} (h : hopping l x y ≠ 0) : torusDist x y ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have h2 : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp [hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])
  rcases h2 with rfl | rfl | rfl | rfl <;> simp [torusDist, cyclicDist, h1]

/-- The matrix `K` at the energy of a state vanishes on the state. -/
private theorem upper_state {sg lam κ e : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    {V : Site l → ℝ} {ψ : Site l → ℂ}
    (hψ : TorusState (invDisorder lam) (fun x => sg * V x) e ψ) :
    (torusK sg lam κ (sg * e) V).mulVec ψ = 0 := by
  rw [torusK_eq_pencil hsg hlam, Matrix.smul_mulVec, pencil, Matrix.sub_mulVec, hψ.1,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_self, smul_zero]

/-- The mass on a ball with a gap on the ball of twice the radius, by (4.5) [fmm:ims] with a cutoff
of slope `1/ρ`. -/
private theorem upper_ball_mass {sg lam κ e g : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (hκ : 0 < κ) (hg : 0 < g) {ρ : ℕ} (hρ : 1 ≤ ρ) {V : Site l → ℝ} {ψ : Site l → ℂ}
    (hψ : TorusState (invDisorder lam) (fun x => sg * V x) e ψ) {x : Site l}
    (hx : HasGap sg lam κ (sg * e) g (tball x (2 * ρ)) V) :
    g * ∑ y ∈ tball x ρ, ‖ψ y‖ ^ 2 ≤ 2 * κ / ρ ^ 2 * ∑ y ∈ tball x (2 * ρ), ‖ψ y‖ ^ 2 := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ, w = fun z => max 0 (min 1 (2 - (torusDist z x : ℝ) / ρ)) :=
    ⟨_, rfl⟩
  have hw1 : ∀ z ∈ tball x ρ, w z = 1 := fun z hz => by
    have h1 : (torusDist z x : ℝ) / ρ ≤ 1 :=
      (div_le_one hρ0).2 (by exact_mod_cast upper_mem.1 hz)
    rw [hw]
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hw0 : ∀ z, 2 * ρ ≤ torusDist z x → w z = 0 := fun z hz => by
    have h1 : 2 ≤ (torusDist z x : ℝ) / ρ := by
      rw [le_div_iff₀ hρ0]
      exact_mod_cast hz
    rw [hw]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hlip : ∀ a b : Site l, torusDist a b ≤ 1 → |w a - w b| ≤ 1 / ρ := by
    intro a b hab
    have h1 : torusDist a x ≤ 1 + torusDist b x := (upper_tri a b x).trans (by omega)
    have h2 : torusDist b x ≤ 1 + torusDist a x :=
      (upper_tri b a x).trans (by rw [upper_symm b a]; omega)
    have h3 : (torusDist a x : ℝ) ≤ 1 + torusDist b x := by exact_mod_cast h1
    have h4 : (torusDist b x : ℝ) ≤ 1 + torusDist a x := by exact_mod_cast h2
    rw [hw]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [show 2 - (torusDist a x : ℝ) / ρ - (2 - (torusDist b x : ℝ) / ρ) =
      ((torusDist b x : ℝ) - torusDist a x) / ρ by ring, abs_div, abs_of_pos hρ0]
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hK := torusK_isHermitian sg lam κ (sg * e) V
  have hoff : ∀ a b, a ≠ b → ‖torusK sg lam κ (sg * e) V a b‖ = κ * ‖hopping l a b‖ := by
    intro a b hab
    have h1 : torusK sg lam κ (sg * e) V a b = -((κ : ℂ) * sg * hopping l a b) := by
      simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab, smul_eq_mul]
      ring
    have h2 : ‖(sg : ℂ)‖ = 1 := by rcases hsg with rfl | rfl <;> simp
    rw [h1, norm_neg, norm_mul, norm_mul, h2, Complex.norm_real, Real.norm_of_nonneg hκ.le,
      mul_one]
  -- the edges on which the cutoff varies lie in the larger ball
  have hedge : ∀ a b, (w a - w b) ^ 2 * ‖torusK sg lam κ (sg * e) V a b‖ ≤
      if a ∈ tball x (2 * ρ) then κ / ρ ^ 2 * ‖hopping l a b‖ else 0 := by
    intro a b
    have h0 : 0 ≤ if a ∈ tball x (2 * ρ) then κ / ρ ^ 2 * ‖hopping l a b‖ else 0 := by
      split_ifs <;> positivity
    by_cases hab : a = b
    · simpa [hab] using h0
    rw [hoff a b hab]
    by_cases hh : hopping l a b = 0
    · simp [hh]
    have hd := upper_hop_step hh
    by_cases ha : a ∈ tball x (2 * ρ)
    · rw [ite_eq_left ha]
      have h1 : (w a - w b) ^ 2 ≤ (1 / ρ) ^ 2 := sq_le_sq' (abs_le.1 (hlip a b hd)).1
        (abs_le.1 (hlip a b hd)).2
      calc (w a - w b) ^ 2 * (κ * ‖hopping l a b‖) ≤ (1 / ρ) ^ 2 * (κ * ‖hopping l a b‖) := by
            gcongr
        _ = _ := by ring
    · have h1 : ¬torusDist a x ≤ 2 * ρ := fun h => ha (upper_mem.2 h)
      have h2 := upper_tri a b x
      rw [hw0 a (by omega), hw0 b (by omega), sub_self, zero_pow two_ne_zero, zero_mul]
      exact h0
  set B := tball x (2 * ρ) with hB
  set P := ∑ y ∈ B, ‖ψ y‖ ^ 2 with hP
  have hrow : ∑ a, ∑ b, (if a ∈ B then κ / ρ ^ 2 * ‖hopping l a b‖ else 0) * ‖ψ a‖ ^ 2 ≤
      4 * κ / ρ ^ 2 * P := by
    rw [hP, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ B) fun a _ ha => by simp [ha]]
    refine Finset.sum_le_sum fun a ha => ?_
    simp only [ha, ite_true]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h1 := upper_hop_row a
    calc κ / ρ ^ 2 * (∑ b, ‖hopping l a b‖) * ‖ψ a‖ ^ 2 ≤ κ / ρ ^ 2 * 4 * ‖ψ a‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hterm : ∀ a b, -((w a - w b) ^ 2 *
      (torusK sg lam κ (sg * e) V a b * star (ψ a) * ψ b).re) ≤
      ((if a ∈ B then κ / ρ ^ 2 * ‖hopping l a b‖ else 0) * ‖ψ a‖ ^ 2 +
        (if b ∈ B then κ / ρ ^ 2 * ‖hopping l b a‖ else 0) * ‖ψ b‖ ^ 2) / 2 := by
    intro a b
    have h1 : -(torusK sg lam κ (sg * e) V a b * star (ψ a) * ψ b).re ≤
        ‖torusK sg lam κ (sg * e) V a b‖ * ((‖ψ a‖ ^ 2 + ‖ψ b‖ ^ 2) / 2) := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, norm_star, mul_assoc]
      gcongr
      linarith [two_mul_le_add_sq ‖ψ a‖ ‖ψ b‖]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (w a - w b))
    have h3 := mul_le_mul_of_nonneg_right (hedge a b) (sq_nonneg ‖ψ a‖)
    have h4 := hedge b a
    rw [← hK.apply b a, norm_star, ← neg_sub (w a) (w b), neg_sq] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖ψ b‖)
    linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm a b
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun a b => (if b ∈ B then κ / (ρ : ℝ) ^ 2 * ‖hopping l b a‖ else 0) *
    ‖ψ b‖ ^ 2)] at hsum
  have hloc := localization_identity hK w ψ
  rw [upper_state hsg hlam hψ] at hloc
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_re, zero_sub] at hloc
  have hgap := upper_gap_form hx (u := fun y => (w y : ℂ) * ψ y) fun y hy => by
    have h1 : ¬torusDist y x ≤ 2 * ρ := fun h => hy (upper_mem.2 h)
    rw [hw0 y (by omega), Complex.ofReal_zero, zero_mul]
  rw [hloc] at hgap
  have hin : ∑ y ∈ tball x ρ, ‖ψ y‖ ^ 2 ≤ ∑ y, ‖(w y : ℂ) * ψ y‖ ^ 2 := by
    refine (Finset.sum_congr rfl fun y hy => ?_).trans_le
      (Finset.sum_le_univ_sum_of_nonneg (s := tball x ρ) fun y => sq_nonneg ‖(w y : ℂ) * ψ y‖)
    rw [hw1 y hy, Complex.ofReal_one, one_mul]
  have h6 := mul_le_mul_of_nonneg_left hin hg.le
  have h7 : 2 * κ / ρ ^ 2 * P = (4 * κ / ρ ^ 2 * P) / 2 := by ring
  linarith

end Cut

/-- The mass on the inactive balls of §5.4 [ext:4.4]: a state has little mass on the balls around
which the operator has a gap `g` on the scale `2ρ`. -/
theorem inactive_mass_le {sg lam κ e g : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (hκ : 0 < κ)
    (hg : 0 < g) {l : ℕ} [NeZero l] {ρ : ℕ} (hρ : 1 ≤ ρ) (hl : 4 * ρ + 2 ≤ l) {V : Site l → ℝ}
    {ψ : Site l → ℂ} (hψ : TorusState (invDisorder lam) (fun x => sg * V x) e ψ)
    {N : Finset (Site l)} (hN : ∀ x ∈ N, HasGap sg lam κ (sg * e) g (tball x (2 * ρ)) V) :
    ∑ x ∈ N, ballFrac ρ ψ x ≤ 8 * κ / (g * ρ ^ 2) := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hn : ∀ x : Site l, ((tball x ρ).card : ℝ) = (2 * ρ + 1) ^ 2 := fun x => by
    rw [upper_card x (by omega)]
    push_cast
    ring
  have h1 : ∀ x ∈ N, ballFrac ρ ψ x ≤
      2 * κ / (g * ρ ^ 2 * (2 * ρ + 1) ^ 2) * ∑ y ∈ tball x (2 * ρ), ‖ψ y‖ ^ 2 := by
    intro x hx
    have h2 := upper_ball_mass hsg hlam hκ hg hρ hψ (hN x hx)
    rw [ballFrac, upper_vecOn, hn, div_le_iff₀ (by positivity), ← mul_le_mul_iff_right₀ hg]
    refine h2.trans_eq ?_
    field_simp
  have h3 : ∑ x : Site l, ∑ y ∈ tball x (2 * ρ), ‖ψ y‖ ^ 2 = (4 * ρ + 1) ^ 2 := by
    rw [upper_ball_sum (2 * ρ) _ 0, hψ.2, upper_card 0 (by omega)]
    push_cast
    ring
  calc ∑ x ∈ N, ballFrac ρ ψ x
      ≤ ∑ x ∈ N, 2 * κ / (g * ρ ^ 2 * (2 * ρ + 1) ^ 2) * ∑ y ∈ tball x (2 * ρ), ‖ψ y‖ ^ 2 :=
        Finset.sum_le_sum h1
    _ ≤ ∑ x, 2 * κ / (g * ρ ^ 2 * (2 * ρ + 1) ^ 2) * ∑ y ∈ tball x (2 * ρ), ‖ψ y‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
    _ = 2 * κ / (g * ρ ^ 2 * (2 * ρ + 1) ^ 2) * (4 * ρ + 1) ^ 2 := by rw [← Finset.mul_sum, h3]
    _ ≤ 2 * κ / (g * ρ ^ 2 * (2 * ρ + 1) ^ 2) * (4 * (2 * ρ + 1) ^ 2) := by
        gcongr
        nlinarith
    _ = 8 * κ / (g * ρ ^ 2) := by
        field_simp
        ring

/-! ### The mean mass on an active ball -/

/-- A constant factor of the mark is a factor of the sum over states, (2.4) [eq:intensity]. -/
private theorem upper_const_mul {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ) (c : ℝ≥0∞)
    (g : ℝ → (Site l → ℂ) → ℝ≥0∞) (ω : Site l → ℝ) :
    torusSum M J (fun e ψ => c * g e ψ) ω = c * torusSum M J g ω := by
  rw [torusSum, torusSum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun e => by simp only [ENNReal.mul_iSup]

/-- The distance of §5.4 [ext:4.4] is a Borel function of the potential on the torus. -/
private theorem upper_dist_measurable {l : ℕ} [NeZero l] (lam s ζ : ℝ) (R : ℕ) (x : Site l) :
    Measurable fun V : Site l → ℝ => rareDist lam s ζ R (torusPull x V) := by
  refine Continuous.measurable ?_
  exact (Metric.continuous_infDist_pt _).comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p : cbox R => continuous_apply _))

/-- A translation of the potential by `u` along the normalized constant vector of a set changes the
distance of §5.4 [ext:4.4] by at most `|u|`. -/
private theorem upper_dist_shift {l : ℕ} [NeZero l] (lam s ζ : ℝ) {R : ℕ} (hR : 2 * R + 1 ≤ l)
    (x : Site l) (D : Finset (Site l)) (V : Site l → ℝ) (u : ℝ) :
    rareDist lam s ζ R (torusPull x V) - |u| ≤ rareDist lam s ζ R
      (torusPull x fun y => V y + if y ∈ D then u / Real.sqrt D.card else 0) := by
  have h1 := rareDist_sub_le lam s ζ R (torusPull x V)
    (torusPull x fun y => V y + if y ∈ D then u / Real.sqrt D.card else 0)
  have h2 : ∑ p ∈ cbox R, (torusPull x V p -
      torusPull x (fun y => V y + if y ∈ D then u / Real.sqrt D.card else 0) p) ^ 2 =
      ∑ y ∈ tball x R, (if y ∈ D then u / Real.sqrt D.card else 0) ^ 2 := by
    rw [upper_ball_image, Finset.sum_image (upper_embed x hR)]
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

/-- The numbers of the scale `L = ⌈1/h⌉`. -/
private theorem upper_len {lam s : ℝ} (hh : 0 < lam * Real.sqrt s) (hh' : lam * Real.sqrt s ≤ 1) :
    1 ≤ scaleLen lam s ∧ 1 ≤ scaleLen lam s * (lam * Real.sqrt s) ∧
      scaleLen lam s * (lam * Real.sqrt s) ≤ 2 := by
  have h1 : 1 / (lam * Real.sqrt s) ≤ (scaleLen lam s : ℝ) := Nat.le_ceil _
  have h2 : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), (div_le_iff₀ hh).1 h1, ?_⟩
  have h3 := mul_le_mul_of_nonneg_right h2.le hh.le
  rw [add_mul, one_div, inv_mul_cancel₀ hh.ne'] at h3
  linarith

/-- The exponent and the prefactor of the mean mass on an active ball: with `q = √s` large the
prefactor `K q` and the terms of first order in `q` cost `η q²`. -/
private theorem upper_rate {r η K c q : ℝ} (hr : 0 < r) (hη : 0 < η) (hη' : η < 1) (hc : 0 ≤ c)
    (hq : 0 ≤ q) (h1 : 2 * c * r / η ≤ q) (h2 : 2 * K / η ≤ q) :
    K * q * Real.exp (-((r * q - c) ^ 2 / 2) * (1 - η)) ≤
      Real.exp (-(((1 - η) * r ^ 2 / 2 - η) * q ^ 2)) := by
  rw [div_le_iff₀ hη] at h1 h2
  have h3 : K * q ≤ Real.exp (η * q ^ 2 / 2) := by
    refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    nlinarith
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h4 : c * r * q ≤ η * q ^ 2 / 2 := by nlinarith
  have h5 : (1 - η) * (c * r * q) ≤ c * r * q :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hη'.le) (sq_nonneg c)]

open Classical in
/-- (5.2) [pt:marked] for the event `𝒜(D, r)` of §5.4 [ext:4.4], with `D` of radius `R ≥ ρ + 4L`
about the centre `x` of the ball of radius `ρ`: the rate is `(1 - η) r² / 2`, up to `η`. -/
theorem rare_mass_le {r η ζ T : ℝ} (hr : 0 < r) (hη : 0 < η) (hη' : η < 1) (hζ : 0 < ζ)
    (hζ' : ζ < 1) (hT : 1 ≤ T) {B B' : ℕ} (hB : 1 ≤ B) (hB' : B + 4 ≤ B') : ∃ s₀ S : ℝ, 1 ≤ s₀ ∧
    ∀ sg lam s : ℝ, IsEdgeSign sg → 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ 1 → ∀ J : Set ℝ,
    MeasurableSet J → (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * (lam ^ 2 * s)) →
    ∀ (l : ℕ) [NeZero l], S ≤ l * (lam * Real.sqrt s) → ∀ x : Site l,
      ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
          if rareAt lam s ζ r (B' * scaleLen lam s) x V then
            ENNReal.ofReal (ballFrac (B * scaleLen lam s) ψ x) else 0) (fun y => sg * V y)
          ∂noiseLaw l ≤
        ENNReal.ofReal (Real.exp (-(((1 - η) * r ^ 2 / 2 - η) * s))) * volume J := by
  obtain ⟨C, hC, hmark⟩ := marked_le hη hη'
  obtain ⟨s₁, -, htail⟩ := rareDist_tail hζ hζ' (B := B') (by exact_mod_cast (by omega : 1 ≤ B'))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + Real.sqrt (2 * Real.log 2) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by
    rw [hc]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * T * B / 4 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  have p1 : 0 ≤ 2 * c * r / η := by positivity
  have p2 : 0 ≤ 2 * K / η := by positivity
  have p3 : 0 ≤ c / r := by positivity
  refine ⟨max (max 1 s₁) ((2 * c * r / η + 2 * K / η + c / r) ^ 2), 4 * B' + 2,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro sg lam s hsg hlam hs hh J hJ hE l _ hl x
  have hs1 : 1 ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hs2 : s₁ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hq : 2 * c * r / η + 2 * K / η + c / r ≤ Real.sqrt s :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hs)
  have hq1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hs1
  have hqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
  have hh0 : 0 < lam * Real.sqrt s := by positivity
  have hlam1 : lam ≤ 1 := (le_mul_of_one_le_right hlam.le hq1).trans hh
  obtain ⟨hL, hL1, hL2⟩ := upper_len hh0 hh
  set L := scaleLen lam s with hLdef
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hside : 2 * (B' * L) + 2 ≤ l := by
    have h1 : (2 * (B' * L) + 2) * (lam * Real.sqrt s) ≤ l * (lam * Real.sqrt s) := by
      refine le_trans ?_ hl
      have := mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg (α := ℝ) B')
      linarith
    exact_mod_cast le_of_mul_le_mul_right h1 hh0
  have hBL : B * L + 4 * L ≤ B' * L := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right L hB'
  have hcr : 1 ≤ r * Real.sqrt s := by
    have h1 : c / r ≤ Real.sqrt s := by linarith
    rw [div_le_iff₀ hr] at h1
    linarith
  -- the event and its enlargement
  have hd := upper_dist_measurable (l := l) lam s ζ (B' * L) x
  have hm := hmark sg lam s T hsg hlam hlam1 hs1 hh hT J hJ
    (fun E hEJ => (hE E hEJ).trans_eq (by rw [mul_pow, hqs])) l x (B * L)
    (Nat.le_mul_of_pos_left L hB) (by omega) {V | rareAt lam s ζ r (B' * L) x V}
    {V | r * Real.sqrt s - 1 < rareDist lam s ζ (B' * L) (torusPull x V)}
    (measurableSet_lt measurable_const hd) (measurableSet_lt measurable_const hd)
    fun V hV u hu => by
      have h1 := upper_dist_shift lam s ζ (by omega : 2 * (B' * L) + 1 ≤ l) x
        (tball x (B * L + 4 * L)) V u
      have h2 : r * Real.sqrt s < rareDist lam s ζ (B' * L) (torusPull x V) := hV
      exact lt_of_lt_of_le (by linarith) h1
  have hP := (htail lam s hlam hs2 hh (B' * L) (by push_cast; exact le_rfl)
    (r * Real.sqrt s - 1) (by linarith)).2 l x (by omega)
  have hP' : noiseLaw l {V | r * Real.sqrt s - 1 < rareDist lam s ζ (B' * L) (torusPull x V)} ^
      (1 - η) ≤ ENNReal.ofReal (Real.exp (-((r * Real.sqrt s - c) ^ 2 / 2) * (1 - η))) := by
    have h1 : c ≤ r * Real.sqrt s := by
      have h1 : c / r ≤ Real.sqrt s := by linarith
      rw [div_le_iff₀ hr] at h1
      linarith
    have h2 : max (r * Real.sqrt s - 1 - Real.sqrt (2 * Real.log 2)) 0 = r * Real.sqrt s - c := by
      rw [hc] at h1 ⊢
      rw [max_eq_left (by linarith)]
      ring
    rw [h2] at hP
    refine (ENNReal.rpow_le_rpow hP (by linarith)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  -- the mass on the ball over the number of its sites
  have hcard : ((tball x (B * L)).card : ℝ) = (2 * (B * L) + 1) ^ 2 := by
    rw [upper_card x (by omega)]
    push_cast
    ring
  have hform : ∀ V : Site l → ℝ, torusSum (invDisorder lam) J (fun _ ψ =>
      if rareAt lam s ζ r (B' * L) x V then ENNReal.ofReal (ballFrac (B * L) ψ x) else 0)
      (fun y => sg * V y) = ENNReal.ofReal ((2 * (B * L) + 1) ^ 2)⁻¹ *
        torusSum (invDisorder lam) J (fun _ ψ => {V | rareAt lam s ζ r (B' * L) x V}.indicator
          (fun _ => ENNReal.ofReal (vecOn ψ (tball x (B * L)) ^ 2)) V) (fun y => sg * V y) := by
    intro V
    rw [← upper_const_mul]
    refine congrArg (fun g => torusSum _ _ g _) (funext fun _ => funext fun ψ => ?_)
    by_cases hV : rareAt lam s ζ r (B' * L) x V
    · rw [ite_eq_left hV, Set.indicator_of_mem
          (show V ∈ {V | rareAt lam s ζ r (B' * L) x V} from hV),
        ← ENNReal.ofReal_mul (by positivity), ballFrac, hcard, div_eq_inv_mul]
    · rw [ite_eq_right hV, Set.indicator_of_notMem
        (show V ∉ {V | rareAt lam s ζ r (B' * L) x V} from hV), mul_zero]
  rw [lintegral_congr hform, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hm.trans (mul_le_mul_right hP' _)) _).trans ?_
  rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h3 := upper_rate (K := K) hr hη hη' (by linarith : 0 ≤ c) (Real.sqrt_nonneg s)
    (by linarith) (by linarith)
  rw [hqs] at h3
  refine le_trans ?_ h3
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h4 : ((lam * Real.sqrt s) ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow]
    exact one_le_pow₀ hL1
  have h5 : ((2 * (B * L) + 1 : ℝ) ^ 2)⁻¹ ≤ (4 * (B : ℝ) ^ 2 * L ^ 2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    nlinarith [mul_pos (by linarith : (0 : ℝ) < B) (by linarith : (0 : ℝ) < L)]
  have h6 : ((B * L : ℕ) : ℝ) / L = B := by
    push_cast
    exact mul_div_cancel_right₀ _ (by positivity)
  rw [h6]
  calc ((2 * (B * L) + 1 : ℝ) ^ 2)⁻¹ *
        (C * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ * (B : ℝ) ^ 3 * T)
      ≤ (4 * (B : ℝ) ^ 2 * L ^ 2)⁻¹ * (C * Real.sqrt s * (L : ℝ) ^ 2 * (B : ℝ) ^ 3 * T) := by
        gcongr
    _ = K * Real.sqrt s := by
        rw [hK]
        field_simp

/-! ### The density -/

open Classical in
/-- The density of the states each of which has half of its mass on active balls, for events `A x`
of the configuration: at most twice the largest mean mass on an active ball, §5.4 [ext:4.4]. -/
private theorem upper_total_le {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {J : Set ℝ}
    (hJ : MeasurableSet J) {l : ℕ} [NeZero l] (hl : 0 < l) {A : Site l → (Site l → ℝ) → Prop}
    (hA : ∀ x, MeasurableSet {V | A x V}) {ρ : ℕ} {q : ℝ≥0∞}
    (h1 : ∀ V e ψ, e ∈ J → TorusState (invDisorder lam) (fun y => sg * V y) e ψ →
      1 / 2 ≤ ∑ x with A x V, ballFrac ρ ψ x)
    (h2 : ∀ x, ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
      if A x V then ENNReal.ofReal (ballFrac ρ ψ x) else 0) (fun y => sg * V y) ∂noiseLaw l ≤ q) :
    (Space.torus l hl).total (invDisorder lam) J (fun _ => 1) ≤ 2 * q := by
  have hM : 0 < invDisorder lam := by
    unfold invDisorder
    positivity
  have hsgm := noiseLaw_sign (l := l) hsg
  have hsq : ∀ e : ℝ, sg * (sg * e) = e := fun e => by rcases hsg with rfl | rfl <;> simp
  have hmeas : ∀ x, AEMeasurable (fun V => torusSum (invDisorder lam) J (fun _ ψ =>
      if A x V then ENNReal.ofReal (ballFrac ρ ψ x) else 0) (fun y => sg * V y)) (noiseLaw l) := by
    intro x
    have hb : Measurable fun ψ : Site l → ℂ => ENNReal.ofReal (ballFrac ρ ψ x) := by
      unfold ballFrac vecOn
      fun_prop
    have h3 := torusSum_mark_aemeasurable hM hJ
      (m := fun _ W ψ => if A x (fun y => sg * W y) then ENNReal.ofReal (ballFrac ρ ψ x) else 0)
      (Measurable.ite ((hsgm.measurable.comp measurable_snd.fst) (hA x))
        (hb.comp measurable_snd.snd) measurable_const)
      fun e W ψ c hc => by simp [ballFrac, vecOn, hc]
    refine (h3.comp_quasiMeasurePreserving hsgm.quasiMeasurePreserving).congr
      (ae_of_all _ fun V => ?_)
    simp only [Function.comp_def, hsq]
  have hpt : ∀ V : Site l → ℝ, torusSum (invDisorder lam) J (fun _ _ => 1) (fun y => sg * V y) ≤
      2 * ∑ x, torusSum (invDisorder lam) J (fun _ ψ =>
        if A x V then ENNReal.ofReal (ballFrac ρ ψ x) else 0) (fun y => sg * V y) := by
    intro V
    simp only [torusSum]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ h => ?_
    have h3 : (1 : ℝ≥0∞) ≤ 2 * ∑ x, if A x V then ENNReal.ofReal (ballFrac ρ ψ x) else 0 := by
      rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun x _ => upper_frac_nonneg ρ ψ x,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ENNReal.one_le_ofReal]
      linarith [h1 V e ψ h.1 h.2]
    refine h3.trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => ?_) _)
    exact le_iSup₂ (f := fun (ψ : Site l → ℂ)
      (_ : e ∈ J ∧ TorusState (invDisorder lam) (fun y => sg * V y) e ψ) =>
        if A x V then ENNReal.ofReal (ballFrac ρ ψ x) else 0) ψ h
  have hone : AEMeasurable (torusSum (l := l) (invDisorder lam) J fun _ _ => 1) (noiseLaw l) :=
    aemeasurable_torusSum hM hJ measurable_const fun _ _ _ _ => rfl
  have hmap : ∫⁻ ω, torusSum (invDisorder lam) J (fun _ _ => 1) ω ∂noiseLaw l =
      ∫⁻ V, torusSum (invDisorder lam) J (fun _ _ => 1) (fun y => sg * V y) ∂noiseLaw l := by
    conv_lhs => rw [← hsgm.map_eq]
    exact lintegral_map' (by rw [hsgm.map_eq]; exact hone) hsgm.measurable.aemeasurable
  have hl2 : (l : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hl.ne')
  have hl3 : (l : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top l)
  have hint : ∫⁻ ω, torusSum (invDisorder lam) J (fun _ _ => 1) ω ∂noiseLaw l ≤
      2 * q * (l : ℝ≥0∞) ^ 2 := by
    rw [hmap]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_finsetSum' _ fun x _ => hmeas x,
      mul_assoc]
    refine mul_le_mul_right ((Finset.sum_le_sum fun x _ => h2 x).trans_eq ?_) _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul, sq, mul_comm]
  exact (ENNReal.div_le_iff hl2 hl3).2 hint

/-- (5.7) [pt:upper]. The factor `h²` of the paper is contained in the length of the physical window
`J`. -/
theorem packet_upper {h₀ τ₀ ε : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hε : 0 < ε) :
    ∃ δ s₀ S : ℝ, 0 < δ ∧ ∀ (sg lam s : ℝ) (J : Set ℝ) (l : ℕ) (hl : 0 < l),
      WindowAt h₀ τ₀ δ s₀ S sg lam s J l →
        (Space.torus l hl).total (invDisorder lam) J (fun _ => 1) ≤
          ENNReal.ofReal (Real.exp (-((meshRate h₀ τ₀ - ε) * s))) * volume J := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = meshRate h₀ τ₀ := ⟨_, rfl⟩
  have hI0 : 0 < I := by
    rw [hI]
    linarith [(meshRate_bounds hh₀ hτ₀).1]
  rw [← hI]
  -- the level `r`, the loss `η`, the size `B` of the balls
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min ε I := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact lt_min hε hI0
  have haε : a ≤ ε := ha.trans_le (min_le_left _ _)
  have haI : a ≤ I := ha.trans_le (min_le_right _ _)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (2 * I - a / 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = 2 * I - a / 2 := by
    rw [hr]
    exact Real.sq_sqrt (by linarith)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 2) (a / (4 * (1 + I))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := (hη.trans_le (min_le_left _ _)).trans_lt (by norm_num)
  have hη2 : η * (1 + I) ≤ a / 4 := by
    have h1 := hη.trans_le (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hrate : I - a / 2 ≤ (1 - η) * r ^ 2 / 2 - η := by
    rw [hr2]
    nlinarith [mul_pos hη0 ha0]
  obtain ⟨ζ, g, δ, hζ, hζ', hg, hδ, hgap⟩ :=
    packet_gap hh₀ hh₀' hτ₀ hr0.le (by rw [hr2, ← hI]; linarith)
  obtain ⟨B, hB⟩ := exists_nat_ge (max 4 (16 / g))
  have hB4 : (4 : ℝ) ≤ B := (le_max_left _ _).trans hB
  have hB4' : 4 ≤ B := by exact_mod_cast hB4
  have hBg : 16 ≤ g * B ^ 2 := by
    have h1 := (le_max_right _ _).trans hB
    rw [div_le_iff₀ hg] at h1
    nlinarith
  obtain ⟨s₁, S₁, -, hmass⟩ := rare_mass_le (T := max 1 (τ₀ + δ)) hr0 hη0 hη1 hζ (by linarith)
    (le_max_left _ _) (by omega : 1 ≤ B) (by omega : B + 4 ≤ 2 * B)
  refine ⟨δ, max s₁ (4 * Real.log 2 / a), max S₁ (8 * B + 2), hδ, ?_⟩
  intro sg lam s J l hl hw
  have : NeZero l := ⟨hl.ne'⟩
  have hs : 0 < s := one_pos.trans_le hw.one_le
  have hh : 0 < lam * Real.sqrt s := mul_pos hw.lam_pos (Real.sqrt_pos.2 hs)
  have hh2 : (lam * Real.sqrt s) ^ 2 = lam ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hs.le]
  obtain ⟨hL, hL1, hL2⟩ := upper_len hh hw.h_le
  set L := scaleLen lam s with hLdef
  have hside : 4 * (B * L) + 2 ≤ l := by
    have h1 : (4 * (B * L) + 2) * (lam * Real.sqrt s) ≤ l * (lam * Real.sqrt s) := by
      refine le_trans ?_ ((le_max_right _ _).trans hw.side)
      have := mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg (α := ℝ) B)
      linarith [hw.h_le]
    exact_mod_cast le_of_mul_le_mul_right h1 hh
  have henergy : ∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ max 1 (τ₀ + δ) * (lam ^ 2 * s) := by
    intro E hE
    have h0 : 0 < lam ^ 2 * s := hh2 ▸ pow_pos hh 2
    have h1 := abs_le.1 (hw.energy E hE)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (τ₀ + δ)) h0.le
    have h3 := mul_pos hτ₀ h0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- half of the mass of a state lies on active balls
  have hhalf : ∀ (V : Site l → ℝ) (e : ℝ) (ψ : Site l → ℂ), e ∈ J →
      TorusState (invDisorder lam) (fun y => sg * V y) e ψ →
      1 / 2 ≤ ∑ x with rareAt lam s ζ r (2 * B * L) x V, ballFrac (B * L) ψ x := by
    intro V e ψ he hψ
    have h1 : ∑ x with ¬rareAt lam s ζ r (2 * B * L) x V, ballFrac (B * L) ψ x ≤
        8 * ((lam * Real.sqrt s) ^ 2)⁻¹ / (g * (B * L : ℕ) ^ 2) := by
      refine inactive_mass_le hw.sign hw.lam_pos (by positivity) hg
        (Nat.mul_pos (by omega) hL) hside hψ fun x hx => ?_
      have h2 := not_lt.1 (Finset.mem_filter.1 hx).2
      have h3 : shiftedEdge lam + (lam * Real.sqrt s) ^ 2 *
          ((sg * e - shiftedEdge lam) / (lam * Real.sqrt s) ^ 2) = sg * e := by
        rw [mul_div_cancel₀ _ (pow_pos hh 2).ne', add_sub_cancel]
      rw [← h3, ← Nat.mul_assoc]
      refine hasGap_of_local hw.sign hw.lam_pos hh
        (by rw [Nat.mul_assoc, ← Nat.mul_assoc 2 2]; exact hside)
        (hgap lam s ζ _ hw.lam_pos hw.one_le hw.h_le hζ le_rfl hw.h_near ?_ _ _ h2)
      rw [div_sub' (pow_pos hh 2).ne', abs_div, abs_of_pos (pow_pos hh 2),
        div_le_iff₀ (pow_pos hh 2), hh2]
      refine (le_of_eq ?_).trans (hw.energy e he)
      ring_nf
    have h4 : 8 * ((lam * Real.sqrt s) ^ 2)⁻¹ / (g * (B * L : ℕ) ^ 2) ≤ 1 / 2 := by
      have h5 : 1 ≤ (L * (lam * Real.sqrt s)) ^ 2 := one_le_pow₀ hL1
      have h6 : 0 < (L : ℝ) := by exact_mod_cast hL
      rw [div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_le_iff₀ (pow_pos hh 2)]
      push_cast
      nlinarith
    have h7 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => rareAt lam s ζ r (2 * B * L) x V) (ballFrac (B * L) ψ)
    rw [ballFrac_sum, hψ.2] at h7
    linarith
  refine (upper_total_le hw.sign hw.lam_pos hw.meas hl
    (fun x => measurableSet_lt measurable_const (upper_dist_measurable lam s ζ (2 * B * L) x)) hhalf
    fun x => hmass sg lam s hw.sign hw.lam_pos ((le_max_left _ _).trans hw.s_ge) hw.h_le J hw.meas
      henergy l ((le_max_left _ _).trans hw.side) x).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h8 : Real.log 2 ≤ a * s / 4 := by
    have h9 := (le_max_right _ _).trans hw.s_ge
    rw [div_le_iff₀ ha0] at h9
    linarith
  calc 2 * Real.exp (-(((1 - η) * r ^ 2 / 2 - η) * s))
      ≤ Real.exp (a * s / 4) * Real.exp (-((I - a / 2) * s)) := by
        refine mul_le_mul ((Real.log_le_iff_le_exp two_pos).1 h8) ?_ (Real.exp_pos _).le
          (Real.exp_pos _).le
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hrate hs.le))
    _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_pos ha0 hs, mul_le_mul_of_nonneg_right haε hs.le]

end AndersonEdge
