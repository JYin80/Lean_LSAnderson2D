module

public import AndersonEdge.Decay.PlaneSpec
public import AndersonEdge.Period.Radius
public import AndersonEdge.Plane.Small

/-!
# The radius at a bounded displacement above the threshold

§6.3 [ext:5.3]: the upper bound of the radius for `s₀ ≤ (sg E - B_λ) / λ² ≤ T`, on tori and on the
plane.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Sums over states -/

/-- A sum over states of (2.4) [eq:intensity] is monotone and countably subadditive in the
weight. -/
private theorem outer_sum_le {V ι : Type*} {P : ℝ → V → Prop} {c c' : ℝ≥0∞} {F : ℝ → V → ℝ≥0∞}
    {G : ι → ℝ → V → ℝ≥0∞} (h : ∀ e ψ, P e ψ → c * F e ψ ≤ c' * ∑' i, G i e ψ) :
    c * ∑' e, ⨆ (ψ : V) (_ : P e ψ), F e ψ ≤
      c' * ∑' i, ∑' e, ⨆ (ψ : V) (_ : P e ψ), G i e ψ := by
  rw [tsum_comm, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e => ?_
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun ψ hψ => (h e ψ hψ).trans ?_
  gcongr with i
  exact le_iSup₂_of_le ψ hψ le_rfl

/-! ### The pairs on a torus -/

section Torus

variable {l : ℕ} [NeZero l]

/-- A ball of radius `r` on a torus of side at least `2 r + 1` has `(2 r + 1)²` sites or more. -/
private theorem outer_card (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    (2 * r + 1) ^ 2 ≤ (tball x r).card := by
  have near : ∀ (a : ZMod l) (k : ℕ), k < 2 * r + 1 →
      cyclicDist (a - (r : ZMod l) + (k : ZMod l)) a ≤ r := by
    intro a k hk
    rcases le_total r k with h | h
    · refine min_le_of_left_le ?_
      rw [show a - (r : ZMod l) + (k : ZMod l) - a = ((k - r : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · refine min_le_of_right_le ?_
      rw [show a - (a - (r : ZMod l) + (k : ZMod l)) = ((r - k : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
  have cast : ∀ a b : ℕ, a < 2 * r + 1 → b < 2 * r + 1 → (a : ZMod l) = (b : ZMod l) → a = b := by
    intro a b ha hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hle : (Finset.range (2 * r + 1) ×ˢ Finset.range (2 * r + 1)).card ≤ (tball x r).card := by
    refine Finset.card_le_card_of_injOn (fun p => ((x.1 - (r : ZMod l) + (p.1 : ZMod l),
      x.2 - (r : ZMod l) + (p.2 : ZMod l)) : Site l)) (fun p hp => ?_) fun p hp q hq h => ?_
    · have h := Finset.mem_product.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (near _ _ (Finset.mem_range.1 h.1))
        (near _ _ (Finset.mem_range.1 h.2))⟩
    · have hp' := Finset.mem_product.1 hp
      have hq' := Finset.mem_product.1 hq
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext
        (cast _ _ (Finset.mem_range.1 hp'.1) (Finset.mem_range.1 hq'.1) h.1)
        (cast _ _ (Finset.mem_range.1 hp'.2) (Finset.mem_range.1 hq'.2) h.2)
  rwa [Finset.card_product, Finset.card_range, ← sq] at hle

/-- The square of the norm on a ball of a torus is the sum of the masses of its sites. -/
private theorem outer_torusBlock_sq (ψ : Site l → ℂ) (x : Site l) (ρ : ℕ) :
    torusBlock ψ x ρ ^ 2 = ∑ z ∈ tball x ρ, ‖ψ z‖ ^ 2 := by
  rw [torusBlock, tball, Finset.sum_filter, Real.sq_sqrt]
  exact Finset.sum_nonneg fun z _ => by split_ifs <;> positivity

/-- The norm on a ball of a torus is a Borel function of the vector. -/
private theorem outer_torusBlock_meas (x : Site l) (ρ : ℕ) :
    Measurable fun ψ : Site l → ℂ => torusBlock ψ x ρ := by
  have h : ∀ ψ : Site l → ℂ, torusBlock ψ x ρ = Real.sqrt (∑ z ∈ tball x ρ, ‖ψ z‖ ^ 2) :=
    fun ψ => by
      rw [← outer_torusBlock_sq]
      exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  simp only [h]
  fun_prop

/-- The norm on a ball of a torus does not depend on the phase. -/
private theorem outer_torusBlock_smul (ψ : Site l → ℂ) {c : ℂ} (hc : ‖c‖ = 1) (x : Site l)
    (ρ : ℕ) : torusBlock (c • ψ) x ρ = torusBlock ψ x ρ := by
  simp only [torusBlock, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

/-- The squares of the norms of a unit vector on all balls of one radius add up to at least the
number of sites of a ball. -/
private theorem outer_torus_mass {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {ρ : ℕ}
    (hρ : 2 * ρ + 1 ≤ l) : (2 * (ρ : ℝ) + 1) ^ 2 ≤ ∑ x, torusBlock ψ x ρ ^ 2 := by
  have hsymm : ∀ x y : Site l, torusDist x y = torusDist y x := fun x y => by
    simp only [torusDist, cyclicDist, min_comm]
  have h : ∑ x, torusBlock ψ x ρ ^ 2 = ∑ z, ((tball z ρ).card : ℝ) * ‖ψ z‖ ^ 2 := by
    simp only [outer_torusBlock_sq, tball, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [hsymm z]
  have hcard : ∀ z : Site l, (2 * (ρ : ℝ) + 1) ^ 2 ≤ (tball z ρ).card := fun z => by
    exact_mod_cast outer_card z hρ
  rw [h]
  calc (2 * (ρ : ℝ) + 1) ^ 2 = ∑ z, (2 * (ρ : ℝ) + 1) ^ 2 * ‖ψ z‖ ^ 2 := by
        rw [← Finset.mul_sum, hψ, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hcard z) (sq_nonneg _)

/-- A unit state on a torus with radius larger than `R`: the pairs of distant balls carry at least
half of the square of the number of sites of a ball, §6.3 [ext:5.3]. -/
private theorem outer_torus_pairs {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {R : ℝ}
    (hR : R < torusRadius ψ) {ρ : ℕ} (hρ : 2 * ρ + 1 ≤ l) :
    (2 * (ρ : ℝ) + 1) ^ 2 * (2 * (ρ : ℝ) + 1) ^ 2 ≤
      2 * ∑ x, ∑ y, if R < torusDist x y + ρ then torusBlock ψ x ρ * torusBlock ψ y ρ else 0 := by
  calc (2 * (ρ : ℝ) + 1) ^ 2 * (2 * (ρ : ℝ) + 1) ^ 2
      ≤ (2 * (ρ : ℝ) + 1) ^ 2 * ∑ x, torusBlock ψ x ρ ^ 2 :=
        mul_le_mul_of_nonneg_left (outer_torus_mass hψ hρ) (sq_nonneg _)
    _ = ∑ x, (2 * (ρ : ℝ) + 1) ^ 2 * torusBlock ψ x ρ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ x, 2 * ∑ y, if R < torusDist x y + ρ then torusBlock ψ x ρ * torusBlock ψ y ρ else 0 :=
        Finset.sum_le_sum fun x _ => torus_radius_pairs hψ hR x hρ
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The intensity of the states of radius larger than `R` on a torus is bounded by the pairs of
distant balls, §6.3 [ext:5.3]. -/
private theorem outer_torus_mean {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) (R : ℝ)
    {ρ : ℕ} (hρ : 2 * ρ + 1 ≤ l) {f : ℕ → ℝ≥0∞} {S : ℝ≥0∞}
    (hf : ∀ x y : Site l, ∫⁻ V, torusSum M J (fun _ ψ => ENNReal.ofReal
      (torusBlock ψ x ρ * torusBlock ψ y ρ)) V ∂noiseLaw l ≤ f (torusDist x y) * volume J)
    (hS : ∀ x : Site l, ∑ y, (if R < torusDist x y + ρ then f (torusDist x y) else 0) ≤ S) :
    (((2 * ρ + 1) ^ 2 : ℕ) : ℝ≥0∞) * ((2 * ρ + 1) ^ 2 : ℕ) *
      (Space.torus l (NeZero.pos l)).intensity M J (Space.ind fun _ r => R < r) ≤
        2 * (S * volume J) := by
  set n : ℕ := (2 * ρ + 1) ^ 2 with hn
  let G : Site l × Site l → ℝ → (Site l → ℂ) → ℝ≥0∞ := fun p _ ψ =>
    if R < torusDist p.1 p.2 + ρ then ENNReal.ofReal (torusBlock ψ p.1 ρ * torusBlock ψ p.2 ρ)
    else 0
  have hstate : ∀ V, (n : ℝ≥0∞) * n * torusSum M J
      (fun e ψ => Space.ind (fun _ r => R < r) e (torusRadius ψ)) V ≤
        2 * ∑' p, torusSum M J (G p) V := by
    intro V
    refine outer_sum_le fun e ψ hψ => ?_
    unfold Space.ind
    split_ifs with hr
    swap
    · simp
    have h := ENNReal.ofReal_le_ofReal (outer_torus_pairs hψ.2.2 hr hρ)
    have e1 : (2 * (ρ : ℝ) + 1) ^ 2 = (n : ℝ) := by rw [hn]; push_cast; ring
    rw [e1, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h
    rw [mul_one]
    refine h.trans_eq (congrArg (2 * ·) ?_)
    have h0 : ∀ x y : Site l,
        0 ≤ if R < torusDist x y + ρ then torusBlock ψ x ρ * torusBlock ψ y ρ else 0 :=
      fun x y => by
        split_ifs
        · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · exact le_rfl
    have hsum : ∑ p : Site l × Site l, G p e ψ = ∑ x, ∑ y, G (x, y) e ψ := Fintype.sum_prod_type _
    rw [tsum_fintype, hsum,
      ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => h0 x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => h0 x y]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [G]
    split_ifs <;> simp
  have hmeas : ∀ p, AEMeasurable (torusSum M J (G p)) (noiseLaw l) := fun p => by
    refine aemeasurable_torusSum hM hJ (g := G p) ?_ fun e ψ c hc => by
      simp only [G, outer_torusBlock_smul ψ hc]
    refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
    exact (((outer_torusBlock_meas p.1 ρ).comp measurable_snd).mul
      ((outer_torusBlock_meas p.2 ρ).comp measurable_snd)).ennreal_ofReal
  have hp : ∀ x y : Site l, ∫⁻ V, torusSum M J (G (x, y)) V ∂noiseLaw l ≤
      (if R < torusDist x y + ρ then f (torusDist x y) else 0) * volume J := fun x y => by
    by_cases h : R < torusDist x y + ρ
    · simp only [G, h, ite_true]
      exact hf x y
    · have h0 : ∀ V, torusSum (l := l) M J (G (x, y)) V = 0 := fun V => by simp [torusSum, G, h]
      simp [h0]
  have hint : (n : ℝ≥0∞) * n * ∫⁻ V, torusSum M J
      (fun e ψ => Space.ind (fun _ r => R < r) e (torusRadius ψ)) V ∂noiseLaw l ≤
        2 * (S * volume J) * (l : ℝ≥0∞) ^ 2 := by
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.natCast_ne_top _))]
    refine (lintegral_mono hstate).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_tsum hmeas, tsum_fintype,
      Fintype.sum_prod_type]
    calc 2 * ∑ x, ∑ y, ∫⁻ V, torusSum M J (G (x, y)) V ∂noiseLaw l
        ≤ 2 * ∑ _x : Site l, S * volume J := by
          refine mul_le_mul_right (Finset.sum_le_sum fun x _ => ?_) _
          refine (Finset.sum_le_sum fun y _ => hp x y).trans ?_
          rw [← Finset.sum_mul]
          exact mul_le_mul_left (hS x) _
      _ = 2 * (S * volume J) * (l : ℝ≥0∞) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast
          ring
  simp only [Space.intensity]
  rw [← mul_div_assoc]
  exact ENNReal.div_le_of_le_mul hint

end Torus

/-! ### The pairs on the plane -/

/-- Membership in the ball of radius `r` of the plane is the bound on the max distance. -/
private theorem outer_mem_pball {x z : Plane} {r : ℕ} : z ∈ pball x r ↔ planeDist z x ≤ r := by
  simp only [pball, square, Finset.mem_product, Finset.mem_Ico, planeDist, max_le_iff]
  push_cast
  omega

/-- A ball of radius `r` of the plane has `(2 r + 1)²` sites. -/
private theorem outer_card_pball (x : Plane) (r : ℕ) : (pball x r).card = (2 * r + 1) ^ 2 := by
  simp only [pball, square, Finset.card_product, Int.card_Ico, sq, add_sub_cancel_left,
    Int.toNat_natCast]

/-- The norm on a ball of the plane is given by a finite sum. -/
private theorem outer_planeBlock_eq (ψ : Plane → ℂ) (x : Plane) (ρ : ℕ) :
    planeBlock ψ x ρ = Real.sqrt (∑ z ∈ pball x ρ, ‖ψ z‖ ^ 2) := by
  rw [planeBlock,
    tsum_eq_sum (s := pball x ρ) fun z hz => ite_eq_right (mt outer_mem_pball.2 hz)]
  exact congrArg Real.sqrt
    (Finset.sum_congr rfl fun z hz => ite_eq_left (outer_mem_pball.1 hz))

/-- The square of the norm on a ball of the plane is the sum of the masses of its sites. -/
private theorem outer_planeBlock_sq (ψ : Plane → ℂ) (x : Plane) (ρ : ℕ) :
    ENNReal.ofReal (planeBlock ψ x ρ ^ 2) = ∑ z ∈ pball x ρ, ‖ψ z‖ₑ ^ 2 := by
  rw [outer_planeBlock_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun z _ => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The norm on a ball of the plane is a Borel function of the vector. -/
private theorem outer_planeBlock_meas (x : Plane) (ρ : ℕ) :
    Measurable fun ψ : Plane → ℂ => planeBlock ψ x ρ := by
  simp only [outer_planeBlock_eq]
  fun_prop

/-- The norm on a ball of the plane does not depend on the phase. -/
private theorem outer_planeBlock_smul (ψ : Plane → ℂ) {c : ℂ} (hc : ‖c‖ = 1) (x : Plane)
    (ρ : ℕ) : planeBlock (c • ψ) x ρ = planeBlock ψ x ρ := by
  simp only [planeBlock, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

/-- At simple eigenvalues the sums over states weighted by the masses at the sites of a finite set
add up to at most the sum weighted by the mass on the set, (2.4) [eq:intensity]. -/
private theorem outer_plane_sites {M : ℝ} {J : Set ℝ} {ω : Plane → ℝ}
    (hω : SimpleOn M ω Set.univ) (D : Finset Plane) {g : ℝ → (Plane → ℂ) → ℝ≥0∞}
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    ∑ z ∈ D, planeSum M J (fun e ψ => ‖ψ z‖ₑ ^ 2 * g e ψ) ω ≤
      planeSum M J (fun e ψ => (∑ z ∈ D, ‖ψ z‖ₑ ^ 2) * g e ψ) ω := by
  unfold planeSum
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun e => ?_
  by_cases hex : ∃ ψ : Plane → ℂ, e ∈ J ∧ PlaneState M ω e ψ
  · obtain ⟨ψ, hψ⟩ := hex
    refine le_iSup₂_of_le ψ hψ ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => iSup₂_le fun φ hφ => ?_
    -- at a simple eigenvalue two states differ by a phase
    obtain ⟨c, rfl⟩ := hω e trivial ψ φ hψ.2.1 hφ.2.1
    have hc : ‖c‖ = 1 := by
      have h1 := hφ.2.2.2
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, tsum_mul_left, hψ.2.2.2,
        mul_one] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    have h2 : ‖(c • ψ) z‖ₑ = ‖ψ z‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
    rw [h2, hph e ψ c hc]
  · refine (Finset.sum_eq_zero fun z _ => ?_).le.trans zero_le
    exact nonpos_iff_eq_zero.1 (iSup₂_le fun φ hφ => absurd ⟨φ, hφ⟩ hex)

/-- The intensity of the states of radius larger than `R` on the plane is bounded by the pairs of
distant balls, §6.3 [ext:5.3]. -/
private theorem outer_plane_mean {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) (R : ℝ)
    (ρ : ℕ) {f : ℕ → ℝ≥0∞} {S : ℝ≥0∞}
    (hf : ∀ y : Plane, ∫⁻ ω, planeSum M J (fun _ ψ => ENNReal.ofReal
      (planeBlock ψ 0 ρ * planeBlock ψ y ρ)) ω ∂planeLaw ≤ f (planeDist 0 y) * volume J)
    (hS : ∑' y : Plane, (if R < planeDist 0 y + ρ then f (planeDist 0 y) else 0) ≤ S) :
    (((2 * ρ + 1) ^ 2 : ℕ) : ℝ≥0∞) * ((2 * ρ + 1) ^ 2 : ℕ) *
      Space.plane.intensity M J (Space.ind fun _ r => R < r) ≤ 2 * (S * volume J) := by
  classical
  set n : ℕ := (2 * ρ + 1) ^ 2 with hn
  let g : ℝ → (Plane → ℂ) → ℝ≥0∞ := fun e ψ => Space.ind (fun _ r => R < r) e (planeRadius ψ)
  have hg : Measurable fun p : ℝ × (Plane → ℂ) => g p.1 p.2 := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_const
      (measurable_from_top.comp (measurable_planeRadius.comp measurable_snd))
  have hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ := fun e ψ c hc => by
    simp only [g, planeRadius_smul ψ hc]
  have hsh : ∀ e ψ (a : Plane), g e (fun y => ψ (y + a)) = g e ψ := fun e ψ a => by
    simp only [g, planeRadius_shift ψ a]
  -- the average over the ball about the origin
  have hav : (n : ℝ≥0∞) * Space.plane.intensity M J (Space.ind fun _ r => R < r) ≤
      ∫⁻ ω, planeSum M J (fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ) ω
        ∂planeLaw := by
    have hsite : ∀ z : Plane,
        ∫⁻ ω, planeSum M J (fun e ψ => ‖ψ z‖ₑ ^ 2 * g e ψ) ω ∂planeLaw =
          Space.plane.intensity M J (Space.ind fun _ r => R < r) := fun z => by
      rw [planeSum_site hM hJ hg hph hsh z]
      simp only [Space.intensity, g]
    have hsum : ∑ z ∈ pball 0 ρ,
        ∫⁻ ω, planeSum M J (fun e ψ => ‖ψ z‖ₑ ^ 2 * g e ψ) ω ∂planeLaw =
          (n : ℝ≥0∞) * Space.plane.intensity M J (Space.ind fun _ r => R < r) := by
      rw [Finset.sum_congr rfl fun z _ => hsite z, Finset.sum_const, outer_card_pball,
        nsmul_eq_mul]
    rw [← hsum, ← lintegral_finsetSum' _ fun z _ => aemeasurable_planeSum hM z hJ hg hph]
    refine lintegral_mono_ae ?_
    filter_upwards [Anderson2D.ae_simpleOn_univ hM] with ω hω
    refine (outer_plane_sites hω (pball 0 ρ) hph).trans_eq ?_
    simp only [outer_planeBlock_sq]
  let G : Plane → ℝ → (Plane → ℂ) → ℝ≥0∞ := fun y _ ψ =>
    if R < planeDist 0 y + ρ then ENNReal.ofReal (planeBlock ψ 0 ρ * planeBlock ψ y ρ) else 0
  have hstate : ∀ ω, (n : ℝ≥0∞) *
      planeSum M J (fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ) ω ≤
        2 * ∑' y, planeSum M J (G y) ω := by
    intro ω
    refine outer_sum_le fun e ψ hψ => ?_
    simp only [g, Space.ind]
    split_ifs with hr
    swap
    · simp
    have h := plane_radius_pairs hψ.2.2 hr 0 ρ
    rw [mul_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hn]
    push_cast
    exact h
  have hmeas : ∀ y, AEMeasurable (planeSum M J (G y)) planeLaw := fun y => by
    refine planeSum_mark_aemeasurable hM hJ (m := fun e _ ψ => G y e ψ) ?_ fun e _ ψ c hc => by
      simp only [G, outer_planeBlock_smul ψ hc]
    refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
    exact (((outer_planeBlock_meas 0 ρ).comp (measurable_snd.comp measurable_snd)).mul
      ((outer_planeBlock_meas y ρ).comp (measurable_snd.comp measurable_snd))).ennreal_ofReal
  have hp : ∀ y : Plane, ∫⁻ ω, planeSum M J (G y) ω ∂planeLaw ≤
      (if R < planeDist 0 y + ρ then f (planeDist 0 y) else 0) * volume J := fun y => by
    by_cases h : R < planeDist 0 y + ρ
    · simp only [G, h, ite_true]
      exact hf y
    · have h0 : ∀ ω, planeSum M J (G y) ω = 0 := fun ω => by simp [planeSum, G, h]
      simp [h0]
  calc (n : ℝ≥0∞) * n * Space.plane.intensity M J (Space.ind fun _ r => R < r)
      = n * (n * Space.plane.intensity M J (Space.ind fun _ r => R < r)) := mul_assoc _ _ _
    _ ≤ n * ∫⁻ ω, planeSum M J
          (fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ) ω ∂planeLaw :=
        mul_le_mul_right hav _
    _ = ∫⁻ ω, (n : ℝ≥0∞) * planeSum M J
          (fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ) ω ∂planeLaw :=
        (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)).symm
    _ ≤ ∫⁻ ω, 2 * ∑' y, planeSum M J (G y) ω ∂planeLaw := lintegral_mono hstate
    _ = 2 * ∑' y, ∫⁻ ω, planeSum M J (G y) ω ∂planeLaw := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_tsum hmeas]
    _ ≤ 2 * (S * volume J) := by
        refine mul_le_mul_right ((tsum_le_tsum hp).trans ?_) _
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left hS _

/-! ### The exponents -/

/-- The sum over distant sites of an exponential with a constant in front, from the sum of the
exponential. -/
private theorem outer_far {ι : Type*} {d : ι → ℕ} {K a R S : ℝ} {ρ : ℕ} (hK : 0 ≤ K)
    (h : ∑' y, (if R - ρ < d y then ENNReal.ofReal (Real.exp (-(a * d y))) else 0) ≤
      ENNReal.ofReal S) :
    ∑' y, (if R < d y + ρ then ENNReal.ofReal (K * Real.exp (-(a * d y))) else 0) ≤
      ENNReal.ofReal (K * S) := by
  rw [ENNReal.ofReal_mul hK]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  by_cases hy : R < d y + ρ
  · rw [ite_eq_left hy, ite_eq_left (show R - ρ < d y by linarith), ENNReal.ofReal_mul hK]
  · rw [ite_eq_right hy]
    exact zero_le

/-- The powers of `L` cancel between the pairs, the sum over distant sites and the number of sites
of a ball, §6.3 [ext:5.3]. -/
private theorem outer_rows {c₀ C₀ Cf s K : ℝ} {L : ℕ} (hc : 0 < c₀) (hC₀ : 0 < C₀) (hCf : 0 < Cf)
    (hs : 1 ≤ s) (hL : 1 ≤ L) :
    2 * (C₀ * (1 + s) ^ C₀ * (L : ℝ) ^ 2 * (Cf * (1 + ((c₀ / L) ^ 2)⁻¹) *
        Real.exp (-(c₀ / L * (K * L - (10 * L : ℕ)) / 2)))) ≤
      (((2 * (10 * L) + 1) ^ 2 : ℕ) : ℝ) * (((2 * (10 * L) + 1) ^ 2 : ℕ) : ℝ) *
        (max C₀ (2 * C₀ * Cf * (1 + (c₀ ^ 2)⁻¹) * Real.exp (5 * c₀) / 160000) *
          (1 + s) ^ max C₀ (2 * C₀ * Cf * (1 + (c₀ ^ 2)⁻¹) * Real.exp (5 * c₀) / 160000) *
          Real.exp (-(c₀ / 2 * K))) := by
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * C₀ * Cf * (1 + (c₀ ^ 2)⁻¹) * Real.exp (5 * c₀) / 160000 :=
    ⟨_, rfl⟩
  rw [← hA]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hA0 : 0 < A := by rw [hA]; positivity
  have e : Real.exp (-(c₀ / L * (K * L - (10 * L : ℕ)) / 2)) =
      Real.exp (5 * c₀) * Real.exp (-(c₀ / 2 * K)) := by
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    push_cast
    field_simp
    ring
  have h1 : 1 + ((c₀ / L) ^ 2)⁻¹ ≤ (1 + (c₀ ^ 2)⁻¹) * (L : ℝ) ^ 2 := by
    have h : ((c₀ / L) ^ 2)⁻¹ = (c₀ ^ 2)⁻¹ * (L : ℝ) ^ 2 := by
      rw [div_pow, inv_div, div_eq_inv_mul]
    have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
    rw [h]
    nlinarith
  have h2 : 160000 * (L : ℝ) ^ 4 ≤
      (((2 * (10 * L) + 1) ^ 2 : ℕ) : ℝ) * (((2 * (10 * L) + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast
    have : (20 * (L : ℝ)) ^ 4 ≤ (2 * (10 * (L : ℝ)) + 1) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    nlinarith
  have h3 : A * (1 + s) ^ C₀ ≤ max C₀ A * (1 + s) ^ max C₀ A :=
    mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) (by positivity)
      (hA0.le.trans (le_max_right _ _))
  rw [e]
  calc 2 * (C₀ * (1 + s) ^ C₀ * (L : ℝ) ^ 2 * (Cf * (1 + ((c₀ / L) ^ 2)⁻¹) *
        (Real.exp (5 * c₀) * Real.exp (-(c₀ / 2 * K)))))
      ≤ 2 * (C₀ * (1 + s) ^ C₀ * (L : ℝ) ^ 2 * (Cf * ((1 + (c₀ ^ 2)⁻¹) * (L : ℝ) ^ 2) *
          (Real.exp (5 * c₀) * Real.exp (-(c₀ / 2 * K))))) := by gcongr
    _ = 160000 * (L : ℝ) ^ 4 * (A * (1 + s) ^ C₀ * Real.exp (-(c₀ / 2 * K))) := by
        rw [hA]; ring
    _ ≤ _ := mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) (by positivity)
          (by positivity)

/-- Division by the square of the number of sites of a ball. -/
private theorem outer_scale {n : ℕ} (hn : 0 < n) {B E : ℝ} {I v : ℝ≥0∞}
    (h : (n : ℝ≥0∞) * n * I ≤ 2 * (ENNReal.ofReal B * v)) (hB : 2 * B ≤ n * n * E) :
    I ≤ ENNReal.ofReal E * v := by
  have h0 : (n : ℝ≥0∞) * n ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') (Nat.cast_ne_zero.2 hn.ne')
  have ht : (n : ℝ≥0∞) * n ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  refine (ENNReal.mul_le_mul_iff_right h0 ht).1 (h.trans ?_)
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ v
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hB

/-- The states of radius larger than `K L` in the exterior region, from (4.2) [fmm:corr],
§6.3 [ext:5.3]. The powers of `L` cancel, so the constant depends on `s` only. -/
theorem outer_radius_le : ∃ s₀ c C : ℝ, 1 ≤ s₀ ∧ 0 < c ∧ 0 < C ∧ ∀ lam s : ℝ, 0 < lam → s₀ ≤ s →
    lam * Real.sqrt s ≤ 1 → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, lam ^ 2 * s ≤ sg * E - shiftedEdge lam) → ∀ X : Space,
    X.SideGE (500 * scaleLen lam s) → ∀ K : ℝ, 20 ≤ K →
      X.intensity (invDisorder lam) J (Space.ind fun _ r => K * scaleLen lam s < r) ≤
        ENNReal.ofReal (C * (1 + s) ^ C * Real.exp (-(c * K))) * volume J := by
  obtain ⟨s₁, c₁, C₁, hs₁, hc₁, hC₁, hT⟩ := corr_torus (τ₀ := 1) one_pos
  obtain ⟨s₂, c₂, C₂, -, hc₂, hC₂, hP⟩ := corr_plane (τ₀ := 1) one_pos
  obtain ⟨Cf, hCf, hfar⟩ := exp_far_sum
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = min c₁ c₂ := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = max C₁ C₂ := ⟨_, rfl⟩
  have hc0 : 0 < c₀ := hc₀ ▸ lt_min hc₁ hc₂
  have hC0 : 0 < C₀ := hC₀ ▸ lt_max_of_lt_left hC₁
  refine ⟨max s₁ s₂, c₀ / 2,
    max C₀ (2 * C₀ * Cf * (1 + (c₀ ^ 2)⁻¹) * Real.exp (5 * c₀) / 160000),
    hs₁.trans (le_max_left _ _), half_pos hc0, lt_max_of_lt_left hC0,
    fun lam s hl hs hh sg hsg J hJ hE X hX K _ => ?_⟩
  have hs1 : 1 ≤ s := hs₁.trans ((le_max_left _ _).trans hs)
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hl 2)
  have hL : 1 ≤ scaleLen lam s :=
    Nat.one_le_ceil_iff.2 (div_pos one_pos (mul_pos hl (Real.sqrt_pos.2 (by linarith))))
  obtain ⟨L, hLdef⟩ : ∃ L, L = scaleLen lam s := ⟨_, rfl⟩
  rw [← hLdef] at hX hL ⊢
  have hE' : ∀ E ∈ J, 1 * (lam ^ 2 * s) ≤ sg * E - shiftedEdge lam := fun E h => by
    rw [one_mul]
    exact hE E h
  -- the bound of (4.2) with the constants common to tori and plane
  have hmono : ∀ C c : ℝ, 0 < C → C ≤ C₀ → c₀ ≤ c → ∀ d : ℕ,
      C * (1 + s) ^ C * (L : ℝ) ^ 2 * Real.exp (-c * d / L) ≤
        C₀ * (1 + s) ^ C₀ * (L : ℝ) ^ 2 * Real.exp (-(c₀ / L * d)) := fun C c hC hCC hcc d => by
    have h1 : (1 + s) ^ C ≤ (1 + s) ^ C₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) hCC
    have h2 : Real.exp (-c * d / L) ≤ Real.exp (-(c₀ / L * d)) := by
      refine Real.exp_le_exp.2 ?_
      rw [show -c * (d : ℝ) / L = -(c / L * d) by ring]
      exact neg_le_neg (by gcongr)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hCC h1 (by positivity) hC0.le)
      (sq_nonneg _)) h2 (Real.exp_pos _).le (by positivity)
  have hn : 0 < (2 * (10 * L) + 1) ^ 2 := by positivity
  refine outer_scale hn (B := C₀ * (1 + s) ^ C₀ * (L : ℝ) ^ 2 * (Cf * (1 + ((c₀ / L) ^ 2)⁻¹) *
      Real.exp (-(c₀ / L * (K * L - (10 * L : ℕ)) / 2)))) ?_ (outer_rows hc0 hC0 hCf hs1 hL)
  have hK₀ : 0 ≤ C₀ * (1 + s) ^ C₀ * (L : ℝ) ^ 2 := by positivity
  have ha : 0 < c₀ / L := div_pos hc0 (by exact_mod_cast hL)
  obtain ⟨h1, h2⟩ := hfar (c₀ / L) (K * L - (10 * L : ℕ)) ha
  cases X with
  | plane =>
    refine outer_plane_mean hM hJ (K * L) (10 * L)
      (f := fun d => ENNReal.ofReal (C₀ * (1 + s) ^ C₀ * (L : ℝ) ^ 2 *
        Real.exp (-(c₀ / L * d)))) (fun y => ?_) (outer_far hK₀ h1)
    have h := (hP lam s hl ((le_max_right _ _).trans hs) hh).1 sg hsg J hJ hE' 0 y
    rw [← hLdef] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (hmono C₂ c₂ hC₂ (hC₀ ▸ le_max_right _ _) (hc₀ ▸ min_le_right _ _) _)) _)
  | torus l hl0 =>
    have : NeZero l := ⟨hl0.ne'⟩
    have hside : 500 * L ≤ l := by
      have : (500 : ℝ) * L ≤ l := hX
      exact_mod_cast this
    refine outer_torus_mean hM hJ (K * L) (ρ := 10 * L) (by omega)
      (f := fun d => ENNReal.ofReal (C₀ * (1 + s) ^ C₀ * (L : ℝ) ^ 2 *
        Real.exp (-(c₀ / L * d)))) (fun x y => ?_) fun x => ?_
    · have h := hT lam s hl ((le_max_left _ _).trans hs) hh sg hsg J hJ hE' l (hLdef ▸ hside) x y
      rw [← hLdef] at h
      exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (hmono C₁ c₁ hC₁ (hC₀ ▸ le_max_left _ _) (hc₀ ▸ min_le_left _ _) _)) _)
    · rw [← tsum_fintype (L := .unconditional _)]
      refine outer_far hK₀ ?_
      rw [tsum_fintype]
      exact h2 l x

/-! ### The tail at a bounded displacement -/

/-- A condition on the side with a larger bound implies the one with a smaller bound. -/
private theorem outer_side {X : Space} {S S' : ℝ} (h : X.SideGE S) (hS : S' ≤ S) :
    X.SideGE S' := by
  cases X with
  | plane => trivial
  | torus l hl => exact hS.trans h

/-- The intensity of (2.4) [eq:intensity] is monotone in the condition on the energy and the
radius. -/
private theorem outer_intensity_mono (X : Space) (M : ℝ) (J : Set ℝ) {F F' : ℝ → ℕ → Prop}
    (h : ∀ e r, F e r → F' e r) :
    X.intensity M J (Space.ind F) ≤ X.intensity M J (Space.ind F') := by
  have hi : ∀ e r, Space.ind F e r ≤ Space.ind F' e r := fun e r => by
    unfold Space.ind
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h e r h1) h2
    · exact zero_le
    · exact le_rfl
  cases X with
  | plane =>
    exact lintegral_mono fun ω => tsum_le_tsum fun e =>
      iSup₂_mono fun ψ _ => mul_le_mul_right (hi e _) _
  | torus l hl =>
    exact ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun e =>
      iSup₂_mono fun ψ _ => hi e _) _

/-- §6.3 [ext:5.3]: for `s₀ ≤ (sg E - B_λ) / λ² ≤ T` the ratio of the states with `λ r > K` is at
most `q`, on tori and on the plane. The constant `s₀` does not depend on `T` and `q`. -/
theorem outer_tail : ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ T q : ℝ, s₀ ≤ T → 0 < q → ∃ K lam₀ S : ℝ, 0 < K ∧
    0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ,
    MeasurableSet J → 0 < volume J →
    (∀ E ∈ J, s₀ * lam ^ 2 ≤ sg * E - shiftedEdge lam ∧ sg * E - shiftedEdge lam ≤ T * lam ^ 2) →
    ∀ X : Space, X.SideGE (S / lam) →
      X.IntensityTail (invDisorder lam) J (fun _ r => K < lam * r) q := by
  obtain ⟨s₀, c, C, hs, hc, hC, h⟩ := outer_radius_le
  obtain ⟨r₁, c₁, C₁, -, hc₁, -, h₁⟩ := space_local_density
  refine ⟨s₀, hs, fun T q hT hq => ?_⟩
  have hs0 : 0 < Real.sqrt s₀ := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ Real.sqrt s₀ := Real.one_le_sqrt.2 hs
  obtain ⟨a, ha⟩ : ∃ a, a = c₁ * Real.exp (-(C₁ * T ^ 2)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hA : 0 < C * (1 + s₀) ^ C := mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
  -- the threshold of the radius, of order `T²`
  obtain ⟨K, hK, hK20⟩ :
      ∃ K : ℝ, C * (1 + s₀) ^ C * Real.exp (-(c * K)) ≤ q * a ∧ 20 ≤ K := by
    have h1 : Filter.Tendsto (fun K : ℝ => C * (1 + s₀) ^ C * Real.exp (-(c * K))) Filter.atTop
        (nhds (C * (1 + s₀) ^ C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop hc)).const_mul _
    rw [mul_zero] at h1
    exact ((h1.eventually (ge_mem_nhds (mul_pos hq ha0))).and
      (Filter.eventually_ge_atTop 20)).exists
  refine ⟨2 * K, min (1 / 4) (Real.sqrt s₀)⁻¹, max 1000 r₁, by linarith,
    lt_min (by norm_num) (inv_pos.2 hs0), fun lam hl hl' sg hsg J hJ hv hE X hX => ?_⟩
  have hl4 := hl'.trans (min_le_left _ _)
  have hls : lam * Real.sqrt s₀ ≤ 1 := by
    have := hl'.trans (min_le_right _ _)
    rwa [← one_div, le_div_iff₀ hs0] at this
  have hL : (scaleLen lam s₀ : ℝ) * lam ≤ 2 := by
    have h1 : 1 / (lam * Real.sqrt s₀) ≤ 1 / lam :=
      one_div_le_one_div_of_le hl (le_mul_of_one_le_right hl.le hs1)
    have h2 := (Nat.ceil_lt_add_one (show 0 ≤ 1 / (lam * Real.sqrt s₀) by positivity)).le
    have h3 : (scaleLen lam s₀ : ℝ) ≤ 1 / lam + 1 := h2.trans (by linarith)
    calc (scaleLen lam s₀ : ℝ) * lam ≤ (1 / lam + 1) * lam := by gcongr
      _ = 1 + lam := by field_simp
      _ ≤ 2 := by linarith
  have h2 := h lam s₀ hl le_rfl hls sg hsg J hJ
    (fun E hEJ => by rw [mul_comm]; exact (hE E hEJ).1) X
    (outer_side hX (by
      rw [le_div_iff₀ hl, mul_assoc]
      exact (by linarith : (500 : ℝ) * _ ≤ 1000).trans (le_max_left _ _))) K hK20
  have h3 := (h₁ sg lam T hsg hl hl4 (hs.trans hT) J hJ (fun E hEJ => by
    obtain ⟨g1, g2⟩ := hE E hEJ
    rw [abs_of_nonneg (le_trans (by positivity) g1)]
    exact g2) X (outer_side hX (div_le_div_of_nonneg_right (le_max_right _ _) hl.le))).1
  refine (X.intensityTail_iff (inv_pos.2 (pow_pos hl 2)) hJ hv
    (F := fun _ r => 2 * K < lam * r) fun r => MeasurableSet.const _).2 ?_
  have h4 : X.intensity (invDisorder lam) J (Space.ind fun _ r => 2 * K < lam * r) ≤
      X.intensity (invDisorder lam) J (Space.ind fun _ r => K * scaleLen lam s₀ < r) := by
    refine outer_intensity_mono X _ _ fun _ r hr => ?_
    have h5 : K * (scaleLen lam s₀ * lam) ≤ K * 2 := by gcongr
    nlinarith
  refine h4.trans (h2.trans (le_trans ?_ (mul_le_mul_right h3 (ENNReal.ofReal q))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hq.le, ← ha]
  gcongr

end AndersonEdge
