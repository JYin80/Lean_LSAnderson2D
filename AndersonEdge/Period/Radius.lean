module

public import AndersonEdge.Count.Mass
public import AndersonEdge.Count.PlaneTally
public import AndersonEdge.Count.Radius
public import AndersonEdge.Count.TorusTally
public import AndersonEdge.Period.Corr

/-!
# The radius from pairs of blocks

The second line of (10.4) [disp:two-cuts:4]: a state of large radius has two distant blocks,
§10.5 [ss:two-cuts:5]. The average is over the balls `Q_x` themselves.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Balls in a lattice -/

section Balls

variable {ι : Type*} {d : ι → ι → ℕ} {ρ n : ℕ} {ψ : ι → ℂ} {b : ι → ℝ}

/-- The part of a summable mass on any set of sites is summable. -/
private theorem radius_summable (hs : Summable fun y => ‖ψ y‖ ^ 2) (p : ι → Prop)
    [DecidablePred p] : Summable fun y => if p y then ‖ψ y‖ ^ 2 else 0 := by
  refine hs.of_nonneg_of_le (fun y => ?_) fun y => ?_ <;> split_ifs <;> first | positivity | rfl

/-- The square of the norm on a ball is the sum of the masses of its sites. -/
private theorem radius_block_sq (hs : Summable fun y => ‖ψ y‖ ^ 2)
    (hb : ∀ y, b y = Real.sqrt (∑' z, if d z y ≤ ρ then ‖ψ z‖ ^ 2 else 0)) (y : ι) :
    ENNReal.ofReal (b y ^ 2) = ∑' z, if d z y ≤ ρ then ENNReal.ofReal (‖ψ z‖ ^ 2) else 0 := by
  have h0 : ∀ z, 0 ≤ if d z y ≤ ρ then ‖ψ z‖ ^ 2 else 0 := fun z => by split_ifs <;> positivity
  rw [hb, Real.sq_sqrt (tsum_nonneg h0), ENNReal.ofReal_tsum_of_nonneg h0 (radius_summable hs _)]
  refine tsum_congr fun z => ?_
  split_ifs <;> simp

/-- The norm of a unit vector on a ball is at most one. -/
private theorem radius_block_le (hs : Summable fun y => ‖ψ y‖ ^ 2) (h1 : ∑' y, ‖ψ y‖ ^ 2 = 1)
    (hb : ∀ y, b y = Real.sqrt (∑' z, if d z y ≤ ρ then ‖ψ z‖ ^ 2 else 0)) (y : ι) :
    0 ≤ b y ∧ b y ≤ 1 := by
  rw [hb]
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 ?_⟩
  rw [← h1]
  refine (radius_summable hs _).tsum_le_tsum (fun z => ?_) hs
  split_ifs
  · exact le_rfl
  · positivity

/-- The masses of all balls of `n` sites add up to at least `n`. -/
private theorem radius_mass (hn : ∀ w, (n : ℝ≥0∞) ≤ ∑' y, if d w y ≤ ρ then 1 else 0)
    (hs : Summable fun y => ‖ψ y‖ ^ 2) (h1 : ∑' y, ‖ψ y‖ ^ 2 = 1)
    (hb : ∀ y, b y = Real.sqrt (∑' z, if d z y ≤ ρ then ‖ψ z‖ ^ 2 else 0)) :
    (n : ℝ≥0∞) ≤ ∑' y, ENNReal.ofReal (b y ^ 2) := by
  simp only [radius_block_sq hs hb]
  rw [tsum_comm]
  calc (n : ℝ≥0∞) = ∑' z, ENNReal.ofReal (‖ψ z‖ ^ 2) * n := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs, h1,
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := tsum_le_tsum fun z => by
        refine (mul_le_mul_right (hn z) _).trans ?_
        rw [← ENNReal.tsum_mul_left]
        refine (tsum_congr fun y => ?_).le
        split_ifs <;> simp

/-- If the ball of radius `R` about `x` has less than half of the mass, the mass on a small ball
about `x` is bounded by the pairs with a distant ball, §10.5 [ss:two-cuts:5]. Each site of the
outside is counted by the centres of the balls that contain it. -/
private theorem radius_core (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hn : ∀ w, (n : ℝ≥0∞) ≤ ∑' y, if d w y ≤ ρ then 1 else 0)
    (hs : Summable fun y => ‖ψ y‖ ^ 2) (h1 : ∑' y, ‖ψ y‖ ^ 2 = 1)
    (hb : ∀ y, b y = Real.sqrt (∑' z, if d z y ≤ ρ then ‖ψ z‖ ^ 2 else 0)) {R : ℝ} {x : ι}
    (hR : ∑' y, (if (d y x : ℝ) ≤ R then ‖ψ y‖ ^ 2 else 0) < 1 / 2) :
    ENNReal.ofReal (n * b x ^ 2) ≤
      2 * ∑' y, if R < d x y + ρ then ENNReal.ofReal (b x * b y) else 0 := by
  have hbd := radius_block_le hs h1 hb
  -- the mass outside the ball of radius `R`
  have hfar : (1 : ℝ≥0∞) ≤ 2 * ∑' w, if R < d x w then ENNReal.ofReal (‖ψ w‖ ^ 2) else 0 := by
    have h2 : (1 : ℝ) ≤ 2 * ∑' w, if R < d x w then ‖ψ w‖ ^ 2 else 0 := by
      have h3 : ∑' y, ‖ψ y‖ ^ 2 = (∑' y, if (d y x : ℝ) ≤ R then ‖ψ y‖ ^ 2 else 0) +
          ∑' w, if R < d x w then ‖ψ w‖ ^ 2 else 0 := by
        rw [← (radius_summable hs _).tsum_add (radius_summable hs _)]
        refine tsum_congr fun y => ?_
        rw [hsymm x y]
        by_cases h : (d y x : ℝ) ≤ R
        · simp [h, not_lt.2 h]
        · simp [h, not_le.1 h]
      linarith
    have h4 := ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_tsum_of_nonneg (fun w => by split_ifs <;> positivity)
        (radius_summable hs _)] at h4
    refine h4.trans_eq (congrArg _ (tsum_congr fun w => ?_))
    split_ifs <;> simp
  have hcount : (n : ℝ≥0∞) ≤
      2 * ∑' y, if R < d x y + ρ then ENNReal.ofReal (b y ^ 2) else 0 := by
    calc (n : ℝ≥0∞) = 1 * n := (one_mul _).symm
      _ ≤ (2 * ∑' w, if R < d x w then ENNReal.ofReal (‖ψ w‖ ^ 2) else 0) * n := by gcongr
      _ = 2 * ∑' w, (if R < d x w then ENNReal.ofReal (‖ψ w‖ ^ 2) else 0) * n := by
          rw [mul_assoc, ENNReal.tsum_mul_right]
      _ ≤ 2 * ∑' w, ∑' y, (if R < d x w then ENNReal.ofReal (‖ψ w‖ ^ 2) else 0) *
            (if d w y ≤ ρ then 1 else 0) := by
          refine mul_le_mul_right (tsum_le_tsum fun w => ?_) _
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul_right (hn w) _
      _ = 2 * ∑' y, ∑' w, (if R < d x w then ENNReal.ofReal (‖ψ w‖ ^ 2) else 0) *
            (if d w y ≤ ρ then 1 else 0) := by rw [tsum_comm]
      _ ≤ _ := by
          refine mul_le_mul_right (tsum_le_tsum fun y => ?_) _
          split_ifs with h
          · rw [radius_block_sq hs hb]
            refine tsum_le_tsum fun w => ?_
            split_ifs <;> simp
          · refine (tsum_eq_zero_iff.2 fun w => ?_).le
            by_cases h2 : d w y ≤ ρ
            · have h3 : ¬R < d x w := fun h3 => h (h3.trans_le (by
                have h4 := htri x y w
                rw [hsymm y w] at h4
                exact_mod_cast h4.trans (by omega)))
              simp [h3]
            · simp [h2]
  calc ENNReal.ofReal (n * b x ^ 2) = ENNReal.ofReal (b x ^ 2) * n := by
        rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (b x ^ 2) *
          (2 * ∑' y, if R < d x y + ρ then ENNReal.ofReal (b y ^ 2) else 0) := by gcongr
    _ = 2 * ∑' y, ENNReal.ofReal (b x ^ 2) *
          (if R < d x y + ρ then ENNReal.ofReal (b y ^ 2) else 0) := by
        rw [ENNReal.tsum_mul_left]; ring
    _ ≤ _ := by
        refine mul_le_mul_right (tsum_le_tsum fun y => ?_) _
        split_ifs
        · rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 := mul_nonneg (hbd x).1 (hbd y).1
          have h3 := mul_le_mul (hbd x).2 (hbd y).2 (hbd y).1 zero_le_one
          nlinarith
        · simp

end Balls

section Torus

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the representative of the difference. -/
private theorem radius_cyclic (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem radius_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem radius_tri (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [radius_cyclic]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- A ball of radius `ρ` on a torus of side at least `2 ρ + 1` has at least `(2 ρ + 1)²` sites. -/
private theorem radius_card {ρ : ℕ} (hρ : 2 * ρ + 1 ≤ l) (w : Site l) :
    (((2 * ρ + 1) ^ 2 : ℕ) : ℝ≥0∞) ≤ ∑' y, if torusDist w y ≤ ρ then 1 else 0 := by
  have hnear : ∀ (a : ZMod l) (k : ℤ), k ∈ Finset.Icc (-(ρ : ℤ)) ρ →
      cyclicDist a (a + (k : ZMod l)) ≤ ρ ∧ ((k : ZMod l)).valMinAbs = k := by
    intro a k hk
    rw [Finset.mem_Icc] at hk
    have h1 : ((k : ZMod l)).valMinAbs = k :=
      (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
    refine ⟨?_, h1⟩
    have h2 : cyclicDist a (a + (k : ZMod l)) = cyclicDist (a + (k : ZMod l)) a := by
      simp only [cyclicDist, min_comm]
    rw [h2, radius_cyclic, add_sub_cancel_left, h1]
    omega
  let s := Finset.Icc (-(ρ : ℤ)) ρ ×ˢ Finset.Icc (-(ρ : ℤ)) ρ
  let F : ℤ × ℤ → Site l := fun k => (w.1 + (k.1 : ZMod l), w.2 + (k.2 : ZMod l))
  have hF : Set.InjOn F s := by
    intro p hp q hq h
    have hp := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    have hq := Finset.mem_product.1 (Finset.mem_coe.1 hq)
    simp only [F, Prod.mk.injEq, add_right_inj] at h
    refine Prod.ext ?_ ?_
    · rw [← (hnear 0 _ hp.1).2, h.1, (hnear 0 _ hq.1).2]
    · rw [← (hnear 0 _ hp.2).2, h.2, (hnear 0 _ hq.2).2]
  have hcard : s.card = (2 * ρ + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc, sq]
    have : ((ρ : ℤ) + 1 - -(ρ : ℤ)).toNat = 2 * ρ + 1 := by omega
    rw [this]
  classical
  rw [tsum_fintype, ← hcard, ← Finset.card_image_of_injOn hF, Finset.sum_boole]
  refine Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_)
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
  have hk := Finset.mem_product.1 hk
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (hnear _ _ hk.1).1 (hnear _ _ hk.2).1⟩

/-- The norm on a ball of a torus as a sum over all sites. -/
private theorem radius_torusBlock (ψ : Site l → ℂ) (ρ : ℕ) (y : Site l) :
    torusBlock ψ y ρ = Real.sqrt (∑' z, if torusDist z y ≤ ρ then ‖ψ z‖ ^ 2 else 0) := by
  rw [torusBlock, tsum_fintype]

/-- The bound of the mass on a ball by the pairs with a distant ball on a torus, for nonnegative
extended numbers, §10.5 [ss:two-cuts:5]. -/
private theorem radius_torus_pairs {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {R : ℝ}
    (hR : R < torusRadius ψ) (x : Site l) {ρ : ℕ} (hρ : 2 * ρ + 1 ≤ l) :
    ENNReal.ofReal (((2 * ρ + 1) ^ 2 : ℕ) * torusBlock ψ x ρ ^ 2) ≤
      2 * ∑' y, if R < torusDist x y + ρ then
        ENNReal.ofReal (torusBlock ψ x ρ * torusBlock ψ y ρ) else 0 := by
  refine radius_core (d := torusDist) (n := (2 * ρ + 1) ^ 2) radius_symm radius_tri
    (radius_card hρ) (ψ := ψ) (hasSum_fintype _).summable (by rw [tsum_fintype, hψ])
    (radius_torusBlock ψ ρ) ?_
  have h := (torusRadius_tests hψ R).2.1 hR
  rw [halfMassWithin, not_exists] at h
  rw [tsum_fintype]
  exact not_le.1 (h x)

end Torus

/-- A unit state on a torus with radius larger than `R`: the mass on a ball about `x` is bounded by
the pairs with a distant ball, §10.5 [ss:two-cuts:5]. -/
theorem torus_radius_pairs {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {R : ℝ}
    (hR : R < torusRadius ψ) (x : Site l) {ρ : ℕ} (hρ : 2 * ρ + 1 ≤ l) :
    (2 * (ρ : ℝ) + 1) ^ 2 * torusBlock ψ x ρ ^ 2 ≤
      2 * ∑ y, if R < torusDist x y + ρ then torusBlock ψ x ρ * torusBlock ψ y ρ else 0 := by
  have h := radius_torus_pairs hψ hR x hρ
  have h0 : ∀ y, 0 ≤ if R < torusDist x y + ρ then torusBlock ψ x ρ * torusBlock ψ y ρ else 0 :=
    fun y => by
      split_ifs
      · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · exact le_rfl
  have e : ∀ y, (if R < torusDist x y + ρ then
      ENNReal.ofReal (torusBlock ψ x ρ * torusBlock ψ y ρ) else 0) = ENNReal.ofReal
        (if R < torusDist x y + ρ then torusBlock ψ x ρ * torusBlock ψ y ρ else 0) := fun y => by
    split_ifs <;> simp
  rw [tsum_congr e, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun y _ => h0 y,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => h0 y))] at h
  push_cast at h
  exact h

section Plane

/-- The distance on the plane is symmetric. -/
private theorem radius_plane_symm (x y : Plane) : planeDist x y = planeDist y x := by
  simp only [planeDist]
  omega

/-- The triangle inequality on the plane. -/
private theorem radius_plane_tri (x y z : Plane) :
    planeDist x z ≤ planeDist x y + planeDist y z := by
  simp only [planeDist]
  omega

/-- A ball of radius `ρ` on the plane, as a product of intervals. -/
private theorem radius_plane_mem (w y : Plane) (ρ : ℕ) : planeDist y w ≤ ρ ↔
    y ∈ Finset.Icc (w.1 - ρ) (w.1 + ρ) ×ˢ Finset.Icc (w.2 - ρ) (w.2 + ρ) := by
  simp only [planeDist, Finset.mem_product, Finset.mem_Icc]
  omega

/-- A ball of radius `ρ` on the plane has `(2 ρ + 1)²` sites. -/
private theorem radius_plane_card (ρ : ℕ) (w : Plane) :
    (((2 * ρ + 1) ^ 2 : ℕ) : ℝ≥0∞) ≤ ∑' y, if planeDist w y ≤ ρ then 1 else 0 := by
  have hcard : (Finset.Icc (w.1 - ρ) (w.1 + ρ) ×ˢ Finset.Icc (w.2 - ρ) (w.2 + ρ)).card =
      (2 * ρ + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
    congr 1 <;> omega
  rw [← hcard, Finset.cast_card]
  refine le_trans (Finset.sum_le_sum fun y hy => ?_) (sum_le_tsum _)
  rw [ite_eq_left (by rw [radius_plane_symm]; exact (radius_plane_mem w y ρ).2 hy)]

/-- The masses of a unit vector on the plane are summable. -/
private theorem radius_plane_summable {ψ : Plane → ℂ} (h : IsUnitVec ψ) :
    Summable fun y => ‖ψ y‖ ^ 2 := by simpa using h.1.summable (by norm_num)

end Plane

/-- A unit state on the plane with radius larger than `R`: the mass on a ball about `x` is bounded
by the pairs with a distant ball, §10.5 [ss:two-cuts:5]. -/
theorem plane_radius_pairs {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) {R : ℝ} (hR : R < planeRadius ψ)
    (x : Plane) (ρ : ℕ) :
    ENNReal.ofReal ((2 * (ρ : ℝ) + 1) ^ 2 * planeBlock ψ x ρ ^ 2) ≤
      2 * ∑' y : Plane, if R < planeDist x y + ρ then
        ENNReal.ofReal (planeBlock ψ x ρ * planeBlock ψ y ρ) else 0 := by
  have h := (planeRadius_tests hψ R).2.1 hR
  rw [planeHalfMassWithin, not_exists] at h
  have h2 := radius_core (d := planeDist) (n := (2 * ρ + 1) ^ 2) radius_plane_symm
    radius_plane_tri (radius_plane_card ρ) (ψ := ψ) (radius_plane_summable hψ) hψ.2
    (b := fun y => planeBlock ψ y ρ) (fun _ => rfl) (not_le.1 (h x))
  push_cast at h2
  exact h2

/-! ### The sum over distant sites -/

/-- `∑_{k ∈ ℤ} e^{-t|k|} ≤ 2 (1 + 1/t)`. -/
private theorem radius_line {t : ℝ} (ht : 0 < t) :
    ∑' k : ℤ, ENNReal.ofReal (Real.exp (-(t * k.natAbs))) ≤ ENNReal.ofReal (2 * (1 + t⁻¹)) := by
  set q := Real.exp (-t) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have he : ∀ n : ℕ, Real.exp (-(t * n)) = q ^ n := fun n => by
    rw [hq, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hsum : ∑' n : ℕ, ENNReal.ofReal (q ^ n) = ENNReal.ofReal (1 - q)⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one hq0.le hq1), tsum_geometric_of_lt_one hq0.le hq1]
  have hbd : (1 - q)⁻¹ ≤ 1 + t⁻¹ := by
    have h1 : q * (1 + t) ≤ 1 := by
      have h2 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      calc q * (1 + t) ≤ q * Real.exp t := by gcongr
        _ = 1 := by rw [hq, ← Real.exp_add]; simp
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have h3 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
    have h4 : 0 < t⁻¹ := inv_pos.2 ht
    nlinarith [mul_le_mul_of_nonneg_left h1 h4.le]
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable]
  have e1 : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-(t * ((n : ℤ).natAbs : ℕ)))) =
      ENNReal.ofReal (q ^ n) := fun n => by rw [Int.natAbs_natCast, he]
  have e2 : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-(t * ((-((n : ℤ) + 1)).natAbs : ℕ)))) ≤
      ENNReal.ofReal (q ^ n) := fun n => by
    rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, he]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ n))
  rw [tsum_congr e1]
  refine (add_le_add_right (tsum_le_tsum e2) _).trans ?_
  have hp : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
  rw [hsum, ← ENNReal.ofReal_add hp hp]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `∑_{y ∈ ℤ²} e^{-a|y|/2} ≤ 128 (1 + a⁻²)`, end of §10.5 [ss:two-cuts:5]. -/
private theorem radius_plane_sum {a : ℝ} (ha : 0 < a) :
    ∑' y : Plane, ENNReal.ofReal (Real.exp (-(a * planeDist 0 y / 2))) ≤
      ENNReal.ofReal (128 * (1 + (a ^ 2)⁻¹)) := by
  have h4 : 0 < a / 4 := by positivity
  have hle : ∀ y : Plane, ENNReal.ofReal (Real.exp (-(a * planeDist 0 y / 2))) ≤
      ENNReal.ofReal (Real.exp (-(a / 4 * y.1.natAbs))) *
        ENNReal.ofReal (Real.exp (-(a / 4 * y.2.natAbs))) := fun y => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h : y.1.natAbs + y.2.natAbs ≤ 2 * planeDist 0 y := by
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero]
      omega
    have h' : (y.1.natAbs : ℝ) + y.2.natAbs ≤ 2 * planeDist 0 y := by exact_mod_cast h
    nlinarith
  refine (tsum_le_tsum hle).trans ?_
  rw [tsum_prod (f := fun i j : ℤ => ENNReal.ofReal (Real.exp (-(a / 4 * i.natAbs))) *
    ENNReal.ofReal (Real.exp (-(a / 4 * j.natAbs))))]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine (mul_le_mul' (radius_line h4) (radius_line h4)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (a / 4)⁻¹ = 4 * a⁻¹ := by rw [inv_div]; ring
  rw [e, ← inv_pow]
  nlinarith [sq_nonneg (4 * a⁻¹ - 1), sq_nonneg a⁻¹]

/-- One half of the rate is kept: from the sum with half of the rate to the sum over the distant
sites, end of §10.5 [ss:two-cuts:5]. -/
private theorem radius_half {ι : Type*} {d : ι → ℕ} {a R S : ℝ} (ha : 0 < a) (hS : 0 ≤ S)
    (h : ∑' y, ENNReal.ofReal (Real.exp (-(a * d y / 2))) ≤ ENNReal.ofReal S) :
    ∑' y, (if R < d y then ENNReal.ofReal (Real.exp (-(a * d y))) else 0) ≤
      ENNReal.ofReal (S * Real.exp (-(a * R / 2))) := by
  rw [ENNReal.ofReal_mul hS]
  refine le_trans ?_ (mul_le_mul_left h _)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun y => ?_
  split_ifs with hy
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    nlinarith
  · exact zero_le

/-- The sum of `e^{-a dist}` over the distant sites of the plane or of a torus, end of
§10.5 [ss:two-cuts:5]: one half of the rate is kept. -/
theorem exp_far_sum : ∃ C : ℝ, 0 < C ∧ ∀ a R : ℝ, 0 < a →
    (∑' y : Plane, (if R < planeDist 0 y then ENNReal.ofReal (Real.exp (-(a * planeDist 0 y)))
        else 0) ≤ ENNReal.ofReal (C * (1 + (a ^ 2)⁻¹) * Real.exp (-(a * R / 2)))) ∧
      ∀ (l : ℕ) [NeZero l] (x : Site l),
        ∑ y : Site l, (if R < torusDist x y then ENNReal.ofReal (Real.exp (-(a * torusDist x y)))
          else 0) ≤ ENNReal.ofReal (C * (1 + (a ^ 2)⁻¹) * Real.exp (-(a * R / 2))) := by
  refine ⟨128, by norm_num, fun a R ha => ⟨radius_half ha (by positivity) (radius_plane_sum ha),
    fun l _ x => ?_⟩⟩
  rw [← tsum_fintype (L := .unconditional _)]
  refine radius_half ha (by positivity) (le_trans ?_ (radius_plane_sum ha))
  -- the representative of the difference is injective and keeps the distance
  let r : Site l → Plane := fun y => ((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs)
  have hr : Function.Injective r := fun y z h => by
    simp only [r, Prod.mk.injEq] at h
    exact Prod.ext (sub_right_injective (ZMod.injective_valMinAbs h.1))
      (sub_right_injective (ZMod.injective_valMinAbs h.2))
  have hd : ∀ y, torusDist x y = planeDist 0 (r y) := fun y => by
    simp only [torusDist, radius_cyclic, planeDist, r, Prod.fst_zero, Prod.snd_zero, zero_sub,
      Int.natAbs_neg]
  simp only [hd]
  exact tsum_comp_le_tsum_of_injective hr fun z : Plane =>
    ENNReal.ofReal (Real.exp (-(a * planeDist 0 z / 2)))

/-! ### Sums over states -/

section States

variable {V ι : Type*} {P : ℝ → V → Prop}

/-- A sum over states of (2.4) [eq:intensity] is monotone and countably subadditive in the
weight. -/
private theorem radius_sum_le {c c' : ℝ≥0∞} {F : ℝ → V → ℝ≥0∞} {G : ι → ℝ → V → ℝ≥0∞}
    (h : ∀ e ψ, P e ψ → c * F e ψ ≤ c' * ∑' i, G i e ψ) :
    c * ∑' e, ⨆ (ψ : V) (_ : P e ψ), F e ψ ≤
      c' * ∑' i, ∑' e, ⨆ (ψ : V) (_ : P e ψ), G i e ψ := by
  rw [tsum_comm, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e => ?_
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun ψ hψ => (h e ψ hψ).trans ?_
  gcongr with i
  exact le_iSup₂_of_le ψ hψ le_rfl

/-- If each weight of (2.4) [eq:intensity] takes one value on the states at an energy, the sum over
states is countably additive in the weight. -/
private theorem radius_sum_eq {F : ℝ → V → ℝ≥0∞} {G : ι → ℝ → V → ℝ≥0∞}
    (h : ∀ e ψ φ, P e ψ → P e φ → ∀ i, G i e φ = G i e ψ)
    (hF : ∀ e ψ, P e ψ → ∑' i, G i e ψ = F e ψ) :
    ∑' i, ∑' e, ⨆ (ψ : V) (_ : P e ψ), G i e ψ = ∑' e, ⨆ (ψ : V) (_ : P e ψ), F e ψ := by
  rw [tsum_comm]
  refine tsum_congr fun e => ?_
  by_cases hex : ∃ ψ, P e ψ
  · obtain ⟨ψ, hψ⟩ := hex
    have hi : ∀ i, ⨆ (φ : V) (_ : P e φ), G i e φ = G i e ψ := fun i =>
      le_antisymm (iSup₂_le fun φ hφ => (h e ψ φ hψ hφ i).le) (le_iSup₂_of_le ψ hψ le_rfl)
    simp only [hi]
    refine le_antisymm (le_iSup₂_of_le ψ hψ (hF e ψ hψ).le) (iSup₂_le fun φ hφ => ?_)
    rw [← hF e φ hφ]
    exact (tsum_congr fun i => h e ψ φ hψ hφ i).le
  · have h0 : ∀ k : V → ℝ≥0∞, (⨆ (ψ : V) (_ : P e ψ), k ψ) = 0 := fun k =>
      nonpos_iff_eq_zero.1 (iSup₂_le fun ψ hψ => absurd ⟨ψ, hψ⟩ hex)
    simp only [h0, tsum_zero]

end States

/-! ### Invariance of the intensity on the plane -/

/-- Translating the sample translates the eigenvectors on the plane, as in §2.1 [sec:intro]. -/
private theorem radius_state_shift {M : ℝ} {ω : Plane → ℝ} {e : ℝ} {ψ : Plane → ℂ}
    (h : PlaneState M ω e ψ) (a : Plane) :
    PlaneState M (fun z => ω (z + a)) e fun y => ψ (y + a) := by
  have hm : Memℓp (fun y => ψ (y + a)) 2 := by
    refine memℓp_gen ?_
    have := (Equiv.addRight a).summable_iff.2 (h.1.1.summable (by norm_num))
    simpa [Function.comp_def] using this
  refine ⟨⟨hm, fun h0 => h.1.2.1 ?_, fun x => ?_⟩, hm,
    ((Equiv.addRight a).tsum_eq fun y => ‖ψ y‖ ^ 2).trans h.2.2⟩
  · funext y
    simpa using congrFun h0 (y - a)
  · have := h.1.2.2 (x + a)
    simp only [planeApply] at this ⊢
    rw [← this]
    simp only [add_right_comm x _ a, sub_add_eq_add_sub]

/-- The intensity of a mark on the plane, invariant under phases and translations, does not depend
on the site, as used after (6.1) [plane:transport]. -/
theorem planeSum_site {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {g : ℝ → (Plane → ℂ) → ℝ≥0∞} (hg : Measurable fun p : ℝ × (Plane → ℂ) => g p.1 p.2)
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ)
    (hsh : ∀ e ψ (a : Plane), g e (fun y => ψ (y + a)) = g e ψ) (x : Plane) :
    ∫⁻ ω, planeSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω ∂planeLaw =
      ∫⁻ ω, planeSum M J (fun e ψ => ‖ψ 0‖ₑ ^ 2 * g e ψ) ω ∂planeLaw := by
  have hT : MeasurePreserving (fun (ω : Plane → ℝ) (z : Plane) => ω (z + x)) planeLaw planeLaw :=
    Anderson2D.measurePreserving_planeShift x
  rw [← hT.lintegral_comp' (aemeasurable_planeSum hM 0 hJ hg hph)]
  refine lintegral_congr fun ω => ?_
  have hstate : ∀ e φ, PlaneState M (fun y => ω (y + x)) e (fun y => φ (y + x)) ↔
      PlaneState M ω e φ := fun e φ => by
    refine ⟨fun h => ?_, fun h => radius_state_shift h x⟩
    simpa using radius_state_shift h (-x)
  unfold planeSum
  refine tsum_congr fun e => ?_
  let E : (Plane → ℂ) ≃ (Plane → ℂ) := Equiv.arrowCongr (Equiv.addRight x).symm (Equiv.refl ℂ)
  conv_rhs => rw [← E.iSup_comp]
  refine iSup_congr fun φ => ?_
  have hE : E φ = fun y => φ (y + x) := rfl
  rw [hE]
  refine iSup_congr_Prop (and_congr_right fun _ => (hstate e φ).symm) fun _ => ?_
  simp only [hsh e φ x, zero_add]

/-! ### The intensity of a large radius -/

section Tail

/-- `λ L ≥ 1` for `L = ⌈1/λ⌉`, so `λ⁴` bounds the inverse square of the number of sites of a ball
of radius `10 L`. -/
private theorem radius_count {lam : ℝ} (h0 : 0 < lam) :
    1 ≤ lam ^ 4 * ((((2 * (10 * scaleLen lam 1) + 1) ^ 2 : ℕ) : ℝ) *
      (((2 * (10 * scaleLen lam 1) + 1) ^ 2 : ℕ) : ℝ)) := by
  have e : scaleLen lam 1 = ⌈1 / lam⌉₊ := by simp [scaleLen, formLen]
  have a := Nat.le_ceil (1 / lam)
  have hi : lam * (1 / lam) = 1 := by field_simp
  have c := mul_le_mul_of_nonneg_left a h0.le
  rw [hi, ← e] at c
  push_cast
  have h : (1 : ℝ) ≤ lam * (2 * (10 * (scaleLen lam 1 : ℝ)) + 1) := by nlinarith
  calc (1 : ℝ) ≤ (lam * (2 * (10 * (scaleLen lam 1 : ℝ)) + 1)) ^ 4 := one_le_pow₀ h
    _ = _ := by ring

/-- The last sum of §10.5 [ss:two-cuts:5]: the pairs at distance larger than `R - ρ`, with one
quarter of the rate kept. -/
private theorem radius_far {ι : Type*} {d : ι → ℕ} {C a A R : ℝ} {f : ℕ → ℝ≥0∞} {ρ d₁ : ℕ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (ha : 0 < a)
    (hf : ∀ n, d₁ ≤ n → f n ≤ ENNReal.ofReal (A * Real.exp (-(a * n)))) (hR : d₁ + 2 * ρ ≤ R)
    (h : ∑' y, (if R - ρ < d y then ENNReal.ofReal (Real.exp (-(a * d y))) else 0) ≤
      ENNReal.ofReal (C * (1 + (a ^ 2)⁻¹) * Real.exp (-(a * (R - ρ) / 2)))) (v : ℝ≥0∞) :
    ∑' y, (if R < d y + ρ then f (d y) * v else 0) ≤
      ENNReal.ofReal (C * A * (1 + (a ^ 2)⁻¹) * Real.exp (-(a * R / 4))) * v := by
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d₁ := Nat.cast_nonneg _
  calc _ ≤ ∑' y, ENNReal.ofReal A *
        (if R - ρ < d y then ENNReal.ofReal (Real.exp (-(a * d y))) else 0) * v := by
        refine tsum_le_tsum fun y => ?_
        by_cases hy : R < d y + ρ
        · have h1 : d₁ ≤ d y := by
            have : (d₁ : ℝ) ≤ d y := by linarith
            exact_mod_cast this
          rw [ite_eq_left hy, ite_eq_left (by linarith), ← ENNReal.ofReal_mul hA]
          exact mul_le_mul_left (hf _ h1) _
        · rw [ite_eq_right hy]
          exact zero_le
    _ = ENNReal.ofReal A *
        (∑' y, if R - ρ < d y then ENNReal.ofReal (Real.exp (-(a * d y))) else 0) * v := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal A *
        ENNReal.ofReal (C * (1 + (a ^ 2)⁻¹) * Real.exp (-(a * (R - ρ) / 2))) * v := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hA]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h1 : Real.exp (-(a * (R - ρ) / 2)) ≤ Real.exp (-(a * R / 4)) :=
          Real.exp_le_exp.2 (by nlinarith)
        calc _ = C * A * (1 + (a ^ 2)⁻¹) * Real.exp (-(a * (R - ρ) / 2)) := by ring
          _ ≤ _ := by gcongr

/-- The two inverse numbers of sites give the factor `λ⁴`, §10.5 [ss:two-cuts:5]. -/
private theorem radius_scale {lam K : ℝ} {n : ℕ} {v w : ℝ≥0∞}
    (hn : 1 ≤ lam ^ 4 * ((n : ℝ) * n)) (h : (n : ℝ≥0∞) * n * v ≤ 2 * (ENNReal.ofReal K * w)) :
    v ≤ ENNReal.ofReal (2 * lam ^ 4 * K) * w := by
  have h4 : 0 ≤ lam ^ 4 := by positivity
  calc v = ENNReal.ofReal 1 * v := by simp
    _ ≤ ENNReal.ofReal (lam ^ 4 * ((n : ℝ) * n)) * v := by gcongr
    _ = ENNReal.ofReal (lam ^ 4) * ((n : ℝ≥0∞) * n * v) := by
        rw [ENNReal.ofReal_mul h4, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          mul_assoc]
    _ ≤ ENNReal.ofReal (lam ^ 4) * (2 * (ENNReal.ofReal K * w)) := by gcongr
    _ = _ := by
        rw [show 2 * lam ^ 4 * K = lam ^ 4 * (2 * K) by ring, ENNReal.ofReal_mul h4,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-- The mean number of states of radius larger than `R` on a torus is bounded by the pairs of
distant blocks, §10.5 [ss:two-cuts:5]. -/
private theorem radius_torus_mean {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (R : ℝ) {ρ : ℕ} (hρ : 2 * ρ + 1 ≤ l) {f : ℕ → ℝ≥0∞} {v : ℝ≥0∞}
    (hf : ∀ x y : Site l, ∫⁻ V, torusSum M J (fun _ ψ => ENNReal.ofReal
      (torusBlock ψ x ρ * torusBlock ψ y ρ)) V ∂noiseLaw l ≤ f (torusDist x y) * v) :
    (((2 * ρ + 1) ^ 2 : ℕ) : ℝ≥0∞) * ((2 * ρ + 1) ^ 2 : ℕ) *
      ∫⁻ V, torusSum M J (fun e ψ => Space.ind (fun _ r => R < r) e (torusRadius ψ)) V
        ∂noiseLaw l ≤
      2 * ∑' x : Site l, ∑' y : Site l, if R < torusDist x y + ρ then f (torusDist x y) * v
        else 0 := by
  set n : ℕ := (2 * ρ + 1) ^ 2 with hn
  let G : Site l × Site l → ℝ → (Site l → ℂ) → ℝ≥0∞ := fun p _ ψ =>
    if R < torusDist p.1 p.2 + ρ then ENNReal.ofReal (torusBlock ψ p.1 ρ * torusBlock ψ p.2 ρ)
    else 0
  have hstate : ∀ V, (n : ℝ≥0∞) * n * torusSum M J
      (fun e ψ => Space.ind (fun _ r => R < r) e (torusRadius ψ)) V ≤
        2 * ∑' p, torusSum M J (G p) V := by
    intro V
    refine radius_sum_le fun e ψ hψ => ?_
    have hψ := hψ.2.2
    unfold Space.ind
    split_ifs with hr
    swap
    · simp
    have hs : Summable fun y => ‖ψ y‖ ^ 2 := (hasSum_fintype _).summable
    calc (n : ℝ≥0∞) * n * 1 ≤ n * ∑' x, ENNReal.ofReal (torusBlock ψ x ρ ^ 2) := by
          rw [mul_one]
          exact mul_le_mul_right (radius_mass (radius_card hρ) hs (by rw [tsum_fintype, hψ])
            (radius_torusBlock ψ ρ)) _
      _ = ∑' x, ENNReal.ofReal (n * torusBlock ψ x ρ ^ 2) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ∑' x, 2 * ∑' y, G (x, y) e ψ :=
          tsum_le_tsum fun x => radius_torus_pairs hψ hr x hρ
      _ = 2 * ∑' p, G p e ψ := by
          rw [ENNReal.tsum_mul_left, tsum_prod' (f := fun p => G p e ψ)]
  have hzero : ∀ V, torusSum (l := l) M J (fun _ _ => 0) V = 0 := fun V => by simp [torusSum]
  have hbl : ∀ (ψ : Site l → ℂ) (y : Site l), torusBlock ψ y ρ = vecOn ψ (tball y ρ) :=
    fun ψ y => by rw [torusBlock, vecOn, tball, Finset.sum_filter]
  have hmeas : ∀ p, AEMeasurable (torusSum M J (G p)) (noiseLaw l) := fun p => by
    by_cases hp : R < torusDist p.1 p.2 + ρ
    · simp only [G, hp, ite_true, hbl]
      exact torusSum_block_aemeasurable hM hJ (tball p.1 ρ) (tball p.2 ρ)
        (g := fun q => ENNReal.ofReal (q.1 * q.2)) (by fun_prop)
    · simp only [G, hp, ite_false]
      exact (aemeasurable_const (b := 0)).congr (.of_forall fun V => (hzero V).symm)
  calc _ = ∫⁻ V, (n : ℝ≥0∞) * n * torusSum M J
        (fun e ψ => Space.ind (fun _ r => R < r) e (torusRadius ψ)) V ∂noiseLaw l :=
        (lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.natCast_ne_top _))).symm
    _ ≤ ∫⁻ V, 2 * ∑' p, torusSum M J (G p) V ∂noiseLaw l := lintegral_mono hstate
    _ = 2 * ∑' p, ∫⁻ V, torusSum M J (G p) V ∂noiseLaw l := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_tsum hmeas]
    _ ≤ 2 * ∑' p : Site l × Site l, if R < torusDist p.1 p.2 + ρ then f (torusDist p.1 p.2) * v
          else 0 := by
        refine mul_le_mul_right (tsum_le_tsum fun p => ?_) _
        by_cases hp : R < torusDist p.1 p.2 + ρ
        · simp only [G, hp, ite_true]
          exact hf _ _
        · simp only [G, hp, ite_false, hzero, lintegral_zero, le_refl]
    _ = _ := by rw [tsum_prod' (f := fun p : Site l × Site l =>
          if R < torusDist p.1 p.2 + ρ then f (torusDist p.1 p.2) * v else 0)]

/-- The norm on a ball of the plane does not depend on the phase. -/
private theorem radius_planeBlock_smul (ψ : Plane → ℂ) {c : ℂ} (hc : ‖c‖ = 1) (y : Plane) (ρ : ℕ) :
    planeBlock (c • ψ) y ρ = planeBlock ψ y ρ := by
  simp only [planeBlock, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

/-- The norm on a ball of the plane is a Borel function of the vector. -/
private theorem radius_planeBlock_measurable (y : Plane) (ρ : ℕ) :
    Measurable fun ψ : Plane → ℂ => planeBlock ψ y ρ := by
  have h : ∀ ψ : Plane → ℂ, planeBlock ψ y ρ = Real.sqrt (∑ z ∈ Finset.Icc (y.1 - (ρ : ℤ))
      (y.1 + ρ) ×ˢ Finset.Icc (y.2 - (ρ : ℤ)) (y.2 + ρ), ‖ψ z‖ ^ 2) := fun ψ => by
    rw [planeBlock, tsum_eq_sum fun z hz => ite_eq_right fun h => hz ((radius_plane_mem y z ρ).1 h)]
    exact congrArg _ (Finset.sum_congr rfl fun z hz =>
      ite_eq_left ((radius_plane_mem y z ρ).2 hz))
  simp only [h]
  fun_prop

/-- Two states at a simple energy differ by a phase, as in (2.4) [eq:intensity]. -/
private theorem radius_phase {M : ℝ} {ω : Plane → ℝ} (hS : SimpleOn M ω Set.univ) {e : ℝ}
    {ψ φ : Plane → ℂ} (hψ : PlaneState M ω e ψ) (hφ : PlaneState M ω e φ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  obtain ⟨c, rfl⟩ := hS e trivial ψ φ hψ.1 hφ.1
  have h1 := hφ.2.2
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, tsum_mul_left, hψ.2.2, mul_one] at h1
  exact ⟨c, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1, rfl⟩

/-- The sums over states on the plane weighted by the mass at a site of a ball add up to the sum
weighted by the mass on the ball, which is therefore almost everywhere measurable. -/
private theorem radius_plane_ball {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) (ρ : ℕ)
    {g : ℝ → (Plane → ℂ) → ℝ≥0∞} (hg : Measurable fun p : ℝ × (Plane → ℂ) => g p.1 p.2)
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    (∀ x, AEMeasurable (planeSum M J fun e ψ =>
      ‖ψ x‖ₑ ^ 2 * if planeDist x 0 ≤ ρ then g e ψ else 0) planeLaw) ∧
    (∀ᵐ ω ∂planeLaw, ∑' x, planeSum M J
      (fun e ψ => ‖ψ x‖ₑ ^ 2 * if planeDist x 0 ≤ ρ then g e ψ else 0) ω =
        planeSum M J (fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ) ω) ∧
    AEMeasurable (planeSum M J fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ)
      planeLaw := by
  have h1 : ∀ x : Plane, AEMeasurable (planeSum M J fun e ψ =>
      ‖ψ x‖ₑ ^ 2 * if planeDist x 0 ≤ ρ then g e ψ else 0) planeLaw := fun x => by
    refine aemeasurable_planeSum hM x hJ (g := fun e ψ => if planeDist x 0 ≤ ρ then g e ψ else 0)
      ?_ fun e ψ c hc => by rw [hph e ψ c hc]
    split_ifs
    · exact hg
    · exact measurable_const
  have h2 : ∀ᵐ ω ∂planeLaw, ∑' x, planeSum M J
      (fun e ψ => ‖ψ x‖ₑ ^ 2 * if planeDist x 0 ≤ ρ then g e ψ else 0) ω =
        planeSum M J (fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ) ω := by
    filter_upwards [Anderson2D.ae_simpleOn_univ hM] with ω hω
    refine radius_sum_eq (fun e ψ φ hψ hφ x => ?_) fun e ψ hψ => ?_
    · obtain ⟨c, hc, rfl⟩ := radius_phase hω hψ.2 hφ.2
      have h3 : ‖(c • ψ) x‖ₑ = ‖ψ x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
      rw [h3, hph e ψ c hc]
    · rw [radius_block_sq (d := planeDist) (b := fun y => planeBlock ψ y ρ)
        (radius_plane_summable hψ.2.2) (fun _ => rfl), ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      split_ifs <;> simp
  refine ⟨h1, h2, ?_⟩
  exact (AEMeasurable.tsum h1).congr (h2.mono fun ω hω => by simpa using hω)

/-- The intensity of the states of radius larger than `R` on the plane is bounded by the pairs of
distant blocks, §10.5 [ss:two-cuts:5]. -/
private theorem radius_plane_mean {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) (R : ℝ)
    {ρ : ℕ} {f : ℕ → ℝ≥0∞} {v : ℝ≥0∞}
    (hf : ∀ y : Plane, ∫⁻ ω, planeSum M J (fun _ ψ => ENNReal.ofReal
      (planeBlock ψ 0 ρ * planeBlock ψ y ρ)) ω ∂planeLaw ≤ f (planeDist 0 y) * v) :
    (((2 * ρ + 1) ^ 2 : ℕ) : ℝ≥0∞) * ((2 * ρ + 1) ^ 2 : ℕ) *
      Space.plane.intensity M J (Space.ind fun _ r => R < r) ≤
      2 * ∑' y : Plane, if R < planeDist 0 y + ρ then f (planeDist 0 y) * v else 0 := by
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
  have hzero : ∀ ω, planeSum M J (fun _ _ => 0) ω = 0 := fun ω => by simp [planeSum]
  obtain ⟨hm, he, -⟩ := radius_plane_ball hM hJ ρ hg hph
  -- the average over the ball about the origin
  have hav : (n : ℝ≥0∞) * Space.plane.intensity M J (Space.ind fun _ r => R < r) ≤
      ∫⁻ ω, planeSum M J (fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ) ω
        ∂planeLaw := by
    rw [← lintegral_congr_ae he, lintegral_tsum hm]
    refine (mul_le_mul_left (radius_plane_card ρ 0) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun x => ?_
    rw [radius_plane_symm 0 x]
    split_ifs
    · rw [one_mul]
      exact (planeSum_site hM hJ hg hph hsh x).ge
    · simp
  let G : Plane → ℝ → (Plane → ℂ) → ℝ≥0∞ := fun y _ ψ =>
    if R < planeDist 0 y + ρ then ENNReal.ofReal (planeBlock ψ 0 ρ * planeBlock ψ y ρ) else 0
  have hstate : ∀ ω, (n : ℝ≥0∞) *
      planeSum M J (fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ) ω ≤
        2 * ∑' y, planeSum M J (G y) ω := by
    intro ω
    refine radius_sum_le fun e ψ hψ => ?_
    simp only [g, Space.ind]
    split_ifs with hr
    swap
    · simp
    have h := plane_radius_pairs hψ.2.2 hr 0 ρ
    rw [mul_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hn]
    push_cast
    exact h
  have hpair : ∀ (y : Plane) (ψ : Plane → ℂ),
      ENNReal.ofReal (planeBlock ψ 0 ρ * planeBlock ψ y ρ) =
        ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) *
          ENNReal.ofReal (planeBlock ψ y ρ / planeBlock ψ 0 ρ) := fun y ψ => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    by_cases h0 : planeBlock ψ 0 ρ = 0
    · simp [h0]
    · congr 1
      field_simp
  have hmeas : ∀ y, AEMeasurable (planeSum M J (G y)) planeLaw := fun y => by
    by_cases hy : R < planeDist 0 y + ρ
    · simp only [G, hy, ite_true, hpair]
      refine (radius_plane_ball hM hJ ρ (g := fun _ ψ =>
        ENNReal.ofReal (planeBlock ψ y ρ / planeBlock ψ 0 ρ)) ?_ fun e ψ c hc => ?_).2.2
      · exact (((radius_planeBlock_measurable y ρ).comp measurable_snd).div
          ((radius_planeBlock_measurable 0 ρ).comp measurable_snd)).ennreal_ofReal
      · rw [radius_planeBlock_smul ψ hc, radius_planeBlock_smul ψ hc]
    · simp only [G, hy, ite_false]
      exact (aemeasurable_const (b := 0)).congr (.of_forall fun ω => (hzero ω).symm)
  calc _ ≤ (n : ℝ≥0∞) * ∫⁻ ω, planeSum M J
        (fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ) ω ∂planeLaw := by
        rw [mul_assoc]
        exact mul_le_mul_right hav _
    _ = ∫⁻ ω, (n : ℝ≥0∞) * planeSum M J
        (fun e ψ => ENNReal.ofReal (planeBlock ψ 0 ρ ^ 2) * g e ψ) ω ∂planeLaw :=
        (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)).symm
    _ ≤ ∫⁻ ω, 2 * ∑' y, planeSum M J (G y) ω ∂planeLaw := lintegral_mono hstate
    _ = 2 * ∑' y, ∫⁻ ω, planeSum M J (G y) ω ∂planeLaw := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_tsum hmeas]
    _ ≤ _ := by
        refine mul_le_mul_right (tsum_le_tsum fun y => ?_) _
        by_cases hy : R < planeDist 0 y + ρ
        · simp only [G, hy, ite_true]
          exact hf y
        · simp only [G, hy, ite_false, hzero, lintegral_zero, le_refl]

end Tail

/-- The second line of (10.4) [disp:two-cuts:4] from a bound of the pairs with rate `a` per site,
on tori and on the plane; on the plane the states in the window are localized. The factor `λ⁴` is
the inverse square of the number of sites of a ball. -/
theorem radius_tail : ∃ C : ℝ, 0 < C ∧ ∀ (X : Space) (sg lam : ℝ), IsEdgeSign sg → 0 < lam →
    lam ≤ 1 / 4 → X.SideGE (40 * scaleLen lam 1) → ∀ J : Set ℝ, MeasurableSet J →
    (X = Space.plane → PlaneLocalized (invDisorder lam) (branchSet sg lam J)) →
    ∀ f : ℕ → ℝ≥0∞, X.PairLe sg lam J f → ∀ (d₁ : ℕ) (A a : ℝ), 0 ≤ A → 0 < a →
    (∀ d, d₁ ≤ d → f d ≤ ENNReal.ofReal (A * Real.exp (-(a * d)))) →
    ∀ R : ℝ, d₁ + 20 * scaleLen lam 1 ≤ R →
      X.intensity (invDisorder lam) (branchSet sg lam J) (Space.ind fun _ r => R < r) ≤
        ENNReal.ofReal (C * lam ^ 4 * A * (1 + (a ^ 2)⁻¹) * Real.exp (-(a * R / 4))) *
          volume J := by
  obtain ⟨C, hC, H⟩ := exp_far_sum
  refine ⟨2 * C, by positivity, ?_⟩
  intro X sg lam hsg h0 h1 hX J hJ _ f hf d₁ A a hA ha hfa R hR
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hJ' := (measurableSet_branchSet_iff hsg h0 J).2 hJ
  have hL : 1 ≤ scaleLen lam 1 := by
    have : 0 < ⌈1 / lam⌉₊ := Nat.ceil_pos.2 (by positivity)
    simpa [scaleLen, formLen] using this
  have hR' : (d₁ : ℝ) + 2 * (10 * scaleLen lam 1 : ℕ) ≤ R := by
    push_cast
    linarith
  have key := radius_scale (lam := lam) (w := volume J)
    (K := C * A * (1 + (a ^ 2)⁻¹) * Real.exp (-(a * R / 4))) (radius_count h0)
    (v := X.intensity (invDisorder lam) (branchSet sg lam J) (Space.ind fun _ r => R < r)) ?_
  · refine key.trans_eq ?_
    congr 2
    ring
  cases X with
  | plane =>
    refine (radius_plane_mean hM hJ' R (hf 0)).trans (mul_le_mul_right ?_ _)
    exact radius_far hC.le hA ha hfa hR' (H a _ ha).1 _
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    have hside : 2 * (10 * scaleLen lam 1) + 1 ≤ l := by
      have h2 : ((40 * scaleLen lam 1 : ℕ) : ℝ) ≤ l := by
        push_cast
        exact hX
      have h3 : 40 * scaleLen lam 1 ≤ l := by exact_mod_cast h2
      omega
    have hl0 : (l : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hl.ne')
    have hlt : (l : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top l)
    have hcard : ∑' _ : Site l, (1 : ℝ≥0∞) = (l : ℝ≥0∞) ^ 2 := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
      simp
    have hmean := radius_torus_mean hM hJ' R hside hf
    change _ * (_ / (l : ℝ≥0∞) ^ 2) ≤ _
    rw [← mul_div_assoc]
    refine ENNReal.div_le_of_le_mul (hmean.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← hcard, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x => ?_
    rw [mul_one]
    refine radius_far hC.le hA ha hfa hR' ?_ _
    rw [tsum_fintype]
    exact (H a _ ha).2 l x

end AndersonEdge
