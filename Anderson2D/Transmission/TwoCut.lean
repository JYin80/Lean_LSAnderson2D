module

public import Anderson2D.Transmission.ProbeRemoval
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# The two-cut step

From the decay (46.15) of the fractional moments of the resolvent on the reference torus to their
exponential decay on tori of every side, by two cut resolvent identities and the fractional
moment bounds (46.17) and (46.19).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open Matrix

noncomputable section

namespace Anderson2D.Transmission

/-! ### Torus geometry -/

section Geometry

variable {L : ℕ} [NeZero L]

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private lemma twoCut_cyclicDist_eq (x y : ZMod L) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private lemma twoCut_valMinAbs_add_le (a : ZMod L) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two L (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The cyclic distance is symmetric. -/
private lemma twoCut_cyclicDist_comm (a b : ZMod L) : cyclicDist a b = cyclicDist b a := by
  rw [twoCut_cyclicDist_eq, twoCut_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The triangle inequality for the cyclic distance. -/
private lemma twoCut_cyclicDist_triangle (a b c : ZMod L) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [twoCut_cyclicDist_eq, twoCut_cyclicDist_eq, twoCut_cyclicDist_eq]
  have h := twoCut_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The cyclic distance of a point to itself vanishes. -/
private lemma twoCut_cyclicDist_self (a : ZMod L) : cyclicDist a a = 0 := by
  rw [twoCut_cyclicDist_eq, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero]

/-- A step by an integer `k` has cyclic length at most `|k|`. -/
private lemma twoCut_cyclicDist_add_int (a : ZMod L) (k : ℤ) :
    cyclicDist a (a + k) ≤ k.natAbs := by
  rw [twoCut_cyclicDist_eq, sub_add_cancel_left, ← Int.cast_neg]
  have h := twoCut_valMinAbs_add_le (0 : ZMod L) (-k)
  rw [zero_add, ZMod.valMinAbs_zero, Int.natAbs_zero, Int.natAbs_neg] at h
  omega

/-- The torus distance is symmetric. -/
private lemma twoCut_torusDist_comm (x y : Site L) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, twoCut_cyclicDist_comm x.1, twoCut_cyclicDist_comm x.2]

/-- The triangle inequality for the torus distance. -/
private lemma twoCut_torusDist_triangle (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := twoCut_cyclicDist_triangle x.1 y.1 z.1
  have h2 := twoCut_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- A nonzero hopping entry joins two sites at one of the four directed steps. -/
private lemma twoCut_hopping_ne_zero {w z : Site L} (h : hopping L w z ≠ 0) :
    z = w + (1, 0) ∨ z = w - (1, 0) ∨ z = w + (0, 1) ∨ z = w - (0, 1) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  exact h (by simp [hopping, h1, h2, h3, h4])

omit [NeZero L] in
/-- The coordinates of the four directed steps, as integer steps on each factor. -/
private lemma twoCut_step_coords {w z : Site L}
    (h : z = w + (1, 0) ∨ z = w - (1, 0) ∨ z = w + (0, 1) ∨ z = w - (0, 1)) :
    ∃ k₁ k₂ : ℤ, k₁.natAbs + k₂.natAbs = 1 ∧ z.1 = w.1 + k₁ ∧ z.2 = w.2 + k₂ := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨1, 0, rfl, by simp, by simp⟩
  · exact ⟨-1, 0, rfl, by simp [sub_eq_add_neg], by simp⟩
  · exact ⟨0, 1, rfl, by simp, by simp⟩
  · exact ⟨0, -1, rfl, by simp, by simp [sub_eq_add_neg]⟩

/-- A nonzero hopping entry joins two sites at torus distance at most one. -/
private lemma twoCut_torusDist_le_one_of_hopping {w z : Site L} (h : hopping L w z ≠ 0) :
    torusDist w z ≤ 1 := by
  obtain ⟨k₁, k₂, hk, h1, h2⟩ := twoCut_step_coords (twoCut_hopping_ne_zero h)
  have e1 := twoCut_cyclicDist_add_int w.1 k₁
  have e2 := twoCut_cyclicDist_add_int w.2 k₂
  rw [← h1] at e1
  rw [← h2] at e2
  simp only [torusDist]
  omega

/-- The closed torus ball of radius `r` about `x`. -/
def twoCut_ball (x : Site L) (r : ℕ) : Finset (Site L) :=
  Finset.univ.filter fun z => torusDist x z ≤ r

/-- Membership in the torus ball. -/
private lemma twoCut_mem_ball {x z : Site L} {r : ℕ} :
    z ∈ twoCut_ball x r ↔ torusDist x z ≤ r := by
  simp [twoCut_ball]

/-- The sites of the ball with one coordinate at extreme distance `r`. -/
def twoCut_rim (x : Site L) (r : ℕ) : Finset (Site L) :=
  (twoCut_ball x r).filter fun w => cyclicDist x.1 w.1 = r ∨ cyclicDist x.2 w.2 = r

/-- A ball site that is joined by a nonzero hopping entry to a site outside the ball lies on
the rim. -/
private lemma twoCut_mem_rim {x w z : Site L} {r : ℕ} (hw : w ∈ twoCut_ball x r)
    (hz : z ∉ twoCut_ball x r) (h : hopping L w z ≠ 0) : w ∈ twoCut_rim x r := by
  obtain ⟨k₁, k₂, hk, h1, h2⟩ := twoCut_step_coords (twoCut_hopping_ne_zero h)
  have e1 := twoCut_cyclicDist_add_int w.1 k₁
  have e2 := twoCut_cyclicDist_add_int w.2 k₂
  rw [← h1] at e1
  rw [← h2] at e2
  have t1 := twoCut_cyclicDist_triangle x.1 w.1 z.1
  have t2 := twoCut_cyclicDist_triangle x.2 w.2 z.2
  rw [twoCut_mem_ball] at hw hz
  simp only [twoCut_rim, Finset.mem_filter, twoCut_mem_ball]
  simp only [torusDist] at hw hz
  refine ⟨by simp only [torusDist]; omega, by omega⟩

/-- At most `2r + 1` residues lie within cyclic distance `r` of a given residue. -/
private lemma twoCut_card_cyclic (a : ZMod L) (r : ℕ) {s : Finset (ZMod L)}
    (hs : ∀ b ∈ s, cyclicDist a b ≤ r) : s.card ≤ 2 * r + 1 := by
  have h := Finset.card_le_card_of_injOn (fun b => (a - b).valMinAbs)
    (t := Finset.Icc (-(r : ℤ)) r) (fun b hb => by
      have := hs b hb
      rw [twoCut_cyclicDist_eq] at this
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega)
    (fun b _ c _ hbc => by simpa using hbc)
  rw [Int.card_Icc] at h
  omega

/-- The rim of a ball of radius `r` has at most `4(2r + 1)` sites. -/
private lemma twoCut_card_rim (x : Site L) (r : ℕ) : (twoCut_rim x r).card ≤ 4 * (2 * r + 1) := by
  have hsub : twoCut_rim x r ⊆ (twoCut_ball x r).filter (fun w => cyclicDist x.1 w.1 = r) ∪
      (twoCut_ball x r).filter (fun w => cyclicDist x.2 w.2 = r) := by
    intro w hw
    simp only [twoCut_rim, Finset.mem_filter] at hw
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hpair : ∀ (s : Finset (ZMod L × ZMod L)) (f g : ZMod L × ZMod L → ZMod L),
      Set.InjOn (fun w => (f w, g w)) s → (∀ w ∈ s, cyclicDist (f x) (f w) = r) →
      (∀ w ∈ s, cyclicDist (g x) (g w) ≤ r) → s.card ≤ 2 * (2 * r + 1) := by
    intro s f g hinj hf hg
    have h := Finset.card_le_card_of_injOn (fun w => (f w, g w))
      (t := (s.image f) ×ˢ (s.image g)) (fun w hw => by
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_image]
        exact ⟨⟨w, hw, rfl⟩, ⟨w, hw, rfl⟩⟩) hinj
    rw [Finset.card_product] at h
    have h1 : (s.image f).card ≤ 2 := by
      have hsub : s.image f ⊆ {f x + (r : ZMod L), f x - (r : ZMod L)} := by
        intro b hb
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
        have := hf w hw
        rw [twoCut_cyclicDist_eq] at this
        have hv : (f x - f w).valMinAbs = r ∨ (f x - f w).valMinAbs = -r := by omega
        have hc := ZMod.coe_valMinAbs (f x - f w)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hv with hv | hv
        · right
          rw [hv] at hc
          push_cast at hc
          linear_combination hc
        · left
          rw [hv] at hc
          push_cast at hc
          linear_combination hc
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have h2 : (s.image g).card ≤ 2 * r + 1 :=
      twoCut_card_cyclic (g x) r fun b hb => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
        exact hg w hw
    calc s.card ≤ (s.image f).card * (s.image g).card := h
      _ ≤ 2 * (2 * r + 1) := Nat.mul_le_mul h1 h2
  have hA := hpair ((twoCut_ball x r).filter (fun w => cyclicDist x.1 w.1 = r)) Prod.fst Prod.snd
    (fun w _ w' _ h => by simpa using h) (fun w hw => (Finset.mem_filter.1 hw).2)
    (fun w hw => by
      have := (Finset.mem_filter.1 hw).1
      rw [twoCut_mem_ball] at this
      simp only [torusDist] at this
      omega)
  have hB := hpair ((twoCut_ball x r).filter (fun w => cyclicDist x.2 w.2 = r)) Prod.snd Prod.fst
    (fun w _ w' _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1) (fun w hw => (Finset.mem_filter.1 hw).2)
    (fun w hw => by
      have := (Finset.mem_filter.1 hw).1
      rw [twoCut_mem_ball] at this
      simp only [torusDist] at this
      omega)
  calc (twoCut_rim x r).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 * (2 * r + 1) + 2 * (2 * r + 1) := add_le_add hA hB
    _ = 4 * (2 * r + 1) := by ring

/-- Every row of the hopping matrix has entrywise norm sum at most four. -/
private lemma twoCut_hopping_row (w : Site L) : ∑ z, ‖hopping L w z‖ ≤ 4 := by
  have hind : ∀ c : Site L, ∑ z : Site L, ‖(if z = c then (1 : ℂ) else 0)‖ = 1 := by
    intro c
    simp [apply_ite norm]
  have hle : ∀ z, ‖hopping L w z‖ ≤ ‖(if z = w + (1, 0) then (1 : ℂ) else 0)‖ +
      ‖(if z = w - (1, 0) then (1 : ℂ) else 0)‖ + ‖(if z = w + (0, 1) then (1 : ℂ) else 0)‖ +
      ‖(if z = w - (0, 1) then (1 : ℂ) else 0)‖ := by
    intro z
    simp only [hopping, Matrix.of_apply]
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact norm_add_le _ _
  refine (Finset.sum_le_sum fun z _ => hle z).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, hind]
  norm_num

/-- The number of bonds leaving a ball of radius `r`, counted with the hopping multiplicities,
is at most `16(2r + 1)`. -/
private lemma twoCut_bond_count (x : Site L) (r : ℕ) :
    ∑ w ∈ twoCut_ball x r, ∑ z ∈ (twoCut_ball x r)ᶜ, ‖hopping L w z‖ ≤ 16 * (2 * r + 1) := by
  have hsub : twoCut_rim x r ⊆ twoCut_ball x r := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub fun w hw hwr => Finset.sum_eq_zero fun z hz => by
    by_contra hne
    exact hwr (twoCut_mem_rim hw (Finset.mem_compl.1 hz) (norm_ne_zero_iff.1 hne))]
  calc ∑ w ∈ twoCut_rim x r, ∑ z ∈ (twoCut_ball x r)ᶜ, ‖hopping L w z‖
      ≤ ∑ w ∈ twoCut_rim x r, (4 : ℝ) := Finset.sum_le_sum fun w _ =>
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => norm_nonneg _).trans (twoCut_hopping_row w)
    _ = 4 * (twoCut_rim x r).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 16 * (2 * r + 1) := by
      have := twoCut_card_rim x r
      have : (4 : ℝ) * (twoCut_rim x r).card ≤ 4 * (4 * (2 * r + 1) : ℕ) := by
        gcongr
      push_cast at this
      linarith

/-- The hopping matrix has symmetric entrywise norms. -/
private lemma twoCut_norm_hopping_comm (w z : Site L) : ‖hopping L w z‖ = ‖hopping L z w‖ := by
  rw [← hopping_isHermitian.apply z w, norm_star]

/-- The bonds entering a ball of radius `r` are counted by the same bound. -/
private lemma twoCut_bond_count' (x : Site L) (r : ℕ) :
    ∑ w ∈ (twoCut_ball x r)ᶜ, ∑ z ∈ twoCut_ball x r, ‖hopping L w z‖ ≤ 16 * (2 * r + 1) := by
  rw [Finset.sum_comm]
  simp_rw [twoCut_norm_hopping_comm _ _]
  exact twoCut_bond_count x r

end Geometry

/-! ### The lift of a ball to the reference torus -/

section Lift

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- An integer of absolute value less than half the modulus is its own least-absolute-value
representative. -/
private lemma twoCut_valMinAbs_intCast {n : ℕ} [NeZero n] (k : ℤ) (h : 2 * k.natAbs < n) :
    ((k : ZMod n)).valMinAbs = k := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- Two integers at distance less than the modulus are equal as soon as they are congruent. -/
private lemma twoCut_intCast_eq_iff {n : ℕ} (u v : ℤ) (h : (u - v).natAbs < n) :
    (u : ZMod n) = v ↔ u = v := by
  refine ⟨fun huv => ?_, fun huv => by rw [huv]⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at huv
  have := Int.eq_zero_of_abs_lt_dvd huv (by rw [Int.abs_eq_natAbs]; omega)
  omega

/-- The cyclic distance from a centre, through the representative of the difference. -/
private lemma twoCut_cyclicDist_eq' (c a : ZMod L) :
    cyclicDist c a = (a - c).valMinAbs.natAbs := by
  rw [twoCut_cyclicDist_comm, twoCut_cyclicDist_eq]

omit [NeZero L] [NeZero N] in
/-- The lift of the sites near `i` on the side-`L` torus to the side-`N` torus: the
least-absolute-value coordinates relative to `i`, read modulo `N`. -/
def twoCut_lift (N : ℕ) (i z : Site L) : Site N :=
  (((z.1 - i.1).valMinAbs : ℤ), ((z.2 - i.2).valMinAbs : ℤ))

/-- The least-absolute-value coordinates of a lifted site near the centre. -/
private lemma twoCut_lift_valMinAbs {i z : Site L} {R : ℕ} (hz : torusDist i z ≤ R)
    (hR : 2 * R < N) :
    ((twoCut_lift N i z).1.valMinAbs = (z.1 - i.1).valMinAbs) ∧
      ((twoCut_lift N i z).2.valMinAbs = (z.2 - i.2).valMinAbs) := by
  simp only [torusDist, twoCut_cyclicDist_eq'] at hz
  exact ⟨twoCut_valMinAbs_intCast _ (by omega), twoCut_valMinAbs_intCast _ (by omega)⟩

/-- The lift keeps the distance to the centre. -/
private lemma twoCut_torusDist_lift {i z : Site L} {R : ℕ} (hz : torusDist i z ≤ R)
    (hR : 2 * R < N) : torusDist (0 : Site N) (twoCut_lift N i z) = torusDist i z := by
  obtain ⟨h1, h2⟩ := twoCut_lift_valMinAbs hz hR
  simp only [torusDist, twoCut_cyclicDist_eq', Prod.fst_zero, Prod.snd_zero, sub_zero, h1, h2]

/-- The lift is injective on the ball of radius `R` when `2R < N`. -/
private lemma twoCut_lift_injOn {i : Site L} {R : ℕ} (hR : 2 * R < N) :
    Set.InjOn (twoCut_lift N i) (twoCut_ball i R) := by
  intro z hz z' hz' h
  rw [Finset.mem_coe, twoCut_mem_ball] at hz hz'
  obtain ⟨a1, a2⟩ := twoCut_lift_valMinAbs hz hR
  obtain ⟨b1, b2⟩ := twoCut_lift_valMinAbs hz' hR
  rw [h] at a1 a2
  rw [a1, ZMod.valMinAbs_inj, sub_left_inj] at b1
  rw [a2, ZMod.valMinAbs_inj, sub_left_inj] at b2
  exact Prod.ext b1 b2

/-- Every site of the ball of radius `r` about the origin of the side-`N` torus is the lift of a
site of the ball of radius `r` about `i`, when `2r < L`. -/
private lemma twoCut_lift_surj {i : Site L} {r : ℕ} (hr : 2 * r < L) {p : Site N}
    (hp : torusDist (0 : Site N) p ≤ r) :
    ∃ z ∈ twoCut_ball i r, twoCut_lift N i z = p := by
  have hp' := hp
  simp only [torusDist, twoCut_cyclicDist_eq', Prod.fst_zero, Prod.snd_zero, sub_zero] at hp'
  have e1 : ((p.1.valMinAbs : ZMod L)).valMinAbs = p.1.valMinAbs :=
    twoCut_valMinAbs_intCast _ (by omega)
  have e2 : ((p.2.valMinAbs : ZMod L)).valMinAbs = p.2.valMinAbs :=
    twoCut_valMinAbs_intCast _ (by omega)
  refine ⟨i + ((p.1.valMinAbs : ZMod L), (p.2.valMinAbs : ZMod L)), ?_, ?_⟩
  · rw [twoCut_mem_ball]
    simp only [torusDist, twoCut_cyclicDist_eq', Prod.fst_add, Prod.snd_add,
      add_sub_cancel_left, e1, e2]
    omega
  · change ((((i.1 + _) - i.1).valMinAbs : ZMod N), (((i.2 + _) - i.2).valMinAbs : ZMod N)) = p
    rw [add_sub_cancel_left, add_sub_cancel_left, e1, e2, ZMod.coe_valMinAbs,
      ZMod.coe_valMinAbs]

/-- The lift maps the ball of radius `r` about `i` onto the ball of radius `r` about the
origin, when `2r < N` and `2r < L`. -/
private lemma twoCut_image_lift {i : Site L} {r : ℕ} (hRN : 2 * r < N) (hRL : 2 * r < L) :
    (twoCut_ball i r).image (twoCut_lift N i) = twoCut_ball (0 : Site N) r := by
  ext p
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [twoCut_mem_ball] at hz ⊢
    rw [twoCut_torusDist_lift hz hRN]
    exact hz
  · intro hp
    exact twoCut_lift_surj hRL ((twoCut_mem_ball).1 hp)

omit [NeZero L] [NeZero N] in
/-- One coordinate of a lattice step near the centre is read the same way on both tori. -/
private lemma twoCut_coord_step (c a b : ZMod L) (k : ℤ) {R : ℕ}
    (ha : (a - c).valMinAbs.natAbs ≤ R) (hb : (b - c).valMinAbs.natAbs ≤ R) (hk : k.natAbs ≤ 1)
    (hN : 2 * R + 1 < N) (hL : 2 * R + 1 < L) :
    b = a + k ↔ (((b - c).valMinAbs : ℤ) : ZMod N) = (((a - c).valMinAbs : ℤ) : ZMod N) + k := by
  have e1 : b = a + k ↔ (((b - c).valMinAbs : ℤ) : ZMod L) =
      (((a - c).valMinAbs + k : ℤ) : ZMod L) := by
    push_cast [ZMod.coe_valMinAbs]
    constructor
    · intro h
      rw [h]
      ring
    · intro h
      linear_combination h
  rw [e1, twoCut_intCast_eq_iff _ _ (by omega), ← Int.cast_add,
    twoCut_intCast_eq_iff _ _ (by omega)]

/-- The hopping matrix as a sum over the four integer steps. -/
private lemma twoCut_hopping_eq (L : ℕ) [NeZero L] (w z : Site L) :
    hopping L w z =
      (if z = w + (((1 : ℤ) : ZMod L), ((0 : ℤ) : ZMod L)) then 1 else 0) +
      (if z = w + (((-1 : ℤ) : ZMod L), ((0 : ℤ) : ZMod L)) then 1 else 0) +
      (if z = w + (((0 : ℤ) : ZMod L), ((1 : ℤ) : ZMod L)) then 1 else 0) +
      (if z = w + (((0 : ℤ) : ZMod L), ((-1 : ℤ) : ZMod L)) then 1 else 0) := by
  have h1 : w - (1, 0) = w + (((-1 : ℤ) : ZMod L), ((0 : ℤ) : ZMod L)) := by
    ext <;> simp [sub_eq_add_neg]
  have h2 : w - (0, 1) = w + (((0 : ℤ) : ZMod L), ((-1 : ℤ) : ZMod L)) := by
    ext <;> simp [sub_eq_add_neg]
  simp only [hopping, Matrix.of_apply, h1, h2, Int.cast_one, Int.cast_zero]

/-- The lift preserves the hopping matrix on the ball of radius `R` when `2R + 1 < N ≤ L`. -/
private lemma twoCut_hopping_lift {i w z : Site L} {R : ℕ} (hw : torusDist i w ≤ R)
    (hz : torusDist i z ≤ R) (hN : 2 * R + 1 < N) (hNL : N ≤ L) :
    hopping L w z = hopping N (twoCut_lift N i w) (twoCut_lift N i z) := by
  simp only [torusDist, twoCut_cyclicDist_eq'] at hw hz
  have key : ∀ k₁ k₂ : ℤ, k₁.natAbs ≤ 1 → k₂.natAbs ≤ 1 →
      (z = w + ((k₁ : ZMod L), (k₂ : ZMod L)) ↔
        twoCut_lift N i z = twoCut_lift N i w + ((k₁ : ZMod N), (k₂ : ZMod N))) := by
    intro k₁ k₂ h₁ h₂
    rw [Prod.ext_iff, Prod.ext_iff]
    simp only [Prod.fst_add, Prod.snd_add, twoCut_lift]
    rw [twoCut_coord_step i.1 w.1 z.1 k₁ (R := R) (by omega) (by omega) h₁ hN (by omega),
      twoCut_coord_step i.2 w.2 z.2 k₂ (R := R) (by omega) (by omega) h₂ hN (by omega)]
  rw [twoCut_hopping_eq L, twoCut_hopping_eq N]
  simp only [key 1 0 (by norm_num) (by norm_num), key (-1) 0 (by norm_num) (by norm_num),
    key 0 1 (by norm_num) (by norm_num), key 0 (-1) (by norm_num) (by norm_num)]

end Lift

/-! ### The pencil entries -/

section PencilEntries

variable {L : ℕ} [NeZero L]

/-- An entry of the pencil: hopping off the diagonal, potential minus energy on it. -/
private lemma twoCut_pencil_apply (M E : ℝ) (ω : Site L → ℝ) (w z : Site L) :
    pencil M E ω w z =
      hopping L w z + if w = z then ((ω w / Real.sqrt M : ℝ) : ℂ) - E else 0 := by
  by_cases h : w = z
  · subst h
    simp [pencil, hamiltonian]
    ring
  · simp [pencil, hamiltonian, h]

/-- Off the diagonal, the pencil is the hopping matrix. -/
private lemma twoCut_pencil_apply_ne (M E : ℝ) (ω : Site L → ℝ) {w z : Site L} (h : w ≠ z) :
    pencil M E ω w z = hopping L w z := by
  simp [twoCut_pencil_apply, h]

/-- The hopping entries are natural numbers. -/
private lemma twoCut_hopping_natCast (w z : Site L) : ∃ n : ℕ, hopping L w z = n :=
  ⟨(if z = w + (1, 0) then 1 else 0) + (if z = w - (1, 0) then 1 else 0) +
    (if z = w + (0, 1) then 1 else 0) + (if z = w - (0, 1) then 1 else 0), by
    simp only [hopping, Matrix.of_apply]
    push_cast
    rfl⟩

/-- The `s`-th power of a hopping entry is at most the entry, for `0 < s ≤ 1`. -/
private lemma twoCut_enorm_hopping_rpow_le (w z : Site L) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ‖hopping L w z‖ₑ ^ s ≤ ‖hopping L w z‖ₑ := by
  obtain ⟨n, hn⟩ := twoCut_hopping_natCast w z
  rw [hn]
  have he : ‖(n : ℂ)‖ₑ = n := by
    rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
  rw [he]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [ENNReal.zero_rpow_of_pos hs0]
  · calc (n : ENNReal) ^ s ≤ (n : ENNReal) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) hs1
      _ = n := ENNReal.rpow_one _

/-- The hopping matrix is symmetric. -/
private lemma twoCut_hopping_symm (w z : Site L) : hopping L w z = hopping L z w := by
  obtain ⟨n, hn⟩ := twoCut_hopping_natCast z w
  rw [← hopping_isHermitian.apply w z, hn, star_natCast]

/-- The pencil is a symmetric matrix. -/
private lemma twoCut_pencil_transpose (M E : ℝ) (ω : Site L → ℝ) :
    (pencil M E ω)ᵀ = pencil M E ω := by
  ext w z
  rw [Matrix.transpose_apply, twoCut_pencil_apply, twoCut_pencil_apply, twoCut_hopping_symm]
  by_cases h : z = w
  · subst h
    rfl
  · simp [h, Ne.symm h]

/-- The inverse of the pencil is symmetric. -/
private lemma twoCut_inv_symm (M E : ℝ) (ω : Site L → ℝ) (w z : Site L) :
    (pencil M E ω)⁻¹ w z = (pencil M E ω)⁻¹ z w := by
  conv_lhs => rw [← twoCut_pencil_transpose M E ω, ← Matrix.transpose_nonsing_inv]
  rfl

/-- Every entry of the inverse of the pencil is a measurable function of the potential. -/
private lemma twoCut_measurable_resolvent (M E : ℝ) (x y : Site L) :
    Measurable fun ω : Site L → ℝ => (pencil M E ω)⁻¹ x y := by
  have hc : Continuous fun ω : Site L → ℝ => pencil M E ω := by
    unfold pencil hamiltonian
    refine (continuous_const.add (Continuous.matrix_diagonal ?_)).sub continuous_const
    exact continuous_pi fun z => Complex.continuous_ofReal.comp (by fun_prop)
  have heq : (fun ω : Site L → ℝ => (pencil M E ω)⁻¹ x y) =
      fun ω => (pencil M E ω).det⁻¹ * (pencil M E ω).adjugate x y := by
    funext ω
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [heq]
  exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem x y).measurable

/-- The `s`-th power of the modulus of an entry of the inverse of the pencil, read through a
measurable map of configurations, is measurable. -/
private lemma twoCut_measurable_entry {X : Type*} [MeasurableSpace X] {f : X → Site L → ℝ}
    (hf : Measurable f) (M E s : ℝ) (x y : Site L) :
    Measurable fun ξ => ‖(pencil M E (f ξ))⁻¹ x y‖ₑ ^ s :=
  ((twoCut_measurable_resolvent M E x y).comp hf).eNorm.pow_const s

end PencilEntries

/-! ### The cut resolvent identity -/

/-- The cut resolvent identity behind (46.18) [eq:KC21]: if `H` and `H'` are invertible and
agree on a set `B` through a map `ι` injective on `B`, then for `i ∈ B` and `j ∉ B` the entry
`H⁻¹_{ji}` is a sum over the bonds that leave `B` of products of entries of `H⁻¹`, `H` or `H'`,
and `H'⁻¹`. -/
private lemma twoCut_cut_identity {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (H : Matrix α α ℂ) (H' : Matrix β β ℂ) (hH : IsUnit H.det)
    (hH' : IsUnit H'.det) (B : Finset α) (ι : α → β) (hinj : Set.InjOn ι B)
    (hagree : ∀ w ∈ B, ∀ z ∈ B, H w z = H' (ι w) (ι z)) {i j : α} (hi : i ∈ B) (hj : j ∉ B) :
    H⁻¹ j i = (∑ w ∈ B, ∑ p ∈ (B.image ι)ᶜ, H⁻¹ j w * H' (ι w) p * H'⁻¹ p (ι i)) -
      ∑ w ∈ Bᶜ, ∑ z ∈ B, H⁻¹ j w * H w z * H'⁻¹ (ι z) (ι i) := by
  set φ : α → ℂ := fun z => if z ∈ B then H'⁻¹ (ι z) (ι i) else 0 with hφ
  have hmv : H⁻¹ *ᵥ (H *ᵥ φ) = φ := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hH, Matrix.one_mulVec]
  have hψ : ∀ v, (H *ᵥ φ) v = ∑ z ∈ B, H v z * H'⁻¹ (ι z) (ι i) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, hφ, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hψB : ∀ v ∈ B, (H *ᵥ φ) v =
      (if v = i then 1 else 0) - ∑ p ∈ (B.image ι)ᶜ, H' (ι v) p * H'⁻¹ p (ι i) := by
    intro v hv
    rw [hψ v]
    have e1 : ∑ z ∈ B, H v z * H'⁻¹ (ι z) (ι i) =
        ∑ p ∈ B.image ι, H' (ι v) p * H'⁻¹ p (ι i) := by
      rw [Finset.sum_image fun x hx y hy h => hinj hx hy h]
      exact Finset.sum_congr rfl fun z hz => by rw [hagree v hv z hz]
    have e2 : (∑ p ∈ B.image ι, H' (ι v) p * H'⁻¹ p (ι i)) +
        ∑ p ∈ (B.image ι)ᶜ, H' (ι v) p * H'⁻¹ p (ι i) = (H' * H'⁻¹) (ι v) (ι i) := by
      rw [Finset.sum_add_sum_compl, Matrix.mul_apply]
    rw [Matrix.mul_nonsing_inv H' hH', Matrix.one_apply] at e2
    have e3 : (ι v = ι i) ↔ v = i := ⟨fun h => hinj hv hi h, fun h => h ▸ rfl⟩
    simp only [e3] at e2
    rw [e1]
    linear_combination e2
  have hsum : ∑ v, H⁻¹ j v * (H *ᵥ φ) v = 0 := by
    have := congrFun hmv j
    simp only [hφ, hj, ↓reduceIte] at this
    rw [← this]
    rfl
  have hB : ∑ v ∈ B, H⁻¹ j v * (H *ᵥ φ) v = H⁻¹ j i -
      ∑ w ∈ B, ∑ p ∈ (B.image ι)ᶜ, H⁻¹ j w * H' (ι w) p * H'⁻¹ p (ι i) := by
    rw [Finset.sum_congr rfl fun v hv => by rw [hψB v hv]]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hi, ↓reduceIte, Finset.mul_sum, mul_assoc]
  have hBc : ∑ v ∈ Bᶜ, H⁻¹ j v * (H *ᵥ φ) v =
      ∑ w ∈ Bᶜ, ∑ z ∈ B, H⁻¹ j w * H w z * H'⁻¹ (ι z) (ι i) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hψ v, Finset.mul_sum]
    simp only [mul_assoc]
  rw [← Finset.sum_add_sum_compl B, hB, hBc] at hsum
  linear_combination hsum

/-! ### Product Gaussian laws -/

section Gaussian

/-- Independent standard Gaussian coordinates, read through an injective map of the index sets,
are again independent standard Gaussian coordinates. -/
private lemma twoCut_mp_comp {α β : Type*} [Fintype α] [Fintype β] (σ : α → β)
    (hσ : Function.Injective σ) :
    MeasurePreserving (fun x : β → ℝ => fun a => x (σ a))
      (Measure.pi fun _ : β => gaussianReal 0 1) (Measure.pi fun _ : α => gaussianReal 0 1) := by
  have hm : Measurable (fun x : β → ℝ => fun a => x (σ a)) :=
    Measurable.of_eval fun a => measurable_pi_apply (σ a)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : β → ℝ => fun a => x (σ a)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun b => {y : ℝ | ∀ a, σ a = b → y ∈ s a}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
    constructor
    · rintro h b a rfl
      exact h a
    · intro h a
      exact h (σ a) a rfl
  rw [hpre, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective σ hσ _ _ (fun b hb => ?_) (fun a => ?_)
  · have : {y : ℝ | ∀ a, σ a = b → y ∈ s a} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro a ha
      exact absurd ⟨a, ha⟩ hb
    rw [this, measure_univ]
  · congr 1
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h a' ha'
      rw [hσ ha']
      exact h
    · intro h
      exact h a rfl

/-- The configuration `x` with the coordinates at `a, b` replaced by `t 0, t 1`. -/
def twoCut_resample {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (a b : ι) (t : Fin 2 → ℝ) :
    ι → ℝ :=
  fun k => if k = a then t 0 else if k = b then t 1 else x k

/-- Resampling two coordinates preserves the law of independent standard Gaussian
coordinates. -/
private lemma twoCut_lintegral_resample {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι)
    {g : (ι → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ t, g (twoCut_resample x a b t) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫⁻ x, g x ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  let σ : ι → ι ⊕ Fin 2 := fun k => if k = a then Sum.inr 0 else if k = b then Sum.inr 1
    else Sum.inl k
  have hσ : Function.Injective σ := by
    intro k k' h
    simp only [σ] at h
    by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hk'a : k' = a <;>
      by_cases hk'b : k' = b <;> simp_all
  have hmp := (twoCut_mp_comp σ hσ).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ Fin 2 => gaussianReal 0 1))
  have hF : (fun p : (ι → ℝ) × (Fin 2 → ℝ) => twoCut_resample p.1 a b p.2) =
      (fun y : ι ⊕ Fin 2 → ℝ => fun k => y (σ k)) ∘
        (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ Fin 2 => ℝ).symm := by
    funext p k
    simp only [Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.sumPiEquivProdPi_symm_apply, σ, twoCut_resample]
    split_ifs <;> rfl
  rw [← hF] at hmp
  rw [← hmp.lintegral_comp hg]
  exact (lintegral_prod _ (hg.comp hmp.measurable).aemeasurable).symm

/-- Functions of the two blocks of coordinates of a configuration indexed by a sum type are
independent. -/
private lemma twoCut_lintegral_inl_inr {α β : Type*} [Fintype α] [Fintype β]
    {f : (α → ℝ) → ENNReal} {g : (β → ℝ) → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f (fun p => x (Sum.inl p)) * g (fun z => x (Sum.inr z))
        ∂(Measure.pi fun _ : α ⊕ β => gaussianReal 0 1) =
      (∫⁻ ω, f ω ∂(Measure.pi fun _ : α => gaussianReal 0 1)) *
        ∫⁻ ω, g ω ∂(Measure.pi fun _ : β => gaussianReal 0 1) := by
  have hmp := measurePreserving_sumPiEquivProdPi (fun _ : α ⊕ β => gaussianReal 0 1)
  rw [← lintegral_prod_mul hf.aemeasurable hg.aemeasurable,
    ← hmp.lintegral_comp (f := fun p => f p.1 * g p.2)
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd))]
  rfl

/-- Resampling one coordinate preserves the law of the potential. -/
private lemma twoCut_lintegral_update {L : ℕ} [NeZero L] (q : Site L)
    {g : (Site L → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ a, g (Function.update ω q a) ∂gaussianReal 0 1 ∂noiseLaw L =
      ∫⁻ ω, g ω ∂noiseLaw L := by
  rw [← lintegral_resampleTwo q q hg]
  refine lintegral_congr fun ω => ?_
  have hr : ∀ t : Fin 2 → ℝ, resampleTwo ω q q t = Function.update ω q (t 0) := by
    intro t
    funext z
    by_cases hz : z = q
    · subst hz
      simp [resampleTwo]
    · simp [resampleTwo, hz]
  simp only [hr]
  exact ((measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) 0).lintegral_comp
    (f := fun a => g (Function.update ω q a)) (hg.comp (measurable_update ω))).symm

end Gaussian

/-! ### One resampled site -/

section OneSite

variable {L : ℕ} [NeZero L]

/-- The determinant is affine in one row. -/
private lemma twoCut_det_updateRow_affine {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (q : n) (u v : n → ℂ) (t : ℂ) :
    (A.updateRow q (u + t • v)).det = (A.updateRow q u).det + t * (A.updateRow q v).det := by
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]

/-- As a function of the value of the potential at one site, every entry of the inverse of the
pencil is a ratio of two complex affine functions. -/
private lemma twoCut_ratio (M E : ℝ) (ω : Site L → ℝ) (q y x : Site L) :
    ∃ α β γ δ : ℂ, ∀ a : ℝ,
      (pencil M E (Function.update ω q a))⁻¹ y x = (α * a + β) / (γ * a + δ) := by
  set P := pencil M E (Function.update ω q 0) with hPdef
  set c : ℂ := (((Real.sqrt M)⁻¹ : ℝ) : ℂ) with hc
  have hP : ∀ a : ℝ, pencil M E (Function.update ω q a) =
      P.updateRow q (P q + ((a : ℂ) * c) • Pi.single q 1) := by
    intro a
    ext w z
    rw [Matrix.updateRow_apply]
    split_ifs with hw
    · subst hw
      simp only [hPdef, twoCut_pencil_apply, Function.update_self, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hz : z = w
      · subst hz
        simp only [↓reduceIte, hc]
        push_cast
        ring
      · simp [hz, Ne.symm hz]
    · simp [hPdef, twoCut_pencil_apply, Function.update_of_ne hw]
  have hdet : ∀ a : ℝ, (pencil M E (Function.update ω q a)).det =
      c * (P.updateRow q (Pi.single q 1)).det * a + P.det := by
    intro a
    rw [hP, twoCut_det_updateRow_affine, Matrix.updateRow_eq_self]
    ring
  have hadj : ∃ α β : ℂ, ∀ a : ℝ,
      (pencil M E (Function.update ω q a)).adjugate y x = α * a + β := by
    by_cases hx : x = q
    · subst hx
      refine ⟨0, (P.updateRow x (Pi.single y 1)).det, fun a => ?_⟩
      rw [Matrix.adjugate_apply, hP]
      have : (P.updateRow x (P x + ((a : ℂ) * c) • Pi.single x 1)).updateRow x
          (Pi.single y 1) = P.updateRow x (Pi.single y 1) := by
        ext i j
        simp only [Matrix.updateRow_apply]
        split_ifs <;> rfl
      rw [this]
      ring
    · refine ⟨c * ((P.updateRow x (Pi.single y 1)).updateRow q (Pi.single q 1)).det,
        ((P.updateRow x (Pi.single y 1)).updateRow q (P q)).det, fun a => ?_⟩
      rw [Matrix.adjugate_apply, hP, Matrix.updateRow_comm _ (Ne.symm hx),
        twoCut_det_updateRow_affine]
      ring
  obtain ⟨α, β, hαβ⟩ := hadj
  refine ⟨α, β, c * (P.updateRow q (Pi.single q 1)).det, P.det, fun a => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', hdet, hαβ, smul_eq_mul,
    div_eq_inv_mul]

/-- (46.19) [eq:KC20] at `s = 1/8` for a standard Gaussian variable, for every ratio of complex
affine functions, including a vanishing denominator. -/
private lemma twoCut_oneVar :
    ∃ C : ℝ, 0 < C ∧ ∀ α β γ δ : ℂ,
      (∫⁻ a, ‖(α * a + β) / (γ * a + δ)‖ₑ ^ (1 / 4 : ℝ) ∂gaussianReal 0 1) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C * ∫⁻ a, ‖(α * a + β) / (γ * a + δ)‖ₑ ^ (1 / 8 : ℝ) ∂gaussianReal 0 1 := by
  obtain ⟨C, hC, h⟩ := oneVar_comparison (s := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun α β γ δ => ?_⟩
  by_cases hγδ : γ = 0 ∧ δ = 0
  · obtain ⟨rfl, rfl⟩ := hγδ
    simp [ENNReal.zero_rpow_of_pos]
  have h1 := h 1 one_pos α β γ δ (by tauto)
  have hg : gaussianReal 0 (Real.toNNReal (1 : ℝ)⁻¹) = gaussianReal 0 1 := by simp
  rw [hg] at h1
  have he : ∀ (u : ℂ) (e : ℝ), 0 ≤ e → ENNReal.ofReal (‖u‖ ^ e) = ‖u‖ₑ ^ e := fun u e he => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he, ofReal_norm]
  simp only [he _ _ (by norm_num : (0 : ℝ) ≤ 2 * (1 / 8)),
    he _ _ (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h1
  norm_num at h1 ⊢
  exact h1

end OneSite

/-! ### One term of the double cut -/

section Term

/-- The Green moment written with the extended norm. -/
private lemma twoCut_greenMoment_eq {L : ℕ} [NeZero L] (M E : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (x y : Site L) :
    greenMoment M E s x y = ∫⁻ ω, ‖(pencil M E ω)⁻¹ y x‖ₑ ^ s ∂noiseLaw L := by
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs, ofReal_norm]

/-- The comparison (46.19) [eq:KC20] for an entry of the inverse of the pencil as a function of
the value of the potential at one site. -/
private lemma twoCut_oneVar_entry {C₀ : ℝ}
    (hone : ∀ α β γ δ : ℂ,
      (∫⁻ a, ‖(α * a + β) / (γ * a + δ)‖ₑ ^ (1 / 4 : ℝ) ∂gaussianReal 0 1) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C₀ * ∫⁻ a, ‖(α * a + β) / (γ * a + δ)‖ₑ ^ (1 / 8 : ℝ) ∂gaussianReal 0 1)
    {L : ℕ} [NeZero L] (M E : ℝ) (ω : Site L → ℝ) (q y x : Site L) :
    (∫⁻ a, (‖(pencil M E (Function.update ω q a))⁻¹ y x‖ₑ ^ (1 / 8 : ℝ)) ^ (2 : ℝ)
        ∂gaussianReal 0 1) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal C₀ * ∫⁻ a, ‖(pencil M E (Function.update ω q a))⁻¹ y x‖ₑ ^ (1 / 8 : ℝ)
        ∂gaussianReal 0 1 := by
  obtain ⟨α, β, γ, δ, h⟩ := twoCut_ratio M E ω q y x
  simp only [h, ← ENNReal.rpow_mul]
  norm_num
  exact hone α β γ δ

/-- One term of the double cut: conditioning on all but the two resampled values, Cauchy–Schwarz,
(46.17) [eq:KC18] at `v = 1/4` for the middle factor and (46.19) [eq:KC20] for the two outer
factors give `E[|G'_{bo}|^s |G_{cw}|^s |G''_{zj}|^s] ≤ K M^{1/16} E|G'_{bo}|^s E|G''_{zj}|^s`
at `s = 1/8`, for configurations glued from two independent families through an injective
map `σ` that reads `c` from the first family and `w` from the second. -/
private lemma twoCut_term :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 0 < M → ∀ (E : ℝ) {N l : ℕ} [NeZero N] [NeZero l]
      (σ : Site l → Site N ⊕ Site l), Function.Injective σ →
      ∀ (c w : Site l) (q : Site N) (r : Site l), σ c = Sum.inl q → σ w = Sum.inr r →
      ∀ (b o : Site N) (z j : Site l),
        ∫⁻ x, ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ b o‖ₑ ^ (1 / 8 : ℝ) *
            ‖(pencil M E (fun y => x (σ y)))⁻¹ c w‖ₑ ^ (1 / 8 : ℝ) *
            ‖(pencil M E (fun y => x (Sum.inr y)))⁻¹ z j‖ₑ ^ (1 / 8 : ℝ)
          ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1) ≤
        ENNReal.ofReal (K * M ^ (1 / 16 : ℝ)) * greenMoment M E (1 / 8) o b *
          greenMoment M E (1 / 8) j z := by
  obtain ⟨C₄, hC₄, hpair⟩ := pair_fracMoment (v := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, hone⟩ := twoCut_oneVar
  refine ⟨C₀ ^ 2 * Real.sqrt C₄, by positivity, ?_⟩
  intro M hM E N l _ _ σ hσ c w q r hcq hwr b o z j
  set X : (Site N → ℝ) → ENNReal := fun ω => ‖(pencil M E ω)⁻¹ b o‖ₑ ^ (1 / 8 : ℝ) with hXdef
  set Y : (Site l → ℝ) → ENNReal := fun ω => ‖(pencil M E ω)⁻¹ c w‖ₑ ^ (1 / 8 : ℝ) with hYdef
  set Z : (Site l → ℝ) → ENNReal := fun ω => ‖(pencil M E ω)⁻¹ z j‖ₑ ^ (1 / 8 : ℝ) with hZdef
  have hX : Measurable X := twoCut_measurable_entry measurable_id M E _ b o
  have hY : Measurable Y := twoCut_measurable_entry measurable_id M E _ c w
  have hZ : Measurable Z := twoCut_measurable_entry measurable_id M E _ z j
  have mσ : Measurable fun x : Site N ⊕ Site l → ℝ => fun y => x (σ y) :=
    (twoCut_mp_comp σ hσ).measurable
  have ml : Measurable fun x : Site N ⊕ Site l → ℝ => fun p => x (Sum.inl p) :=
    (twoCut_mp_comp Sum.inl Sum.inl_injective).measurable
  have mr : Measurable fun x : Site N ⊕ Site l → ℝ => fun y => x (Sum.inr y) :=
    (twoCut_mp_comp Sum.inr Sum.inr_injective).measurable
  have hF : Measurable fun x : Site N ⊕ Site l → ℝ =>
      X (fun p => x (Sum.inl p)) * Y (fun y => x (σ y)) * Z (fun y => x (Sum.inr y)) :=
    ((hX.comp ml).mul (hY.comp mσ)).mul (hZ.comp mr)
  have ec : ∀ y, σ y = Sum.inl q ↔ y = c :=
    fun y => ⟨fun h => hσ (h.trans hcq.symm), fun h => h ▸ hcq⟩
  have ew : ∀ y, σ y = Sum.inr r ↔ y = w :=
    fun y => ⟨fun h => hσ (h.trans hwr.symm), fun h => h ▸ hwr⟩
  have rl : ∀ (x : Site N ⊕ Site l → ℝ) (t : Fin 2 → ℝ),
      (fun p => twoCut_resample x (Sum.inl q) (Sum.inr r) t (Sum.inl p)) =
        Function.update (fun p => x (Sum.inl p)) q (t 0) := by
    intro x t
    funext p
    by_cases hp : p = q
    · subst hp
      simp [twoCut_resample]
    · simp [twoCut_resample, hp]
  have rr : ∀ (x : Site N ⊕ Site l → ℝ) (t : Fin 2 → ℝ),
      (fun y => twoCut_resample x (Sum.inl q) (Sum.inr r) t (Sum.inr y)) =
        Function.update (fun y => x (Sum.inr y)) r (t 1) := by
    intro x t
    funext y
    by_cases hy : y = r
    · subst hy
      simp [twoCut_resample]
    · simp [twoCut_resample, hy]
  have rσ : ∀ (x : Site N ⊕ Site l → ℝ) (t : Fin 2 → ℝ),
      (fun y => twoCut_resample x (Sum.inl q) (Sum.inr r) t (σ y)) =
        resampleTwo (fun y => x (σ y)) c w t := by
    intro x t
    funext y
    simp only [twoCut_resample, resampleTwo, ec, ew]
  -- the a.e. bound (46.17) at `v = 1/4` for the glued configuration
  have hgood := (twoCut_mp_comp σ hσ).quasiMeasurePreserving.ae (hpair M hM E l c w)
  -- the pointwise bound after conditioning
  have hpt : ∀ᵐ x ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1),
      ∫⁻ t, X (Function.update (fun p => x (Sum.inl p)) q (t 0)) *
          Y (resampleTwo (fun y => x (σ y)) c w t) *
          Z (Function.update (fun y => x (Sum.inr y)) r (t 1))
          ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) ≤
        ENNReal.ofReal (C₀ ^ 2 * Real.sqrt C₄ * M ^ (1 / 16 : ℝ)) *
          (∫⁻ a, X (Function.update (fun p => x (Sum.inl p)) q a) ∂gaussianReal 0 1) *
          ∫⁻ a, Z (Function.update (fun y => x (Sum.inr y)) r a) ∂gaussianReal 0 1 := by
    filter_upwards [hgood] with x hx
    set ω' : Site N → ℝ := fun p => x (Sum.inl p)
    set ω'' : Site l → ℝ := fun y => x (Sum.inr y)
    set ω : Site l → ℝ := fun y => x (σ y)
    have mX' : Measurable fun a : ℝ => X (Function.update ω' q a) := hX.comp (measurable_update _)
    have mZ' : Measurable fun a : ℝ => Z (Function.update ω'' r a) := hZ.comp (measurable_update _)
    have mY' : Measurable fun t : Fin 2 → ℝ => Y (resampleTwo ω c w t) := by
      refine hY.comp (Measurable.of_eval fun y => ?_)
      simp only [resampleTwo]
      split_ifs
      · exact measurable_pi_apply 0
      · exact measurable_pi_apply 1
      · exact measurable_const
    -- Cauchy–Schwarz in the two resampled values
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) Real.HolderConjugate.two_two
      (f := fun t => X (Function.update ω' q (t 0)) * Z (Function.update ω'' r (t 1)))
      (g := fun t => Y (resampleTwo ω c w t))
      ((mX'.comp (measurable_pi_apply 0)).mul (mZ'.comp (measurable_pi_apply 1))).aemeasurable
      mY'.aemeasurable
    -- the product of the two outer factors
    have hprod : ∫⁻ t, (X (Function.update ω' q (t 0)) * Z (Function.update ω'' r (t 1))) ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) =
        (∫⁻ a, X (Function.update ω' q a) ^ (2 : ℝ) ∂gaussianReal 0 1) *
          ∫⁻ a, Z (Function.update ω'' r a) ^ (2 : ℝ) ∂gaussianReal 0 1 := by
      rw [← lintegral_prod_mul (mX'.pow_const _).aemeasurable (mZ'.pow_const _).aemeasurable,
        ← (measurePreserving_finTwoArrow (gaussianReal 0 1)).lintegral_comp
          (f := fun p : ℝ × ℝ => X (Function.update ω' q p.1) ^ (2 : ℝ) *
            Z (Function.update ω'' r p.2) ^ (2 : ℝ))
          (((mX'.pow_const _).comp measurable_fst).mul ((mZ'.pow_const _).comp measurable_snd))]
      refine lintegral_congr fun t => ?_
      simp only [MeasurableEquiv.finTwoArrow_apply]
      exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    -- the middle factor, by (46.17) at `v = 1/4`
    have hmid : ∫⁻ t, Y (resampleTwo ω c w t) ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) ≤
          ENNReal.ofReal (C₄ * M ^ (1 / 8 : ℝ)) := by
      have h2 := hx.2
      rw [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at h2
      refine le_trans (lintegral_mono fun t => ?_) h2
      simp only [hYdef, ← ENNReal.rpow_mul]
      rw [show (1 / 8 : ℝ) * 2 = 1 / 4 by norm_num, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num : (0 : ℝ) ≤ 1 / 4))
      have h10 : pairBlock M E c w (resampleTwo ω c w t) 0 1 =
          (pencil M E (resampleTwo ω c w t))⁻¹ c w := rfl
      rw [← h10]
      exact (Finset.single_le_sum (f := fun b => ‖pairBlock M E c w (resampleTwo ω c w t) 0 b‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ 1)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, ‖pairBlock M E c w (resampleTwo ω c w t) a b‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ 0))
    have hXc := twoCut_oneVar_entry hone M E ω' q b o
    have hZc := twoCut_oneVar_entry hone M E ω'' r z j
    have hsq : ENNReal.ofReal (C₄ * M ^ (1 / 8 : ℝ)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt C₄ * M ^ (1 / 16 : ℝ)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow hC₄.le (by positivity), ← Real.rpow_mul hM.le, Real.sqrt_eq_rpow]
      norm_num
    have step1 : ∫⁻ t, X (Function.update ω' q (t 0)) * Y (resampleTwo ω c w t) *
        Z (Function.update ω'' r (t 1)) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) =
        ∫⁻ t, ((fun t : Fin 2 → ℝ => X (Function.update ω' q (t 0)) *
          Z (Function.update ω'' r (t 1))) * fun t : Fin 2 → ℝ => Y (resampleTwo ω c w t)) t
          ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) := by
      refine lintegral_congr fun t => ?_
      simp only [Pi.mul_apply]
      ring
    rw [step1]
    refine hcs.trans ?_
    rw [hprod, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    calc ((∫⁻ a, X (Function.update ω' q a) ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / 2 : ℝ) *
            (∫⁻ a, Z (Function.update ω'' r a) ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / 2 : ℝ)) *
            (∫⁻ t, Y (resampleTwo ω c w t) ^ (2 : ℝ)
              ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal C₀ * ∫⁻ a, X (Function.update ω' q a) ∂gaussianReal 0 1) *
            (ENNReal.ofReal C₀ * ∫⁻ a, Z (Function.update ω'' r a) ∂gaussianReal 0 1) *
            ENNReal.ofReal (Real.sqrt C₄ * M ^ (1 / 16 : ℝ)) := by
          rw [← hsq]
          gcongr
      _ = _ := by
          have e : C₀ ^ 2 * Real.sqrt C₄ * M ^ (1 / 16 : ℝ) =
              C₀ * C₀ * (Real.sqrt C₄ * M ^ (1 / 16 : ℝ)) := by ring
          rw [e, ENNReal.ofReal_mul (mul_nonneg hC₀.le hC₀.le), ENNReal.ofReal_mul hC₀.le,
            ENNReal.ofReal_mul (Real.sqrt_nonneg C₄)]
          ring
  -- assemble
  have hfX : Measurable fun ω' : Site N → ℝ =>
      ∫⁻ a, X (Function.update ω' q a) ∂gaussianReal 0 1 :=
    (hX.comp measurable_update').lintegral_prod_right'
  have hfZ : Measurable fun ω'' : Site l → ℝ =>
      ∫⁻ a, Z (Function.update ω'' r a) ∂gaussianReal 0 1 :=
    (hZ.comp measurable_update').lintegral_prod_right'
  calc ∫⁻ x, X (fun p => x (Sum.inl p)) * Y (fun y => x (σ y)) * Z (fun y => x (Sum.inr y))
        ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1)
      = ∫⁻ x, ∫⁻ t, X (Function.update (fun p => x (Sum.inl p)) q (t 0)) *
          Y (resampleTwo (fun y => x (σ y)) c w t) *
          Z (Function.update (fun y => x (Sum.inr y)) r (t 1))
          ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
          ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1) := by
        rw [← twoCut_lintegral_resample (Sum.inl q) (Sum.inr r) hF]
        simp only [rl, rr, rσ]
    _ ≤ ∫⁻ x, ENNReal.ofReal (C₀ ^ 2 * Real.sqrt C₄ * M ^ (1 / 16 : ℝ)) *
          (∫⁻ a, X (Function.update (fun p => x (Sum.inl p)) q a) ∂gaussianReal 0 1) *
          ∫⁻ a, Z (Function.update (fun y => x (Sum.inr y)) r a) ∂gaussianReal 0 1
          ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (C₀ ^ 2 * Real.sqrt C₄ * M ^ (1 / 16 : ℝ)) *
          ((∫⁻ ω', ∫⁻ a, X (Function.update ω' q a) ∂gaussianReal 0 1 ∂noiseLaw N) *
            ∫⁻ ω'', ∫⁻ a, Z (Function.update ω'' r a) ∂gaussianReal 0 1 ∂noiseLaw l) := by
        simp only [mul_assoc]
        rw [lintegral_const_mul (f := fun x : Site N ⊕ Site l → ℝ =>
          (∫⁻ a, X (Function.update (fun p => x (Sum.inl p)) q a) ∂gaussianReal 0 1) *
            ∫⁻ a, Z (Function.update (fun y => x (Sum.inr y)) r a) ∂gaussianReal 0 1) _
          ((hfX.comp ml).mul (hfZ.comp mr))]
        congr 1
        exact twoCut_lintegral_inl_inr hfX hfZ
    _ = _ := by
        rw [twoCut_lintegral_update q hX, twoCut_lintegral_update r hZ,
          twoCut_greenMoment_eq M E (by norm_num) o b, twoCut_greenMoment_eq M E (by norm_num) j z]
        ring

end Term

/-! ### The two cuts -/

section Cuts

/-- The power `s ∈ (0, 1]` of the norm of a finite sum is at most the sum of the powers. -/
private lemma twoCut_rpow_sum_le {ι : Type*} (T : Finset ι) (f : ι → ℂ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) : ‖∑ k ∈ T, f k‖ₑ ^ s ≤ ∑ k ∈ T, ‖f k‖ₑ ^ s :=
  (ENNReal.rpow_le_rpow (eNorm_sum_le T f) hs0.le).trans
    (ENNReal.rpow_sum_le_sum_rpow T _ hs0 hs1)

/-- The power `s ∈ (0, 1]` of the norm of a difference is at most the sum of the powers. -/
private lemma twoCut_rpow_sub_le (a b : ℂ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ‖a - b‖ₑ ^ s ≤ ‖a‖ₑ ^ s + ‖b‖ₑ ^ s :=
  (ENNReal.rpow_le_rpow eNorm_sub_le hs0.le).trans
    (ENNReal.rpow_add_le_add_rpow _ _ hs0.le hs1)

/-- The power of the norm of a product of three factors. -/
private lemma twoCut_rpow_mul3 (a b c : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖a * b * c‖ₑ ^ s = ‖a‖ₑ ^ s * ‖b‖ₑ ^ s * ‖c‖ₑ ^ s := by
  rw [eNorm_mul, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.mul_rpow_of_nonneg _ _ hs]

/-- The power bound of a two-cut sum. -/
private lemma twoCut_rpow_cut_le {α β γ δ : Type*} (A : Finset α) (B : α → Finset β)
    (C : Finset γ) (D : γ → Finset δ) (f : α → β → ℂ) (g : γ → δ → ℂ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) :
    ‖(∑ a ∈ A, ∑ b ∈ B a, f a b) - ∑ c ∈ C, ∑ d ∈ D c, g c d‖ₑ ^ s ≤
      (∑ a ∈ A, ∑ b ∈ B a, ‖f a b‖ₑ ^ s) + ∑ c ∈ C, ∑ d ∈ D c, ‖g c d‖ₑ ^ s := by
  refine (twoCut_rpow_sub_le _ _ hs0 hs1).trans (add_le_add ?_ ?_)
  · exact (twoCut_rpow_sum_le _ _ hs0 hs1).trans
      (Finset.sum_le_sum fun a _ => twoCut_rpow_sum_le _ _ hs0 hs1)
  · exact (twoCut_rpow_sum_le _ _ hs0 hs1).trans
      (Finset.sum_le_sum fun c _ => twoCut_rpow_sum_le _ _ hs0 hs1)

/-- A sum over bonds weighted by powers of hopping entries, where each weight that does not
vanish multiplies a quantity at most `Q`, is at most the total hopping weight times `Q`. -/
private lemma twoCut_sum_hop_le {α β : Type*} (A : Finset α) (B : Finset β) (h : α → β → ℂ)
    (J : α → β → ENNReal) (Q : ENNReal) {s : ℝ} (hs0 : 0 < s)
    (hh : ∀ a b, ‖h a b‖ₑ ^ s ≤ ‖h a b‖ₑ)
    (hJ : ∀ a ∈ A, ∀ b ∈ B, h a b ≠ 0 → J a b ≤ Q) :
    ∑ a ∈ A, ∑ b ∈ B, ‖h a b‖ₑ ^ s * J a b ≤
      ENNReal.ofReal (∑ a ∈ A, ∑ b ∈ B, ‖h a b‖) * Q := by
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun b _ => norm_nonneg _, Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [ofReal_norm]
  by_cases h0 : h a b = 0
  · simp [h0, ENNReal.zero_rpow_of_pos hs0]
  · exact mul_le_mul' (hh a b) (hJ a ha b hb h0)

/-- The configuration of the side-`l` torus glued from the reference family on `S` (through
`ι`) and from the second family off `S`. -/
def twoCut_glue {N l : ℕ} (S : Finset (Site l)) (ι : Site l → Site N) :
    Site l → Site N ⊕ Site l :=
  fun y => if y ∈ S then Sum.inl (ι y) else Sum.inr y

/-- The glued reading map is injective when `ι` is injective on `S`. -/
private lemma twoCut_glue_injective {N l : ℕ} {S : Finset (Site l)} {ι : Site l → Site N}
    (hinj : Set.InjOn ι S) : Function.Injective (twoCut_glue S ι) := by
  intro y y' h
  simp only [twoCut_glue] at h
  split_ifs at h with hy hy'
  · exact hinj hy hy' (Sum.inl_injective h)
  · exact Sum.inr_injective h

/-- The second cut, (46.18) [eq:KC21] for `G_{wj}`, combined with one-term bounds: for `w ∈ S`
inside the ball of radius `R` about `i` and `j` outside it,
`E[|G_{jw}|^s |G'_{p0}|^s] ≤ 32(2R + 1) K M^{1/16} a B` at `s = 1/8`, where `a` bounds
`E|G'_{p0}|^s` and `B` bounds `E|G_{je}|^s` for `d(i, e) ≤ R + 1`. -/
private lemma twoCut_inner {K M : ℝ} (hM : 0 < M) (E : ℝ) {N l : ℕ} [NeZero N] [NeZero l]
    (S : Finset (Site l)) (ι : Site l → Site N) (hinj : Set.InjOn ι S)
    (hterm : ∀ (c w : Site l) (q : Site N) (r : Site l), twoCut_glue S ι c = Sum.inl q →
      twoCut_glue S ι w = Sum.inr r → ∀ (b o : Site N) (z j : Site l),
        ∫⁻ x, ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ b o‖ₑ ^ (1 / 8 : ℝ) *
            ‖(pencil M E (fun y => x (twoCut_glue S ι y)))⁻¹ c w‖ₑ ^ (1 / 8 : ℝ) *
            ‖(pencil M E (fun y => x (Sum.inr y)))⁻¹ z j‖ₑ ^ (1 / 8 : ℝ)
          ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1) ≤
        ENNReal.ofReal (K * M ^ (1 / 16 : ℝ)) * greenMoment M E (1 / 8) o b *
          greenMoment M E (1 / 8) j z)
    (i j : Site l) (R : ℕ) (hSR : ∀ y ∈ S, torusDist i y < R) (hj : R < torusDist i j)
    {w : Site l} (hw : w ∈ S) (p : Site N) {a B : ENNReal}
    (ha : greenMoment M E (1 / 8) 0 p ≤ a)
    (hB : ∀ e : Site l, torusDist i e ≤ R + 1 → greenMoment M E (1 / 8) j e ≤ B) :
    ∫⁻ x, ‖(pencil M E (fun y => x (twoCut_glue S ι y)))⁻¹ j w‖ₑ ^ (1 / 8 : ℝ) *
        ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ)
        ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1) ≤
      ENNReal.ofReal (32 * (2 * R + 1)) * (ENNReal.ofReal (K * M ^ (1 / 16 : ℝ)) * a * B) := by
  set σ := twoCut_glue S ι with hσdef
  have hσ : Function.Injective σ := twoCut_glue_injective hinj
  set B₂ := twoCut_ball i R with hB₂
  have hout : ∀ u, u ∉ S → σ u = Sum.inr u := fun u hu => by simp [hσdef, twoCut_glue, hu]
  have hin : σ w = Sum.inl (ι w) := by simp [hσdef, twoCut_glue, hw]
  have hwB : w ∈ B₂ := twoCut_mem_ball.2 (hSR w hw).le
  have hjB : j ∉ B₂ := fun h => absurd (twoCut_mem_ball.1 h) (not_le.2 hj)
  have hSB : ∀ u, u ∉ B₂ → u ∉ S := fun u hu huS =>
    hu (twoCut_mem_ball.2 (hSR u huS).le)
  have mσ : Measurable fun x : Site N ⊕ Site l → ℝ => fun y => x (σ y) :=
    (twoCut_mp_comp σ hσ).measurable
  have ml : Measurable fun x : Site N ⊕ Site l → ℝ => fun p => x (Sum.inl p) :=
    (twoCut_mp_comp Sum.inl Sum.inl_injective).measurable
  have mr : Measurable fun x : Site N ⊕ Site l → ℝ => fun y => x (Sum.inr y) :=
    (twoCut_mp_comp Sum.inr Sum.inr_injective).measurable
  have u1 := (twoCut_mp_comp σ hσ).quasiMeasurePreserving.ae (ae_isUnit_det_pencil hM E)
  have u3 := (twoCut_mp_comp (Sum.inr : Site l → Site N ⊕ Site l)
    Sum.inr_injective).quasiMeasurePreserving.ae (ae_isUnit_det_pencil hM E)
  -- the second cut, pointwise
  have hcut : ∀ᵐ x ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1),
      ‖(pencil M E (fun y => x (σ y)))⁻¹ j w‖ₑ ^ (1 / 8 : ℝ) *
          ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ) ≤
        (∑ u ∈ B₂ᶜ, ∑ v ∈ B₂, ‖hopping l u v‖ₑ ^ (1 / 8 : ℝ) *
          (‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ) *
            ‖(pencil M E (fun y => x (σ y)))⁻¹ w u‖ₑ ^ (1 / 8 : ℝ) *
            ‖(pencil M E (fun y => x (Sum.inr y)))⁻¹ v j‖ₑ ^ (1 / 8 : ℝ))) +
        ∑ u ∈ B₂, ∑ v ∈ B₂ᶜ, ‖hopping l u v‖ₑ ^ (1 / 8 : ℝ) *
          (‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ) *
            ‖(pencil M E (fun y => x (σ y)))⁻¹ w u‖ₑ ^ (1 / 8 : ℝ) *
            ‖(pencil M E (fun y => x (Sum.inr y)))⁻¹ v j‖ₑ ^ (1 / 8 : ℝ)) := by
    filter_upwards [u1, u3] with x hx1 hx3
    set H := pencil M E (fun y => x (σ y))
    set H'' := pencil M E (fun y => x (Sum.inr y))
    have hagree : ∀ u ∈ B₂ᶜ, ∀ v ∈ B₂ᶜ, H u v = H'' (id u) (id v) := by
      intro u hu v _
      have hu' := hSB u (Finset.mem_compl.1 hu)
      simp only [H, H'', id, twoCut_pencil_apply]
      split_ifs with huv
      · subst huv
        simp [hout u hu']
      · rfl
    have hid := twoCut_cut_identity H H'' hx1 hx3 B₂ᶜ id (Set.injOn_id _) hagree
      (Finset.mem_compl.2 hjB) (by simpa using hwB)
    simp only [Finset.image_id, compl_compl, id] at hid
    rw [twoCut_inv_symm M E _ j w, hid]
    have hH : ∀ u ∈ B₂, ∀ v ∈ B₂ᶜ, H u v = hopping l u v := fun u hu v hv =>
      twoCut_pencil_apply_ne M E _ (fun h => (Finset.mem_compl.1 hv) (h ▸ hu))
    have hH'' : ∀ u ∈ B₂ᶜ, ∀ v ∈ B₂, H'' u v = hopping l u v := fun u hu v hv =>
      twoCut_pencil_apply_ne M E _ (fun h => (Finset.mem_compl.1 hu) (h ▸ hv))
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
        rw [hH'' u hu v hv],
      Finset.sum_congr (rfl : B₂ = B₂) fun u hu => Finset.sum_congr rfl fun v hv => by
        rw [hH u hu v hv]]
    refine (mul_le_mul_left (twoCut_rpow_cut_le _ _ _ _ _ _ (by norm_num) (by norm_num)) _).trans
      (le_of_eq ?_)
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_ <;> rw [Finset.sum_mul] <;>
      refine Finset.sum_congr rfl fun v _ => ?_ <;>
      rw [twoCut_rpow_mul3 _ _ _ (by norm_num)] <;> ring
  -- integrate
  have mT : ∀ u v, Measurable fun x : Site N ⊕ Site l → ℝ =>
      ‖hopping l u v‖ₑ ^ (1 / 8 : ℝ) *
        (‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ) *
          ‖(pencil M E (fun y => x (σ y)))⁻¹ w u‖ₑ ^ (1 / 8 : ℝ) *
          ‖(pencil M E (fun y => x (Sum.inr y)))⁻¹ v j‖ₑ ^ (1 / 8 : ℝ)) := fun u v =>
    measurable_const.mul (((twoCut_measurable_entry ml M E _ p 0).mul
      (twoCut_measurable_entry mσ M E _ w u)).mul (twoCut_measurable_entry mr M E _ v j))
  refine (lintegral_mono_ae hcut).trans ?_
  rw [lintegral_add_left (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _
      fun v _ => mT u v),
    lintegral_finsetSum _ fun u _ => Finset.measurable_sum _ fun v _ => mT u v,
    lintegral_finsetSum _ fun u _ => Finset.measurable_sum _ fun v _ => mT u v]
  set J : Site l → Site l → ENNReal := fun u v => ∫⁻ x,
      ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ) *
        ‖(pencil M E (fun y => x (σ y)))⁻¹ w u‖ₑ ^ (1 / 8 : ℝ) *
        ‖(pencil M E (fun y => x (Sum.inr y)))⁻¹ v j‖ₑ ^ (1 / 8 : ℝ)
      ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1) with hJdef
  have mJ : ∀ u v, Measurable fun x : Site N ⊕ Site l → ℝ =>
      ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ) *
        ‖(pencil M E (fun y => x (σ y)))⁻¹ w u‖ₑ ^ (1 / 8 : ℝ) *
        ‖(pencil M E (fun y => x (Sum.inr y)))⁻¹ v j‖ₑ ^ (1 / 8 : ℝ) := fun u v =>
    ((twoCut_measurable_entry ml M E _ p 0).mul
      (twoCut_measurable_entry mσ M E _ w u)).mul (twoCut_measurable_entry mr M E _ v j)
  have hJ : ∀ u v, u ∉ S → torusDist i v ≤ R + 1 →
      J u v ≤ ENNReal.ofReal (K * M ^ (1 / 16 : ℝ)) * a * B := by
    intro u v hu hv
    refine (hterm w u (ι w) u hin (hout u hu) p 0 v j).trans ?_
    gcongr
    exact hB v hv
  set Q := ENNReal.ofReal (K * M ^ (1 / 16 : ℝ)) * a * B
  have hhop : ∀ u v : Site l, ‖hopping l u v‖ₑ ^ (1 / 8 : ℝ) ≤ ‖hopping l u v‖ₑ :=
    fun u v => twoCut_enorm_hopping_rpow_le u v (by norm_num) (by norm_num)
  calc _ = (∑ u ∈ B₂ᶜ, ∑ v ∈ B₂, ‖hopping l u v‖ₑ ^ (1 / 8 : ℝ) * J u v) +
        ∑ u ∈ B₂, ∑ v ∈ B₂ᶜ, ‖hopping l u v‖ₑ ^ (1 / 8 : ℝ) * J u v := by
        congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_ <;>
          rw [lintegral_finsetSum _ fun v _ => mT u v] <;>
          exact Finset.sum_congr rfl fun v _ => lintegral_const_mul _ (mJ u v)
    _ ≤ ENNReal.ofReal (∑ u ∈ B₂ᶜ, ∑ v ∈ B₂, ‖hopping l u v‖) * Q +
        ENNReal.ofReal (∑ u ∈ B₂, ∑ v ∈ B₂ᶜ, ‖hopping l u v‖) * Q := by
        refine add_le_add (twoCut_sum_hop_le _ _ _ _ _ (by norm_num) hhop ?_)
          (twoCut_sum_hop_le _ _ _ _ _ (by norm_num) hhop ?_)
        · intro u hu v hv _
          refine hJ u v (hSB u (Finset.mem_compl.1 hu)) ?_
          have := twoCut_mem_ball.1 hv
          omega
        · intro u hu v hv h0
          have hd := twoCut_torusDist_le_one_of_hopping h0
          have hvR : ¬ torusDist i v ≤ R := fun h => (Finset.mem_compl.1 hv) (twoCut_mem_ball.2 h)
          have huR := twoCut_mem_ball.1 hu
          have t1 := twoCut_torusDist_triangle i u v
          have t2 := twoCut_torusDist_triangle i v u
          rw [twoCut_torusDist_comm v u] at t2
          refine hJ u v (fun huS => ?_) (by omega)
          have := hSR u huS
          omega
    _ ≤ ENNReal.ofReal (16 * (2 * R + 1)) * Q + ENNReal.ofReal (16 * (2 * R + 1)) * Q := by
        gcongr
        · exact twoCut_bond_count' i R
        · exact twoCut_bond_count i R
    _ = ENNReal.ofReal (32 * (2 * R + 1)) * Q := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- The torus distance from a site to itself vanishes. -/
private lemma twoCut_torusDist_self {L : ℕ} [NeZero L] (x : Site L) : torusDist x x = 0 := by
  simp [torusDist, twoCut_cyclicDist_self]

/-- The torus distance is at most half the side. -/
private lemma twoCut_torusDist_le_half {L : ℕ} [NeZero L] (x y : Site L) :
    torusDist x y ≤ L / 2 := by
  simp only [torusDist, twoCut_cyclicDist_eq]
  exact max_le (ZMod.natAbs_valMinAbs_le _) (ZMod.natAbs_valMinAbs_le _)

/-- The lift of the centre is the origin. -/
private lemma twoCut_lift_self {L N : ℕ} (i : Site L) : twoCut_lift N i i = 0 := by
  simp [twoCut_lift]

/-- The first cut, (46.18) [eq:KC21] for `G_{ji}` on the side-`l` torus through the potential
copied to the reference torus of side `N ≥ 48` on the ball of radius `⌊N/8⌋ + 1` about `i`,
followed by the second cut: if `d(i, j) > ⌊N/8⌋ + 2`, `a` bounds `E|G'_{p0}|^s` on the
reference torus for `d(0, p) ≥ ⌊N/8⌋`, and `B` bounds `E|G_{je}|^s` for
`d(i, e) ≤ ⌊N/8⌋ + 3`, then `E|G_{ji}|^s` is at most the two bond counts times
`K M^{1/16} a B`, at `s = 1/8`. -/
private lemma twoCut_outer {K M : ℝ} (hM : 0 < M) (E : ℝ) {N l : ℕ} [NeZero N] [NeZero l]
    (hN : 48 ≤ N) (hNl : N ≤ l) (i : Site l)
    (hterm : ∀ (c w : Site l) (q : Site N) (r : Site l),
      twoCut_glue (twoCut_ball i (N / 8 + 1)) (twoCut_lift N i) c = Sum.inl q →
      twoCut_glue (twoCut_ball i (N / 8 + 1)) (twoCut_lift N i) w = Sum.inr r →
      ∀ (b o : Site N) (z j : Site l),
        ∫⁻ x, ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ b o‖ₑ ^ (1 / 8 : ℝ) *
            ‖(pencil M E (fun y => x (twoCut_glue (twoCut_ball i (N / 8 + 1))
              (twoCut_lift N i) y)))⁻¹ c w‖ₑ ^ (1 / 8 : ℝ) *
            ‖(pencil M E (fun y => x (Sum.inr y)))⁻¹ z j‖ₑ ^ (1 / 8 : ℝ)
          ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1) ≤
        ENNReal.ofReal (K * M ^ (1 / 16 : ℝ)) * greenMoment M E (1 / 8) o b *
          greenMoment M E (1 / 8) j z)
    (j : Site l) (hj : N / 8 + 2 < torusDist i j) {a B : ENNReal}
    (ha : ∀ p : Site N, N / 8 ≤ torusDist (0 : Site N) p → greenMoment M E (1 / 8) 0 p ≤ a)
    (hB : ∀ e : Site l, torusDist i e ≤ N / 8 + 3 → greenMoment M E (1 / 8) j e ≤ B) :
    greenMoment M E (1 / 8) i j ≤ ENNReal.ofReal (32 * (2 * (N / 8 : ℕ) + 1)) *
      (ENNReal.ofReal (32 * (2 * (N / 8 + 2 : ℕ) + 1)) *
        (ENNReal.ofReal (K * M ^ (1 / 16 : ℝ)) * a * B)) := by
  set r₁ := N / 8 with hr₁
  set S := twoCut_ball i (r₁ + 1) with hSdef
  set B₁ := twoCut_ball i r₁ with hB₁
  set ι := twoCut_lift N i with hιdef
  set σ := twoCut_glue S ι with hσdef
  have hinjS : Set.InjOn ι S := twoCut_lift_injOn (by omega)
  have hinj₁ : Set.InjOn ι B₁ := twoCut_lift_injOn (by omega)
  have hσ : Function.Injective σ := twoCut_glue_injective hinjS
  have hS : ∀ y, torusDist i y ≤ r₁ + 1 → σ y = Sum.inl (ι y) := fun y hy => by
    simp [hσdef, twoCut_glue, hSdef, twoCut_mem_ball.2 hy]
  have hiB : i ∈ B₁ := twoCut_mem_ball.2 (by rw [twoCut_torusDist_self]; omega)
  have hjB : j ∉ B₁ := fun h => by
    have := twoCut_mem_ball.1 h
    omega
  have himage : B₁.image ι = twoCut_ball (0 : Site N) r₁ :=
    twoCut_image_lift (by omega) (by omega)
  have mσ : Measurable fun x : Site N ⊕ Site l → ℝ => fun y => x (σ y) :=
    (twoCut_mp_comp σ hσ).measurable
  have ml : Measurable fun x : Site N ⊕ Site l → ℝ => fun p => x (Sum.inl p) :=
    (twoCut_mp_comp Sum.inl Sum.inl_injective).measurable
  have u1 := (twoCut_mp_comp σ hσ).quasiMeasurePreserving.ae (ae_isUnit_det_pencil hM E)
  have u2 := (twoCut_mp_comp (Sum.inl : Site N → Site N ⊕ Site l)
    Sum.inl_injective).quasiMeasurePreserving.ae (ae_isUnit_det_pencil hM E)
  -- the moment on the side-`l` torus through the glued configuration
  have hgm : greenMoment M E (1 / 8) i j = ∫⁻ x,
      ‖(pencil M E (fun y => x (σ y)))⁻¹ j i‖ₑ ^ (1 / 8 : ℝ)
        ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1) := by
    rw [twoCut_greenMoment_eq M E (by norm_num)]
    exact ((twoCut_mp_comp σ hσ).lintegral_comp
      (twoCut_measurable_entry measurable_id M E (1 / 8) j i)).symm
  -- the first cut, pointwise
  have hcut : ∀ᵐ x ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1),
      ‖(pencil M E (fun y => x (σ y)))⁻¹ j i‖ₑ ^ (1 / 8 : ℝ) ≤
        (∑ w ∈ B₁, ∑ p ∈ (twoCut_ball (0 : Site N) r₁)ᶜ,
          ‖hopping N (ι w) p‖ₑ ^ (1 / 8 : ℝ) *
            (‖(pencil M E (fun y => x (σ y)))⁻¹ j w‖ₑ ^ (1 / 8 : ℝ) *
              ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ))) +
        ∑ w ∈ B₁ᶜ, ∑ z ∈ B₁, ‖hopping l w z‖ₑ ^ (1 / 8 : ℝ) *
            (‖(pencil M E (fun y => x (σ y)))⁻¹ j w‖ₑ ^ (1 / 8 : ℝ) *
              ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ (ι z) 0‖ₑ ^ (1 / 8 : ℝ)) := by
    filter_upwards [u1, u2] with x hx1 hx2
    set H := pencil M E (fun y => x (σ y))
    set H' := pencil M E (fun p => x (Sum.inl p))
    have hagree : ∀ w ∈ B₁, ∀ z ∈ B₁, H w z = H' (ι w) (ι z) := by
      intro w hw z hz
      have hw' := twoCut_mem_ball.1 hw
      have hz' := twoCut_mem_ball.1 hz
      simp only [H, H', twoCut_pencil_apply]
      rw [twoCut_hopping_lift hw' hz' (by omega) hNl]
      by_cases hwz : w = z
      · subst hwz
        simp [hS w (by omega), hιdef]
      · have : twoCut_lift N i w ≠ twoCut_lift N i z := fun h => hwz (hinj₁ hw hz h)
        simp [hwz, this, hιdef]
    have hid := twoCut_cut_identity H H' hx1 hx2 B₁ ι hinj₁ hagree hiB hjB
    have hι0 : ι i = 0 := twoCut_lift_self i
    rw [himage, hι0] at hid
    have hH' : ∀ w ∈ B₁, ∀ p ∈ (twoCut_ball (0 : Site N) r₁)ᶜ, H' (ι w) p = hopping N (ι w) p :=
      fun w hw p hp => twoCut_pencil_apply_ne M E _ (fun h => (Finset.mem_compl.1 hp)
        (h ▸ himage ▸ Finset.mem_image_of_mem ι hw))
    have hH : ∀ w ∈ B₁ᶜ, ∀ z ∈ B₁, H w z = hopping l w z := fun w hw z hz =>
      twoCut_pencil_apply_ne M E _ (fun h => (Finset.mem_compl.1 hw) (h ▸ hz))
    rw [hid, Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun p hp => by
        rw [hH' w hw p hp],
      Finset.sum_congr (rfl : B₁ᶜ = B₁ᶜ) fun w hw => Finset.sum_congr rfl fun z hz => by
        rw [hH w hw z hz]]
    refine (twoCut_rpow_cut_le _ _ _ _ _ _ (by norm_num) (by norm_num)).trans (le_of_eq ?_)
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p _ => ?_ <;>
      rw [twoCut_rpow_mul3 _ _ _ (by norm_num)] <;> ring
  -- integrate
  set J : Site l → Site N → ENNReal := fun w p => ∫⁻ x,
      ‖(pencil M E (fun y => x (σ y)))⁻¹ j w‖ₑ ^ (1 / 8 : ℝ) *
        ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ)
      ∂(Measure.pi fun _ : Site N ⊕ Site l => gaussianReal 0 1) with hJdef
  have mJ : ∀ w p, Measurable fun x : Site N ⊕ Site l → ℝ =>
      ‖(pencil M E (fun y => x (σ y)))⁻¹ j w‖ₑ ^ (1 / 8 : ℝ) *
        ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ) := fun w p =>
    (twoCut_measurable_entry mσ M E _ j w).mul (twoCut_measurable_entry ml M E _ p 0)
  set Q := ENNReal.ofReal (32 * (2 * (N / 8 + 2 : ℕ) + 1)) *
    (ENNReal.ofReal (K * M ^ (1 / 16 : ℝ)) * a * B)
  have hJ : ∀ w p, torusDist i w ≤ r₁ + 1 → r₁ ≤ torusDist (0 : Site N) p → J w p ≤ Q := by
    intro w p hw hp
    have hwS : w ∈ S := twoCut_mem_ball.2 hw
    have := twoCut_inner hM E S ι hinjS hterm i j (r₁ + 2)
      (fun y hy => by have := twoCut_mem_ball.1 hy; omega) (by omega) hwS p (ha p hp) hB
    exact this
  have mT1 : ∀ w p, Measurable fun x : Site N ⊕ Site l → ℝ =>
      ‖hopping N (ι w) p‖ₑ ^ (1 / 8 : ℝ) *
        (‖(pencil M E (fun y => x (σ y)))⁻¹ j w‖ₑ ^ (1 / 8 : ℝ) *
          ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ p 0‖ₑ ^ (1 / 8 : ℝ)) :=
    fun w p => measurable_const.mul (mJ w p)
  have mT2 : ∀ w z, Measurable fun x : Site N ⊕ Site l → ℝ =>
      ‖hopping l w z‖ₑ ^ (1 / 8 : ℝ) *
        (‖(pencil M E (fun y => x (σ y)))⁻¹ j w‖ₑ ^ (1 / 8 : ℝ) *
          ‖(pencil M E (fun p => x (Sum.inl p)))⁻¹ (ι z) 0‖ₑ ^ (1 / 8 : ℝ)) :=
    fun w z => measurable_const.mul (mJ w (ι z))
  have hcount1 : ∑ w ∈ B₁, ∑ p ∈ (twoCut_ball (0 : Site N) r₁)ᶜ, ‖hopping N (ι w) p‖ ≤
      16 * (2 * r₁ + 1) := by
    rw [← Finset.sum_image (f := fun q => ∑ p ∈ (twoCut_ball (0 : Site N) r₁)ᶜ,
      ‖hopping N q p‖) fun x hx y hy h => hinj₁ hx hy h, himage]
    exact twoCut_bond_count 0 r₁
  rw [hgm]
  refine (lintegral_mono_ae hcut).trans ?_
  rw [lintegral_add_left (Finset.measurable_sum _ fun w _ => Finset.measurable_sum _
      fun p _ => mT1 w p),
    lintegral_finsetSum _ fun w _ => Finset.measurable_sum _ fun p _ => mT1 w p,
    lintegral_finsetSum _ fun w _ => Finset.measurable_sum _ fun z _ => mT2 w z]
  calc _ = (∑ w ∈ B₁, ∑ p ∈ (twoCut_ball (0 : Site N) r₁)ᶜ,
        ‖hopping N (ι w) p‖ₑ ^ (1 / 8 : ℝ) * J w p) +
        ∑ w ∈ B₁ᶜ, ∑ z ∈ B₁, ‖hopping l w z‖ₑ ^ (1 / 8 : ℝ) * J w (ι z) := by
        congr 1
        · refine Finset.sum_congr rfl fun w _ => ?_
          rw [lintegral_finsetSum _ fun p _ => mT1 w p]
          exact Finset.sum_congr rfl fun p _ => lintegral_const_mul _ (mJ w p)
        · refine Finset.sum_congr rfl fun w _ => ?_
          rw [lintegral_finsetSum _ fun z _ => mT2 w z]
          exact Finset.sum_congr rfl fun z _ => lintegral_const_mul _ (mJ w (ι z))
    _ ≤ ENNReal.ofReal (∑ w ∈ B₁, ∑ p ∈ (twoCut_ball (0 : Site N) r₁)ᶜ,
          ‖hopping N (ι w) p‖) * Q +
        ENNReal.ofReal (∑ w ∈ B₁ᶜ, ∑ z ∈ B₁, ‖hopping l w z‖) * Q := by
        refine add_le_add (twoCut_sum_hop_le _ _ (fun w p => hopping N (ι w) p) _ _
          (by norm_num) (fun w p => twoCut_enorm_hopping_rpow_le _ _ (by norm_num)
            (by norm_num)) ?_)
          (twoCut_sum_hop_le _ _ _ (fun w z => J w (ι z)) _ (by norm_num)
            (fun w z => twoCut_enorm_hopping_rpow_le _ _ (by norm_num) (by norm_num)) ?_)
        · intro w hw p hp _
          refine hJ w p (by have := twoCut_mem_ball.1 hw; omega) ?_
          have : ¬ torusDist (0 : Site N) p ≤ r₁ := fun h =>
            (Finset.mem_compl.1 hp) (twoCut_mem_ball.2 h)
          omega
        · intro w hw z hz h0
          have hd := twoCut_torusDist_le_one_of_hopping h0
          have hwR : ¬ torusDist i w ≤ r₁ := fun h => (Finset.mem_compl.1 hw) (twoCut_mem_ball.2 h)
          have hzR := twoCut_mem_ball.1 hz
          have t1 := twoCut_torusDist_triangle i z w
          have t2 := twoCut_torusDist_triangle i w z
          rw [twoCut_torusDist_comm z w] at t1
          have hl : torusDist (0 : Site N) (ι z) = torusDist i z :=
            twoCut_torusDist_lift hzR (by omega : 2 * r₁ < N)
          refine hJ w (ι z) (by omega) (by rw [hl]; omega)
    _ ≤ ENNReal.ofReal (16 * (2 * r₁ + 1)) * Q + ENNReal.ofReal (16 * (2 * r₁ + 1)) * Q := by
        gcongr
        exact twoCut_bond_count' i r₁
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end Cuts

/-! ### The recursion -/

section Recursion

/-- (46.17) [eq:KC18] at `v = 1/8` integrated over the whole potential:
`E|G_{yx}|^{1/8} ≤ C M^{1/16}` on every torus. -/
private lemma twoCut_base :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ (E : ℝ) (l : ℕ) [NeZero l] (x y : Site l),
      greenMoment M E (1 / 8) x y ≤ ENNReal.ofReal (C * M ^ (1 / 16 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := pair_fracMoment (v := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun M hM E l _ x y => ?_⟩
  have := noiseLaw_isProbabilityMeasure (l := l)
  have hmeas : Measurable fun ω : Site l → ℝ =>
      ENNReal.ofReal (pairNorm (pairBlock M E x y ω) ^ (1 / 8 : ℝ)) := by
    refine (Measurable.pow_const ?_ _).ennreal_ofReal
    unfold pairNorm
    exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      (twoCut_measurable_resolvent M E _ _).norm
  calc greenMoment M E (1 / 8) x y
      ≤ ∫⁻ ω, ENNReal.ofReal (pairNorm (pairBlock M E x y ω) ^ (1 / 8 : ℝ)) ∂noiseLaw l := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
        have h10 : pairBlock M E x y ω 1 0 = (pencil M E ω)⁻¹ y x := rfl
        rw [← h10]
        exact (Finset.single_le_sum (f := fun b => ‖pairBlock M E x y ω 1 b‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ 0)).trans
          (Finset.single_le_sum (f := fun a => ∑ b, ‖pairBlock M E x y ω a b‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ 1))
    _ = ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (pairNorm (pairBlock M E x y (resampleTwo ω x y t)) ^
          (1 / 8 : ℝ)) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) ∂noiseLaw l :=
        (lintegral_resampleTwo x y hmeas).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal (C * M ^ ((1 / 8 : ℝ) / 2)) ∂noiseLaw l :=
        lintegral_mono_ae ((h M hM E l x y).mono fun ω hω => hω.2)
    _ = ENNReal.ofReal (C * M ^ (1 / 16 : ℝ)) := by
        rw [lintegral_const, measure_univ, mul_one]
        norm_num

/-- `2^{-k} ≤ 2 e^{-(2 log 2) d/N}` when `2d < (k + 1) N`. -/
private lemma twoCut_half_pow_le {k d N : ℕ} (hN : 0 < N) (h : 2 * d < (k + 1) * N) :
    (1 / 2 : ℝ) ^ k ≤ 2 * Real.exp (-(2 * Real.log 2) * (d : ℝ) / N) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h' : (2 * d : ℝ) ≤ (k + 1) * N := by exact_mod_cast h.le
  have ht : (2 * d : ℝ) / N ≤ k + 1 := by rw [div_le_iff₀ hNr]; linarith
  have e1 : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num), one_div, inv_pow]
  have e2 : 2 * Real.exp (-(2 * Real.log 2) * (d : ℝ) / N) =
      Real.exp (Real.log 2 + -(2 * Real.log 2) * (d : ℝ) / N) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  rw [e1, e2, Real.exp_le_exp]
  have e3 : -(2 * Real.log 2) * (d : ℝ) / N = -(Real.log 2 * ((2 * d : ℝ) / N)) := by ring
  rw [e3]
  nlinarith [mul_le_mul_of_nonneg_left ht hl.le]

end Recursion

/-! ### Exponential decay on every torus -/

/-- The two cuts of Section 46.2 [step:KC5], (46.18) [eq:KC21]: if (46.15) [ph:reference] holds
on the torus of side `N ≥ 48` with constant `C₁` and `A C₁ M^{1/16} N^{-23} ≤ 1/2`, then
`E|(H_l - E)^{-1}_{yx}|^{1/8} ≤ A M^{1/16} e^{-(2 log 2) d(x,y)/N}` on every side `l`. -/
theorem twoCut_decay :
    ∃ A : ℝ, 0 < A ∧ ∀ M E C₁ : ℝ, 0 < M → 0 ≤ C₁ → ∀ (N : ℕ) [NeZero N], 48 ≤ N →
      (∀ i j : Site N, (N : ℝ) / 20 ≤ torusDist i j →
        greenMoment M E (1 / 8) i j ≤ ENNReal.ofReal (C₁ * (N : ℝ) ^ (-(25 : ℝ)))) →
      A * C₁ * M ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(23 : ℝ)) ≤ 1 / 2 →
      ∀ (l : ℕ) [NeZero l] (x y : Site l), greenMoment M E (1 / 8) x y ≤
        ENNReal.ofReal (A * M ^ (1 / 16 : ℝ) *
          Real.exp (-(2 * Real.log 2) * (torusDist x y : ℝ) / N)) := by
  obtain ⟨K, hK, hterm⟩ := twoCut_term
  obtain ⟨C₈, hC₈, hbase⟩ := twoCut_base
  refine ⟨max (2 * C₈) (1024 * K), by positivity, ?_⟩
  intro M E C₁ hM hC₁ N _ hN href hsmall l _ x y
  set A := max (2 * C₈) (1024 * K) with hAdef
  set X := C₈ * M ^ (1 / 16 : ℝ) with hXdef
  have hX : 0 ≤ X := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMs : 0 ≤ M ^ (1 / 16 : ℝ) := by positivity
  have hNs : 0 ≤ (N : ℝ) ^ (-(25 : ℝ)) := by positivity
  -- the reference bound in the form used by the first cut
  have ha : ∀ p : Site N, N / 8 ≤ torusDist (0 : Site N) p →
      greenMoment M E (1 / 8) 0 p ≤ ENNReal.ofReal (C₁ * (N : ℝ) ^ (-(25 : ℝ))) := by
    intro p hp
    refine href 0 p ?_
    have h20 : N ≤ 20 * torusDist (0 : Site N) p := by omega
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
    exact_mod_cast (by omega : N ≤ torusDist (0 : Site N) p * 20)
  -- the contraction factor of one step
  have hfac : (32 * (2 * ((N / 8 : ℕ) : ℝ) + 1)) * (32 * (2 * ((N / 8 + 2 : ℕ) : ℝ) + 1)) *
      (K * M ^ (1 / 16 : ℝ)) * (C₁ * (N : ℝ) ^ (-(25 : ℝ))) ≤ 1 / 2 := by
    have h1 : (2 * ((N / 8 : ℕ) : ℝ) + 1) ≤ N := by
      exact_mod_cast (show 2 * (N / 8) + 1 ≤ N by omega)
    have h2 : (2 * ((N / 8 + 2 : ℕ) : ℝ) + 1) ≤ N := by
      exact_mod_cast (show 2 * (N / 8 + 2) + 1 ≤ N by omega)
    have hc : (32 * (2 * ((N / 8 : ℕ) : ℝ) + 1)) * (32 * (2 * ((N / 8 + 2 : ℕ) : ℝ) + 1)) ≤
        1024 * (N : ℝ) ^ 2 := by nlinarith
    have hpow : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(25 : ℝ)) = (N : ℝ) ^ (-(23 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hNr]
      norm_num
    have hKA : 1024 * K ≤ A := le_max_right _ _
    have hrest : 0 ≤ K * M ^ (1 / 16 : ℝ) * (C₁ * (N : ℝ) ^ (-(25 : ℝ))) := by positivity
    calc (32 * (2 * ((N / 8 : ℕ) : ℝ) + 1)) * (32 * (2 * ((N / 8 + 2 : ℕ) : ℝ) + 1)) *
          (K * M ^ (1 / 16 : ℝ)) * (C₁ * (N : ℝ) ^ (-(25 : ℝ)))
        = (32 * (2 * ((N / 8 : ℕ) : ℝ) + 1)) * (32 * (2 * ((N / 8 + 2 : ℕ) : ℝ) + 1)) *
          (K * M ^ (1 / 16 : ℝ) * (C₁ * (N : ℝ) ^ (-(25 : ℝ)))) := by ring
      _ ≤ 1024 * (N : ℝ) ^ 2 * (K * M ^ (1 / 16 : ℝ) * (C₁ * (N : ℝ) ^ (-(25 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hc hrest
      _ = 1024 * K * C₁ * M ^ (1 / 16 : ℝ) * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(25 : ℝ))) := by ring
      _ = 1024 * K * C₁ * M ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(23 : ℝ)) := by rw [hpow]
      _ ≤ A * C₁ * M ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(23 : ℝ)) := by gcongr
      _ ≤ 1 / 2 := hsmall
  -- the recursion `A_l(u) ≤ ½ A_l(u - N/2)`, iterated
  have claim : ∀ k : ℕ, ∀ x y : Site l, k * N ≤ 2 * torusDist x y →
      greenMoment M E (1 / 8) x y ≤ ENNReal.ofReal ((1 / 2) ^ k * X) := by
    intro k
    induction k with
    | zero =>
      intro x y _
      simpa [hXdef] using hbase M hM E l x y
    | succ k ih =>
      intro x y hxy
      have hkN : (k + 1) * N = k * N + N := by ring
      rw [hkN] at hxy
      have hd := twoCut_torusDist_le_half x y
      have hNl : N ≤ l := by omega
      have hterm' := hterm M hM E (twoCut_glue (twoCut_ball x (N / 8 + 1)) (twoCut_lift N x))
        (twoCut_glue_injective (twoCut_lift_injOn (by omega)))
      have h := twoCut_outer hM E hN hNl x hterm' y (by omega) ha
        (B := ENNReal.ofReal ((1 / 2) ^ k * X)) (fun e he => by
          refine ih y e ?_
          have t := twoCut_torusDist_triangle x e y
          rw [twoCut_torusDist_comm e y] at t
          omega)
      refine h.trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk : 0 ≤ (1 / 2 : ℝ) ^ k * X := by positivity
      calc 32 * (2 * ((N / 8 : ℕ) : ℝ) + 1) * (32 * (2 * ((N / 8 + 2 : ℕ) : ℝ) + 1) *
            (K * M ^ (1 / 16 : ℝ) * (C₁ * (N : ℝ) ^ (-(25 : ℝ))) * ((1 / 2) ^ k * X)))
          = ((32 * (2 * ((N / 8 : ℕ) : ℝ) + 1)) * (32 * (2 * ((N / 8 + 2 : ℕ) : ℝ) + 1)) *
            (K * M ^ (1 / 16 : ℝ)) * (C₁ * (N : ℝ) ^ (-(25 : ℝ)))) * ((1 / 2) ^ k * X) := by
            ring
        _ ≤ 1 / 2 * ((1 / 2) ^ k * X) := mul_le_mul_of_nonneg_right hfac hk
        _ = (1 / 2) ^ (k + 1) * X := by ring
  -- from `2^{-⌊2d/N⌋}` to the exponential
  have hk := claim (2 * torusDist x y / N) x y (Nat.div_mul_le_self _ _)
  refine hk.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlt : 2 * torusDist x y < (2 * torusDist x y / N + 1) * N := by
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add (by omega)
  have he := twoCut_half_pow_le (by omega) hlt
  have hA : 2 * C₈ ≤ A := le_max_left _ _
  have hexp : 0 ≤ Real.exp (-(2 * Real.log 2) * (torusDist x y : ℝ) / N) := (Real.exp_pos _).le
  calc (1 / 2 : ℝ) ^ (2 * torusDist x y / N) * X
      ≤ 2 * Real.exp (-(2 * Real.log 2) * (torusDist x y : ℝ) / N) * X :=
        mul_le_mul_of_nonneg_right he hX
    _ = 2 * C₈ * M ^ (1 / 16 : ℝ) * Real.exp (-(2 * Real.log 2) * (torusDist x y : ℝ) / N) := by
        rw [hXdef]
        ring
    _ ≤ A * M ^ (1 / 16 : ℝ) * Real.exp (-(2 * Real.log 2) * (torusDist x y : ℝ) / N) := by
        gcongr

end Anderson2D.Transmission
