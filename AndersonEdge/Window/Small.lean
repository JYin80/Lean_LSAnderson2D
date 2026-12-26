module

public import AndersonEdge.Window.Cores
public import AndersonEdge.Window.Density
public import AndersonEdge.Window.Marked

/-!
# States with a small radius at bounded scaled energies

(5.10) [pt:smallcores] and (5.11) [pt:compactdos] on tori, at `h = λ` and `s = 1`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Balls of the torus -/

/-- Two points of a circle differ by an integer of absolute value equal to their distance. -/
private theorem small_rep {l : ℕ} [NeZero l] (a b : ZMod l) :
    ∃ k : ℤ, k.natAbs = cyclicDist a b ∧ a = b + (k : ZMod l) := by
  refine ⟨(a - b).valMinAbs, ?_, by rw [ZMod.coe_valMinAbs]; ring⟩
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · rw [h, ZMod.val_zero]
    simp
  · rfl

/-- The periodic distance is at most the absolute value of any integer difference. -/
private theorem small_dist_le {l : ℕ} [NeZero l] (b : ZMod l) (k : ℤ) :
    cyclicDist (b + (k : ZMod l)) b ≤ k.natAbs := by
  rcases Int.natAbs_eq k with hk | hk
  · refine min_le_of_left_le ?_
    rw [show b + (k : ZMod l) - b = ((k.natAbs : ℕ) : ZMod l) by
      rw [← Int.cast_natCast, ← hk]; ring, ZMod.val_natCast]
    exact Nat.mod_le _ _
  · refine min_le_of_right_le ?_
    rw [show b - (b + (k : ZMod l)) = ((k.natAbs : ℕ) : ZMod l) by
      rw [← Int.cast_natCast, show (k.natAbs : ℤ) = -k by omega, Int.cast_neg]; ring,
      ZMod.val_natCast]
    exact Nat.mod_le _ _

/-- The triangle inequality for the periodic max distance of (2.3) [eq:radius]. -/
private theorem small_triangle {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
    intro a b c
    obtain ⟨k, hk, ha⟩ := small_rep a b
    obtain ⟨j, hj, hb⟩ := small_rep b c
    have e : a = c + ((j + k : ℤ) : ZMod l) := by rw [Int.cast_add, ← add_assoc, ← hb, ← ha]
    have h1 := small_dist_le c (j + k)
    rw [← e] at h1
    omega
  exact max_le ((h _ y.1 _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h _ y.2 _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- The centred square of the plane in coordinates. -/
private theorem small_cbox {r : ℕ} {y : Plane} :
    y ∈ cbox r ↔ y.1.natAbs ≤ r ∧ y.2.natAbs ≤ r := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico]
  omega

/-- The sites `x + y` with `y` in the centred square of radius `r` are distinct on a torus of side
at least `2 r + 1`. -/
private theorem small_inj {l : ℕ} [NeZero l] (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    Set.InjOn (fun y : Plane => ((x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)) : Site l))
      (cbox r) := by
  have key : ∀ a b : ℤ, a.natAbs ≤ r → b.natAbs ≤ r → (a : ZMod l) = b → a = b := by
    intro a b ha hb h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).1 h
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  intro y hy z hz h
  have hy' := small_cbox.1 (Finset.mem_coe.1 hy)
  have hz' := small_cbox.1 (Finset.mem_coe.1 hz)
  simp only [Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (key _ _ hy'.1 hz'.1 h.1) (key _ _ hy'.2 hz'.2 h.2)

/-- A ball of radius `r` on a torus of side at least `2 r + 1` has `(2 r + 1)²` sites or more. -/
private theorem small_card {l : ℕ} [NeZero l] (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    (2 * r + 1) ^ 2 ≤ (tball x r).card := by
  have hc : (cbox r).card = (2 * r + 1) ^ 2 := by
    simp only [cbox, square, Finset.card_product, Int.card_Ico, sq]
    rw [show (-(r : ℤ) + ((2 * r + 1 : ℕ) : ℤ) - -(r : ℤ)).toNat = 2 * r + 1 by omega]
  rw [← hc]
  refine Finset.card_le_card_of_injOn _ (fun y hy => ?_) (small_inj x hr)
  have hy' := small_cbox.1 hy
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le
    ((small_dist_le _ _).trans hy'.1) ((small_dist_le _ _).trans hy'.2)⟩

/-- The half-mass test of (2.3) [eq:radius] passes, for a unit vector, at every radius that is at
least the radius of the vector. -/
private theorem small_half {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {R : ℕ}
    (hR : torusRadius ψ ≤ R) :
    ∃ c : Site l, (1 : ℝ) / 2 ≤ ∑ y, if torusDist y c ≤ R then ‖ψ y‖ ^ 2 else 0 := by
  have hne : {m : ℕ | halfMassWithin ψ m}.Nonempty := by
    refine ⟨l, 0, ?_⟩
    have h : ∀ y : Site l, (torusDist y 0 : ℝ) ≤ (l : ℕ) := fun y => by
      have hc : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
        (min_le_left _ _).trans (ZMod.val_lt _).le
      exact_mod_cast max_le (hc _ _) (hc _ _)
    simp only [h, ite_true, hψ]
    norm_num
  obtain ⟨c, hc⟩ := Nat.sInf_mem hne
  refine ⟨c, hc.trans (Finset.sum_le_sum fun y _ => ?_)⟩
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ((Nat.cast_le.1 h1).trans hR) h2
  · exact sq_nonneg _
  · exact le_rfl

/-! ### The local lift of a state -/

/-- The alternating sign has absolute value one. -/
private theorem small_stagger_norm (sg : ℝ) (y : Plane) : ‖stagger sg y‖ = 1 := by
  unfold stagger
  split_ifs <;> simp

/-- The alternating sign changes by the factor `sg` along a bond. -/
private theorem small_stagger {sg : ℝ} (hsg : IsEdgeSign sg) {y w : Plane}
    (h : (y.1 - w.1).natAbs + (y.2 - w.2).natAbs = 1) :
    stagger sg w = (sg : ℂ) * stagger sg y := by
  rcases hsg with rfl | rfl
  · simp [stagger, show (1 : ℝ) ≠ -1 by norm_num]
  · have hp : Odd (w.1 + w.2) ↔ ¬Odd (y.1 + y.2) := by
      simp only [Int.odd_iff]
      omega
    simp only [stagger, true_and, hp]
    split_ifs <;> simp

/-- The hopping of (2.2) [eq:model] applied to a vector. -/
private theorem small_hopping {l : ℕ} [NeZero l] (f : Site l → ℂ) (p : Site l) :
    (hopping l).mulVec f p = f (p + (1, 0)) + f (p - (1, 0)) + f (p + (0, 1)) + f (p - (0, 1)) := by
  simp [Matrix.mulVec, dotProduct, hopping, add_mul, Finset.sum_add_distrib, ite_mul]

/-- A torus state at the energy `sg (B_λ - u λ²)` in the potential `sg V`, read on the plane from
the site `x` with the alternating sign removed, solves at `y` the plane equation for `V` at the
energy `B_λ - u λ²`. -/
private theorem small_eq {l : ℕ} [NeZero l] {sg lam u : ℝ} (hsg : IsEdgeSign sg) (x : Site l)
    (V : Site l → ℝ) (ψ : Site l → ℂ)
    (h : TorusState (invDisorder lam) (fun z => sg * V z)
      (sg * (shiftedEdge lam - u * lam ^ 2)) ψ) (φ : Plane → ℂ) (y : Plane)
    (hφ : ∀ w : Plane, (y.1 - w.1).natAbs + (y.2 - w.2).natAbs ≤ 1 →
      φ w = stagger sg w * ψ (x.1 + (w.1 : ZMod l), x.2 + (w.2 : ZMod l))) :
    planeApply (invDisorder lam) (torusPull x V) φ y =
      ((shiftedEdge lam - u * lam ^ 2 : ℝ) : ℂ) * φ y := by
  obtain ⟨p, hp⟩ : ∃ p : Site l, p = (x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)) := ⟨_, rfl⟩
  have hn : ∀ w : Plane, (y.1 - w.1).natAbs + (y.2 - w.2).natAbs = 1 → ∀ q : Site l,
      (x.1 + (w.1 : ZMod l), x.2 + (w.2 : ZMod l)) = q →
      φ w = (sg : ℂ) * stagger sg y * ψ q := fun w hw q hq => by
    rw [hφ w hw.le, small_stagger hsg hw, hq]
  have hy : φ y = stagger sg y * ψ p := by rw [hφ y (by simp), hp]
  have h1 := congrFun h.1 p
  rw [hamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, small_hopping,
    Pi.smul_apply, smul_eq_mul] at h1
  have hV : torusPull x V y = V p := by rw [torusPull, hp]
  have hs : (sg : ℂ) * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  rw [planeApply, hn (y + (1, 0)) (by simp) (p + (1, 0)) (by ext <;> simp [hp, add_assoc]),
    hn (y - (1, 0)) (by simp) (p - (1, 0)) (by ext <;> simp [hp, add_sub_assoc]),
    hn (y + (0, 1)) (by simp) (p + (0, 1)) (by ext <;> simp [hp, add_assoc]),
    hn (y - (0, 1)) (by simp) (p - (0, 1)) (by ext <;> simp [hp, add_sub_assoc]), hy, hV]
  push_cast at h1 ⊢
  linear_combination ((sg : ℂ) * stagger sg y) * h1 +
    (stagger sg y * ψ p * (((shiftedEdge lam : ℂ) - u * lam ^ 2) -
      (V p : ℂ) / (Real.sqrt (invDisorder lam) : ℂ))) * hs

/-! ### The bad balls -/

/-- The bad balls of a state with a small radius, proof of (5.10) [pt:smallcores]: with
`y = λ (R + 1) √T`, every centre near the half-mass ball has a least weight above `y^{-1/8}`, and
the ball of radius `L` about it has half of the mass. -/
theorem small_radius_bad : ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ sg lam T u : ℝ, IsEdgeSign sg → 0 < lam →
    lam ≤ 1 / 4 → 1 ≤ T → u ≤ T → ∀ (l : ℕ) [NeZero l], 4 * scaleLen lam 1 + 2 ≤ l →
    ∀ (V : Site l → ℝ) (ψ : Site l → ℂ), TorusState (invDisorder lam) (fun x => sg * V x)
      (sg * (shiftedEdge lam - u * lam ^ 2)) ψ → ∀ R : ℕ, torusRadius ψ ≤ R →
      lam * (R + 1) * Real.sqrt T ≤ y₀ → ∃ c : Site l, ∀ x : Site l,
        2 * torusDist x c ≤ scaleLen lam 1 → 1 / 2 ≤ vecOn ψ (tball x (scaleLen lam 1)) ^ 2 ∧
          (lam * (R + 1) * Real.sqrt T) ^ (-(1 / 8) : ℝ) <
            formWeight lam lam (cbox (2 * scaleLen lam 1)) (torusPull x V) := by
  obtain ⟨C₀, hC₀, hcore⟩ := core_mass_le
  have h4C : 0 < 4 * C₀ := by linarith
  refine ⟨min (1 / 4) ((4 * C₀) ^ (-(8 / 5) : ℝ)),
    lt_min (by norm_num) (Real.rpow_pos_of_pos h4C _), ?_⟩
  intro sg lam T u hsg hlam hlam4 hT huT l _ hl V ψ hψ R hR hy
  have hsT : 1 ≤ Real.sqrt T := Real.one_le_sqrt.2 hT
  have hlam1 : lam ≤ 1 := by linarith
  have hLf : scaleLen lam 1 = formLen lam := by rw [scaleLen, Real.sqrt_one, mul_one]
  obtain ⟨L, hL⟩ : ∃ L, scaleLen lam 1 = L := ⟨_, rfl⟩
  rw [hL] at hl ⊢
  have hLlam : 1 ≤ lam * L := by
    have h := (div_le_iff₀ hlam).1 (Nat.le_ceil (1 / lam))
    rw [mul_comm, ← hL, hLf]
    exact h
  have hRL : 4 * (R + 1) ≤ L := by
    have h1 : lam * ((R : ℝ) + 1) ≤ 1 / 4 :=
      (le_mul_of_one_le_right (by positivity) hsT).trans (hy.trans (min_le_left _ _))
    have h2 : lam * (4 * ((R : ℝ) + 1)) ≤ lam * L := by linarith
    exact_mod_cast le_of_mul_le_mul_left h2 hlam
  obtain ⟨c, hc⟩ := small_half hψ.2 hR
  refine ⟨c, fun x hx => ⟨?_, ?_⟩⟩
  · -- the ball of radius `L` about `x` contains the half-mass ball
    rw [vecOn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine hc.trans ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => sq_nonneg _
    have h1 := (Finset.mem_filter.1 hz).2
    have h2 := small_triangle z c x
    have h3 : torusDist c x = torusDist x c := by
      unfold torusDist cyclicDist
      rw [min_comm (c.1 - x.1).val, min_comm (c.2 - x.2).val]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  by_contra hW
  rw [not_lt] at hW
  -- the integer representative `k` of `c - x`
  have h3 : torusDist c x = torusDist x c := by
    unfold torusDist cyclicDist
    rw [min_comm (c.1 - x.1).val, min_comm (c.2 - x.2).val]
  obtain ⟨k₁, hk₁, hc₁⟩ := small_rep c.1 x.1
  obtain ⟨k₂, hk₂, hc₂⟩ := small_rep c.2 x.2
  have hk₁' : 2 * k₁.natAbs ≤ L := by
    have : cyclicDist c.1 x.1 ≤ torusDist c x := le_max_left _ _
    omega
  have hk₂' : 2 * k₂.natAbs ≤ L := by
    have : cyclicDist c.2 x.2 ≤ torusDist c x := le_max_right _ _
    omega
  obtain ⟨φ, hφ⟩ : ∃ φ : Plane → ℂ, ∀ w, φ w = if w ∈ cbox (2 * L) then
      stagger sg w * ψ (x.1 + (w.1 : ZMod l), x.2 + (w.2 : ZMod l)) else 0 := ⟨_, fun _ => rfl⟩
  have hφn : ∀ w ∈ cbox (2 * L),
      ‖φ w‖ = ‖ψ (x.1 + (w.1 : ZMod l), x.2 + (w.2 : ZMod l))‖ := fun w hw => by
    rw [hφ, ite_eq_left hw, norm_mul, small_stagger_norm, one_mul]
  have hφ0 : ∀ w ∉ cbox (2 * L), φ w = 0 := fun w hw => by rw [hφ, ite_eq_right hw]
  obtain ⟨D, hD⟩ : ∃ D : Finset Plane, ∀ a, a ∈ D ↔ planeDist a (k₁, k₂) ≤ R + L :=
    ⟨square (k₁ - (R + L : ℕ), k₂ - (R + L : ℕ)) (2 * (R + L) + 1), fun a => by
      simp only [square, Finset.mem_product, Finset.mem_Ico, planeDist]
      omega⟩
  have hnear : ∀ a ∈ D, ∀ w : Plane, (a.1 - w.1).natAbs + (a.2 - w.2).natAbs ≤ 1 →
      w ∈ cbox (2 * L) := by
    intro a ha w hw
    have h1 := (hD a).1 ha
    simp only [planeDist] at h1
    refine small_cbox.2 ⟨?_, ?_⟩ <;> omega
  have hDbox : ∀ a ∈ D, a ∈ cbox (2 * L) := fun a ha => hnear a ha a (by simp)
  have hm : mass φ ≤ 1 := by
    rw [mass, tsum_eq_sum (s := cbox (2 * L)) fun w hw => by simp [hφ0 w hw],
      Finset.sum_congr rfl fun w hw => by rw [hφn w hw],
      ← Finset.sum_image (f := fun z => ‖ψ z‖ ^ 2) (small_inj x (r := 2 * L) (by omega)), ← hψ.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hℓ : Memℓp φ 2 :=
    memℓp_gen (summable_of_ne_finset_zero (s := cbox (2 * L)) fun w hw => by simp [hφ0 w hw])
  have heq : ∀ a ∈ D, planeApply (invDisorder lam) (torusPull x V) φ a =
      ((shiftedEdge lam - u * lam ^ 2 : ℝ) : ℂ) * φ a := fun a ha =>
    small_eq hsg x V ψ hψ φ a fun w hw => by rw [hφ, ite_eq_left (hnear a ha w hw)]
  obtain ⟨Y, hY⟩ := coreGauge_of_weight (lam := lam) hlam (cbox (2 * L)) (torusPull x V)
  have hW1 : 1 ≤ formWeight lam lam (cbox (2 * L)) (torusPull x V) :=
    ((formWeight_spec hlam _ _).2 le_rfl).1
  have hG : CoreGauge lam lam (formWeight lam lam (cbox (2 * L)) (torusPull x V)) D
      (torusPull x V) Y :=
    ⟨fun a ha => hY.1 a (hDbox a ha), fun v hv => hY.2 v fun a ha => hv a (mt (hDbox a) ha)⟩
  have hest := hcore lam lam _ T u hlam hlam hlam1 hW1 hT huT (torusPull x V) Y (k₁, k₂) R D
    (fun a ha => (hD a).2 (by rw [← hLf, hL] at ha; exact ha)) hG φ hℓ hm heq
  -- the mass of the cut off lift in the ball of radius `R` is at least a half
  have hhalf : 1 / 2 ≤ planeBlock φ (k₁, k₂) R ^ 2 := by
    obtain ⟨B, hB⟩ : ∃ B : Finset Plane, ∀ a, a ∈ B ↔ planeDist a (k₁, k₂) ≤ R :=
      ⟨square (k₁ - (R : ℕ), k₂ - (R : ℕ)) (2 * R + 1), fun a => by
        simp only [square, Finset.mem_product, Finset.mem_Ico, planeDist]
        omega⟩
    have hBbox : ∀ a ∈ B, a ∈ cbox (2 * L) := fun a ha =>
      hDbox a ((hD a).2 (((hB a).1 ha).trans (Nat.le_add_right _ _)))
    have hblock : planeBlock φ (k₁, k₂) R ^ 2 =
        ∑ a ∈ B, ‖ψ (x.1 + (a.1 : ZMod l), x.2 + (a.2 : ZMod l))‖ ^ 2 := by
      rw [planeBlock, Real.sq_sqrt (tsum_nonneg fun a => by split_ifs <;> positivity),
        tsum_eq_sum (s := B) fun a ha => ite_eq_right (mt (hB a).2 ha)]
      exact Finset.sum_congr rfl fun a ha => by
        rw [ite_eq_left ((hB a).1 ha), hφn a (hBbox a ha)]
    rw [hblock]
    refine hc.trans ?_
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (t := B.image fun a => ((x.1 + (a.1 : ZMod l), x.2 + (a.2 : ZMod l)) : Site l))
      (fun z hz => ?_) fun _ _ _ => sq_nonneg _).trans
      (Finset.sum_image_le_of_nonneg fun _ _ => sq_nonneg _)
    have h1 := (Finset.mem_filter.1 hz).2
    obtain ⟨j₁, hj₁, hz₁⟩ := small_rep z.1 c.1
    obtain ⟨j₂, hj₂, hz₂⟩ := small_rep z.2 c.2
    refine Finset.mem_image.2 ⟨(k₁ + j₁, k₂ + j₂), (hB _).2 ?_, ?_⟩
    · have a1 : cyclicDist z.1 c.1 ≤ torusDist z c := le_max_left _ _
      have a2 : cyclicDist z.2 c.2 ≤ torusDist z c := le_max_right _ _
      simp only [planeDist]
      omega
    · refine Prod.ext ?_ ?_
      · simp only [Int.cast_add]
        rw [← add_assoc, ← hc₁, ← hz₁]
      · simp only [Int.cast_add]
        rw [← add_assoc, ← hc₂, ← hz₂]
  -- the two bounds contradict each other
  have hy0 : 0 < lam * (R + 1) * Real.sqrt T := by
    have : 0 < Real.sqrt T := lt_of_lt_of_le one_pos hsT
    positivity
  have hW3 := pow_le_pow_left₀ (zero_le_one.trans hW1) hW 3
  have h58 : (lam * (R + 1) * Real.sqrt T) *
      ((lam * (R + 1) * Real.sqrt T) ^ (-(1 / 8) : ℝ)) ^ 3 =
      (lam * (R + 1) * Real.sqrt T) ^ (5 / 8 : ℝ) := by
    rw [← Real.rpow_natCast (_ ^ (-(1 / 8) : ℝ)), ← Real.rpow_mul hy0.le]
    nth_rewrite 1 [← Real.rpow_one (lam * (R + 1) * Real.sqrt T)]
    rw [← Real.rpow_add hy0]
    norm_num
  have hsmall : (lam * (R + 1) * Real.sqrt T) ^ (5 / 8 : ℝ) ≤ (4 * C₀)⁻¹ := by
    refine (Real.rpow_le_rpow hy0.le (hy.trans (min_le_right _ _)) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul h4C.le, show (-(8 / 5) : ℝ) * (5 / 8) = -1 by norm_num,
      Real.rpow_neg_one]
  have hfin : (1 : ℝ) / 2 ≤ 1 / 4 :=
    calc (1 : ℝ) / 2 ≤ planeBlock φ (k₁, k₂) R ^ 2 := hhalf
      _ ≤ C₀ * (lam * (R + 1) * Real.sqrt T) *
          formWeight lam lam (cbox (2 * L)) (torusPull x V) ^ 3 := hest
      _ ≤ C₀ * (lam * (R + 1) * Real.sqrt T) *
          ((lam * (R + 1) * Real.sqrt T) ^ (-(1 / 8) : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left hW3 (mul_nonneg hC₀.le hy0.le)
      _ = C₀ * (lam * (R + 1) * Real.sqrt T) ^ (5 / 8 : ℝ) := by rw [mul_assoc, h58]
      _ ≤ C₀ * (4 * C₀)⁻¹ := mul_le_mul_of_nonneg_left hsmall hC₀.le
      _ = 1 / 4 := by field_simp
  norm_num at hfin

/-! ### The intensity of states with a small radius -/

/-- An indicator mark is at most one, so its intensity is at most the total one,
(2.4) [eq:intensity]. -/
private theorem small_mono {l : ℕ} (hl : 0 < l) (M : ℝ) (J : Set ℝ) (F : ℝ → ℕ → Prop) :
    (Space.torus l hl).intensity M J (Space.ind F) ≤
      (Space.torus l hl).total M J (fun _ => 1) := by
  have : NeZero l := ⟨hl.ne'⟩
  simp only [Space.total, Space.intensity]
  refine ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun e =>
    iSup₂_mono fun ψ _ => ?_) _
  simp only [Space.ind]
  split_ifs <;> simp

/-- Markov's inequality for the least weight of (3.3) [gauge:moment-form] on an embedded square of
the torus, from a moment on the plane. -/
private theorem small_tail {l : ℕ} [NeZero l] {lam : ℝ} (hlam : 0 < lam) (x : Site l) {r : ℕ}
    (hr : 2 * r + 1 ≤ l) (k : ℕ) {t K : ℝ} (ht : 0 < t)
    (hK : ∫⁻ ω, ENNReal.ofReal (formWeight lam lam (cbox r) ω ^ k) ∂planeLaw ≤ ENNReal.ofReal K) :
    noiseLaw l {V | t < formWeight lam lam (cbox r) (torusPull x V)} ≤
      ENNReal.ofReal (K / t ^ k) := by
  have hm : Measurable fun ω => ENNReal.ofReal (formWeight lam lam (cbox r) ω ^ k) :=
    ((formWeight_isClosed hlam (cbox r) 0).2.pow_const k).ennreal_ofReal
  have hpull : Measurable fun V : Site l → ℝ => torusPull x V :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hE := lintegral_torusPull (l := l) x (a := (-(r : ℤ), -(r : ℤ))) (m := 2 * r + 1) hr hm
    fun ω ω' h => by
      have h1 := formWeight_shift_le (lam := lam) hlam (cbox r) (ω := ω) (ω' := ω') (c := 0)
        fun y hy => by rw [add_zero, h y hy]
      have h2 := formWeight_shift_le (lam := lam) hlam (cbox r) (ω := ω') (ω' := ω) (c := 0)
        fun y hy => by rw [add_zero, h y hy]
      rw [mul_zero, abs_zero, zero_div, add_zero, one_mul] at h1 h2
      rw [le_antisymm h2 h1]
  rw [← hE] at hK
  have h1 := meas_ge_le_lintegral_div (hm.comp hpull).aemeasurable (μ := noiseLaw l)
    (ε := ENNReal.ofReal (t ^ k)) (ne_of_gt (ENNReal.ofReal_pos.2 (pow_pos ht k)))
    ENNReal.ofReal_ne_top
  refine (measure_mono fun V hV => ?_).trans (h1.trans ?_)
  · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le (le_of_lt hV) k)
  · rw [ENNReal.ofReal_div_of_pos (pow_pos ht k)]
    exact ENNReal.div_le_div_right hK _

/-- (5.10) [pt:smallcores]: the constant depends on `m` only. -/
theorem small_cores_le {m : ℕ} (hm : 1 ≤ m) : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ sg lam T : ℝ,
    IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 → 1 ≤ T → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * lam ^ 2) → ∀ (l : ℕ) (hl : 0 < l), r₀ / lam ≤ l →
    ∀ R : ℝ, 0 ≤ R →
      (Space.torus l hl).intensity (invDisorder lam) J (Space.ind fun _ r => (r : ℝ) ≤ R) ≤
        ENNReal.ofReal (C * T * (lam * (R + 1) * Real.sqrt T) ^ m) * volume J := by
  obtain ⟨y₀, hy₀, hbad⟩ := small_radius_bad
  obtain ⟨C₂, hC₂, hmk⟩ := marked_le (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨r₁, C₁, hC₁, hup⟩ := density_le
  obtain ⟨CW, hCW⟩ := localForm_weight (a₀ := 5) (by norm_num)
  obtain ⟨K, hK0, hKC⟩ : ∃ K : ℝ, 0 < K ∧ CW (16 * m) ≤ K :=
    ⟨max (CW (16 * m)) 1, lt_max_of_lt_right one_pos, le_max_left _ _⟩
  refine ⟨22 + 2 * r₁, max (C₁ / y₀ ^ m) (2 * C₂ * (Real.sqrt K * 2 ^ (8 * m))), by positivity,
    lt_max_of_lt_left (by positivity), ?_⟩
  intro sg lam T hsg hlam hlam4 hT J hJ hE l hl hlen R hR
  have : NeZero l := ⟨hl.ne'⟩
  have hlam1 : lam ≤ 1 := by linarith
  have h1 : lam * Real.sqrt 1 = lam := by rw [Real.sqrt_one, mul_one]
  have hLf : scaleLen lam 1 = formLen lam := by rw [scaleLen, h1]
  obtain ⟨L, hL⟩ : ∃ L, scaleLen lam 1 = L := ⟨_, rfl⟩
  have hLlam : 1 ≤ lam * L := by
    have h := (div_le_iff₀ hlam).1 (Nat.le_ceil (1 / lam))
    rw [mul_comm, ← hL, hLf]
    exact h
  have hLlam' : lam * L ≤ 5 / 4 := by
    have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (R := ℝ) (a := 1 / lam)
      (by positivity)) hlam
    rw [mul_add, mul_one_div_cancel hlam.ne', mul_one] at h
    rw [← hL, hLf, formLen]
    linarith
  have hL1 : 1 ≤ L := by
    rw [← hL, hLf]
    exact Nat.one_le_ceil_iff.2 (by positivity)
  have hlen' : 22 + 2 * (r₁ : ℝ) ≤ l * lam := (div_le_iff₀ hlam).1 hlen
  have hr₁ : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg _
  have hside : 10 * L + 2 ≤ l := by
    have h : ((10 * L + 2 : ℕ) : ℝ) * lam ≤ l * lam := by
      push_cast
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h hlam
  have hside₁ : r₁ * L ≤ l := by
    have h2 := mul_le_mul_of_nonneg_left hLlam' hr₁
    have h : ((r₁ * L : ℕ) : ℝ) * lam ≤ l * lam := by
      push_cast
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h hlam
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 (by linarith)
  rcases lt_or_ge y₀ (lam * (R + 1) * Real.sqrt T) with hbig | hsmall
  · -- a large value of `λ (R + 1) √T`: the upper density bound
    have htot := hup sg lam 1 T hsg hlam hlam1 le_rfl (by rw [h1]; exact hlam1) hT J hJ
      (fun E hEJ => by
        rw [h1]
        linarith [(abs_le.1 (hE E hEJ)).1]) l hl (by rw [hL]; exact hside₁)
    rw [Real.sqrt_one, mul_one] at htot
    refine (small_mono hl _ _ _).trans (htot.trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
    calc C₁ * T = C₁ / y₀ ^ m * T * y₀ ^ m := by field_simp
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _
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
  obtain ⟨t, ht⟩ : ∃ t, t = y ^ (-(1 / 8) : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact Real.rpow_pos_of_pos hy0 _
  have hWm : ∀ x : Site l, Measurable fun V : Site l → ℝ =>
      formWeight lam lam (cbox (2 * L)) (torusPull x V) := fun x =>
    (formWeight_isClosed hlam _ 0).2.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  obtain ⟨A, hA⟩ : ∃ A : Site l → Set (Site l → ℝ),
      ∀ x, A x = {V | t < formWeight lam lam (cbox (2 * L)) (torusPull x V)} := ⟨_, fun _ => rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Site l → Set (Site l → ℝ),
      ∀ x, A' x = {V | t / 2 < formWeight lam lam (cbox (2 * L)) (torusPull x V)} :=
    ⟨_, fun _ => rfl⟩
  have hAm : ∀ x, MeasurableSet (A x) := fun x => by
    rw [hA]
    exact measurableSet_lt measurable_const (hWm x)
  have hA'm : ∀ x, MeasurableSet (A' x) := fun x => by
    rw [hA']
    exact measurableSet_lt measurable_const (hWm x)
  have hsg2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  -- a state of small radius has its mass on bad balls
  have hstate : ∀ (V : Site l → ℝ) (e : ℝ) (ψ : Site l → ℂ), e ∈ J →
      TorusState (invDisorder lam) (fun z => sg * V z) e ψ →
      Space.ind (fun _ r => (r : ℝ) ≤ R) e (torusRadius ψ) ≤
        ENNReal.ofReal (2 / (L : ℝ) ^ 2) * ∑ x, (A x).indicator
          (fun _ => ENNReal.ofReal (vecOn ψ (tball x L) ^ 2)) V := by
    intro V e ψ heJ hψ
    unfold Space.ind
    split_ifs with hr
    swap
    · exact bot_le
    have hrad : torusRadius ψ ≤ R' := hR' ▸ Nat.le_floor hr
    obtain ⟨u, hu⟩ : ∃ u, u = (shiftedEdge lam - sg * e) / lam ^ 2 := ⟨_, rfl⟩
    have huT : u ≤ T := by
      rw [hu, div_le_iff₀ (by positivity)]
      linarith [(abs_le.1 (hE e heJ)).1]
    have he : sg * (shiftedEdge lam - u * lam ^ 2) = e := by
      rw [hu, div_mul_cancel₀ _ (by positivity), sub_sub_cancel, ← mul_assoc, hsg2, one_mul]
    obtain ⟨c, hc⟩ := hbad sg lam T u hsg hlam hlam4 hT huT l (by rw [hL]; omega) V ψ
      (by rw [he]; exact hψ) R' hrad (by rw [← hydef]; exact hyY.trans hsmall)
    have hN : ∀ x ∈ tball c (L / 2), ENNReal.ofReal (1 / 2) ≤
        (A x).indicator (fun _ => ENNReal.ofReal (vecOn ψ (tball x L) ^ 2)) V := by
      intro x hx
      have hd : 2 * torusDist x c ≤ scaleLen lam 1 := by
        have := (Finset.mem_filter.1 hx).2
        rw [hL]
        omega
      obtain ⟨hmass, hw⟩ := hc x hd
      rw [← hydef, ← ht, hL] at hw
      rw [hL] at hmass
      rw [Set.indicator_of_mem (show V ∈ A x by rw [hA]; exact hw)]
      exact ENNReal.ofReal_le_ofReal hmass
    have hcard : L ^ 2 ≤ (tball c (L / 2)).card :=
      (Nat.pow_le_pow_left (by omega) 2).trans (small_card c (r := L / 2) (by omega))
    have hsum : ENNReal.ofReal ((L : ℝ) ^ 2 * (1 / 2)) ≤ ∑ x, (A x).indicator
        (fun _ => ENNReal.ofReal (vecOn ψ (tball x L) ^ 2)) V := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (tball c (L / 2))))
      refine le_trans ?_ (Finset.sum_le_sum hN)
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' ?_ le_rfl
      rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
      exact_mod_cast hcard
    refine le_trans ?_ (mul_le_mul' le_rfl hsum)
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← ENNReal.ofReal_mul (by positivity),
      show 2 / (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (1 / 2)) = 1 by field_simp, ENNReal.ofReal_one]
  have hpt : ∀ V : Site l → ℝ,
      torusSum (invDisorder lam) J
          (fun e ψ => Space.ind (fun _ r => (r : ℝ) ≤ R) e (torusRadius ψ)) (fun z => sg * V z) ≤
        ENNReal.ofReal (2 / (L : ℝ) ^ 2) * ∑ x, torusSum (invDisorder lam) J
          (fun _ ψ => (A x).indicator
            (fun _ => ENNReal.ofReal (vecOn ψ (tball x L) ^ 2)) V) (fun z => sg * V z) := by
    intro V
    simp only [torusSum]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ h => ?_
    exact (hstate V e ψ h.1 h.2).trans
      (mul_le_mul' le_rfl (Finset.sum_le_sum fun x _ => le_iSup₂_of_le ψ h le_rfl))
  -- a unit translation of the mean keeps half of the weight
  have htr : ∀ x : Site l, ∀ V ∈ A x, ∀ u : ℝ, |u| ≤ 1 → (fun z => V z +
      if z ∈ tball x (L + 4 * scaleLen lam 1) then
        u / Real.sqrt (tball x (L + 4 * scaleLen lam 1)).card else 0) ∈ A' x := by
    intro x V hV u hu
    rw [hA] at hV
    rw [hA', hL]
    have hcard : (L : ℝ) ^ 2 ≤ (tball x (L + 4 * L)).card := by
      exact_mod_cast (Nat.pow_le_pow_left (by omega : L ≤ 2 * (L + 4 * L) + 1) 2).trans
        (small_card x (by omega))
    have hsq : (L : ℝ) ≤ Real.sqrt (tball x (L + 4 * L)).card := Real.le_sqrt_of_sq_le hcard
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
    obtain ⟨c, hc⟩ : ∃ c, c = u / Real.sqrt (tball x (L + 4 * L)).card := ⟨_, rfl⟩
    rw [← hc]
    have hcl : |c| ≤ lam := by
      rw [hc, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (hL0.trans_le hsq)]
      exact hu.trans (hLlam.trans (mul_le_mul_of_nonneg_left hsq hlam.le))
    have hshift : ∀ w ∈ cbox (2 * L), torusPull x V w =
        torusPull x (fun z => V z + if z ∈ tball x (L + 4 * L) then c else 0) w + -c := by
      intro w hw
      have hw' := small_cbox.1 hw
      have hmem : ((x.1 + (w.1 : ZMod l), x.2 + (w.2 : ZMod l)) : Site l) ∈
          tball x (L + 4 * L) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le
          ((small_dist_le _ _).trans (hw'.1.trans (by omega)))
          ((small_dist_le _ _).trans (hw'.2.trans (by omega)))⟩
      simp only [torusPull]
      rw [ite_eq_left hmem]
      ring
    have h2 := formWeight_shift_le (lam := lam) hlam (cbox (2 * L)) hshift
    have hfac : |lam * -c| / lam ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), abs_mul, abs_neg, abs_of_pos hlam, sq]
      exact mul_le_mul_of_nonneg_left hcl hlam.le
    have hW0 : 0 ≤ formWeight lam lam (cbox (2 * L))
        (torusPull x (fun z => V z + if z ∈ tball x (L + 4 * L) then c else 0)) :=
      zero_le_one.trans ((formWeight_spec hlam _ _).2 le_rfl).1
    have h3 := lt_of_lt_of_le hV (h2.trans (mul_le_mul_of_nonneg_right
      (by linarith : 1 + |lam * -c| / lam ^ 2 ≤ 2) hW0))
    rw [Set.mem_ofPred_eq]
    linarith
  -- the moment bound of the weight
  have hmoment : ∫⁻ ω, ENNReal.ofReal (formWeight lam lam (cbox (2 * L)) ω ^ (16 * m)) ∂planeLaw ≤
      ENNReal.ofReal K := by
    have h := hCW lam 1 hlam hlam1 le_rfl (by rw [h1]; exact hlam1)
      (-((2 * L : ℕ) : ℤ), -((2 * L : ℕ) : ℤ)) (2 * (2 * L) + 1) (by
        rw [h1, ← hLf, hL]
        have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
        push_cast
        linarith) (16 * m)
    rw [h1] at h
    exact h.trans (ENNReal.ofReal_le_ofReal hKC)
  have hx : ∀ x : Site l, ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => (A x).indicator
        (fun _ => ENNReal.ofReal (vecOn ψ (tball x L) ^ 2)) V) (fun z => sg * V z) ∂noiseLaw l ≤
      ENNReal.ofReal (C₂ * (lam ^ 2)⁻¹ * T) * volume J *
        ENNReal.ofReal (Real.sqrt K * 2 ^ (8 * m) * y ^ m) := by
    intro x
    have h := hmk sg lam 1 T hsg hlam hlam1 le_rfl (by rw [h1]; exact hlam1) hT J hJ
      (fun E hEJ => by
        rw [h1]
        exact hE E hEJ) l x L hL.le (by rw [hL]; omega) (A x) (A' x) (hAm x) (hA'm x) (htr x)
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [h1, Real.sqrt_one, mul_one, hL, div_self hL0, one_pow, mul_one] at h
    refine h.trans (mul_le_mul' le_rfl ?_)
    have htail := small_tail hlam x (r := 2 * L) (by omega) (16 * m) (half_pos ht0) hmoment
    rw [← hA'] at htail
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
  have hSm : ∀ x : Site l, AEMeasurable (fun V => torusSum (invDisorder lam) J
      (fun _ ψ => (A x).indicator (fun _ => ENNReal.ofReal (vecOn ψ (tball x L) ^ 2)) V)
      (fun z => sg * V z)) (noiseLaw l) := by
    intro x
    have hM : 0 < invDisorder lam := inv_pos.2 (by positivity)
    have hmass : Measurable fun ψ : Site l → ℂ => ENNReal.ofReal (vecOn ψ (tball x L) ^ 2) := by
      unfold vecOn
      fun_prop
    have hs := noiseLaw_sign (l := l) hsg
    have hflip : ∀ V : Site l → ℝ, (fun z => sg * (sg * V z)) = V := fun V =>
      funext fun z => by rw [← mul_assoc, hsg2, one_mul]
    have h := torusSum_mark_aemeasurable hM hJ
      (m := fun _ W ψ => (A x).indicator
        (fun _ => ENNReal.ofReal (vecOn ψ (tball x L) ^ 2)) (fun z => sg * W z))
      (by
        classical
        simp only [Set.indicator_apply]
        exact Measurable.ite ((hs.measurable.comp (measurable_fst.comp measurable_snd)) (hAm x))
          (hmass.comp measurable_snd.snd) measurable_const)
      (fun _ W ψ c hc => by
        have hv : vecOn (c • ψ) (tball x L) = vecOn ψ (tball x L) := by simp [vecOn, hc]
        simp only [hv])
    refine (h.comp_quasiMeasurePreserving hs.quasiMeasurePreserving).congr
      (ae_of_all _ fun V => ?_)
    simp only [Function.comp_def, hflip]
  have hsgm : MeasurableEmbedding fun (V : Site l → ℝ) z => sg * V z := by
    rcases hsg with rfl | rfl
    · simp only [one_mul]
      exact MeasurableEmbedding.id
    · simp only [neg_one_mul]
      exact (MeasurableEquiv.neg (Site l → ℝ)).measurableEmbedding
  have hrhs := (noiseLaw_sign (l := l) hsg).lintegral_comp_emb hsgm
    (torusSum (invDisorder lam) J fun e ψ =>
      Space.ind (fun _ r => (r : ℝ) ≤ R) e (torusRadius ψ))
  simp only [Space.intensity]
  rw [← hrhs]
  refine (ENNReal.div_le_div_right (lintegral_mono hpt) _).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun x _ => hSm x]
  refine (ENNReal.div_le_div_right
    (mul_le_mul' le_rfl (Finset.sum_le_sum fun x _ => hx x)) _).trans ?_
  have hsites : (Fintype.card (Site l) : ℝ≥0∞) = (l : ℝ≥0∞) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hl2 : (l : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.ne')
  have hl3 : (l : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hre : ∀ a b d : ℝ, 0 ≤ a → 0 ≤ b → ENNReal.ofReal a *
      (ENNReal.ofReal b * volume J * ENNReal.ofReal d) = ENNReal.ofReal (a * b * d) * volume J := by
    intro a b d ha hb
    rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
    ring
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsites, mul_left_comm, mul_comm,
    ENNReal.mul_div_cancel_right hl2 hl3, hre _ _ _ (by positivity) (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hinv : 2 / (L : ℝ) ^ 2 * (C₂ * (lam ^ 2)⁻¹ * T) = 2 * C₂ * T * ((lam * L) ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv]
    ring
  have hle : ((lam * L) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLlam)
  rw [hinv]
  calc 2 * C₂ * T * ((lam * L) ^ 2)⁻¹ * (Real.sqrt K * 2 ^ (8 * m) * y ^ m)
      ≤ 2 * C₂ * T * 1 * (Real.sqrt K * 2 ^ (8 * m) * (lam * (R + 1) * Real.sqrt T) ^ m) := by
        gcongr
    _ = 2 * C₂ * (Real.sqrt K * 2 ^ (8 * m)) * T * (lam * (R + 1) * Real.sqrt T) ^ m := by ring
    _ ≤ _ := by
        gcongr
        exact le_max_right _ _

/-! ### The density of small radii -/

/-- (5.11) [pt:compactdos] on tori. -/
theorem compact_density {T q : ℝ} (hT : 1 ≤ T) (hq : 0 < q) : ∃ b c C r₀ lam₀ : ℝ, 0 < b ∧ 0 < c ∧
    0 < C ∧ 0 < r₀ ∧ 0 < lam₀ ∧ ∀ sg lam : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ lam₀ →
    ∀ J : Set ℝ, MeasurableSet J → (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ T * lam ^ 2) →
    ∀ (l : ℕ) (hl : 0 < l), r₀ / lam ≤ l →
      let X := Space.torus l hl
      ENNReal.ofReal c * volume J ≤ X.total (invDisorder lam) J (fun _ => 1) ∧
        X.total (invDisorder lam) J (fun _ => 1) ≤ ENNReal.ofReal C * volume J ∧
        X.intensity (invDisorder lam) J (Space.ind fun _ r => lam * r ≤ b) ≤
          ENNReal.ofReal q * X.total (invDisorder lam) J fun _ => 1 := by
  obtain ⟨r₁, c₁, C₁, hr₁, hc₁, hC₁, hld⟩ := local_density
  obtain ⟨r₂, C₂, hr₂, hC₂, hsm⟩ := small_cores_le (m := 1) le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = c₁ * Real.exp (-(C₁ * T ^ 2)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  have hT0 : 0 < T := by linarith
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  obtain ⟨b, hb⟩ : ∃ b, b = q * c / (2 * C₂ * T * Real.sqrt T) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    positivity
  refine ⟨b, c, C₁ * T, max r₁ r₂, min (1 / 4) b, hb0, hc0, by positivity,
    lt_max_of_lt_left hr₁, lt_min (by norm_num) hb0, ?_⟩
  intro sg lam hsg hlam hlam0 J hJ hE l hl hlen X
  have h4 : lam ≤ 1 / 4 := hlam0.trans (min_le_left _ _)
  have hlb : lam ≤ b := hlam0.trans (min_le_right _ _)
  have hl1 : r₁ / lam ≤ l := (div_le_div_of_nonneg_right (le_max_left _ _) hlam.le).trans hlen
  have hl2 : r₂ / lam ≤ l := (div_le_div_of_nonneg_right (le_max_right _ _) hlam.le).trans hlen
  obtain ⟨hlo, hhi⟩ := hld sg lam T hsg hlam h4 hT J hJ hE l hl hl1
  rw [← hc] at hlo
  refine ⟨hlo, hhi, ?_⟩
  have hind : (Space.ind fun _ r => lam * r ≤ b) = Space.ind fun _ r => (r : ℝ) ≤ b / lam := by
    refine congrArg Space.ind ?_
    funext e r
    rw [le_div_iff₀ hlam, mul_comm]
  rw [hind]
  refine (hsm sg lam T hsg hlam h4 hT J hJ hE l hl hl2 (b / lam) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul' le_rfl hlo)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hq.le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have e : lam * (b / lam + 1) = b + lam := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hlam.ne']
  have hqc : q * c = C₂ * T * ((b + b) * Real.sqrt T) := by
    rw [hb]
    field_simp
    ring
  rw [pow_one, e, hqc]
  gcongr

end AndersonEdge
