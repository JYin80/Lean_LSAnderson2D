module

public import AndersonEdge.Cuts.Operator

/-!
# The inner square of the periodic cut

The square `D` of `m × m` sites centred at `x` in a torus of side `l ≥ m`, and its coordinates in
the torus of side `m`, §10.3 [ss:two-cuts:3]. Distances, the law of the potential and the entries
of `K` at interior rows are compared.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The site of the outer torus over the site `z` of the torus of side `m`, in the lift centred at
`x`, §10.3 [ss:two-cuts:3]. -/
def liftSite {l m : ℕ} (x : Site l) (z : Site m) : Site l :=
  (x.1 + (z.1.valMinAbs : ZMod l), x.2 + (z.2.valMinAbs : ZMod l))

/-- The square `D` of `m × m` sites centred at `x`, §10.3 [ss:two-cuts:3]. -/
def liftSquare {l : ℕ} (x : Site l) (m : ℕ) [NeZero m] : Finset (Site l) :=
  Finset.univ.image (liftSite (m := m) x)

/-- The coordinate in the torus of side `m` of a site of `D`, §10.3 [ss:two-cuts:3]. -/
def liftBack {l : ℕ} (m : ℕ) (x y : Site l) : Site m :=
  (((y.1 - x.1).valMinAbs : ZMod m), ((y.2 - x.2).valMinAbs : ZMod m))

/-- The alternating sign in the lift centred at `x`, `1` at the upper edge, end of
§10.5 [ss:two-cuts:5]. -/
def liftSign {l : ℕ} (sg : ℝ) (x y : Site l) : ℂ :=
  stagger sg ((y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs)

variable {l m : ℕ} [NeZero l] [NeZero m]

/-- The representative of `k` modulo `n` is `k` on the range `(-n / 2, n / 2]`. -/
private theorem lift_valMinAbs {n : ℕ} [NeZero n] {k : ℤ} (h₁ : -(n : ℤ) < k * 2)
    (h₂ : k * 2 ≤ n) : (k : ZMod n).valMinAbs = k :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, h₁, h₂⟩

/-- If `2 |k| ≤ n` then the representative of `k` modulo `n` has absolute value `|k|`. -/
private theorem lift_natAbs_valMinAbs {n : ℕ} [NeZero n] {k : ℤ} (h : 2 * k.natAbs ≤ n) :
    (k : ZMod n).valMinAbs.natAbs = k.natAbs := by
  have hn := NeZero.pos n
  by_cases hk : -(n : ℤ) < k * 2
  · rw [lift_valMinAbs hk (by omega)]
  · have h' : ((-k : ℤ) : ZMod n).valMinAbs = -k := lift_valMinAbs (by omega) (by omega)
    rw [← ZMod.natAbs_valMinAbs_neg, ← Int.cast_neg, h', Int.natAbs_neg]

/-- A representative of side `m ≤ l` is also the representative modulo `l`. -/
private theorem lift_valMinAbs_coe (hm : m ≤ l) (a : ZMod m) :
    (a.valMinAbs : ZMod l).valMinAbs = a.valMinAbs := by
  have h := a.valMinAbs_mem_Ioc
  exact lift_valMinAbs (by have := h.1; omega) (by have := h.2; omega)

/-- A step that stays in the range of representatives adds to the representative. -/
private theorem lift_valMinAbs_add (a : ZMod m) (k : ℤ)
    (h : 2 * (a.valMinAbs.natAbs + k.natAbs) < m) :
    (a + (k : ZMod m)).valMinAbs = a.valMinAbs + k := by
  have e : a + (k : ZMod m) = ((a.valMinAbs + k : ℤ) : ZMod m) := by
    rw [Int.cast_add, ZMod.coe_valMinAbs]
  rw [e]
  exact lift_valMinAbs (by omega) (by omega)

/-- The cyclic distance is the absolute value of the representative of the difference. -/
private theorem lift_cyclicDist {n : ℕ} [NeZero n] (x y : ZMod n) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The distance on the torus in terms of the representatives of the differences. -/
private theorem lift_torusDist {n : ℕ} [NeZero n] (x y : Site n) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, lift_cyclicDist, lift_cyclicDist]

/-- The distance from the centre is the same on the two tori. -/
private theorem lift_torusDist_centre (hm : m ≤ l) (x : Site l) (a : Site m) :
    torusDist (liftSite x a) x = torusDist a 0 := by
  simp only [lift_torusDist, liftSite, add_sub_cancel_left, lift_valMinAbs_coe hm, Prod.fst_zero,
    Prod.snd_zero, sub_zero]

/-- The coordinates in the lift are inverse to the embedding of the square,
§10.3 [ss:two-cuts:3]. -/
theorem liftBack_liftSite (hm : m ≤ l) (sg : ℝ) (x : Site l) (z : Site m) :
    liftBack m x (liftSite x z) = z ∧
      liftSign sg x (liftSite x z) = stagger sg (z.1.valMinAbs, z.2.valMinAbs) := by
  have h₁ : ((liftSite x z).1 - x.1).valMinAbs = z.1.valMinAbs := by
    simp only [liftSite, add_sub_cancel_left, lift_valMinAbs_coe hm]
  have h₂ : ((liftSite x z).2 - x.2).valMinAbs = z.2.valMinAbs := by
    simp only [liftSite, add_sub_cancel_left, lift_valMinAbs_coe hm]
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · simp only [liftBack, h₁, ZMod.coe_valMinAbs]
  · simp only [liftBack, h₂, ZMod.coe_valMinAbs]
  · simp only [liftSign, h₁, h₂]

/-- The embedding of the square is injective. -/
private theorem lift_injective (hm : m ≤ l) (x : Site l) :
    Function.Injective (liftSite (m := m) x) :=
  Function.LeftInverse.injective (g := liftBack m x) fun z => (liftBack_liftSite hm 1 x z).1

/-- The square contains the balls of diameter less than `m` about its centre and lies within
distance `m / 2`, §10.3 [ss:two-cuts:3]. -/
theorem mem_liftSquare (hm : m ≤ l) (x y : Site l) :
    (2 * torusDist y x < m → y ∈ liftSquare x m) ∧
      (y ∈ liftSquare x m → 2 * torusDist y x ≤ m) := by
  constructor
  · intro h
    rw [lift_torusDist] at h
    refine Finset.mem_image.2 ⟨liftBack m x y, Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · change x.1 + ((((y.1 - x.1).valMinAbs : ZMod m).valMinAbs : ℤ) : ZMod l) = y.1
      rw [lift_valMinAbs (by omega) (by omega), ZMod.coe_valMinAbs, add_sub_cancel]
    · change x.2 + ((((y.2 - x.2).valMinAbs : ZMod m).valMinAbs : ℤ) : ZMod l) = y.2
      rw [lift_valMinAbs (by omega) (by omega), ZMod.coe_valMinAbs, add_sub_cancel]
  · intro h
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h
    rw [lift_torusDist_centre hm, lift_torusDist, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero]
    have h₁ := z.1.natAbs_valMinAbs_le
    have h₂ := z.2.natAbs_valMinAbs_le
    omega

/-- Near the centre the distances on the two tori agree, §10.3 [ss:two-cuts:3]. -/
theorem torusDist_liftSite (hm : m ≤ l) (x : Site l) (a b : Site m) :
    torusDist (liftSite x a) x = torusDist a 0 ∧
      (2 * (torusDist a 0 + torusDist b 0) ≤ m →
        torusDist (liftSite x a) (liftSite x b) = torusDist a b) := by
  refine ⟨lift_torusDist_centre hm x a, fun h => ?_⟩
  simp only [lift_torusDist a 0, lift_torusDist b 0, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  have key : ∀ (c : ZMod l) (s t : ZMod m), 2 * (s.valMinAbs - t.valMinAbs).natAbs ≤ m →
      (c + (s.valMinAbs : ZMod l) - (c + (t.valMinAbs : ZMod l))).valMinAbs.natAbs =
        (s - t).valMinAbs.natAbs := by
    intro c s t hst
    have el : c + (s.valMinAbs : ZMod l) - (c + (t.valMinAbs : ZMod l)) =
        ((s.valMinAbs - t.valMinAbs : ℤ) : ZMod l) := by
      rw [add_sub_add_left_eq_sub, Int.cast_sub]
    have em : s - t = ((s.valMinAbs - t.valMinAbs : ℤ) : ZMod m) := by
      rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    rw [el, em, lift_natAbs_valMinAbs (by omega), lift_natAbs_valMinAbs hst]
  rw [lift_torusDist, lift_torusDist]
  simp only [liftSite]
  rw [key _ _ _ (by omega), key _ _ _ (by omega)]

/-- A ball inside the square is the image of the ball of the torus of side `m`,
§10.3 [ss:two-cuts:3]. -/
theorem tball_liftSite (hm : m ≤ l) (x : Site l) (z : Site m) {r : ℕ}
    (h : 2 * (torusDist z 0 + r) < m) :
    (tball z r).image (liftSite x) = tball (liftSite x z) r := by
  simp only [lift_torusDist z 0, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  ext y
  simp only [tball, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [lift_torusDist] at hw ⊢
    have key : ∀ (c : ZMod l) (s t : ZMod m), (s - t).valMinAbs.natAbs ≤ r →
        2 * (t.valMinAbs.natAbs + r) < m →
        (c + (s.valMinAbs : ZMod l) - (c + (t.valMinAbs : ZMod l))).valMinAbs.natAbs ≤ r := by
      intro c s t hst ht
      have es : s.valMinAbs = t.valMinAbs + (s - t).valMinAbs := by
        conv_lhs => rw [show s = t + ((s - t).valMinAbs : ZMod m) by
          rw [ZMod.coe_valMinAbs, add_sub_cancel]]
        exact lift_valMinAbs_add t _ (by omega)
      rw [add_sub_add_left_eq_sub, es, Int.cast_add, add_sub_cancel_left,
        lift_natAbs_valMinAbs (by omega)]
      exact hst
    exact max_le (key _ _ _ ((le_max_left _ _).trans hw) (by omega))
      (key _ _ _ ((le_max_right _ _).trans hw) (by omega))
  · intro hy
    rw [lift_torusDist] at hy
    have key : ∀ (c v : ZMod l) (t : ZMod m),
        (v - (c + (t.valMinAbs : ZMod l))).valMinAbs.natAbs ≤ r →
        2 * (t.valMinAbs.natAbs + r) < m →
        ∃ s : ZMod m, (s - t).valMinAbs.natAbs ≤ r ∧ c + (s.valMinAbs : ZMod l) = v := by
      intro c v t hv ht
      set k := (v - (c + (t.valMinAbs : ZMod l))).valMinAbs with hk
      refine ⟨t + (k : ZMod m), ?_, ?_⟩
      · rw [add_sub_cancel_left, lift_natAbs_valMinAbs (by omega)]
        exact hv
      · rw [lift_valMinAbs_add t k (by omega), Int.cast_add, ← add_assoc, hk, ZMod.coe_valMinAbs,
          add_sub_cancel]
    obtain ⟨s₁, hs₁, e₁⟩ := key x.1 y.1 z.1 ((le_max_left _ _).trans hy) (by omega)
    obtain ⟨s₂, hs₂, e₂⟩ := key x.2 y.2 z.2 ((le_max_right _ _).trans hy) (by omega)
    refine ⟨(s₁, s₂), ?_, Prod.ext e₁ e₂⟩
    rw [lift_torusDist]
    exact max_le hs₁ hs₂

/-- The values of the potential on the square have the law of the potential on the torus of side
`m`, §10.3 [ss:two-cuts:3]. -/
theorem noiseLaw_liftSite (hm : m ≤ l) (x : Site l) :
    MeasurePreserving (fun (V : Site l → ℝ) (z : Site m) => V (liftSite x z)) (noiseLaw l)
      (noiseLaw m) := by
  classical
  let e : Site m ≃ {y : Site l // ∃ z : Site m, liftSite x z = y} :=
    Equiv.ofInjective _ (lift_injective hm x)
  have hsplit := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) (fun y => ∃ z : Site m, liftSite x z = y)
  have hre := (measurePreserving_piCongrLeft (α := fun _ => ℝ)
    (fun _ => ProbabilityTheory.gaussianReal 0 1) e).symm
  exact hre.comp (measurePreserving_fst.comp hsplit)

/-- The square of an alternating sign is `1`. -/
private theorem lift_stagger_sq (sg : ℝ) (y : Plane) : stagger sg y * stagger sg y = 1 := by
  unfold stagger
  split_ifs <;> simp

/-- The product of the alternating signs at two sites of opposite parity is the sign of the
edge. -/
private theorem lift_stagger_mul {sg : ℝ} (hsg : IsEdgeSign sg) (y y' : Plane)
    (h : Odd (y'.1 + y'.2 - (y.1 + y.2))) : stagger sg y * stagger sg y' = sg := by
  rcases hsg with rfl | rfl
  · have e : (1 : ℝ) ≠ -1 := by norm_num
    simp [stagger, e]
  · have h' : Odd (y'.1 + y'.2) ↔ ¬Odd (y.1 + y.2) := by
      rw [Int.odd_iff] at h
      rw [Int.odd_iff, Int.odd_iff]
      omega
    by_cases h0 : Odd (y.1 + y.2) <;> simp [stagger, h', h0]

/-- At an interior row one step of the hopping is the same on the two tori, and the alternating
signs at its two ends multiply to the sign of the edge. -/
private theorem lift_bond {sg : ℝ} (hsg : IsEdgeSign sg) (hm : m ≤ l) (x : Site l) (a b : Site m)
    (ha : 2 * torusDist a 0 + 3 ≤ m) {s t : ℤ} (hst : s.natAbs + t.natAbs = 1) :
    (sg : ℂ) * (if liftSite x b = liftSite x a + ((s : ZMod l), (t : ZMod l)) then 1 else 0) =
      stagger sg (a.1.valMinAbs, a.2.valMinAbs) * stagger sg (b.1.valMinAbs, b.2.valMinAbs) *
        (if b = a + ((s : ZMod m), (t : ZMod m)) then 1 else 0) := by
  simp only [lift_torusDist a 0, Prod.fst_zero, Prod.snd_zero, sub_zero] at ha
  have h₁ : (a.1 + (s : ZMod m)).valMinAbs = a.1.valMinAbs + s :=
    lift_valMinAbs_add _ _ (by omega)
  have h₂ : (a.2 + (t : ZMod m)).valMinAbs = a.2.valMinAbs + t :=
    lift_valMinAbs_add _ _ (by omega)
  have hlift : liftSite x (a + ((s : ZMod m), (t : ZMod m))) =
      liftSite x a + ((s : ZMod l), (t : ZMod l)) := by
    refine Prod.ext ?_ ?_
    · change x.1 + (((a.1 + (s : ZMod m)).valMinAbs : ℤ) : ZMod l) =
        x.1 + (a.1.valMinAbs : ZMod l) + (s : ZMod l)
      rw [h₁, Int.cast_add, add_assoc]
    · change x.2 + (((a.2 + (t : ZMod m)).valMinAbs : ℤ) : ZMod l) =
        x.2 + (a.2.valMinAbs : ZMod l) + (t : ZMod l)
      rw [h₂, Int.cast_add, add_assoc]
  have hiff : liftSite x b = liftSite x a + ((s : ZMod l), (t : ZMod l)) ↔
      b = a + ((s : ZMod m), (t : ZMod m)) := by
    rw [← hlift]
    exact (lift_injective hm x).eq_iff
  by_cases hb : b = a + ((s : ZMod m), (t : ZMod m))
  · rw [ite_eq_left (hiff.2 hb), ite_eq_left hb, mul_one, mul_one]
    subst hb
    refine (lift_stagger_mul hsg _ _ ?_).symm
    change Odd ((a.1 + (s : ZMod m)).valMinAbs + (a.2 + (t : ZMod m)).valMinAbs -
      (a.1.valMinAbs + a.2.valMinAbs))
    rw [h₁, h₂, Int.odd_iff]
    omega
  · rw [ite_eq_right (mt hiff.1 hb), ite_eq_right hb, mul_zero, mul_zero]

/-- On a side of at least two sites no step of the hopping returns to its start. -/
private theorem lift_hopping_self {n : ℕ} [NeZero n] (hn : 1 < n) (p : Site n) :
    hopping n p p = 0 := by
  have : Fact (1 < n) := ⟨hn⟩
  simp [hopping, Prod.ext_iff, eq_sub_iff_add_eq]

/-- At an interior row the periodic closure with ordinary hopping in the alternating coordinates has
the entries of `K`, for both signs and every parity of `m` and `l`, end of
§10.5 [ss:two-cuts:5]. -/
theorem torusK_liftSite {sg : ℝ} (hsg : IsEdgeSign sg) (hm : m ≤ l) (lam κ E : ℝ)
    (V : Site l → ℝ) (x : Site l) (a b : Site m) (ha : 2 * torusDist a 0 + 3 ≤ m) :
    torusK sg lam κ E V (liftSite x a) (liftSite x b) =
      stagger sg (a.1.valMinAbs, a.2.valMinAbs) * stagger sg (b.1.valMinAbs, b.2.valMinAbs) *
        torusK 1 lam κ E (fun z => V (liftSite x z)) a b := by
  by_cases hab : a = b
  · subst hab
    have hl := lift_hopping_self (n := l) (by omega) (liftSite x a)
    have hm' := lift_hopping_self (n := m) (by omega) a
    rw [lift_stagger_sq, one_mul]
    simp [torusK, torusH, hl, hm']
  · have hne : liftSite x a ≠ liftSite x b := (lift_injective hm x).ne hab
    have hhop : (sg : ℂ) * hopping l (liftSite x a) (liftSite x b) =
        stagger sg (a.1.valMinAbs, a.2.valMinAbs) * stagger sg (b.1.valMinAbs, b.2.valMinAbs) *
          hopping m a b := by
      have h₁ := lift_bond hsg hm x a b ha (s := 1) (t := 0) rfl
      have h₂ := lift_bond hsg hm x a b ha (s := -1) (t := 0) rfl
      have h₃ := lift_bond hsg hm x a b ha (s := 0) (t := 1) rfl
      have h₄ := lift_bond hsg hm x a b ha (s := 0) (t := -1) rfl
      simp only [Int.cast_one, Int.cast_zero, Int.cast_neg] at h₁ h₂ h₃ h₄
      simp only [hopping, Matrix.of_apply, sub_eq_add_neg, Prod.neg_mk, neg_zero, mul_add]
      rw [h₁, h₂, h₃, h₄]
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply_ne hne, Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hne,
      Matrix.diagonal_apply_ne _ hab, smul_eq_mul, Complex.ofReal_one]
    linear_combination (-(κ : ℂ)) * hhop

end AndersonEdge
