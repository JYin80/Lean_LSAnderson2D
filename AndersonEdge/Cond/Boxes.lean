module

public import AndersonEdge.Cuts.Operator
public import AndersonEdge.Form.LocalForm

/-!
# Disjoint squares of a torus

The torus of side `l` contains `⌊l / m⌋²` disjoint squares of side `m`. "Periodize each square using
its original independent site variables": the fields of the periodized squares are independent, and
each has the law of the noise on the torus of side `m`. §70.2 [ss:conditional:2].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The positions of the `⌊l / m⌋²` disjoint squares, §70.2 [ss:conditional:2]. -/
abbrev CellIndex (l m : ℕ) : Type := Fin (l / m) × Fin (l / m)

/-- The site of the large torus at the position `i`, with representatives in `[0, m)`, of the square
with corner `m c`, §70.2 [ss:conditional:2]. -/
def cellSite {l m : ℕ} (c : CellIndex l m) (i : Site m) : Site l :=
  (((m * c.1 + i.1.val : ℕ) : ZMod l), ((m * c.2 + i.2.val : ℕ) : ZMod l))

/-- The field of the periodized square `c`: "its original independent site variables",
§70.2 [ss:conditional:2]. -/
def cellNoise {l : ℕ} (m : ℕ) (ω : Site l → ℝ) (c : CellIndex l m) : Site m → ℝ :=
  fun i => ω (cellSite c i)

/-- The site `i` of a square of side `m` has depth at least `ρ`: the ball of radius `ρ - 1` about it
does not meet the seam, §70.2 [ss:conditional:2]. -/
def DeepSite {m : ℕ} (ρ : ℕ) (i : Site m) : Prop :=
  (ρ ≤ i.1.val ∧ i.1.val + ρ ≤ m) ∧ ρ ≤ i.2.val ∧ i.2.val + ρ ≤ m

open Classical in
/-- The collar of a square: the sites of depth below `ρ`, "the collars wrapping around their own
seams", §70.2 [ss:conditional:2]. -/
def shallowSites (m ρ : ℕ) [NeZero m] : Finset (Site m) := Finset.univ.filter fun i => ¬DeepSite ρ i

open Classical in
/-- "The unused strips and boundary collars" of the large torus: the sites that are not at depth `ρ`
in one of the squares, §70.2 [ss:conditional:2]. -/
def straySites (l m ρ : ℕ) [NeZero l] : Finset (Site l) :=
  Finset.univ.filter fun x => ¬∃ (c : CellIndex l m) (i : Site m), DeepSite ρ i ∧ x = cellSite c i

variable {l m : ℕ} [NeZero m]

omit [NeZero m] in
/-- A position in a square, at distance below `m` from its corner, is below `l`. -/
private lemma boxes_lt (a : Fin (l / m)) {r : ℕ} (hr : r < m) : m * a + r < l := by
  have h1 : (a : ℕ) + 1 ≤ l / m := a.isLt
  have h2 : m * (a + 1) ≤ m * (l / m) := Nat.mul_le_mul_left _ h1
  have h3 := Nat.mul_div_le l m
  rw [mul_add, mul_one] at h2
  omega

omit [NeZero m] in
/-- One coordinate of the site determines the square and the position in it. -/
private lemma boxes_coord (hm : 0 < m) {a b : Fin (l / m)} {r t : ℕ} (hr : r < m) (ht : t < m)
    (h : ((m * a + r : ℕ) : ZMod l) = ((m * b + t : ℕ) : ZMod l)) : a = b ∧ r = t := by
  have h1 := boxes_lt a hr
  have h2 := boxes_lt b ht
  have h3 : m * (a : ℕ) + r = m * b + t := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  have h4 : (a : ℕ) = b := by
    have e1 : (m * (a : ℕ) + r) / m = a := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
    have e2 : (m * (b : ℕ) + t) / m = b := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ht, add_zero]
    rw [← e1, ← e2, h3]
  exact ⟨Fin.ext h4, by rw [h4] at h3; omega⟩

/-- The squares are disjoint, and different positions in a square are different sites,
§70.2 [ss:conditional:2]. -/
theorem cellSite_injective :
    Function.Injective fun p : CellIndex l m × Site m => cellSite p.1 p.2 := by
  rintro ⟨⟨a, b⟩, ⟨i, j⟩⟩ ⟨⟨a', b'⟩, ⟨i', j'⟩⟩ h
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨p1, p2⟩ := boxes_coord hm (ZMod.val_lt i) (ZMod.val_lt i') h1
  obtain ⟨q1, q2⟩ := boxes_coord hm (ZMod.val_lt j) (ZMod.val_lt j') h2
  have p1' : a = a' := p1
  have q1' : b = b' := q1
  rw [p1', q1', ZMod.val_injective _ p2, ZMod.val_injective _ q2]

/-- Independent standard Gaussians read along an injective map of the indices. -/
private lemma boxes_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] {φ : κ → ι}
    (hφ : Function.Injective φ) :
    MeasurePreserving (fun (ω : ι → ℝ) k => ω (φ k))
      (Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1)
      (Measure.pi fun _ : κ => ProbabilityTheory.gaussianReal 0 1) := by
  classical
  have hmeas : Measurable fun (ω : ι → ℝ) (k : κ) => ω (φ k) := by fun_prop
  refine ⟨hmeas, (Measure.pi_eq fun t ht => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hset : (fun (ω : ι → ℝ) k => ω (φ k)) ⁻¹' Set.univ.pi t =
      Set.univ.pi (Function.extend φ t fun _ => Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      by_cases hi : ∃ k, φ k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [hφ.extend_apply]
        exact h k
      · rw [Function.extend_apply' _ _ _ hi]
        exact Set.mem_univ _
    · intro h k
      have := h (φ k)
      rwa [hφ.extend_apply] at this
  rw [hset, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image φ)),
    Finset.prod_image fun x _ y _ h => hφ h]
  · exact Finset.prod_congr rfl fun k _ => by rw [hφ.extend_apply]
  · intro i _ hi
    rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi (by simp [← hk]), measure_univ]

/-- **The joint law of the periodized squares, §70.2 [ss:conditional:2]**: "these are identically
distributed boxes", and they are independent. -/
theorem cellNoise_law [NeZero l] : MeasurePreserving (fun ω : Site l → ℝ => cellNoise m ω)
    (noiseLaw l) (Measure.pi fun _ : CellIndex l m => noiseLaw m) := by
  have h1 := boxes_reindex (ι := Site l) (κ := CellIndex l m × Site m)
    (φ := fun p => cellSite p.1 p.2) cellSite_injective
  have : IsProbabilityMeasure (noiseLaw m) := by unfold noiseLaw; infer_instance
  have h2 : MeasurePreserving (MeasurableEquiv.curry (CellIndex l m) (Site m) ℝ)
      (Measure.pi fun _ : CellIndex l m × Site m => ProbabilityTheory.gaussianReal 0 1)
      (Measure.pi fun _ : CellIndex l m => noiseLaw m) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, (Measure.pi_eq_generateFrom
      (C := fun _ => Set.pi Set.univ '' Set.pi Set.univ fun _ => {s : Set ℝ | MeasurableSet s})
      (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
      (fun _ => ⟨fun _ => Set.univ, fun _ => ⟨fun _ => Set.univ,
        fun _ _ => (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)), Set.pi_univ _⟩,
        fun _ => measure_lt_top _ _, Set.iUnion_const _⟩) fun s hs => ?_).symm⟩
    choose t ht hts using hs
    have hts' : s = fun c => Set.univ.pi (t c) := funext fun c => (hts c).symm
    have ht' : ∀ c i, MeasurableSet (t c i) := fun c i => ht c i (Set.mem_univ _)
    rw [MeasurableEquiv.map_apply]
    have e : (MeasurableEquiv.curry (CellIndex l m) (Site m) ℝ) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun p : CellIndex l m × Site m => t p.1 p.2 := by
      ext ω
      simp only [hts', Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h p => h p.1 p.2, fun h c i => h (c, i)⟩
    rw [e, Measure.pi_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [hts', noiseLaw, Measure.pi_pi]
  exact h2.comp h1

/-- The representative of `i + y` when no reduction modulo `m` occurs. -/
private lemma boxes_val_add (i : ZMod m) (y : ℤ) (h0 : 0 ≤ (i.val : ℤ) + y)
    (h1 : (i.val : ℤ) + y < m) : (((i + (y : ZMod m)).val : ℕ) : ℤ) = i.val + y := by
  have e : i + (y : ZMod m) = (((i.val : ℤ) + y : ℤ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

/-- A step inside a square is the same step on the large torus, in one coordinate. -/
private lemma boxes_shift (a : ℕ) (i : ZMod m) (y : ℤ) (h0 : 0 ≤ (i.val : ℤ) + y)
    (h1 : (i.val : ℤ) + y < m) :
    ((m * a + i.val : ℕ) : ZMod l) + (y : ZMod l) =
      ((m * a + (i + (y : ZMod m)).val : ℕ) : ZMod l) := by
  have h2 := boxes_val_add i y h0 h1
  have : ((m * a + (i + (y : ZMod m)).val : ℕ) : ZMod l) =
      (((m * a : ℕ) : ℤ) + (((i + (y : ZMod m)).val : ℕ) : ℤ) : ℤ) := by
    push_cast
    ring
  rw [this, h2]
  push_cast
  ring

/-- About a site of depth at least `ρ` the field of the square and the field of the large torus
agree on the ball of radius `ρ - 1`, for every parity of the two sides, §70.2 [ss:conditional:2]. -/
theorem cellNoise_pull (ω : Site l → ℝ) (c : CellIndex l m) {ρ : ℕ} {i : Site m} (hi : DeepSite ρ i)
    {y : Plane} (hy : planeDist y 0 < ρ) :
    torusPull (cellSite c i) ω y = torusPull i (cellNoise m ω c) y := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hi
  have b1 := (le_max_left (y.1 - 0).natAbs (y.2 - 0).natAbs).trans_lt hy
  have b2 := (le_max_right (y.1 - 0).natAbs (y.2 - 0).natAbs).trans_lt hy
  rw [sub_zero] at b1 b2
  unfold torusPull cellNoise cellSite
  rw [boxes_shift c.1 i.1 y.1 (by omega) (by omega),
    boxes_shift c.2 i.2 y.2 (by omega) (by omega)]

/-- A site near `x` is `x` plus a small step. -/
private lemma boxes_near [NeZero l] {z x : ZMod l} {σ : ℕ} (h : cyclicDist z x ≤ σ) :
    ∃ y : ℤ, y.natAbs ≤ σ ∧ z = x + (y : ZMod l) := by
  rcases min_le_iff.1 h with h | h
  · refine ⟨((z - x).val : ℕ), by rw [Int.natAbs_natCast]; exact h, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · refine ⟨-((x - z).val : ℕ), by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact h, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring

/-- A step of length at most `σ` from depth `ρ + σ` stays at depth `ρ`, in one coordinate. -/
private lemma boxes_deep {ρ σ : ℕ} (hρ : 1 ≤ ρ) {i : ZMod m} (h0 : ρ + σ ≤ i.val)
    (h1 : i.val + (ρ + σ) ≤ m) {y : ℤ} (hy : y.natAbs ≤ σ) :
    0 ≤ (i.val : ℤ) + y ∧ (i.val : ℤ) + y < m ∧ ρ ≤ (i + (y : ZMod m)).val ∧
      (i + (y : ZMod m)).val + ρ ≤ m := by
  have e := boxes_val_add i y (by omega) (by omega)
  omega

/-- The ball of radius `σ` about a site of depth `ρ + σ`, `ρ ≥ 1`, consists of sites of depth `ρ`
in the same square, on the large torus and on the periodized square,
§70.2 [ss:conditional:2]. -/
theorem deep_ball [NeZero l] (c : CellIndex l m) {ρ σ : ℕ} (hρ : 1 ≤ ρ) {i : Site m}
    (hi : DeepSite (ρ + σ) i) :
    (∀ z : Site l, torusDist z (cellSite c i) ≤ σ → ∃ j : Site m, DeepSite ρ j ∧ z = cellSite c j) ∧
      ∀ j : Site m, torusDist j i ≤ σ → DeepSite ρ j := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hi
  constructor
  · intro z hz
    obtain ⟨y, h1, h2⟩ := boxes_near ((le_max_left _ _).trans hz)
    obtain ⟨y', h1', h2'⟩ := boxes_near ((le_max_right _ _).trans hz)
    obtain ⟨p1, p2, p3, p4⟩ := boxes_deep hρ a1 a2 h1
    obtain ⟨q1, q2, q3, q4⟩ := boxes_deep hρ a3 a4 h1'
    refine ⟨(i.1 + (y : ZMod m), i.2 + (y' : ZMod m)), ⟨⟨p3, p4⟩, q3, q4⟩, Prod.ext ?_ ?_⟩
    · rw [h2]
      exact boxes_shift c.1 i.1 y p1 p2
    · rw [h2']
      exact boxes_shift c.2 i.2 y' q1 q2
  · intro j hj
    obtain ⟨y, h1, h2⟩ := boxes_near ((le_max_left _ _).trans hj)
    obtain ⟨y', h1', h2'⟩ := boxes_near ((le_max_right _ _).trans hj)
    obtain ⟨-, -, p3, p4⟩ := boxes_deep hρ a1 a2 h1
    obtain ⟨-, -, q3, q4⟩ := boxes_deep hρ a3 a4 h1'
    exact ⟨⟨by rw [h2]; exact p3, by rw [h2]; exact p4⟩, by rw [h2']; exact q3,
      by rw [h2']; exact q4⟩

/-- The number of sites in the collar of a square, §70.2 [ss:conditional:2]. -/
theorem shallow_card (m ρ : ℕ) [NeZero m] : (shallowSites m ρ).card ≤ 4 * ρ * m := by
  classical
  have h1 : ((Finset.univ : Finset (ZMod m)).filter fun a => ¬(ρ ≤ a.val ∧ a.val + ρ ≤ m)).card ≤
      2 * ρ := by
    have : ((Finset.univ : Finset (ZMod m)).filter fun a => ¬(ρ ≤ a.val ∧ a.val + ρ ≤ m)).card ≤
        (Finset.range ρ ∪ Finset.Ico (m + 1 - ρ) m).card := by
      refine Finset.card_le_card_of_injOn ZMod.val (fun a ha => ?_)
        ((ZMod.val_injective m).injOn)
      have h2 := (Finset.mem_filter.1 ha).2
      have h3 := ZMod.val_lt a
      simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
        Set.mem_Ico]
      omega
    refine this.trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range, Nat.card_Ico]
    omega
  have h2 : shallowSites m ρ ⊆
      ((Finset.univ : Finset (ZMod m)).filter fun a => ¬(ρ ≤ a.val ∧ a.val + ρ ≤ m)) ×ˢ
          Finset.univ ∪ Finset.univ ×ˢ
        ((Finset.univ : Finset (ZMod m)).filter fun a => ¬(ρ ≤ a.val ∧ a.val + ρ ≤ m)) := by
    intro i hi
    have h3 : ¬DeepSite ρ i := (Finset.mem_filter.1 hi).2
    unfold DeepSite at h3
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true]
    tauto
  refine (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, ZMod.card]
  nlinarith

/-- The number of sites in the strips and collars of the large torus: "combined area fraction
`O(r / s + b_* / r)`", §70.2 [ss:conditional:2]. -/
theorem stray_card [NeZero l] (ρ : ℕ) :
    ((straySites l m ρ).card : ℝ) ≤ (2 * m / l + 4 * ρ / m) * (l : ℝ) ^ 2 := by
  classical
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hl := Nat.pos_of_ne_zero (NeZero.ne l)
  set K := l / m with hK
  -- the deep sites of all squares
  set A : Finset (CellIndex l m × Site m) := Finset.univ ×ˢ (shallowSites m ρ)ᶜ with hA
  have hinj : (A.image fun p => cellSite (l := l) p.1 p.2).card = K ^ 2 * (m ^ 2 -
      (shallowSites m ρ).card) := by
    rw [Finset.card_image_of_injective _ cellSite_injective, hA, Finset.card_product,
      Finset.card_compl, Finset.card_univ]
    simp [CellIndex, Site, hK, sq]
  have hsub : A.image (fun p => cellSite (l := l) p.1 p.2) ⊆ (straySites l m ρ)ᶜ := by
    intro x hx
    obtain ⟨⟨c, i⟩, h1, rfl⟩ := Finset.mem_image.1 hx
    have h2 : DeepSite ρ i := by
      by_contra h
      exact (Finset.mem_compl.1 (Finset.mem_product.1 h1).2)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [Finset.mem_compl]
    intro h
    simp only [straySites, Finset.mem_filter] at h
    exact h.2 ⟨c, i, h2, rfl⟩
  have h1 := Finset.card_le_card hsub
  rw [hinj, Finset.card_compl] at h1
  have h2 : Fintype.card (Site l) = l ^ 2 := by simp [Site, sq]
  rw [h2] at h1
  have h3 : (straySites l m ρ).card ≤ l ^ 2 := by
    rw [← h2]
    exact Finset.card_le_univ _
  have h4 := shallow_card m ρ
  have h5 : (shallowSites m ρ).card ≤ m ^ 2 := by
    calc _ ≤ Fintype.card (Site m) := Finset.card_le_univ _
      _ = _ := by simp [Site, sq]
  -- in the reals
  have g1 : (K : ℝ) ^ 2 * ((m : ℝ) ^ 2 - (shallowSites m ρ).card) ≤
      (l : ℝ) ^ 2 - (straySites l m ρ).card := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub h5, ← Nat.cast_sub h3]
    exact_mod_cast h1
  have g4 : ((shallowSites m ρ).card : ℝ) ≤ 4 * ρ * m := by exact_mod_cast h4
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have k1 : (K : ℝ) * m ≤ l := by exact_mod_cast Nat.div_mul_le_self l m
  have k2 : (l : ℝ) ≤ K * m + m := by
    have := Nat.lt_div_mul_add (a := l) hm
    exact_mod_cast this.le
  have k3 : (l : ℝ) ^ 2 - (K * m) ^ 2 ≤ 2 * m * l := by nlinarith
  have k4 : (K : ℝ) ^ 2 * (4 * ρ * m) ≤ 4 * ρ / m * l ^ 2 := by
    have : (K : ℝ) ^ 2 * (4 * ρ * m) = 4 * ρ / m * (K * m) ^ 2 := by field_simp
    rw [this]
    gcongr
  have k5 : (K : ℝ) ^ 2 * (shallowSites m ρ).card ≤ K ^ 2 * (4 * ρ * m) := by gcongr
  have k6 : (2 * m / l + 4 * ρ / m) * (l : ℝ) ^ 2 = 2 * m * l + 4 * ρ / m * l ^ 2 := by
    field_simp
  rw [k6]
  nlinarith

end AndersonEdge
