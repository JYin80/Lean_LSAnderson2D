module

public import AndersonEdge.Chart.Main
public import AndersonEdge.Exposure.PinTile
public import AndersonEdge.Packet.Main
public import AndersonEdge.Removal.TileChart

/-!
# The tile with pins in the fine regime

The law of §45 with the charts of Proposition 23 [pr:chart] at the ordinary pins and at the centre.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge

open Chart Packet

/-! ### Cells of an interval and of the core -/

/-- The finite set `F` of pairs (start, length) is a partition of the integers in `[A, B)` into
intervals of length between `L` and `2 L`. -/
def fine_IsCut (L : ℕ) (A B : ℤ) (F : Finset (ℤ × ℕ)) : Prop :=
  (∀ p ∈ F, A ≤ p.1 ∧ p.1 + p.2 ≤ B ∧ L ≤ p.2 ∧ p.2 ≤ 2 * L) ∧
    (∀ x, A ≤ x → x < B → ∃ p ∈ F, p.1 ≤ x ∧ x < p.1 + p.2) ∧
    (∀ p ∈ F, ∀ q ∈ F, ∀ x, p.1 ≤ x → x < p.1 + p.2 → q.1 ≤ x → x < q.1 + q.2 → p = q) ∧
    (F.card : ℤ) * L ≤ B - A

private theorem fine_cut_one {L k : ℕ} (A : ℤ) (h : L ≤ k) (h' : k ≤ 2 * L) :
    fine_IsCut L A (A + k) {(A, k)} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h, h']
  · intro x h1 h2
    exact ⟨_, Finset.mem_singleton_self _, h1, h2⟩
  · simp only [Finset.mem_singleton]
    rintro p rfl q rfl _ _ _ _ _
    rfl
  · simp [h]

private theorem fine_cut_union {L : ℕ} {A B C : ℤ} {F G : Finset (ℤ × ℕ)}
    (hF : fine_IsCut L A B F) (hG : fine_IsCut L B C G) (hAB : A ≤ B) (hBC : B ≤ C) :
    fine_IsCut L A C (F ∪ G) := by
  obtain ⟨f1, f2, f3, f4⟩ := hF
  obtain ⟨g1, g2, g3, g4⟩ := hG
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · have := f1 p hp; omega
    · have := g1 p hp; omega
  · intro x h1 h2
    rcases lt_or_ge x B with h | h
    · obtain ⟨p, hp, h'⟩ := f2 x h1 h
      exact ⟨p, Finset.mem_union_left _ hp, h'⟩
    · obtain ⟨p, hp, h'⟩ := g2 x h h2
      exact ⟨p, Finset.mem_union_right _ hp, h'⟩
  · intro p hp q hq x h1 h2 h3 h4
    rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
    · exact f3 p hp q hq x h1 h2 h3 h4
    · have := f1 p hp; have := g1 q hq; omega
    · have := g1 p hp; have := f1 q hq; omega
    · exact g3 p hp q hq x h1 h2 h3 h4
  · have h : ((F ∪ G).card : ℤ) ≤ F.card + G.card := by exact_mod_cast Finset.card_union_le F G
    nlinarith [mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L)]

private theorem fine_cut_exists {L : ℕ} (hL : 0 < L) (k : ℕ) (hk : L ≤ k) (A : ℤ) :
    ∃ F, fine_IsCut L A (A + k) F := by
  induction k using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    rcases le_or_gt k (2 * L) with h | h
    · exact ⟨_, fine_cut_one A hk h⟩
    · obtain ⟨F, hF⟩ := ih (k - L) (by omega) (by omega) (A + L)
      have e : A + (L : ℤ) + ((k - L : ℕ) : ℤ) = A + k := by omega
      rw [e] at hF
      exact ⟨_, fine_cut_union (fine_cut_one A le_rfl (by omega)) hF (by omega) (by omega)⟩

/-- A partition of `[-r, r]` that has the interval `[-c, c]` as a member and does not cross the
ends of `[-m, m]`. -/
private theorem fine_cut_core {c m r L : ℕ} (hL : L = 2 * c + 1) (hm : c + L ≤ m)
    (hr : m + L ≤ r) :
    ∃ F, fine_IsCut L (-r) (r + 1) F ∧ ((-c : ℤ), L) ∈ F ∧
      ∀ p ∈ F, (-(m : ℤ) ≤ p.1 ∧ p.1 + p.2 ≤ m + 1) ∨ p.1 + p.2 ≤ -(m : ℤ) ∨ (m : ℤ) + 1 ≤ p.1 := by
  have h0 : 0 < L := by omega
  obtain ⟨F₁, h1⟩ := fine_cut_exists h0 (r - m) (by omega) (-r)
  obtain ⟨F₂, h2⟩ := fine_cut_exists h0 (m - c) (by omega) (-m)
  have h3 := fine_cut_one (L := L) (-c) le_rfl (by omega)
  obtain ⟨F₄, h4⟩ := fine_cut_exists h0 (m - c) (by omega) (c + 1)
  obtain ⟨F₅, h5⟩ := fine_cut_exists h0 (r - m) (by omega) (m + 1)
  rw [show (-r : ℤ) + ((r - m : ℕ) : ℤ) = -m by omega] at h1
  rw [show (-m : ℤ) + ((m - c : ℕ) : ℤ) = -c by omega] at h2
  rw [show (-c : ℤ) + (L : ℤ) = c + 1 by omega] at h3
  rw [show (c + 1 : ℤ) + ((m - c : ℕ) : ℤ) = m + 1 by omega] at h4
  rw [show (m + 1 : ℤ) + ((r - m : ℕ) : ℤ) = r + 1 by omega] at h5
  refine ⟨F₁ ∪ (F₂ ∪ ({((-c : ℤ), L)} ∪ (F₄ ∪ F₅))),
    fine_cut_union h1 (fine_cut_union h2 (fine_cut_union h3
      (fine_cut_union h4 h5 (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega), by simp, ?_⟩
  intro p hp
  simp only [Finset.mem_union, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp | hp | hp
  · have := h1.1 p hp; omega
  · have := h2.1 p hp; omega
  · subst hp
    refine Or.inl ⟨?_, ?_⟩
    · change -(m : ℤ) ≤ -c
      omega
    · change (-c : ℤ) + L ≤ m + 1
      omega
  · have := h4.1 p hp; omega
  · have := h5.1 p hp; omega

section Torus

variable {r : ℕ}

private theorem fine_val (x : ZMod (2 * r + 1)) : -(r : ℤ) ≤ x.valMinAbs ∧ x.valMinAbs ≤ r := by
  have h := ZMod.valMinAbs_mem_Ioc x
  simp only [Set.mem_Ioc] at h
  omega

private theorem fine_val_cast {c : ℤ} (h : -(r : ℤ) ≤ c) (h' : c ≤ r) :
    ((c : ZMod (2 * r + 1))).valMinAbs = c := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  simp only [Set.mem_Ioc]
  omega

private theorem fine_cyc (x y : ZMod (2 * r + 1)) {t : ℕ}
    (h : (t : ℤ) ≤ |x.valMinAbs - y.valMinAbs|)
    (h' : (t : ℤ) + |x.valMinAbs - y.valMinAbs| ≤ 2 * r + 1) : t ≤ cyclicDist x y := by
  have hx := fine_val x
  have hy := fine_val y
  have key : ∀ a b : ZMod (2 * r + 1), ((a - b).val : ℤ) =
      if b.valMinAbs ≤ a.valMinAbs then a.valMinAbs - b.valMinAbs
      else a.valMinAbs - b.valMinAbs + (2 * r + 1) := by
    intro a b
    have ha := fine_val a
    have hb := fine_val b
    have e : a - b = ((a.valMinAbs - b.valMinAbs : ℤ) : ZMod (2 * r + 1)) := by
      rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    split_ifs with hab
    · rw [e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    · rw [e, ZMod.val_intCast, ← Int.add_emod_right, Int.emod_eq_of_lt (by push_cast; omega)
        (by push_cast; omega)]
      push_cast
      ring
  have h1 := key x y
  have h2 := key y x
  unfold cyclicDist
  rw [le_min_iff]
  rcases abs_cases (x.valMinAbs - y.valMinAbs) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h h' <;>
    split_ifs at h1 h2 <;> omega

private theorem fine_cyc_zero (x : ZMod (2 * r + 1)) : (cyclicDist x 0 : ℤ) ≤ |x.valMinAbs| := by
  have hx := fine_val x
  have e : x = ((x.valMinAbs : ℤ) : ZMod (2 * r + 1)) := by rw [ZMod.coe_valMinAbs]
  have e' : -x = ((-x.valMinAbs : ℤ) : ZMod (2 * r + 1)) := by
    rw [Int.cast_neg, ZMod.coe_valMinAbs]
  unfold cyclicDist
  rw [sub_zero, zero_sub]
  rcases abs_cases x.valMinAbs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · have : (x.val : ℤ) = x.valMinAbs := by
      conv_lhs => rw [e]
      rw [ZMod.val_intCast, Int.emod_eq_of_lt h' (by push_cast; omega)]
    have := min_le_left x.val (-x).val
    omega
  · have : ((-x).val : ℤ) = -x.valMinAbs := by
      rw [e', ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    have := min_le_right x.val (-x).val
    omega

/-- The sites of a rectangle that does not cross the boundary of the core, in centred
coordinates. -/
private theorem fine_mem_box {p q : ℤ × ℕ} (hp : -(r : ℤ) ≤ p.1) (hp' : p.1 + p.2 ≤ r + 1)
    (hq : -(r : ℤ) ≤ q.1) (hq' : q.1 + q.2 ≤ r + 1) (x : Site (2 * r + 1)) :
    x ∈ latBox ((p.1 : ZMod (2 * r + 1)), (q.1 : ZMod (2 * r + 1))) p.2 q.2 ↔
      (p.1 ≤ x.1.valMinAbs ∧ x.1.valMinAbs < p.1 + p.2) ∧
        (q.1 ≤ x.2.valMinAbs ∧ x.2.valMinAbs < q.1 + q.2) := by
  simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
    have e1 : ((p.1 : ZMod (2 * r + 1)) + (s : ZMod (2 * r + 1))).valMinAbs = p.1 + s := by
      rw [← fine_val_cast (r := r) (c := p.1 + s) (by omega) (by omega)]
      push_cast
      rfl
    have e2 : ((q.1 : ZMod (2 * r + 1)) + (t : ZMod (2 * r + 1))).valMinAbs = q.1 + t := by
      rw [← fine_val_cast (r := r) (c := q.1 + t) (by omega) (by omega)]
      push_cast
      rfl
    simp only [e1, e2]
    omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨(x.1.valMinAbs - p.1).toNat, (x.2.valMinAbs - q.1).toNat, ⟨by omega, by omega⟩, ?_⟩
    have e : ∀ (z : ZMod (2 * r + 1)) (a : ℤ), a ≤ z.valMinAbs →
        (a : ZMod (2 * r + 1)) + (((z.valMinAbs - a).toNat : ℕ) : ZMod (2 * r + 1)) = z := by
      intro z a ha
      have : (((z.valMinAbs - a).toNat : ℕ) : ZMod (2 * r + 1)) =
          ((((z.valMinAbs - a).toNat : ℕ) : ℤ) : ZMod (2 * r + 1)) := by push_cast; rfl
      rw [this, Int.toNat_of_nonneg (by omega), Int.cast_sub, ZMod.coe_valMinAbs]
      ring
    exact Prod.ext (e _ _ h1) (e _ _ h3)

/-- A site at distance at least `t` from both ends of an interval of the core is at distance at
least `t` from the sites outside the interval, also around the torus. -/
private theorem fine_far {p : ℤ × ℕ} (hp : -(r : ℤ) ≤ p.1) (hp' : p.1 + p.2 ≤ r + 1) {t : ℕ}
    {x y : ZMod (2 * r + 1)} (h : p.1 + t ≤ x.valMinAbs + 1) (h' : x.valMinAbs + t ≤ p.1 + p.2)
    (hy : ¬ (p.1 ≤ y.valMinAbs ∧ y.valMinAbs < p.1 + p.2)) : t ≤ cyclicDist x y := by
  have hy' := fine_val y
  refine fine_cyc x y ?_ ?_
  · rcases abs_cases (x.valMinAbs - y.valMinAbs) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  · rcases abs_cases (x.valMinAbs - y.valMinAbs) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

end Torus

/-- The cells and pins of the core in units of the lattice: the sides are between `L = 2 c + 1` and
`2 L`, and all distances of the pins are at least `t`, `2 t ≤ c + 1`. -/
private theorem fine_cells {N c m r L t : ℕ} (hN : N = 2 * r + 1) (hL : L = 2 * c + 1)
    (hm : c + L ≤ m) (hr : m + L ≤ r) (ht : 2 * t ≤ c + 1) (ht0 : 0 < t) :
    ∃ (Q : Finset (Site N)) (B : ℕ) (a : Fin B → Site N) (m₁ m₂ : Fin B → ℕ)
      (S : Finset (Fin B)), (∃ k : ℕ, Q.card ≤ k * k ∧ k * L ≤ 2 * r + 1) ∧
      (∀ x, ∃ i, x ∈ latBox (a i) (m₁ i) (m₂ i)) ∧
      (∀ i j, i ≠ j → Disjoint (latBox (a i) (m₁ i) (m₂ i)) (latBox (a j) (m₁ j) (m₂ j))) ∧
      (∀ x : Site N, (|x.1.valMinAbs| ≤ m ∧ |x.2.valMinAbs| ≤ m) ↔
        ∃ i ∈ S, x ∈ latBox (a i) (m₁ i) (m₂ i)) ∧
      (∀ i, L ≤ m₁ i ∧ m₁ i ≤ 2 * L ∧ L ≤ m₂ i ∧ m₂ i ≤ 2 * L) ∧
      (∀ i, ∃! p, p ∈ latBox (a i) (m₁ i) (m₂ i) ∧ p ∈ Q) ∧
      (∀ i, ∀ p ∈ latBox (a i) (m₁ i) (m₂ i), p ∈ Q ∨ p = 0 →
        ∀ y ∉ latBox (a i) (m₁ i) (m₂ i), t ≤ torusDist p y) ∧
      (∀ i, 2 * ((cen (a i)).1 + m₁ i) ≤ 2 * r + 2 ∧ 2 * ((cen (a i)).2 + m₂ i) ≤ 2 * r + 2) ∧
      (∀ z ∈ Q, t ≤ torusDist z 0 ∧ torusDist z 0 + t ≤ r + 1) ∧
      ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → t ≤ torusDist z z' := by
  subst hN
  classical
  obtain ⟨F, ⟨f1, f2, f3, f4⟩, fc, fm⟩ := fine_cut_core hL hm hr
  set o : ℤ × ℕ := ((-c : ℤ), L) with ho
  have o1 : o.1 = -c := rfl
  have o2 : o.2 = L := rfl
  let G := F ×ˢ F
  let e : Fin G.card ≃ G := G.equivFin.symm
  let pin : (ℤ × ℕ) × (ℤ × ℕ) → ℤ × ℤ := fun w =>
    if w = (o, o) then ((t : ℤ), 0)
    else (w.1.1 + ((w.1.2 / 2 : ℕ) : ℤ), w.2.1 + ((w.2.2 / 2 : ℕ) : ℤ))
  let ps : (ℤ × ℕ) × (ℤ × ℕ) → Site (2 * r + 1) := fun w => (((pin w).1 : ℤ), ((pin w).2 : ℤ))
  let bx : (ℤ × ℕ) × (ℤ × ℕ) → Finset (Site (2 * r + 1)) := fun w =>
    latBox ((w.1.1 : ZMod (2 * r + 1)), (w.2.1 : ZMod (2 * r + 1))) w.1.2 w.2.2
  have hG : ∀ w ∈ G, w.1 ∈ F ∧ w.2 ∈ F := fun w hw => Finset.mem_product.1 hw
  have hbx : ∀ w ∈ G, ∀ x, x ∈ bx w ↔ (w.1.1 ≤ x.1.valMinAbs ∧ x.1.valMinAbs < w.1.1 + w.1.2) ∧
      (w.2.1 ≤ x.2.valMinAbs ∧ x.2.valMinAbs < w.2.1 + w.2.2) := by
    intro w hw x
    have h1 := f1 _ (hG w hw).1
    have h2 := f1 _ (hG w hw).2
    exact fine_mem_box h1.1 h1.2.1 h2.1 h2.2.1 x
  have huniq : ∀ w ∈ G, ∀ w' ∈ G, ∀ x, x ∈ bx w → x ∈ bx w' → w = w' := by
    intro w hw w' hw' x h h'
    rw [hbx w hw] at h
    rw [hbx w' hw'] at h'
    exact Prod.ext (f3 _ (hG w hw).1 _ (hG w' hw').1 _ h.1.1 h.1.2 h'.1.1 h'.1.2)
      (f3 _ (hG w hw).2 _ (hG w' hw').2 _ h.2.1 h.2.2 h'.2.1 h'.2.2)
  -- The margins of the pins.
  have hpin : ∀ w ∈ G, (w.1.1 + t ≤ (pin w).1 + 1 ∧ (pin w).1 + t ≤ w.1.1 + w.1.2) ∧
      (w.2.1 + t ≤ (pin w).2 + 1 ∧ (pin w).2 + t ≤ w.2.1 + w.2.2) := by
    intro w hw
    have h1 := f1 _ (hG w hw).1
    have h2 := f1 _ (hG w hw).2
    by_cases h : w = (o, o)
    · simp only [pin, ite_eq_left h]
      rw [h]
      simp only [o1, o2]
      omega
    · simp only [pin, ite_eq_right h]
      omega
  have hval : ∀ w ∈ G, (ps w).1.valMinAbs = (pin w).1 ∧ (ps w).2.valMinAbs = (pin w).2 := by
    intro w hw
    have h1 := f1 _ (hG w hw).1
    have h2 := f1 _ (hG w hw).2
    have h3 := hpin w hw
    exact ⟨fine_val_cast (by omega) (by omega), fine_val_cast (by omega) (by omega)⟩
  have hin : ∀ w ∈ G, ps w ∈ bx w := by
    intro w hw
    have h3 := hpin w hw
    rw [hbx w hw, (hval w hw).1, (hval w hw).2]
    omega
  -- The distance to the outside of the cell.
  have hfar : ∀ w ∈ G, ∀ x : Site (2 * r + 1), x = ps w ∨ (x = 0 ∧ w = (o, o)) →
      ∀ y ∉ bx w, t ≤ torusDist x y := by
    intro w hw x hx y hy
    have h1 := f1 _ (hG w hw).1
    have h2 := f1 _ (hG w hw).2
    have hm' : (w.1.1 + t ≤ x.1.valMinAbs + 1 ∧ x.1.valMinAbs + t ≤ w.1.1 + w.1.2) ∧
        (w.2.1 + t ≤ x.2.valMinAbs + 1 ∧ x.2.valMinAbs + t ≤ w.2.1 + w.2.2) := by
      rcases hx with rfl | ⟨rfl, rfl⟩
      · rw [(hval w hw).1, (hval w hw).2]
        exact hpin w hw
      · simp only [Prod.fst_zero, Prod.snd_zero, ZMod.valMinAbs_zero, o1, o2]
        omega
    rw [hbx w hw, not_and_or] at hy
    rw [torusDist, le_max_iff]
    rcases hy with hy | hy
    · exact Or.inl (fine_far h1.1 h1.2.1 hm'.1.1 hm'.1.2 hy)
    · exact Or.inr (fine_far h2.1 h2.2.1 hm'.2.1 hm'.2.2 hy)
  have hoG : (o, o) ∈ G := Finset.mem_product.2 ⟨fc, fc⟩
  have hzero : (0 : Site (2 * r + 1)) ∈ bx (o, o) := by
    rw [hbx _ hoG]
    simp only [Prod.fst_zero, Prod.snd_zero, ZMod.valMinAbs_zero, o1, o2]
    omega
  have hQ : ∀ w ∈ G, ∀ p ∈ bx w, p ∈ G.image ps → p = ps w := by
    intro w hw p hp hpQ
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hpQ
    rw [huniq w hw w' hw' _ hp (hin w' hw')]
  have hz : ∀ w ∈ G, t ≤ torusDist (ps w) 0 := by
    intro w hw
    by_cases h : w = (o, o)
    · subst h
      rw [torusDist, le_max_iff]
      left
      have e1 : (pin (o, o)).1 = t := by simp only [pin, ite_true]
      refine fine_cyc _ _ ?_ ?_ <;> rw [(hval _ hw).1, e1, Prod.fst_zero, ZMod.valMinAbs_zero,
        sub_zero, abs_of_nonneg (by omega)]
      omega
    · exact hfar w hw _ (Or.inl rfl) 0 fun h0 => h (huniq _ hw _ hoG _ h0 hzero)
  refine ⟨G.image ps, G.card,
    fun i => (((e i).val.1.1 : ZMod (2 * r + 1)), ((e i).val.2.1 : ZMod _)),
    fun i => (e i).val.1.2, fun i => (e i).val.2.2,
    Finset.univ.filter fun i => (-(m : ℤ) ≤ (e i).val.1.1 ∧ (e i).val.1.1 + (e i).val.1.2 ≤ m + 1) ∧
      (-(m : ℤ) ≤ (e i).val.2.1 ∧ (e i).val.2.1 + (e i).val.2.2 ≤ m + 1),
    ⟨F.card, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (Finset.card_product F F).le
  · have : ((F.card * L : ℕ) : ℤ) ≤ ((2 * r + 1 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · intro x
    have h1 := fine_val x.1
    have h2 := fine_val x.2
    obtain ⟨p, hp, hp'⟩ := f2 x.1.valMinAbs h1.1 (by omega)
    obtain ⟨q, hq, hq'⟩ := f2 x.2.valMinAbs h2.1 (by omega)
    have hw : (p, q) ∈ G := Finset.mem_product.2 ⟨hp, hq⟩
    refine ⟨e.symm ⟨(p, q), hw⟩, ?_⟩
    change x ∈ bx (e (e.symm ⟨(p, q), hw⟩)).val
    rw [e.apply_symm_apply, hbx _ hw]
    exact ⟨hp', hq'⟩
  · intro i j hij
    refine Finset.disjoint_left.2 fun x hi hj => hij (e.injective (Subtype.ext ?_))
    exact huniq _ (e i).property _ (e j).property x hi hj
  · intro x
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := fine_val x.1
      have h2' := fine_val x.2
      rw [abs_le] at h1 h2
      obtain ⟨p, hp, hp'⟩ := f2 x.1.valMinAbs h1'.1 (by omega)
      obtain ⟨q, hq, hq'⟩ := f2 x.2.valMinAbs h2'.1 (by omega)
      have hw : (p, q) ∈ G := Finset.mem_product.2 ⟨hp, hq⟩
      have hp'' := fm p hp
      have hq'' := fm q hq
      refine ⟨e.symm ⟨(p, q), hw⟩, ?_, ?_⟩
      · rw [Finset.mem_filter, e.apply_symm_apply]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> dsimp only <;> omega
      · change x ∈ bx (e (e.symm ⟨(p, q), hw⟩)).val
        rw [e.apply_symm_apply, hbx _ hw]
        exact ⟨hp', hq'⟩
    · rintro ⟨i, hi, hx⟩
      have hi' := (Finset.mem_filter.1 hi).2
      have hx' := (hbx _ (e i).property x).1 hx
      rw [abs_le, abs_le]
      omega
  · intro i
    have h1 := f1 _ (hG _ (e i).property).1
    have h2 := f1 _ (hG _ (e i).property).2
    exact ⟨h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2⟩
  · intro i
    refine ⟨ps (e i).val, ⟨hin _ (e i).property, Finset.mem_image_of_mem _ (e i).property⟩, ?_⟩
    rintro p ⟨hp, hpQ⟩
    exact hQ _ (e i).property p hp hpQ
  · intro i p hp hpQ y hy
    refine hfar _ (e i).property p ?_ y hy
    rcases hpQ with h | h
    · exact Or.inl (hQ _ (e i).property p hp h)
    · refine Or.inr ⟨h, huniq _ (e i).property _ hoG p hp ?_⟩
      rw [h]
      exact hzero
  · intro i
    have h1 := f1 _ (hG _ (e i).property).1
    have h2 := f1 _ (hG _ (e i).property).2
    simp only [cen]
    rw [fine_val_cast (by omega) (by omega), fine_val_cast (by omega) (by omega)]
    omega
  · intro z hzQ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hzQ
    refine ⟨hz w hw, ?_⟩
    have h1 := f1 _ (hG w hw).1
    have h2 := f1 _ (hG w hw).2
    have h3 := hpin w hw
    have h4 := fine_cyc_zero (ps w).1
    have h5 := fine_cyc_zero (ps w).2
    rw [(hval w hw).1] at h4
    rw [(hval w hw).2] at h5
    have h6 : |(pin w).1| + t ≤ r + 1 := by
      rcases abs_cases (pin w).1 with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
    have h7 : |(pin w).2| + t ≤ r + 1 := by
      rcases abs_cases (pin w).2 with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
    have h8 : cyclicDist (ps w).1 0 + t ≤ r + 1 := by omega
    have h9 : cyclicDist (ps w).2 0 + t ≤ r + 1 := by omega
    change max (cyclicDist (ps w).1 0) (cyclicDist (ps w).2 0) + t ≤ r + 1
    omega
  · intro z hzQ z' hzQ' hne
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hzQ
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hzQ'
    refine hfar w hw _ (Or.inl rfl) _ fun h => hne ?_
    rw [huniq w hw w' hw' _ h (hin w' hw')]

/-- The places of the charts with squares that are not adjacent to each other. -/
private theorem fine_places {Bch : ℝ} (hB : 4 ≤ Bch) {M E : ℝ} (hM : 1 < M) (hE : 3 ≤ E)
    (hu : 1024 ≤ edgeU M E) {n₀ : ℕ} (hn : edgeU M E ^ (1200000 * Bch) ≤ n₀)
    (hn' : (n₀ : ℝ) ≤ Real.sqrt M * edgeU M E ^ (-(24 * Bch))) :
    ∃ Q : Finset (Site (coreSide M)), IsCellNet M (4 - E) (edgeU M E ^ (-20 : ℝ)) {z | z ∈ Q} ∧
      (Q.card : ℝ) ≤ 1156 * edgeU M E ^ (41 : ℝ) ∧
      packH M (4 - E) ^ 2 * ((Q.card + 1) * (32 * n₀ + 1) ^ 2) ≤ edgeU M E ^ (-60 : ℝ) ∧
      (∀ z ∈ Q, 32 * n₀ + 1 < torusDist z 0 ∧ torusDist z 0 + 16 * n₀ + 1 ≤ ⌈8 * Real.sqrt M⌉₊) ∧
      ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → 32 * n₀ + 1 < torusDist z z' := by
  have _ := hE
  set u := edgeU M E with hudef
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have e4 : 4 - (4 - E) = E := by ring
  have hh : packH M (4 - E) = Real.sqrt u / Real.sqrt M := by
    rw [packH, e4, ← hudef, Real.sqrt_div hu0.le]
  set y := Real.sqrt M with hy
  set s := Real.sqrt u with hs
  set h := packH M (4 - E) with hhdef
  have hy1 : 1 < y := by rw [hy, Real.lt_sqrt] <;> linarith
  have hy0 : 0 < y := by linarith
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hu1
  have hss : s * s = u := Real.mul_self_sqrt hu0.le
  have hsu : s ≤ u := by nlinarith
  have hyh : h * y = s := by rw [hh]; field_simp
  have hh0 : 0 < h := by rw [hh]; positivity
  have hn0 : 1 ≤ n₀ := by
    have : (0 : ℝ) < n₀ := (Real.rpow_pos_of_pos hu0 _).trans_le hn
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn0
  -- the size of the mesh
  have hny : (n₀ : ℝ) * u ^ 96 ≤ y := by
    have h1 : u ^ (96 : ℕ) ≤ u ^ (24 * Bch) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    calc (n₀ : ℝ) * u ^ 96 ≤ n₀ * u ^ (24 * Bch) := by gcongr
      _ ≤ y * u ^ (-(24 * Bch)) * u ^ (24 * Bch) := by gcongr
      _ = y := by rw [mul_assoc, ← Real.rpow_add hu0]; simp
  have hhn : h * n₀ * u ^ 95 ≤ 1 := by
    have h1 : h * (n₀ * u ^ 96) ≤ u :=
      (mul_le_mul_of_nonneg_left hny hh0.le).trans (hyh.trans_le hsu)
    have h2 : (h * n₀ * u ^ 95) * u ≤ 1 * u := by
      linarith [show (h * n₀ * u ^ 95) * u = h * (n₀ * u ^ 96) by ring]
    exact le_of_mul_le_mul_right h2 hu0
  have h95 : h * u ^ 95 ≤ 1 := by
    refine le_trans ?_ hhn
    have : h * u ^ 95 * 1 ≤ h * u ^ 95 * n₀ := by gcongr
    linarith [show h * n₀ * u ^ 95 = h * u ^ 95 * n₀ by ring]
  set ρ := u ^ (-20 : ℝ) with hρ
  have hρe : ρ * u ^ 20 = 1 := by
    rw [hρ, ← Real.rpow_natCast u 20, ← Real.rpow_add hu0]; norm_num
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hu0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  -- `h n₀` is far below `ρ`
  have hnρ : 1024 * (h * n₀) ≤ ρ := by
    have h1 : 0 < u ^ 20 := by positivity
    refine le_of_mul_le_mul_right ?_ h1
    rw [hρe]
    refine le_trans ?_ hhn
    have h2 : u * 1 ≤ u * u ^ 74 := mul_le_mul_of_nonneg_left (one_le_pow₀ hu1) hu0.le
    have h3 : (1024 : ℝ) ≤ u ^ 75 := by
      linarith [show u * u ^ 74 = u ^ 75 by ring]
    calc 1024 * (h * n₀) * u ^ 20 ≤ u ^ 75 * (h * n₀) * u ^ 20 := by gcongr
      _ = h * n₀ * u ^ 95 := by ring
  have hhρ : 1024 * h ≤ ρ := by
    have : h * 1 ≤ h * n₀ := by gcongr
    linarith
  set c := ⌈ρ / (4 * h)⌉₊ with hc
  have hc1 : ρ / 4 ≤ h * c := by
    have := Nat.le_ceil (ρ / (4 * h))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hc2 : h * c ≤ ρ / 4 + h := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ ρ / (4 * h) by positivity)).le
    have h2 := mul_le_mul_of_nonneg_left h1 hh0.le
    have h3 : h * (ρ / (4 * h) + 1) = ρ / 4 + h := by field_simp
    linarith
  have hcn : 64 * n₀ + 4 ≤ c := by
    have h1 : h * ((64 * n₀ + 4 : ℕ) : ℝ) ≤ h * c := by
      push_cast
      have : h * (64 * n₀ + 4) = 64 * (h * n₀) + 4 * h := by ring
      rw [this]
      linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hh0
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈8 * Real.sqrt M⌉₊ := ⟨_, rfl⟩
  have hcs : coreSide M = 2 * r + 1 := by rw [coreSide, hr]
  set m := ⌊4 * y⌋₊ with hm
  set L := 2 * c + 1 with hL
  have hL1 : ρ / 2 ≤ h * L := by rw [hL]; push_cast; linarith
  have hL2 : h * L ≤ ρ := by
    rw [hL]; push_cast
    linarith
  have hr1 : 8 * y ≤ r := by rw [hr]; exact Nat.le_ceil _
  have hr2 : (r : ℝ) ≤ 8 * y + 1 := by rw [hr]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hm1 : (m : ℝ) ≤ 4 * y := Nat.floor_le (by positivity)
  have hm2 : 4 * y - 1 < m := Nat.sub_one_lt_floor _
  have hLy : (L : ℝ) ≤ y := by
    refine le_of_mul_le_mul_left ?_ hh0
    rw [hyh]; linarith
  have hcy : (c : ℝ) ≤ y := by
    refine le_of_mul_le_mul_left ?_ hh0
    rw [hyh]; linarith
  have g1 : c + L ≤ m := by
    have : ((c + L : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  have g2 : m + L ≤ r := by
    have : ((m + L : ℕ) : ℝ) ≤ r := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨Q, K, a, m₁, m₂, S, ⟨k, hk1, hk2⟩, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ :=
    fine_cells (N := coreSide M) (t := (c + 1) / 2) hcs hL g1 g2 (by omega) (by omega)
  have ht1 : ρ / 16 ≤ h * ((c + 1) / 2 : ℕ) := by
    have h1 : c ≤ 2 * ((c + 1) / 2) := by omega
    have h2 : (c : ℝ) ≤ 2 * ((c + 1) / 2 : ℕ) := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_left h2 hh0.le
    linarith
  have hdist : ∀ x z : Site (coreSide M), (c + 1) / 2 ≤ torusDist x z →
      ρ / 16 ≤ h * torusDist x z := fun x z hxz =>
    ht1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hxz) hh0.le)
  have hkb : (k : ℝ) ≤ 34 * s * u ^ 20 := by
    have h1 : ((k * L : ℕ) : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast hk2
    push_cast at h1
    have h2 : k * (ρ / 2) ≤ 17 * s := by
      calc k * (ρ / 2) ≤ k * (h * L) := by gcongr
        _ = h * (k * L) := by ring
        _ ≤ h * (2 * r + 1) := by gcongr
        _ ≤ h * (16 * y + 3) := mul_le_mul_of_nonneg_left (by linarith) hh0.le
        _ = 16 * s + 3 * h := by rw [← hyh]; ring
        _ ≤ 17 * s := by linarith
    calc (k : ℝ) = k * (ρ / 2) * (2 * u ^ 20) := by
          rw [show (k : ℝ) * (ρ / 2) * (2 * u ^ 20) = k * (ρ * u ^ 20) by ring, hρe, mul_one]
      _ ≤ 17 * s * (2 * u ^ 20) := by gcongr
      _ = _ := by ring
  have hu41 : u ^ (41 : ℝ) = u ^ 41 := by
    rw [← Real.rpow_natCast]; norm_num
  have hcard : (Q.card : ℝ) ≤ 1156 * u ^ (41 : ℝ) := by
    have h1 : (Q.card : ℝ) ≤ k * k := by exact_mod_cast hk1
    refine h1.trans ?_
    calc (k : ℝ) * k ≤ (34 * s * u ^ 20) * (34 * s * u ^ 20) := by gcongr
      _ = 1156 * (s * s) * u ^ 40 := by ring
      _ = 1156 * u ^ (41 : ℝ) := by rw [hss, hu41]; ring
  refine ⟨Q, ⟨?_, ?_, K, a, m₁, m₂, S, q1, q2, ?_, ?_, q5, ?_, ?_⟩, hcard, ?_, ?_, ?_⟩
  · rw [← hhdef, e4, ← hudef]
    have h1 : u ^ (-21 : ℝ) * u ^ 21 = 1 := by
      rw [← Real.rpow_natCast u 21, ← Real.rpow_add hu0]; norm_num
    refine le_of_mul_le_mul_right ?_ (show 0 < u ^ 21 by positivity)
    rw [h1]
    refine le_trans ?_ h95
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) hh0.le
  · exact fun p hp => hdist _ _ (q8 p hp).1
  · intro x
    rw [← q3 x]
    simp only [innerSq, Set.mem_ofPred_eq, e4, ← hudef, ← hhdef, ← hs, sub_zero]
    have key : ∀ b : ℤ, h * |(b : ℝ)| ≤ 4 * s ↔ |b| ≤ m := by
      intro b
      rw [← hyh, show 4 * (h * y) = h * (4 * y) by ring, mul_le_mul_iff_right₀ hh0,
        Int.abs_eq_natAbs, Nat.cast_le, hm, Nat.le_floor_iff (by positivity), Nat.cast_natAbs,
        Int.cast_abs]
    exact and_congr (key _) (key _)
  · intro i
    obtain ⟨b1, b2, b3, b4⟩ := q4 i
    have hLr : 2 * L ≤ coreSide M := by omega
    have b1' : (L : ℝ) ≤ m₁ i := by exact_mod_cast b1
    have b2' : (m₁ i : ℝ) ≤ 2 * L := by exact_mod_cast b2
    have b3' : (L : ℝ) ≤ m₂ i := by exact_mod_cast b3
    have b4' : (m₂ i : ℝ) ≤ 2 * L := by exact_mod_cast b4
    have c1 := mul_le_mul_of_nonneg_left b1' hh0.le
    have c2 := mul_le_mul_of_nonneg_left b2' hh0.le
    have c3 := mul_le_mul_of_nonneg_left b3' hh0.le
    have c4 := mul_le_mul_of_nonneg_left b4' hh0.le
    exact ⟨b2.trans hLr, b4.trans hLr, by linarith, by linarith, by linarith, by linarith⟩
  · exact fun i p hp hpQ y hy => hdist _ _ (q6 i p hp hpQ y hy)
  · intro i
    have := q7 i
    have e : ((coreSide M : ℕ) : ℤ) = 2 * r + 1 := by
      rw [hcs]; push_cast; rfl
    rw [e]
    omega
  · have hn2 : ((32 : ℝ) * n₀ + 1) ^ 2 ≤ (33 * n₀) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h60 : u ^ (-60 : ℝ) * u ^ 60 = 1 := by
      rw [← Real.rpow_natCast u 60, ← Real.rpow_add hu0]; norm_num
    refine le_of_mul_le_mul_right ?_ (show 0 < u ^ 60 by positivity)
    rw [h60]
    have h41 : (1 : ℝ) ≤ u ^ 41 := one_le_pow₀ hu1
    have hc' : (Q.card : ℝ) + 1 ≤ 1157 * u ^ 41 := by rw [hu41] at hcard; linarith
    have h3 : (1157 * 1089 : ℝ) ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hu 3
      linarith
    calc h ^ 2 * ((Q.card + 1) * (32 * n₀ + 1) ^ 2) * u ^ 60
        ≤ h ^ 2 * ((1157 * u ^ 41) * (33 * n₀) ^ 2) * u ^ 60 := by gcongr
      _ = (1157 * 1089) * (h * n₀) ^ 2 * u ^ 101 := by ring
      _ ≤ u ^ 3 * (h * n₀) ^ 2 * u ^ 101 := by gcongr
      _ ≤ (h * n₀) ^ 2 * u ^ 190 := by
        rw [show u ^ 3 * (h * n₀) ^ 2 * u ^ 101 = (h * n₀) ^ 2 * u ^ 104 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg _)
      _ = (h * n₀ * u ^ 95) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (by positivity) hhn
  · intro z hz
    have := q8 z hz
    refine ⟨lt_of_lt_of_le (by omega) this.1, ?_⟩
    rw [← hr]
    omega
  · intro z hz z' hz' hne
    exact lt_of_lt_of_le (by omega) (q9 z hz z' hz' hne)

/-! ### Gaussian vectors seen at some of the coordinates -/

private theorem fine_std (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

private theorem fine_tileGauss (P : ℕ) : tileGauss P = stdGauss (Fin P × Fin P) := rfl

private theorem fine_tileGauss_prob (P : ℕ) : IsProbabilityMeasure (tileGauss P) := by
  rw [fine_tileGauss]
  exact fine_std _

section Gauss

attribute [local instance] fine_std fine_tileGauss_prob

variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
private theorem fine_extend_meas {𝕜 Ω : Type*} [MeasurableSpace 𝕜] [MeasurableSpace Ω] {e : α → β}
    (he : Function.Injective e) {g : Ω → α → 𝕜} {x : Ω → β → 𝕜} (hg : Measurable g)
    (hx : Measurable x) : Measurable fun w => Function.extend e (g w) (x w) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : ∃ p, e p = i
  · obtain ⟨p, rfl⟩ := hi
    simp only [he.extend_apply]
    exact (measurable_pi_apply p).comp hg
  · simp only [Function.extend_apply' _ _ _ hi]
    exact (measurable_pi_apply i).comp hx

/-- Drawing some of the coordinates again does not change the Gaussian law. -/
private theorem fine_resample {e : α → β} (he : Function.Injective e) :
    MeasurePreserving (fun p : (α → ℝ) × (β → ℝ) => Function.extend e p.1 p.2)
      ((stdGauss α).prod (stdGauss β)) (stdGauss β) := by
  classical
  refine ⟨fine_extend_meas he measurable_fst measurable_snd, ?_⟩
  refine (Measure.pi_eq fun B hB => ?_).symm
  rw [Measure.map_apply (fine_extend_meas he measurable_fst measurable_snd)
    (MeasurableSet.univ_pi hB)]
  have hset : (fun p : (α → ℝ) × (β → ℝ) => Function.extend e p.1 p.2) ⁻¹' Set.univ.pi B =
      (Set.univ.pi fun p => B (e p)) ×ˢ
        (Set.univ.pi fun i => if ∃ p, e p = i then Set.univ else B i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun i => ?_⟩
      · have := h (e a)
        rwa [he.extend_apply] at this
      · split_ifs with hi
        · trivial
        · have := h i
          rwa [Function.extend_apply' _ _ _ hi] at this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : ∃ p, e p = i
      · obtain ⟨a, rfl⟩ := hi
        rw [he.extend_apply]
        exact h1 a
      · rw [Function.extend_apply' _ _ _ hi]
        have := h2 i
        rwa [ite_eq_right hi] at this
  rw [hset, Measure.prod_prod]
  unfold stdGauss
  rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i => ∃ p, e p = i) fun i => ProbabilityTheory.gaussianReal 0 1 (B i)]
  congr 1
  · have : (Finset.univ.filter fun i => ∃ p, e p = i) = Finset.univ.image e := by
      ext i; simp
    rw [this, Finset.prod_image fun a _ b _ h => he h]
  · rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : ∃ p, e p = i
    · rw [ite_eq_left hi, ite_eq_right (not_not.2 hi), measure_univ]
    · rw [ite_eq_right hi, ite_eq_left hi]

private theorem fine_marginal {e : α → β} (he : Function.Injective e) :
    MeasurePreserving (fun x : β → ℝ => x ∘ e) (stdGauss β) (stdGauss α) := by
  have hm : Measurable fun x : β → ℝ => x ∘ e :=
    measurable_pi_iff.2 fun p => measurable_pi_apply (e p)
  refine ⟨hm, ?_⟩
  have h := fine_resample he
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  have : ((fun x : β → ℝ => x ∘ e) ∘ fun p : (α → ℝ) × (β → ℝ) => Function.extend e p.1 p.2) =
      Prod.fst := by
    funext p a
    exact he.extend_apply _ _ a
  rw [this]
  exact (measurePreserving_fst (μ := stdGauss α) (ν := stdGauss β)).map_eq

variable {T Υ : Type} {n P : ℕ}

/-- The field of the tile in the square of the chart `a`, with the sketch of this chart. -/
def fine_loc (site : T → Sq n → Fin P × Fin P) (a : T) (w : (T → Υ) × TileField P) :
    (Sq n → ℝ) × Υ := (w.2 ∘ site a, w.1 a)

variable [MeasurableSpace Υ]

private theorem fine_loc_meas (site : T → Sq n → Fin P × Fin P) (a : T) :
    Measurable (fine_loc (Υ := Υ) site a) := by
  refine Measurable.prodMk ?_ ((measurable_pi_apply a).comp measurable_fst)
  exact measurable_pi_iff.2 fun p => (measurable_pi_apply (site a p)).comp measurable_snd

private theorem fine_loc_mp [Fintype T] {μ : Measure Υ} [IsProbabilityMeasure μ]
    (site : T → Sq n → Fin P × Fin P) {a : T} (ha : Function.Injective (site a)) :
    MeasurePreserving (fine_loc site a) ((Measure.pi fun _ : T => μ).prod (tileGauss P))
      ((stdGauss (Sq n)).prod μ) := by
  have h1 : MeasurePreserving (fun x : TileField P => x ∘ site a) (tileGauss P)
      (stdGauss (Sq n)) := fine_marginal ha
  have h2 := measurePreserving_eval (fun _ : T => μ) a
  exact (h1.prod h2).comp Measure.measurePreserving_swap

end Gauss

/-- The orbits of a family of charts on disjoint squares: with `T` charts of discard exponent `D`
and the powers `C`, `C₁` of Proposition 23 [pr:chart], the prior probability that one of the
retained sets fails is at most `T u^{-D}`, and the density test (29.3) [eq:P28] of one of them
fails with probability at most `Λ₀ T C_p e^{-a u}` under a law of density at most `Λ₀`. -/
theorem charts_union {T Υ : Type} [Fintype T] [MeasurableSpace Υ] {μ : Measure Υ}
    [IsProbabilityMeasure μ] {u C C₁ D a₀ Cp M d : ℝ} {n P : ℕ} (o : Sq n)
    (site : T → Sq n → Fin P × Fin P) (hsite : ∀ a, Function.Injective (site a))
    {Dom Ret Sk : Set ((Sq n → ℝ) × Υ)} {b : (Sq n → ℝ) × Υ → Sq n → ℝ}
    {Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {τ J : ℝ → (Sq n → ℝ) × Υ → ℝ}
    {DomC : Υ → Set (Sq n → ℂ)} (h : ChartMap u C C₁ D o μ Dom Ret b Φ τ J)
    (h' : ChartFine u C a₀ Cp M d o μ Dom Sk Φ τ DomC) {Λ₀ : ℝ} (hΛ : 0 ≤ Λ₀)
    {β : Measure ((T → Υ) × TileField P)}
    (hβ : β ≤ ENNReal.ofReal Λ₀ • (Measure.pi fun _ : T => μ).prod (tileGauss P)) :
    ((Measure.pi fun _ : T => μ).prod (tileGauss P))
        {w | ∃ a, (w.2 ∘ site a, w.1 a) ∉ Ret} ≤ ENNReal.ofReal (Fintype.card T * u ^ (-D)) ∧
      β {w | ∃ a, (w.2 ∘ site a, w.1 a) ∉ Sk} ≤
        ENNReal.ofReal (Λ₀ * (Fintype.card T * (Cp * Real.exp (-(accA a₀ * u))))) := by
  have key : ∀ (S : Set ((Sq n → ℝ) × Υ)) (t : ℝ), MeasurableSet S →
      ((stdGauss (Sq n)).prod μ) Sᶜ ≤ ENNReal.ofReal t →
      ((Measure.pi fun _ : T => μ).prod (tileGauss P))
        {w | ∃ a, (w.2 ∘ site a, w.1 a) ∉ S} ≤ ENNReal.ofReal (Fintype.card T * t) := by
    intro S t hS ht
    have e : {w : (T → Υ) × TileField P | ∃ a, (w.2 ∘ site a, w.1 a) ∉ S} =
        ⋃ a, fine_loc site a ⁻¹' Sᶜ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff, fine_loc]
    rw [e, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal t) fun a _ => ?_).trans_eq ?_
    · rw [(fine_loc_mp site (hsite a)).measure_preimage hS.compl.nullMeasurableSet]
      exact ht
    · rw [Finset.card_univ, nsmul_eq_mul]
  refine ⟨key Ret _ h.meas_ret h.discard, (hβ _).trans ?_⟩
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul hΛ]
  exact mul_le_mul_right (key Sk _ h'.meas_test h'.test_prob) _

/-! ### One chart, extended by the identity -/

open Classical in
/-- The map `Θ_y` of a chart for `|y| ≤ ε` on its inner domain, and the identity otherwise. -/
def fine_cut {Υ : Type} {n : ℕ} (ε : ℝ) (Dom : Set ((Sq n → ℝ) × Υ))
    (Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ) (τ : ℝ → (Sq n → ℝ) × Υ → ℝ) (y : ℝ)
    (w : (Sq n → ℝ) × Υ) : Sq n → ℝ := if w ∈ Dom ∧ |y| ≤ ε then Φ (τ y w) w else w.1

open Classical in
/-- The log Jacobian of `fine_cut`. -/
def fine_jac {Υ : Type} {n : ℕ} (ε : ℝ) (Dom : Set ((Sq n → ℝ) × Υ))
    (J : ℝ → (Sq n → ℝ) × Υ → ℝ) (y : ℝ) (w : (Sq n → ℝ) × Υ) : ℝ :=
  if w ∈ Dom ∧ |y| ≤ ε then J y w else 0

/-- The properties of the maps `m y` of one chart that are the identity off the inner domain, with
log Jacobians `j y`: displacement and speed at most `K`, density for `|y| ≤ ε`. -/
structure Fine_Move {Υ : Type} [MeasurableSpace Υ] {n : ℕ} (K ε : ℝ) (o : Sq n)
    (Dom : Set ((Sq n → ℝ) × Υ)) (m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ)
    (j : ℝ → (Sq n → ℝ) × Υ → ℝ) : Prop where
  /-- The bound is nonnegative. -/
  nonneg : 0 ≤ K
  /-- The inner domain is measurable. -/
  meas_dom : MeasurableSet Dom
  /-- The maps are jointly measurable. -/
  meas_map : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => m p.1 p.2
  /-- The log Jacobians are jointly measurable. -/
  meas_jac : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => j p.1 p.2
  /-- The start. -/
  zero : ∀ w, m 0 w = w.1
  /-- Displacement and log Jacobian. -/
  move : ∀ y w, vlen (m y w - w.1) ≤ K * |y| ∧ |j y w| ≤ K * |y|
  /-- The speed. -/
  speed : ∀ w, ∀ y : ℝ, |y| < ε → ∃ v, HasDerivAt (fun y' => m y' w) v y ∧ vlen v ≤ K
  /-- Only the central square moves. -/
  supp : ∀ y w x, ¬ InCenter o x → m y w x = w.1 x
  /-- The maps are one-to-one on the inner domain. -/
  inj : ∀ y : ℝ, |y| ≤ ε → ∀ Y, Set.InjOn (fun X => m y (X, Y)) {X | (X, Y) ∈ Dom}
  /-- The change of the Gaussian law. -/
  density : ∀ y : ℝ, |y| ≤ ε → ∀ Y, ∀ A ⊆ {X | (X, Y) ∈ Dom}, MeasurableSet A →
    stdGauss (Sq n) ((fun X => m y (X, Y)) '' A) =
      ∫⁻ X in A, ENNReal.ofReal (Real.exp (j y (X, Y))) ∂stdGauss (Sq n)

section One

variable {Υ : Type} [MeasurableSpace Υ] {μ : Measure Υ} {u C C₁ D : ℝ} {n : ℕ} {o : Sq n}
  {Dom Ret : Set ((Sq n → ℝ) × Υ)} {b : (Sq n → ℝ) × Υ → Sq n → ℝ}
  {Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {τ J : ℝ → (Sq n → ℝ) × Υ → ℝ}

private theorem fine_flow_supp (h : ChartMap u C C₁ D o μ Dom Ret b Φ τ J) (hu : 0 < u)
    {w : (Sq n → ℝ) × Υ} (hw : w ∈ Dom) {t : ℝ} (ht : |t| ≤ u ^ (-C)) {x : Sq n}
    (hx : ¬ InCenter o x) : Φ t w x = w.1 x := by
  have hT : 0 < u ^ (-C) := Real.rpow_pos_of_pos hu _
  have hd : ∀ s ∈ Set.Icc (-(u ^ (-C))) (u ^ (-C)),
      HasDerivWithinAt (fun s => Φ s w x) 0 (Set.Icc (-(u ^ (-C))) (u ^ (-C))) s := by
    intro s hs
    have h1 := hasDerivAt_pi.1 (h.flow w hw s (abs_le.2 hs)).1 x
    rw [h.supp _ x hx] at h1
    exact h1.hasDerivWithinAt
  have h1 := (convex_Icc (-(u ^ (-C))) (u ^ (-C))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hd (fun _ _ => by simp) (Set.mem_Icc.2 ⟨by linarith, hT.le⟩) (abs_le.1 ht)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  rw [h1, h.start w hw]

private theorem fine_move (h : ChartMap u C C₁ D o μ Dom Ret b Φ τ J) (hu : 0 < u) :
    Fine_Move (u ^ C) (u ^ (-(2 * C))) o Dom (fine_cut (u ^ (-(2 * C))) Dom Φ τ)
      (fine_jac (u ^ (-(2 * C))) Dom J) := by
  classical
  set ε := u ^ (-(2 * C)) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hu _
  have hK : 0 ≤ u ^ C := Real.rpow_nonneg hu.le _
  have hv0 : ∀ x : Sq n → ℝ, vlen (x - x) = 0 := fun x => by simp [vlen]
  have hmem : MeasurableSet {p : ℝ × ((Sq n → ℝ) × Υ) | p.2 ∈ Dom ∧ |p.1| ≤ ε} :=
    (h.meas_dom.preimage measurable_snd).inter (measurableSet_le
      (continuous_abs.measurable.comp measurable_fst) measurable_const)
  have hin : ∀ {y w}, w ∈ Dom → |y| ≤ ε → fine_cut ε Dom Φ τ y w = Φ (τ y w) w :=
    fun hw hy => ite_eq_left ⟨hw, hy⟩
  have hinj : ∀ {y w}, w ∈ Dom → |y| ≤ ε → fine_jac ε Dom J y w = J y w :=
    fun hw hy => ite_eq_left ⟨hw, hy⟩
  refine
    { nonneg := hK
      meas_dom := h.meas_dom
      meas_map := ?_
      meas_jac := Measurable.ite hmem h.meas_jac measurable_const
      zero := fun w => ?_
      move := fun y w => ?_
      speed := fun w y hy => ?_
      supp := fun y w x hx => ?_
      inj := fun y hy Y => ?_
      density := fun y hy Y A hA hAm => ?_ }
  · refine Measurable.ite hmem ?_ (measurable_fst.comp measurable_snd)
    exact h.meas_flow.comp (h.meas_time.prodMk measurable_snd)
  · by_cases hw : w ∈ Dom
    · have h0 : |(0 : ℝ)| ≤ ε := by rw [abs_zero]; exact hε0.le
      rw [hin hw h0]
      have h1 := (h.time_close w hw 0 h0).2
      rw [sub_zero, zero_pow two_ne_zero, mul_zero, abs_nonpos_iff] at h1
      rw [h1, h.start w hw]
    · exact ite_eq_right fun hc => hw hc.1
  · by_cases hw : w ∈ Dom ∧ |y| ≤ ε
    · rw [hin hw.1 hw.2, hinj hw.1 hw.2]
      exact h.move_small w hw.1 y hw.2
    · have h1 : 0 ≤ u ^ C * |y| := mul_nonneg hK (abs_nonneg _)
      rw [fine_cut, fine_jac, ite_eq_right hw, ite_eq_right hw, hv0, abs_zero]
      exact ⟨h1, h1⟩
  · by_cases hw : w ∈ Dom
    · obtain ⟨v, hv, hv'⟩ := h.move_speed w hw y hy.le
      refine ⟨v, hv.congr_of_eventuallyEq ?_, hv'⟩
      have h1 : ∀ᶠ z in nhds y, |z| < ε := (isOpen_lt continuous_abs continuous_const).mem_nhds hy
      filter_upwards [h1] with z hz
      exact hin hw hz.le
    · refine ⟨0, (hasDerivAt_const y w.1).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun z => ite_eq_right fun hc => hw hc.1), ?_⟩
      have : vlen (0 : Sq n → ℝ) = 0 := by simp [vlen]
      rw [this]
      exact hK
  · by_cases hw : w ∈ Dom ∧ |y| ≤ ε
    · rw [hin hw.1 hw.2]
      exact fine_flow_supp h hu hw.1 (h.time_close w hw.1 y hw.2).1 hx
    · rw [fine_cut, ite_eq_right hw]
  · refine (h.move_density y hy Y).1.congr fun X hX => ?_
    exact (hin hX hy).symm
  · rw [Set.image_congr fun X hX => hin (hA hX) hy, (h.move_density y hy Y).2 A hA hAm]
    exact setLIntegral_congr_fun hAm fun X hX => by rw [hinj (hA hX) hy]

end One

/-! ### Charts on disjoint squares -/

section Glue

variable {T Υ 𝕜 : Type} {n P : ℕ}

/-- The values `g a` on the square of the chart `a`, and `x` outside the squares. -/
def fine_glue (site : T → Sq n → Fin P × Fin P) (g : T → Sq n → 𝕜) (x : Fin P × Fin P → 𝕜) :
    Fin P × Fin P → 𝕜 :=
  Function.extend (fun p : T × Sq n => site p.1 p.2) (fun p => g p.1 p.2) x

/-- The maps `m (y a)` on all squares together. -/
def fine_map (site : T → Sq n → Fin P × Fin P) (m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ) (y : T → ℝ)
    (w : (T → Υ) × TileField P) : TileField P :=
  fine_glue site (fun a => m (y a) (fine_loc site a w)) w.2

/-- The pairs that are in `D` on every square. -/
def fine_dom (site : T → Sq n → Fin P × Fin P) (D : Set ((Sq n → ℝ) × Υ)) :
    Set ((T → Υ) × TileField P) := {w | ∀ a, fine_loc site a w ∈ D}

variable {site : T → Sq n → Fin P × Fin P}

private theorem fine_glue_at (hs : Function.Injective fun p : T × Sq n => site p.1 p.2)
    (g : T → Sq n → 𝕜) (x : Fin P × Fin P → 𝕜) (a : T) (p : Sq n) :
    fine_glue site g x (site a p) = g a p :=
  hs.extend_apply (fun p : T × Sq n => g p.1 p.2) x (a, p)

private theorem fine_glue_off (g : T → Sq n → 𝕜) (x : Fin P × Fin P → 𝕜) {i : Fin P × Fin P}
    (hi : ∀ a, i ∉ Set.range (site a)) : fine_glue site g x i = x i :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hi p.1 ⟨p.2, hp⟩

private theorem fine_cases (site : T → Sq n → Fin P × Fin P) (i : Fin P × Fin P) :
    (∃ a p, site a p = i) ∨ ∀ a, i ∉ Set.range (site a) := by
  by_cases h : ∃ a p, site a p = i
  · exact Or.inl h
  · exact Or.inr fun a ⟨p, hp⟩ => h ⟨a, p, hp⟩

private theorem fine_one_inj (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) (a : T) :
    Function.Injective (site a) := fun p q h =>
  congrArg Prod.snd (hs (a₁ := (a, p)) (a₂ := (a, q)) h)

private theorem fine_sq_disjoint (hs : Function.Injective fun p : T × Sq n => site p.1 p.2)
    {a b : T} (hab : a ≠ b) : Disjoint (Set.range (site a)) (Set.range (site b)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact hab (congrArg Prod.fst (hs (a₁ := (b, q)) (a₂ := (a, p)) hq)).symm

variable {m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ}

private theorem fine_map_at (hs : Function.Injective fun p : T × Sq n => site p.1 p.2)
    (y : T → ℝ) (w : (T → Υ) × TileField P) (a : T) (p : Sq n) :
    fine_map site m y w (site a p) = m (y a) (fine_loc site a w) p :=
  fine_glue_at hs _ _ a p

private theorem fine_map_off (y : T → ℝ) (w : (T → Υ) × TileField P) {i : Fin P × Fin P}
    (hi : ∀ a, i ∉ Set.range (site a)) : fine_map site m y w i = w.2 i :=
  fine_glue_off _ _ hi

private theorem fine_loc_map (hs : Function.Injective fun p : T × Sq n => site p.1 p.2)
    (y : T → ℝ) (w : (T → Υ) × TileField P) (a : T) :
    fine_loc site a (w.1, fine_map site m y w) = (m (y a) (fine_loc site a w), w.1 a) :=
  Prod.ext (funext fun p => fine_map_at hs y w a p) rfl

private theorem fine_loc_same (hm : ∀ w, m 0 w = w.1)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) {y : T → ℝ} {a : T} (ha : y a = 0)
    (w : (T → Υ) × TileField P) :
    fine_loc site a (w.1, fine_map site m y w) = fine_loc site a w := by
  rw [fine_loc_map hs, ha, hm]
  rfl

private theorem fine_map_zero (hm : ∀ w, m 0 w = w.1)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) (w : (T → Υ) × TileField P) :
    fine_map site m (fun _ => 0) w = w.2 := by
  funext i
  rcases fine_cases site i with ⟨a, p, rfl⟩ | hi
  · rw [fine_map_at hs, hm]
    rfl
  · exact fine_map_off _ _ hi

/-- Maps that move different squares one after the other. -/
private theorem fine_map_map (hm : ∀ w, m 0 w = w.1)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) {y y' : T → ℝ}
    (hy : ∀ a, y a = 0 ∨ y' a = 0) (w : (T → Υ) × TileField P) :
    fine_map site m y' (w.1, fine_map site m y w) = fine_map site m (fun a => y a + y' a) w := by
  funext i
  rcases fine_cases site i with ⟨a, p, rfl⟩ | hi
  · rw [fine_map_at hs, fine_map_at hs]
    rcases hy a with h | h
    · rw [fine_loc_same hm hs h, h, zero_add]
    · rw [h, add_zero, hm, fine_loc_map hs]
  · rw [fine_map_off _ _ hi, fine_map_off _ _ hi]
    exact fine_map_off _ _ hi

/-- The Euclidean distance of a glued vector is at most the sum of the distances on the squares. -/
private theorem fine_glue_len [Fintype T] [RCLike 𝕜]
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) (g : T → Sq n → 𝕜)
    (x : Fin P × Fin P → 𝕜) :
    vlen (fine_glue site g x - x) ≤ ∑ a, vlen (g a - x ∘ site a) := by
  classical
  have h1 : ∑ i, ‖(fine_glue site g x - x) i‖ ^ 2 =
      ∑ a, ∑ p, ‖(g a - x ∘ site a) p‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (f := fun a p => ‖(g a - x ∘ site a) p‖ ^ 2)]
    refine (Fintype.sum_of_injective _ hs _ _ (fun i hi => ?_) fun p => ?_).symm
    · rw [Pi.sub_apply, fine_glue_off _ _ fun a ⟨p, hp⟩ => hi ⟨(a, p), hp⟩, sub_self, norm_zero,
        zero_pow two_ne_zero]
    · rw [Pi.sub_apply, Pi.sub_apply, fine_glue_at hs]
      rfl
  have h2 : ∀ a, 0 ≤ vlen (g a - x ∘ site a) := fun a => Real.sqrt_nonneg _
  have h3 : ∀ a, ∑ p, ‖(g a - x ∘ site a) p‖ ^ 2 = vlen (g a - x ∘ site a) ^ 2 := fun a =>
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  rw [vlen, h1, Finset.sum_congr rfl fun a _ => h3 a]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun a _ => h2 a, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => h2 a

variable [MeasurableSpace Υ]

private theorem fine_dom_meas [Finite T] {D : Set ((Sq n → ℝ) × Υ)} (hD : MeasurableSet D) :
    MeasurableSet (fine_dom site D) := by
  have : fine_dom site D = ⋂ a, fine_loc site a ⁻¹' D := by
    ext w; simp [fine_dom]
  rw [this]
  exact MeasurableSet.iInter fun a => hD.preimage (fine_loc_meas site a)

end Glue

/-! ### The small maps of the tile -/

section Small

attribute [local instance] fine_std fine_tileGauss_prob

variable {T Υ : Type} {n P : ℕ} [MeasurableSpace Υ] {K ε : ℝ} {o : Sq n}
  {Dom : Set ((Sq n → ℝ) × Υ)} {m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {j : ℝ → (Sq n → ℝ) × Υ → ℝ}
  {site : T → Sq n → Fin P × Fin P}

/-- The change of the Gaussian law under a map of some of the coordinates. -/
private theorem fine_extend_density {α β : Type} [Fintype α] [Fintype β] {e : α → β}
    (he : Function.Injective e) {θ : (α → ℝ) → α → ℝ} (hθ : Measurable θ) {D : Set (α → ℝ)}
    (hinj : Set.InjOn θ D) {q : (α → ℝ) → ENNReal} (hq : Measurable q)
    (hd : ∀ A ⊆ D, MeasurableSet A → stdGauss α (θ '' A) = ∫⁻ X in A, q X ∂stdGauss α)
    {A : Set (β → ℝ)} (hA : ∀ x ∈ A, x ∘ e ∈ D) (hAm : MeasurableSet A) :
    Set.InjOn (fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x) A ∧
    stdGauss β ((fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x) '' A) =
      ∫⁻ x in A, q (x ∘ e) ∂stdGauss β := by
  have hce : Measurable fun x : β → ℝ => x ∘ e :=
    measurable_pi_iff.2 fun p => measurable_pi_apply (e p)
  have hG : Measurable fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x :=
    fine_extend_meas he (hθ.comp hce) measurable_id
  have hcomp : ∀ (g : α → ℝ) (x : β → ℝ), Function.extend e g x ∘ e = g := fun g x =>
    funext fun a => he.extend_apply g x a
  have hext : ∀ (g g' : α → ℝ) (x : β → ℝ),
      Function.extend e g (Function.extend e g' x) = Function.extend e g x := by
    intro g g' x
    funext i
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [he.extend_apply, he.extend_apply]
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi,
        Function.extend_apply' _ _ _ hi]
  have hself : ∀ x : β → ℝ, Function.extend e (x ∘ e) x = x := by
    intro x
    funext i
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [he.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hi]
  have hback : ∀ (g : α → ℝ) (x X : β → ℝ),
      Function.extend e (θ (X ∘ e)) X = Function.extend e g x →
      θ (X ∘ e) = g ∧ Function.extend e (X ∘ e) x = X := by
    intro g x X h
    refine ⟨?_, ?_⟩
    · rw [← hcomp (θ (X ∘ e)) X, h, hcomp]
    · rw [← hext (X ∘ e) g x, ← h, hext, hself]
  have hGinj : Set.InjOn (fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x) A := by
    intro X hX X' hX' h
    obtain ⟨h1, h2⟩ := hback _ _ _ h
    rw [← h2, hinj (hA X hX) (hA X' hX') h1, hself]
  refine ⟨hGinj, ?_⟩
  have hmp := fine_resample he
  have hGA : MeasurableSet ((fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x) '' A) :=
    hAm.image_of_measurable_injOn hG hGinj
  have hAx : ∀ x : β → ℝ, MeasurableSet {g : α → ℝ | Function.extend e g x ∈ A} := fun x =>
    (fine_extend_meas he measurable_id measurable_const) hAm
  have hqm : Measurable (A.indicator fun x : β → ℝ => q (x ∘ e)) := (hq.comp hce).indicator hAm
  have hqm' : Measurable fun p : (α → ℝ) × (β → ℝ) =>
      A.indicator (fun x : β → ℝ => q (x ∘ e)) (Function.extend e p.1 p.2) :=
    hqm.comp hmp.measurable
  rw [← hmp.measure_preimage hGA.nullMeasurableSet, Measure.prod_apply_symm (hmp.measurable hGA),
    ← lintegral_indicator hAm, ← hmp.lintegral_comp hqm,
    lintegral_prod_symm _ hqm'.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hset : (fun g : α → ℝ => (g, x)) ⁻¹' ((fun p : (α → ℝ) × (β → ℝ) =>
      Function.extend e p.1 p.2) ⁻¹' ((fun x : β → ℝ => Function.extend e (θ (x ∘ e)) x) '' A)) =
      θ '' {g | Function.extend e g x ∈ A} := by
    ext g
    constructor
    · rintro ⟨X, hX, h⟩
      obtain ⟨h1, h2⟩ := hback _ _ _ h
      exact ⟨X ∘ e, by rw [Set.mem_ofPred_eq, h2]; exact hX, h1⟩
    · rintro ⟨g', hg', rfl⟩
      refine ⟨_, hg', ?_⟩
      change Function.extend e (θ (Function.extend e g' x ∘ e)) (Function.extend e g' x) = _
      rw [hcomp, hext]
  rw [hset, hd _ (fun g hg => by have := hA _ hg; rwa [hcomp] at this) (hAx x),
    ← lintegral_indicator (hAx x)]
  refine lintegral_congr fun g => ?_
  by_cases hg : Function.extend e g x ∈ A
  · rw [Set.indicator_of_mem (show g ∈ {g | Function.extend e g x ∈ A} from hg),
      Set.indicator_of_mem hg, hcomp]
  · rw [Set.indicator_of_notMem (show g ∉ {g | Function.extend e g x ∈ A} from hg),
      Set.indicator_of_notMem hg]

private theorem fine_small_one (h : Fine_Move K ε o Dom m j)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) (a : T) {δ : ℝ} (hδ : δ ≤ ε) :
    SmallMaps (K * δ) (Set.range (site a)) {y : ℝ | |y| ≤ δ}
      (fine_loc site a ⁻¹' Dom : Set ((T → Υ) × TileField P))
      (fun y w => Function.extend (site a) (m y (fine_loc site a w)) w.2)
      (fun y w => j y (fine_loc site a w)) := by
  have he := fine_one_inj hs a
  have hloc : Measurable (fine_loc (Υ := Υ) site a) := fine_loc_meas site a
  have hpair : Measurable fun w : ℝ × ((T → Υ) × TileField P) => (w.1, fine_loc site a w.2) :=
    measurable_fst.prodMk (hloc.comp measurable_snd)
  have hslice : ∀ (y : ℝ) (Y : Υ), Measurable fun X : Sq n → ℝ => (y, ((X, Y) : (Sq n → ℝ) × Υ)) :=
    fun y Y => measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hden : ∀ y : ℝ, |y| ≤ δ → ∀ ℓ : T → Υ, ∀ A ⊆ {x : TileField P | (ℓ, x) ∈
      (fine_loc site a ⁻¹' Dom : Set ((T → Υ) × TileField P))}, MeasurableSet A → _ :=
    fun y hy ℓ A hA hAm => fine_extend_density he
      (θ := fun X => m y (X, ℓ a)) (D := {X | (X, ℓ a) ∈ Dom})
      (q := fun X => ENNReal.ofReal (Real.exp (j y (X, ℓ a))))
      (h.meas_map.comp (hslice y (ℓ a))) (h.inj y (hy.trans hδ) (ℓ a))
      (Real.measurable_exp.comp (h.meas_jac.comp (hslice y (ℓ a)))).ennreal_ofReal
      (h.density y (hy.trans hδ) (ℓ a)) (fun x hx => hA hx) hAm
  refine
    { meas_adm := measurableSet_le continuous_abs.measurable measurable_const
      meas_dom := h.meas_dom.preimage hloc
      meas_map := fine_extend_meas he (h.meas_map.comp hpair) (measurable_snd.comp measurable_snd)
      meas_jac := h.meas_jac.comp hpair
      small := fun y hy w _ => ((h.move y _).2).trans (mul_le_mul_of_nonneg_left hy h.nonneg)
      inj := fun y hy ℓ => (hden y hy ℓ _ subset_rfl ?_).1
      density := fun y hy ℓ A hA hAm => (hden y hy ℓ A hA hAm).2
      fixed := fun y w i hi => Function.extend_apply' _ _ _ hi
      core := fun ℓ x x' hx => ?_ }
  · exact h.meas_dom.preimage (hloc.comp measurable_prodMk_left)
  · have e : fine_loc site a (ℓ, x) = fine_loc site a (ℓ, x') :=
      Prod.ext (funext fun p => hx _ ⟨p, rfl⟩) rfl
    refine ⟨by rw [Set.mem_preimage, Set.mem_preimage, e], fun y => ⟨by rw [e], ?_⟩⟩
    rintro _ ⟨p, rfl⟩
    rw [he.extend_apply, he.extend_apply, e]

private theorem fine_small_mono {Q : ℕ} {A L : Type*} [MeasurableSpace A] [MeasurableSpace L]
    {κ κ' : ℝ} {C C' : Set (Fin Q × Fin Q)} {adm : Set A} {D : Set (L × TileField Q)}
    {F : A → L × TileField Q → TileField Q} {i : A → L × TileField Q → ℝ}
    (h : SmallMaps κ C adm D F i) (hκ : κ ≤ κ') (hC : C ⊆ C') : SmallMaps κ' C' adm D F i := by
  refine { h with
    small := fun k hk w hw => (h.small k hk w hw).trans hκ
    fixed := fun k w i hi => h.fixed k w i fun hc => hi (hC hc)
    core := fun ℓ x x' hx => ?_ }
  obtain ⟨h1, h2⟩ := h.core ℓ x x' fun i hi => hx i (hC hi)
  refine ⟨h1, fun k => ⟨(h2 k).1, fun i hi => ?_⟩⟩
  by_cases hi' : i ∈ C
  · exact (h2 k).2 i hi'
  · rw [h.fixed k _ i hi', h.fixed k _ i hi']
    exact hx i hi

/-- All charts together are a family of small maps, with parameters `|y a| ≤ δ a`. -/
private theorem fine_small [Fintype T] [StandardBorelSpace Υ] (h : Fine_Move K ε o Dom m j)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2) {δ : T → ℝ} (hδ : ∀ a, δ a ≤ ε)
    {κ : ℝ} (hκ : ∑ a, K * δ a ≤ κ) {C : Set (Fin P × Fin P)}
    (hC : ∀ a, Set.range (site a) ⊆ C) :
    SmallMaps κ C {y : T → ℝ | ∀ a, |y a| ≤ δ a} (fine_dom site Dom)
      (fine_map site m) (fun y w => ∑ a, j (y a) (fine_loc site a w)) := by
  have h1 := smallMaps_disjoint (fun a => K * δ a) (fun a => Set.range (site a))
    (fun a b hab => fine_sq_disjoint hs hab) (fun a => {y : ℝ | |y| ≤ δ a})
    (fun a => (fine_loc site a ⁻¹' Dom : Set ((T → Υ) × TileField P)))
    (fun a y w => Function.extend (site a) (m y (fine_loc site a w)) w.2)
    (fun a y w => j y (fine_loc site a w)) fun a => fine_small_one h hs a (hδ a)
  have h2 := fine_small_mono h1 hκ (Set.iUnion_subset hC)
  have e1 : (⋂ a, (fine_loc site a ⁻¹' Dom : Set ((T → Υ) × TileField P))) =
      fine_dom site Dom := by
    ext w; simp [fine_dom]
  have e2 : (fun (k : T → ℝ) (w : (T → Υ) × TileField P) i => w.2 i +
      ∑ a, (Function.extend (site a) (m (k a) (fine_loc site a w)) w.2 i - w.2 i)) =
      fine_map site m := by
    funext y w i
    rcases fine_cases site i with ⟨a, p, rfl⟩ | hi
    · rw [fine_map_at hs, Finset.sum_eq_single a, (fine_one_inj hs a).extend_apply]
      · ring
      · intro b _ hb
        rw [Function.extend_apply', sub_self]
        rintro ⟨q, hq⟩
        exact hb (congrArg Prod.fst (hs (a₁ := (b, q)) (a₂ := (a, p)) hq))
      · exact fun h => absurd (Finset.mem_univ a) h
    · rw [fine_map_off _ _ hi, Finset.sum_eq_zero, add_zero]
      intro a _
      rw [Function.extend_apply' _ _ _ (hi a), sub_self]
  rw [e1, e2] at h2
  exact h2

end Small

/-! ### Smoothing of a joint density -/

section Smooth

open Exposure

attribute [local instance] fine_std

variable {S L : Type} [Fintype S] [DecidableEq S] [MeasurableSpace L]

omit [Fintype S] [DecidableEq S] in
private theorem fine_rot_meas (θ : ℝ) : Measurable fun p : (S → ℝ) × (S → ℝ) => rotPt p θ := by
  unfold rotPt
  fun_prop

omit [DecidableEq S] in
private theorem fine_neg_mp : MeasurePreserving (fun x : S → ℝ => fun i => -x i) (stdGauss S)
    (stdGauss S) := by
  refine measurePreserving_pi _ _ fun _ => ⟨measurable_neg, ?_⟩
  have := ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  rwa [neg_zero] at this

/-- `P_t f(X)` is the mean of `f` over one rotation. -/
private theorem fine_semi_rot {f : (S → ℝ) → ℝ} {B t : ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (ht : 0 ≤ t) (x : S → ℝ) :
    semi t f x = ∫ y, f (rotPt (x, y) (Real.arccos (Real.exp (-t)))) ∂stdGauss S := by
  set θ := Real.arccos (Real.exp (-t)) with hθ
  have hm : ∀ s, Measurable fun y => f (rotPt (x, y) s) := fun s =>
    hf.comp ((fine_rot_meas s).comp measurable_prodMk_left)
  have hi : ∀ s, Integrable (fun y => f (rotPt (x, y) s)) (stdGauss S) := fun s =>
    Integrable.of_bound (hm s).aestronglyMeasurable B (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hB _)
  have h1 : ∫ y, f (rotPt (x, y) (-θ)) ∂stdGauss S = ∫ y, f (rotPt (x, y) θ) ∂stdGauss S := by
    have h2 := (fine_neg_mp (S := S)).integral_comp' (f := MeasurableEquiv.neg (S → ℝ))
      (fun y => f (rotPt (x, y) θ))
    rw [← h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg f (funext fun i => ?_))
    simp [rotPt]
  rw [semi_rotation hf hB ht x, integral_div, integral_add (hi _) (hi _), ← hθ, h1,
    add_self_div_two]

private theorem fine_sm_rot {q : (S → ℝ) × L → ℝ} {B t : ℝ} (hq : Measurable q)
    (hB : ∀ w, |q w| ≤ B) (ht : 0 ≤ t) (w : (S → ℝ) × L) : circle_sm t q w =
      ∫ y, q (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∂stdGauss S :=
  fine_semi_rot (hq.comp measurable_prodMk_right) (fun x => hB (x, w.2)) ht w.1

private theorem fine_sm_meas {q : (S → ℝ) × L → ℝ} {B t : ℝ} (hq : Measurable q)
    (hB : ∀ w, |q w| ≤ B) (ht : 0 ≤ t) : Measurable (circle_sm t q) := by
  have e : circle_sm t q = fun w : (S → ℝ) × L =>
      ∫ y, q (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∂stdGauss S :=
    funext fun w => fine_sm_rot hq hB ht w
  rw [e]
  have h2 : StronglyMeasurable (Function.uncurry fun (w : (S → ℝ) × L) (y : S → ℝ) =>
      q (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2)) :=
    (hq.comp (((fine_rot_meas _).comp (by fun_prop)).prodMk (by fun_prop))).stronglyMeasurable
  exact h2.integral_prod_right.measurable

private theorem fine_sm_abs {q : (S → ℝ) × L → ℝ} {B t : ℝ} (hq : Measurable q)
    (hB : ∀ w, |q w| ≤ B) (ht : 0 ≤ t) (w : (S → ℝ) × L) : |circle_sm t q w| ≤ B :=
  (semi_basic (hq.comp measurable_prodMk_right) (hq.comp measurable_prodMk_right)
    (fun x => hB (x, w.2)) (fun x => hB (x, w.2)) ht ht).2.1 w.1

private theorem fine_sm_nonneg {q : (S → ℝ) × L → ℝ} {B t : ℝ} (hq : Measurable q)
    (hB : ∀ w, |q w| ≤ B) (h0 : ∀ w, 0 ≤ q w) (ht : 0 ≤ t) (w : (S → ℝ) × L) :
    0 ≤ circle_sm t q w := by
  rw [fine_sm_rot hq hB ht]
  exact integral_nonneg fun y => h0 _

omit [DecidableEq S] in
private theorem fine_int {π : Measure L} [IsProbabilityMeasure π] {f : (S → ℝ) × L → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ w, |f w| ≤ B) : Integrable f ((stdGauss S).prod π) :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]; exact hB w)

/-- The smoothing of a joint density moves to the test function. -/
private theorem fine_sm_dual {π : Measure L} [IsProbabilityMeasure π] {q g : (S → ℝ) × L → ℝ}
    {B t : ℝ} (hq : Measurable q) (hg : Measurable g) (hB : ∀ w, |q w| ≤ B)
    (hB' : ∀ w, |g w| ≤ B) (ht : 0 ≤ t) :
    ∫ w, circle_sm t q w * g w ∂(stdGauss S).prod π =
      ∫ w, q w * circle_sm t g w ∂(stdGauss S).prod π := by
  have hb : ∀ {a c : ℝ}, |a| ≤ B → |c| ≤ B → |a * c| ≤ B * B := fun ha hc => by
    rw [abs_mul]
    exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)
  have i1 : Integrable (fun w => circle_sm t q w * g w) ((stdGauss S).prod π) :=
    fine_int ((fine_sm_meas hq hB ht).mul hg) fun w => hb (fine_sm_abs hq hB ht w) (hB' w)
  have i2 : Integrable (fun w => q w * circle_sm t g w) ((stdGauss S).prod π) :=
    fine_int (hq.mul (fine_sm_meas hg hB' ht)) fun w => hb (hB w) (fine_sm_abs hg hB' ht w)
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ => ?_)
  exact (semi_basic (hq.comp measurable_prodMk_right) (hg.comp measurable_prodMk_right)
    (fun x => hB (x, ℓ)) (fun x => hB' (x, ℓ)) ht ht).2.2.2.1

/-- An event that has small probability after the rotation of almost every pair of the first law
has small mass under the smoothed density. -/
private theorem fine_sm_transfer {π : Measure L} [IsProbabilityMeasure π] {q : (S → ℝ) × L → ℝ}
    {Λ t δ : ℝ} (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (h1 : ∫ w, q w ∂(stdGauss S).prod π = 1) (ht : 0 ≤ t) (hδ : 0 ≤ δ) {A : Set ((S → ℝ) × L)}
    (hA : MeasurableSet A) (h : ∀ᵐ w ∂(stdGauss S).prod π, q w ≠ 0 →
      stdGauss S {y | (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∈ A} ≤
        ENNReal.ofReal δ) :
    0 ≤ ∫ w, A.indicator (circle_sm t q) w ∂(stdGauss S).prod π ∧
      ∫ w, A.indicator (circle_sm t q) w ∂(stdGauss S).prod π ≤ δ := by
  have hB : ∀ w, |q w| ≤ max Λ 1 := fun w => by
    rw [abs_of_nonneg (h0 w)]; exact (hΛ w).trans (le_max_left _ _)
  have hg : Measurable (A.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hA
  have hgB : ∀ w, |A.indicator (fun _ => (1 : ℝ)) w| ≤ max Λ 1 := fun w => by
    refine le_trans ?_ (le_max_right _ _)
    by_cases hw : w ∈ A <;> simp [hw]
  refine ⟨integral_nonneg fun w => Set.indicator_nonneg (fun w _ => fine_sm_nonneg hq hB h0 ht w) w,
    ?_⟩
  have e : (fun w => A.indicator (circle_sm t q) w) =
      fun w => circle_sm t q w * A.indicator (fun _ => (1 : ℝ)) w := by
    funext w
    by_cases hw : w ∈ A <;> simp [hw]
  rw [e, fine_sm_dual hq hg hB hgB ht]
  have h2 : ∫ w, q w * δ ∂(stdGauss S).prod π = δ := by rw [integral_mul_const, h1, one_mul]
  conv_rhs => rw [← h2]
  have hbd : ∀ {a c : ℝ}, |a| ≤ max Λ 1 → |c| ≤ max Λ 1 → |a * c| ≤ max Λ 1 * max Λ 1 :=
    fun ha hc => by
      rw [abs_mul]
      exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine integral_mono_ae (fine_int (hq.mul (fine_sm_meas hg hgB ht))
    fun w => hbd (hB w) (fine_sm_abs hg hgB ht w)) ((fine_int hq hB).mul_const δ) ?_
  filter_upwards [h] with w hw
  rcases eq_or_ne (q w) 0 with hz | hz
  · simp [hz]
  · refine mul_le_mul_of_nonneg_left ?_ (h0 w)
    rw [fine_sm_rot hg hgB ht]
    have hm : MeasurableSet {y : S → ℝ | (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∈ A} :=
      (((fine_rot_meas _).comp measurable_prodMk_left).prodMk measurable_const) hA
    have e2 : (fun y : S → ℝ => A.indicator (fun _ => (1 : ℝ))
        (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2)) =
        {y : S → ℝ | (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∈ A}.indicator 1 := by
      funext y
      by_cases hy : (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∈ A <;> simp [hy]
    rw [e2, integral_indicator_one hm]
    exact ENNReal.toReal_le_of_le_ofReal hδ (hw hz)

private theorem fine_sm_one {π : Measure L} [IsProbabilityMeasure π] {q : (S → ℝ) × L → ℝ}
    {Λ t : ℝ} (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (h1 : ∫ w, q w ∂(stdGauss S).prod π = 1) (ht : 0 ≤ t) :
    ∫ w, circle_sm t q w ∂(stdGauss S).prod π = 1 := by
  have hB : ∀ w, |q w| ≤ max Λ 1 := fun w => by
    rw [abs_of_nonneg (h0 w)]; exact (hΛ w).trans (le_max_left _ _)
  have h2 := fine_sm_dual (π := π) (g := fun _ => 1) hq measurable_const hB
    (fun w => by rw [abs_one]; exact le_max_right _ _) ht
  have h3 : ∀ w : (S → ℝ) × L, circle_sm t (fun _ => (1 : ℝ)) w = 1 := fun w => by
    rw [fine_sm_rot (B := 1) measurable_const (fun _ => by simp) ht]
    simp
  simp only [h3, mul_one] at h2
  rw [h2, h1]

/-- The mass of the inner domain under the smoothed density. -/
private theorem fine_norm_bd {π : Measure L} [IsProbabilityMeasure π] {q : (S → ℝ) × L → ℝ}
    {Λ t δ : ℝ} (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (h1 : ∫ w, q w ∂(stdGauss S).prod π = 1) (ht : 0 ≤ t) (hδ : 0 ≤ δ) {D : Set ((S → ℝ) × L)}
    (hD : MeasurableSet D) (h : ∀ w, q w ≠ 0 →
      stdGauss S {y | (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∉ D} ≤
        ENNReal.ofReal δ) :
    1 - δ ≤ circle_norm t π q D ∧ circle_norm t π q D ≤ 1 := by
  have hB : ∀ w, |q w| ≤ max Λ 1 := fun w => by
    rw [abs_of_nonneg (h0 w)]; exact (hΛ w).trans (le_max_left _ _)
  have h2 := fine_sm_transfer hq h0 hΛ h1 ht hδ hD.compl (Filter.Eventually.of_forall h)
  have hi := fine_int (π := π) (fine_sm_meas hq hB ht) (fine_sm_abs hq hB ht)
  have h3 := integral_add_compl hD hi
  rw [integral_indicator hD.compl] at h2
  rw [fine_sm_one hq h0 hΛ h1 ht] at h3
  rw [circle_norm, integral_indicator hD]
  constructor <;> linarith [h2.1, h2.2]

private theorem fine_sm_core {q : (S → ℝ) × L → ℝ} {B t : ℝ} (hq : Measurable q)
    (hB : ∀ w, |q w| ≤ B) (ht : 0 ≤ t) {C : Set S}
    (hC : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → q (x, ℓ) = q (x', ℓ)) (ℓ : L) {x x' : S → ℝ}
    (hx : ∀ i ∈ C, x i = x' i) : circle_sm t q (x, ℓ) = circle_sm t q (x', ℓ) := by
  have e : ∀ z : S → ℝ, circle_sm t q (z, ℓ) =
      ∫ y, q (rotPt (z, y) (Real.arccos (Real.exp (-t))), ℓ) ∂stdGauss S := fun z =>
    fine_sm_rot hq hB ht (z, ℓ)
  rw [e, e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => hC ℓ _ _ fun i hi => ?_)
  simp only [rotPt, hx i hi]

omit [Fintype S] [DecidableEq S] in
/-- The rotation of §45.5 is the rotation by the angle `arccos (e^{-r})`. -/
private theorem fine_rotField {r : ℝ} (hr : 0 ≤ r) (X U : S → ℝ) :
    rotField r X U = rotPt (X, U) (Real.arccos (Real.exp (-r))) := by
  have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.exp (-(2 * r)) = Real.exp (-r) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  funext i
  simp only [rotField, rotPt]
  rw [Real.cos_arccos (by linarith [Real.exp_pos (-r)]) h1, Real.sin_arccos, h2]
  ring

end Smooth

/-! ### The base law and the output densities -/

section Dens

open Exposure

attribute [local instance] fine_std fine_tileGauss_prob

variable {L : Type} [MeasurableSpace L] {Q : ℕ}

/-- The density of the base law: the smoothed density, restricted to `D` and normalized. -/
def fine_dens (r : ℝ) (π : Measure L) (q : TileField Q × L → ℝ) (D : Set (L × TileField Q))
    (w : L × TileField Q) : ENNReal :=
  ENNReal.ofReal ((circle_norm r π q (Prod.swap ⁻¹' D))⁻¹ *
    (Prod.swap ⁻¹' D).indicator (circle_sm r q) w.swap)

variable {r Λ : ℝ} {π : Measure L} [IsProbabilityMeasure π] {q : TileField Q × L → ℝ}
  {D : Set (L × TileField Q)}

private theorem fine_dens_props (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (hr : 0 ≤ r) (hD : MeasurableSet D) (hZ : 1 / 2 ≤ circle_norm r π q (Prod.swap ⁻¹' D)) :
    Measurable (fine_dens r π q D) ∧ (∀ w, fine_dens r π q D w ≤ ENNReal.ofReal (2 * Λ)) ∧
      (∀ w ∉ D, fine_dens r π q D w = 0) ∧
      ((π.prod (tileGauss Q)).withDensity (fine_dens r π q D)) Set.univ = 1 := by
  have hB : ∀ w, |q w| ≤ Λ := fun w => by rw [abs_of_nonneg (h0 w)]; exact hΛ w
  have hsw : MeasurableSet (Prod.swap ⁻¹' D : Set (TileField Q × L)) := hD.preimage measurable_swap
  set Z := circle_norm r π q (Prod.swap ⁻¹' D) with hZd
  have hZ0 : 0 < Z := by linarith
  have hm : Measurable ((Prod.swap ⁻¹' D : Set (TileField Q × L)).indicator (circle_sm r q)) :=
    (fine_sm_meas hq hB hr).indicator hsw
  have hn : ∀ w, 0 ≤ (Prod.swap ⁻¹' D : Set (TileField Q × L)).indicator (circle_sm r q) w :=
    fun w => Set.indicator_nonneg (fun w _ => fine_sm_nonneg hq hB h0 hr w) w
  have hdm : Measurable (fine_dens r π q D) :=
    ((hm.comp measurable_swap).const_mul _).ennreal_ofReal
  have hle : ∀ w, (Prod.swap ⁻¹' D : Set (TileField Q × L)).indicator (circle_sm r q) w ≤ Λ := by
    intro w
    refine Set.indicator_le' (fun w _ => ?_) (fun w _ => (h0 w).trans (hΛ w)) w
    exact (le_abs_self _).trans (fine_sm_abs hq hB hr w)
  refine ⟨hdm, fun w => ENNReal.ofReal_le_ofReal ?_, fun w hw => ?_, ?_⟩
  · refine mul_le_mul ?_ (hle _) (hn _) zero_le_two
    rw [inv_le_comm₀ hZ0 zero_lt_two]
    linarith
  · rw [fine_dens, Set.indicator_of_notMem (show w.swap ∉ (Prod.swap ⁻¹' D : Set _) from hw),
      mul_zero, ENNReal.ofReal_zero]
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have e := (Measure.measurePreserving_swap (μ := tileGauss Q) (ν := π)).lintegral_comp hdm
    rw [← e]
    simp only [fine_dens, Prod.swap_swap]
    rw [← hZd, fine_tileGauss, ← ofReal_integral_eq_lintegral_ofReal
      ((fine_int (B := Λ) hm fun w => by rw [abs_of_nonneg (hn w)]; exact hle w).const_mul _)
      (Filter.Eventually.of_forall fun w => mul_nonneg (inv_nonneg.2 hZ0.le) (hn w)),
      integral_const_mul]
    change ENNReal.ofReal (Z⁻¹ * Z) = 1
    rw [inv_mul_cancel₀ hZ0.ne', ENNReal.ofReal_one]

omit [IsProbabilityMeasure π] in
private theorem fine_dens_core (hq : Measurable q) (hB : ∀ w, |q w| ≤ Λ) (hr : 0 ≤ r)
    {C : Set (Fin Q × Fin Q)}
    (hC : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → q (x, ℓ) = q (x', ℓ))
    (hDC : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → ((ℓ, x) ∈ D ↔ (ℓ, x') ∈ D)) (ℓ : L)
    {x x' : TileField Q} (hx : ∀ i ∈ C, x i = x' i) :
    fine_dens r π q D (ℓ, x) = fine_dens r π q D (ℓ, x') := by
  have h1 := fine_sm_core hq hB hr hC ℓ hx
  have h2 := hDC ℓ x x' hx
  rw [fine_dens, fine_dens]
  congr 2
  by_cases h : (ℓ, x) ∈ D
  · rw [Set.indicator_of_mem (show (ℓ, x).swap ∈ (Prod.swap ⁻¹' D : Set _) from h),
      Set.indicator_of_mem (show (ℓ, x').swap ∈ (Prod.swap ⁻¹' D : Set _) from h2.1 h)]
    exact h1
  · rw [Set.indicator_of_notMem (show (ℓ, x).swap ∉ (Prod.swap ⁻¹' D : Set _) from h),
      Set.indicator_of_notMem (show (ℓ, x').swap ∉ (Prod.swap ⁻¹' D : Set _) from
        fun h' => h (h2.2 h'))]

/-- The density of the image under a family of small maps, as a real function that is zero at the
parameters outside `adm`. -/
private theorem fine_out {K₀ K : Type} [MeasurableSpace K₀] [StandardBorelSpace K₀]
    [MeasurableSpace K] [StandardBorelSpace L] {κ Λ : ℝ} {C : Set (Fin Q × Fin Q)} {adm₀ : Set K₀}
    {F : K₀ → L × TileField Q → TileField Q} {i : K₀ → L × TileField Q → ℝ}
    (h : SmallMaps κ C adm₀ D F i) (hΛ : 0 ≤ Λ) {g : L × TileField Q → ENNReal}
    (hg : Measurable g) (hgΛ : ∀ w, g w ≤ ENNReal.ofReal Λ) (hgD : ∀ w ∉ D, g w = 0)
    (hgC : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → g (ℓ, x) = g (ℓ, x')) {adm : Set K}
    (hadm : MeasurableSet adm) {sh : K → K₀} (hsh : Measurable sh)
    (hsa : ∀ k ∈ adm, sh k ∈ adm₀) :
    ∃ out : K → L → TileField Q → ℝ,
      (Measurable fun w : K × (L × TileField Q) => out w.1 w.2.1 w.2.2) ∧
      (∀ k ℓ x, 0 ≤ out k ℓ x ∧ out k ℓ x ≤ Real.exp κ * Λ) ∧
      (∀ k ℓ x x', (∀ i ∈ C, x i = x' i) → out k ℓ x = out k ℓ x') ∧
      (∀ k ∈ adm, ∀ w ∈ D, out k w.1 (F (sh k) w) = (g w).toReal * Real.exp (-i (sh k) w)) ∧
      (∀ k ℓ z, (k ∈ adm → ∀ x, (ℓ, x) ∈ D → F (sh k) (ℓ, x) ≠ z) → out k ℓ z = 0) ∧
      ∀ k ∈ adm, ((π.prod (tileGauss Q)).withDensity g).map (fun w => (w.1, F (sh k) w)) =
        (π.prod (tileGauss Q)).withDensity fun w => ENNReal.ofReal (out k w.1 w.2) := by
  classical
  obtain ⟨q', m1, m2, m3, m4, m5, m6⟩ := image_density h π hΛ g hg hgΛ hgD hgC
  have hfin : ∀ w, q' w ≠ ⊤ := fun w => ((m2 w).trans_lt ENNReal.ofReal_lt_top).ne
  have hexp : 0 ≤ Real.exp κ * Λ := mul_nonneg (Real.exp_nonneg _) hΛ
  refine ⟨fun k ℓ x => if k ∈ adm then (q' (sh k, ℓ, x)).toReal else 0, ?_, fun k ℓ x => ?_,
    fun k ℓ x x' hx => ?_, fun k hk w hw => ?_, fun k ℓ z hz => ?_, fun k hk => ?_⟩
  · refine Measurable.ite (hadm.preimage measurable_fst) ?_ measurable_const
    exact (m1.comp ((hsh.comp measurable_fst).prodMk measurable_snd)).ennreal_toReal
  · dsimp only
    split_ifs
    · exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hexp (m2 _)⟩
    · exact ⟨le_rfl, hexp⟩
  · dsimp only
    rw [m3 (sh k) ℓ x x' hx]
  · dsimp only
    rw [ite_eq_left hk, m4 (sh k) (hsa k hk) w hw, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · dsimp only
    by_cases hk : k ∈ adm
    · rw [ite_eq_left hk, m5 (sh k) (hsa k hk) ℓ z (hz hk), ENNReal.toReal_zero]
    · rw [ite_eq_right hk]
  · rw [m6 (sh k) (hsa k hk)]
    refine congrArg _ (funext fun w => ?_)
    dsimp only
    rw [ite_eq_left hk, ENNReal.ofReal_toReal (hfin _)]

/-- A map with an independent parameter: the density of the joint image is the density at fixed
parameter. -/
private theorem fine_fiber {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {β : Measure (L × TileField Q)} [SFinite β] {g : Θ → L × TileField Q → ENNReal}
    {F : Θ → L × TileField Q → TileField Q}
    (hg : Measurable fun w : Θ × (L × TileField Q) => g w.1 w.2)
    (hF : Measurable fun w : Θ × (L × TileField Q) => F w.1 w.2)
    (h : ∀ᵐ θ ∂ν, β.map (fun w => (w.1, F θ w)) = (π.prod (tileGauss Q)).withDensity (g θ)) :
    ((π.prod ν).prod (tileGauss Q)).withDensity (fun w => g w.1.2 (w.1.1, w.2)) =
      (β.prod ν).map fun w => ((w.1.1, w.2), F w.2 w.1) := by
  have mT : Measurable fun w : (L × TileField Q) × Θ => ((w.1.1, w.2), F w.2 w.1) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (hF.comp measurable_swap)
  have mg : Measurable fun w : (L × Θ) × TileField Q => g w.1.2 (w.1.1, w.2) :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have mgs : ∀ θ, Measurable (g θ) := fun θ => hg.comp measurable_prodMk_left
  have mφs : ∀ θ, Measurable fun w : L × TileField Q => φ ((w.1, θ), w.2) := fun θ =>
    hφ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have mφ' : Measurable fun w : (L × TileField Q) × Θ => φ ((w.1.1, w.2), F w.2 w.1) := hφ.comp mT
  have mφ'' : Measurable fun w : (L × Θ) × TileField Q => g w.1.2 (w.1.1, w.2) * φ w := mg.mul hφ
  have mφ3 : Measurable fun w : Θ × (L × TileField Q) =>
      g w.1 w.2 * φ ((w.2.1, w.1), w.2.2) :=
    hg.mul (hφ.comp (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
  rw [lintegral_map hφ mT, lintegral_withDensity_eq_lintegral_mul _ mg hφ,
    lintegral_prod_symm _ mφ'.aemeasurable]
  have right : ∫⁻ θ, ∫⁻ w, φ ((w.1, θ), F θ w) ∂β ∂ν =
      ∫⁻ θ, ∫⁻ w, g θ w * φ ((w.1, θ), w.2) ∂π.prod (tileGauss Q) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [h] with θ hθ
    have mFθ : Measurable fun w : L × TileField Q => (w.1, F θ w) :=
      measurable_fst.prodMk (hF.comp measurable_prodMk_left)
    have e1 := lintegral_map (μ := β) (mφs θ) mFθ
    rw [hθ, lintegral_withDensity_eq_lintegral_mul _ (mgs θ) (mφs θ)] at e1
    exact e1.symm
  rw [right]
  change ∫⁻ w, g w.1.2 (w.1.1, w.2) * φ w ∂(π.prod ν).prod (tileGauss Q) = _
  rw [lintegral_prod _ mφ''.aemeasurable, lintegral_prod_symm _
    (mφ''.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun θ => ?_
  exact (lintegral_prod _ (mφ3.comp measurable_prodMk_left).aemeasurable).symm

private theorem fine_cube (J : Type) [Fintype J] :
    ∀ᵐ θ ∂cubeLaw J, ∀ j, |θ j| ≤ 1 := by
  refine ae_all_iff.2 fun j => ?_
  have h1 : ∀ᵐ x ∂jitter, |x| ≤ 1 := by
    unfold jitter
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact abs_le.2 hx
  have : IsFiniteMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  exact (Measure.quasiMeasurePreserving_eval (fun _ : J => jitter) j).ae h1

end Dens

/-! ### The tile with pins -/

section Pin

open Exposure

attribute [local instance] fine_std fine_tileGauss_prob

variable {J Υ : Type} [Fintype J] [MeasurableSpace Υ] {n P : ℕ}

/-- The perturbations of the pencils at the pins and at the centre for the shifts `t j` and `y` of
`H`. -/
def fine_ys (t : J → ℝ) (y : ℝ) : Option J → ℝ
  | none => -y
  | some j => -t j

/-- The tile with the charts on the squares `site a`: the square of the pin `j` for `a = some j`,
the central square for `a = none`. The labels are the sketches. -/
def fine_pin (μ : Measure Υ) (site : Option J → Sq n → Fin (P * 1) × Fin (P * 1))
    (m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ) (pos : J → Fin (P * 1) × Fin (P * 1)) (amp : ℝ)
    (g : (Option J → Υ) × TileField (P * 1) → ENNReal)
    (out : (J → ℝ) × ℝ → (Option J → Υ) → TileField (P * 1) → ℝ) : PinTile P 1 where
  Sk := Option J → Υ
  skLaw := Measure.pi fun _ => μ
  J := J
  pos := pos
  amp := amp
  baseDens := g
  region := ⋃ j, Set.range (site (some j))
  pinMap t := fine_map site m (fine_ys t 0)
  cenMap y := fine_map site m (fine_ys (fun _ => 0) y)
  out := out

omit [Fintype J] in
private theorem fine_ys_add (t : J → ℝ) (y : ℝ) :
    (fun a => fine_ys t 0 a + fine_ys (fun _ => 0) y a) = fine_ys t y := by
  funext a
  cases a <;> simp [fine_ys]

omit [Fintype J] in
private theorem fine_ys_or (t : J → ℝ) (y : ℝ) (a : Option J) :
    fine_ys t 0 a = 0 ∨ fine_ys (fun _ => 0) y a = 0 := by
  cases a <;> simp [fine_ys]

omit [Fintype J] in
private theorem fine_ys_meas {Ω : Type*} [MeasurableSpace Ω] {t : Ω → J → ℝ} {y : Ω → ℝ}
    (ht : Measurable t) (hy : Measurable y) : Measurable fun w => fine_ys (t w) (y w) := by
  refine measurable_pi_iff.2 fun a => ?_
  cases a with
  | none => exact hy.neg
  | some j => exact ((measurable_pi_apply j).comp ht).neg

variable {K ε : ℝ} {o : Sq n} {Dom : Set ((Sq n → ℝ) × Υ)}
  {m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {jac : ℝ → (Sq n → ℝ) × Υ → ℝ}
  {site : Option J → Sq n → Fin (P * 1) × Fin (P * 1)}

omit [Fintype J] in
private theorem fine_map_meas (h : Fine_Move K ε o Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq n => site p.1 p.2) :
    Measurable fun w : (Option J → ℝ) × ((Option J → Υ) × TileField (P * 1)) =>
      fine_map site m w.1 w.2 := by
  refine fine_extend_meas (Ω := (Option J → ℝ) × ((Option J → Υ) × TileField (P * 1)))
    (e := fun p : Option J × Sq n => site p.1 p.2)
    (g := fun w p => m (w.1 p.1) (fine_loc site p.1 w.2) p.2) (x := fun w => w.2.2) hs ?_
    (measurable_snd.comp measurable_snd)
  refine measurable_pi_iff.2 fun p => ?_
  have h1 : Measurable fun w : (Option J → ℝ) × ((Option J → Υ) × TileField (P * 1)) =>
      (w.1 p.1, fine_loc site p.1 w.2) :=
    ((measurable_pi_apply p.1).comp measurable_fst).prodMk
      ((fine_loc_meas site p.1).comp measurable_snd)
  have h2 : Measurable fun w : (Option J → ℝ) × ((Option J → Υ) × TileField (P * 1)) =>
      m (w.1 p.1) (fine_loc site p.1 w.2) := h.meas_map.comp h1
  exact (measurable_pi_apply p.2).comp h2

private theorem fine_snd_density {L : Type} [MeasurableSpace L] {Q : ℕ} (π : Measure L)
    [IsProbabilityMeasure π] {G : L × TileField Q → ENNReal} (hG : Measurable G) :
    ((π.prod (tileGauss Q)).withDensity G).map Prod.snd =
      (tileGauss Q).withDensity fun x => ∫⁻ ℓ, G (ℓ, x) ∂π := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have m1 : Measurable fun w : L × TileField Q => φ w.2 := hφ.comp measurable_snd
  have m2 : Measurable fun w : L × TileField Q => G w * φ w.2 := hG.mul m1
  have m3 : Measurable fun x : TileField Q => ∫⁻ ℓ, G (ℓ, x) ∂π := hG.lintegral_prod_left'
  rw [lintegral_map hφ measurable_snd, lintegral_withDensity_eq_lintegral_mul _ hG m1,
    lintegral_withDensity_eq_lintegral_mul _ m3 hφ]
  change ∫⁻ w, G w * φ w.2 ∂π.prod (tileGauss Q) = _
  rw [lintegral_prod_symm _ m2.aemeasurable]
  refine lintegral_congr fun x => ?_
  have m4 : Measurable fun ℓ => G (ℓ, x) := hG.comp measurable_prodMk_right
  exact lintegral_mul_const (φ x) m4

variable {μ : Measure Υ} [IsProbabilityMeasure μ] {pos : J → Fin (P * 1) × Fin (P * 1)} {amp : ℝ}
  {g : (Option J → Υ) × TileField (P * 1) → ENNReal}
  {out : (J → ℝ) × ℝ → (Option J → Υ) → TileField (P * 1) → ℝ}

/-- The output laws at fixed uniform variables and central shift. -/
def fine_IsOut (μ : Measure Υ) (site : Option J → Sq n → Fin (P * 1) × Fin (P * 1))
    (m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ) (amp R : ℝ)
    (g : (Option J → Υ) × TileField (P * 1) → ENNReal)
    (out : (J → ℝ) × ℝ → (Option J → Υ) → TileField (P * 1) → ℝ) : Prop :=
  ∀ θ : J → ℝ, (∀ j, |θ j| ≤ 1) → ∀ y : ℝ, |y| ≤ R →
    (((Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1))).withDensity g).map
      (fun w => (w.1, fine_map site m (fine_ys (fun j => amp * θ j) y) w)) =
    ((Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1))).withDensity
      fun w => ENNReal.ofReal (out (θ, y) w.1 w.2)

private theorem fine_joint (h : Fine_Move K ε o Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq n => site p.1 p.2)
    (hgm : ((Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1))).withDensity g Set.univ = 1)
    (hout : Measurable fun w : ((J → ℝ) × ℝ) × ((Option J → Υ) × TileField (P * 1)) =>
      out w.1 w.2.1 w.2.2) {R : ℝ} (hO : fine_IsOut μ site m amp R g out) {y : ℝ} (hy : |y| ≤ R) :
    (((Measure.pi fun _ : Option J => μ).prod (cubeLaw J)).prod (tileGauss (P * 1))).withDensity
        (fun w => ENNReal.ofReal (out (w.1.2, y) w.1.1 w.2)) =
      ((((Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1))).withDensity g).prod
        (cubeLaw J)).map fun w =>
          ((w.1.1, w.2), fine_map site m (fine_ys (fun j => amp * w.2 j) y) w.1) := by
  have : IsProbabilityMeasure
      (((Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1))).withDensity g) := ⟨hgm⟩
  refine fine_fiber (g := fun θ w => ENNReal.ofReal (out (θ, y) w.1 w.2))
    (F := fun θ w => fine_map site m (fine_ys (fun j => amp * θ j) y) w) ?_ ?_ ?_
  · exact (hout.comp ((measurable_fst.prodMk measurable_const).prodMk
      measurable_snd)).ennreal_ofReal
  · refine (fine_map_meas h hs).comp (Measurable.prodMk (fine_ys_meas ?_ measurable_const)
      measurable_snd)
    refine measurable_pi_iff.2 fun j => Measurable.const_mul ?_ amp
    exact (measurable_pi_apply j).comp measurable_fst
  · filter_upwards [fine_cube J] with θ hθ
    exact hO θ hθ y hy

/-- The law on presence is the image of the base law and of the cube. -/
private theorem fine_present (h : Fine_Move K ε o Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq n => site p.1 p.2)
    (hgm : ((Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1))).withDensity g Set.univ = 1)
    (hout : Measurable fun w : ((J → ℝ) × ℝ) × ((Option J → Υ) × TileField (P * 1)) =>
      out w.1 w.2.1 w.2.2) {R : ℝ} (hR : 0 ≤ R) (hO : fine_IsOut μ site m amp R g out) :
    (fine_pin μ site m pos amp g out).toTile.present =
      ((fine_pin μ site m pos amp g out).base.prod (cubeLaw J)).map fun w =>
        ((w.1.1, w.2), (fine_pin μ site m pos amp g out).pinMap (fun j => amp * w.2 j) w.1) :=
  fine_joint h hs hgm hout hO (y := 0) (abs_zero.trans_le hR)

end Pin

section Law

open Exposure

attribute [local instance] fine_std fine_tileGauss_prob

variable {J Υ : Type} [Fintype J] [MeasurableSpace Υ] {P : ℕ} [NeZero P] {s : TileScale}
  {K ε : ℝ} {Dom Sk : Set ((Sq (chartSide s) → ℝ) × Υ)}
  {m : ℝ → (Sq (chartSide s) → ℝ) × Υ → Sq (chartSide s) → ℝ}
  {jac : ℝ → (Sq (chartSide s) → ℝ) × Υ → ℝ}
  {site : Option J → Sq (chartSide s) → Fin (P * 1) × Fin (P * 1)}
  {μ : Measure Υ} [IsProbabilityMeasure μ] {pos : J → Fin (P * 1) × Fin (P * 1)} {amp : ℝ}
  {g : (Option J → Υ) × TileField (P * 1) → ENNReal}
  {out : (J → ℝ) × ℝ → (Option J → Υ) → TileField (P * 1) → ℝ}

/-- The central map moves the central part of the central square by at most `K |y|`. -/
private theorem fine_cen_moves (h : Fine_Move K ε (chartMid s) Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq (chartSide s) => site p.1 p.2)
    (hsc : site none = chartSite P 1 s)
    (hr : s.rc + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + s.rc + 2 ≤ P * 1) (hc : 16 * s.chartN ≤ s.rc) (y : ℝ)
    (w : (Option J → Υ) × TileField (P * 1)) :
    (∀ i ∉ tileSquare P 1 (4 * s.chartN), fine_map site m (fine_ys (fun _ => 0) y) w i = w.2 i) ∧
      vlen (fine_map site m (fine_ys (fun _ => 0) y) w - w.2) ≤ K * |y| := by
  have h0 : ∀ (j : J), fine_ys (fun _ : J => (0 : ℝ)) y (some j) = 0 := fun j => by simp [fine_ys]
  constructor
  · intro i hi
    rcases fine_cases site i with ⟨a, p, rfl⟩ | hi'
    · rw [fine_map_at hs]
      cases a with
      | none =>
        refine h.supp _ _ _ fun hp => hi ?_
        rw [hsc]
        exact ((chartSite_spec hr hc).2.2.2.2 p).1 hp
      | some j =>
        rw [h0, h.zero]
        rfl
    · exact fine_map_off _ _ hi'
  · refine (fine_glue_len hs _ _).trans ?_
    rw [Fintype.sum_option, Finset.sum_eq_zero, add_zero]
    · have h1 := (h.move (-y) (fine_loc site none w)).1
      rw [abs_neg] at h1
      exact h1
    · intro j _
      rw [h0, h.zero]
      simp [fine_loc, vlen]

private theorem fine_tileLaw (h : Fine_Move K ε (chartMid s) Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq (chartSide s) => site p.1 p.2)
    (hsc : site none = chartSite P 1 s)
    (hr : s.rc + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + s.rc + 2 ≤ P * 1) (hc : 16 * s.chartN ≤ s.rc)
    (hM : 0 < s.M) (hp : 0 < s.p) (hp' : s.p' = 0) (hσ' : s.σ' = 0) (hΛ' : s.Λ' = 1)
    (hΛ : 0 ≤ s.Λ) (hsm : s.p * s.Λ ≤ 1 / 2) (hf : s.IsFine) (hR0 : 0 ≤ s.R) (hRε : s.R ≤ ε)
    (hKΘ : K ≤ s.v ^ s.CΘ)
    (hgm : ((Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1))).withDensity g Set.univ = 1)
    (hout : Measurable fun w : ((J → ℝ) × ℝ) × ((Option J → Υ) × TileField (P * 1)) =>
      out w.1 w.2.1 w.2.2)
    (hob : ∀ k ℓ x, 0 ≤ out k ℓ x ∧ out k ℓ x ≤ s.Λ)
    (hoc : ∀ k ℓ x x', (∀ i ∈ tileSquare P 1 s.rc, x i = x' i) → out k ℓ x = out k ℓ x')
    (hO : fine_IsOut μ site m amp s.R g out)
    (hSm : MeasurableSet (Dom ∩ Sk))
    (hSk : ((Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1))).withDensity g
      {w | fine_loc site none w ∉ Dom ∩ Sk} ≤ ENNReal.ofReal (Real.exp (-(s.a₀ * s.v))))
    (hext : ∀ w ∈ Dom ∩ Sk, ∀ y : ℝ, |y| ≤ ε →
      IsUnit (chartPencil s.M (4 - s.E) (chartSide s) (m y w)).det ∧
      IsUnit (chartPencil s.M (4 - s.E) (chartSide s) w.1 + y • pointProj ℝ (chartMid s)).det ∧
      OpLe (schurS (bdry ℝ (chartSide s)) (chartPencil s.M (4 - s.E) (chartSide s) (m y w)) -
        schurS (bdry ℝ (chartSide s)) (chartPencil s.M (4 - s.E) (chartSide s) w.1 +
          y • pointProj ℝ (chartMid s))) (Real.exp (-(s.a₀ * s.v)))) :
    (fine_pin μ site m pos amp g out).toTile.IsTileLaw s := by
  have hβ : IsProbabilityMeasure
      (((Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1))).withDensity g) := ⟨hgm⟩
  set t := (fine_pin μ site m pos amp g out).toTile with ht
  set π : Measure ((Option J → Υ) × (J → ℝ)) :=
    (Measure.pi fun _ : Option J => μ).prod (cubeLaw J) with hπ
  have hpr : t.present = ((((Measure.pi fun _ : Option J => μ).prod
      (tileGauss (P * 1))).withDensity g).prod (cubeLaw J)).map fun w =>
        ((w.1.1, w.2), fine_map site m (fine_ys (fun j => amp * w.2 j) 0) w.1) :=
    fine_present (pos := pos) h hs hgm hout hR0 hO
  have hmap := fine_map_meas h hs
  have hswap : ∀ y : ℝ, Measurable fun w : ((Option J → Υ) × (J → ℝ)) × TileField (P * 1) =>
      (((w.1.2, y) : (J → ℝ) × ℝ), ((w.1.1, w.2) : (Option J → Υ) × TileField (P * 1))) :=
    fun y => ((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hpinM : Measurable fun w : ((Option J → Υ) × TileField (P * 1)) × (J → ℝ) =>
      ((w.1.1, w.2), fine_map site m (fine_ys (fun j => amp * w.2 j) 0) w.1) := by
    refine ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (hmap.comp
      (Measurable.prodMk (fine_ys_meas ?_ measurable_const) measurable_fst))
    refine measurable_pi_iff.2 fun j => Measurable.const_mul ?_ amp
    exact (measurable_pi_apply j).comp measurable_snd
  have hprA : ∀ A : Set (((Option J → Υ) × (J → ℝ)) × TileField (P * 1)), MeasurableSet A →
      t.present A = ((((Measure.pi fun _ : Option J => μ).prod
        (tileGauss (P * 1))).withDensity g).prod (cubeLaw J)) ((fun w =>
        ((w.1.1, w.2), fine_map site m (fine_ys (fun j => amp * w.2 j) 0) w.1)) ⁻¹' A) :=
    fun A hA => (congrArg (fun ν : Measure (((Option J → Υ) × (J → ℝ)) × TileField (P * 1)) => ν A)
      hpr).trans (Measure.map_apply hpinM hA)
  have hcen : Measurable fun w : (((Option J → Υ) × (J → ℝ)) × TileField (P * 1)) × ℝ =>
      fine_map site m (fine_ys (fun _ => 0) w.2) (w.1.1.1, w.1.2) :=
    hmap.comp ((fine_ys_meas measurable_const measurable_snd).prodMk
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)))
  have hint : ∀ (y : ℝ) (x : TileField (P * 1)),
      Integrable (fun ℓ : (Option J → Υ) × (J → ℝ) => out (ℓ.2, y) ℓ.1 x) π := fun y x =>
    Integrable.of_bound ((hout.comp (hswap y)).comp measurable_prodMk_right).aestronglyMeasurable
      s.Λ (Filter.Eventually.of_forall fun ℓ => by
        rw [Real.norm_of_nonneg (hob _ _ _).1]; exact (hob _ _ _).2)
  refine
    { M_pos := hM
      p_pos := hp
      late_nonneg := ⟨hp'.ge, hσ'.ge⟩
      dens_nonneg := ⟨hΛ, by rw [hΛ']; exact zero_le_one⟩
      small := by rw [hp', zero_mul, add_zero]; exact hsm
      room := hr
      chart_core := hc
      prior := inferInstanceAs (IsProbabilityMeasure π)
      meas_dens := (hout.comp (hswap 0)).ennreal_ofReal
      sup_dens := fun w => ENNReal.ofReal_le_ofReal (hob _ _ _).2
      mass := ?_
      core_dens := fun ℓ x x' hx => congrArg ENNReal.ofReal (hoc _ _ x x' hx)
      meas_chg := hcen
      meas_shift := ?_
      sup_shift := fun y _ x => ENNReal.ofReal_le_ofReal ?_
      core_shift := fun y _ x x' hx => ?_
      shift_law := fun y hy => ?_
      literal := fun h => absurd hf h
      moves := fun _ ℓ y x hy => ?_
      exterior := fun _ => ?_
      meas_late := ⟨measurable_const, measurable_const⟩
      sup_late := fun x => ?_
      mass_late := ?_
      core_late := fun x x' _ => ⟨rfl, rfl⟩ }
  · refine (hprA _ MeasurableSet.univ).trans ?_
    rw [Set.preimage_univ]
    exact measure_univ
  · have hsw : Measurable fun p : (ℝ × TileField (P * 1)) × ((Option J → Υ) × (J → ℝ)) =>
        (((p.2.2, p.1.1) : (J → ℝ) × ℝ), ((p.2.1, p.1.2) : (Option J → Υ) × TileField (P * 1))) :=
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
    have h2 : StronglyMeasurable (Function.uncurry fun (w : ℝ × TileField (P * 1))
        (ℓ : (Option J → Υ) × (J → ℝ)) => out (ℓ.2, w.1) ℓ.1 w.2) :=
      (hout.comp hsw).stronglyMeasurable
    have h3 : Measurable fun w : ℝ × TileField (P * 1) => ∫ ℓ, out (ℓ.2, w.1) ℓ.1 w.2 ∂π :=
      h2.integral_prod_right.measurable
    exact h3.ennreal_ofReal
  · refine (integral_mono (hint y x) (integrable_const s.Λ) fun ℓ => (hob _ _ _).2).trans ?_
    simp
  · refine congrArg ENNReal.ofReal (integral_congr_ae (Filter.Eventually.of_forall fun ℓ => ?_))
    exact hoc _ _ x x' hx
  · have h1 := fine_joint h hs hgm hout hO hy
    have h2 := congrArg (Measure.map Prod.snd) h1
    have h0 : Measurable fun w : ((Option J → Υ) × (J → ℝ)) × TileField (P * 1) =>
        ENNReal.ofReal (out (w.1.2, y) w.1.1 w.2) := (hout.comp (hswap y)).ennreal_ofReal
    rw [fine_snd_density _ h0, Measure.map_map measurable_snd ?_] at h2
    · have h3 : Measurable fun w : ((Option J → Υ) × (J → ℝ)) × TileField (P * 1) =>
          fine_map site m (fine_ys (fun _ => 0) y) (w.1.1, w.2) :=
        hcen.comp measurable_prodMk_right
      rw [hpr]
      refine (Measure.map_map h3 hpinM).trans ?_
      refine Eq.trans ?_ (h2.symm.trans ?_)
      · congr 1
        funext w
        change fine_map site m (fine_ys (fun _ => 0) y) (w.1.1, fine_map site m
          (fine_ys (fun j => amp * w.2 j) 0) w.1) = _
        rw [fine_map_map h.zero hs (fine_ys_or _ y), fine_ys_add]
        rfl
      · refine congrArg _ (funext fun x => ?_)
        exact (ofReal_integral_eq_lintegral_ofReal (hint y x)
          (Filter.Eventually.of_forall fun ℓ => (hob _ _ _).1)).symm
    · refine ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (hmap.comp
        (Measurable.prodMk (fine_ys_meas ?_ measurable_const) measurable_fst))
      refine measurable_pi_iff.2 fun j => Measurable.const_mul ?_ amp
      exact (measurable_pi_apply j).comp measurable_snd
  · obtain ⟨h1, h2⟩ := fine_cen_moves h hs hsc hr hc y (ℓ.1, x)
    refine ⟨h1, le_trans (le_of_eq ?_) (h2.trans (mul_le_mul_of_nonneg_right hKΘ (abs_nonneg _)))⟩
    rw [vlen]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  · have hm1 : Measurable fun w : ((Option J → Υ) × (J → ℝ)) × TileField (P * 1) =>
        fine_loc site none (w.1.1, w.2) := (fine_loc_meas site none).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    set B : Set (((Option J → Υ) × (J → ℝ)) × TileField (P * 1)) :=
      {w | fine_loc site none (w.1.1, w.2) ∉ Dom ∩ Sk} with hBd
    have hB : MeasurableSet B := hm1 hSm.compl
    refine (measure_mono (μ := t.present) (t := B) ?_).trans ?_
    · intro w hw hc'
      refine hw ?_
      refine (exteriorOK_chart hr hc t w.1 w.2).2 fun y hy => ?_
      have hy' : |-y| ≤ ε := by rw [abs_neg]; exact hy.trans hRε
      have h1 := hext _ hc' (-y) hy'
      have e1 : t.chg w.1 y w.2 ∘ chartSite P 1 s = m (-y) (fine_loc site none (w.1.1, w.2)) := by
        rw [← hsc]
        exact funext fun p => fine_map_at hs _ _ none p
      have e2 : (fine_loc site none (w.1.1, w.2)).1 = w.2 ∘ chartSite P 1 s := by rw [← hsc]; rfl
      rw [e2, neg_smul, ← sub_eq_add_neg] at h1
      dsimp only
      rw [e1]
      exact h1
    · refine (hprA B hB).trans_le ?_
      have e : (fun w : ((Option J → Υ) × TileField (P * 1)) × (J → ℝ) =>
          ((w.1.1, w.2), fine_map site m (fine_ys (fun j => amp * w.2 j) 0) w.1)) ⁻¹' B =
          {w | fine_loc site none w ∉ Dom ∩ Sk} ×ˢ Set.univ := by
        ext w
        simp only [hBd, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
        rw [fine_loc_same h.zero hs (by simp [fine_ys])]
      refine (congrArg _ e).trans_le ?_
      refine (Measure.prod_prod (μ := ((Measure.pi fun _ : Option J => μ).prod
        (tileGauss (P * 1))).withDensity g) (ν := cubeLaw J) _ _).trans_le ?_
      rw [measure_univ, mul_one]
      exact hSk
  · rw [hΛ', ENNReal.ofReal_one]
    exact ⟨le_rfl, le_rfl⟩
  · have e : ∫⁻ _, (1 : ENNReal) ∂tileGauss (P * 1) = 1 := by simp
    exact ⟨e, e⟩

end Law

/-! ### The pins seen from outside the chart squares -/

section Block

variable {Q n : ℕ} {J : Type} [Fintype J]

private theorem fine_vlen_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vlen v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := (EuclideanSpace.norm_eq _).symm

private theorem fine_opLe_add {ι κ : Type*} [Fintype ι] [Fintype κ] {A B : Matrix ι κ ℝ} {a b : ℝ}
    (hA : OpLe A a) (hB : OpLe B b) : OpLe (A + B) (a + b) := by
  intro v
  have h : vlen ((A + B).mulVec v) ≤ vlen (A.mulVec v) + vlen (B.mulVec v) := by
    rw [Matrix.add_mulVec, fine_vlen_norm, fine_vlen_norm, fine_vlen_norm, WithLp.toLp_add]
    exact norm_add_le _ _
  linarith [hA v, hB v]

private theorem fine_opLe_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {A : J → Matrix ι κ ℝ} {a : ℝ}
    (hA : ∀ j, OpLe (A j) a) : OpLe (∑ j, A j) (Fintype.card J * a) := by
  classical
  have h : ∀ F : Finset J, OpLe (∑ j ∈ F, A j) (F.card * a) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro v; simp [vlen]
    | insert j F hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      have := fine_opLe_add (hA j) ih
      convert this using 1
      push_cast
      ring
  exact h Finset.univ

private theorem fine_opLe_neg {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {a : ℝ}
    (hA : OpLe A a) : OpLe (-A) a := by
  intro v
  rw [Matrix.neg_mulVec, fine_vlen_norm, WithLp.toLp_neg, norm_neg, ← fine_vlen_norm]
  exact hA v

open Classical in
/-- The matrix that sends a boundary index `e` to the site `ν e`. -/
def fine_exit {Z : Set (Fin Q × Fin Q)} (ν : Bd n → Fin Q × Fin Q) : Matrix (Bd n) Z ℝ :=
  Matrix.of fun e z => if z.val = ν e then 1 else 0

private theorem fine_exit_le {Z : Set (Fin Q × Fin Q)} [Fintype Z] {ν : Bd n → Fin Q × Fin Q}
    (hν : Function.Injective ν) : OpLe (fine_exit (Z := Z) ν) 1 ∧
      OpLe (fine_exit (Z := Z) ν).transpose 1 := by
  classical
  have h1 : OpLe (fine_exit (Z := Z) ν) 1 := by
    intro v
    rw [one_mul]
    refine Real.sqrt_le_sqrt ?_
    have e : ∀ e, ((fine_exit (Z := Z) ν).mulVec v) e =
        if h : ν e ∈ Z then v ⟨ν e, h⟩ else 0 := by
      intro e
      rw [Matrix.mulVec, dotProduct]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨ν e, h⟩]
        · simp [fine_exit]
        · intro z _ hz
          have : z.val ≠ ν e := fun h' => hz (Subtype.ext h')
          simp [fine_exit, this]
        · exact fun h' => absurd (Finset.mem_univ _) h'
      · refine Finset.sum_eq_zero fun z _ => ?_
        have : z.val ≠ ν e := fun h' => h (h' ▸ z.property)
        simp [fine_exit, this]
    let F : Fin Q × Fin Q → ℝ := fun i => if h : i ∈ Z then ‖v ⟨i, h⟩‖ ^ 2 else 0
    have hF : ∀ i, 0 ≤ F i := fun i => by
      simp only [F]; split_ifs <;> positivity
    calc ∑ e, ‖((fine_exit (Z := Z) ν).mulVec v) e‖ ^ 2 = ∑ e, F (ν e) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [e]
          simp only [F]
          split_ifs <;> simp
      _ = ∑ i ∈ Finset.univ.image ν, F i := (Finset.sum_image fun a _ b _ h => hν h).symm
      _ ≤ ∑ i, F i := Finset.sum_le_univ_sum_of_nonneg hF
      _ = ∑ z : Z, ‖v z‖ ^ 2 := by
        have h2 : ∑ i, F i = ∑ i ∈ Finset.univ.filter (· ∈ Z), F i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [F]
          split_ifs <;> rfl
        rw [h2]
        have h3 := Finset.sum_subtype (F := ‹Fintype Z›) (p := (· ∈ Z))
          (Finset.univ.filter (· ∈ Z)) (by simp) F
        rw [h3]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp [F]
  refine ⟨h1, fun w => ?_⟩
  rw [one_mul]
  set v := (fine_exit (Z := Z) ν).transpose.mulVec w with hv
  have h2 : vlen v ^ 2 ≤ vlen v * vlen w := by
    have e1 : vlen v ^ 2 = ∑ z, v z * v z := by
      rw [vlen, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun z _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    have e2 : ∑ z, v z * v z = ∑ e, ((fine_exit (Z := Z) ν).mulVec v) e * w e := by
      change v ⬝ᵥ v = (fine_exit (Z := Z) ν).mulVec v ⬝ᵥ w
      conv_lhs => rw [hv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [e1, e2]
    refine (Finset.sum_le_sum fun e _ => le_abs_self _).trans ?_
    simp only [abs_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have h3 := h1 v
    rw [one_mul] at h3
    exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have h0 : 0 ≤ vlen v := Real.sqrt_nonneg _
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact Real.sqrt_nonneg _
  · rw [sq] at h2
    exact le_of_mul_le_mul_left h2 h

private theorem fine_opLe_sandwich {Z : Set (Fin Q × Fin Q)} [Fintype Z] {ν : Bd n → Fin Q × Fin Q}
    (hν : Function.Injective ν) {D : Matrix (Bd n) (Bd n) ℝ} {a : ℝ} (ha : 0 ≤ a) (hD : OpLe D a) :
    OpLe ((fine_exit (Z := Z) ν).transpose * D * fine_exit (Z := Z) ν) a := by
  intro v
  obtain ⟨h1, h2⟩ := fine_exit_le (Z := Z) hν
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine (h2 _).trans ?_
  rw [one_mul]
  refine (hD _).trans (mul_le_mul_of_nonneg_left ?_ ha)
  have := h1 v
  rwa [one_mul] at this

private theorem fine_hop_symm (i i' : Fin Q × Fin Q) : tileHop Q i i' = tileHop Q i' i := by
  simp only [tileHop, Matrix.of_apply]
  rw [abs_sub_comm (i.1 : ℤ), abs_sub_comm (i.2 : ℤ)]

private theorem fine_dist_one (u v : ℤ) :
    |u| + |v| = 1 ↔ (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
      (u = 0 ∧ v = -1) := by
  rcases abs_cases u with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rcases abs_cases v with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
    rw [hu, hv] <;> omega

/-- The hopping from a square inside the tile to the outside of the square is the boundary coupling
`B_∂` followed by the map of the boundary indices to their exterior neighbours. -/
private theorem fine_coupling {c₁ c₂ : ℕ} (h1 : 1 ≤ c₁ ∧ c₁ + n + 1 ≤ Q)
    (h2 : 1 ≤ c₂ ∧ c₂ + n + 1 ≤ Q) {sq : Sq n → Fin Q × Fin Q}
    (hsq : ∀ p, (sq p).1.val = c₁ + p.1.val ∧ (sq p).2.val = c₂ + p.2.val) :
    ∃ ν : Bd n → Fin Q × Fin Q, Function.Injective ν ∧ ∀ (Z : Set (Fin Q × Fin Q)),
      (∀ z ∈ Z, z ∉ Set.range sq) → ∀ (p : Sq n) (z : Z),
        tileHop Q (sq p) z.val = (bdry ℝ n * fine_exit (Z := Z) ν) p z := by
  classical
  have hm₁ : ∀ p : Fin n, c₁ + p.val < Q := fun p => by have := p.isLt; omega
  have hm₂ : ∀ p : Fin n, c₂ + p.val < Q := fun p => by have := p.isLt; omega
  let ν : Bd n → Fin Q × Fin Q := fun e =>
    if e.1 = 0 then (⟨c₁ - 1, by omega⟩, ⟨_, hm₂ e.2⟩)
    else if e.1 = 1 then (⟨c₁ + n, by omega⟩, ⟨_, hm₂ e.2⟩)
    else if e.1 = 2 then (⟨_, hm₁ e.2⟩, ⟨c₂ - 1, by omega⟩)
    else (⟨_, hm₁ e.2⟩, ⟨c₂ + n, by omega⟩)
  have hν : ∀ e : Bd n,
      (e.1 = 0 ∧ (ν e).1.val + 1 = c₁ ∧ (ν e).2.val = c₂ + e.2.val) ∨
      (e.1 = 1 ∧ (ν e).1.val = c₁ + n ∧ (ν e).2.val = c₂ + e.2.val) ∨
      (e.1 = 2 ∧ (ν e).1.val = c₁ + e.2.val ∧ (ν e).2.val + 1 = c₂) ∨
      (e.1 = 3 ∧ (ν e).1.val = c₁ + e.2.val ∧ (ν e).2.val = c₂ + n) := by
    rintro ⟨k, p⟩
    fin_cases k
    · refine Or.inl ⟨rfl, ?_, rfl⟩
      change c₁ - 1 + 1 = c₁
      omega
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
      change c₂ - 1 + 1 = c₂
      omega
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have hinj : Function.Injective ν := by
    rintro ⟨k, p⟩ ⟨k', p'⟩ h
    have hp := p.isLt
    have hp' := p'.isLt
    have e1 : (ν (k, p)).1.val = (ν (k', p')).1.val := by rw [h]
    have e2 : (ν (k, p)).2.val = (ν (k', p')).2.val := by rw [h]
    have key : k.val = k'.val ∧ p.val = p'.val := by
      rcases hν (k, p) with ⟨e, a, c⟩ | ⟨e, a, c⟩ | ⟨e, a, c⟩ | ⟨e, a, c⟩ <;>
        rcases hν (k', p') with ⟨e', a', c'⟩ | ⟨e', a', c'⟩ | ⟨e', a', c'⟩ | ⟨e', a', c'⟩ <;>
        dsimp only at e e' a c a' c' <;> subst e <;> subst e' <;> omega
    exact Prod.ext (Fin.ext key.1) (Fin.ext key.2)
  refine ⟨ν, hinj, fun Z hZ p z => ?_⟩
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hsp := hsq p
  have hbd : ∀ e : Bd n, tileHop Q (sq p) (ν e) = bdry ℝ n p e := by
    intro e
    have he := e.2.isLt
    simp only [tileHop, bdry, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rw [fine_dist_one]
    simp only [Fin.ext_iff (a := p.2), Fin.ext_iff (a := p.1)]
    rcases hν e with ⟨k, a, c⟩ | ⟨k, a, c⟩ | ⟨k, a, c⟩ | ⟨k, a, c⟩ <;> rw [k] <;>
      simp only [Fin.reduceEq, true_and, false_and, or_false, false_or] <;> omega
  rw [Matrix.mul_apply]
  by_cases hz : ∃ e, z.val = ν e
  · obtain ⟨e, he⟩ := hz
    rw [Finset.sum_eq_single e, fine_exit, Matrix.of_apply, ite_eq_left he, mul_one, he, hbd]
    · intro e' _ hne
      have : z.val ≠ ν e' := fun h => hne (hinj (h.symm.trans he))
      rw [fine_exit, Matrix.of_apply, ite_eq_right this, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun e _ => by
      rw [fine_exit, Matrix.of_apply, ite_eq_right (fun h => hz ⟨e, h⟩), mul_zero]]
    simp only [tileHop, Matrix.of_apply]
    refine ite_eq_right fun hd => hz ?_
    have hzout : ¬ ((c₁ ≤ z.val.1.val ∧ z.val.1.val < c₁ + n) ∧
        (c₂ ≤ z.val.2.val ∧ z.val.2.val < c₂ + n)) := by
      rintro ⟨⟨a1, a2⟩, a3, a4⟩
      refine hZ z.val z.property ⟨(⟨z.val.1.val - c₁, by omega⟩, ⟨z.val.2.val - c₂, by omega⟩), ?_⟩
      have h3 := hsq (⟨z.val.1.val - c₁, by omega⟩, ⟨z.val.2.val - c₂, by omega⟩)
      dsimp only at h3
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [fine_dist_one] at hd
    have found : ∀ e : Bd n, z.val.1.val = (ν e).1.val →
        z.val.2.val = (ν e).2.val → ∃ e, z.val = ν e := fun e a c =>
      ⟨e, Prod.ext (Fin.ext a) (Fin.ext c)⟩
    rcases hd with hd | hd | hd | hd
    · have he := hν (0, p.2)
      simp only [Fin.reduceEq, true_and, false_and, or_false] at he
      exact found (0, p.2) (by omega) (by omega)
    · have he := hν (1, p.2)
      simp only [Fin.reduceEq, true_and, false_and, or_false, false_or] at he
      exact found (1, p.2) (by omega) (by omega)
    · have he := hν (2, p.1)
      simp only [Fin.reduceEq, true_and, false_and, or_false, false_or] at he
      exact found (2, p.1) (by omega) (by omega)
    · have he := hν (3, p.1)
      simp only [Fin.reduceEq, true_and, false_and, false_or] at he
      exact found (3, p.1) (by omega) (by omega)

end Block

section Region

variable {Q n : ℕ} {J : Type} [Fintype J]

open Classical in
/-- The Schur term of a union of squares that are not adjacent is the sum of the Schur terms of the
squares. The matrix `N` is the hopping off the diagonal and `-A j` on the square `j`. -/
private theorem fine_region {sq : J → Sq n → Fin Q × Fin Q}
    (hs : Function.Injective fun p : J × Sq n => sq p.1 p.2)
    (hadj : ∀ j j', j ≠ j' → ∀ p p', tileHop Q (sq j p) (sq j' p') = 0)
    {N : Matrix (Fin Q × Fin Q) (Fin Q × Fin Q) ℝ} (hN : ∀ i i', i ≠ i' → N i i' = tileHop Q i i')
    {A : J → Matrix (Sq n) (Sq n) ℝ} (hA : ∀ j p p', N (sq j p) (sq j p') = -(A j p p'))
    (hdet : ∀ j, IsUnit (A j).det)
    {R : Set (Fin Q × Fin Q)} (hR : R = ⋃ j, Set.range (sq j)) {E : J → Matrix (Bd n) ↥Rᶜ ℝ}
    (hE : ∀ j p z, tileHop Q (sq j p) z.val = (bdry ℝ n * E j) p z) :
    IsUnit (blockOf N R).det ∧ blockSchur N R =
        -∑ j, (E j).transpose * schurS (bdry ℝ n) (A j) * E j := by
  have hmem : ∀ j p, sq j p ∈ R := fun j p => hR ▸ Set.mem_iUnion.2 ⟨j, p, rfl⟩
  have hcov : ∀ i : R, ∃ j p, i = ⟨sq j p, hmem j p⟩ := by
    rintro ⟨i, hi⟩
    obtain ⟨j, p, rfl⟩ := Set.mem_iUnion.1 (hR ▸ hi)
    exact ⟨j, p, rfl⟩
  let I : J → Matrix R (Sq n) ℝ := fun j => Matrix.of fun i p => if i.val = sq j p then 1 else 0
  have hI : ∀ j p j' p', I j' ⟨sq j p, hmem j p⟩ p' = if j = j' ∧ p = p' then 1 else 0 := by
    intro j p j' p'
    simp only [I, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rw [show (sq j p = sq j' p') ↔ ((j, p) = (j', p')) from hs.eq_iff (a := (j, p)) (b := (j', p')),
      Prod.mk.injEq]
  have hNI : ∀ j (i : R) p, (∑ k : R, N i.val k.val * I j k p) = N i.val (sq j p) := by
    intro j i p
    rw [Finset.sum_eq_single ⟨sq j p, hmem j p⟩]
    · simp [I]
    · intro k _ hk
      have : k.val ≠ sq j p := fun h => hk (Subtype.ext h)
      simp [I, this]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h1 : ∀ j, blockOf N R * I j = I j * (-(A j)) := by
    intro j
    ext i p
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (hNI j i p).trans ?_
    obtain ⟨j', p', rfl⟩ := hcov i
    simp only [hI, Matrix.neg_apply]
    by_cases hj : j' = j
    · subst hj
      rw [hA, Finset.sum_eq_single p']
      · simp
      · intro q _ hq
        simp [Ne.symm hq]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [hN _ _ (fun h => hj (congrArg Prod.fst (hs (a₁ := (j', p')) (a₂ := (j, p)) h))),
        hadj j' j hj, Finset.sum_eq_zero]
      intro q _
      simp [hj]
  have h2 : ∑ j, I j * (I j).transpose = 1 := by
    ext i i'
    obtain ⟨j, p, rfl⟩ := hcov i
    obtain ⟨j', p', rfl⟩ := hcov i'
    rw [Matrix.sum_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single p]
      · simp only [Matrix.transpose_apply, hI, Matrix.one_apply, Subtype.mk.injEq]
        have e : (sq j p = sq j' p') ↔ (j' = j ∧ p' = p) := by
          rw [eq_comm, show (sq j' p' = sq j p) ↔ ((j', p') = (j, p)) from
            hs.eq_iff (a := (j', p')) (b := (j, p)), Prod.mk.injEq]
        simp [e]
      · intro q _ hq
        simp [hI, Ne.symm hq]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro k _ hk
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [hI, Ne.symm hk]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h3 : blockOf N R * ∑ j, I j * (-(A j)⁻¹) * (I j).transpose = 1 := by
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc (I j), neg_mul_neg,
      Matrix.mul_nonsing_inv _ (hdet j), Matrix.mul_one]
  have h4 : ∀ j, (I j).transpose * N.submatrix (Subtype.val : R → _) (Subtype.val : ↥Rᶜ → _) =
      bdry ℝ n * E j := by
    intro j
    ext p z
    rw [← hE, Matrix.mul_apply, Finset.sum_eq_single ⟨sq j p, hmem j p⟩]
    · have hne : sq j p ≠ z.val := fun h => z.property (h ▸ hmem j p)
      simp only [Matrix.transpose_apply, hI, Matrix.submatrix_apply, and_self, ite_true, one_mul]
      exact hN _ _ hne
    · intro k _ hk
      have : k.val ≠ sq j p := fun h => hk (Subtype.ext h)
      simp [I, this]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h5 : ∀ j, N.submatrix (Subtype.val : ↥Rᶜ → _) (Subtype.val : R → _) * I j =
      (bdry ℝ n * E j).transpose := by
    intro j
    rw [← h4, Matrix.transpose_mul, Matrix.transpose_transpose]
    congr 1
    ext z i
    have hne : z.val ≠ i.val := fun h => z.property (h ▸ i.property)
    rw [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.submatrix_apply, hN _ _ hne,
      hN _ _ hne.symm, fine_hop_symm]
  refine ⟨Matrix.isUnit_det_of_right_inverse h3, ?_⟩
  have h6 : ∀ i : DecidableEq R, @Inv.inv _ (@Matrix.inv R ℝ _ i _) (blockOf N R) =
      ∑ j, I j * (-(A j)⁻¹) * (I j).transpose := by
    intro i
    refine Matrix.inv_eq_right_inv ?_
    convert h3
  rw [blockSchur, h6, Matrix.mul_sum, Matrix.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h7 : N.submatrix (Subtype.val : ↥Rᶜ → _) (Subtype.val : R → _) *
      (I j * (-(A j)⁻¹) * (I j).transpose) *
        N.submatrix (Subtype.val : R → _) (Subtype.val : ↥Rᶜ → _) =
      (N.submatrix (Subtype.val : ↥Rᶜ → _) (Subtype.val : R → _) * I j) * (-(A j)⁻¹) *
        ((I j).transpose * N.submatrix (Subtype.val : R → _) (Subtype.val : ↥Rᶜ → _)) := by
    simp only [Matrix.mul_assoc]
  rw [h7, h4, h5, schurS, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]

/-- The block of `H - E` on a square inside the tile is minus the pencil of the chart. -/
private theorem fine_block_pencil {M E : ℝ} {c₁ c₂ : ℕ} {sq : Sq n → Fin Q × Fin Q}
    (hsq : ∀ p, (sq p).1.val = c₁ + p.1.val ∧ (sq p).2.val = c₂ + p.2.val) (x : TileField Q)
    (p p' : Sq n) : siteMat M E x (sq p) (sq p') = -(chartPencil M (4 - E) n (x ∘ sq) p p') := by
  have hinj : sq p = sq p' ↔ p = p' := by
    constructor
    · intro h
      have h1 := hsq p
      have h2 := hsq p'
      rw [h] at h1
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · rintro rfl; rfl
  simp only [siteMat, chartPencil, dirKin, tileHop, Matrix.of_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, hinj,
    RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul, Function.comp_apply]
  have h1 := hsq p
  have h2 := hsq p'
  by_cases h : p = p'
  · subst h
    simp
    ring
  · have e1 : ((sq p).1.val : ℤ) - (sq p').1.val = (p.1.val : ℤ) - p'.1.val := by omega
    have e2 : ((sq p).2.val : ℤ) - (sq p').2.val = (p.2.val : ℤ) - p'.2.val := by omega
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, e1, e2]
    split_ifs <;> simp

end Region

/-! ### The squares of the charts in the tile -/

section Sites

variable {N r n c P : ℕ} [NeZero N] [NeZero P]

/-- The site at the position `p` of the square with central position `(c, c)` about `z`. -/
def fine_sq (c : ℕ) (z : Site N) (p : Sq n) : Site N :=
  (z.1 + (((p.1.val : ℤ) - c : ℤ) : ZMod N), z.2 + (((p.2.val : ℤ) - c : ℤ) : ZMod N))

/-- The squares about the sites `ctr a` of the core, as sites of the tile. -/
def fine_site {T : Type} (P : ℕ) [NeZero P] (c : ℕ) (ctr : T → Site N) (a : T) (p : Sq n) :
    Fin (P * 1) × Fin (P * 1) := coreSite P (fine_sq c (ctr a) p)

omit [NeZero N] in
private theorem fine_abs_le (hN : N = 2 * r + 1) (x : ZMod N) :
    |x.valMinAbs| ≤ cyclicDist x 0 ∧ |x.valMinAbs| ≤ r := by
  subst hN
  have hx := fine_val x
  have h0 : |x.valMinAbs| ≤ r := abs_le.2 hx
  refine ⟨?_, h0⟩
  have h := fine_cyc x 0 (t := x.valMinAbs.natAbs)
    (by rw [ZMod.valMinAbs_zero, sub_zero, Int.abs_eq_natAbs])
    (by rw [ZMod.valMinAbs_zero, sub_zero, ← Int.abs_eq_natAbs]; omega)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

omit [NeZero N] in
private theorem fine_far_le (hN : N = 2 * r + 1) (x y : ZMod N) :
    (cyclicDist x y : ℤ) ≤ |x.valMinAbs - y.valMinAbs| := by
  subst hN
  have hx := fine_val x
  have hy := fine_val y
  have e : ∀ a b : ZMod (2 * r + 1), a - b = ((a.valMinAbs - b.valMinAbs : ℤ) :
      ZMod (2 * r + 1)) := fun a b => by rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  have key : ∀ a b : ZMod (2 * r + 1), b.valMinAbs ≤ a.valMinAbs →
      ((a - b).val : ℤ) = a.valMinAbs - b.valMinAbs := by
    intro a b hab
    have ha := fine_val a
    have hb := fine_val b
    rw [e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
  unfold cyclicDist
  rcases le_total y.valMinAbs x.valMinAbs with h | h
  · have h1 := key x y h
    have h2 := min_le_left (x - y).val (y - x).val
    rw [abs_of_nonneg (by omega)]
    omega
  · have h1 := key y x h
    have h2 := min_le_right (x - y).val (y - x).val
    rw [abs_of_nonpos (by omega)]
    omega

omit [NeZero N] in
private theorem fine_sq_cen (hN : N = 2 * r + 1) (hn : n = 2 * c + 1) {z : Site N}
    (hz : torusDist z 0 + c ≤ r) (p : Sq n) :
    (cen (fine_sq c z p)).1 = (cen z).1 + p.1.val - c ∧
      (cen (fine_sq c z p)).2 = (cen z).2 + p.2.val - c := by
  have h1 := (fine_abs_le hN z.1).1
  have h2 := (fine_abs_le hN z.2).1
  have h3 : cyclicDist z.1 0 ≤ torusDist z 0 := le_max_left _ _
  have h4 : cyclicDist z.2 0 ≤ torusDist z 0 := le_max_right _ _
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  subst hN
  have key : ∀ (x : ZMod (2 * r + 1)) (k : ℕ), |x.valMinAbs| + c ≤ r → k ≤ 2 * c →
      (x + (((k : ℤ) - c : ℤ) : ZMod (2 * r + 1))).valMinAbs = x.valMinAbs + k - c := by
    intro x k hx hk
    have h5 := abs_le.1 (show |x.valMinAbs| ≤ (r : ℤ) - c by omega)
    have e : x + (((k : ℤ) - c : ℤ) : ZMod (2 * r + 1)) =
        ((x.valMinAbs + k - c : ℤ) : ZMod (2 * r + 1)) := by
      conv_lhs => rw [← ZMod.coe_valMinAbs x]
      push_cast
      ring
    rw [e]
    exact fine_val_cast (by omega) (by omega)
  exact ⟨key z.1 _ (by omega) (by omega), key z.2 _ (by omega) (by omega)⟩

private theorem fine_core_val (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1) (z : Site N) :
    ((coreSite P z).1.val : ℤ) = (P / 2 * 1 : ℕ) + (cen z).1 ∧
      ((coreSite P z).2.val : ℤ) = (P / 2 * 1 : ℕ) + (cen z).2 := by
  have h1 := abs_le.1 (fine_abs_le hN z.1).2
  have h2 := abs_le.1 (fine_abs_le hN z.2).2
  have key : ∀ x : ℤ, -(r : ℤ) ≤ x → x ≤ r →
      ((Fin.ofNat (P * 1) (((P / 2 * 1 : ℕ) : ℤ) + x).toNat).val : ℤ) = (P / 2 * 1 : ℕ) + x := by
    intro x hx hx'
    have e : (Fin.ofNat (P * 1) (((P / 2 * 1 : ℕ) : ℤ) + x).toNat).val =
        (((P / 2 * 1 : ℕ) : ℤ) + x).toNat := Nat.mod_eq_of_lt (by omega)
    rw [e]
    omega
  exact ⟨key _ h1.1 h1.2, key _ h2.1 h2.2⟩

private theorem fine_mem_square (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1)
    (x : Fin (P * 1) × Fin (P * 1)) (m : ℕ) :
    x ∈ tileSquare P 1 m ↔ |(x.1.val : ℤ) - (P / 2 * 1 : ℕ)| ≤ m ∧
      |(x.2.val : ℤ) - (P / 2 * 1 : ℕ)| ≤ m := by
  have h : P / 2 * 1 < P * 1 := by omega
  have e : (tileCtr P 1).1.val = P / 2 * 1 ∧ (tileCtr P 1).2.val = P / 2 * 1 :=
    ⟨Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h⟩
  simp only [tileSquare, Set.mem_ofPred_eq]
  rw [e.1, e.2]

/-- The core square is the set of the sites at distance at most `r` from the centre. -/
private theorem fine_core (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1) :
    Function.Injective (coreSite P : Site N → _) ∧
      (∀ z : Site N, coreSite P z ∈ tileSquare P 1 r) ∧ coreSite P (0 : Site N) = tileCtr P 1 := by
  refine ⟨fun z z' h => ?_, fun z => ?_, ?_⟩
  · have h1 := fine_core_val hN hr z
    have h2 := fine_core_val hN hr z'
    rw [h] at h1
    refine Prod.ext (ZMod.injective_valMinAbs ?_) (ZMod.injective_valMinAbs ?_)
    · change (cen z).1 = (cen z').1
      omega
    · change (cen z).2 = (cen z').2
      omega
  · have h1 := fine_core_val hN hr z
    rw [fine_mem_square hr, h1.1, h1.2, add_sub_cancel_left, add_sub_cancel_left]
    exact ⟨(fine_abs_le hN z.1).2, (fine_abs_le hN z.2).2⟩
  · have h1 := fine_core_val hN hr (0 : Site N)
    have h : P / 2 * 1 < P * 1 := by omega
    have e : (tileCtr P 1).1.val = P / 2 * 1 ∧ (tileCtr P 1).2.val = P / 2 * 1 :=
      ⟨Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h⟩
    have e0 : (cen (0 : Site N)).1 = 0 ∧ (cen (0 : Site N)).2 = 0 :=
      ⟨ZMod.valMinAbs_zero _, ZMod.valMinAbs_zero _⟩
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

variable {T : Type} {ctr : T → Site N}

private theorem fine_site_val (hN : N = 2 * r + 1) (hn : n = 2 * c + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1)
    (hc : ∀ a, torusDist (ctr a) 0 + c ≤ r) (a : T) (p : Sq n) :
    ((fine_site P c ctr a p).1.val : ℤ) = (P / 2 * 1 : ℕ) + (cen (ctr a)).1 + p.1.val - c ∧
      ((fine_site P c ctr a p).2.val : ℤ) = (P / 2 * 1 : ℕ) + (cen (ctr a)).2 + p.2.val - c := by
  have h1 := fine_core_val hN hr (fine_sq c (ctr a) p)
  have h2 := fine_sq_cen hN hn (hc a) p
  unfold fine_site
  omega

private theorem fine_site_spec (hN : N = 2 * r + 1) (hn : n = 2 * c + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1)
    (hc : ∀ a, torusDist (ctr a) 0 + c ≤ r)
    (hsep : ∀ a b, a ≠ b → 2 * c + 1 < torusDist (ctr a) (ctr b)) :
    (Function.Injective fun p : T × Sq n => fine_site P c ctr p.1 p.2) ∧
      (∀ a (p : Sq n), fine_site P c ctr a p ∈ tileSquare P 1 r) ∧
      (∀ a b, a ≠ b → ∀ p q : Sq n,
        tileHop (P * 1) (fine_site P c ctr a p) (fine_site P c ctr b q) = 0) ∧
      (∀ a, ∃ c₁ c₂ : ℕ, (1 ≤ c₁ ∧ c₁ + n + 1 ≤ P * 1) ∧ (1 ≤ c₂ ∧ c₂ + n + 1 ≤ P * 1) ∧
        ∀ p : Sq n, (fine_site P c ctr a p).1.val = c₁ + p.1.val ∧
          (fine_site P c ctr a p).2.val = c₂ + p.2.val) ∧
      ∀ a (p : Sq n), p.1.val = c → p.2.val = c → fine_site P c ctr a p = coreSite P (ctr a) := by
  have hv := fine_site_val (P := P) (c := c) (ctr := ctr) hN hn hr hc
  have hfar : ∀ a b, a ≠ b → (2 * c + 1 : ℤ) < |(cen (ctr a)).1 - (cen (ctr b)).1| ∨
      (2 * c + 1 : ℤ) < |(cen (ctr a)).2 - (cen (ctr b)).2| := by
    intro a b hab
    have h1 := hsep a b hab
    have h2 := fine_far_le hN (ctr a).1 (ctr b).1
    have h3 := fine_far_le hN (ctr a).2 (ctr b).2
    rcases lt_max_iff.1 h1 with h | h
    · refine Or.inl (lt_of_lt_of_le ?_ h2)
      exact_mod_cast h
    · refine Or.inr (lt_of_lt_of_le ?_ h3)
      exact_mod_cast h
  refine ⟨?_, fun a p => (fine_core hN hr).2.1 _, fun a b hab p q => ?_, fun a => ?_,
    fun a p h1 h2 => ?_⟩
  · rintro ⟨a, p⟩ ⟨b, q⟩ h
    dsimp only at h
    have h1 := hv a p
    have h2 := hv b q
    rw [h] at h1
    have p1 := p.1.isLt
    have p2 := p.2.isLt
    have q1 := q.1.isLt
    have q2 := q.2.isLt
    by_cases hab : a = b
    · subst hab
      have e : p = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rw [e]
    · exfalso
      rcases hfar a b hab with h3 | h3 <;> rw [lt_abs] at h3 <;> omega
  · have h1 := hv a p
    have h2 := hv b q
    have p1 := p.1.isLt
    have p2 := p.2.isLt
    have q1 := q.1.isLt
    have q2 := q.2.isLt
    simp only [tileHop, Matrix.of_apply]
    refine ite_eq_right fun hd => ?_
    rw [fine_dist_one, h1.1, h1.2, h2.1, h2.2] at hd
    rcases hfar a b hab with h3 | h3 <;> rw [lt_abs] at h3 <;> omega
  · have h1 := (fine_abs_le hN (ctr a).1).1
    have h2 := (fine_abs_le hN (ctr a).2).1
    have h3 : cyclicDist (ctr a).1 0 ≤ torusDist (ctr a) 0 := le_max_left _ _
    have h4 : cyclicDist (ctr a).2 0 ≤ torusDist (ctr a) 0 := le_max_right _ _
    have h5 := hc a
    have h6 := abs_le.1 (show |(cen (ctr a)).1| ≤ (r : ℤ) - c by
      change |(ctr a).1.valMinAbs| ≤ _; omega)
    have h7 := abs_le.1 (show |(cen (ctr a)).2| ≤ (r : ℤ) - c by
      change |(ctr a).2.valMinAbs| ≤ _; omega)
    refine ⟨((P / 2 * 1 : ℕ) + (cen (ctr a)).1 - c).toNat,
      ((P / 2 * 1 : ℕ) + (cen (ctr a)).2 - c).toNat, by omega, by omega, fun p => ?_⟩
    have h8 := hv a p
    omega
  · have h3 := hv a p
    have h4 := fine_core_val hN hr (ctr a)
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

end Sites

/-! ### The system of all charts together -/

section System

open Exposure

attribute [local instance] fine_std fine_tileGauss_prob

variable {T Υ : Type} [Fintype T] [MeasurableSpace Υ] {μ : Measure Υ} [IsProbabilityMeasure μ]
  {u C C₁ D a₀ Cp M d : ℝ} {n P : ℕ} {o : Sq n} {Dom Ret Sk : Set ((Sq n → ℝ) × Υ)}
  {b : (Sq n → ℝ) × Υ → Sq n → ℝ} {Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ}
  {τ J : ℝ → (Sq n → ℝ) × Υ → ℝ} {DomC : Υ → Set (Sq n → ℂ)}
  {bC : Υ → (Sq n → ℂ) → Sq n → ℂ} {Ψ : ℝ → Υ → (Sq n → ℂ) → Sq n → ℂ}
  {Λ : ℝ → Υ → (Sq n → ℂ) → ℂ} {site : T → Sq n → Fin P × Fin P}

/-- A union over the charts of small sets of fresh directions. -/
private theorem fine_union {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {γ : Measure α}
    {γ' : Measure β} {f : T → α → β} (hf : ∀ a, MeasurePreserving (f a) γ γ') {B : T → Set β}
    {t : ℝ} (hB : ∀ a, γ' (B a) ≤ ENNReal.ofReal t) {A : Set α}
    (hA : ∀ x ∈ A, ∃ a, f a x ∈ B a) : γ A ≤ ENNReal.ofReal (Fintype.card T * t) := by
  have hsub : A ⊆ ⋃ a, f a ⁻¹' B a := fun x hx => Set.mem_iUnion.2 (hA x hx)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal t) fun a _ =>
    ((hf a).measure_preimage_le _).trans (hB a)).trans_eq ?_
  rw [Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

variable {q : TileField P × (T → Υ) → ℝ} {Λq r : ℝ}

private theorem fine_norm (h : ChartMap u C C₁ D o μ Dom Ret b Φ τ J)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2)
    (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λq)
    (h1 : ∫ w, q w ∂(tileGauss P).prod (Measure.pi fun _ : T => μ) = 1)
    (hret : ∀ w, w.swap ∉ fine_dom site Ret → q w = 0) (hr : 0 ≤ r)
    (hang : Real.arccos (Real.exp (-r)) ≤ (u ^ (-C₁)) ^ 2)
    (hT : Fintype.card T * Real.exp (-(3 * u ^ 2)) ≤ 1 / 2) :
    1 / 2 ≤ circle_norm r (Measure.pi fun _ : T => μ) q (Prod.swap ⁻¹' fine_dom site Dom) := by
  have hD : MeasurableSet (Prod.swap ⁻¹' fine_dom site Dom : Set (TileField P × (T → Υ))) :=
    (fine_dom_meas h.meas_dom).preimage measurable_swap
  have hδ : 0 ≤ Fintype.card T * Real.exp (-(3 * u ^ 2)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  refine le_trans ?_ (fine_norm_bd hq h0 hΛ h1 hr hδ hD fun w hw => ?_).1
  · linarith
  · have hwr : w.swap ∈ fine_dom site Ret := by
      by_contra hc
      exact hw (hret w hc)
    refine fine_union (f := fun a (y : TileField P) => y ∘ site a)
      (fun a => fine_marginal (fine_one_inj hs a)) (fun a => h.rotate _ (hwr a)) ?_
    intro y hy
    obtain ⟨a, ha⟩ := not_forall.1 hy
    refine ⟨a, Real.arccos (Real.exp (-r)), ?_, ha⟩
    rwa [abs_of_nonneg (Real.arccos_nonneg _)]

private theorem fine_vlen_comp {𝕜 : Type} [RCLike 𝕜] {e : Sq n → Fin P × Fin P}
    (he : Function.Injective e) (v : Fin P × Fin P → 𝕜) : vlen (v ∘ e) ≤ vlen v := by
  refine Real.sqrt_le_sqrt ?_
  have h1 := Finset.sum_image (s := Finset.univ) (f := fun i => ‖v i‖ ^ 2) (g := e)
    fun a _ b _ h => he h
  rw [show ∑ i, ‖(v ∘ e) i‖ ^ 2 = ∑ i, ‖v (e i)‖ ^ 2 from rfl, ← h1]
  exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _

/-- The inverse maps of all charts together. -/
def fine_inv (site : T → Sq n → Fin P × Fin P) (Ψ : ℝ → Υ → (Sq n → ℂ) → Sq n → ℂ) (y : T → ℝ)
    (ℓ : T → Υ) (Z : Fin P × Fin P → ℂ) : Fin P × Fin P → ℂ :=
  fine_glue site (fun a => Ψ (y a) (ℓ a) (Z ∘ site a)) Z

variable {K : Type} [MeasurableSpace K] {adm : Set K} {sh : K → T → ℝ} {C₁' κ : ℝ} {δ : T → ℝ}
  {out : K → (T → Υ) → TileField P → ℝ}

private theorem fine_system [StandardBorelSpace Υ] (h : ChartMap u C C₁ D o μ Dom Ret b Φ τ J)
    (hC : ChartComplex u C C₁ Dom Ret b Φ τ J DomC bC Ψ Λ)
    (hF : ChartFine u C a₀ Cp M d o μ Dom Sk Φ τ DomC) (hu : 1 ≤ u)
    (hs : Function.Injective fun p : T × Sq n => site p.1 p.2)
    (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λq)
    (h1 : ∫ w, q w ∂(tileGauss P).prod (Measure.pi fun _ : T => μ) = 1)
    (hret : ∀ w, w.swap ∉ fine_dom site Ret → q w = 0)
    (hT : Fintype.card T * Real.exp (-(3 * u ^ 2)) ≤ Real.exp (-(2 * u ^ 2)))
    (hC₁ : C₁ ≤ C₁') (hδ : ∀ a, δ a ≤ u ^ (-(2 * C))) (hκ : ∑ a, u ^ C * δ a ≤ κ)
    (hsh : ∀ k ∈ adm, ∀ a, |sh k a| ≤ δ a) (hr : 0 ≤ r)
    (hout : Measurable fun w : K × ((T → Υ) × TileField P) => out w.1 w.2.1 w.2.2)
    (ho1 : ∀ k ∈ adm, ∀ w ∈ fine_dom site Dom,
      out k w.1 (fine_map site (fine_cut (u ^ (-(2 * C))) Dom Φ τ) (sh k) w) =
        (fine_dens r (Measure.pi fun _ : T => μ) q (fine_dom site Dom) w).toReal *
          Real.exp (-∑ a, fine_jac (u ^ (-(2 * C))) Dom J (sh k a) (fine_loc site a w)))
    (ho2 : ∀ k ℓ z, (k ∈ adm → ∀ x, (ℓ, x) ∈ fine_dom site Dom →
      fine_map site (fine_cut (u ^ (-(2 * C))) Dom Φ τ) (sh k) (ℓ, x) ≠ z) → out k ℓ z = 0) :
    RotSystem u C₁' r Λq κ (Measure.pi fun _ : T => μ) adm q (Prod.swap ⁻¹' fine_dom site Dom)
      (Prod.swap ⁻¹' fine_dom site Ret)
      (fun k w => fine_map site (fine_cut (u ^ (-(2 * C))) Dom Φ τ) (sh k) w.swap) out
      (fun ℓ => {Z | ∀ a, Z ∘ site a ∈ DomC (ℓ a)})
      (fun k => fine_inv site Ψ (sh k)) (fun k ℓ Z => ∑ a, Λ (sh k a) (ℓ a) (Z ∘ site a)) := by
  have hu0 : 0 < u := by linarith
  have hM := fine_move h hu0
  set ε := u ^ (-(2 * C)) with hε
  set m := fine_cut ε Dom Φ τ with hm
  have hSM := fine_small hM hs hδ hκ (C := Set.univ) fun a => Set.subset_univ _
  have hsh' : ∀ k ∈ adm, ∀ a, |sh k a| ≤ ε := fun k hk a => (hsh k hk a).trans (hδ a)
  have hR : u ^ (-C₁') ≤ u ^ (-C₁) := Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have hR0 : 0 ≤ u ^ (-C₁') := Real.rpow_nonneg hu0.le _
  have hR2 : (u ^ (-C₁')) ^ 2 ≤ (u ^ (-C₁)) ^ 2 := pow_le_pow_left₀ hR0 hR 2
  have hK : 0 ≤ u ^ C := Real.rpow_nonneg hu0.le _
  have hcut : ∀ {y w}, w ∈ Dom → |y| ≤ ε → m y w = Φ (τ y w) w :=
    fun hw hy => ite_eq_left ⟨hw, hy⟩
  have hjac : ∀ {y w}, w ∈ Dom → |y| ≤ ε → fine_jac ε Dom J y w = J y w :=
    fun hw hy => ite_eq_left ⟨hw, hy⟩
  have hat : ∀ (k : K) (w : TileField P × (T → Υ)) (a : T),
      cvec (fine_map site m (sh k) w.swap) ∘ site a = cvec (m (sh k a) (fine_loc site a w.swap)) :=
    fun k w a => funext fun p => congrArg Complex.ofReal (fine_map_at hs _ _ a p)
  have hlam : ∀ k ∈ adm, ∀ w : TileField P × (T → Υ), w.swap ∈ fine_dom site Dom →
      ∑ a, Λ (sh k a) (w.2 a) (cvec (fine_map site m (sh k) w.swap) ∘ site a) =
        ((-∑ a, fine_jac ε Dom J (sh k a) (fine_loc site a w.swap) : ℝ) : ℂ) := by
    intro k hk w hw
    rw [Complex.ofReal_neg, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hat, hcut (hw a) (hsh' k hk a), hjac (hw a) (hsh' k hk a), ← Complex.ofReal_neg]
    exact (hC.inv_apply _ (hsh' k hk a) _ (hw a)).2
  have hfm : ∀ a, MeasurePreserving (fun x : TileField P => x ∘ site a) (tileGauss P)
      (stdGauss (Sq n)) := fun a => fine_marginal (fine_one_inj hs a)
  have hdiff : ∀ a, Differentiable ℂ fun Z : Fin P × Fin P → ℂ => Z ∘ site a := fun a =>
    differentiable_pi.2 fun p => differentiable_apply (site a p)
  refine
    { prior := inferInstance
      meas_dens := hq
      dens_le := fun w => ⟨h0 w, hΛ w⟩
      mass := h1
      dens_ret := hret
      meas_dom := (fine_dom_meas h.meas_dom).preimage measurable_swap
      meas_ret := (fine_dom_meas h.meas_ret).preimage measurable_swap
      ret_sub := fun w hw a => h.ret_sub (hw a)
      meas_map := fun k => hSM.meas_map.comp (measurable_const.prodMk measurable_swap)
      isOpen := fun ℓ => ?_
      hol := fun k hk ℓ => ⟨?_, ?_⟩
      small := fun k hk ℓ Z hZ => ⟨?_, ?_⟩
      inv := fun k hk w hw => ⟨?_, ?_, fun a => ?_⟩
      density := fun k hk ℓ A hA hAm => ?_
      orbit := fun w hw => ?_
      orbit_real := fun w hw => ?_
      meas_out := hout
      out := fun k hk w hw => ?_
      out_off := fun k ℓ z hz => ho2 k ℓ z hz }
  · have e : {Z : Fin P × Fin P → ℂ | ∀ a, Z ∘ site a ∈ DomC (ℓ a)} =
        ⋂ a, (fun Z : Fin P × Fin P → ℂ => Z ∘ site a) ⁻¹' DomC (ℓ a) := by ext Z; simp
    rw [e]
    exact isOpen_iInter_of_finite fun a => (hC.isOpen (ℓ a)).preimage (hdiff a).continuous
  · refine differentiableOn_pi.2 fun i => ?_
    rcases fine_cases site i with ⟨a, p, rfl⟩ | hi
    · have h2 : DifferentiableOn ℂ (fun Z : Fin P × Fin P → ℂ =>
          Ψ (sh k a) (ℓ a) (Z ∘ site a) p) {Z | ∀ a, Z ∘ site a ∈ DomC (ℓ a)} :=
        (differentiableOn_pi.1 (hC.hol_inv _ (hsh' k hk a) (ℓ a)).1 p).comp
          (hdiff a).differentiableOn fun Z hZ => hZ a
      exact h2.congr fun Z _ => fine_glue_at hs _ _ a p
    · exact (differentiable_apply i).differentiableOn.congr fun Z _ => fine_glue_off _ _ hi
  · exact DifferentiableOn.fun_sum fun a _ => (hC.hol_inv _ (hsh' k hk a) (ℓ a)).2.comp
      (hdiff a).differentiableOn fun Z hZ => hZ a
  · refine (fine_glue_len hs _ _).trans (le_trans (Finset.sum_le_sum fun a _ => ?_) hκ)
    exact (hC.inv_small _ (hsh' k hk a) _ _ (hZ a)).1.trans
      (mul_le_mul_of_nonneg_left (hsh k hk a) hK)
  · refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun a _ => ?_) hκ)
    exact (hC.inv_small _ (hsh' k hk a) _ _ (hZ a)).2.trans
      (mul_le_mul_of_nonneg_left (hsh k hk a) hK)
  · funext i
    rcases fine_cases site i with ⟨a, p, rfl⟩ | hi
    · refine (fine_glue_at hs _ _ a p).trans ?_
      rw [hat, hcut (hw a) (hsh' k hk a)]
      exact congrFun (hC.inv_apply _ (hsh' k hk a) _ (hw a)).1 p
    · refine (fine_glue_off _ _ hi).trans ?_
      exact congrArg Complex.ofReal (fine_map_off _ _ hi)
  · rw [hlam k hk w hw, Complex.ofReal_im]
  · rw [hat, hcut (hw a) (hsh' k hk a)]
    exact hF.stay _ (hw a) _ (h.time_close _ (hw a) _ (hsh' k hk a)).1
  · refine (hSM.density (sh k) (hsh k hk) ℓ A hA hAm).trans ?_
    refine setLIntegral_congr_fun hAm fun x hx => ?_
    rw [hlam k hk (x, ℓ) (hA hx), Complex.ofReal_re, neg_neg]
    rfl
  · refine (fine_union (γ' := (stdGauss (Sq n)).prod (stdGauss (Sq n)))
      (f := fun a (p : TileField P × TileField P) => (p.1 ∘ site a, p.2 ∘ site a))
      (fun a => (hfm a).prod (hfm a)) (fun a => hC.orbit _ (hw a)) ?_).trans
      (ENNReal.ofReal_le_ofReal hT)
    rintro p ⟨α, z, v', hα, hz, hv, hp⟩
    obtain ⟨a, ha⟩ := not_forall.1 hp
    refine ⟨a, α, z, v' ∘ site a, hα.trans hR2, hz.trans hR, ?_, ha⟩
    refine (fine_vlen_comp (fine_one_inj hs a) v').trans (hv.trans ?_)
    linarith [Real.rpow_nonneg hu0.le (-C₁)]
  · refine (fine_union (γ' := (stdGauss (Sq n)).prod (stdGauss (Sq n)))
      (f := fun a (p : TileField P × TileField P) => (p.1 ∘ site a, p.2 ∘ site a))
      (fun a => (hfm a).prod (hfm a)) (fun a => h.orbit_real _ (hw a)) ?_).trans
      (ENNReal.ofReal_le_ofReal hT)
    rintro p ⟨α, θ, v', hα, hθ, hv, hp⟩
    by_contra hno
    refine hp ?_
    set X : TileField P := fun x =>
      (w.1 x * Real.cos α + p.1 x * Real.sin α) * Real.cos θ + p.2 x * Real.sin θ + v' x with hX
    have key : ∀ a, (X ∘ site a, w.2 a) ∈ Dom ∧ ∀ y : ℝ, |y| ≤ ε →
        ∃ X', (X', w.2 a) ∈ Dom ∧ Φ (τ y (X', w.2 a)) (X', w.2 a) = X ∘ site a := by
      intro a
      by_contra hc
      refine hno ⟨a, α, θ, v' ∘ site a, hα.trans hR2, hθ.trans hR, ?_, hc⟩
      refine (fine_vlen_comp (fine_one_inj hs a) v').trans (hv.trans ?_)
      linarith
    refine ⟨fun a => (key a).1, fun k hk => ?_⟩
    choose X' hX' hX'' using fun a => (key a).2 (sh k a) (hsh' k hk a)
    have hloc : ∀ a, fine_loc site a ((w.2, fine_glue site X' X) : (T → Υ) × TileField P) =
        (X' a, w.2 a) := fun a => Prod.ext (funext fun p => fine_glue_at hs _ _ a p) rfl
    refine ⟨fine_glue site X' X, fun a => ?_, ?_⟩
    · change fine_loc site a (w.2, fine_glue site X' X) ∈ Dom
      rw [hloc]
      exact hX' a
    · change fine_map site m (sh k) (w.2, fine_glue site X' X) = X
      funext i
      rcases fine_cases site i with ⟨a, p, rfl⟩ | hi
      · rw [fine_map_at hs, hloc, hcut (hX' a) (hsh' k hk a), hX'' a]
        rfl
      · rw [fine_map_off _ _ hi]
        exact fine_glue_off _ _ hi
  · refine (ho1 k hk w.swap hw).trans ?_
    rw [hlam k hk w hw, Complex.ofReal_re, fine_dens, Prod.swap_swap,
      Set.indicator_of_mem (show w ∈ Prod.swap ⁻¹' fine_dom site Dom from hw),
      ENNReal.toReal_ofReal]
    · rfl
    · refine mul_nonneg (inv_nonneg.2 (integral_nonneg fun w' => ?_)) ?_
      · exact Set.indicator_nonneg (fun w' _ => fine_sm_nonneg hq
          (fun w => by rw [abs_of_nonneg (h0 w)]; exact hΛ w) h0 hr w') w'
      · exact fine_sm_nonneg hq (fun w => by rw [abs_of_nonneg (h0 w)]; exact hΛ w) h0 hr w

end System

/-! ### The selected density on the tile -/

section Select

open Exposure

attribute [local instance] fine_std fine_tileGauss_prob

/-- A law dominated by a multiple of `ν` has a density that is bounded at every point. -/
private theorem fine_rn {X : Type*} [MeasurableSpace X] {ν β : Measure X} [IsFiniteMeasure ν]
    [IsFiniteMeasure β] {c : ENNReal} (hc : c ≠ ⊤) (h : β ≤ c • ν) :
    ∃ f : X → ENNReal, Measurable f ∧ (∀ x, f x ≤ c) ∧ β = ν.withDensity f := by
  have : IsFiniteMeasure (c • ν) := ⟨by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have h1 := Measure.withDensity_rnDeriv_eq β (c • ν) (Measure.absolutelyContinuous_of_le h)
  have h2 := Measure.rnDeriv_le_one_of_le h
  have hm : Measurable fun x => min (β.rnDeriv (c • ν) x) 1 :=
    (Measure.measurable_rnDeriv _ _).min measurable_const
  refine ⟨fun x => c * min (β.rnDeriv (c • ν) x) 1, hm.const_mul c, fun x => ?_, ?_⟩
  · exact (mul_le_mul_right (min_le_right _ _) c).trans_eq (mul_one c)
  · have h3 : (c • ν).withDensity (fun x => min (β.rnDeriv (c • ν) x) 1) = β := by
      refine Eq.trans (withDensity_congr_ae ?_) h1
      filter_upwards [h2] with x hx
      exact min_eq_left hx
    refine h3.symm.trans ?_
    rw [withDensity_smul_measure, ← withDensity_smul _ hm]
    rfl

variable {α L : Type} [Fintype α] [MeasurableSpace L] {π : Measure L} [IsProbabilityMeasure π]
  {Q : ℕ} {e : α → Fin Q × Fin Q} {Λ : ℝ} {β : Measure ((α → ℝ) × L)} [IsProbabilityMeasure β]

private theorem fine_select (he : Function.Injective e) (hΛ : 0 ≤ Λ)
    (hβ : β ≤ ENNReal.ofReal Λ • (stdGauss α).prod π) {G : (α → ℝ) × L → Prop}
    (hG : ∀ᵐ w ∂β, G w) {R : Set ((α → ℝ) × L)} (hR : MeasurableSet R) (hRβ : ∀ᵐ w ∂β, w ∈ R) :
    ∃ q : TileField Q × L → ℝ, Measurable q ∧ (∀ w, 0 ≤ q w) ∧ (∀ w, q w ≤ Λ) ∧
      ∫ w, q w ∂(tileGauss Q).prod π = 1 ∧ (∀ w, (w.1 ∘ e, w.2) ∉ R → q w = 0) ∧
      (∀ ℓ x x', (∀ i ∈ Set.range e, x i = x' i) → q (x, ℓ) = q (x', ℓ)) ∧
      ∀ᵐ w ∂(tileGauss Q).prod π, q w ≠ 0 → G (w.1 ∘ e, w.2) := by
  obtain ⟨f, hf, hfΛ, hfβ⟩ := fine_rn ENNReal.ofReal_ne_top hβ
  set F : (α → ℝ) × L → ENNReal := R.indicator f with hFd
  have hF : Measurable F := hf.indicator hR
  have hFf : ∀ w, F w ≤ f w := fun w => Set.indicator_le_self _ _ _
  have hFt : ∀ w, F w ≠ ⊤ := fun w =>
    (((hFf w).trans (hfΛ w)).trans_lt ENNReal.ofReal_lt_top).ne
  have hmp : MeasurePreserving (fun w : TileField Q × L => (w.1 ∘ e, w.2))
      ((tileGauss Q).prod π) ((stdGauss α).prod π) :=
    (fine_marginal he).prod (MeasurePreserving.id π)
  have hq : Measurable fun w : TileField Q × L => (F (w.1 ∘ e, w.2)).toReal :=
    (hF.comp hmp.measurable).ennreal_toReal
  refine ⟨fun w => (F (w.1 ∘ e, w.2)).toReal, hq, fun w => ENNReal.toReal_nonneg,
    fun w => ENNReal.toReal_le_of_le_ofReal hΛ ((hFf _).trans (hfΛ _)), ?_, fun w hw => ?_,
    fun ℓ x x' hx => ?_, ?_⟩
  · have hm : ∫⁻ w, F w ∂(stdGauss α).prod π = 1 := by
      have h1 : β R = 1 := by
        have := measure_congr (μ := β) (s := R) (t := Set.univ)
          (Filter.eventuallyEqSet_univ.2 hRβ)
        rw [this, measure_univ]
      rw [hFd, lintegral_indicator hR, ← withDensity_apply _ hR, ← hfβ, h1]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun w => ENNReal.toReal_nonneg) hq.aestronglyMeasurable]
    have h2 : ∫⁻ w, ENNReal.ofReal (F (w.1 ∘ e, w.2)).toReal ∂(tileGauss Q).prod π = 1 := by
      rw [← hm, ← hmp.lintegral_comp hF]
      exact lintegral_congr fun w => ENNReal.ofReal_toReal (hFt _)
    rw [h2, ENNReal.toReal_one]
  · dsimp only
    rw [hFd, Set.indicator_of_notMem hw, ENNReal.toReal_zero]
  · have h1 : x ∘ e = x' ∘ e := funext fun p => hx _ ⟨p, rfl⟩
    dsimp only
    rw [h1]
  · rw [hfβ, ae_withDensity_iff hf] at hG
    filter_upwards [hmp.quasiMeasurePreserving.ae hG] with w hw hq0
    refine hw fun h0 => hq0 ?_
    have h1 := hFf (w.1 ∘ e, w.2)
    rw [h0, nonpos_iff_eq_zero] at h1
    rw [h1, ENNReal.toReal_zero]

end Select

/-! ### The witness under the base law -/

section Witness

open Exposure

attribute [local instance] fine_std fine_tileGauss_prob

private theorem fine_cont_op {N : ℕ} [NeZero N] (M d : ℝ) (x : Site N) :
    Continuous fun p : (Site N → ℝ) × (Site N → ℝ) => packOp M d p.1 p.2 x := by
  unfold packOp latLap
  fun_prop

/-- The fields with the form bounds and a witness are a closed set. -/
private theorem fine_good_closed {N : ℕ} [NeZero N] (a b t : ℝ) {M d : ℝ} (hh : 0 < packH M d) :
    IsClosed {X : Site N → ℝ | ∃ ψ, FormOK a b M d X ∧ IsDualWitness t M d X ψ} := by
  have hpair : ∀ f : Site N → ℝ, Continuous fun p : (Site N → ℝ) × (Site N → ℝ) =>
      latPair (packH M d) f (packOp M d p.1 p.2) := fun f => by
    unfold latPair
    exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
      continuous_const.mul (fine_cont_op M d x))
  have hform : IsClosed {X : Site N → ℝ | FormOK a b M d X} := by
    have hc : ∀ f g : Site N → ℝ,
        Continuous fun X : Site N → ℝ => latPair (packH M d) f (packOp M d X g) := fun f g =>
      (hpair f).comp (continuous_id.prodMk continuous_const)
    simp only [FormOK, Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => (isClosed_le continuous_const (hc f f)).inter
        (isClosed_le (hc f g).abs continuous_const)
  set B : ℝ := edgeU M (4 - d) ^ 6 / packH M d with hB
  have hB0 : 0 ≤ B := by positivity
  have hbd : ∀ X ψ : Site N → ℝ, IsDualWitness t M d X ψ → ψ ∈ Metric.closedBall 0 B := by
    intro X ψ h
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB0]
    intro x
    rw [Real.norm_eq_abs, hB, le_div_iff₀ hh]
    refine (abs_le_of_sq_le_sq (a := |ψ x| * packH M d) ?_ (by positivity)).trans' (le_abs_self _)
    refine le_trans ?_ h.2.2.1
    have hg : 0 ≤ latGrad ψ := Finset.sum_nonneg fun y _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    refine le_trans ?_ (le_add_of_nonneg_right hg)
    rw [mul_pow, sq_abs, mul_comm, latMass]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun y => ψ y ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)) (sq_nonneg _)
  have hcl : IsClosed {p : (Site N → ℝ) × Metric.closedBall (0 : Site N → ℝ) B |
      FormOK a b M d p.1 ∧ IsDualWitness t M d p.1 p.2} := by
    have hv : Continuous fun p : (Site N → ℝ) × Metric.closedBall (0 : Site N → ℝ) B =>
        (p.2 : Site N → ℝ) := continuous_subtypeVal.comp continuous_snd
    have hψ : ∀ x, Continuous fun p : (Site N → ℝ) × Metric.closedBall (0 : Site N → ℝ) B =>
        (p.2 : Site N → ℝ) x := fun x => (continuous_apply x).comp hv
    rw [Set.ofPred_and]
    refine (hform.preimage continuous_fst).inter ?_
    simp only [IsDualWitness, Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · simp only [SuppIn, Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (hψ x) continuous_const
    · exact isClosed_eq (hψ 0) continuous_const
    · refine isClosed_le ?_ continuous_const
      unfold latH1 latMass latGrad
      fun_prop
    · simp only [Packet.DualLe, Set.ofPred_forall]
      exact isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_le ((hpair f).comp (continuous_fst.prodMk hv)).abs continuous_const
  have : CompactSpace (Metric.closedBall (0 : Site N → ℝ) B) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have himg := isClosedMap_fst_of_compactSpace _ hcl
  convert himg using 1
  ext X
  constructor
  · rintro ⟨ψ, h⟩
    exact ⟨(X, ⟨ψ, hbd X ψ h.2⟩), h, rfl⟩
  · rintro ⟨p, h, rfl⟩
    exact ⟨_, h⟩

variable {L : Type} [MeasurableSpace L] {π : Measure L} [IsProbabilityMeasure π] {Q : ℕ}
  {q : TileField Q × L → ℝ} {Λ r δ : ℝ} {D : Set (L × TileField Q)}

/-- The base law of an event is at most twice its mass under the smoothed density. -/
private theorem fine_base_le (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (hr : 0 ≤ r) (hZ : 1 / 2 ≤ circle_norm r π q (Prod.swap ⁻¹' D)) {A : Set (L × TileField Q)}
    (hA : MeasurableSet A)
    (h : ∫ w, (Prod.swap ⁻¹' A : Set (TileField Q × L)).indicator (circle_sm r q) w
      ∂(tileGauss Q).prod π ≤ δ) :
    ((π.prod (tileGauss Q)).withDensity (fine_dens r π q D)) A ≤ ENNReal.ofReal (2 * δ) := by
  have hB : ∀ w, |q w| ≤ Λ := fun w => by rw [abs_of_nonneg (h0 w)]; exact hΛ w
  have hsA : MeasurableSet (Prod.swap ⁻¹' A : Set (TileField Q × L)) := hA.preimage measurable_swap
  have hn := fine_sm_nonneg hq hB h0 hr
  set g : TileField Q × L → ℝ := fun w =>
    2 * (Prod.swap ⁻¹' A : Set (TileField Q × L)).indicator (circle_sm r q) w with hg
  have hgm : Measurable g := ((fine_sm_meas hq hB hr).indicator hsA).const_mul 2
  have hin : ∀ w, 0 ≤ (Prod.swap ⁻¹' A : Set (TileField Q × L)).indicator (circle_sm r q) w ∧
      (Prod.swap ⁻¹' A : Set (TileField Q × L)).indicator (circle_sm r q) w ≤ Λ := fun w =>
    ⟨Set.indicator_nonneg (fun w _ => hn w) w, Set.indicator_le'
      (fun w _ => (le_abs_self _).trans (fine_sm_abs hq hB hr w))
      (fun w _ => (h0 w).trans (hΛ w)) w⟩
  have hgi : Integrable g ((tileGauss Q).prod π) := by
    refine Integrable.const_mul (Integrable.of_bound
      ((fine_sm_meas hq hB hr).indicator hsA).aestronglyMeasurable Λ
      (Filter.Eventually.of_forall fun w => ?_)) 2
    rw [Real.norm_of_nonneg (hin w).1]
    exact (hin w).2
  rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  refine (lintegral_mono (g := fun w => ENNReal.ofReal (g w.swap)) fun w => ?_).trans ?_
  · by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hg]
      dsimp only
      rw [Set.indicator_of_mem (show w.swap ∈ (Prod.swap ⁻¹' A : Set _) from hw)]
      refine mul_le_mul ?_ (Set.indicator_le_self' (fun w _ => hn w) _)
        (Set.indicator_nonneg (fun w _ => hn w) _) zero_le_two
      rw [inv_le_comm₀ (by linarith) zero_lt_two]
      linarith
    · rw [Set.indicator_of_notMem hw]
      exact zero_le
  · rw [(Measure.measurePreserving_swap (μ := π) (ν := tileGauss Q)).lintegral_comp
      hgm.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hgi
      (Filter.Eventually.of_forall fun w => mul_nonneg zero_le_two (hin w).1), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- An event on some of the coordinates that has small probability after the rotation of almost all
fields of the first law. -/
private theorem fine_rotated {α : Type} [Fintype α] {e : α → Fin Q × Fin Q}
    (he : Function.Injective e) (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (h1 : ∫ w, q w ∂(tileGauss Q).prod π = 1) (hr : 0 ≤ r)
    (hZ : 1 / 2 ≤ circle_norm r π q (Prod.swap ⁻¹' D)) (hδ : 0 ≤ δ) {B : Set (α → ℝ)}
    (hB : MeasurableSet B) (h : ∀ᵐ w ∂(tileGauss Q).prod π, q w ≠ 0 →
      stdGauss α {U | rotField r (w.1 ∘ e) U ∈ B} ≤ ENNReal.ofReal δ) :
    ((π.prod (tileGauss Q)).withDensity (fine_dens r π q D)) {w | w.2 ∘ e ∈ B} ≤
      ENNReal.ofReal (2 * δ) := by
  have hme : Measurable fun x : TileField Q => x ∘ e := (fine_marginal he).measurable
  have hA : MeasurableSet {w : L × TileField Q | w.2 ∘ e ∈ B} :=
    hB.preimage (hme.comp measurable_snd)
  refine fine_base_le hq h0 hΛ hr hZ hA (fine_sm_transfer (δ := δ) hq h0 hΛ h1 hr hδ
    (hA.preimage measurable_swap) ?_).2
  filter_upwards [h] with w hw hw0
  refine le_trans ?_ (hw hw0)
  refine le_trans (le_of_eq ?_) ((fine_marginal he).measure_preimage_le _)
  refine congrArg _ (Set.ext fun y => ?_)
  change (fun i => rotPt (w.1, y) (Real.arccos (Real.exp (-r))) (e i)) ∈ B ↔
    rotField r (w.1 ∘ e) (y ∘ e) ∈ B
  rw [fine_rotField hr]
  rfl

end Witness

/-! ### The comparison with literal shifts -/

section Compare

variable {J Υ : Type} [Fintype J] [MeasurableSpace Υ] {n P : ℕ} {s : TileScale} {o : Sq n}
  {m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {site : Option J → Sq n → Fin (P * 1) × Fin (P * 1)}
  {μ : Measure Υ} {pos : J → Fin (P * 1) × Fin (P * 1)} {amp : ℝ}
  {g : (Option J → Υ) × TileField (P * 1) → ENNReal}
  {out : (J → ℝ) × ℝ → (Option J → Υ) → TileField (P * 1) → ℝ}

open Classical in
private theorem fine_pinsOK (hs : Function.Injective fun p : Option J × Sq n => site p.1 p.2)
    (hadj : ∀ a b, a ≠ b → ∀ p q : Sq n, tileHop (P * 1) (site a p) (site b q) = 0)
    (hsq : ∀ a, ∃ c₁ c₂ : ℕ, (1 ≤ c₁ ∧ c₁ + n + 1 ≤ P * 1) ∧ (1 ≤ c₂ ∧ c₂ + n + 1 ≤ P * 1) ∧
        ∀ p : Sq n, (site a p).1.val = c₁ + p.1.val ∧ (site a p).2.val = c₂ + p.2.val)
    (hpos : ∀ j, pos j = site (some j) o) {δ : ℝ} (hδ : 0 ≤ δ) (t : J → ℝ)
    (w : (Option J → Υ) × TileField (P * 1))
    (h : ∀ j, IsUnit (chartPencil s.M (4 - s.E) n (m (-t j) (fine_loc site (some j) w))).det ∧
      IsUnit (chartPencil s.M (4 - s.E) n (fine_loc site (some j) w).1 +
        (-t j) • pointProj ℝ o).det ∧
      OpLe (schurS (bdry ℝ n) (chartPencil s.M (4 - s.E) n (m (-t j) (fine_loc site (some j) w))) -
        schurS (bdry ℝ n) (chartPencil s.M (4 - s.E) n (fine_loc site (some j) w).1 +
          (-t j) • pointProj ℝ o)) δ) :
    (fine_pin μ site m pos amp g out).PinsOK s (Fintype.card J * δ) t w := by
  set R : Set (Fin (P * 1) × Fin (P * 1)) := ⋃ j, Set.range (site (some j)) with hR
  have hs' : Function.Injective fun p : J × Sq n => site (some p.1) p.2 := by
    rintro ⟨j, p⟩ ⟨j', p'⟩ h
    have h1 := hs (a₁ := (some j, p)) (a₂ := (some j', p')) h
    simp only [Prod.mk.injEq, Option.some.injEq] at h1
    exact Prod.ext h1.1 h1.2
  have hadj' : ∀ j j' : J, j ≠ j' → ∀ p p' : Sq n,
      tileHop (P * 1) (site (some j) p) (site (some j') p') = 0 := fun j j' hj =>
    hadj _ _ fun h => hj (Option.some.inj h)
  choose c₁ c₂ hc₁ hc₂ hc using hsq
  choose ν hν hE using fun j : J =>
    fine_coupling (hc₁ (some j)) (hc₂ (some j)) (hc (some j))
  have hE' : ∀ (j : J) (p : Sq n) (z : ↥Rᶜ), tileHop (P * 1) (site (some j) p) z.val =
      (bdry ℝ n * fine_exit (Z := Rᶜ) (ν j)) p z := fun j p z =>
    hE j Rᶜ (fun z hz hz' => hz (Set.mem_iUnion.2 ⟨j, hz'⟩)) p z
  set N₁ := siteMat s.M s.E (fine_map site m (fine_ys t 0) w) with hN₁
  set N₂ := (fine_pin μ site m pos amp g out).ideal s t w.2 with hN₂
  have hoff : ∀ (x : TileField (P * 1)) i i', i ≠ i' →
      siteMat s.M s.E x i i' = tileHop (P * 1) i i' := fun x i i' hi => by
    simp [siteMat, Matrix.diagonal_apply_ne _ hi, Matrix.one_apply_ne hi]
  have hid : ∀ i i', N₂ i i' = siteMat s.M s.E w.2 i i' +
      if i = i' then ∑ j', if pos j' = i then t j' else 0 else 0 := fun i i' => by
    have e : N₂ = siteMat s.M s.E w.2 +
      Matrix.diagonal fun i => ∑ j', if pos j' = i then t j' else 0 := rfl
    rw [e, Matrix.add_apply, Matrix.diagonal_apply]
  have hoff₂ : ∀ i i', i ≠ i' → N₂ i i' = tileHop (P * 1) i i' := fun i i' hi => by
    rw [hid, ite_eq_right hi, add_zero, hoff _ _ _ hi]
  have hb₁ : ∀ (j : J) (p p' : Sq n), N₁ (site (some j) p) (site (some j) p') =
      -(chartPencil s.M (4 - s.E) n (m (-t j) (fine_loc site (some j) w)) p p') := by
    intro j p p'
    have e : fine_map site m (fine_ys t 0) w ∘ site (some j) =
        m (-t j) (fine_loc site (some j) w) := funext fun p => fine_map_at hs _ _ _ p
    rw [hN₁, fine_block_pencil (hc (some j)), e]
  have hb₂ : ∀ (j : J) (p p' : Sq n), N₂ (site (some j) p) (site (some j) p') =
      -((chartPencil s.M (4 - s.E) n (fine_loc site (some j) w).1 +
        (-t j) • pointProj ℝ o) p p') := by
    intro j p p'
    have e1 : siteMat s.M s.E w.2 (site (some j) p) (site (some j) p') =
        -(chartPencil s.M (4 - s.E) n (fine_loc site (some j) w).1 p p') :=
      fine_block_pencil (hc (some j)) _ _ _
    have e2 : ∀ (j' : J) (p : Sq n), pos j' = site (some j) p ↔ j' = j ∧ o = p := by
      intro j' p
      rw [hpos]
      rw [show site (some j') o = site (some j) p ↔ (j', o) = (j, p) from
        hs'.eq_iff (a := (j', o)) (b := (j, p)), Prod.mk.injEq]
    rw [hid, e1, Matrix.add_apply, Matrix.smul_apply, pointProj, Matrix.single_apply, neg_add]
    congr 1
    by_cases hp : p = p'
    · subst hp
      rw [ite_eq_left rfl]
      by_cases ho : o = p
      · rw [Finset.sum_eq_single j]
        · simp [e2, ho]
        · intro j' _ hj'
          rw [ite_eq_right fun h => hj' ((e2 j' p).1 h).1]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero fun j' _ => ite_eq_right fun h => ho ((e2 j' p).1 h).2]
        simp [ho]
    · have h1 : site (some j) p ≠ site (some j) p' := fun h =>
        hp (congrArg Prod.snd (hs' (a₁ := (j, p)) (a₂ := (j, p')) h))
      have h2 : ¬ (o = p ∧ o = p') := fun h => hp (h.1.symm.trans h.2)
      rw [ite_eq_right h1, ite_eq_right h2]
      simp
  obtain ⟨u₁, v₁⟩ := fine_region (R := R) hs' hadj' (hoff _) hb₁ (fun j => (h j).1) hR hE'
  obtain ⟨u₂, v₂⟩ := fine_region (R := R) hs' hadj' hoff₂ hb₂ (fun j => (h j).2.1) hR hE'
  refine ⟨u₁, u₂, ?_⟩
  have key : blockSchur N₁ R - blockSchur N₂ R = -∑ j, (fine_exit (Z := Rᶜ) (ν j)).transpose *
      (schurS (bdry ℝ n) (chartPencil s.M (4 - s.E) n (m (-t j) (fine_loc site (some j) w))) -
        schurS (bdry ℝ n) (chartPencil s.M (4 - s.E) n (fine_loc site (some j) w).1 +
          (-t j) • pointProj ℝ o)) * fine_exit (Z := Rᶜ) (ν j) := by
    rw [v₁, v₂, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← Finset.sum_sub_distrib]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hfin := fine_opLe_neg (fine_opLe_sum fun j =>
    fine_opLe_sandwich (Z := Rᶜ) (hν j) hδ (h j).2.2)
  rw [← key] at hfin
  exact hfin

end Compare

/-! ### Speed, exceptional sets and the central square -/

section Parts

open Exposure

attribute [local instance] fine_std fine_tileGauss_prob

private theorem fine_opLe_mono {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {a b : ℝ}
    (hA : OpLe A a) (h : a ≤ b) : OpLe A b := fun v =>
  (hA v).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))

private theorem fine_chartSite {N r P : ℕ} [NeZero N] [NeZero P] {s : TileScale} {T : Type}
    {ctr : T → Site N} (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1)
    (hc : ∀ a, torusDist (ctr a) 0 + 16 * s.chartN ≤ r) {a : T} (ha : ctr a = 0) :
    fine_site P (16 * s.chartN) ctr a = chartSite P 1 s := by
  funext p
  have hn : chartSide s = 2 * (16 * s.chartN) + 1 := by unfold chartSide; omega
  have h1 := fine_site_val (P := P) hN hn hr hc a p
  have p1 := p.1.isLt
  have p2 := p.2.isLt
  have h0 := hc a
  have e0 : (cen (ctr a)).1 = 0 ∧ (cen (ctr a)).2 = 0 := by
    rw [ha]
    exact ⟨ZMod.valMinAbs_zero _, ZMod.valMinAbs_zero _⟩
  have key : ∀ k < chartSide s, (Fin.ofNat (P * 1) (P / 2 * 1 + k - 16 * s.chartN)).val =
      P / 2 * 1 + k - 16 * s.chartN := fun k hk => Nat.mod_eq_of_lt (by omega)
  have k1 : (chartSite P 1 s p).1.val = P / 2 * 1 + p.1.val - 16 * s.chartN := key _ p1
  have k2 : (chartSite P 1 s p).2.val = P / 2 * 1 + p.2.val - 16 * s.chartN := key _ p2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

variable {J Υ : Type} [Fintype J] [MeasurableSpace Υ] {n P : ℕ}
  {K ε : ℝ} {o : Sq n} {Dom Sk : Set ((Sq n → ℝ) × Υ)}
  {m : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {jac : ℝ → (Sq n → ℝ) × Υ → ℝ}
  {site : Option J → Sq n → Fin (P * 1) × Fin (P * 1)}

omit [Fintype J] in
private theorem fine_ys_zero : fine_ys (fun _ : J => (0 : ℝ)) 0 = fun _ => 0 := by
  funext a
  cases a <;> simp [fine_ys]

/-- The speed of the central map. -/
private theorem fine_speed (h : Fine_Move K ε o Dom m jac)
    (hs : Function.Injective fun p : Option J × Sq n => site p.1 p.2)
    (w : (Option J → Υ) × TileField (P * 1)) {y : ℝ} (hy : |y| < ε) :
    ∃ v, HasDerivAt (fun y' => fine_map site m (fine_ys (fun _ => 0) y') w) v y ∧ vlen v ≤ K ∧
      ∀ i, (∀ p, InCenter o p → site none p ≠ i) → v i = 0 := by
  obtain ⟨v, hv, hv'⟩ := h.speed (fine_loc site none w) (-y) (by rwa [abs_neg])
  have hd : HasDerivAt (fun y' => m (-y') (fine_loc site none w)) (-v) y := by
    have := hv.scomp y (hasDerivAt_neg y)
    rwa [neg_one_smul] at this
  set G : Option J → Sq n → ℝ := fun a => a.elim (-v) fun _ => 0 with hG
  have hsupp : ∀ p, ¬ InCenter o p → v p = 0 := by
    intro p hp
    have h1 := hasDerivAt_pi.1 hv p
    have h2 : (fun y' => m y' (fine_loc site none w) p) = fun _ => (fine_loc site none w).1 p :=
      funext fun y' => h.supp _ _ _ hp
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  refine ⟨fine_glue site G fun _ => 0, hasDerivAt_pi.2 fun i => ?_, ?_, fun i hi => ?_⟩
  · rcases fine_cases site i with ⟨a, p, rfl⟩ | hi
    · rw [fine_glue_at hs]
      have e : (fun y' => fine_map site m (fine_ys (fun _ => 0) y') w (site a p)) =
          fun y' => m (fine_ys (fun _ => 0) y' a) (fine_loc site a w) p :=
        funext fun y' => fine_map_at hs _ _ _ _
      rw [e]
      cases a with
      | none => exact hasDerivAt_pi.1 hd p
      | some j =>
        simp only [fine_ys, neg_zero]
        exact hasDerivAt_const _ _
    · rw [fine_glue_off _ _ hi]
      have e : (fun y' => fine_map site m (fine_ys (fun _ => 0) y') w i) = fun _ => w.2 i :=
        funext fun y' => fine_map_off _ _ hi
      rw [e]
      exact hasDerivAt_const _ _
  · have h1 := fine_glue_len hs G fun _ => 0
    have e0 : fine_glue site G (fun _ => 0) - (fun _ => 0) = fine_glue site G fun _ => 0 :=
      sub_zero _
    rw [e0] at h1
    refine h1.trans ?_
    rw [Fintype.sum_option, Finset.sum_eq_zero, add_zero]
    · refine le_trans (le_of_eq ?_) hv'
      simp [hG, vlen]
    · intro j _
      simp [hG, vlen]
  · rcases fine_cases site i with ⟨a, p, rfl⟩ | hi'
    · rw [fine_glue_at hs]
      cases a with
      | none =>
        have : ¬ InCenter o p := fun hp => hi p hp rfl
        change (-v) p = 0
        rw [Pi.neg_apply, hsupp p this, neg_zero]
      | some j => rfl
    · exact fine_glue_off _ _ hi'

variable {μ : Measure Υ} [IsProbabilityMeasure μ] {pos : J → Fin (P * 1) × Fin (P * 1)} {amp : ℝ}
  {g : (Option J → Υ) × TileField (P * 1) → ENNReal}
  {out : (J → ℝ) × ℝ → (Option J → Υ) → TileField (P * 1) → ℝ}

/-- The pairs for which a chart is outside its domain or its additional test. -/
private theorem fine_bad {u C C₁ D a₀ Cp M d Λ t : ℝ} {Ret : Set ((Sq n → ℝ) × Υ)}
    {b : (Sq n → ℝ) × Υ → Sq n → ℝ} {Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ}
    {τ jc : ℝ → (Sq n → ℝ) × Υ → ℝ} {DomC : Υ → Set (Sq n → ℂ)}
    (h : ChartMap u C C₁ D o μ Dom Ret b Φ τ jc) (hF : ChartFine u C a₀ Cp M d o μ Dom Sk Φ τ DomC)
    (hs : Function.Injective fun p : Option J × Sq n => site p.1 p.2) (hΛ : 0 ≤ Λ)
    (hg : ∀ w, g w ≤ ENNReal.ofReal Λ) (hgD : ∀ w ∉ fine_dom site Dom, g w = 0)
    (ht : Λ * (Fintype.card (Option J) * (Cp * Real.exp (-(accA a₀ * u)))) ≤ t) :
    (((Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1))).withDensity g)
      {w | ∃ a, fine_loc site a w ∉ Dom ∩ Sk} ≤ ENNReal.ofReal t := by
  set ν := (Measure.pi fun _ : Option J => μ).prod (tileGauss (P * 1)) with hν
  have hle : ν.withDensity g ≤ ENNReal.ofReal Λ • ν := by
    refine (withDensity_mono (Filter.Eventually.of_forall hg)).trans ?_
    rw [withDensity_const]
  have h1 := (charts_union o site (fine_one_inj hs) h hF hΛ hle).2
  have h2 : (ν.withDensity g) (fine_dom site Dom)ᶜ = 0 := by
    have hD : MeasurableSet (fine_dom site Dom)ᶜ := (fine_dom_meas h.meas_dom).compl
    rw [withDensity_apply _ hD, setLIntegral_congr_fun hD fun w hw => hgD w hw]
    exact lintegral_zero
  have hsub : {w : (Option J → Υ) × TileField (P * 1) | ∃ a, fine_loc site a w ∉ Dom ∩ Sk} ⊆
      (fine_dom site Dom)ᶜ ∪ {w | ∃ a, (w.2 ∘ site a, w.1 a) ∉ Sk} := by
    rintro w ⟨a, ha⟩
    by_cases hd : w ∈ fine_dom site Dom
    · exact Or.inr ⟨a, fun hk => ha ⟨hd a, hk⟩⟩
    · exact Or.inl hd
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [h2, zero_add]
  exact h1.trans (ENNReal.ofReal_le_ofReal ht)

/-- An event that holds for all uniform variables in the cube outside a set of the base law. -/
private theorem fine_prod_le {X : Type*} [MeasurableSpace X] {β : Measure X} [SFinite β]
    {t : ENNReal} {B : Set X} (hB : β B ≤ t) {A : Set (X × (J → ℝ))}
    (hA : ∀ w ∈ A, w.1 ∈ B ∨ ¬ ∀ j, |w.2 j| ≤ 1) : (β.prod (cubeLaw J)) A ≤ t := by
  have := cubeLaw_isProbability J
  have h1 : cubeLaw J {θ | ¬ ∀ j, |θ j| ≤ 1} = 0 := ae_iff.1 (fine_cube J)
  have hsub : A ⊆ B ×ˢ Set.univ ∪ Set.univ ×ˢ {θ | ¬ ∀ j, |θ j| ≤ 1} := fun w hw =>
    (hA w hw).imp (fun h => ⟨h, trivial⟩) fun h => ⟨trivial, h⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, h1, mul_zero, add_zero, measure_univ, mul_one]
  exact hB

end Parts

/-! ### The tile with pins from the charts and the selected density -/

section Assemble

open Exposure

attribute [local instance] fine_std fine_tileGauss_prob

/-- The central sites of the squares: the pins and the centre. -/
def fine_ctr {N : ℕ} (Q : Finset (Site N)) : Option {z // z ∈ Q} → Site N :=
  fun a => a.elim 0 Subtype.val

variable {s : TileScale} {P : ℕ} {Q : Finset (Site (coreSide s.M))}

private theorem fine_sites (hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊) (hc : 16 * s.chartN ≤ s.rc)
    (hQ1 : ∀ z ∈ Q, 32 * s.chartN + 1 < torusDist z 0 ∧ torusDist z 0 + 16 * s.chartN + 1 ≤ s.rc)
    (hQ2 : ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → 32 * s.chartN + 1 < torusDist z z') :
    coreSide s.M = 2 * s.rc + 1 ∧ (∀ a, torusDist (fine_ctr Q a) 0 + 16 * s.chartN ≤ s.rc) ∧
      ∀ a b, a ≠ b → 2 * (16 * s.chartN) + 1 < torusDist (fine_ctr Q a) (fine_ctr Q b) := by
  have h0 : torusDist (0 : Site (coreSide s.M)) 0 = 0 := by simp [torusDist, cyclicDist]
  have hsym : ∀ x y : Site (coreSide s.M), torusDist x y = torusDist y x := fun x y => by
    simp only [torusDist, cyclicDist, min_comm]
  refine ⟨by rw [coreSide, hrc], fun a => ?_, fun a b hab => ?_⟩
  · cases a with
    | none => change torusDist (0 : Site (coreSide s.M)) 0 + _ ≤ _; omega
    | some j => have := (hQ1 j.1 j.2).2; change torusDist j.1 0 + _ ≤ _; omega
  · cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some j =>
        have := (hQ1 j.1 j.2).1
        change _ < torusDist 0 j.1
        rw [hsym]
        omega
    | some i =>
      cases b with
      | none => have := (hQ1 i.1 i.2).1; change _ < torusDist i.1 0; omega
      | some j =>
        have := hQ2 i.1 i.2 j.1 j.2 fun h => hab (congrArg some (Subtype.ext h))
        change _ < torusDist i.1 j.1
        omega

variable [NeZero P] {Υ : Type} [MeasurableSpace Υ] [StandardBorelSpace Υ] {μ : Measure Υ}
  [IsProbabilityMeasure μ] {C C₁ D a Cp : ℝ}
  {Dom Ret Sk : Set ((Sq (chartSide s) → ℝ) × Υ)}
  {b : (Sq (chartSide s) → ℝ) × Υ → Sq (chartSide s) → ℝ}
  {Φ : ℝ → (Sq (chartSide s) → ℝ) × Υ → Sq (chartSide s) → ℝ}
  {τ Jc : ℝ → (Sq (chartSide s) → ℝ) × Υ → ℝ} {DomC : Υ → Set (Sq (chartSide s) → ℂ)}
  {bC : Υ → (Sq (chartSide s) → ℂ) → Sq (chartSide s) → ℂ}
  {Ψ : ℝ → Υ → (Sq (chartSide s) → ℂ) → Sq (chartSide s) → ℂ}
  {Λ : ℝ → Υ → (Sq (chartSide s) → ℂ) → ℂ}
  {q : TileField (P * 1) × (Option {z // z ∈ Q} → Υ) → ℝ} {Λq D' a' c C₁' Cn W δ : ℝ}

private theorem fine_isPinned
    (h : ChartMap s.v C C₁ D (chartMid s) μ Dom Ret b Φ τ Jc)
    (hC : ChartComplex s.v C C₁ Dom Ret b Φ τ Jc DomC bC Ψ Λ)
    (hF : ChartFine s.v C a Cp s.M (4 - s.E) (chartMid s) μ Dom Sk Φ τ DomC)
    (hv : 1 ≤ s.v) (hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊)
    (hr : s.rc + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + s.rc + 2 ≤ P * 1) (hc : 16 * s.chartN ≤ s.rc)
    (hM : 0 < s.M) (hp : 0 < s.p) (hp' : s.p' = 0) (hσ' : s.σ' = 0) (hΛ' : s.Λ' = 1)
    (hsm : s.p * s.Λ ≤ 1 / 2) (hf : s.IsFine) (hR0 : 0 ≤ s.R) (hRε : s.R < s.v ^ (-(2 * C)))
    (hKΘ : s.v ^ C ≤ s.v ^ s.CΘ) (haa : s.a₀ ≤ a) (hh : 0 < packH s.M (4 - s.E))
    (hnet : IsCellNet s.M (4 - s.E) (s.v ^ (-20 : ℝ)) {z | z ∈ Q})
    (hQ1 : ∀ z ∈ Q, 32 * s.chartN + 1 < torusDist z 0 ∧ torusDist z 0 + 16 * s.chartN + 1 ≤ s.rc)
    (hQ2 : ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → 32 * s.chartN + 1 < torusDist z z')
    (hQn : (Q.card : ℝ) ≤ s.v ^ Cn) (hW : s.v ^ (-W) ≤ s.v ^ (-(2 * C)))
    (hT : ((Q.card : ℝ) + 1) * Real.exp (-(3 * s.v ^ 2)) ≤ Real.exp (-(2 * s.v ^ 2)))
    (hT' : ((Q.card : ℝ) + 1) * Real.exp (-(3 * s.v ^ 2)) ≤ 1 / 2)
    (hang : Real.arccos (Real.exp (-expR s.v)) ≤ (s.v ^ (-C₁)) ^ 2) (hC₁ : C₁ ≤ C₁')
    (hκ : Q.card * (s.v ^ C * s.v ^ (-W)) + s.v ^ C * s.R ≤ s.v ^ (-C₁') / 100)
    (hΛ0 : 0 ≤ Λq) (hΛ1 : 2 * Λq ≤ Real.exp (s.v ^ (0.85 : ℝ)))
    (hΛ2 : Real.exp (s.v ^ (-C₁') / 100) * (2 * Λq) ≤ s.Λ)
    (hb1 : 2 * Λq * ((Q.card + 1) * (Cp * Real.exp (-(accA a * s.v)))) ≤
      Real.exp (-(s.a₀ * s.v)))
    (hb2 : 2 * Λq * ((Q.card + 1) * (Cp * Real.exp (-(accA a * s.v)))) ≤ Real.exp (-(D' * s.v)))
    (hcmp : Q.card * Real.exp (-(a * s.v)) ≤ Real.exp (-(a' * s.v)))
    (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λq)
    (h1 : ∫ w, q w ∂(tileGauss (P * 1)).prod (Measure.pi fun _ : Option {z // z ∈ Q} => μ) = 1)
    (hret : ∀ w, w.swap ∉ fine_dom (fine_site P (16 * s.chartN) (fine_ctr Q)) Ret → q w = 0)
    (hqC : ∀ ℓ x x', (∀ i ∈ tileSquare P 1 s.rc, x i = x' i) → q (x, ℓ) = q (x', ℓ))
    (hδ0 : 0 ≤ δ) (hδ : 2 * δ ≤ Real.exp (-(D' * s.v)))
    (hwit : ∀ᵐ w ∂(tileGauss (P * 1)).prod (Measure.pi fun _ : Option {z // z ∈ Q} => μ),
      q w ≠ 0 → stdGauss (Site (coreSide s.M)) {U | ¬ ∃ ψ,
        FormOK (1 / 2) (s.v ^ 6) s.M (4 - s.E) (rotField (expR s.v) (w.1 ∘ coreSite P) U) ∧
        IsDualWitness (Real.exp (-(c * s.v ^ (0.005 : ℝ)))) s.M (4 - s.E)
          (rotField (expR s.v) (w.1 ∘ coreSite P) U) ψ} ≤ ENNReal.ofReal δ) :
    ∃ p : PinTile P 1, IsPinned s D' a' c C₁' Cn W p := by
  have hv0 : 0 < s.v := by linarith
  obtain ⟨hN, hctr, hsep⟩ := fine_sites hrc hc hQ1 hQ2
  have hn : chartSide s = 2 * (16 * s.chartN) + 1 := by unfold chartSide; omega
  have hsc := fine_chartSite (P := P) hN hr hctr (a := none) rfl
  obtain ⟨hs, hsin, hadj, hsq, hmid⟩ := fine_site_spec (n := chartSide s) hN hn hr hctr hsep
  obtain ⟨hinj, -, hzero⟩ := fine_core (P := P) hN hr
  set site := fine_site (n := chartSide s) P (16 * s.chartN) (fine_ctr Q) with hsite
  have hMv := fine_move h hv0
  set ε := s.v ^ (-(2 * C)) with hε
  set m := fine_cut ε Dom Φ τ with hm
  set jac := fine_jac ε Dom Jc with hjac
  set π : Measure (Option {z // z ∈ Q} → Υ) := Measure.pi fun _ => μ with hπ
  set amp := s.v ^ (-W) with hamp
  have hamp0 : 0 ≤ amp := Real.rpow_nonneg hv0.le _
  have hK0 : 0 ≤ s.v ^ C := Real.rpow_nonneg hv0.le _
  have hcardT : (Fintype.card (Option {z // z ∈ Q}) : ℝ) = Q.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
    push_cast
    rfl
  set r := expR s.v with hrd
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hB : ∀ w, |q w| ≤ Λq := fun w => by rw [abs_of_nonneg (h0 w)]; exact hΛ w
  have hZ : 1 / 2 ≤ circle_norm r π q (Prod.swap ⁻¹' fine_dom site Dom) :=
    fine_norm h hs hq h0 hΛ h1 hret hr0 hang (by rw [hcardT]; exact hT')
  have hDm : MeasurableSet (fine_dom site Dom) := fine_dom_meas h.meas_dom
  obtain ⟨g1, g2, g3, g4⟩ := fine_dens_props (D := fine_dom site Dom) hq h0 hΛ hr0 hDm hZ
  -- the parameters
  set δs : Option {z // z ∈ Q} → ℝ := fun a => a.elim s.R fun _ => amp with hδs
  have hδε : ∀ a, δs a ≤ ε := by
    intro a
    cases a with
    | none => exact hRε.le
    | some j => exact hW
  have hκ' : ∑ a, s.v ^ C * δs a ≤ s.v ^ (-C₁') / 100 := by
    rw [Fintype.sum_option]
    simp only [hδs, Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    linarith
  have hSM := fine_small hMv hs hδε hκ' (C := tileSquare P 1 s.rc) fun a => by
    rintro _ ⟨p, rfl⟩
    exact hsin a p
  have hDC : ∀ (ℓ : Option {z // z ∈ Q} → Υ) x x', (∀ i ∈ tileSquare P 1 s.rc, x i = x' i) →
      ((ℓ, x) ∈ fine_dom site Dom ↔ (ℓ, x') ∈ fine_dom site Dom) := fun ℓ x x' hx =>
    (hSM.core ℓ x x' hx).1
  have gC : ∀ ℓ x x', (∀ i ∈ tileSquare P 1 s.rc, x i = x' i) →
      fine_dens r π q (fine_dom site Dom) (ℓ, x) = fine_dens r π q (fine_dom site Dom) (ℓ, x') :=
    fun ℓ x x' hx => fine_dens_core hq hB hr0 hqC hDC ℓ hx
  set g := fine_dens r π q (fine_dom site Dom) with hg
  set adm : Set (({z // z ∈ Q} → ℝ) × ℝ) := {k | (∀ j, |k.1 j| ≤ 1) ∧ |k.2| ≤ s.R} with hadm
  have hadmM : MeasurableSet adm := by
    have e : adm = (⋂ j, {k : ({z // z ∈ Q} → ℝ) × ℝ | |k.1 j| ≤ 1}) ∩ {k | |k.2| ≤ s.R} := by
      ext k; simp [hadm]
    rw [e]
    refine (MeasurableSet.iInter fun j => ?_).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
    exact measurableSet_le (continuous_abs.measurable.comp
      ((measurable_pi_apply j).comp measurable_fst)) measurable_const
  set sh : ({z // z ∈ Q} → ℝ) × ℝ → Option {z // z ∈ Q} → ℝ :=
    fun k => fine_ys (fun j => amp * k.1 j) k.2 with hsh
  have hshM : Measurable sh := by
    refine fine_ys_meas (measurable_pi_iff.2 fun j => Measurable.const_mul ?_ amp) measurable_snd
    exact (measurable_pi_apply j).comp measurable_fst
  have hsa : ∀ k ∈ adm, ∀ a, |sh k a| ≤ δs a := by
    rintro k ⟨hk1, hk2⟩ a
    cases a with
    | none => change |-k.2| ≤ s.R; rwa [abs_neg]
    | some j =>
      change |-(amp * k.1 j)| ≤ amp
      rw [abs_neg, abs_mul, abs_of_nonneg hamp0]
      exact mul_le_of_le_one_right hamp0 (hk1 j)
  obtain ⟨out, o1, o2, o3, o4, o5, o6⟩ := fine_out (π := π) hSM (by linarith : 0 ≤ 2 * Λq) g1 g2 g3
    gC hadmM hshM hsa
  have hO : fine_IsOut μ site m amp s.R g out := fun θ hθ y hy => o6 (θ, y) ⟨hθ, hy⟩
  have ob : ∀ k ℓ x, 0 ≤ out k ℓ x ∧ out k ℓ x ≤ s.Λ := fun k ℓ x =>
    ⟨(o2 k ℓ x).1, (o2 k ℓ x).2.trans hΛ2⟩
  have hsΛ : 0 ≤ s.Λ := (mul_nonneg (Real.exp_nonneg _) (by linarith)).trans hΛ2
  have ha0 : Real.exp (-(a * s.v)) ≤ Real.exp (-(s.a₀ * s.v)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right haa hv0.le))
  have hbad : ∀ t, 2 * Λq * ((Q.card + 1) * (Cp * Real.exp (-(accA a * s.v)))) ≤ t →
      ((π.prod (tileGauss (P * 1))).withDensity g) {w | ∃ a, fine_loc site a w ∉ Dom ∩ Sk} ≤
        ENNReal.ofReal t := fun t ht =>
    fine_bad h hF hs (by linarith) g2 g3 (by rw [hcardT]; exact ht)
  set pos : {z // z ∈ Q} → Fin (P * 1) × Fin (P * 1) := fun j => coreSite P j.1 with hpos
  have hposs : ∀ j, pos j = site (some j) (chartMid s) := fun j =>
    (hmid (some j) (chartMid s) rfl rfl).symm
  have hcut : ∀ {y w}, w ∈ Dom → |y| ≤ ε → m y w = Φ (τ y w) w :=
    fun hw hy => ite_eq_left ⟨hw, hy⟩
  have hext : ∀ w ∈ Dom ∩ Sk, ∀ y : ℝ, |y| ≤ ε →
      IsUnit (chartPencil s.M (4 - s.E) (chartSide s) (m y w)).det ∧
      IsUnit (chartPencil s.M (4 - s.E) (chartSide s) w.1 + y • pointProj ℝ (chartMid s)).det ∧
      OpLe (schurS (bdry ℝ (chartSide s)) (chartPencil s.M (4 - s.E) (chartSide s) (m y w)) -
        schurS (bdry ℝ (chartSide s)) (chartPencil s.M (4 - s.E) (chartSide s) w.1 +
          y • pointProj ℝ (chartMid s))) (Real.exp (-(a * s.v))) := fun w hw y hy => by
    rw [hcut hw.1 hy]
    exact hF.exterior w hw y hy
  have hctrsq : tileCtr P 1 = site none (chartMid s) := by
    rw [hmid none (chartMid s) rfl rfl]
    exact hzero.symm
  have hregion : ∀ i, i ∉ ⋃ j, Set.range (site (some j)) → ∀ j, pos j ≠ i := by
    rintro i hi j rfl
    exact hi (Set.mem_iUnion.2 ⟨j, chartMid s, (hposs j).symm⟩)
  have hposI : Function.Injective pos := fun i j hij => Subtype.ext (hinj hij)
  have hcenter : ((π.prod (tileGauss (P * 1))).withDensity g)
      {w | fine_loc site none w ∉ Dom ∩ Sk} ≤ ENNReal.ofReal (Real.exp (-(s.a₀ * s.v))) := by
    refine le_trans (measure_mono ?_) (hbad _ hb1)
    exact fun w (hw : fine_loc site none w ∉ Dom ∩ Sk) => ⟨none, hw⟩
  have hoffp : ∀ (t : {z // z ∈ Q} → ℝ) (w : (Option {z // z ∈ Q} → Υ) × TileField (P * 1)) i,
      i ∉ ⋃ j, Set.range (site (some j)) → fine_map site m (fine_ys t 0) w i =
        w.2 i + Real.sqrt s.M * ∑ j, if pos j = i then t j else 0 := by
    intro t w i hi
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (hregion i hi j), mul_zero, add_zero]
    rcases fine_cases site i with ⟨a, p, rfl⟩ | hi'
    · cases a with
      | none =>
        rw [fine_map_at hs, fine_ys, neg_zero, hMv.zero]
        rfl
      | some j =>
        exact absurd ((Set.mem_iUnion (s := fun j => Set.range (site (some j)))).2 ⟨j, p, rfl⟩) hi
    · exact fine_map_off _ _ hi'
  refine ⟨fine_pin μ site m pos amp g out, ?_⟩
  refine
    { tile := fine_tileLaw hMv hs hsc hr hc hM hp hp' hσ' hΛ' hsΛ hsm hf hR0 hRε.le hKΘ g4 o1 ob o3
        hO (h.meas_dom.inter hF.meas_test) hcenter fun w hw y hy => ?_
      prior := inferInstanceAs (IsProbabilityMeasure π)
      borel := inferInstanceAs (StandardBorelSpace (Option {z // z ∈ Q} → Υ))
      meas_base := g1
      base_le := fun w => (g2 w).trans (ENNReal.ofReal_le_ofReal hΛ1)
      base_mass := g4
      base_core := gC
      meas_pin := ?_
      present := fine_present hMv hs g4 o1 hR0 hO
      amp_eq := rfl
      card_le := ?_
      pos_inj := hposI
      pos_core := fun j => (fine_core (P := P) hN hr).2.1 _
      region_core := ⟨?_, ?_⟩
      pin_off := fun t w i hi => ?_
      net := Or.inr ⟨?_, ?_⟩
      speed := ⟨fun w => ?_, fun w y hy => ?_⟩
      circles := ⟨q, _, _, _, _, _, _, fine_system h hC hF hv hs hq h0
        (fun w => (hΛ w).trans (by linarith)) h1 hret (by rw [hcardT]; exact hT) hC₁ hδε hκ' hsa
        hr0 o1 o4 o5⟩
      compare := ?_
      witness := ?_ }
  · obtain ⟨e1, e2, e3⟩ := hext w hw y hy
    exact ⟨e1, e2, fine_opLe_mono e3 ha0⟩
  · refine (fine_map_meas hMv hs).comp ((fine_ys_meas measurable_fst measurable_const).prodMk
      measurable_snd)
  · refine le_trans (le_of_eq ?_) hQn
    exact congrArg Nat.cast (Fintype.card_coe Q)
  · exact Set.iUnion_subset fun j => by rintro _ ⟨p, rfl⟩; exact hsin _ p
  · intro hmem
    obtain ⟨j, p, hp⟩ := Set.mem_iUnion.1 hmem
    rw [hctrsq] at hp
    have := congrArg Prod.fst (hs (a₁ := (some j, p)) (a₂ := (none, chartMid s)) hp)
    exact Option.some_ne_none j this
  · exact hoffp t w i hi
  · rintro ⟨j, hj⟩
    have h2 : coreSite P j.1 = coreSite P (0 : Site (coreSide s.M)) := hj.trans hzero.symm
    have h3 := (hQ1 j.1 j.2).1
    rw [hinj h2] at h3
    simp [torusDist, cyclicDist] at h3
  · have e : {z : Site (coreSide s.M) | coreSite P z ∈ Set.range pos} = {z | z ∈ Q} := by
      ext z
      constructor
      · rintro ⟨j, hj⟩
        rw [← hinj hj]
        exact j.2
      · exact fun hz => ⟨⟨z, hz⟩, rfl⟩
    exact e ▸ hnet
  · change fine_map site m (fine_ys (fun _ => 0) 0) w = w.2
    rw [fine_ys_zero]
    exact fine_map_zero hMv.zero hs w
  · obtain ⟨v, v1, v2, v3⟩ := fine_speed hMv hs w (hy.trans_lt hRε)
    refine ⟨v, v1, v2.trans hKΘ, fun i hi => v3 i ?_⟩
    rintro p hp rfl
    rw [hsc] at hi
    exact hi (((chartSite_spec hr hc).2.2.2.2 p).1 hp)
  · have : SFinite ((π.prod (tileGauss (P * 1))).withDensity g) := inferInstance
    refine fine_prod_le (hbad _ hb2) fun w hw => ?_
    by_contra hno
    rw [not_or, not_not] at hno
    obtain ⟨hw1, hw2⟩ := hno
    have hw3 : ∀ a, fine_loc site a w.1 ∈ Dom ∩ Sk := fun a => by
      by_contra ha
      exact hw1 ⟨a, ha⟩
    refine hw ?_
    have h2 := fine_pinsOK (s := s) (m := m) (μ := μ) (amp := amp) (g := g) (out := out) hs hadj hsq
      hposs (Real.exp_nonneg (-(a * s.v))) (fun j => amp * w.2 j) w.1 fun j => ?_
    · obtain ⟨k1, k2, k3⟩ := h2
      have k4 : (Fintype.card {z // z ∈ Q} : ℝ) * Real.exp (-(a * s.v)) ≤
          Real.exp (-(a' * s.v)) := by rw [Fintype.card_coe]; exact hcmp
      exact ⟨k1, k2, fun v => (k3 v).trans (mul_le_mul_of_nonneg_right k4 (Real.sqrt_nonneg _))⟩
    · refine hext _ (hw3 (some j)) _ ?_
      rw [abs_neg, abs_mul, abs_of_nonneg hamp0]
      exact (mul_le_of_le_one_right hamp0 (hw2 j)).trans hW
  · have hcl := (fine_good_closed (N := coreSide s.M) (1 / 2) (s.v ^ 6)
      (Real.exp (-(c * s.v ^ (0.005 : ℝ)))) hh).measurableSet.compl
    exact (fine_rotated hinj hq h0 hΛ h1 hr0 hZ hδ0 hcl hwit).trans (ENNReal.ofReal_le_ofReal hδ)

end Assemble

/-! ### The density of the packet -/

section Packet

open Exposure

attribute [local instance] fine_std fine_tileGauss_prob

variable {N r c n P : ℕ} [NeZero N] [NeZero P] {T : Type} [Fintype T] {ctr : T → Site N}

/-- The sites of the squares in the core square. -/
def fine_mask (c n : ℕ) (ctr : T → Site N) : Finset (Site N) :=
  Finset.univ.image fun p : T × Sq n => fine_sq c (ctr p.1) p.2

omit [NeZero N] in
private theorem fine_mask_card : (fine_mask c n ctr).card ≤ Fintype.card T * n ^ 2 := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, sq]

variable {Υ : Type} [MeasurableSpace Υ] {μ : Measure Υ} [IsProbabilityMeasure μ]
  {Ret : Set ((Sq n → ℝ) × Υ)}

/-- The test that the field in the square `a` is retained. -/
def fine_test (c : ℕ) (ctr : T → Site N) (Ret : Set ((Sq n → ℝ) × Υ)) (a : T) :
    Set ((Site N → ℝ) × (T → Υ)) := {w | (w.1 ∘ fine_sq c (ctr a), w.2 a) ∈ Ret}

private theorem fine_test_spec (hs : Function.Injective fun p : T × Sq n =>
      fine_site P c ctr p.1 p.2) (hR : MeasurableSet Ret) {t : ℝ}
    (hd : ((stdGauss (Sq n)).prod μ) Retᶜ ≤ ENNReal.ofReal t) :
    (∀ a, MeasurableSet (fine_test c ctr Ret a)) ∧
      (∀ a X X' Y, (∀ x ∈ fine_mask c n ctr, X x = X' x) →
        ((X, Y) ∈ fine_test c ctr Ret a ↔ (X', Y) ∈ fine_test c ctr Ret a)) ∧
      ∀ a, ((stdGauss (Site N)).prod (Measure.pi fun _ : T => μ)) (fine_test c ctr Ret a)ᶜ ≤
        ENNReal.ofReal t := by
  have hinj : ∀ a, Function.Injective (fine_sq (n := n) c (ctr a)) := fun a p p' h =>
    fine_one_inj hs a (congrArg (coreSite P) h)
  have hmp : ∀ a, MeasurePreserving
      (fun w : (Site N → ℝ) × (T → Υ) => (w.1 ∘ fine_sq (n := n) c (ctr a), w.2 a))
      ((stdGauss (Site N)).prod (Measure.pi fun _ : T => μ)) ((stdGauss (Sq n)).prod μ) :=
    fun a => (fine_marginal (hinj a)).prod (measurePreserving_eval (fun _ : T => μ) a)
  refine ⟨fun a => hR.preimage (hmp a).measurable, fun a X X' Y hX => ?_, fun a => ?_⟩
  · have e : X ∘ fine_sq (n := n) c (ctr a) = X' ∘ fine_sq (n := n) c (ctr a) := funext fun p =>
      hX _ (Finset.mem_image.2 ⟨(a, p), Finset.mem_univ _, rfl⟩)
    change (X ∘ _, Y a) ∈ Ret ↔ (X' ∘ _, Y a) ∈ Ret
    rw [e]
  · refine le_trans (le_of_eq ?_) hd
    exact (hmp a).measure_preimage hR.compl.nullMeasurableSet

/-- The density on the tile of a law on the core that is carried by the tests. -/
private theorem fine_law (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1)
    (htm : ∀ a, MeasurableSet (fine_test c ctr Ret a)) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) {β : Measure ((Site N → ℝ) × (T → Υ))} [IsProbabilityMeasure β]
    (hβ : β ≤ ENNReal.ofReal Λ • (stdGauss (Site N)).prod (Measure.pi fun _ : T => μ))
    {G : (Site N → ℝ) → Prop}
    (hG : ∀ᵐ w ∂β, (∀ a, w ∈ fine_test c ctr Ret a) ∧ G w.1) :
    ∃ q : TileField (P * 1) × (T → Υ) → ℝ, Measurable q ∧ (∀ w, 0 ≤ q w) ∧ (∀ w, q w ≤ Λ) ∧
      ∫ w, q w ∂(tileGauss (P * 1)).prod (Measure.pi fun _ : T => μ) = 1 ∧
      (∀ w, w.swap ∉ fine_dom (fine_site P c ctr) Ret → q w = 0) ∧
      (∀ ℓ x x', (∀ i ∈ tileSquare P 1 r, x i = x' i) → q (x, ℓ) = q (x', ℓ)) ∧
      ∀ᵐ w ∂(tileGauss (P * 1)).prod (Measure.pi fun _ : T => μ),
        q w ≠ 0 → G (w.1 ∘ coreSite P) := by
  obtain ⟨hinj, hsq, -⟩ := fine_core (P := P) hN hr
  have hRm : MeasurableSet {w | ∀ a, w ∈ fine_test (c := c) (ctr := ctr) (Ret := Ret) a} := by
    have e : {w | ∀ a, w ∈ fine_test (c := c) (ctr := ctr) (Ret := Ret) a} =
        ⋂ a, fine_test c ctr Ret a := by ext w; simp
    rw [e]
    exact MeasurableSet.iInter htm
  obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := fine_select (Q := P * 1) hinj hΛ hβ
    (G := fun w => G w.1) (hG.mono fun w hw => hw.2) hRm (hG.mono fun w hw => hw.1)
  refine ⟨q, q1, q2, q3, q4, fun w hw => q5 w hw, fun ℓ x x' hx => q6 ℓ x x' ?_, q7⟩
  rintro _ ⟨z, rfl⟩
  exact hx _ (hsq z)

end Packet

/-! ### Large values of the scale -/

section Numerics

open Filter Topology

/-- The angle of the smoothing. -/
private theorem fine_angle {t : ℝ} (ht : 0 ≤ t) : Real.arccos (Real.exp (-t)) ^ 2 ≤ 8 * t := by
  set θ := Real.arccos (Real.exp (-t)) with hθ
  have h0 : 0 ≤ θ := Real.arccos_nonneg _
  have h1 : θ ≤ Real.pi := Real.arccos_le_pi _
  have h2 : Real.cos θ = Real.exp (-t) := Real.cos_arccos
    (by linarith [Real.exp_pos (-t)]) (Real.exp_le_one_iff.2 (by linarith))
  have h3 : Real.cos θ ≤ 1 - 2 / Real.pi ^ 2 * θ ^ 2 := by
    have k1 := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith) (by linarith)
    have k2 := Real.cos_sq' (θ / 2)
    have k3 := Real.cos_sq (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at k3
    have k4 := pow_le_pow_left₀ (by have := Real.pi_pos; positivity) k1 2
    have k5 : (2 / Real.pi * (θ / 2)) ^ 2 = 1 / Real.pi ^ 2 * θ ^ 2 := by ring
    have k6 : 2 / Real.pi ^ 2 * θ ^ 2 = 2 * (1 / Real.pi ^ 2 * θ ^ 2) := by ring
    linarith
  have h4 := Real.add_one_le_exp (-t)
  have h5 : 2 / Real.pi ^ 2 * θ ^ 2 ≤ t := by linarith
  have h6 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have h7 : 2 / 16 * θ ^ 2 ≤ 2 / Real.pi ^ 2 * θ ^ 2 := by
    have := Real.pi_pos
    gcongr
  linarith

private theorem fine_ev_angle (C₁ : ℝ) : ∀ᶠ u : ℝ in atTop,
    Real.arccos (Real.exp (-Exposure.expR u)) ≤ (u ^ (-C₁)) ^ 2 := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * C₁) 1 one_pos).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 0.4 by norm_num))
  filter_upwards [h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)),
    eventually_gt_atTop 0] with u hu hu0
  have h2 := fine_angle (Real.exp_pos (-u ^ (0.4 : ℝ))).le
  have h3 : 0 < u ^ (-C₁) := Real.rpow_pos_of_pos hu0 _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine h2.trans ?_
  have e1 : (u ^ (0.4 : ℝ)) ^ (10 * C₁) = u ^ (4 * C₁) := by
    rw [← Real.rpow_mul hu0.le]; ring_nf
  have e2 : ((u ^ (-C₁)) ^ 2) ^ 2 * u ^ (4 * C₁) = 1 := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
    push_cast
    ring_nf
    exact Real.rpow_zero _
  simp only [Function.comp_apply, e1, neg_mul, one_mul] at hu
  have h4 : 0 < u ^ (4 * C₁) := Real.rpow_pos_of_pos hu0 _
  refine le_of_mul_le_mul_right ?_ h4
  rw [e2]
  linarith

private theorem fine_ev_poly (K : ℝ) : ∀ᶠ u : ℝ in atTop, K * u ^ 41 ≤ Real.exp u := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 41).const_mul K
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds one_pos)] with u hu
  have h2 := mul_le_mul_of_nonneg_right hu (Real.exp_pos u).le
  rwa [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h2

private theorem fine_ev_dens (K : ℝ) : ∀ᶠ u : ℝ in atTop,
    1 + K * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ))) ≤
      u ^ (0.85 : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.005 by norm_num)).bound one_pos
  filter_upwards [h1, eventually_ge_atTop 1, (tendsto_rpow_atTop
    (show (0 : ℝ) < 0.034 by norm_num)).eventually_ge_atTop (1 + 4 * |K|)] with u h1 h2 h3
  have hu : 0 < u := by linarith
  have hlog : Real.log u ≤ u ^ (0.005 : ℝ) := by
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)] at h1
    exact (le_abs_self _).trans h1
  have hp : 1 ≤ u ^ (0.816 : ℝ) := Real.one_le_rpow h2 (by norm_num)
  have h4 : u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ)) ≤ 2 * u ^ (0.816 : ℝ) := by
    calc u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ))
        ≤ u ^ (0.75 : ℝ) * (u ^ (0.005 : ℝ) + u ^ (0.005 : ℝ)) := by gcongr
      _ = 2 * u ^ (0.755 : ℝ) := by
        rw [← two_mul, mul_left_comm, ← Real.rpow_add hu]; norm_num
      _ ≤ 2 * u ^ (0.816 : ℝ) := by
        gcongr
        norm_num
  have h5 : 0 ≤ u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg hu.le _)
      (add_nonneg (Real.log_nonneg h2) (Real.rpow_nonneg hu.le _))
  calc _ ≤ 1 + |K| * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ))) := by
        have := mul_le_mul_of_nonneg_right (le_abs_self K) (show 0 ≤ 1 + u ^ (0.816 : ℝ) +
          u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ)) by linarith)
        linarith
    _ ≤ u ^ (0.816 : ℝ) + |K| * (4 * u ^ (0.816 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (show 1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) *
          (Real.log u + u ^ (0.005 : ℝ)) ≤ 4 * u ^ (0.816 : ℝ) by linarith) (abs_nonneg K)
        linarith
    _ = (1 + 4 * |K|) * u ^ (0.816 : ℝ) := by ring
    _ ≤ u ^ (0.034 : ℝ) * u ^ (0.816 : ℝ) := by gcongr
    _ = u ^ (0.85 : ℝ) := by rw [← Real.rpow_add hu]; norm_num

private theorem fine_ev_gap {η : ℝ} (hη : 0 < η) : ∀ᶠ u : ℝ in atTop,
    1 + u ^ (0.85 : ℝ) ≤ η * u ^ (9 / 10 : ℝ) ∧ 2 ≤ u ^ (9 / 10 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop
    (show (0 : ℝ) < 0.05 by norm_num)).eventually_ge_atTop (2 / η), (tendsto_rpow_atTop
    (show (0 : ℝ) < 9 / 10 by norm_num)).eventually_ge_atTop 2] with u h1 h2 h3
  refine ⟨?_, h3⟩
  have hu : 0 < u := by linarith
  have h4 : 1 ≤ u ^ (0.85 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  calc 1 + u ^ (0.85 : ℝ) ≤ η * (2 / η) * u ^ (0.85 : ℝ) := by
        rw [mul_div_cancel₀ _ hη.ne']; linarith
    _ ≤ η * u ^ (0.05 : ℝ) * u ^ (0.85 : ℝ) := by gcongr
    _ = η * u ^ (9 / 10 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hu]; norm_num

end Numerics

section Threshold

open Filter Topology

private theorem fine_num_pow {C C₁' Cn CΘ C₀ W u : ℝ} (h1 : 42 ≤ Cn) (h2 : C ≤ CΘ)
    (h3 : 2 * C + 4 ≤ C₀) (h4 : C + C₁' + 43 ≤ C₀) (h5 : 2 * C + 4 ≤ W) (h6 : C + C₁' + 43 ≤ W)
    (hu : 1157 ≤ u) :
    u ^ C ≤ u ^ CΘ ∧ u ^ 3 * u ^ (-C₀) < u ^ (-(2 * C)) ∧ u ^ (-W) ≤ u ^ (-(2 * C)) ∧
      1156 * u ^ (41 : ℝ) ≤ u ^ Cn ∧
      1156 * u ^ (41 : ℝ) * (u ^ C * u ^ (-W)) + u ^ C * (u ^ 3 * u ^ (-C₀)) ≤
        u ^ (-C₁') / 100 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have e3 : u ^ 3 = u ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  refine ⟨Real.rpow_le_rpow_of_exponent_le hu1 h2, ?_,
    Real.rpow_le_rpow_of_exponent_le hu1 (by linarith), ?_, ?_⟩
  · rw [e3, ← Real.rpow_add hu0]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  · calc 1156 * u ^ (41 : ℝ) ≤ u ^ (1 : ℝ) * u ^ (41 : ℝ) := by
          rw [Real.rpow_one]; gcongr; linarith
      _ = u ^ (42 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
      _ ≤ u ^ Cn := Real.rpow_le_rpow_of_exponent_le hu1 h1
  · have k1 : u ^ (41 : ℝ) * (u ^ C * u ^ (-W)) ≤ u ^ (-C₁' - 2) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have k2 : u ^ C * (u ^ 3 * u ^ (-C₀)) ≤ u ^ (-C₁' - 2) := by
      rw [e3, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have k3 : u ^ (-C₁' - 2) * u ^ 2 = u ^ (-C₁') := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu0]; norm_num
    have k4 : 0 < u ^ (-C₁' - 2) := Real.rpow_pos_of_pos hu0 _
    have k5 : (115700 : ℝ) ≤ u ^ 2 := by nlinarith
    have k6 := mul_le_mul_of_nonneg_left k5 k4.le
    rw [k3] at k6
    linarith

private theorem fine_num_exp {C₁ C₁' Cp Cl η a a' D' : ℝ} (hC : 0 ≤ C₁') (hη : 0 < η)
    (hη' : η ≤ 1 / 2) (ha' : a' + 1 ≤ a) (ha : 0 < a) : ∃ U : ℝ, 1157 ≤ U ∧ ∀ u : ℝ, U ≤ u →
    Real.arccos (Real.exp (-Exposure.expR u)) ≤ (u ^ (-C₁)) ^ 2 ∧
    (1156 * u ^ (41 : ℝ) + 1) * Real.exp (-(3 * u ^ 2)) ≤ Real.exp (-(2 * u ^ 2)) ∧
    (1156 * u ^ (41 : ℝ) + 1) * Real.exp (-(3 * u ^ 2)) ≤ 1 / 2 ∧
    2 * Real.exp (Cl * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) *
      (Real.log u + u ^ (0.005 : ℝ)))) ≤ Real.exp (u ^ (0.85 : ℝ)) ∧
    Real.exp (u ^ (-C₁') / 100) * (2 * Real.exp (Cl * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) *
      (Real.log u + u ^ (0.005 : ℝ))))) ≤ Real.exp (η * u ^ (9 / 10 : ℝ)) ∧
    2 * Real.exp (Cl * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ)))) *
      ((1156 * u ^ (41 : ℝ) + 1) * (Cp * Real.exp (-(accA a * u)))) ≤ Real.exp (-(a * u)) ∧
    1156 * u ^ (41 : ℝ) * Real.exp (-(a * u)) ≤ Real.exp (-(a' * u)) ∧
    2 * Real.exp (-((D' + 1) * u)) ≤ Real.exp (-(D' * u)) ∧
    Real.exp (-u ^ (9 / 10 : ℝ)) * Real.exp (η * u ^ (9 / 10 : ℝ)) ≤ 1 / 2 := by
  have h1 := (fine_ev_angle C₁).and ((fine_ev_poly (1157 * (|Cp| + 1))).and
    ((fine_ev_dens Cl).and ((fine_ev_gap hη).and (eventually_ge_atTop 1157))))
  obtain ⟨U, hU⟩ := eventually_atTop.1 h1
  refine ⟨max U 1157, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨k1, k2, k3, ⟨k4, k5⟩, k6⟩ := hU u ((le_max_left _ _).trans hu)
  set Y := Real.exp (Cl * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) *
    (Real.log u + u ^ (0.005 : ℝ)))) with hY
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hY0 : 0 < Y := Real.exp_pos _
  have e41 : u ^ (41 : ℝ) = u ^ 41 := by rw [← Real.rpow_natCast]; norm_num
  rw [e41]
  have h41 : (1 : ℝ) ≤ u ^ 41 := one_le_pow₀ hu1
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hcp := abs_nonneg Cp
  have hpoly : (1156 * u ^ 41 + 1) * (|Cp| + 1) ≤ Real.exp u := by
    refine le_trans ?_ k2
    have := mul_le_mul_of_nonneg_right (show 1156 * u ^ 41 + 1 ≤ 1157 * u ^ 41 by linarith)
      (show 0 ≤ |Cp| + 1 by linarith)
    linarith
  have hpoly1 : 1156 * u ^ 41 + 1 ≤ Real.exp u := by
    refine le_trans ?_ hpoly
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hsq : u ≤ u ^ 2 := by nlinarith
  have hT : (1156 * u ^ 41 + 1) * Real.exp (-(3 * u ^ 2)) ≤ Real.exp (-(2 * u ^ 2)) := by
    calc _ ≤ Real.exp (u ^ 2) * Real.exp (-(3 * u ^ 2)) := by
          gcongr
          exact hpoly1.trans (Real.exp_le_exp.2 hsq)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos hexp2
  have hY1 : 2 * Y ≤ Real.exp (u ^ (0.85 : ℝ)) := by
    calc 2 * Y ≤ Real.exp 1 * Y := by gcongr
      _ = Real.exp (1 + Cl * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) *
        (Real.log u + u ^ (0.005 : ℝ)))) := by rw [hY, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 k3
  refine ⟨k1, hT, hT.trans (le_trans (Real.exp_le_exp.2 ?_) hhalf), hY1, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · refine le_trans (mul_le_mul_of_nonneg_left hY1 (Real.exp_nonneg _)) ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 (le_trans ?_ k4)
    have : u ^ (-C₁') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
    linarith
  · have h85 : u ^ (0.85 : ℝ) ≤ u := by
      conv_rhs => rw [← Real.rpow_one u]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have hE := Real.exp_pos (-(accA a * u))
    calc 2 * Y * ((1156 * u ^ 41 + 1) * (Cp * Real.exp (-(accA a * u))))
        ≤ 2 * Y * ((1156 * u ^ 41 + 1) * ((|Cp| + 1) * Real.exp (-(accA a * u)))) := by
          gcongr
          linarith [le_abs_self Cp]
      _ = 2 * Y * ((1156 * u ^ 41 + 1) * (|Cp| + 1)) * Real.exp (-(accA a * u)) := by ring
      _ ≤ Real.exp u * Real.exp u * Real.exp (-(accA a * u)) := by
          gcongr
          exact hY1.trans (Real.exp_le_exp.2 h85)
      _ = Real.exp (2 * u - accA a * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have : 0 < a * u := mul_pos ha hu0
          unfold accA
          linarith
  · calc 1156 * u ^ 41 * Real.exp (-(a * u)) ≤ Real.exp u * Real.exp (-(a * u)) := by
          gcongr
          linarith
      _ = Real.exp (-((a - 1) * u)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg
          (mul_le_mul_of_nonneg_right (by linarith) hu0.le))
  · calc 2 * Real.exp (-((D' + 1) * u)) ≤ Real.exp u * Real.exp (-((D' + 1) * u)) := by
          gcongr
          exact hexp2.trans (Real.exp_le_exp.2 hu1)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans hhalf
    have := mul_le_mul_of_nonneg_right hη' (show 0 ≤ u ^ (9 / 10 : ℝ) by linarith)
    linarith

/-- The room for the core in a tile of side about `100 √M`. -/
private theorem fine_room {M x : ℝ} {P n₀ : ℕ} (hM : 1 ≤ M) (hP : IsPitch M P) (hx : x ≤ 1 / 2)
    (hn : (n₀ : ℝ) ≤ Real.sqrt M * x) :
    (⌈8 * Real.sqrt M⌉₊ + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + ⌈8 * Real.sqrt M⌉₊ + 2 ≤ P * 1) ∧
      16 * n₀ ≤ ⌈8 * Real.sqrt M⌉₊ := by
  have hy : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM
  obtain ⟨⟨k, hk⟩, hP⟩ := hP
  have h1 := (abs_le.1 hP).1
  have h2 := (Nat.ceil_lt_add_one (show 0 ≤ 8 * Real.sqrt M by positivity)).le
  have h3 := Nat.le_ceil (8 * Real.sqrt M)
  have h4 : (P : ℝ) = 2 * k := by rw [hk]; push_cast; ring
  have h5 : ⌈8 * Real.sqrt M⌉₊ + 2 ≤ k := by
    have : ((⌈8 * Real.sqrt M⌉₊ + 2 : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  refine ⟨by omega, ?_⟩
  have h6 : (n₀ : ℝ) ≤ Real.sqrt M * (1 / 2) :=
    hn.trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))
  have h7 : ((16 * n₀ : ℕ) : ℝ) ≤ ⌈8 * Real.sqrt M⌉₊ := by push_cast; linarith
  exact_mod_cast h7

/-- The scale `u_E` near the edge. -/
private theorem fine_scale {M E K : ℝ} (hM : 1 < M) (hE : 0 ≤ E) (hE' : E ≤ 4)
    (hK : 4 * Real.pi * K ≤ edgeScale M E) :
    K ≤ edgeU M E ∧ Real.log M ≤ 13 * edgeU M E ∧ |4 - E| * M ≤ 2 * edgeU M E := by
  have hl : 0 < Real.log M := Real.log_pos hM
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
  have h1 : 0 ≤ M * (4 - E) := mul_nonneg (by linarith) (by linarith)
  have h2 : 4 * Real.pi * edgeU M E = 4 * Real.pi * (M * (4 - E)) + Real.log M := by
    rw [edgeU, abs_of_nonneg hE]; field_simp
  have h3 : edgeScale M E = M * (4 - E) + Real.log M := by rw [edgeScale, abs_of_nonneg hE]
  have h5 : M * (4 - E) ≤ 4 * Real.pi * (M * (4 - E)) :=
    le_mul_of_one_le_left h1 (by linarith)
  have h6 : 0 ≤ 4 * Real.pi * (M * (4 - E)) := by positivity
  have h7 : 0 < edgeU M E := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * Real.pi by positivity) (not_lt.1 hc)
    linarith
  refine ⟨le_of_mul_le_mul_left (by linarith) (show 0 < 4 * Real.pi by positivity), ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hπ4 h7.le
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ 4 - E), mul_comm]
    have h8 : M * (4 - E) ≤ edgeU M E := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 4 * Real.pi by positivity)
      linarith
    linarith

end Threshold

/-- §§45, 46 in the fine regime. -/
theorem pinned_fine : PinnedTileExists TileScale.IsFine := by
  obtain ⟨d₁, cp, Cl, hd₁, hcp, hCl, HL⟩ := packet_law
  obtain ⟨d₂, hd₂, HR⟩ := packet_rotated
  obtain ⟨u₁, HL⟩ := HL 1157 (by norm_num)
  refine ⟨min (min d₁ d₂) (1 / 5), cp / 2, lt_min (lt_min hd₁ hd₂) (by norm_num),
    (min_le_right _ _).trans (by norm_num), by linarith,
    fun c D' η a₀ a' _ hc' hη hη' ha₀ ha' => ?_⟩
  obtain ⟨u₂, HR⟩ := HR cp (D' + 1) hcp
  obtain ⟨a, haa₀, haa', haD⟩ : ∃ a : ℝ, a₀ + 1 ≤ a ∧ a' + 1 ≤ a ∧ D' + 1 ≤ a :=
    ⟨max (max a₀ a') D' + 1, by gcongr; exact (le_max_left _ _).trans (le_max_left _ _),
      by gcongr; exact (le_max_right _ _).trans (le_max_left _ _),
      by gcongr; exact le_max_right _ _⟩
  obtain ⟨B₁, HC⟩ := pr_chart a (by linarith)
  refine ⟨max B₁ 4, lt_max_of_lt_right (by norm_num), fun Bch hB => ?_⟩
  have hB4 : 4 ≤ Bch := (le_max_right _ _).trans hB
  obtain ⟨C, C₁, Cr, Cp, u₃, -, HC⟩ := HC Bch 201 ((le_max_left _ _).trans hB) (by norm_num)
  refine ⟨max C₁ 1, lt_max_of_lt_right one_pos, fun C₁' hC₁' => ?_⟩
  have hC₁ : C₁ ≤ C₁' := (le_max_left _ _).trans hC₁'
  have hC₁0 : 0 ≤ C₁' := zero_le_one.trans ((le_max_right _ _).trans hC₁')
  refine ⟨max 42 (max C (max (2 * C + 4) (C + C₁' + 43))), lt_max_of_lt_left (by norm_num),
    fun Cn CΘ C₀ W h1 h2 h3 h4 => ?_⟩
  simp only [max_le_iff] at h1 h2 h3 h4
  obtain ⟨U, hU1, hU⟩ := fine_num_exp (C₁ := C₁) (Cp := Cp) (Cl := Cl) (D' := D') hC₁0 hη hη' haa'
    (by linarith)
  refine ⟨4 * Real.pi * max U (max u₁ (max u₂ u₃)), fun M E hM hE hE' hK P _ hP hreg => ?_⟩
  have hd15 : 4 - E ≤ 1 / 5 := by linarith [min_le_right (min d₁ d₂) (1 / 5)]
  have hd12 : 4 - E ≤ d₁ ∧ 4 - E ≤ d₂ := by
    have := min_le_left (min d₁ d₂) (1 / 5)
    exact ⟨by linarith [min_le_left d₁ d₂], by linarith [min_le_right d₁ d₂]⟩
  obtain ⟨hu, hl, hd⟩ := fine_scale hM (by linarith) hE' hK
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hu1, hu2, hu3⟩ := hu
  have hu57 : 1157 ≤ edgeU M E := hU1.trans hu0
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hU _ hu0
  obtain ⟨p1, p2, p3, p4, p5⟩ := fine_num_pow h1.1 h2.2.1 h3.2.2.1 h3.2.2.2 h4.2.2.1 h4.2.2.2 hu57
  set s := edgeTile M E η a₀ Bch CΘ C₀ with hs
  have e4 : 4 - (4 - s.E) = s.E := by ring
  have hv : 0 < s.v := by change 0 < edgeU M E; linarith
  have hPar := chartPar_of_isFine (Cr := Cr) hreg hv (show u₃ ≤ s.v from hu3) hM.le hl hd
  have hn := hPar.fine
  have hn' : (s.chartN : ℝ) ≤ Real.sqrt M * edgeU M E ^ (-(24 * Bch)) := by
    rw [hPar.side]
    exact Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hv.le _))
  have hx : edgeU M E ^ (-(24 * Bch)) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ edgeU M E)
      (show -(24 * Bch) ≤ -1 by linarith)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith)
  obtain ⟨hr, hc16⟩ := fine_room hM.le hP hx hn'
  have hcen : IsCenter (chartMid s) := (chartSite_spec (b := P) (q := 1) hr hc16).2.2.2.1
  obtain ⟨Dom, Ret, Sk, b, Φ, τ, J, DomC, bC, Ψ, Λ, hmap, hcx, hfn⟩ := HC _ _ _ _ _ _ hPar _ hcen
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ : ∃ Q : Finset (Site (coreSide s.M)),
      IsCellNet s.M (4 - s.E) (s.v ^ (-20 : ℝ)) {z | z ∈ Q} ∧
      (Q.card : ℝ) ≤ 1156 * edgeU M E ^ (41 : ℝ) ∧
      packH s.M (4 - s.E) ^ 2 * ((Q.card + 1) * (32 * s.chartN + 1) ^ 2) ≤
        edgeU s.M s.E ^ (-60 : ℝ) ∧
      (∀ z ∈ Q, 32 * s.chartN + 1 < torusDist z 0 ∧
        torusDist z 0 + 16 * s.chartN + 1 ≤ s.rc) ∧
      ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → 32 * s.chartN + 1 < torusDist z z' :=
    fine_places hB4 hM (show 3 ≤ E by linarith) (show 1024 ≤ edgeU M E by linarith) hn hn'
  obtain ⟨hN, hctr, hsep⟩ := fine_sites (s := s) rfl hc16 q4 q5
  have hside : chartSide s = 2 * (16 * s.chartN) + 1 := by unfold chartSide; omega
  obtain ⟨hinj, -⟩ := fine_site_spec (P := P) (n := chartSide s) hN hside hr hctr hsep
  have : IsProbabilityMeasure (stdGauss (Bd (chartSide s) ×
    Fin (min ⌈Cr * s.v ^ 3⌉₊ (4 * chartSide s)))) := fine_std _
  -- the packet
  have h200 : edgeU M E ^ (-201 : ℝ) ≤ edgeU M E ^ (-200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  obtain ⟨t1, t2, t3⟩ := fine_test_spec (P := P) hinj hmap.meas_ret
    (hmap.discard.trans (ENNReal.ofReal_le_ofReal h200))
  have hcardT : (Fintype.card (Option {z // z ∈ Q}) : ℝ) = Q.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
    push_cast
    rfl
  have h41 : 1 ≤ edgeU M E ^ (41 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hmask : packH s.M (4 - s.E) ^ 2 *
      (fine_mask (16 * s.chartN) (chartSide s) (fine_ctr Q)).card ≤ edgeU s.M s.E ^ (-60 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) q3
    have k1 : ((fine_mask (16 * s.chartN) (chartSide s) (fine_ctr Q)).card : ℝ) ≤
        ((Fintype.card (Option {z // z ∈ Q}) * chartSide s ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.2 fine_mask_card
    refine k1.trans (le_of_eq ?_)
    rw [Nat.cast_mul, hcardT, Nat.cast_pow, chartSide]
    push_cast
    ring
  have hcard2 : (Fintype.card (Option {z // z ∈ Q}) : ℝ) ≤ 1157 * edgeU s.M s.E ^ (41 : ℝ) := by
    rw [hcardT]
    change (Q.card : ℝ) + 1 ≤ 1157 * edgeU M E ^ (41 : ℝ)
    linarith
  have HL := HL s.M (4 - s.E) hM.le (sub_nonneg.2 hE') hd12.1
  have HR := HR s.M (4 - s.E) hM.le (sub_nonneg.2 hE') hd12.2
  simp only [e4] at HL HR
  obtain ⟨β, hβ, hβle, hβae⟩ := HL hu1 _ hmask _ _ _ _ hcard2 t1 t2 t3
  obtain ⟨q, w1, w2, w3, w4, w5, w6, w7⟩ := fine_law (P := P)
    (G := fun X => FormOK (3 / 4) (edgeU s.M s.E ^ 6 / 2) s.M (4 - s.E) X ∧
      ∃ ψ, IsWitness (Real.exp (-(cp * edgeU s.M s.E ^ (0.005 : ℝ)))) s.M (4 - s.E) X ψ) hN hr t1
    (Real.exp_nonneg _) hβle (hβae.mono fun w hw => ⟨hw.1, hw.2.2⟩)
  have hQ1 : ((Q.card : ℝ) + 1) ≤ 1156 * edgeU M E ^ (41 : ℝ) + 1 := by linarith
  have hw0 : 0 ≤ edgeU M E ^ C * edgeU M E ^ (-W) :=
    mul_nonneg (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg hv.le _)
  have hCp : ∀ t, Real.exp (-(a * edgeU M E)) ≤ t →
      2 * Real.exp (Cl * (1 + edgeU M E ^ (0.816 : ℝ) + edgeU M E ^ (0.75 : ℝ) *
        (Real.log (edgeU M E) + edgeU M E ^ (0.005 : ℝ)))) *
        ((Q.card + 1) * (Cp * Real.exp (-(accA a * edgeU M E)))) ≤ t := by
    intro t ht
    have hY := Real.exp_nonneg (Cl * (1 + edgeU M E ^ (0.816 : ℝ) + edgeU M E ^ (0.75 : ℝ) *
      (Real.log (edgeU M E) + edgeU M E ^ (0.005 : ℝ))))
    rcases le_total 0 (Cp * Real.exp (-(accA a * edgeU M E))) with h0 | h0
    · refine le_trans ?_ (n6.trans ht)
      gcongr
    · refine le_trans ?_ ((Real.exp_nonneg _).trans ht)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)
  have hexp : ∀ x, x ≤ a → Real.exp (-(a * edgeU M E)) ≤ Real.exp (-(x * edgeU M E)) := fun x hx =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hx hv.le))
  refine fine_isPinned (s := s) (Λq := _) (δ := Real.exp (-((D' + 1) * edgeU M E))) hmap hcx hfn
    (show 1 ≤ edgeU M E by linarith) rfl hr hc16 (zero_lt_one.trans hM) (Real.exp_pos _) rfl rfl rfl
    n9 hreg (mul_nonneg (pow_nonneg hv.le _) (Real.rpow_nonneg hv.le _)) p2 p1
    (show a₀ ≤ a by linarith) ?_ q1 q4 q5 (q2.trans p4) p3 ?_ ?_ n1 hC₁ ?_ (Real.exp_nonneg _) n4 n5
    (hCp _ (hexp _ (show a₀ ≤ a by linarith))) (hCp _ (hexp _ (by linarith))) ?_ w1 w2 w3 w4 w5 w6
    (Real.exp_nonneg _) n8 ?_
  · refine Real.sqrt_pos.2 (div_pos ?_ (zero_lt_one.trans hM))
    change 0 < edgeU s.M (4 - (4 - s.E))
    rw [e4]
    exact hv
  · exact (mul_le_mul_of_nonneg_right hQ1 (Real.exp_nonneg _)).trans n2
  · exact (mul_le_mul_of_nonneg_right hQ1 (Real.exp_nonneg _)).trans n3
  · refine le_trans ?_ p5
    exact add_le_add (mul_le_mul_of_nonneg_right q2 hw0) le_rfl
  · exact (mul_le_mul_of_nonneg_right q2 (Real.exp_nonneg _)).trans n7
  · filter_upwards [w7] with w hw hqw
    obtain ⟨k1, ψ, k2⟩ := hw hqw
    refine le_trans (measure_mono ?_) (HR hu2 _ ψ k1 k2)
    intro X hX hgood
    refine hX ?_
    obtain ⟨g1, g2, g3, g4, g5⟩ := hgood
    refine ⟨ψ, g1, g2, g3, g4, fun f hf => (g5 f hf).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hv.le _)

end AndersonEdge
