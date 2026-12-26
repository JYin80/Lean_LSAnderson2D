module

public import Anderson2D.Flow.Entrance
public import AndersonEdge.Lift.Map

/-!
# The form of the lifted weights

§23.3 [sub:warm-lift-3], current tests: (23.17) [eq:G56] for the pair form, the same decomposition
for the cell form of a union lift, and the cell form under a small change of the masses.
-/

@[expose] public section

open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The mean `g_a = N_a⁻¹∑_{a(x) = a}f_x` over a fiber, before (23.17) [eq:G56]. -/
def fibreMean {l l' : ℕ} [NeZero l] (a₀ : ZMod l → ZMod l') (f : Site l → ℝ) (b : Site l') : ℝ :=
  (∑ x with fibreSite a₀ x = b, f x) / fibreCard a₀ b

/-! ### Sums over fibers -/

/-- The fiber of `b` has `N_b` sites. -/
private lemma formAlg_card {l l' : ℕ} [NeZero l] (a₀ : ZMod l → ZMod l') (b : Site l') :
    (Finset.univ.filter fun x : Site l => fibreSite a₀ x = b).card = fibreCard a₀ b := by
  unfold fibreCard
  rfl

/-- Over a surjective map every fiber count is positive. -/
private lemma formAlg_card_pos {l l' : ℕ} [NeZero l] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) (b : Site l') : (0 : ℝ) < fibreCard a₀ b := by
  obtain ⟨s, hs⟩ := ha b.1
  obtain ⟨t, ht⟩ := ha b.2
  have h : 0 < fibreCard a₀ b := by
    rw [← formAlg_card]
    exact Finset.card_pos.2 ⟨(s, t), Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext hs ht⟩⟩
  exact_mod_cast h

/-- The deviations from the fiber mean sum to zero on each fiber. -/
private lemma formAlg_sum_dev {l l' : ℕ} [NeZero l] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) (f : Site l → ℝ) (b : Site l') :
    ∑ x with fibreSite a₀ x = b, (f x - fibreMean a₀ f b) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, formAlg_card, fibreMean,
    mul_div_cancel₀ _ (formAlg_card_pos ha b).ne', sub_self]

/-- A sum over the fine sites is the sum over the fibers. -/
private lemma formAlg_fibres {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    (F : Site l' → Site l → ℝ) :
    ∑ x, F (fibreSite a₀ x) x = ∑ b, ∑ x with fibreSite a₀ x = b, F b x := by
  rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀) fun x => F (fibreSite a₀ x) x]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2]

/-- The squared distance to a constant splits at a point where the deviations sum to zero. -/
private lemma formAlg_shift {α : Type*} (s : Finset α) (f : α → ℝ) (p q : ℝ)
    (hp : ∑ x ∈ s, (f x - p) = 0) :
    ∑ x ∈ s, (f x - q) ^ 2 = (∑ x ∈ s, (f x - p) ^ 2) + s.card * (p - q) ^ 2 := by
  have e : ∀ x, (f x - q) ^ 2 = (f x - p) ^ 2 + 2 * (p - q) * (f x - p) + (p - q) ^ 2 :=
    fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- The pair sum of squared differences over two sets with means `p` and `q`. -/
private lemma formAlg_block {α β : Type*} (s : Finset α) (t : Finset β) (f : α → ℝ) (g : β → ℝ)
    (p q : ℝ) (hs : ∑ x ∈ s, (f x - p) = 0) (ht : ∑ y ∈ t, (g y - q) = 0) :
    ∑ x ∈ s, ∑ y ∈ t, (f x - g y) ^ 2 =
      t.card * (∑ x ∈ s, (f x - p) ^ 2) + s.card * t.card * (p - q) ^ 2 +
        s.card * ∑ y ∈ t, (g y - q) ^ 2 := by
  have inner : ∀ x, ∑ y ∈ t, (f x - g y) ^ 2 =
      (∑ y ∈ t, (g y - q) ^ 2) + t.card * (f x - q) ^ 2 := fun x => by
    rw [Finset.sum_congr rfl fun y _ => sub_sq_comm (f x) (g y), formAlg_shift t g q (f x) ht,
      sub_sq_comm q]
  rw [Finset.sum_congr rfl fun x _ => inner x, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, formAlg_shift s f p q hs]
  ring

/-! ### The pair form -/

/-- (23.17) [eq:G56]: for symmetric weights `w'` with row sums `c'` the pair form of the lifted
weights `w'_{a(x)a(y)}/(N_{a(x)}N_{a(y)})` is the weighted deviation inside the fibers, with
coefficient one, plus the pair form of `w'` on the fiber means. -/
theorem form_decomp {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) {w : Site l' → Site l' → ℝ} {c' : Site l' → ℝ}
    (hw : ∀ a b, w a b = w b a) (hs : ∀ a, ∑ b, w a b = c' a) (f : Site l → ℝ) :
    1 / 2 * (∑ x, ∑ y, w (fibreSite a₀ x) (fibreSite a₀ y) /
        (fibreCard a₀ (fibreSite a₀ x) * fibreCard a₀ (fibreSite a₀ y)) * (f x - f y) ^ 2) =
      (∑ x, c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x) *
        (f x - fibreMean a₀ f (fibreSite a₀ x)) ^ 2) +
      1 / 2 * ∑ a, ∑ b, w a b * (fibreMean a₀ f a - fibreMean a₀ f b) ^ 2 := by
  obtain ⟨V, hV⟩ : ∃ V : Site l' → ℝ,
      ∀ b, V b = ∑ x with fibreSite a₀ x = b, (f x - fibreMean a₀ f b) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have N0 : ∀ b, (fibreCard a₀ b : ℝ) ≠ 0 := fun b => (formAlg_card_pos ha b).ne'
  have pair : (∑ x, ∑ y, w (fibreSite a₀ x) (fibreSite a₀ y) /
        (fibreCard a₀ (fibreSite a₀ x) * fibreCard a₀ (fibreSite a₀ y)) * (f x - f y) ^ 2) =
      ∑ a, ∑ b, w a b / (fibreCard a₀ a * fibreCard a₀ b) *
        ∑ x with fibreSite a₀ x = a, ∑ y with fibreSite a₀ y = b, (f x - f y) ^ 2 := by
    rw [formAlg_fibres a₀ fun a x => ∑ y, w a (fibreSite a₀ y) /
      (fibreCard a₀ a * fibreCard a₀ (fibreSite a₀ y)) * (f x - f y) ^ 2]
    refine Finset.sum_congr rfl fun a _ => ?_
    have row : ∀ x : Site l, (∑ y, w a (fibreSite a₀ y) /
          (fibreCard a₀ a * fibreCard a₀ (fibreSite a₀ y)) * (f x - f y) ^ 2) =
        ∑ b, w a b / (fibreCard a₀ a * fibreCard a₀ b) *
          ∑ y with fibreSite a₀ y = b, (f x - f y) ^ 2 := fun x => by
      rw [formAlg_fibres a₀ fun b y => w a b / (fibreCard a₀ a * fibreCard a₀ b) *
        (f x - f y) ^ 2]
      simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => row x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  have block : ∀ a b, w a b / (fibreCard a₀ a * fibreCard a₀ b) *
        (∑ x with fibreSite a₀ x = a, ∑ y with fibreSite a₀ y = b, (f x - f y) ^ 2) =
      w a b * (V a / fibreCard a₀ a) + w a b * (fibreMean a₀ f a - fibreMean a₀ f b) ^ 2 +
        w a b * (V b / fibreCard a₀ b) := fun a b => by
    rw [formAlg_block _ _ f f _ _ (formAlg_sum_dev ha f a) (formAlg_sum_dev ha f b),
      formAlg_card, formAlg_card, ← hV, ← hV]
    have := N0 a
    have := N0 b
    field_simp
  have rows : ∑ a, ∑ b, w a b * (V a / fibreCard a₀ a) =
      ∑ a, c' a * (V a / fibreCard a₀ a) :=
    Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hs]
  have cols : ∑ a, ∑ b, w a b * (V b / fibreCard a₀ b) =
      ∑ a, c' a * (V a / fibreCard a₀ a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun a _ => hw a b, hs]
  have dev : (∑ x, c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x) *
        (f x - fibreMean a₀ f (fibreSite a₀ x)) ^ 2) =
      ∑ a, c' a * (V a / fibreCard a₀ a) := by
    rw [formAlg_fibres a₀ fun b x => c' b / fibreCard a₀ b * (f x - fibreMean a₀ f b) ^ 2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← hV]
    ring
  rw [pair, dev, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => block a b]
  simp only [Finset.sum_add_distrib]
  rw [rows, cols]
  ring

/-! ### The neighbor relation of a lifted partition -/

/-- Sites of the circle at distance at most one are equal or consecutive. -/
private lemma formAlg_near {m : ℕ} [NeZero m] (x y : ZMod m) :
    Anderson2D.cyclicDist x y ≤ 1 ↔ x = y ∨ x = y + 1 ∨ y = x + 1 := by
  have unit : ∀ w : ZMod m, w.val ≤ 1 → w = 0 ∨ w = 1 := fun w hw => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw with h | h
    · exact Or.inl ((ZMod.val_eq_zero w).1 h)
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val w, h, Nat.cast_one])
  have one : (1 : ZMod m).val ≤ 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast]
    exact Nat.mod_le _ _
  unfold Anderson2D.cyclicDist
  rw [min_le_iff]
  constructor
  · rintro (h | h)
    · rcases unit _ h with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (Or.inl (by rw [← h]; ring))
    · rcases unit _ h with h | h
      · exact Or.inl (sub_eq_zero.1 h).symm
      · exact Or.inr (Or.inr (by rw [← h]; ring))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (by rw [sub_self, ZMod.val_zero]; exact zero_le_one)
    · exact Or.inl (by rwa [add_sub_cancel_left])
    · exact Or.inr (by rwa [add_sub_cancel_left])

/-- Sites of the torus at distance zero are equal. -/
private lemma formAlg_dist_zero {m : ℕ} [NeZero m] {x y : Site m}
    (h : Anderson2D.torusDist x y = 0) : x = y := by
  have one : ∀ s t : ZMod m, Anderson2D.cyclicDist s t = 0 → s = t := fun s t e => by
    unfold Anderson2D.cyclicDist at e
    rcases Nat.min_eq_zero_iff.1 e with e | e
    · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 e)
    · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 e)).symm
  unfold Anderson2D.torusDist at h
  exact Prod.ext (one _ _ (Nat.le_zero.1 ((le_max_left _ _).trans h.le)))
    (one _ _ (Nat.le_zero.1 ((le_max_right _ _).trans h.le)))

/-- Two sites of different cells with distance at most one give neighboring cells. -/
private lemma formAlg_adj_of {m : ℕ} [NeZero m] (G : CellGrid m) {I I' : Fin G.k₁ × Fin G.k₂}
    (hne : I ≠ I') {x y : Site m} (hx : G.cell x = I) (hy : G.cell y = I')
    (h1 : Anderson2D.cyclicDist x.1 y.1 ≤ 1) (h2 : Anderson2D.cyclicDist x.2 y.2 ≤ 1) :
    G.Adj I I' := by
  refine ⟨hne, x, y, hx, hy, le_antisymm (max_le h1 h2) (Nat.one_le_iff_ne_zero.2 fun h => ?_)⟩
  rw [formAlg_dist_zero h] at hx
  exact hne (hx.symm.trans hy)

/-- A map of §23.1 [sub:warm-lift-1] sends consecutive or equal sites to sites at distance at most
one. -/
private lemma formAlg_near_map {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (step : ∀ s, a₀ (s + 1) = a₀ s ∨ a₀ (s + 1) = a₀ s + 1) {s t : ZMod l}
    (h : Anderson2D.cyclicDist s t ≤ 1) : Anderson2D.cyclicDist (a₀ s) (a₀ t) ≤ 1 := by
  rw [formAlg_near] at h ⊢
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · rcases step t with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · rcases step s with e | e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr e)

/-- A surjective monotone map of the circle steps from each fiber to the next one. -/
private lemma formAlg_step {l l' : ℕ} [NeZero l] {a₀ : ZMod l → ZMod l'}
    (step : ∀ s, a₀ (s + 1) = a₀ s ∨ a₀ (s + 1) = a₀ s + 1) (onto : Function.Surjective a₀)
    (c : ZMod l') (hc : c + 1 ≠ c) : ∃ s, a₀ s = c ∧ a₀ (s + 1) = c + 1 := by
  by_contra hcon
  have stay : ∀ s, a₀ s = c → a₀ (s + 1) = c := fun s hs => by
    rcases step s with e | e
    · rw [e, hs]
    · exact absurd ⟨s, hs, by rw [e, hs]⟩ hcon
  obtain ⟨s₀, h₀⟩ := onto c
  have all : ∀ n : ℕ, a₀ (s₀ + n) = c := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero, h₀]
    | succ n ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact stay _ ih
  obtain ⟨t, ht⟩ := onto (c + 1)
  have h := all (t - s₀).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel, ht] at h
  exact hc h

/-- Primed sites at distance at most one have preimages at distance at most one. -/
private lemma formAlg_lift_near {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (step : ∀ s, a₀ (s + 1) = a₀ s ∨ a₀ (s + 1) = a₀ s + 1) (onto : Function.Surjective a₀)
    {c c' : ZMod l'} (h : Anderson2D.cyclicDist c c' ≤ 1) :
    ∃ s t, a₀ s = c ∧ a₀ t = c' ∧ Anderson2D.cyclicDist s t ≤ 1 := by
  by_cases hcc : c = c'
  · obtain ⟨s, hs⟩ := onto c
    exact ⟨s, s, hs, hs.trans hcc, (formAlg_near _ _).2 (Or.inl rfl)⟩
  rcases (formAlg_near _ _).1 h with e | e | e
  · exact absurd e hcc
  · obtain ⟨s, h1, h2⟩ := formAlg_step step onto c' fun h => hcc (e.trans h)
    exact ⟨s + 1, s, h2.trans e.symm, h1, (formAlg_near _ _).2 (Or.inr (Or.inl rfl))⟩
  · obtain ⟨s, h1, h2⟩ := formAlg_step step onto c fun h => hcc (e.trans h).symm
    exact ⟨s, s + 1, h1, h2.trans e.symm, (formAlg_near _ _).2 (Or.inr (Or.inr rfl))⟩

/-- The cell of a fine site in the union lift is the primed cell of its image. -/
private lemma formAlg_cell {l l' : ℕ} (a₀ : ZMod l → ZMod l') (cg' : CellGrid l') (x : Site l) :
    (liftCells a₀ cg').cell x = cg'.cell (fibreSite a₀ x) := by
  simp only [CellGrid.cell, liftCells, fibreSite]

/-- The union lift has the neighbor relation of the primed partition, §23.3
[sub:warm-lift-3]. -/
private lemma formAlg_adj_lift {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η : ℝ}
    {a₀ : ZMod l → ZMod l'} (ha : LiftMap h h' η a₀) (cg' : CellGrid l')
    (I I' : Fin cg'.k₁ × Fin cg'.k₂) :
    (liftCells a₀ cg').Adj I I' ↔ cg'.Adj I I' := by
  constructor
  · rintro ⟨hne, x, y, hx, hy, hd⟩
    unfold Anderson2D.torusDist at hd
    refine formAlg_adj_of cg' hne ((formAlg_cell a₀ cg' x).symm.trans hx)
      ((formAlg_cell a₀ cg' y).symm.trans hy)
      (formAlg_near_map ha.step ((le_max_left _ _).trans hd.le))
      (formAlg_near_map ha.step ((le_max_right _ _).trans hd.le))
  · rintro ⟨hne, b, b', hb, hb', hd⟩
    unfold Anderson2D.torusDist at hd
    obtain ⟨s, t, hs, ht, hst⟩ :=
      formAlg_lift_near ha.step ha.onto ((le_max_left _ _).trans hd.le)
    obtain ⟨u, v, hu, hv, huv⟩ :=
      formAlg_lift_near ha.step ha.onto ((le_max_right _ _).trans hd.le)
    have ex : fibreSite a₀ (s, u) = b := Prod.ext hs hu
    have ey : fibreSite a₀ (t, v) = b' := Prod.ext ht hv
    exact formAlg_adj_of (liftCells a₀ cg') hne (x := (s, u)) (y := (t, v))
      ((formAlg_cell a₀ cg' _).trans ((congrArg cg'.cell ex).trans hb))
      ((formAlg_cell a₀ cg' _).trans ((congrArg cg'.cell ey).trans hb')) hst huv

/-! ### The cell form of a union lift -/

/-- The lifted masses integrate a function of the image as the primed masses do. -/
private lemma formAlg_push {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) (c' F : Site l' → ℝ) :
    ∑ x, c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x) * F (fibreSite a₀ x) =
      ∑ b, c' b * F b := by
  rw [formAlg_fibres a₀ fun b _ => c' b / fibreCard a₀ b * F b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, formAlg_card]
  have := (formAlg_card_pos ha b).ne'
  field_simp

/-- The same with a factor `f`, which is replaced by its fiber mean. -/
private lemma formAlg_push_mean {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    (c' F : Site l' → ℝ) (f : Site l → ℝ) :
    ∑ x, c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x) * (f x * F (fibreSite a₀ x)) =
      ∑ b, c' b * (fibreMean a₀ f b * F b) := by
  rw [formAlg_fibres a₀ fun b x => c' b / fibreCard a₀ b * (f x * F b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, fibreMean]
  ring

/-- The cell masses of the lifted masses are the primed cell masses. -/
private lemma formAlg_mass_lift {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) (cg' : CellGrid l') (c' : Site l' → ℝ)
    (I : Fin cg'.k₁ × Fin cg'.k₂) :
    (liftCells a₀ cg').cellMass
        (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) I =
      cg'.cellMass c' I := by
  obtain ⟨F, hF⟩ : ∃ F : Site l' → ℝ, ∀ b, F b = if cg'.cell b = I then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have e1 : (liftCells a₀ cg').cellMass
        (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) I =
      ∑ x, c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x) * F (fibreSite a₀ x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have e := formAlg_cell a₀ cg' x
    rw [hF]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd (e.symm.trans h1) h2
    · exact absurd (e.trans h2) h1
    · rw [mul_zero]
  have e2 : cg'.cellMass c' I = ∑ b, c' b * F b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hF, mul_ite, mul_one, mul_zero]
  rw [e1, e2, formAlg_push ha]

/-- The cell means of `f` for the lifted masses are the primed cell means of its fiber means. -/
private lemma formAlg_mean_lift {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) (cg' : CellGrid l') (c' : Site l' → ℝ) (f : Site l → ℝ)
    (I : Fin cg'.k₁ × Fin cg'.k₂) :
    (liftCells a₀ cg').cellMean
        (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) f I =
      cg'.cellMean c' (fibreMean a₀ f) I := by
  obtain ⟨F, hF⟩ : ∃ F : Site l' → ℝ, ∀ b, F b = if cg'.cell b = I then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have e2 : (∑ b, if cg'.cell b = I then c' b * fibreMean a₀ f b else 0) =
      ∑ b, c' b * (fibreMean a₀ f b * F b) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hF, mul_ite, mul_one, mul_zero]
  unfold CellGrid.cellMean
  refine congrArg₂ (· / ·) ?_ (formAlg_mass_lift ha cg' c' I)
  refine (Finset.sum_congr rfl fun x _ => ?_).trans
    ((formAlg_push_mean a₀ c' F f).trans e2.symm)
  have e := formAlg_cell a₀ cg' x
  rw [hF]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd (e.symm.trans h1) h2
  · exact absurd (e.trans h2) h1
  · rw [mul_zero, mul_zero]

/-- The decomposition (23.17) [eq:G56] for the reference form: the cell form of the union lift with
the masses `ĉ` is the same deviation inside the fibers plus the primed cell form of the fiber
means. -/
theorem cellForm_decomp {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η : ℝ} {a₀ : ZMod l → ZMod l'}
    (ha : LiftMap h h' η a₀) (cg' : CellGrid l') {c' : Site l' → ℝ} (hc : ∀ a, 0 < c' a)
    (f : Site l → ℝ) :
    (liftCells a₀ cg').form
        (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) f =
      (∑ x, c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x) *
        (f x - fibreMean a₀ f (fibreSite a₀ x)) ^ 2) + cg'.form c' (fibreMean a₀ f) := by
  have _ := hc
  obtain ⟨m, hm⟩ : ∃ m : Site l' → ℝ,
      ∀ b, m b = cg'.cellMean c' (fibreMean a₀ f) (cg'.cell b) := ⟨_, fun _ => rfl⟩
  have split : ∀ b : Site l', (∑ x with fibreSite a₀ x = b,
        c' b / fibreCard a₀ b * (f x - m b) ^ 2) =
      (∑ x with fibreSite a₀ x = b,
        c' b / fibreCard a₀ b * (f x - fibreMean a₀ f b) ^ 2) +
        c' b * (fibreMean a₀ f b - m b) ^ 2 := fun b => by
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      formAlg_shift _ f _ (m b) (formAlg_sum_dev ha.onto f b), formAlg_card]
    have := (formAlg_card_pos ha.onto b).ne'
    field_simp
  have inner : (∑ x, c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x) *
        (f x - (liftCells a₀ cg').cellMean
          (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) f
          ((liftCells a₀ cg').cell x)) ^ 2) =
      (∑ x, c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x) *
        (f x - fibreMean a₀ f (fibreSite a₀ x)) ^ 2) +
        ∑ b, c' b * (fibreMean a₀ f b - m b) ^ 2 := by
    have e : ∀ x : Site l, (liftCells a₀ cg').cellMean
        (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) f
        ((liftCells a₀ cg').cell x) = m (fibreSite a₀ x) := fun x =>
      (formAlg_mean_lift ha.onto cg' c' f _).trans
        ((congrArg _ (formAlg_cell a₀ cg' x)).trans (hm _).symm)
    simp only [e]
    rw [formAlg_fibres a₀ fun b x => c' b / fibreCard a₀ b * (f x - m b) ^ 2,
      formAlg_fibres a₀ fun b x => c' b / fibreCard a₀ b * (f x - fibreMean a₀ f b) ^ 2,
      Finset.sum_congr rfl fun b _ => split b, Finset.sum_add_distrib]
  have primed : (∑ b, c' b * (fibreMean a₀ f b - m b) ^ 2) =
      ∑ b, c' b * (fibreMean a₀ f b -
        cg'.cellMean c' (fibreMean a₀ f) (cg'.cell b)) ^ 2 := by
    simp only [hm]
  unfold CellGrid.form
  rw [inner, primed, add_assoc]
  refine congrArg _ (congrArg _ ?_)
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
  classical
  exact if_congr (formAlg_adj_lift ha cg' I I') (congrArg₂ (fun p q : ℝ => (p - q) ^ 2)
    (formAlg_mean_lift ha.onto cg' c' f I) (formAlg_mean_lift ha.onto cg' c' f I')) rfl

/-! ### A small change of the masses -/

/-- The weighted squared distance to a constant splits at the weighted mean. -/
private lemma formAlg_wmean {α : Type*} (s : Finset α) (c f : α → ℝ) (hW : ∑ a ∈ s, c a ≠ 0)
    (q : ℝ) :
    ∑ a ∈ s, c a * (f a - q) ^ 2 =
      (∑ a ∈ s, c a * (f a - (∑ b ∈ s, c b * f b) / ∑ b ∈ s, c b) ^ 2) +
        (∑ a ∈ s, c a) * ((∑ b ∈ s, c b * f b) / (∑ b ∈ s, c b) - q) ^ 2 := by
  obtain ⟨p, hp⟩ : ∃ p, (∑ b ∈ s, c b * f b) / (∑ b ∈ s, c b) = p := ⟨_, rfl⟩
  have h0 : ∑ a ∈ s, c a * (f a - p) = 0 := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hp, mul_div_cancel₀ _ hW, sub_self]
  have e : ∀ a, c a * (f a - q) ^ 2 =
      c a * (f a - p) ^ 2 + 2 * (p - q) * (c a * (f a - p)) + c a * (p - q) ^ 2 :=
    fun a => by ring
  rw [hp, Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h0, mul_zero, add_zero, ← Finset.sum_mul]

/-- On one cell a relative change `ε ≤ 1/2` of the masses changes the inner term by factors
`1 + ε` and `1 + 2ε`, and the mean by at most `2ε` times the deviation over the root of the
mass. -/
private lemma formAlg_cellChange {α : Type*} (s : Finset α) (c₁ c₂ f : α → ℝ) {ε m₀ p₁ p₂ : ℝ}
    (hm : 0 < m₀) (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hc : ∀ x, 0 < c₂ x)
    (hcl : ∀ x, |c₁ x - c₂ x| ≤ ε * c₂ x) (hM : m₀ ≤ ∑ x ∈ s, c₂ x)
    (hp₁ : p₁ = (∑ x ∈ s, c₁ x * f x) / ∑ x ∈ s, c₁ x)
    (hp₂ : p₂ = (∑ x ∈ s, c₂ x * f x) / ∑ x ∈ s, c₂ x) :
    ∑ x ∈ s, c₁ x * (f x - p₁) ^ 2 ≤ (1 + ε) * ∑ x ∈ s, c₂ x * (f x - p₂) ^ 2 ∧
      ∑ x ∈ s, c₂ x * (f x - p₂) ^ 2 ≤ (1 + 2 * ε) * ∑ x ∈ s, c₁ x * (f x - p₁) ^ 2 ∧
      (p₁ - p₂) ^ 2 ≤ 4 * ε ^ 2 / m₀ * ∑ x ∈ s, c₂ x * (f x - p₂) ^ 2 := by
  have low : ∀ x, (1 - ε) * c₂ x ≤ c₁ x := fun x => by
    have := (abs_le.1 (hcl x)).1
    linarith
  have up : ∀ x, c₁ x ≤ (1 + ε) * c₂ x := fun x => by
    have := (abs_le.1 (hcl x)).2
    linarith
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = ∑ x ∈ s, c₂ x := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = ∑ x ∈ s, c₁ x := ⟨_, rfl⟩
  have M2pos : 0 < M₂ := hm.trans_le (hM₂ ▸ hM)
  have M1low : (1 - ε) * M₂ ≤ M₁ := by
    rw [hM₁, hM₂, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => low x
  have M1pos : 0 < M₁ := (mul_pos h1ε M2pos).trans_le M1low
  have W1 : ∑ a ∈ s, c₁ a ≠ 0 := hM₁ ▸ M1pos.ne'
  have W2 : ∑ a ∈ s, c₂ a ≠ 0 := hM₂ ▸ M2pos.ne'
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ x ∈ s, c₂ x * (f x - p₂) ^ 2 := ⟨_, rfl⟩
  have V0 : 0 ≤ V := hV ▸ Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · have min1 : ∑ x ∈ s, c₁ x * (f x - p₁) ^ 2 ≤ ∑ x ∈ s, c₁ x * (f x - p₂) ^ 2 := by
      rw [formAlg_wmean s c₁ f W1 p₂, ← hp₁, ← hM₁]
      exact le_add_of_nonneg_right (mul_nonneg M1pos.le (sq_nonneg _))
    refine min1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (up x) (sq_nonneg _)
  · have min2 : ∑ x ∈ s, c₂ x * (f x - p₂) ^ 2 ≤ ∑ x ∈ s, c₂ x * (f x - p₁) ^ 2 := by
      rw [formAlg_wmean s c₂ f W2 p₁, ← hp₂, ← hM₂]
      exact le_add_of_nonneg_right (mul_nonneg M2pos.le (sq_nonneg _))
    have cmp : (1 - ε) * ∑ x ∈ s, c₂ x * (f x - p₁) ^ 2 ≤
        ∑ x ∈ s, c₁ x * (f x - p₁) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (low x) (sq_nonneg _)
    have W0 : 0 ≤ ∑ x ∈ s, c₁ x * (f x - p₁) ^ 2 :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg ((mul_nonneg h1ε.le (hc x).le).trans (low x)) (sq_nonneg _)
    have fac : 1 ≤ (1 + 2 * ε) * (1 - ε) := by
      nlinarith [mul_nonneg hε (show 0 ≤ 1 - 2 * ε by linarith)]
    refine min2.trans ?_
    calc ∑ x ∈ s, c₂ x * (f x - p₁) ^ 2
        ≤ ((1 + 2 * ε) * (1 - ε)) * ∑ x ∈ s, c₂ x * (f x - p₁) ^ 2 :=
          le_mul_of_one_le_left
            (Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (sq_nonneg _)) fac
      _ = (1 + 2 * ε) * ((1 - ε) * ∑ x ∈ s, c₂ x * (f x - p₁) ^ 2) := by ring
      _ ≤ (1 + 2 * ε) * ∑ x ∈ s, c₁ x * (f x - p₁) ^ 2 :=
          mul_le_mul_of_nonneg_left cmp (by linarith)
  · have zero : ∑ x ∈ s, c₂ x * (f x - p₂) = 0 := by
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp₂, mul_div_cancel₀ _ W2, sub_self]
    have diff : (p₁ - p₂) * M₁ = ∑ x ∈ s, (c₁ x - c₂ x) * (f x - p₂) := by
      have e : ∑ x ∈ s, (c₁ x - c₂ x) * (f x - p₂) = ∑ x ∈ s, c₁ x * (f x - p₂) := by
        simp only [sub_mul]
        rw [Finset.sum_sub_distrib, zero, sub_zero]
      rw [e]
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hM₁, sub_mul, hp₁, ← hM₁,
        div_mul_cancel₀ _ M1pos.ne', mul_comm p₂]
    have cs : (∑ x ∈ s, c₂ x * |f x - p₂|) ^ 2 ≤ M₂ * V := by
      rw [hM₂, hV]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun x _ => (hc x).le)
        (fun x _ => mul_nonneg (hc x).le (sq_nonneg _)) fun x _ => le_of_eq ?_
      rw [mul_pow, sq_abs]
      ring
    have bound : |(p₁ - p₂) * M₁| ≤ ε * ∑ x ∈ s, c₂ x * |f x - p₂| := by
      rw [diff, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcl x) (abs_nonneg _)
    have sqb : ((p₁ - p₂) * M₁) ^ 2 ≤ ε ^ 2 * (M₂ * V) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) bound 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left cs (sq_nonneg _)
    have half : M₂ / 2 ≤ M₁ :=
      le_trans (by nlinarith [mul_le_mul_of_nonneg_right hε2 M2pos.le]) M1low
    have key : (p₁ - p₂) ^ 2 * M₂ ≤ 4 * ε ^ 2 * V := by
      have h2 : (p₁ - p₂) ^ 2 * (M₂ / 2) ^ 2 ≤ ε ^ 2 * (M₂ * V) := by
        refine le_trans ?_ sqb
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) half 2) (sq_nonneg _)
      refine le_of_mul_le_mul_right ?_ M2pos
      linear_combination 4 * h2
    rw [← hV, div_mul_eq_mul_div, le_div_iff₀ hm]
    exact le_trans (mul_le_mul_of_nonneg_left (hM₂ ▸ hM) (sq_nonneg _)) key

/-- A cyclic arc of a partition is within one step of at most three arcs, itself included. -/
private lemma formAlg_touch {m k : ℕ} [NeZero m] {cz : ZMod m → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) (i : Fin k) :
    ∃ p q : Fin k, ∀ x y, cz x = i → Anderson2D.cyclicDist x y ≤ 1 →
      cz y = i ∨ cz y = p ∨ cz y = q := by
  obtain ⟨a, len, -, hlen, hmem, -, -⟩ := h i
  refine ⟨cz (a - 1), cz (a + len), fun x y hx hxy => ?_⟩
  by_cases hy : cz y = i
  · exact Or.inl hy
  refine Or.inr ?_
  have hxa : (x - a).val < len := (hmem x).1 hx
  have hya : ¬ (y - a).val < len := fun c => hy ((hmem y).2 c)
  rcases (formAlg_near _ _).1 hxy with rfl | e | e
  · exact absurd hx hy
  · refine Or.inl (congrArg cz ?_)
    rcases Nat.eq_zero_or_pos (x - a).val with h0 | h0
    · have hxa' : x = a := sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0)
      rw [← hxa', e, add_sub_cancel_right]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h0)
      have ex : y - a = (n : ZMod m) := by
        have : x - a = ((n + 1 : ℕ) : ZMod m) := by
          rw [← ZMod.natCast_zmod_val (x - a), hn, Nat.succ_eq_add_one, add_comm]
        rw [Nat.cast_add, Nat.cast_one, e] at this
        linear_combination this
      refine absurd ?_ hya
      have hnm : n < m := by
        have := ZMod.val_lt (x - a)
        omega
      rw [ex, ZMod.val_natCast_of_lt hnm]
      omega
  · refine Or.inr (congrArg cz ?_)
    have e1 : y - a = (x - a) + 1 := by rw [e]; ring
    have one : (1 : ZMod m).val ≤ 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast]
      exact Nat.mod_le _ _
    have le : (y - a).val ≤ len := by
      rw [e1]
      exact (ZMod.val_add_le _ _).trans (by omega)
    have eq : (y - a).val = len := by omega
    rw [← eq, ZMod.natCast_zmod_val, add_sub_cancel]

open scoped Classical in
/-- A cell of a comparable partition has at most nine neighbors. -/
private lemma formAlg_adj_card {m : ℕ} [NeZero m] (G : CellGrid m) {κm κp ℓ : ℝ}
    (hG : G.Comparable κm κp ℓ) (I : Fin G.k₁ × Fin G.k₂) :
    (Finset.univ.filter fun J => G.Adj I J).card ≤ 9 := by
  obtain ⟨p, q, h1⟩ := formAlg_touch hG.1 I.1
  obtain ⟨r, t, h2⟩ := formAlg_touch hG.2 I.2
  have sub : (Finset.univ.filter fun J => G.Adj I J) ⊆
      ({I.1, p, q} : Finset (Fin G.k₁)) ×ˢ ({I.2, r, t} : Finset (Fin G.k₂)) := by
    intro J hJ
    obtain ⟨-, a, b, ha, hb, hd⟩ := (Finset.mem_filter.1 hJ).2
    unfold Anderson2D.torusDist at hd
    have m1 := h1 a.1 b.1 (congrArg Prod.fst ha) ((le_max_left _ _).trans hd.le)
    have m2 := h2 a.2 b.2 (congrArg Prod.snd ha) ((le_max_right _ _).trans hd.le)
    have e1 : G.cx b.1 = J.1 := congrArg Prod.fst hb
    have e2 : G.cy b.2 = J.2 := congrArg Prod.snd hb
    rw [e1] at m1
    rw [e2] at m2
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨m1, m2⟩
  refine (Finset.card_le_card sub).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul Finset.card_le_three Finset.card_le_three

open scoped Classical in
/-- The squared differences over neighbor pairs are at most `36` times the sum of the squares. -/
private lemma formAlg_adj_sum {m : ℕ} [NeZero m] (G : CellGrid m) {κm κp ℓ : ℝ}
    (hG : G.Comparable κm κp ℓ) (d : Fin G.k₁ × Fin G.k₂ → ℝ) :
    ∑ I, ∑ J, (if G.Adj I J then (d I - d J) ^ 2 else 0) ≤ 36 * ∑ I, d I ^ 2 := by
  have symm : ∀ I J, G.Adj I J → G.Adj J I := fun I J ⟨hne, a, b, ha, hb, hd⟩ => by
    refine ⟨hne.symm, b, a, hb, ha, ?_⟩
    rw [← hd]
    simp only [Anderson2D.torusDist, Anderson2D.cyclicDist, min_comm]
  have rows : ∑ I, ∑ J, (if G.Adj I J then d I ^ 2 else 0) ≤ 9 * ∑ I, d I ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast formAlg_adj_card G hG I) (sq_nonneg _)
  have cols : ∑ I, ∑ J, (if G.Adj I J then d J ^ 2 else 0) =
      ∑ I, ∑ J, (if G.Adj I J then d I ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    exact if_congr ⟨symm J I, symm I J⟩ rfl rfl
  have term : ∀ I J, (if G.Adj I J then (d I - d J) ^ 2 else 0) ≤
      2 * (if G.Adj I J then d I ^ 2 else 0) + 2 * (if G.Adj I J then d J ^ 2 else 0) :=
    fun I J => by
      split_ifs
      · nlinarith [sq_nonneg (d I + d J)]
      · simp
  refine (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => term I J).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [cols]
  linarith

open scoped Classical in
/-- The neighbor term of one field of means is controlled by that of another and the squares of
their differences. -/
private lemma formAlg_adj_change {m : ℕ} [NeZero m] (G : CellGrid m) {κm κp ℓ ε : ℝ}
    (hG : G.Comparable κm κp ℓ) (hε : 0 < ε) (p q : Fin G.k₁ × Fin G.k₂ → ℝ) :
    ∑ I, ∑ J, (if G.Adj I J then (p I - p J) ^ 2 else 0) ≤
      (1 + ε) * (∑ I, ∑ J, (if G.Adj I J then (q I - q J) ^ 2 else 0)) +
        (1 + 1 / ε) * (36 * ∑ I, (p I - q I) ^ 2) := by
  have young : ∀ a b : ℝ, (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := fun a b => by
    have e : (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2 = (ε * a - b) ^ 2 / ε := by
      field_simp
      ring
    have : 0 ≤ (ε * a - b) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    linarith
  have term : ∀ I J, (if G.Adj I J then (p I - p J) ^ 2 else 0) ≤
      (1 + ε) * (if G.Adj I J then (q I - q J) ^ 2 else 0) +
        (1 + 1 / ε) * (if G.Adj I J then ((p I - q I) - (p J - q J)) ^ 2 else 0) :=
    fun I J => by
      split_ifs
      · have e : p I - p J = (q I - q J) + ((p I - q I) - (p J - q J)) := by ring
        rw [e]
        exact young _ _
      · simp
  refine (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => term I J).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have : 0 ≤ 1 / ε := by positivity
  have h := formAlg_adj_sum G hG fun I => p I - q I
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by linarith))

/-- A relative change `ε` of the masses changes the reference form by a factor `1 + Cε`, after
(23.17) [eq:G56]; the constant depends on a lower bound of the cell masses. -/
theorem cellForm_mass (κm κp m₀ : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp) (hm : 0 < m₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (cg : CellGrid l) (ℓ ε : ℝ) (c₁ c₂ : Site l → ℝ),
    1 ≤ ℓ → cg.Comparable κm κp ℓ → 0 ≤ ε → ε ≤ 1 / 2 → (∀ x, 0 < c₂ x) →
    (∀ x, |c₁ x - c₂ x| ≤ ε * c₂ x) → (∀ I, m₀ ≤ cg.cellMass c₂ I) → ∀ f : Site l → ℝ,
      cg.form c₁ f ≤ (1 + C * ε) * cg.form c₂ f ∧ cg.form c₂ f ≤ (1 + C * ε) * cg.form c₁ f := by
  have _ := hκ
  have _ := hκp
  refine ⟨2 + 432 / m₀, by positivity, ?_⟩
  intro l _ cg ℓ ε c₁ c₂ _ hG hε hε2 hc hcl hM f
  rcases hε.eq_or_lt with h0 | hε0
  · have e : c₁ = c₂ := funext fun x => by
      have h := hcl x
      rw [← h0, zero_mul] at h
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
    rw [e, ← h0, mul_zero, add_zero, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  classical
  have mass : ∀ (c : Site l → ℝ) I, cg.cellMass c I = ∑ x with cg.cell x = I, c x := fun c I => by
    rw [Finset.sum_filter]
    rfl
  have mean : ∀ (c : Site l → ℝ) I, cg.cellMean c f I =
      (∑ x with cg.cell x = I, c x * f x) / ∑ x with cg.cell x = I, c x := fun c I => by
    unfold CellGrid.cellMean
    rw [mass, ← Finset.sum_filter]
  have cell := fun I => formAlg_cellChange (Finset.univ.filter fun x => cg.cell x = I) c₁ c₂ f
    hm hε hε2 hc hcl (mass c₂ I ▸ hM I) (mean c₁ I) (mean c₂ I)
  have inner : ∀ c : Site l → ℝ,
      ∑ x, c x * (f x - cg.cellMean c f (cg.cell x)) ^ 2 =
        ∑ I, ∑ x with cg.cell x = I, c x * (f x - cg.cellMean c f I) ^ 2 := fun c => by
    rw [← Finset.sum_fiberwise Finset.univ cg.cell
      fun x => c x * (f x - cg.cellMean c f (cg.cell x)) ^ 2]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  unfold CellGrid.form
  rw [inner c₁, inner c₂]
  obtain ⟨W₁, hW₁⟩ : ∃ W, W = ∑ I, ∑ x with cg.cell x = I,
      c₁ x * (f x - cg.cellMean c₁ f I) ^ 2 := ⟨_, rfl⟩
  obtain ⟨W₂, hW₂⟩ : ∃ W, W = ∑ I, ∑ x with cg.cell x = I,
      c₂ x * (f x - cg.cellMean c₂ f I) ^ 2 := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E, E = ∑ I, ∑ J, (if cg.Adj I J then
      (cg.cellMean c₁ f I - cg.cellMean c₁ f J) ^ 2 else 0) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E, E = ∑ I, ∑ J, (if cg.Adj I J then
      (cg.cellMean c₂ f I - cg.cellMean c₂ f J) ^ 2 else 0) := ⟨_, rfl⟩
  rw [← hW₁, ← hW₂, ← hE₁, ← hE₂]
  have a1 : W₁ ≤ (1 + ε) * W₂ := by
    rw [hW₁, hW₂, Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => (cell I).1
  have a2 : W₂ ≤ (1 + 2 * ε) * W₁ := by
    rw [hW₁, hW₂, Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => (cell I).2.1
  have dsum : ∑ I, (cg.cellMean c₁ f I - cg.cellMean c₂ f I) ^ 2 ≤ 4 * ε ^ 2 / m₀ * W₂ := by
    rw [hW₂, Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => (cell I).2.2
  have W20 : 0 ≤ W₂ := hW₂ ▸ Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (hc x).le (sq_nonneg _)
  have W10 : 0 ≤ W₁ := hW₁ ▸ Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun x _ => by
    have := (abs_le.1 (hcl x)).1
    have : ε * c₂ x ≤ 1 / 2 * c₂ x := mul_le_mul_of_nonneg_right hε2 (hc x).le
    have := hc x
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have E0 : ∀ q : Fin cg.k₁ × Fin cg.k₂ → ℝ,
      0 ≤ ∑ I, ∑ J, (if cg.Adj I J then (q I - q J) ^ 2 else 0) := fun q =>
    Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have E10 : 0 ≤ E₁ := hE₁ ▸ E0 _
  have E20 : 0 ≤ E₂ := hE₂ ▸ E0 _
  obtain ⟨R, hR⟩ : ∃ R, R = 216 / m₀ * ε := ⟨_, rfl⟩
  have R0 : 0 ≤ R := hR ▸ mul_nonneg (div_nonneg (by norm_num) hm.le) hε
  have err : (1 + 1 / ε) * (36 * (4 * ε ^ 2 / m₀ * W₂)) ≤ R * W₂ := by
    have e : (1 + 1 / ε) * (36 * (4 * ε ^ 2 / m₀ * W₂)) = 144 * (ε + 1) * (ε / m₀ * W₂) := by
      field_simp
      ring
    have e' : R * W₂ = 216 * (ε / m₀ * W₂) := by rw [hR]; ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (div_nonneg hε hm.le) W20)
  have fac : 0 ≤ 1 + 1 / ε := by positivity
  have b1 : E₁ ≤ (1 + ε) * E₂ + R * W₂ := by
    rw [hE₁, hE₂]
    refine (formAlg_adj_change cg hG hε0 _ (cg.cellMean c₂ f)).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dsum (by norm_num)) fac).trans err
  have b2 : E₂ ≤ (1 + ε) * E₁ + R * W₂ := by
    rw [hE₁, hE₂]
    refine (formAlg_adj_change cg hG hε0 _ (cg.cellMean c₁ f)).trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) fac).trans err
    simp only [sub_sq_comm (cg.cellMean c₂ f _)]
    exact dsum
  have eC : (2 + 432 / m₀) * ε = 2 * ε + 2 * R := by rw [hR]; ring
  have W21 : W₂ ≤ 2 * W₁ := a2.trans (mul_le_mul_of_nonneg_right (by linarith) W10)
  rw [eC]
  have p1 := mul_nonneg hε W20
  have p2 := mul_nonneg hε E20
  have p3 := mul_nonneg hε W10
  have p4 := mul_nonneg hε E10
  have p5 := mul_nonneg R0 W20
  have p6 := mul_nonneg R0 E20
  have p7 := mul_nonneg R0 W10
  have p8 := mul_nonneg R0 E10
  have p9 : R * W₂ ≤ R * (2 * W₁) := mul_le_mul_of_nonneg_left W21 R0
  constructor
  · linear_combination a1 + b1 + p1 + p2 + 2 * p6 + p5
  · linear_combination a2 + b2 + p9 + p4 + 2 * p8

end AndersonEdge
