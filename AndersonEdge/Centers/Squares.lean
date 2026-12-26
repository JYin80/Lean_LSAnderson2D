module

public import AndersonEdge.Centers.Boxes
public import AndersonEdge.Chart.Form

/-!
# The candidates and their squares

§36.1 [inw:30.1]: the Dirichlet squares about a site of the torus, and the candidates of one box
with disjoint squares, placed deterministically.
-/

@[expose] public section

open Finset Matrix
open AndersonEdge.Packet AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

variable {l : ℕ} {κ ι : Type}

/-- The site of the torus at the position `y` of the square of `n × n` sites about `c`. -/
def sqPt (c : Site l) (n : ℕ) (y : Sq n) : Site l :=
  (c.1 + (((y.1.val : ℤ) - (n / 2 : ℕ) : ℤ) : ZMod l),
    c.2 + (((y.2.val : ℤ) - (n / 2 : ℕ) : ℤ) : ZMod l))

/-- The center of the square of `32N + 1` sites on a side. -/
def sqCtr (N : ℕ) : Sq (32 * N + 1) := (⟨16 * N, by omega⟩, ⟨16 * N, by omega⟩)

/-- The candidates `q j c` in the boxes, §36.1 [inw:30.1]: the squares of half side `m` about them
lie in the box, and those of different candidates of a box are disjoint. -/
structure CandFam [NeZero l] (m k : ℕ) (B : BoxFam l ι) (q : ι → Fin (k + 1) → Site l) : Prop where
  /-- The squares lie in the box. -/
  inside : ∀ j c y, torusDist (q j c) y ≤ m → y ∈ B.box j
  /-- The squares of different candidates are disjoint. -/
  apart : ∀ j c c' y, torusDist (q j c) y ≤ m → torusDist (q j c') y ≤ m → c = c'

/-- The center of the square is a central site and lies above the site `c`. -/
theorem sqPt_ctr (c : Site l) (N : ℕ) :
    sqPt c (32 * N + 1) (sqCtr N) = c ∧ IsCenter (sqCtr N) := by
  have h : (32 * N + 1) / 2 = 16 * N := by omega
  constructor
  · simp [sqPt, sqCtr, h]
  · unfold IsCenter sqCtr
    simp only [abs_le]
    push_cast
    omega

variable [NeZero l]

/-! ### Integers and residues -/

omit [NeZero l] in
/-- Two integers at distance less than `l` with the same residue are equal. -/
private lemma squares_cast {a b : ℤ} (h : (a - b).natAbs < l) (e : (a : ZMod l) = b) : a = b := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).1 e
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [Int.abs_eq_natAbs]; omega)
  omega

omit [NeZero l] in
/-- A step by an integer moves at most by its absolute value. -/
private lemma squares_dist (w : ZMod l) (e : ℤ) : cyclicDist w (w + (e : ZMod l)) ≤ e.natAbs := by
  rcases Int.natAbs_eq e with h | h
  · have e1 : w + (e : ZMod l) - w = (e.natAbs : ZMod l) := by
      rw [add_sub_cancel_left]
      conv_lhs => rw [h]
      rw [Int.cast_natCast]
    refine (min_le_right _ _).trans ?_
    rw [e1, ZMod.val_natCast]
    exact Nat.mod_le _ _
  · have e1 : w - (w + (e : ZMod l)) = (e.natAbs : ZMod l) := by
      rw [sub_add_cancel_left]
      conv_lhs => rw [h]
      rw [Int.cast_neg, neg_neg, Int.cast_natCast]
    refine (min_le_left _ _).trans ?_
    rw [e1, ZMod.val_natCast]
    exact Nat.mod_le _ _

/-- A residue within distance `M` differs by an integer of size at most `M`. -/
private lemma squares_near {w z : ZMod l} {M : ℕ} (h : cyclicDist w z ≤ M) :
    ∃ e : ℤ, e.natAbs ≤ M ∧ z = w + (e : ZMod l) := by
  rcases min_le_iff.1 h with h | h
  · refine ⟨-((w - z).val : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact h, ?_⟩
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  · refine ⟨((z - w).val : ℤ), by rw [Int.natAbs_natCast]; exact h, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring

/-! ### The square -/

/-- A square that is not longer than the torus is embedded, and its sites have distance at most
half its side from the center. -/
theorem sqPt_inj {n : ℕ} (hn : n ≤ l) (c : Site l) :
    Function.Injective (sqPt c n) ∧ ∀ y, torusDist c (sqPt c n y) ≤ n / 2 := by
  have off : ∀ (a : ZMod l) (i j : Fin n),
      a + (((i.val : ℤ) - (n / 2 : ℕ) : ℤ) : ZMod l) =
        a + (((j.val : ℤ) - (n / 2 : ℕ) : ℤ) : ZMod l) → i = j := by
    intro a i j h
    have hi := i.isLt
    have hj := j.isLt
    have h1 := squares_cast (l := l) (by omega) (add_left_cancel h)
    exact Fin.ext (by omega)
  refine ⟨fun y y' h => ?_, fun y => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (off _ _ _ h1) (off _ _ _ h2)
  · have h : ∀ i : Fin n, ((i.val : ℤ) - (n / 2 : ℕ)).natAbs ≤ n / 2 := fun i => by
      have hi := i.isLt
      omega
    exact max_le ((squares_dist _ _).trans (h y.1)) ((squares_dist _ _).trans (h y.2))

omit [NeZero l] in
/-- On a torus longer than the square, a step by `−1`, `0` or `1` between two sites of the square is
a step between their positions. -/
private lemma squares_step {n : ℕ} (hn : n + 1 ≤ l) (a : ZMod l) (i j : Fin n) {e : ℤ}
    (he : e.natAbs ≤ 1) :
    a + (((j.val : ℤ) - (n / 2 : ℕ) : ℤ) : ZMod l) =
        a + (((i.val : ℤ) - (n / 2 : ℕ) : ℤ) : ZMod l) + (e : ZMod l) ↔
      (j.val : ℤ) = i.val + e := by
  rw [add_assoc, add_right_inj, ← Int.cast_add]
  constructor
  · intro h
    have hi := i.isLt
    have hj := j.isLt
    have h1 := squares_cast (l := l) (by omega) h
    omega
  · intro h
    exact congrArg _ (by omega)

/-- The entries of the adjacency matrix between two sites of the square. -/
private lemma squares_hop {n : ℕ} (hn : n + 1 ≤ l) (c : Site l) (x z : Sq n) :
    Anderson2D.hopping l (sqPt c n x) (sqPt c n z) =
      if |(x.1.val : ℤ) - z.1.val| + |(x.2.val : ℤ) - z.2.val| = 1 then 1 else 0 := by
  have key : ∀ e f : ℤ, e.natAbs ≤ 1 → f.natAbs ≤ 1 →
      (sqPt c n z = sqPt c n x + ((e : ZMod l), (f : ZMod l)) ↔
        (z.1.val : ℤ) = x.1.val + e ∧ (z.2.val : ℤ) = x.2.val + f) := by
    intro e f he hf
    rw [Prod.ext_iff]
    exact and_congr (squares_step hn c.1 x.1 z.1 he) (squares_step hn c.2 x.2 z.2 hf)
  have h1 : sqPt c n z = sqPt c n x + (1, 0) ↔
      (z.1.val : ℤ) = x.1.val + 1 ∧ (z.2.val : ℤ) = x.2.val + 0 := by
    simpa using key 1 0 (by decide) (by decide)
  have h2 : sqPt c n z = sqPt c n x - (1, 0) ↔
      (z.1.val : ℤ) = x.1.val + -1 ∧ (z.2.val : ℤ) = x.2.val + 0 := by
    simpa [sub_eq_add_neg] using key (-1) 0 (by decide) (by decide)
  have h3 : sqPt c n z = sqPt c n x + (0, 1) ↔
      (z.1.val : ℤ) = x.1.val + 0 ∧ (z.2.val : ℤ) = x.2.val + 1 := by
    simpa using key 0 1 (by decide) (by decide)
  have h4 : sqPt c n z = sqPt c n x - (0, 1) ↔
      (z.1.val : ℤ) = x.1.val + 0 ∧ (z.2.val : ℤ) = x.2.val + -1 := by
    simpa [sub_eq_add_neg] using key 0 (-1) (by decide) (by decide)
  simp only [Anderson2D.hopping, Matrix.of_apply, h1, h2, h3, h4, Int.abs_eq_natAbs]
  split_ifs <;> first | (exfalso; omega) | simp

/-- The operator of Proposition 23 [pr:chart] on a square is the block of `E − A_hop − diag(Z)`,
`E = 4 − d`, on the square with Dirichlet boundary, for the field `X = √M Z`, §36.1
[inw:30.1]. -/
theorem chart_block {n : ℕ} (hn : n + 1 ≤ l) (c : Site l) {M : ℝ} (hM : 0 < M) (d : ℝ)
    (Z : Site l → ℝ) :
    chartPencil M d n (fun y => ((√M * Z (sqPt c n y) : ℝ) : ℂ)) =
      ((((4 - d : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) - Anderson2D.hopping l -
        diagonal fun x => (Z x : ℂ)).submatrix (sqPt c n) (sqPt c n) := by
  have hinj := (sqPt_inj (Nat.le_of_succ_le hn) c).1
  have hM' : ((√M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hM)
  ext x z
  simp only [chartPencil, dirKin, Matrix.sub_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, hinj.eq_iff, squares_hop hn c x z,
    smul_eq_mul]
  by_cases h : x = z
  · subst h
    have e : ((√M * Z (sqPt c n x) : ℝ) : ℂ) / ((√M : ℝ) : ℂ) = (Z (sqPt c n x) : ℂ) := by
      rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ hM']
    simp only [ite_true, sub_self, abs_zero, add_zero, zero_ne_one, ite_false, sub_zero, mul_one]
    rw [Complex.ofReal_sub, Complex.ofReal_ofNat, sub_sub]
    exact congrArg (fun t : ℂ => 4 - ((d : ℂ) + t)) e
  · simp only [h, ite_false, sub_zero, mul_zero, zero_sub]
    split_ifs <;> simp

/-! ### The placement of the candidates -/

/-- A site within distance `r` of the point `x` of an arc of `s` sites, `r` sites away from both
ends, lies on the arc. -/
private lemma squares_arc {x r s : ℕ} (hr : r ≤ x) (hs : x + r < s) {a y : ZMod l}
    (h : cyclicDist (a + (x : ZMod l)) y ≤ r) : ∃ i < s, y = a + (i : ZMod l) := by
  obtain ⟨e, he, rfl⟩ := squares_near h
  have h1 : ((((x : ℤ) + e).toNat : ℕ) : ℤ) = x + e := Int.toNat_of_nonneg (by omega)
  refine ⟨((x : ℤ) + e).toNat, by omega, ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod l) h1
  rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast] at h2
  rw [h2, add_assoc]

/-- Two points of an arc whose squares of radius `m` share a site are at distance at most `2m`,
if the torus is long enough. -/
private lemma squares_meet {x x' m : ℕ} (h₁ : x + 2 * m < x' + l) (h₂ : x' + 2 * m < x + l)
    {a y : ZMod l} (h : cyclicDist (a + (x : ZMod l)) y ≤ m)
    (h' : cyclicDist (a + (x' : ZMod l)) y ≤ m) : x ≤ x' + 2 * m ∧ x' ≤ x + 2 * m := by
  obtain ⟨e, he, h1⟩ := squares_near h
  obtain ⟨e', he', h2⟩ := squares_near h'
  have h3 : (((x : ℤ) + e : ℤ) : ZMod l) = (((x' : ℤ) + e' : ℤ) : ZMod l) := by
    rw [Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
    exact add_left_cancel (a := a) (by rw [← add_assoc, ← add_assoc, ← h1, ← h2])
  have h4 := squares_cast (l := l) (by omega) h3
  omega

/-- The deterministic placement of the candidates in one box, §36.1 [inw:30.1]: they lie in the
middle half of the box, at distances at least `2m + 1`. -/
theorem cands_exist {s₁ s₂ m k n : ℕ} (a : Site l) (h₁ : s₁ ≤ l) (h₂ : s₂ ≤ l) (hk : k + 1 ≤ n ^ 2)
    (hs₁ : 2 * n * (2 * m + 1) ≤ s₁) (hs₂ : 2 * n * (2 * m + 1) ≤ s₂) :
    m ≤ min s₁ s₂ / 4 ∧ ∃ q : Fin (k + 1) → Site l,
      (∀ c y, torusDist (q c) y ≤ min s₁ s₂ / 4 → y ∈ latBox a s₁ s₂) ∧
      ∀ c c' y, torusDist (q c) y ≤ m → torusDist (q c') y ≤ m → c = c' := by
  have hk' : k + 1 ≤ n * n := by rw [← sq]; exact hk
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h => by rw [h] at hk'; omega
  have hB : 2 * m + 1 ≤ n * (2 * m + 1) := Nat.le_mul_of_pos_left _ hn
  rw [mul_assoc] at hs₁ hs₂
  have hm : m ≤ min s₁ s₂ / 4 := by omega
  -- the positions `α(2m + 1) + m` of the array on an axis
  have hpos : ∀ α : Fin n, α.val * (2 * m + 1) + (2 * m + 1) ≤ n * (2 * m + 1) := fun α => by
    rw [← add_one_mul]; exact Nat.mul_le_mul_right _ α.isLt
  have hsep : ∀ α β : Fin n, α.val * (2 * m + 1) ≤ β.val * (2 * m + 1) + 2 * m →
      β.val * (2 * m + 1) ≤ α.val * (2 * m + 1) + 2 * m → α = β := by
    intro α β hαβ hβα
    refine Fin.ext (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
    · have h' : (β.val + 1) * (2 * m + 1) ≤ α.val * (2 * m + 1) := Nat.mul_le_mul_right _ h
      rw [add_one_mul] at h'
      omega
    · have h' : (α.val + 1) * (2 * m + 1) ≤ β.val * (2 * m + 1) := Nat.mul_le_mul_right _ h
      rw [add_one_mul] at h'
      omega
  set g : Fin (k + 1) → Fin n × Fin n := fun c => finProdFinEquiv.symm (Fin.castLE hk' c) with hg
  have hginj : Function.Injective g :=
    finProdFinEquiv.symm.injective.comp (Fin.castLE_injective hk')
  set X : ℕ → Fin n → ℕ := fun s α => s / 4 + (α.val * (2 * m + 1) + m) with hX
  have hin : ∀ (s : ℕ) (α : Fin n) (a y : ZMod l), 2 * (n * (2 * m + 1)) ≤ s →
      cyclicDist (a + (X s α : ZMod l)) y ≤ min s₁ s₂ / 4 → min s₁ s₂ / 4 ≤ s / 4 →
      ∃ i < s, y = a + (i : ZMod l) := by
    intro s α a y hs h hr
    have h1 := hpos α
    exact squares_arc (by simp only [hX]; omega) (by simp only [hX]; omega) h
  have hap : ∀ (s : ℕ) (α β : Fin n) (a y : ZMod l), 2 * (n * (2 * m + 1)) ≤ s → s ≤ l →
      cyclicDist (a + (X s α : ZMod l)) y ≤ m → cyclicDist (a + (X s β : ZMod l)) y ≤ m →
      α = β := by
    intro s α β a y hs hsl h h'
    have h1 := hpos α
    have h2 := hpos β
    have h3 := squares_meet (x := X s α) (x' := X s β) (by simp only [hX]; omega)
      (by simp only [hX]; omega) h h'
    simp only [hX] at h3
    exact hsep α β (by omega) (by omega)
  refine ⟨hm, fun c => (a.1 + (X s₁ (g c).1 : ZMod l), a.2 + (X s₂ (g c).2 : ZMod l)),
    fun c y hy => ?_, fun c c' y hy hy' => ?_⟩
  · obtain ⟨hy1, hy2⟩ := max_le_iff.1 hy
    obtain ⟨i, hi, e1⟩ := hin s₁ (g c).1 a.1 y.1 hs₁ hy1
      (Nat.div_le_div_right (min_le_left _ _))
    obtain ⟨j, hj, e2⟩ := hin s₂ (g c).2 a.2 y.2 hs₂ hy2
      (Nat.div_le_div_right (min_le_right _ _))
    unfold latBox
    exact mem_image.2 ⟨(i, j), mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩,
      (Prod.ext e1 e2).symm⟩
  · obtain ⟨hy1, hy2⟩ := max_le_iff.1 hy
    obtain ⟨hy1', hy2'⟩ := max_le_iff.1 hy'
    exact hginj (Prod.ext (hap s₁ _ _ _ _ hs₁ h₁ hy1 hy1') (hap s₂ _ _ _ _ hs₂ h₂ hy2 hy2'))

end AndersonEdge
