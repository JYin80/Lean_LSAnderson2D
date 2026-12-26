module

public import AndersonEdge.Chart.Form
public import AndersonEdge.Removal.TileLaw
public import Anderson2D.Model.Finite
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The central square of a tile as a square of the chart

The Dirichlet pencil of the central square of a tile and its Schur term are, after relabelling of
the sites, the pencil and the Schur term of §29.1 [sub:map-1]. A tile law at one accuracy is a tile
law at every smaller accuracy.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge

open Chart

/-- The side `32 n₀ + 1` of the central square (§44.2). -/
def chartSide (s : TileScale) : ℕ := 32 * s.chartN + 1

/-- The central site `(16 n₀, 16 n₀)` of the square of side `32 n₀ + 1`. -/
def chartMid (s : TileScale) : Sq (chartSide s) :=
  (⟨16 * s.chartN, by unfold chartSide; omega⟩, ⟨16 * s.chartN, by unfold chartSide; omega⟩)

/-- The site of the tile at the position `i` of the central square. -/
def chartSite (b q : ℕ) [NeZero b] [NeZero q] (s : TileScale) (i : Sq (chartSide s)) :
    Fin (b * q) × Fin (b * q) :=
  (Fin.ofNat (b * q) (b / 2 * q + i.1.val - 16 * s.chartN),
    Fin.ofNat (b * q) (b / 2 * q + i.2.val - 16 * s.chartN))

variable {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale}

/-! ### Positions of the central square -/

private theorem tileChart_ctr_val
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q) :
    (tileCtr b q).1.val = b / 2 * q ∧ (tileCtr b q).2.val = b / 2 * q := by
  have h : b / 2 * q < b * q := by omega
  exact ⟨Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h⟩

private theorem tileChart_site_val
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (hc : 16 * s.chartN ≤ s.rc) (i : Sq (chartSide s)) :
    (chartSite b q s i).1.val + 16 * s.chartN = b / 2 * q + i.1.val ∧
      (chartSite b q s i).2.val + 16 * s.chartN = b / 2 * q + i.2.val := by
  have h1 : i.1.val < 32 * s.chartN + 1 := i.1.isLt
  have h2 : i.2.val < 32 * s.chartN + 1 := i.2.isLt
  have e : ∀ k < 32 * s.chartN + 1,
      (Fin.ofNat (b * q) (b / 2 * q + k - 16 * s.chartN)).val + 16 * s.chartN =
        b / 2 * q + k := by
    intro k hk
    change (b / 2 * q + k - 16 * s.chartN) % (b * q) + 16 * s.chartN = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨e _ h1, e _ h2⟩

private theorem tileChart_mem
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (x : Fin (b * q) × Fin (b * q)) (m : ℕ) :
    x ∈ tileSquare b q m ↔ (b / 2 * q ≤ x.1.val + m ∧ x.1.val ≤ b / 2 * q + m) ∧
      (b / 2 * q ≤ x.2.val + m ∧ x.2.val ≤ b / 2 * q + m) := by
  have h := tileChart_ctr_val hr
  simp only [tileSquare, Set.mem_ofPred_eq, abs_le]
  rw [h.1, h.2]
  omega

/-- The positions of the central square are the sites at distance at most `16 n₀` from the centre,
and the central part of §28.5 [sub:signal-5] is the square of radius `4 n₀`. -/
theorem chartSite_spec (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (hc : 16 * s.chartN ≤ s.rc) :
    Function.Injective (chartSite b q s) ∧
      Set.range (chartSite b q s) = tileSquare b q (16 * s.chartN) ∧
      chartSite b q s (chartMid s) = tileCtr b q ∧ IsCenter (chartMid s) ∧
      ∀ i, InCenter (chartMid s) i ↔ chartSite b q s i ∈ tileSquare b q (4 * s.chartN) := by
  have hv := tileChart_site_val (b := b) (q := q) hr hc
  have hctr := tileChart_ctr_val hr
  refine ⟨fun i j h => ?_, ?_, ?_, ?_, fun i => ?_⟩
  · have hi := hv i
    have hj := hv j
    rw [h] at hi
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · ext x
    rw [tileChart_mem hr]
    constructor
    · rintro ⟨i, rfl⟩
      have h := hv i
      have h1 : i.1.val < 32 * s.chartN + 1 := i.1.isLt
      have h2 : i.2.val < 32 * s.chartN + 1 := i.2.isLt
      omega
    · intro hx
      let i : Sq (chartSide s) :=
        (⟨x.1.val + 16 * s.chartN - b / 2 * q, by unfold chartSide; omega⟩,
          ⟨x.2.val + 16 * s.chartN - b / 2 * q, by unfold chartSide; omega⟩)
      refine ⟨i, ?_⟩
      have h := hv i
      have e1 : i.1.val = x.1.val + 16 * s.chartN - b / 2 * q := rfl
      have e2 : i.2.val = x.2.val + 16 * s.chartN - b / 2 * q := rfl
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have h := hv (chartMid s)
    have e1 : (chartMid s).1.val = 16 * s.chartN := rfl
    have e2 : (chartMid s).2.val = 16 * s.chartN := rfl
    exact Prod.ext (Fin.ext (by rw [hctr.1]; omega)) (Fin.ext (by rw [hctr.2]; omega))
  · have key : |(2 * ((16 * s.chartN : ℕ) : ℤ)) - ((32 * s.chartN + 1 : ℕ) : ℤ)| ≤ 2 := by
      rw [abs_le]
      omega
    exact ⟨key, key⟩
  · have key : ∀ a : ℕ, 8 * |(a : ℤ) - ((16 * s.chartN : ℕ) : ℤ)| ≤
        ((32 * s.chartN + 1 : ℕ) : ℤ) ↔
          16 * s.chartN ≤ a + 4 * s.chartN ∧ a ≤ 16 * s.chartN + 4 * s.chartN := by
      intro a
      have e : 8 * |(a : ℤ) - ((16 * s.chartN : ℕ) : ℤ)| ≤ ((32 * s.chartN + 1 : ℕ) : ℤ) ↔
          |(a : ℤ) - ((16 * s.chartN : ℕ) : ℤ)| ≤ ((4 * s.chartN : ℕ) : ℤ) := by
        omega
      rw [e, abs_le]
      omega
    change (8 * |(i.1.val : ℤ) - ((16 * s.chartN : ℕ) : ℤ)| ≤ ((32 * s.chartN + 1 : ℕ) : ℤ) ∧
      8 * |(i.2.val : ℤ) - ((16 * s.chartN : ℕ) : ℤ)| ≤ ((32 * s.chartN + 1 : ℕ) : ℤ)) ↔ _
    rw [key, key, tileChart_mem hr]
    have h := hv i
    omega

/-- The Dirichlet pencil of the central square at the real shift `y` of `H` at the centre is
`A_X - y e_o e_oᵀ` with `A_X` of §29.1 [sub:map-1] at `d = 4 - E`. -/
theorem squarePencil_chart (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (hc : 16 * s.chartN ≤ s.rc) (x : TileField (b * q)) (y : ℝ) (i j : Sq (chartSide s))
    (hi : chartSite b q s i ∈ tileSquare b q (16 * s.chartN))
    (hj : chartSite b q s j ∈ tileSquare b q (16 * s.chartN)) :
    squarePencil b q s x y ⟨chartSite b q s i, hi⟩ ⟨chartSite b q s j, hj⟩ =
      (chartPencil s.M (4 - s.E) (chartSide s) (x ∘ chartSite b q s) -
        y • pointProj ℝ (chartMid s)) i j := by
  obtain ⟨hinj, -, hmid, -, -⟩ := chartSite_spec hr hc
  have hv := tileChart_site_val (b := b) (q := q) hr hc
  have hij : (⟨chartSite b q s i, hi⟩ : tileSquare b q (16 * s.chartN)) =
      ⟨chartSite b q s j, hj⟩ ↔ i = j := by
    rw [Subtype.mk.injEq, hinj.eq_iff]
  have hctr : chartSite b q s i = tileCtr b q ↔ i = chartMid s := by
    rw [← hmid, hinj.eq_iff]
  simp only [squarePencil, chartPencil, dirKin, pointProj, tileHop, Matrix.of_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.single_apply, hij, hctr,
    RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul, Function.comp_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true, sub_self, abs_zero, add_zero, zero_ne_one, ite_false, sub_zero,
      and_self]
    by_cases h' : i = chartMid s
    · rw [ite_eq_left h', ite_eq_left h'.symm]
      ring
    · rw [ite_eq_right h', ite_eq_right (Ne.symm h')]
      ring
  · have e1 : ((chartSite b q s i).1.val : ℤ) - (chartSite b q s j).1.val =
        (i.1.val : ℤ) - j.1.val := by
      have := hv i
      have := hv j
      omega
    have e2 : ((chartSite b q s i).2.val : ℤ) - (chartSite b q s j).2.val =
        (i.2.val : ℤ) - j.2.val := by
      have := hv i
      have := hv j
      omega
    have h0 : ¬ (chartMid s = i ∧ chartMid s = j) := fun hh => h (hh.1.symm.trans hh.2)
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h0, e1, e2]
    split_ifs <;> ring

/-! ### The boundary coupling and the Schur term -/

private theorem tileChart_dist_one (u v : ℤ) :
    |u| + |v| = 1 ↔ (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
      (u = 0 ∧ v = -1) := by
  rcases abs_cases u with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rcases abs_cases v with ⟨hv, _⟩ | ⟨hv, _⟩ <;>
    rw [hu, hv] <;> omega

open scoped Classical in
/-- The hopping from the central square to its exterior is the boundary coupling `B_∂` followed by
a matrix with orthonormal rows. -/
private theorem tileChart_coupling
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (hc : 16 * s.chartN ≤ s.rc) :
    ∃ J : Matrix (Bd (chartSide s)) ↥(tileSquare b q (16 * s.chartN))ᶜ ℝ, J * Jᵀ = 1 ∧
      ∀ (i : Sq (chartSide s)) (z : ↥(tileSquare b q (16 * s.chartN))ᶜ),
        tileHop (b * q) (chartSite b q s i) z.val = (bdry ℝ (chartSide s) * J) i z := by
  have hv := tileChart_site_val (b := b) (q := q) hr hc
  -- the exterior neighbour of the boundary site of a boundary index
  let lo := b / 2 * q - 16 * s.chartN - 1
  let hi := b / 2 * q + 16 * s.chartN + 1
  have hlo : lo < b * q := by omega
  have hhi : hi < b * q := by omega
  have hm : ∀ p : Fin (chartSide s), b / 2 * q - 16 * s.chartN + p.val < b * q := fun p => by
    have : p.val < 32 * s.chartN + 1 := p.isLt
    omega
  let ν : Bd (chartSide s) → Fin (b * q) × Fin (b * q) := fun e =>
    if e.1 = 0 then (⟨lo, hlo⟩, ⟨_, hm e.2⟩)
    else if e.1 = 1 then (⟨hi, hhi⟩, ⟨_, hm e.2⟩)
    else if e.1 = 2 then (⟨_, hm e.2⟩, ⟨lo, hlo⟩)
    else (⟨_, hm e.2⟩, ⟨hi, hhi⟩)
  have hν : ∀ e : Bd (chartSide s),
      (e.1 = 0 ∧ (ν e).1.val + 16 * s.chartN + 1 = b / 2 * q ∧
        (ν e).2.val + 16 * s.chartN = b / 2 * q + e.2.val) ∨
      (e.1 = 1 ∧ (ν e).1.val = b / 2 * q + 16 * s.chartN + 1 ∧
        (ν e).2.val + 16 * s.chartN = b / 2 * q + e.2.val) ∨
      (e.1 = 2 ∧ (ν e).1.val + 16 * s.chartN = b / 2 * q + e.2.val ∧
        (ν e).2.val + 16 * s.chartN + 1 = b / 2 * q) ∨
      (e.1 = 3 ∧ (ν e).1.val + 16 * s.chartN = b / 2 * q + e.2.val ∧
        (ν e).2.val = b / 2 * q + 16 * s.chartN + 1) := by
    rintro ⟨k, p⟩
    have : p.val < 32 * s.chartN + 1 := p.isLt
    fin_cases k
    · refine Or.inl ⟨rfl, ?_, ?_⟩
      · change b / 2 * q - 16 * s.chartN - 1 + 16 * s.chartN + 1 = b / 2 * q
        omega
      · change b / 2 * q - 16 * s.chartN + p.val + 16 * s.chartN = b / 2 * q + p.val
        omega
    · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
      change b / 2 * q - 16 * s.chartN + p.val + 16 * s.chartN = b / 2 * q + p.val
      omega
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_⟩))
      · change b / 2 * q - 16 * s.chartN + p.val + 16 * s.chartN = b / 2 * q + p.val
        omega
      · change b / 2 * q - 16 * s.chartN - 1 + 16 * s.chartN + 1 = b / 2 * q
        omega
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_, rfl⟩))
      change b / 2 * q - 16 * s.chartN + p.val + 16 * s.chartN = b / 2 * q + p.val
      omega
  have hout : ∀ e, ν e ∈ (tileSquare b q (16 * s.chartN))ᶜ := fun e h => by
    rw [tileChart_mem hr] at h
    rcases hν e with h' | h' | h' | h' <;> omega
  have hinj : Function.Injective ν := by
    rintro ⟨k, p⟩ ⟨k', p'⟩ h
    have hp : p.val < 32 * s.chartN + 1 := p.isLt
    have hp' : p'.val < 32 * s.chartN + 1 := p'.isLt
    have h1 : (ν (k, p)).1.val = (ν (k', p')).1.val := by rw [h]
    have h2 : (ν (k, p)).2.val = (ν (k', p')).2.val := by rw [h]
    have key : k.val = k'.val ∧ p.val = p'.val := by
      rcases hν (k, p) with ⟨e, a, c⟩ | ⟨e, a, c⟩ | ⟨e, a, c⟩ | ⟨e, a, c⟩ <;>
        rcases hν (k', p') with ⟨e', a', c'⟩ | ⟨e', a', c'⟩ | ⟨e', a', c'⟩ | ⟨e', a', c'⟩ <;>
        replace e := congrArg Fin.val e <;> replace e' := congrArg Fin.val e' <;>
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at e e' a c a' c' <;>
        norm_num at e e' <;> omega
    exact Prod.ext (Fin.ext key.1) (Fin.ext key.2)
  refine ⟨Matrix.of fun e z => if z.val = ν e then 1 else 0, ?_, fun i z => ?_⟩
  · ext e e'
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨ν e, hout e⟩]
    · simp only [Matrix.of_apply, Matrix.transpose_apply, ite_true, one_mul, hinj.eq_iff,
        Matrix.one_apply]
    · intro z _ hz
      have : z.val ≠ ν e := fun h => hz (Subtype.ext h)
      simp only [Matrix.of_apply, ite_eq_right this, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · have h1 : i.1.val < 32 * s.chartN + 1 := i.1.isLt
    have h2 : i.2.val < 32 * s.chartN + 1 := i.2.isLt
    have hsi := hv i
    have hside : chartSide s = 32 * s.chartN + 1 := rfl
    -- the hopping to an exterior neighbour is the boundary coupling
    have hbd : ∀ e : Bd (chartSide s),
        tileHop (b * q) (chartSite b q s i) (ν e) = bdry ℝ (chartSide s) i e := by
      intro e
      have he : e.2.val < 32 * s.chartN + 1 := e.2.isLt
      simp only [tileHop, bdry, Matrix.of_apply]
      refine if_congr ?_ rfl rfl
      rw [tileChart_dist_one]
      simp only [Fin.ext_iff (a := i.2), Fin.ext_iff (a := i.1)]
      rcases hν e with ⟨k, a, c⟩ | ⟨k, a, c⟩ | ⟨k, a, c⟩ | ⟨k, a, c⟩ <;> rw [k] <;>
        simp only [Fin.reduceEq, true_and, false_and, or_false, false_or] <;> omega
    by_cases hz : ∃ e, z.val = ν e
    · obtain ⟨e, he⟩ := hz
      rw [Matrix.mul_apply, Finset.sum_eq_single e, Matrix.of_apply, ite_eq_left he, mul_one, he,
        hbd]
      · intro e' _ hne
        have : z.val ≠ ν e' := fun h => hne (hinj (h.symm.trans he))
        rw [Matrix.of_apply, ite_eq_right this, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Matrix.mul_apply, Finset.sum_eq_zero fun e _ => by
        rw [Matrix.of_apply, ite_eq_right (fun h => hz ⟨e, h⟩), mul_zero]]
      simp only [tileHop, Matrix.of_apply]
      refine ite_eq_right fun hd => hz ?_
      have hzout : ¬ ((b / 2 * q ≤ z.val.1.val + 16 * s.chartN ∧
            z.val.1.val ≤ b / 2 * q + 16 * s.chartN) ∧
          (b / 2 * q ≤ z.val.2.val + 16 * s.chartN ∧
            z.val.2.val ≤ b / 2 * q + 16 * s.chartN)) := fun h =>
        z.property ((tileChart_mem hr _ _).2 h)
      rw [tileChart_dist_one] at hd
      have found : ∀ e : Bd (chartSide s), z.val.1.val = (ν e).1.val →
          z.val.2.val = (ν e).2.val → ∃ e, z.val = ν e := fun e a c =>
        ⟨e, Prod.ext (Fin.ext a) (Fin.ext c)⟩
      rcases hd with hd | hd | hd | hd
      · have he := hν (0, i.2)
        simp only [Fin.reduceEq, true_and, false_and, or_false] at he
        exact found (0, i.2) (by omega) (by omega)
      · have he := hν (1, i.2)
        simp only [Fin.reduceEq, true_and, false_and, or_false, false_or] at he
        exact found (1, i.2) (by omega) (by omega)
      · have he := hν (2, i.1)
        simp only [Fin.reduceEq, true_and, false_and, or_false, false_or] at he
        exact found (2, i.1) (by omega) (by omega)
      · have he := hν (3, i.1)
        simp only [Fin.reduceEq, true_and, false_and, false_or] at he
        exact found (3, i.1) (by omega) (by omega)

open scoped Classical in
/-- `Bᵀ P⁻¹ B` is not changed by a relabelling of the sites. -/
private theorem tileChart_relabel {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (B : Matrix β γ ℝ) (P : Matrix β β ℝ) :
    Bᵀ * P⁻¹ * B = schurS (B.submatrix e id) (P.submatrix e e) := by
  unfold schurS
  rw [Matrix.inv_submatrix_equiv, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- The relabelling of the sites of the central square by the positions. -/
private theorem tileChart_equiv
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (hc : 16 * s.chartN ≤ s.rc) :
    ∃ e : Sq (chartSide s) ≃ tileSquare b q (16 * s.chartN),
      (∀ i, (e i).val = chartSite b q s i) ∧
      ∀ (x : TileField (b * q)) (y : ℝ), (squarePencil b q s x y).submatrix e e =
        chartPencil s.M (4 - s.E) (chartSide s) (x ∘ chartSite b q s) -
          y • pointProj ℝ (chartMid s) := by
  obtain ⟨hinj, hrange, -⟩ := chartSite_spec hr hc
  let e : Sq (chartSide s) ≃ tileSquare b q (16 * s.chartN) :=
    (Equiv.ofInjective _ hinj).trans (Equiv.subtypeEquivRight fun x => by rw [hrange])
  refine ⟨e, fun _ => rfl, fun x y => ?_⟩
  ext i j
  exact squarePencil_chart hr hc x y i j (e i).property (e j).property

open scoped Classical in
private theorem tileChart_det
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (hc : 16 * s.chartN ≤ s.rc) (x : TileField (b * q)) (y : ℝ) :
    (squarePencil b q s x y).det =
      (chartPencil s.M (4 - s.E) (chartSide s) (x ∘ chartSite b q s) -
        y • pointProj ℝ (chartMid s)).det := by
  obtain ⟨e, -, hP⟩ := tileChart_equiv hr hc
  rw [← hP, Matrix.det_submatrix_equiv_self]

open scoped Matrix.Norms.L2Operator in
private theorem tileChart_norm_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) : ‖A‖ ≤ t ↔ OpLe A t := by
  rw [Matrix.cstar_norm_def, ContinuousLinearMap.opNorm_le_iff ht]
  constructor
  · intro h v
    have := h (WithLp.toLp 2 v)
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at this
    exact this
  · intro h v
    have h1 := h v.ofLp
    have h2 : Matrix.toEuclideanCLM (𝕜 := ℝ) A v = WithLp.toLp 2 (A *ᵥ v.ofLp) :=
      Matrix.toEuclideanCLM_toLp A v.ofLp
    rw [h2, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact h1

open scoped Matrix.Norms.L2Operator in
private theorem tileChart_norm_pad {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Nonempty ι] (J : Matrix ι κ ℝ) (hJ : J * Jᵀ = 1) (D : Matrix ι ι ℝ) :
    ‖Jᵀ * D * J‖ = ‖D‖ := by
  have h1 : ‖Jᵀ‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Jᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hJ,
      norm_one] at h
    nlinarith [norm_nonneg Jᵀ]
  have h2 : ‖J‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose J, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h1
  apply le_antisymm
  · calc ‖Jᵀ * D * J‖ ≤ ‖Jᵀ * D‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Jᵀ‖ * ‖D‖) * ‖J‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖D‖) * 1 := by gcongr
      _ = ‖D‖ := by ring
  · have e : D = J * (Jᵀ * D * J) * Jᵀ := by
      rw [← Matrix.mul_assoc J, ← Matrix.mul_assoc J, hJ, Matrix.one_mul, Matrix.mul_assoc, hJ,
        Matrix.mul_one]
    calc ‖D‖ = ‖J * (Jᵀ * D * J) * Jᵀ‖ := congrArg _ e
      _ ≤ ‖J * (Jᵀ * D * J)‖ * ‖Jᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖J‖ * ‖Jᵀ * D * J‖) * ‖Jᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Jᵀ * D * J‖) * 1 := by gcongr
      _ = _ := by ring

open scoped Matrix.Norms.L2Operator Classical in
private theorem tileChart_schur_le
    (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (hc : 16 * s.chartN ≤ s.rc) (x x' : TileField (b * q)) (y y' : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖squareSchur b q s x y - squareSchur b q s x' y'‖ ≤ t ↔
      OpLe (schurS (bdry ℝ (chartSide s))
          (chartPencil s.M (4 - s.E) (chartSide s) (x ∘ chartSite b q s) -
            y • pointProj ℝ (chartMid s)) -
        schurS (bdry ℝ (chartSide s))
          (chartPencil s.M (4 - s.E) (chartSide s) (x' ∘ chartSite b q s) -
            y' • pointProj ℝ (chartMid s))) t := by
  obtain ⟨e, he, hP⟩ := tileChart_equiv hr hc
  obtain ⟨J, hJ, hB⟩ := tileChart_coupling hr hc
  have : Nonempty (Bd (chartSide s)) := ⟨(0, (chartMid s).1)⟩
  have hS : ∀ (x : TileField (b * q)) (y : ℝ), squareSchur b q s x y =
      Jᵀ * schurS (bdry ℝ (chartSide s))
        (chartPencil s.M (4 - s.E) (chartSide s) (x ∘ chartSite b q s) -
          y • pointProj ℝ (chartMid s)) * J := by
    intro x y
    set B := (tileHop (b * q)).submatrix (Subtype.val : tileSquare b q (16 * s.chartN) → _)
      (Subtype.val : ↥(tileSquare b q (16 * s.chartN))ᶜ → _) with hBdef
    have hB' : B.submatrix e id = bdry ℝ (chartSide s) * J := by
      ext i z
      rw [hBdef, Matrix.submatrix_apply, Matrix.submatrix_apply, he]
      exact hB i z
    change Bᵀ * (squarePencil b q s x y)⁻¹ * B = _
    rw [tileChart_relabel e B (squarePencil b q s x y), hB', hP]
    unfold schurS
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hS, hS, ← Matrix.sub_mul, ← Matrix.mul_sub, tileChart_norm_pad J hJ,
    tileChart_norm_le_iff _ ht]

/-- (29.9) [eq:P34] for a tile, in terms of the pencil and the Schur term of §29.1 [sub:map-1]. -/
theorem exteriorOK_chart (hr : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q)
    (hc : 16 * s.chartN ≤ s.rc) (t : Tile b q) (ℓ : t.Lab) (x : TileField (b * q)) :
    t.ExteriorOK s ℓ x ↔ ∀ y : ℝ, |y| ≤ s.R →
      let A := chartPencil s.M (4 - s.E) (chartSide s) (t.chg ℓ y x ∘ chartSite b q s)
      let A' := chartPencil s.M (4 - s.E) (chartSide s) (x ∘ chartSite b q s) -
        y • pointProj ℝ (chartMid s)
      IsUnit A.det ∧ IsUnit A'.det ∧
        OpLe (schurS (bdry ℝ (chartSide s)) A - schurS (bdry ℝ (chartSide s)) A')
          (Real.exp (-(s.a₀ * s.v))) := by
  unfold Tile.ExteriorOK
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  have h0 : chartPencil s.M (4 - s.E) (chartSide s) (t.chg ℓ y x ∘ chartSite b q s) -
      (0 : ℝ) • pointProj ℝ (chartMid s) =
      chartPencil s.M (4 - s.E) (chartSide s) (t.chg ℓ y x ∘ chartSite b q s) := by
    rw [zero_smul, sub_zero]
  dsimp only
  rw [tileChart_det hr hc, tileChart_det hr hc,
    tileChart_schur_le hr hc _ _ _ _ (Real.exp_nonneg _), h0]

/-- In the fine regime the central square has the parameters of Proposition 23 [pr:chart]. -/
theorem chartPar_of_isFine {u₀ Cr : ℝ} (h : s.IsFine) (hv : 0 < s.v) (hu : u₀ ≤ s.v)
    (hM : 1 ≤ s.M) (hl : Real.log s.M ≤ 13 * s.v) (hd : |4 - s.E| * s.M ≤ 2 * s.v) :
    ChartPar s.Bch Cr u₀ s.v s.M (4 - s.E) s.chartN (chartSide s)
      (min ⌈Cr * s.v ^ 3⌉₊ (4 * chartSide s)) := by
  have hK : s.chartK ^ (-2 : ℝ) = s.v ^ (-(24 * s.Bch)) := by
    unfold TileScale.chartK
    rw [← Real.rpow_mul hv.le]
    ring_nf
  have hK' : s.chartK ^ (100000 : ℝ) = s.v ^ (1200000 * s.Bch) := by
    unfold TileScale.chartK
    rw [← Real.rpow_mul hv.le]
    ring_nf
  refine ⟨hu, hM, hl, hd, ?_, ?_, ?_, ?_, rfl⟩
  · unfold TileScale.chartN
    rw [hK]
  · rw [← hK']
    exact h
  · unfold chartSide
    omega
  · unfold chartSide
    omega

end AndersonEdge
