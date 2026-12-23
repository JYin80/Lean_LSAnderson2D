module

public import Anderson2D.Transmission.Resonant.Cell
public import Anderson2D.Transmission.Resonant.WavePacket
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# One long edge between two small boxes, §37.5.3

If the neighbourhood of a diagonal segment lies in a set of free rows and the segment is long
compared with `log L`, some entry of the inverse between the two end balls is at least `c r^{−2}`.
-/

@[expose] public section

open Matrix Filter MeasureTheory

noncomputable section

namespace Anderson2D.Transmission.Resonant

/-! ### Integer bookkeeping of the cut-off tube

In the coordinates `(n, l)` along the segment (slice `n`, transversal position `l`, deviation
`l − σ n` from the line `l = σ n`), the tube of §37.5.3 [step:W3] is the slab
`s ≤ n ≤ t`, `|l − σ n| ≤ K₄`. -/

/-- The indicator, as an integer, of the slab `s ≤ n ≤ t`, `|l − σ n| ≤ K` in the coordinates
`(n, l)`: the tube `𝒯` of §37.5.3 [step:W3]. -/
def long_chi (σ s t K n l : ℤ) : ℤ :=
  if s ≤ n ∧ n ≤ t ∧ -K ≤ l - σ * n ∧ l - σ * n ≤ K then 1 else 0

/-- The indicator, as an integer, of the end positions slice `n = p`, `|l − σ q| ≤ K` at which the
end commutators of §37.5.3 [step:W3] retain a wave value. -/
def long_ret (σ K p q n l : ℤ) : ℤ :=
  if n = p ∧ -K ≤ l - σ * q ∧ l - σ * q ≤ K then 1 else 0

/-- The coefficient of the neighbour at slice `n + 1` in the commutator of the tube cut-off
with the free operator, after removing the retained end commutators (§37.5.3 [step:W3]). -/
def long_cPn (σ s t K₄ K₅ n l : ℤ) : ℤ :=
  long_chi σ s t K₄ (n + 1) l - long_chi σ s t K₄ n l - long_ret σ K₅ (s - 1) s n l +
    long_ret σ K₅ t t n l

/-- The coefficient of the neighbour at slice `n − 1`, as `long_cPn`. -/
def long_cMn (σ s t K₄ K₅ n l : ℤ) : ℤ :=
  long_chi σ s t K₄ (n - 1) l - long_chi σ s t K₄ n l + long_ret σ K₅ s s n l -
    long_ret σ K₅ (t + 1) t n l

/-- The coefficient of the neighbour at `l + 1` in the commutator of the tube cut-off with the
free operator (§37.5.3 [step:W3]). -/
def long_cPl (σ s t K₄ n l : ℤ) : ℤ := long_chi σ s t K₄ n (l + 1) - long_chi σ s t K₄ n l

/-- The coefficient of the neighbour at `l − 1`, as `long_cPl`. -/
def long_cMl (σ s t K₄ n l : ℤ) : ℤ := long_chi σ s t K₄ n (l - 1) - long_chi σ s t K₄ n l

/-- The positions `(n, l)` in the decay window of (37.17) [eq:W2a]: slices `−1 ≤ n ≤ r + 1`
and deviation `K₅ ≤ |l − σ n| ≤ K₄ + 1`. -/
def long_reg (σ r K₄ K₅ n l : ℤ) : Prop :=
  -1 ≤ n ∧ n ≤ r + 1 ∧ (K₅ ≤ l - σ * n ∨ l - σ * n ≤ -K₅) ∧ -(K₄ + 1) ≤ l - σ * n ∧
    l - σ * n ≤ K₄ + 1

/-- The positions `(n, l)` at which a commutator entry can be nonzero: slices
`−2 ≤ n ≤ r + 2` and deviation `|l − σ n| ≤ K₄ + 2`. -/
def long_sup (σ r K₄ n l : ℤ) : Prop :=
  -2 ≤ n ∧ n ≤ r + 2 ∧ -(K₄ + 2) ≤ l - σ * n ∧ l - σ * n ≤ K₄ + 2

/-- Each coefficient of the commutator with the free operator that is not retained in an end
commutator is `0` or `±1` and is nonzero only next to a position in the decay window. -/
private theorem le_coef_pn (σ s t K₄ K₅ r n l : ℤ) (hσ : σ = 1 ∨ σ = -1) (h0 : 0 ≤ s)
    (hst : s + 2 ≤ t) (htr : t ≤ r) (hK : K₅ + 2 ≤ K₄) :
    long_cPn σ s t K₄ K₅ n l = 0 ∨ ((long_cPn σ s t K₄ K₅ n l = 1 ∨ long_cPn σ s t K₄ K₅ n l = -1) ∧
      long_reg σ r K₄ K₅ (n + 1) l ∧ long_sup σ r K₄ n l) := by
  unfold long_cPn long_chi long_ret long_reg long_sup
  rcases hσ with rfl | rfl <;> split_ifs <;> omega

/-- The coefficient of the neighbour at slice `n − 1`, as `le_coef_pn`. -/
private theorem le_coef_mn (σ s t K₄ K₅ r n l : ℤ) (hσ : σ = 1 ∨ σ = -1) (h0 : 0 ≤ s)
    (hst : s + 2 ≤ t) (htr : t ≤ r) (hK : K₅ + 2 ≤ K₄) :
    long_cMn σ s t K₄ K₅ n l = 0 ∨ ((long_cMn σ s t K₄ K₅ n l = 1 ∨ long_cMn σ s t K₄ K₅ n l = -1) ∧
      long_reg σ r K₄ K₅ (n - 1) l ∧ long_sup σ r K₄ n l) := by
  unfold long_cMn long_chi long_ret long_reg long_sup
  rcases hσ with rfl | rfl <;> split_ifs <;> omega

/-- The coefficient of the neighbour at `l + 1`, as `le_coef_pn`. -/
private theorem le_coef_pl (σ s t K₄ K₅ r n l : ℤ) (hσ : σ = 1 ∨ σ = -1) (h0 : 0 ≤ s)
    (htr : t ≤ r) (hK : K₅ + 2 ≤ K₄) :
    long_cPl σ s t K₄ n l = 0 ∨ ((long_cPl σ s t K₄ n l = 1 ∨ long_cPl σ s t K₄ n l = -1) ∧
      long_reg σ r K₄ K₅ n (l + 1) ∧ long_sup σ r K₄ n l) := by
  unfold long_cPl long_chi long_reg long_sup
  rcases hσ with rfl | rfl <;> split_ifs <;> omega

/-- The coefficient of the neighbour at `l − 1`, as `le_coef_pn`. -/
private theorem le_coef_ml (σ s t K₄ K₅ r n l : ℤ) (hσ : σ = 1 ∨ σ = -1) (h0 : 0 ≤ s)
    (htr : t ≤ r) (hK : K₅ + 2 ≤ K₄) :
    long_cMl σ s t K₄ n l = 0 ∨ ((long_cMl σ s t K₄ n l = 1 ∨ long_cMl σ s t K₄ n l = -1) ∧
      long_reg σ r K₄ K₅ n (l - 1) ∧ long_sup σ r K₄ n l) := by
  unfold long_cMl long_chi long_reg long_sup
  rcases hσ with rfl | rfl <;> split_ifs <;> omega

/-! ### Coordinates along the segment and the cut-off vectors -/

/-- The slice coordinate `n = σ₁ (y₁ − a₁)` of `y` along a segment leaving `a` in the first
coordinate direction `σ₁ = ±1`, §37.5.3 [step:W3]. -/
def long_n (σ₁ : ℤ) (a y : Plane) : ℤ := σ₁ * (y.1 - a.1)

/-- The transversal coordinate `l = y₂ − a₂` of `y`, §37.5.3 [step:W3]. -/
def long_l (a y : Plane) : ℤ := y.2 - a.2

/-- The point with coordinates `(n, l)` along the segment from `a`. -/
def long_pt (σ₁ : ℤ) (a : Plane) (n l : ℤ) : Plane := (a.1 + σ₁ * n, a.2 + l)

private theorem long_n_pN {σ₁ : ℤ} (h : σ₁ * σ₁ = 1) (a y : Plane) :
    long_n σ₁ a (y + (σ₁, 0)) = long_n σ₁ a y + 1 := by
  simp only [long_n, Prod.fst_add]; linear_combination h

private theorem long_n_mN {σ₁ : ℤ} (h : σ₁ * σ₁ = 1) (a y : Plane) :
    long_n σ₁ a (y - (σ₁, 0)) = long_n σ₁ a y - 1 := by
  simp only [long_n, Prod.fst_sub]; linear_combination -h

private theorem long_n_pL (σ₁ : ℤ) (a y : Plane) : long_n σ₁ a (y + (0, 1)) = long_n σ₁ a y := by
  simp [long_n]

private theorem long_n_mL (σ₁ : ℤ) (a y : Plane) : long_n σ₁ a (y - (0, 1)) = long_n σ₁ a y := by
  simp [long_n]

private theorem long_l_pN (σ₁ : ℤ) (a y : Plane) : long_l a (y + (σ₁, 0)) = long_l a y := by
  simp [long_l]

private theorem long_l_mN (σ₁ : ℤ) (a y : Plane) : long_l a (y - (σ₁, 0)) = long_l a y := by
  simp [long_l]

private theorem long_l_pL (a y : Plane) : long_l a (y + (0, 1)) = long_l a y + 1 := by
  simp [long_l]; ring

private theorem long_l_mL (a y : Plane) : long_l a (y - (0, 1)) = long_l a y - 1 := by
  simp [long_l]; ring

private theorem long_n_pt {σ₁ : ℤ} (h : σ₁ * σ₁ = 1) (a : Plane) (n l : ℤ) :
    long_n σ₁ a (long_pt σ₁ a n l) = n := by
  simp only [long_n, long_pt]; linear_combination n * h

private theorem long_l_pt (σ₁ : ℤ) (a : Plane) (n l : ℤ) : long_l a (long_pt σ₁ a n l) = l := by
  simp [long_l, long_pt]

private theorem long_pt_n_l {σ₁ : ℤ} (h : σ₁ * σ₁ = 1) (a y : Plane) :
    long_pt σ₁ a (long_n σ₁ a y) (long_l a y) = y := by
  simp only [long_pt, long_n, long_l]
  refine Prod.ext ?_ ?_
  · simp only; linear_combination (y.1 - a.1) * h
  · simp

/-- The four lattice neighbours, with the first coordinate direction `σ₁ = ±1` reflected. -/
private theorem le_nbr {σ₁ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (g : Plane → ℂ) (y : Plane) :
    g (y + (1, 0)) + g (y - (1, 0)) = g (y + (σ₁, 0)) + g (y - (σ₁, 0)) := by
  rcases hσ₁ with rfl | rfl
  · rfl
  · have h1 : y + ((1 : ℤ), (0 : ℤ)) = y - (-1, 0) := by ext <;> simp
    have h2 : y - ((1 : ℤ), (0 : ℤ)) = y + (-1, 0) := by ext <;> simp [sub_eq_add_neg]
    rw [h1, h2, add_comm]

/-- The cut-off `u = w` on the tube `𝒯` and `0` elsewhere (§37.5.3 [step:W3]), for a function `f`
on the plane. -/
def long_u (σ₁ σ s t K₄ : ℤ) (a : Plane) (f : Plane → ℂ) (y : Plane) : ℂ :=
  (long_chi σ s t K₄ (long_n σ₁ a y) (long_l a y) : ℂ) * f y

/-- The left end commutator at the vertical cut before slice `s`: the value of `f` at `(s, l)`
placed at `(s − 1, l)` and minus the value at `(s − 1, l)` placed at `(s, l)`, retaining
`|l − σ s| ≤ K₅` (§37.5.3 [step:W3]). -/
def long_ra (σ₁ σ s K₅ : ℤ) (a : Plane) (f : Plane → ℂ) (y : Plane) : ℂ :=
  (long_ret σ K₅ (s - 1) s (long_n σ₁ a y) (long_l a y) : ℂ) * f (y + (σ₁, 0)) -
    (long_ret σ K₅ s s (long_n σ₁ a y) (long_l a y) : ℂ) * f (y - (σ₁, 0))

/-- The right end commutator at the vertical cut after slice `t` (the reflected rule of
§37.5.3 [step:W3]). -/
def long_rb (σ₁ σ t K₅ : ℤ) (a : Plane) (f : Plane → ℂ) (y : Plane) : ℂ :=
  -(long_ret σ K₅ t t (long_n σ₁ a y) (long_l a y) : ℂ) * f (y + (σ₁, 0)) +
    (long_ret σ K₅ (t + 1) t (long_n σ₁ a y) (long_l a y) : ℂ) * f (y - (σ₁, 0))

/-- The remainder of the commutator: the removed ends, lateral commutators and corners of
§37.5.3 [step:W3] (the vector `e'`). -/
def long_err (σ₁ σ s t K₄ K₅ : ℤ) (a : Plane) (f : Plane → ℂ) (y : Plane) : ℂ :=
  (long_cPn σ s t K₄ K₅ (long_n σ₁ a y) (long_l a y) : ℂ) * f (y + (σ₁, 0)) +
  (long_cMn σ s t K₄ K₅ (long_n σ₁ a y) (long_l a y) : ℂ) * f (y - (σ₁, 0)) +
  (long_cPl σ s t K₄ (long_n σ₁ a y) (long_l a y) : ℂ) * f (y + (0, 1)) +
  (long_cMl σ s t K₄ (long_n σ₁ a y) (long_l a y) : ℂ) * f (y - (0, 1))

/-- The free operator `Adj − e` applied to the cut-off `u` of a solution `f` of `(Adj − e) f = 0`
is the sum of the two end commutators and the remainder (§37.5.3 [step:W3]). -/
private theorem le_decomp {σ₁ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (σ s t K₄ K₅ : ℤ) (a : Plane)
    (e : ℝ) (f : Plane → ℂ)
    (hf : ∀ y, f (y + (1, 0)) + f (y - (1, 0)) + f (y + (0, 1)) + f (y - (0, 1)) = e * f y)
    (y : Plane) :
    long_u σ₁ σ s t K₄ a f (y + (1, 0)) + long_u σ₁ σ s t K₄ a f (y - (1, 0)) +
      long_u σ₁ σ s t K₄ a f (y + (0, 1)) + long_u σ₁ σ s t K₄ a f (y - (0, 1)) -
      e * long_u σ₁ σ s t K₄ a f y =
    long_ra σ₁ σ s K₅ a f y + long_rb σ₁ σ t K₅ a f y + long_err σ₁ σ s t K₄ K₅ a f y := by
  have hσ : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have h1 := le_nbr hσ₁ f y
  have h2 := le_nbr hσ₁ (long_u σ₁ σ s t K₄ a f) y
  have hf' : f (y + (σ₁, 0)) + f (y - (σ₁, 0)) + f (y + (0, 1)) + f (y - (0, 1)) = e * f y := by
    rw [← h1]; exact hf y
  have e1 : long_u σ₁ σ s t K₄ a f (y + (σ₁, 0)) =
      (long_chi σ s t K₄ (long_n σ₁ a y + 1) (long_l a y) : ℂ) * f (y + (σ₁, 0)) := by
    simp only [long_u, long_n_pN hσ, long_l_pN]
  have e2 : long_u σ₁ σ s t K₄ a f (y - (σ₁, 0)) =
      (long_chi σ s t K₄ (long_n σ₁ a y - 1) (long_l a y) : ℂ) * f (y - (σ₁, 0)) := by
    simp only [long_u, long_n_mN hσ, long_l_mN]
  have e3 : long_u σ₁ σ s t K₄ a f (y + (0, 1)) =
      (long_chi σ s t K₄ (long_n σ₁ a y) (long_l a y + 1) : ℂ) * f (y + (0, 1)) := by
    simp only [long_u, long_n_pL, long_l_pL]
  have e4 : long_u σ₁ σ s t K₄ a f (y - (0, 1)) =
      (long_chi σ s t K₄ (long_n σ₁ a y) (long_l a y - 1) : ℂ) * f (y - (0, 1)) := by
    simp only [long_u, long_n_mL, long_l_mL]
  have hsum : long_u σ₁ σ s t K₄ a f (y + (1, 0)) + long_u σ₁ σ s t K₄ a f (y - (1, 0)) +
      long_u σ₁ σ s t K₄ a f (y + (0, 1)) + long_u σ₁ σ s t K₄ a f (y - (0, 1)) =
      long_u σ₁ σ s t K₄ a f (y + (σ₁, 0)) + long_u σ₁ σ s t K₄ a f (y - (σ₁, 0)) +
      long_u σ₁ σ s t K₄ a f (y + (0, 1)) + long_u σ₁ σ s t K₄ a f (y - (0, 1)) := by
    rw [← h2]
  rw [hsum, e1, e2, e3, e4]
  unfold long_ra long_rb long_err long_cPn long_cMn long_cPl long_cMl
  have hy : long_u σ₁ σ s t K₄ a f y =
      (long_chi σ s t K₄ (long_n σ₁ a y) (long_l a y) : ℂ) * f y := rfl
  rw [hy]
  push_cast
  linear_combination ((long_chi σ s t K₄ (long_n σ₁ a y) (long_l a y) : ℂ)) * hf'

/-! ### The cut-off vector in the matrix, and its end commutators -/

/-- The plane neighbours of `x`, in terms of `planeAdj`. -/
private theorem le_adj_iff (x y : Plane) :
    planeAdj y x ↔ y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
  simp only [planeAdj, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

/-- The sum over a finite set of the values at the four neighbours of `x`. -/
private theorem le_sum_adj (V : Finset Plane) (U : Plane → ℂ) (hU : ∀ y, U y ≠ 0 → y ∈ V)
    (x : Plane) :
    ∑ y ∈ V, (if planeAdj y x then U y else 0) =
      U (x + (1, 0)) + U (x - (1, 0)) + U (x + (0, 1)) + U (x - (0, 1)) := by
  set Nx : Finset Plane := {x + (1, 0), x - (1, 0), x + (0, 1), x - (0, 1)} with hNx
  have hN : ∀ y, planeAdj y x ↔ y ∈ Nx := by
    intro y
    rw [le_adj_iff]
    simp [hNx]
  calc ∑ y ∈ V, (if planeAdj y x then U y else 0)
      = ∑ y ∈ V ∪ Nx, (if planeAdj y x then U y else 0) := by
        refine Finset.sum_subset Finset.subset_union_left ?_
        intro y _ hyV
        by_cases h : U y = 0
        · simp [h]
        · exact absurd (hU y h) hyV
    _ = ∑ y ∈ Nx, (if planeAdj y x then U y else 0) := by
        symm
        refine Finset.sum_subset Finset.subset_union_right ?_
        intro y _ hyN
        have : ¬ planeAdj y x := fun h => hyN ((hN y).1 h)
        simp [this]
    _ = ∑ y ∈ Nx, U y := Finset.sum_congr rfl fun y hy => by simp [(hN y).2 hy]
    _ = _ := by
        rw [hNx, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        all_goals simp [Prod.ext_iff]
        all_goals omega

/-- If the rows of a complex symmetric `A` on the support of `U` are `Adj − e`, then `A` applied
to `U` is the free operator `Adj − e` applied to `U` on `V` (§37.5.3 [step:W3]). -/
private theorem le_mulVec (V F₀ : Finset Plane) (A : Matrix V V ℂ) (e : ℝ) (hFV : F₀ ⊆ V)
    (hA : Aᵀ = A)
    (hrow : ∀ x : V, (x : Plane) ∈ F₀ → ∀ y : V,
      A x y = (cellAdj V x y : ℂ) - if x = y then (e : ℂ) else 0)
    (U : Plane → ℂ) (hU : ∀ y, U y ≠ 0 → y ∈ F₀) (x : V) :
    (A *ᵥ fun y : V => U y) x =
      U ((x : Plane) + (1, 0)) + U ((x : Plane) - (1, 0)) + U ((x : Plane) + (0, 1)) +
        U ((x : Plane) - (0, 1)) - e * U x := by
  have hsym : ∀ y : V, A x y = A y x := fun y => by
    have := congrFun (congrFun hA y) x
    simpa [Matrix.transpose_apply] using this
  have step : ∀ y : V, A x y * U y =
      (if planeAdj (y : Plane) x then U y else 0) - (if y = x then (e : ℂ) * U y else 0) := by
    intro y
    by_cases hy : U y = 0
    · simp [hy]
    · have hyF : (y : Plane) ∈ F₀ := hU y hy
      rw [hsym y, hrow y hyF x]
      simp only [cellAdj, Matrix.of_apply, sub_mul]
      split_ifs <;> simp_all
  simp only [Matrix.mulVec, dotProduct, step, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' Finset.univ x (fun y => (e : ℂ) * U y)]
  simp only [Finset.mem_univ, ite_true]
  rw [← le_sum_adj V U (fun y hy => hFV (hU y hy)) x]
  rw [← Finset.sum_coe_sort V (fun y => if planeAdj y (x : Plane) then U y else 0)]

/-! ### Duality and bounds on pairings -/

/-- Transposition: for a symmetric `Γ`, the pairings with the end commutators on the same side
cancel in the difference of the two pairings (§37.5.3 [step:W3]). -/
private theorem le_duality {ι : Type*} [Fintype ι] (Γ : Matrix ι ι ℂ)
    (hΓ : Γᵀ = Γ) (a₁ b₁ e₁ a₂ b₂ e₂ : ι → ℂ) :
    a₂ ⬝ᵥ (Γ *ᵥ (a₁ + b₁ + e₁)) - a₁ ⬝ᵥ (Γ *ᵥ (a₂ + b₂ + e₂)) =
      a₂ ⬝ᵥ (Γ *ᵥ (b₁ + e₁)) - a₁ ⬝ᵥ (Γ *ᵥ (b₂ + e₂)) := by
  have hs : a₂ ⬝ᵥ (Γ *ᵥ a₁) = a₁ ⬝ᵥ (Γ *ᵥ a₂) := by
    rw [Matrix.dotProduct_mulVec, ← hΓ, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hΓ]
  simp only [add_assoc, Matrix.mulVec_add, dotProduct_add]
  linear_combination hs

/-- Cauchy–Schwarz for the bilinear pairing of complex vectors. -/
private theorem le_cs {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ‖x ⬝ᵥ y‖ ^ 2 ≤ (∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 := by
  have h1 : ‖x ⬝ᵥ y‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun i _ => (norm_mul _ _).le
  calc ‖x ⬝ᵥ y‖ ^ 2 ≤ (∑ i, ‖x i‖ * ‖y i‖) ^ 2 := by gcongr
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The pairing of two vectors of entries at most `2` supported in `Sa`, `Sb` through a matrix
whose entries between the supports are at most `M`: at most `4 M |Sa| |Sb|`. -/
private theorem le_cross {ι : Type*} [Fintype ι] (Γ : Matrix ι ι ℂ)
    (a b : ι → ℂ) (Sa Sb : Finset ι) (M : ℝ) (ha : ∀ p, a p ≠ 0 → p ∈ Sa)
    (hb : ∀ q, b q ≠ 0 → q ∈ Sb) (ha1 : ∀ p, ‖a p‖ ≤ 2) (hb1 : ∀ q, ‖b q‖ ≤ 2)
    (hM : ∀ p ∈ Sa, ∀ q ∈ Sb, ‖Γ p q‖ ≤ M) :
    ‖a ⬝ᵥ (Γ *ᵥ b)‖ ≤ 4 * M * (Sa.card * Sb.card) := by
  have h1 : a ⬝ᵥ (Γ *ᵥ b) = ∑ p ∈ Sa, ∑ q ∈ Sb, a p * (Γ p q * b q) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ Sa)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ Sb)]
      intro q _ hq
      have : b q = 0 := by by_contra h; exact hq (hb q h)
      simp [this]
    · intro p _ hp
      have : a p = 0 := by by_contra h; exact hp (ha p h)
      simp [this]
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ p ∈ Sa, ‖∑ q ∈ Sb, a p * (Γ p q * b q)‖ ≤ ∑ q ∈ Sb, 4 * M := by
    intro p hp
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [norm_mul, norm_mul]
    have := hM p hp q hq
    have hM0 : 0 ≤ M := (norm_nonneg _).trans this
    have h2 := ha1 p
    have h3 := hb1 q
    have h4 := norm_nonneg (a p)
    have h5 := norm_nonneg (b q)
    have h6 := norm_nonneg (Γ p q)
    calc ‖a p‖ * (‖Γ p q‖ * ‖b q‖) ≤ 2 * (M * 2) := by gcongr
      _ = 4 * M := by ring
  refine (Finset.sum_le_sum this).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The square sum of a vector of entries at most `C` supported in `S` is at most `|S| C²`. -/
private theorem le_sqsum_le {ι : Type*} [Fintype ι] (x : ι → ℂ) (S : Finset ι)
    (C : ℝ) (hx : ∀ i, x i ≠ 0 → i ∈ S) (hC : ∀ i, ‖x i‖ ≤ C) :
    ∑ i, ‖x i‖ ^ 2 ≤ S.card * C ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · calc ∑ i ∈ S, ‖x i‖ ^ 2 ≤ ∑ _i ∈ S, C ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := norm_nonneg (x i)
          have := hC i
          gcongr
      _ = S.card * C ^ 2 := by simp
  · intro i _ hi
    have : x i = 0 := by by_contra h; exact hi (hx i h)
    simp [this]

/-- The pairing of a vector `a` supported in `Sa` with `Γ e`, for `e` supported in `Se`, where
`‖Γ‖ ≤ Λ`: at most `8 r² Λ B` when `|Sa| ≤ r`, `|Se| ≤ r²`, `‖a‖ ≤ 2` and `‖e‖ ≤ 4 B`. -/
private theorem le_eterm {ι : Type*} [Fintype ι] (Γ : Matrix ι ι ℂ) (Λ B : ℝ)
    (hΛ0 : 0 ≤ Λ) (hB0 : 0 ≤ B) (hΓ : resOpLe Γ Λ) (a e : ι → ℂ) (Sa Se : Finset ι) (r : ℝ)
    (hr : 1 ≤ r) (hSa : (Sa.card : ℝ) ≤ r) (hSe : (Se.card : ℝ) ≤ r ^ 2)
    (ha : ∀ i, a i ≠ 0 → i ∈ Sa) (he : ∀ i, e i ≠ 0 → i ∈ Se) (ha1 : ∀ i, ‖a i‖ ≤ 2)
    (he1 : ∀ i, ‖e i‖ ≤ 4 * B) :
    ‖a ⬝ᵥ (Γ *ᵥ e)‖ ≤ 8 * r ^ 2 * Λ * B := by
  have h1 := le_cs a (Γ *ᵥ e)
  have h2 := le_sqsum_le a Sa 2 ha ha1
  have h3 := le_sqsum_le e Se (4 * B) he he1
  have h4 := hΓ e
  have hB4 : 0 ≤ (4 * B) ^ 2 := by positivity
  have hr0 : 0 ≤ r := by linarith
  have h5 : ∑ i, ‖e i‖ ^ 2 ≤ r ^ 2 * (4 * B) ^ 2 := by
    refine h3.trans ?_
    exact mul_le_mul_of_nonneg_right hSe hB4
  have h6 : ∑ i, ‖a i‖ ^ 2 ≤ r * 2 ^ 2 := h2.trans (mul_le_mul_of_nonneg_right hSa (by norm_num))
  have hΛ2 : 0 ≤ Λ ^ 2 := by positivity
  have h7 : ∑ i, ‖(Γ *ᵥ e) i‖ ^ 2 ≤ Λ ^ 2 * (r ^ 2 * (4 * B) ^ 2) :=
    h4.trans (mul_le_mul_of_nonneg_left h5 hΛ2)
  have hS0 : 0 ≤ ∑ i, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have h8 : ‖a ⬝ᵥ (Γ *ᵥ e)‖ ^ 2 ≤ (r * 2 ^ 2) * (Λ ^ 2 * (r ^ 2 * (4 * B) ^ 2)) :=
    h1.trans (mul_le_mul h6 h7 (Finset.sum_nonneg fun i _ => by positivity) (by positivity))
  have h9 : (r * 2 ^ 2) * (Λ ^ 2 * (r ^ 2 * (4 * B) ^ 2)) ≤ (8 * r ^ 2 * Λ * B) ^ 2 := by
    have : r ≤ r ^ 2 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg hΛ2 hB4) (sub_nonneg.2 this),
      mul_nonneg hΛ2 hB4, sq_nonneg r]
  have h10 := h8.trans h9
  exact le_of_sq_le_sq (by simpa using h10) (by positivity)

/-! ### Thin sets, balls and the tube -/

/-- The points of `V` in the slab `n₀ ≤ n ≤ n₁`, `|l − σ n| ≤ K`, in the coordinates along the
segment from `a`. -/
def long_thin (V : Finset Plane) (σ₁ σ : ℤ) (a : Plane) (n₀ n₁ : ℤ) (K : ℕ) : Finset V :=
  Finset.univ.filter fun x : V => n₀ ≤ long_n σ₁ a x ∧ long_n σ₁ a x ≤ n₁ ∧
    -(K : ℤ) ≤ long_l a x - σ * long_n σ₁ a x ∧ long_l a x - σ * long_n σ₁ a x ≤ K

private theorem mem_leThin {V : Finset Plane} {σ₁ σ : ℤ} {a : Plane} {n₀ n₁ : ℤ} {K : ℕ}
    (x : V) : x ∈ long_thin V σ₁ σ a n₀ n₁ K ↔ (n₀ ≤ long_n σ₁ a x ∧ long_n σ₁ a x ≤ n₁ ∧
      -(K : ℤ) ≤ long_l a x - σ * long_n σ₁ a x ∧ long_l a x - σ * long_n σ₁ a x ≤ K) := by
  simp [long_thin]

/-- A slab of `n₁ + 1 − n₀` slices and deviation at most `K` has at most
`(n₁ + 1 − n₀)(2K + 1)` points. -/
private theorem le_thin_card {σ₁ : ℤ} (hσ₁ : σ₁ * σ₁ = 1) (V : Finset Plane) (σ : ℤ)
    (a : Plane) (n₀ n₁ : ℤ) (K : ℕ) :
    (long_thin V σ₁ σ a n₀ n₁ K).card ≤ (n₁ + 1 - n₀).toNat * (2 * K + 1) := by
  have h : (long_thin V σ₁ σ a n₀ n₁ K).card ≤
      (Finset.Icc n₀ n₁ ×ˢ Finset.Icc (-(K : ℤ)) K).card := by
    apply Finset.card_le_card_of_injOn
      (fun x : V => (long_n σ₁ a (x : Plane), long_l a (x : Plane) - σ * long_n σ₁ a (x : Plane)))
    · intro x hx
      simp only [long_thin, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      apply Subtype.ext
      rw [← long_pt_n_l hσ₁ a (x : Plane), ← long_pt_n_l hσ₁ a (y : Plane), hxy.1]
      have : long_l a (x : Plane) = long_l a (y : Plane) := by rw [hxy.1] at hxy; linarith [hxy.2]
      rw [this]
  refine h.trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  congr 1
  omega

/-- A point whose coordinates `(n, l)` have modulus at most `M` is within distance `M` of `a`. -/
private theorem le_dist_a {σ₁ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (a x : Plane) (M : ℕ)
    (h1 : -(M : ℤ) ≤ long_n σ₁ a x ∧ long_n σ₁ a x ≤ M)
    (h2 : -(M : ℤ) ≤ long_l a x ∧ long_l a x ≤ M) :
    planeDist x a ≤ M := by
  unfold planeDist
  simp only [long_n, long_l] at h1 h2
  rw [max_le_iff]
  rcases hσ₁ with rfl | rfl <;> omega

/-- A point with `|n − r| ≤ M` and `|l − σ₂ r| ≤ M` is within distance `M` of the end
`a + (σ₁ r, σ₂ r)` of the segment. -/
private theorem le_dist_b {σ₁ σ₂ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (a x : Plane) (r M : ℕ)
    (h1 : -(M : ℤ) ≤ long_n σ₁ a x - r ∧ long_n σ₁ a x - r ≤ M)
    (h2 : -(M : ℤ) ≤ long_l a x - σ₂ * r ∧ long_l a x - σ₂ * r ≤ M) :
    planeDist x (a + (σ₁ * r, σ₂ * r)) ≤ M := by
  unfold planeDist
  simp only [long_n, long_l] at h1 h2
  rw [max_le_iff]
  simp only [Prod.fst_add, Prod.snd_add]
  rcases hσ₁ with rfl | rfl <;> omega

/-- A point of the slab `0 ≤ n ≤ r`, `|l − σ₂ n| ≤ K₄ ≤ ρ r / 4` lies in the `2ρr`-neighbourhood
of the segment from `a` to `a + (σ₁ r, σ₂ r)` (§37.5.3 [step:W3]). -/
private theorem le_tube_mem {σ₁ σ₂ : ℤ} (hσ₁ : σ₁ * σ₁ = 1) (ρ : ℝ) (hρ : 0 < ρ) (a y : Plane)
    (r K₄ : ℕ) (hr : 0 < r) (hK : (K₄ : ℝ) ≤ ρ * r / 4)
    (h : 0 ≤ long_n σ₁ a y ∧ long_n σ₁ a y ≤ r ∧ -(K₄ : ℤ) ≤ long_l a y - σ₂ * long_n σ₁ a y ∧
      long_l a y - σ₂ * long_n σ₁ a y ≤ K₄) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ |(y.1 : ℝ) - a.1 - t * σ₁ * r| ≤ 2 * ρ * r ∧
      |(y.2 : ℝ) - a.2 - t * σ₂ * r| ≤ 2 * ρ * r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨(long_n σ₁ a y : ℝ) / r, by
      have : (0 : ℝ) ≤ long_n σ₁ a y := by exact_mod_cast h.1
      positivity, by
      rw [div_le_one hrR]; exact_mod_cast h.2.1, ?_, ?_⟩
  · have e1 : (σ₁ : ℝ) * (long_n σ₁ a y : ℝ) = (y.1 : ℝ) - a.1 := by
      have : σ₁ * long_n σ₁ a y = y.1 - a.1 := by
        simp only [long_n]; linear_combination (y.1 - a.1) * hσ₁
      exact_mod_cast this
    have : (y.1 : ℝ) - a.1 - (long_n σ₁ a y : ℝ) / r * σ₁ * r = 0 := by
      field_simp; linarith
    rw [this]; simp only [abs_zero]; positivity
  · have e2 : ((long_l a y : ℤ) : ℝ) - σ₂ * (long_n σ₁ a y : ℝ) =
        (y.2 : ℝ) - a.2 - (long_n σ₁ a y : ℝ) / r * σ₂ * r := by
      simp only [long_l]; push_cast; field_simp
    rw [← e2]
    have h3 : |((long_l a y - σ₂ * long_n σ₁ a y : ℤ) : ℝ)| ≤ K₄ := by
      rw [← Int.cast_abs]; exact_mod_cast abs_le.2 ⟨h.2.2.1, h.2.2.2⟩
    push_cast at h3
    nlinarith [abs_nonneg ((long_l a y : ℝ) - σ₂ * (long_n σ₁ a y : ℝ)), mul_pos hρ hrR]

/-! ### Sizes and supports of the cut-off vectors and their end commutators -/

private theorem long_ret_cases (σ K p q n l : ℤ) :
    long_ret σ K p q n l = 0 ∨ long_ret σ K p q n l = 1 := by
  unfold long_ret; split_ifs <;> simp

private theorem long_ret_norm (σ K p q n l : ℤ) : ‖(long_ret σ K p q n l : ℂ)‖ ≤ 1 := by
  rcases long_ret_cases σ K p q n l with h | h <;> simp [h]

/-- The cut-off `u` is supported in the slab `s ≤ n ≤ t`, `|l − σ n| ≤ K₄`. -/
private theorem long_u_ne {σ₁ σ s t K₄ : ℤ} {a : Plane} {f : Plane → ℂ} {y : Plane}
    (h : long_u σ₁ σ s t K₄ a f y ≠ 0) :
    s ≤ long_n σ₁ a y ∧ long_n σ₁ a y ≤ t ∧ -K₄ ≤ long_l a y - σ * long_n σ₁ a y ∧
      long_l a y - σ * long_n σ₁ a y ≤ K₄ := by
  by_contra hc
  apply h
  unfold long_u long_chi
  split_ifs
  simp

/-- The left end commutator has entries of modulus at most `2`. -/
private theorem long_ra_norm (σ₁ σ s K₅ : ℤ) (a : Plane) (f : Plane → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1)
    (y : Plane) : ‖long_ra σ₁ σ s K₅ a f y‖ ≤ 2 := by
  unfold long_ra
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := long_ret_norm σ K₅ (s - 1) s (long_n σ₁ a y) (long_l a y)
  have h2 := long_ret_norm σ K₅ s s (long_n σ₁ a y) (long_l a y)
  have h3 := hf (y + (σ₁, 0))
  have h4 := hf (y - (σ₁, 0))
  have := norm_nonneg (f (y + (σ₁, 0)))
  have := norm_nonneg (f (y - (σ₁, 0)))
  have := norm_nonneg (long_ret σ K₅ (s - 1) s (long_n σ₁ a y) (long_l a y) : ℂ)
  have := norm_nonneg (long_ret σ K₅ s s (long_n σ₁ a y) (long_l a y) : ℂ)
  nlinarith

/-- The right end commutator has entries of modulus at most `2`. -/
private theorem long_rb_norm (σ₁ σ t K₅ : ℤ) (a : Plane) (f : Plane → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1)
    (y : Plane) : ‖long_rb σ₁ σ t K₅ a f y‖ ≤ 2 := by
  unfold long_rb
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg]
  have h1 := long_ret_norm σ K₅ t t (long_n σ₁ a y) (long_l a y)
  have h2 := long_ret_norm σ K₅ (t + 1) t (long_n σ₁ a y) (long_l a y)
  have h3 := hf (y + (σ₁, 0))
  have h4 := hf (y - (σ₁, 0))
  have := norm_nonneg (f (y + (σ₁, 0)))
  have := norm_nonneg (f (y - (σ₁, 0)))
  have := norm_nonneg (long_ret σ K₅ t t (long_n σ₁ a y) (long_l a y) : ℂ)
  have := norm_nonneg (long_ret σ K₅ (t + 1) t (long_n σ₁ a y) (long_l a y) : ℂ)
  nlinarith

/-- The left end commutator is supported in the two slices at the cut, within `K₅ + 1` of the
line. -/
private theorem long_ra_ne {σ₁ σ s K₅ : ℤ} (hσ : σ = 1 ∨ σ = -1) {a : Plane} {f : Plane → ℂ}
    {y : Plane} (h : long_ra σ₁ σ s K₅ a f y ≠ 0) :
    s - 1 ≤ long_n σ₁ a y ∧ long_n σ₁ a y ≤ s ∧ -(K₅ + 1) ≤ long_l a y - σ * long_n σ₁ a y ∧
      long_l a y - σ * long_n σ₁ a y ≤ K₅ + 1 := by
  by_contra hc
  apply h
  unfold long_ra long_ret
  rcases hσ with rfl | rfl <;>
    (split_ifs <;> first | (simp; done) | (exfalso; apply hc; omega))

/-- The right end commutator is supported in the two slices at the cut, within `K₅ + 1` of the
line. -/
private theorem long_rb_ne {σ₁ σ t K₅ : ℤ} (hσ : σ = 1 ∨ σ = -1) {a : Plane} {f : Plane → ℂ}
    {y : Plane} (h : long_rb σ₁ σ t K₅ a f y ≠ 0) :
    t ≤ long_n σ₁ a y ∧ long_n σ₁ a y ≤ t + 1 ∧ -(K₅ + 1) ≤ long_l a y - σ * long_n σ₁ a y ∧
      long_l a y - σ * long_n σ₁ a y ≤ K₅ + 1 := by
  by_contra hc
  apply h
  unfold long_rb long_ret
  rcases hσ with rfl | rfl <;>
    (split_ifs <;> first | (simp; done) | (exfalso; apply hc; omega))

/-- A term `c x` with `c ∈ {0, ±1}` that can be nonzero only near the decay window. -/
private theorem le_term {c : ℤ} {R S : Prop} {x : ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (hc : c = 0 ∨ ((c = 1 ∨ c = -1) ∧ R ∧ S)) (hx : R → ‖x‖ ≤ B) :
    ‖(c : ℂ) * x‖ ≤ B ∧ ((c : ℂ) * x ≠ 0 → S) := by
  rcases hc with h | ⟨h, hR, hS⟩
  · simp [h, hB0]
  · refine ⟨?_, fun _ => hS⟩
    rcases h with rfl | rfl <;> simpa using hx hR

private theorem le_norm_add4 (x y z w : ℂ) : ‖x + y + z + w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
  calc ‖x + y + z + w‖ ≤ ‖x + y + z‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ‖x + y‖ + ‖z‖ + ‖w‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by gcongr; exact norm_add_le _ _

/-- The remainder of the commutator is at most `4 B` at each point when `f` is at most `B` in
the decay window, and it is supported near the window (§37.5.3 [step:W3]). -/
private theorem le_err {σ₁ σ s t K₄ K₅ r : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ : σ = 1 ∨ σ = -1)
    (h0 : 0 ≤ s) (hst : s + 2 ≤ t) (htr : t ≤ r) (hK : K₅ + 2 ≤ K₄) (a : Plane)
    (f : Plane → ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z, long_reg σ r K₄ K₅ (long_n σ₁ a z) (long_l a z) → ‖f z‖ ≤ B) (y : Plane) :
    ‖long_err σ₁ σ s t K₄ K₅ a f y‖ ≤ 4 * B ∧
      (long_err σ₁ σ s t K₄ K₅ a f y ≠ 0 → long_sup σ r K₄ (long_n σ₁ a y) (long_l a y)) := by
  have hs : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  obtain ⟨b1, s1⟩ := le_term (S := long_sup σ r K₄ (long_n σ₁ a y) (long_l a y)) hB0
    (le_coef_pn σ s t K₄ K₅ r (long_n σ₁ a y) (long_l a y) hσ h0 hst htr hK)
    (fun hR => hB (y + (σ₁, 0)) (by rwa [long_n_pN hs, long_l_pN]))
  obtain ⟨b2, s2⟩ := le_term (S := long_sup σ r K₄ (long_n σ₁ a y) (long_l a y)) hB0
    (le_coef_mn σ s t K₄ K₅ r (long_n σ₁ a y) (long_l a y) hσ h0 hst htr hK)
    (fun hR => hB (y - (σ₁, 0)) (by rwa [long_n_mN hs, long_l_mN]))
  obtain ⟨b3, s3⟩ := le_term (S := long_sup σ r K₄ (long_n σ₁ a y) (long_l a y)) hB0
    (le_coef_pl σ s t K₄ K₅ r (long_n σ₁ a y) (long_l a y) hσ h0 htr hK)
    (fun hR => hB (y + (0, 1)) (by rwa [long_n_pL, long_l_pL]))
  obtain ⟨b4, s4⟩ := le_term (S := long_sup σ r K₄ (long_n σ₁ a y) (long_l a y)) hB0
    (le_coef_ml σ s t K₄ K₅ r (long_n σ₁ a y) (long_l a y) hσ h0 htr hK)
    (fun hR => hB (y - (0, 1)) (by rwa [long_n_mL, long_l_mL]))
  unfold long_err
  refine ⟨?_, fun hne => ?_⟩
  · exact (le_norm_add4 _ _ _ _).trans (by linarith)
  · by_contra hS
    apply hne
    have z1 : (long_cPn σ s t K₄ K₅ (long_n σ₁ a y) (long_l a y) : ℂ) * f (y + (σ₁, 0)) = 0 :=
      by_contra fun h => hS (s1 h)
    have z2 : (long_cMn σ s t K₄ K₅ (long_n σ₁ a y) (long_l a y) : ℂ) * f (y - (σ₁, 0)) = 0 :=
      by_contra fun h => hS (s2 h)
    have z3 : (long_cPl σ s t K₄ (long_n σ₁ a y) (long_l a y) : ℂ) * f (y + (0, 1)) = 0 :=
      by_contra fun h => hS (s3 h)
    have z4 : (long_cMl σ s t K₄ (long_n σ₁ a y) (long_l a y) : ℂ) * f (y - (0, 1)) = 0 :=
      by_contra fun h => hS (s4 h)
    rw [z1, z2, z3, z4]; simp

/-! ### The tail of the flux -/

private theorem le_summable : Summable (fun k : ℤ => 1 / (1 + |(k : ℝ)|) ^ 2) := by
  have hs := (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 (by norm_num)
  refine hs.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
  have hk : 1 / 2 ≤ |(k : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 k with hk | hk
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]; linarith
  have hk2 : |(k : ℝ) + 1 / 2| ≤ 1 + |(k : ℝ)| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  rw [Real.rpow_two]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hk2 2)

/-- The constant `∑_k (1 + |k|)^{−2}` bounding the tails of the decay (37.17) [eq:W2a]. -/
def long_sumConst : ℝ := ∑' k : ℤ, 1 / (1 + |(k : ℝ)|) ^ 2

private theorem le_summable_shift (m : ℤ) :
    Summable (fun l : ℤ => 1 / (1 + |((l - m : ℤ) : ℝ)|) ^ 2) :=
  (Equiv.summable_iff (Equiv.subRight m)).2 le_summable

private theorem le_tsum_shift (m : ℤ) :
    ∑' l : ℤ, 1 / (1 + |((l - m : ℤ) : ℝ)|) ^ 2 = long_sumConst :=
  Equiv.tsum_eq (Equiv.subRight m) (fun k : ℤ => 1 / (1 + |(k : ℝ)|) ^ 2)

/-- The part of the flux (37.19) [eq:W3] across the cut between slices `3` and `4` outside the
window `|l − 4σ| ≤ K₅` is at most `4 B² ∑_k (1 + |k|)^{−2}`, by the decay (37.17) [eq:W2a]. -/
private theorem le_tail {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (ρ : ℝ) (r K₅ : ℕ) (B : ℝ)
    (hB0 : 0 ≤ B) (w : Plane → ℂ) (hr : 2 ≤ r) (hK5 : ρ * r / 8 ≤ K₅)
    (hdec : ∀ n l : ℤ, -2 ≤ n → n ≤ r + 2 → ρ * r / 8 ≤ |((l - σ * n : ℤ) : ℝ)| →
      ‖w (n, l)‖ ≤ B / (1 + |((l - σ * n : ℤ) : ℝ)|))
    (hs : Summable fun l : ℤ => star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l)) :
    ‖(∑' l : ℤ, (star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l))) -
      ∑ l ∈ Finset.Icc (4 * σ - K₅) (4 * σ + K₅),
        (star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l))‖ ≤ 4 * B ^ 2 * long_sumConst := by
  set g : ℤ → ℂ := fun l => star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l) with hg
  set C : Finset ℤ := Finset.Icc (4 * σ - K₅) (4 * σ + K₅) with hC
  have hsplit : (∑' l : ℤ, g l) - ∑ l ∈ C, g l = ∑' l : ((C : Set ℤ)ᶜ : Set ℤ), g l := by
    rw [← hs.sum_add_tsum_compl (s := C)]; ring
  rw [hsplit]
  set h : ℤ → ℝ := fun l => 4 * B ^ 2 * (1 / (1 + |((l - 4 * σ : ℤ) : ℝ)|) ^ 2) with hh
  have hhs : Summable h := (le_summable_shift (4 * σ)).mul_left _
  have hpt : ∀ l : ℤ, l ∉ C → ‖g l‖ ≤ h l := by
    intro l hl
    have hl' : l < 4 * σ - K₅ ∨ 4 * σ + K₅ < l := by
      simp only [hC, Finset.mem_Icc, not_and_or, not_le] at hl; exact hl
    have e4 : ((l - σ * 4 : ℤ) : ℝ) = ((l - 4 * σ : ℤ) : ℝ) := by push_cast; ring
    have hD4 : (K₅ : ℝ) + 1 ≤ |((l - 4 * σ : ℤ) : ℝ)| := by
      rw [le_abs]
      rcases hl' with h | h
      · right
        have h1 : (l - 4 * σ : ℤ) ≤ -((K₅ : ℤ) + 1) := by omega
        have h2 := (Int.cast_le (R := ℝ)).2 h1
        push_cast at h2 ⊢; linarith
      · left
        have h1 : ((K₅ : ℤ) + 1) ≤ (l - 4 * σ : ℤ) := by omega
        have h2 := (Int.cast_le (R := ℝ)).2 h1
        push_cast at h2 ⊢; linarith
    have hσabs : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hD34 : |((l - 4 * σ : ℤ) : ℝ)| - 1 ≤ |((l - σ * 3 : ℤ) : ℝ)| := by
      have h1 := abs_sub_abs_le_abs_sub ((l - 4 * σ : ℤ) : ℝ) ((l - σ * 3 : ℤ) : ℝ)
      have hab : ((l - 4 * σ : ℤ) : ℝ) - ((l - σ * 3 : ℤ) : ℝ) = -(σ : ℝ) := by
        push_cast; ring
      rw [hab, abs_neg, hσabs] at h1
      linarith
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have h3 := hdec 3 l (by norm_num) (by omega) (by linarith)
    have h4 := hdec 4 l (by norm_num) (by omega) (by rw [e4]; linarith)
    rw [e4] at h4
    set x₃ := |((l - σ * 3 : ℤ) : ℝ)| with hx₃
    set x₄ := |((l - 4 * σ : ℤ) : ℝ)| with hx₄
    have hx₄1 : 1 ≤ x₄ := by have : (0 : ℝ) ≤ K₅ := Nat.cast_nonneg _; linarith
    have hx₃0 : 0 ≤ x₃ := abs_nonneg _
    have hx₄0 : 0 ≤ x₄ := abs_nonneg _
    have hw3 : 0 ≤ ‖w (3, l)‖ := norm_nonneg _
    have hw4 : 0 ≤ ‖w (4, l)‖ := norm_nonneg _
    have hhalf : (1 + x₄) / 2 ≤ 1 + x₃ := by linarith
    have h3' : ‖w (3, l)‖ ≤ 2 * B / (1 + x₄) := by
      refine h3.trans ?_
      rw [show 2 * B / (1 + x₄) = B / ((1 + x₄) / 2) by field_simp]
      exact div_le_div_of_nonneg_left hB0 (by positivity) hhalf
    have hg1 : ‖g l‖ ≤ 2 * ‖w (3, l)‖ * ‖w (4, l)‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star, norm_star]; linarith
    calc ‖g l‖ ≤ 2 * ‖w (3, l)‖ * ‖w (4, l)‖ := hg1
      _ ≤ 2 * (2 * B / (1 + x₄)) * (B / (1 + x₄)) := by gcongr
      _ = h l := by rw [hh]; simp only [← hx₄]; field_simp; ring
  have hsub : Summable (fun x : ((C : Set ℤ)ᶜ : Set ℤ) => h x) := hhs.subtype _
  have hnn : ∀ l, 0 ≤ h l := fun l => by positivity
  refine (tsum_of_norm_bounded hsub.hasSum (fun x => hpt x x.property)).trans ?_
  refine (hhs.tsum_subtype_le h _ hnn).trans (le_of_eq ?_)
  rw [hh, tsum_mul_left, le_tsum_shift]

/-! ### The pairing of the end commutator with the cut-off vector -/

/-- A sum over `V` of a function supported in one slice and a finite set of transversal positions
is the sum over those positions. -/
private theorem le_slice_sum {σ₁ : ℤ} (hσ₁ : σ₁ * σ₁ = 1) (V : Finset Plane) (a : Plane)
    (n : ℤ) (C : Finset ℤ) (H : Plane → ℂ)
    (hsupp : ∀ x, H x ≠ 0 → long_n σ₁ a x = n ∧ long_l a x ∈ C)
    (hV : ∀ l ∈ C, long_pt σ₁ a n l ∈ V) :
    ∑ x : V, H x = ∑ l ∈ C, H (long_pt σ₁ a n l) := by
  rw [Finset.sum_coe_sort V H]
  have hinj : Set.InjOn (long_pt σ₁ a n) (C : Set ℤ) := by
    intro l _ l' _ h
    have := congrArg (long_l a) h
    rwa [long_l_pt, long_l_pt] at this
  rw [← Finset.sum_image (f := H) (g := long_pt σ₁ a n) (s := C)
    (fun l hl l' hl' h => hinj hl hl' h)]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    exact hV l hl
  · intro x _ hx
    by_contra hne
    obtain ⟨h1, h2⟩ := hsupp x hne
    apply hx
    refine Finset.mem_image.2 ⟨long_l a x, h2, ?_⟩
    have : x = long_pt σ₁ a (long_n σ₁ a x) (long_l a x) := (long_pt_n_l hσ₁ a x).symm
    rw [h1] at this
    exact this.symm

/-- The pairing of the left end commutator of `w̄` at the cut before slice `4` with the cut-off
`u` of `w` is minus the part of the flux (37.19) [eq:W3] across the cut between slices `3` and
`4` inside the window `|l − 4σ| ≤ K₅` (§37.5.3 [step:W3]). -/
private theorem le_flux {σ₁ σ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ : σ = 1 ∨ σ = -1) (ρ : ℝ)
    (hρ : 0 < ρ) (V F₀ : Finset Plane) (hFV : F₀ ⊆ V) (a : Plane) (r K₄ K₅ : ℕ) (hr : 8 ≤ r)
    (hK : K₅ + 2 ≤ K₄) (hK4 : (K₄ : ℝ) ≤ ρ * r / 4)
    (hT : ∀ y : Plane, (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ |(y.1 : ℝ) - a.1 - t * σ₁ * r| ≤ 2 * ρ * r ∧
      |(y.2 : ℝ) - a.2 - t * σ * r| ≤ 2 * ρ * r) → y ∈ F₀) (w : Plane → ℂ) :
    (fun x : V => long_ra σ₁ σ 4 K₅ a (fun y => star (w (long_n σ₁ a y, long_l a y))) x) ⬝ᵥ
        (fun x : V => long_u σ₁ σ 0 r K₄ a (fun y => w (long_n σ₁ a y, long_l a y)) x) =
      -∑ l ∈ Finset.Icc (4 * σ - K₅) (4 * σ + K₅),
        (star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l)) := by
  have hs : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  set C : Finset ℤ := Finset.Icc (4 * σ - K₅) (4 * σ + K₅) with hC
  have hmem : ∀ n : ℤ, (n = 3 ∨ n = 4) → ∀ l ∈ C, long_pt σ₁ a n l ∈ V := by
    intro n hn l hl
    apply hFV; apply hT
    refine le_tube_mem hs ρ hρ a _ r K₄ (by omega) hK4 ?_
    rw [long_n_pt hs, long_l_pt]
    simp only [hC, Finset.mem_Icc] at hl
    rcases hσ with rfl | rfl <;> rcases hn with rfl | rfl <;> omega
  set f₁ : Plane → ℂ := fun y => w (long_n σ₁ a y, long_l a y) with hf₁
  set f₂ : Plane → ℂ := fun y => star (w (long_n σ₁ a y, long_l a y)) with hf₂
  set H₃ : Plane → ℂ := fun x => (long_ret σ K₅ (4 - 1) 4 (long_n σ₁ a x) (long_l a x) : ℂ) *
    f₂ (x + (σ₁, 0)) * long_u σ₁ σ 0 r K₄ a f₁ x with hH₃
  set H₄ : Plane → ℂ := fun x => -((long_ret σ K₅ 4 4 (long_n σ₁ a x) (long_l a x) : ℂ) *
    f₂ (x - (σ₁, 0))) * long_u σ₁ σ 0 r K₄ a f₁ x with hH₄
  have hsplit : (fun x : V => long_ra σ₁ σ 4 K₅ a f₂ x) ⬝ᵥ
      (fun x : V => long_u σ₁ σ 0 r K₄ a f₁ x) =
      (∑ x : V, H₃ x) + ∑ x : V, H₄ x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hH₃, hH₄, long_ra]
    ring
  have s3 : ∑ x : V, H₃ x = ∑ l ∈ C, star (w (4, l)) * w (3, l) := by
    rw [le_slice_sum hs V a 3 C H₃ ?_ (hmem 3 (Or.inl rfl))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp only [hC, Finset.mem_Icc] at hl
      have e1 : long_ret σ K₅ (4 - 1) 4 3 l = 1 := by
        unfold long_ret
        split_ifs with h
        · rfl
        · exfalso; apply h; omega
      have e2 : long_chi σ 0 r K₄ 3 l = 1 := by
        unfold long_chi
        split_ifs with h
        · rfl
        · exfalso; apply h; rcases hσ with rfl | rfl <;> omega
      simp only [hH₃, hf₂, hf₁, long_u, long_n_pN hs, long_l_pN, long_n_pt hs, long_l_pt, e1,
        e2]
      norm_num
    · intro x hx
      by_contra hne
      apply hx
      have : long_ret σ K₅ (4 - 1) 4 (long_n σ₁ a x) (long_l a x) = 0 := by
        unfold long_ret
        split_ifs with h
        · exfalso; apply hne
          refine ⟨by omega, ?_⟩
          simp only [hC, Finset.mem_Icc]; omega
        · rfl
      simp only [hH₃, this, Int.cast_zero, zero_mul]
  have s4 : ∑ x : V, H₄ x = ∑ l ∈ C, -(star (w (3, l)) * w (4, l)) := by
    rw [le_slice_sum hs V a 4 C H₄ ?_ (hmem 4 (Or.inr rfl))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp only [hC, Finset.mem_Icc] at hl
      have e1 : long_ret σ K₅ 4 4 4 l = 1 := by
        unfold long_ret
        split_ifs with h
        · rfl
        · exfalso; apply h; omega
      have e2 : long_chi σ 0 r K₄ 4 l = 1 := by
        unfold long_chi
        split_ifs with h
        · rfl
        · exfalso; apply h; rcases hσ with rfl | rfl <;> omega
      simp only [hH₄, hf₂, hf₁, long_u, long_n_mN hs, long_l_mN, long_n_pt hs, long_l_pt, e1,
        e2]
      norm_num
    · intro x hx
      by_contra hne
      apply hx
      have : long_ret σ K₅ 4 4 (long_n σ₁ a x) (long_l a x) = 0 := by
        unfold long_ret
        split_ifs with h
        · exfalso; apply hne
          refine ⟨by omega, ?_⟩
          simp only [hC, Finset.mem_Icc]; omega
        · rfl
      simp [hH₄, this]
  rw [hsplit, s3, s4, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-! ### The choice of the cut-off scales -/

/-- The integer scales `K₄ ≈ ρr/4` and `K₅ ≈ ρr/5` of the tube and of the retained end
commutators (§37.5.3 [step:W3]), with the size relations used below, once `ρ r ≥ 40`. -/
private theorem le_numeric (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 100) (r : ℕ)
    (hr : 40 ≤ ρ * r) :
    ∃ K₄ K₅ : ℕ, K₅ + 2 ≤ K₄ ∧ (K₄ : ℝ) ≤ ρ * r / 4 ∧ ρ * r / 8 ≤ K₅ ∧
      (K₅ : ℝ) + 6 ≤ ρ * r ∧ 4 * K₅ + 6 ≤ r ∧ (r + 5) * (2 * K₄ + 5) ≤ r * r ∧ 4000 ≤ r := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hρr0 : 0 ≤ ρ * r := by positivity
  have hr4000 : (4000 : ℝ) ≤ r := by
    by_contra h
    push Not at h
    nlinarith
  have hr4 : 4000 ≤ r := by exact_mod_cast hr4000
  refine ⟨⌊ρ * r / 4⌋₊, ⌊ρ * r / 5⌋₊, ?_, Nat.floor_le (by positivity), ?_, ?_, ?_, ?_, hr4⟩
  · have h1 := Nat.lt_floor_add_one (ρ * r / 4)
    have h2 := Nat.floor_le (show 0 ≤ ρ * r / 5 by positivity)
    have : (⌊ρ * r / 5⌋₊ : ℝ) + 1 < ⌊ρ * r / 4⌋₊ := by linarith
    have : ⌊ρ * r / 5⌋₊ + 1 < ⌊ρ * r / 4⌋₊ := by exact_mod_cast this
    omega
  · have h1 := Nat.lt_floor_add_one (ρ * r / 5)
    linarith
  · have h2 := Nat.floor_le (show 0 ≤ ρ * r / 5 by positivity)
    linarith
  · have h2 := Nat.floor_le (show 0 ≤ ρ * r / 5 by positivity)
    have : (4 * ⌊ρ * r / 5⌋₊ + 6 : ℝ) ≤ r := by
      have : ρ * r ≤ r / 100 := by nlinarith
      linarith
    exact_mod_cast this
  · have h2 := Nat.floor_le (show 0 ≤ ρ * r / 4 by positivity)
    have hK : (⌊ρ * r / 4⌋₊ : ℝ) ≤ r / 400 := by
      have : ρ * r ≤ r / 100 := by nlinarith
      linarith
    have : ((r : ℝ) + 5) * (2 * ⌊ρ * r / 4⌋₊ + 5) ≤ r * r := by
      nlinarith
    exact_mod_cast this

/-! ### The pairing inequality for one long edge -/

/-- The wave packet `w` of §37.5.3, transported to the coordinates `(n, l)` along the segment, is
again a solution of the free equation. -/
private theorem le_free_f {σ₁ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (a : Plane) (e : ℝ)
    (w : Plane → ℂ)
    (hw : ∀ x, w (x + (1, 0)) + w (x - (1, 0)) + w (x + (0, 1)) + w (x - (0, 1)) = e * w x)
    (y : Plane) :
    w (long_n σ₁ a (y + (1, 0)), long_l a (y + (1, 0))) +
      w (long_n σ₁ a (y - (1, 0)), long_l a (y - (1, 0))) +
      w (long_n σ₁ a (y + (0, 1)), long_l a (y + (0, 1))) +
      w (long_n σ₁ a (y - (0, 1)), long_l a (y - (0, 1))) = e * w (long_n σ₁ a y, long_l a y) := by
  have h := le_nbr hσ₁ w (long_n σ₁ a y, long_l a y)
  have e1 : (long_n σ₁ a (y + (1, 0)), long_l a (y + (1, 0))) =
      (long_n σ₁ a y, long_l a y) + (σ₁, 0) :=
    Prod.ext (by simp only [long_n, Prod.fst_add]; ring) (by simp [long_l])
  have e2 : (long_n σ₁ a (y - (1, 0)), long_l a (y - (1, 0))) =
      (long_n σ₁ a y, long_l a y) - (σ₁, 0) :=
    Prod.ext (by simp only [long_n, Prod.fst_sub]; ring) (by simp [long_l])
  have e3 : (long_n σ₁ a (y + (0, 1)), long_l a (y + (0, 1))) =
      (long_n σ₁ a y, long_l a y) + (0, 1) :=
    Prod.ext (by simp [long_n]) (by simp [long_l]; ring)
  have e4 : (long_n σ₁ a (y - (0, 1)), long_l a (y - (0, 1))) =
      (long_n σ₁ a y, long_l a y) - (0, 1) :=
    Prod.ext (by simp [long_n]) (by simp [long_l]; ring)
  rw [e1, e2, e3, e4]
  have := hw (long_n σ₁ a y, long_l a y)
  linear_combination this - h

/-- The pairing inequality of §37.5.3 [step:W3]: with a wave packet `w` along the segment and the
entries of `A⁻¹` between the two end balls at most `M`, the flux `c √r` across a cut is at most
`8 M r²` plus the error terms from the lateral commutators and the tails. -/
private theorem le_core {σ₁ σ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ : σ = 1 ∨ σ = -1) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 100) (c B Λ M : ℝ) (hc : 0 < c) (hB0 : 0 ≤ B) (hΛ0 : 0 ≤ Λ)
    (hM0 : 0 ≤ M) (r : ℕ) (hr : 40 ≤ ρ * r) (e : ℝ) (V F₀ : Finset Plane) (A : Matrix V V ℂ)
    (hFV : F₀ ⊆ V) (hA : Aᵀ = A) (hunit : IsUnit A.det) (hΓ : resOpLe A⁻¹ Λ)
    (hrow : ∀ x : V, (x : Plane) ∈ F₀ → ∀ y : V,
      A x y = (cellAdj V x y : ℂ) - if x = y then (e : ℂ) else 0)
    (a : Plane)
    (hT : ∀ y : Plane, (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ |(y.1 : ℝ) - a.1 - t * σ₁ * r| ≤ 2 * ρ * r ∧
      |(y.2 : ℝ) - a.2 - t * σ * r| ≤ 2 * ρ * r) → y ∈ F₀)
    (w : Plane → ℂ)
    (hfree : ∀ x, w (x + (1, 0)) + w (x - (1, 0)) + w (x + (0, 1)) + w (x - (0, 1)) = e * w x)
    (hw1 : ∀ x, ‖w x‖ ≤ 1)
    (hdec : ∀ n l : ℤ, -2 ≤ n → n ≤ r + 2 → ρ * r / 8 ≤ |((l - σ * n : ℤ) : ℝ)| →
      ‖w (n, l)‖ ≤ B / (1 + |((l - σ * n : ℤ) : ℝ)|))
    (hflux : c * Real.sqrt r ≤
      ‖∑' l : ℤ, (star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l))‖)
    (hM : ∀ i j : V, (planeDist i a : ℝ) ≤ ρ * r →
      (planeDist j (a + (σ₁ * r, σ * r)) : ℝ) ≤ ρ * r → ‖A⁻¹ i j‖ ≤ M) :
    c * Real.sqrt r ≤ 8 * M * r ^ 2 + 16 * r ^ 2 * Λ * B + 4 * B ^ 2 * long_sumConst := by
  have hs : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  obtain ⟨K₄, K₅, hK45, hK4, hK5d, hK5b, hcard5, hcard4, hr4000⟩ := le_numeric ρ hρ hρ' r hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hrpos : 0 < r := by omega
  have hr2 : 2 ≤ r := by omega
  set Γ : Matrix V V ℂ := A⁻¹ with hΓdef
  have hΓs : Γᵀ = Γ := by rw [hΓdef, Matrix.transpose_nonsing_inv, hA]
  have hΓA : Γ * A = 1 := Matrix.nonsing_inv_mul A hunit
  -- the wave packet in the coordinates along the segment
  set f₁ : Plane → ℂ := fun y => w (long_n σ₁ a y, long_l a y) with hf₁
  set f₂ : Plane → ℂ := fun y => star (f₁ y) with hf₂
  have hf₁free : ∀ y, f₁ (y + (1, 0)) + f₁ (y - (1, 0)) + f₁ (y + (0, 1)) + f₁ (y - (0, 1)) =
      e * f₁ y := fun y => le_free_f hσ₁ a e w hfree y
  have hf₂free : ∀ y, f₂ (y + (1, 0)) + f₂ (y - (1, 0)) + f₂ (y + (0, 1)) + f₂ (y - (0, 1)) =
      e * f₂ y := by
    intro y
    have := congrArg star (hf₁free y)
    simpa only [hf₂, star_add, star_mul', Complex.star_def, Complex.conj_ofReal] using this
  have hf₁b : ∀ y, ‖f₁ y‖ ≤ 1 := fun y => hw1 _
  have hf₂b : ∀ y, ‖f₂ y‖ ≤ 1 := fun y => by simpa [hf₂] using hf₁b y
  have hB₁ : ∀ z, long_reg σ r K₄ K₅ (long_n σ₁ a z) (long_l a z) → ‖f₁ z‖ ≤ B := by
    intro z hz
    obtain ⟨h1, h2, h3, h4, h5⟩ := hz
    have hD : ρ * r / 8 ≤ |((long_l a z - σ * long_n σ₁ a z : ℤ) : ℝ)| := by
      refine hK5d.trans ?_
      rw [le_abs]
      rcases h3 with h | h
      · left; exact_mod_cast h
      · right
        have : ((long_l a z - σ * long_n σ₁ a z : ℤ) : ℝ) ≤ -(K₅ : ℤ) := by exact_mod_cast h
        push_cast at this ⊢; linarith
    have := hdec (long_n σ₁ a z) (long_l a z) (by omega) (by omega) hD
    exact this.trans (div_le_self hB0
      (by linarith [abs_nonneg ((long_l a z - σ * long_n σ₁ a z : ℤ) : ℝ)]))
  have hB₂ : ∀ z, long_reg σ r K₄ K₅ (long_n σ₁ a z) (long_l a z) → ‖f₂ z‖ ≤ B := fun z hz => by
    simpa [hf₂] using hB₁ z hz
  -- the cut-off vectors and their end commutators
  obtain ⟨u, hu_def⟩ : ∃ u : V → ℂ, ∀ x : V, u x = long_u σ₁ σ 0 r K₄ a f₁ x :=
    ⟨fun x => long_u σ₁ σ 0 r K₄ a f₁ x, fun _ => rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v : V → ℂ, ∀ x : V, v x = long_u σ₁ σ 4 ((r : ℤ) - 4) K₄ a f₂ x :=
    ⟨fun x => long_u σ₁ σ 4 ((r : ℤ) - 4) K₄ a f₂ x, fun _ => rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : V → ℂ, ∀ x : V, a₁ x = long_ra σ₁ σ 0 K₅ a f₁ x :=
    ⟨fun x => long_ra σ₁ σ 0 K₅ a f₁ x, fun _ => rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : V → ℂ, ∀ x : V, b₁ x = long_rb σ₁ σ r K₅ a f₁ x :=
    ⟨fun x => long_rb σ₁ σ r K₅ a f₁ x, fun _ => rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : V → ℂ, ∀ x : V, e₁ x = long_err σ₁ σ 0 r K₄ K₅ a f₁ x :=
    ⟨fun x => long_err σ₁ σ 0 r K₄ K₅ a f₁ x, fun _ => rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : V → ℂ, ∀ x : V, a₂ x = long_ra σ₁ σ 4 K₅ a f₂ x :=
    ⟨fun x => long_ra σ₁ σ 4 K₅ a f₂ x, fun _ => rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : V → ℂ, ∀ x : V, b₂ x = long_rb σ₁ σ ((r : ℤ) - 4) K₅ a f₂ x :=
    ⟨fun x => long_rb σ₁ σ ((r : ℤ) - 4) K₅ a f₂ x, fun _ => rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : V → ℂ,
      ∀ x : V, e₂ x = long_err σ₁ σ 4 ((r : ℤ) - 4) K₄ K₅ a f₂ x :=
    ⟨fun x => long_err σ₁ σ 4 ((r : ℤ) - 4) K₄ K₅ a f₂ x, fun _ => rfl⟩
  have hUmem : ∀ (s t : ℤ), 0 ≤ s → t ≤ r → ∀ (f : Plane → ℂ) (y : Plane),
      long_u σ₁ σ s t K₄ a f y ≠ 0 → y ∈ F₀ := by
    intro s t hs0 htr f y hy
    obtain ⟨h1, h2, h3, h4⟩ := long_u_ne hy
    exact hT y (le_tube_mem hs ρ hρ a y r K₄ hrpos hK4 ⟨by omega, by omega, h3, h4⟩)
  have hAu : A *ᵥ u = a₁ + b₁ + e₁ := by
    funext x
    have h1 : u = fun y : V => long_u σ₁ σ 0 r K₄ a f₁ y := funext hu_def
    rw [h1, le_mulVec V F₀ A e hFV hA hrow _ (hUmem 0 r (le_refl _) le_rfl f₁) x,
      Pi.add_apply, Pi.add_apply, ha₁, hb₁, he₁]
    exact le_decomp hσ₁ σ 0 r K₄ K₅ a e f₁ hf₁free x
  have hAv : A *ᵥ v = a₂ + b₂ + e₂ := by
    funext x
    have h1 : v = fun y : V => long_u σ₁ σ 4 ((r : ℤ) - 4) K₄ a f₂ y := funext hv_def
    rw [h1, le_mulVec V F₀ A e hFV hA hrow _ (hUmem 4 ((r : ℤ) - 4) (by norm_num) (by omega) f₂) x,
      Pi.add_apply, Pi.add_apply, ha₂, hb₂, he₂]
    exact le_decomp hσ₁ σ 4 ((r : ℤ) - 4) K₄ K₅ a e f₂ hf₂free x
  have hu' : u = Γ *ᵥ (a₁ + b₁ + e₁) := by
    rw [← hAu, Matrix.mulVec_mulVec, hΓA, Matrix.one_mulVec]
  have hv' : v = Γ *ᵥ (a₂ + b₂ + e₂) := by
    rw [← hAv, Matrix.mulVec_mulVec, hΓA, Matrix.one_mulVec]
  have hdual := le_duality Γ hΓs a₁ b₁ e₁ a₂ b₂ e₂
  rw [← hu', ← hv'] at hdual
  -- the left pairing vanishes
  have hz : a₁ ⬝ᵥ v = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : a₁ x = 0
    · simp [h1]
    · by_cases h2 : v x = 0
      · simp [h2]
      · rw [ha₁] at h1
        rw [hv_def] at h2
        have := long_ra_ne hσ h1
        have := long_u_ne h2
        omega
  -- supports, sizes and balls
  have hK45' : (K₅ : ℤ) + 2 ≤ K₄ := by exact_mod_cast hK45
  have hsa₁ : ∀ x, a₁ x ≠ 0 → x ∈ long_thin V σ₁ σ a (-1) 0 (K₅ + 1) := by
    intro x hx
    rw [ha₁] at hx
    have := long_ra_ne hσ hx
    rw [mem_leThin]; omega
  have hsa₂ : ∀ x, a₂ x ≠ 0 → x ∈ long_thin V σ₁ σ a 3 4 (K₅ + 1) := by
    intro x hx
    rw [ha₂] at hx
    have := long_ra_ne hσ hx
    rw [mem_leThin]; omega
  have hsb₁ : ∀ x, b₁ x ≠ 0 → x ∈ long_thin V σ₁ σ a (r : ℤ) ((r : ℤ) + 1) (K₅ + 1) := by
    intro x hx
    rw [hb₁] at hx
    have := long_rb_ne hσ hx
    rw [mem_leThin]; omega
  have hsb₂ : ∀ x, b₂ x ≠ 0 → x ∈ long_thin V σ₁ σ a ((r : ℤ) - 4) ((r : ℤ) - 3) (K₅ + 1) := by
    intro x hx
    rw [hb₂] at hx
    have := long_rb_ne hσ hx
    rw [mem_leThin]; omega
  have ha₁b : ∀ x, ‖a₁ x‖ ≤ 2 := fun x => by rw [ha₁]; exact long_ra_norm σ₁ σ 0 K₅ a f₁ hf₁b x
  have ha₂b : ∀ x, ‖a₂ x‖ ≤ 2 := fun x => by rw [ha₂]; exact long_ra_norm σ₁ σ 4 K₅ a f₂ hf₂b x
  have hb₁b : ∀ x, ‖b₁ x‖ ≤ 2 := fun x => by rw [hb₁]; exact long_rb_norm σ₁ σ r K₅ a f₁ hf₁b x
  have hb₂b : ∀ x, ‖b₂ x‖ ≤ 2 := fun x => by
    rw [hb₂]; exact long_rb_norm σ₁ σ ((r : ℤ) - 4) K₅ a f₂ hf₂b x
  have he₁' : ∀ x : V, ‖e₁ x‖ ≤ 4 * B ∧
      (e₁ x ≠ 0 → x ∈ long_thin V σ₁ σ a (-2) ((r : ℤ) + 2) (K₄ + 2)) := by
    intro x
    have h := le_err hσ₁ hσ (s := 0) (t := r) (r := r) (K₄ := K₄) (K₅ := K₅) (by norm_num)
      (by omega) le_rfl hK45' a f₁ B hB0 hB₁ x
    rw [he₁]
    refine ⟨h.1, fun hx => ?_⟩
    have := h.2 hx
    rw [mem_leThin]; unfold long_sup at this; omega
  have he₂' : ∀ x : V, ‖e₂ x‖ ≤ 4 * B ∧
      (e₂ x ≠ 0 → x ∈ long_thin V σ₁ σ a (-2) ((r : ℤ) + 2) (K₄ + 2)) := by
    intro x
    have h := le_err hσ₁ hσ (s := 4) (t := (r : ℤ) - 4) (r := r) (K₄ := K₄) (K₅ := K₅)
      (by norm_num) (by omega) (by omega) hK45' a f₂ B hB0 hB₂ x
    rw [he₂]
    refine ⟨h.1, fun hx => ?_⟩
    have := h.2 hx
    rw [mem_leThin]; unfold long_sup at this; omega
  have card2 : ∀ n₀ n₁ : ℤ, n₁ + 1 - n₀ = 2 →
      ((long_thin V σ₁ σ a n₀ n₁ (K₅ + 1)).card : ℝ) ≤ r := by
    intro n₀ n₁ h
    have h1 := le_thin_card hs V σ a n₀ n₁ (K₅ + 1)
    have h2 : (n₁ + 1 - n₀).toNat = 2 := by omega
    rw [h2] at h1
    have h3 : (long_thin V σ₁ σ a n₀ n₁ (K₅ + 1)).card ≤ r := h1.trans (by omega)
    exact_mod_cast h3
  have cardE : ((long_thin V σ₁ σ a (-2) ((r : ℤ) + 2) (K₄ + 2)).card : ℝ) ≤ (r : ℝ) ^ 2 := by
    have h1 := le_thin_card hs V σ a (-2) ((r : ℤ) + 2) (K₄ + 2)
    have h2 : ((r : ℤ) + 2 + 1 - -2).toNat = r + 5 := by omega
    rw [h2] at h1
    have h3 : (long_thin V σ₁ σ a (-2) ((r : ℤ) + 2) (K₄ + 2)).card ≤ r * r :=
      h1.trans (by nlinarith [hcard4])
    rw [sq]; exact_mod_cast h3
  have ball_a : ∀ (x : V) (n₀ n₁ : ℤ), -5 ≤ n₀ → n₁ ≤ 5 →
      x ∈ long_thin V σ₁ σ a n₀ n₁ (K₅ + 1) → (planeDist (x : Plane) a : ℝ) ≤ ρ * r := by
    intro x n₀ n₁ h0 h1 hx
    rw [mem_leThin] at hx
    have h2 : planeDist (x : Plane) a ≤ K₅ + 6 :=
      le_dist_a hσ₁ a x (K₅ + 6) (by omega) (by rcases hσ with rfl | rfl <;> omega)
    have h3 : (planeDist (x : Plane) a : ℝ) ≤ ((K₅ + 6 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3; linarith
  have ball_b : ∀ (x : V) (n₀ n₁ : ℤ), (r : ℤ) - 5 ≤ n₀ → n₁ ≤ r + 5 →
      x ∈ long_thin V σ₁ σ a n₀ n₁ (K₅ + 1) →
        (planeDist (x : Plane) (a + (σ₁ * r, σ * r)) : ℝ) ≤ ρ * r := by
    intro x n₀ n₁ h0 h1 hx
    rw [mem_leThin] at hx
    have h2 : planeDist (x : Plane) (a + (σ₁ * r, σ * r)) ≤ K₅ + 6 :=
      le_dist_b hσ₁ a x r (K₅ + 6) (by omega) (by rcases hσ with rfl | rfl <;> omega)
    have h3 : (planeDist (x : Plane) (a + (σ₁ * r, σ * r)) : ℝ) ≤ ((K₅ + 6 : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3; linarith
  -- the pairings
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hcross : ∀ (a' b' : V → ℂ) (Sa Sb : Finset V), (∀ p, a' p ≠ 0 → p ∈ Sa) →
      (∀ q, b' q ≠ 0 → q ∈ Sb) → (∀ p, ‖a' p‖ ≤ 2) → (∀ q, ‖b' q‖ ≤ 2) →
      (∀ p ∈ Sa, (planeDist (p : Plane) a : ℝ) ≤ ρ * r) →
      (∀ q ∈ Sb, (planeDist (q : Plane) (a + (σ₁ * r, σ * r)) : ℝ) ≤ ρ * r) →
      (Sa.card : ℝ) ≤ r → (Sb.card : ℝ) ≤ r → ‖a' ⬝ᵥ (Γ *ᵥ b')‖ ≤ 4 * M * r ^ 2 := by
    intro a' b' Sa Sb ha hb ha1 hb1 hpa hpb hca hcb
    refine (le_cross Γ a' b' Sa Sb M ha hb ha1 hb1
      fun p hp q hq => hM p q (hpa p hp) (hpb q hq)).trans ?_
    have : (Sa.card : ℝ) * Sb.card ≤ r * r := mul_le_mul hca hcb (Nat.cast_nonneg _) hr0
    nlinarith
  have hX1 : ‖a₂ ⬝ᵥ (Γ *ᵥ b₁)‖ ≤ 4 * M * r ^ 2 :=
    hcross a₂ b₁ _ _ hsa₂ hsb₁ ha₂b hb₁b
      (fun p hp => ball_a p 3 4 (by norm_num) (by norm_num) hp)
      (fun q hq => ball_b q r (r + 1) (by omega) (by omega) hq)
      (card2 3 4 (by norm_num)) (card2 r (r + 1) (by omega))
  have hX2 : ‖a₁ ⬝ᵥ (Γ *ᵥ b₂)‖ ≤ 4 * M * r ^ 2 :=
    hcross a₁ b₂ _ _ hsa₁ hsb₂ ha₁b hb₂b
      (fun p hp => ball_a p (-1) 0 (by norm_num) (by norm_num) hp)
      (fun q hq => ball_b q (r - 4) (r - 3) (by omega) (by omega) hq)
      (card2 (-1) 0 (by norm_num)) (card2 ((r : ℤ) - 4) ((r : ℤ) - 3) (by omega))
  have hY1 : ‖a₂ ⬝ᵥ (Γ *ᵥ e₁)‖ ≤ 8 * (r : ℝ) ^ 2 * Λ * B :=
    le_eterm Γ Λ B hΛ0 hB0 hΓ a₂ e₁ _ _ r hr1 (card2 3 4 (by norm_num)) cardE hsa₂
      (fun x hx => (he₁' x).2 hx) ha₂b (fun x => (he₁' x).1)
  have hY2 : ‖a₁ ⬝ᵥ (Γ *ᵥ e₂)‖ ≤ 8 * (r : ℝ) ^ 2 * Λ * B :=
    le_eterm Γ Λ B hΛ0 hB0 hΓ a₁ e₂ _ _ r hr1 (card2 (-1) 0 (by norm_num)) cardE hsa₁
      (fun x hx => (he₂' x).2 hx) ha₁b (fun x => (he₂' x).1)
  -- the flux
  have hflux' : a₂ ⬝ᵥ u = -∑ l ∈ Finset.Icc (4 * σ - K₅) (4 * σ + K₅),
      (star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l)) := by
    have h1 : a₂ = fun x : V => long_ra σ₁ σ 4 K₅ a f₂ x := funext ha₂
    have h2 : u = fun x : V => long_u σ₁ σ 0 r K₄ a f₁ x := funext hu_def
    rw [h1, h2]
    exact le_flux hσ₁ hσ ρ hρ V F₀ hFV a r K₄ K₅ (by omega) hK45 hK4 hT w
  have hS : Summable (fun l : ℤ => star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l)) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns, norm_zero] at hflux
    have : 0 < c * Real.sqrt r := by positivity
    linarith
  have htail := le_tail hσ ρ r K₅ B hB0 w hr2 hK5d hdec hS
  have hlow : c * Real.sqrt r - 4 * B ^ 2 * long_sumConst ≤ ‖a₂ ⬝ᵥ u‖ := by
    rw [hflux', norm_neg]
    have := norm_sub_norm_le (∑' l : ℤ, (star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l)))
      (∑ l ∈ Finset.Icc (4 * σ - K₅) (4 * σ + K₅),
        (star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l)))
    linarith
  have hid : a₂ ⬝ᵥ u = (a₂ ⬝ᵥ (Γ *ᵥ b₁) + a₂ ⬝ᵥ (Γ *ᵥ e₁)) -
      (a₁ ⬝ᵥ (Γ *ᵥ b₂) + a₁ ⬝ᵥ (Γ *ᵥ e₂)) := by
    have := hdual
    rw [hz, sub_zero, Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add] at this
    exact this
  have hup : ‖a₂ ⬝ᵥ u‖ ≤ 4 * M * r ^ 2 + 8 * (r : ℝ) ^ 2 * Λ * B +
      (4 * M * r ^ 2 + 8 * (r : ℝ) ^ 2 * Λ * B) := by
    rw [hid]
    refine (norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_))
    · linarith
    · linarith
  linarith

/-! ### The constants of the long edge -/

/-- The error terms of the pairing inequality, `(16 |C| r² + 4 |C|² S) e^{−(3 c/4) r}`, are at most
`c' / 4` for all large `r`. -/
private theorem le_asymp (c Cw cw S : ℝ) (hc : 0 < c) (hcw : 0 < cw) :
    ∃ R : ℝ, ∀ r : ℝ, R ≤ r →
      (16 * |Cw| * r ^ 2 + 4 * |Cw| ^ 2 * S) * Real.exp (-(3 * cw / 4) * r) ≤ c / 4 := by
  have hl : 0 < 3 * cw / 4 := by positivity
  have h2 : Tendsto (fun r : ℝ => r ^ 2 * Real.exp (-(3 * cw / 4) * r)) atTop (nhds 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hl)).div_const ((3 * cw / 4) ^ 2)
    rw [zero_div] at h
    refine h.congr fun r => ?_
    simp only [Function.comp, id]
    field_simp
  have h0 : Tendsto (fun r : ℝ => Real.exp (-(3 * cw / 4) * r)) atTop (nhds 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hl)
    refine h.congr fun r => ?_
    simp only [Function.comp, id]
    ring_nf
  have h3 : Tendsto (fun r : ℝ => (16 * |Cw| * r ^ 2 + 4 * |Cw| ^ 2 * S) *
      Real.exp (-(3 * cw / 4) * r)) atTop (nhds 0) := by
    have := (h2.const_mul (16 * |Cw|)).add (h0.const_mul (4 * |Cw| ^ 2 * S))
    rw [mul_zero, mul_zero, add_zero] at this
    refine this.congr fun r => ?_
    ring
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (h3.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c / 4)))
  exact ⟨R, hR⟩

/-- One long edge, §37.5.3, generic form: if the `2ρr`-neighbourhood of a diagonal
segment from `a` to `b` lies in a set `F₀` of free rows, `r ≥ C_ρ (1 + C₀) log L`, then some
`i ∈ B(a, ρr)`, `j ∈ B(b, ρr)` have `|Γ_{ij}| ≥ c_ρ r^{-2}`. -/
theorem long_edge (κ' ρ : ℝ) (hκ' : 0 < κ') (hρ : 0 < ρ) (hρ' : ρ < 1 / 100) :
    ∃ Cρ cρ : ℝ, 0 < cρ ∧ ∀ (C₀ : ℝ), 0 ≤ C₀ → ∀ (L : ℕ), 2 ≤ L → ∀ e : ℝ, |e| ≤ 4 - κ' →
      ∀ (V F₀ : Finset Plane) (A : Matrix V V ℂ), F₀ ⊆ V → Aᵀ = A → IsUnit A.det →
      resOpLe A ((L : ℝ) ^ C₀) → resOpLe A⁻¹ ((L : ℝ) ^ C₀) →
      (∀ x : V, (x : Plane) ∈ F₀ → (∀ y : Plane, planeAdj x y → y ∈ V) ∧
        ∀ y : V, A x y = (cellAdj V x y : ℂ) - if x = y then (e : ℂ) else 0) →
      ∀ (a : Plane) (σ₁ σ₂ : ℤ) (r : ℕ), (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
      Cρ * (1 + C₀) * Real.log L ≤ r →
      (∀ y : Plane, (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
          |(y.1 : ℝ) - a.1 - t * σ₁ * r| ≤ 2 * ρ * r ∧ |(y.2 : ℝ) - a.2 - t * σ₂ * r| ≤ 2 * ρ * r) →
        y ∈ F₀) →
      ∃ i j : V, (planeDist i a : ℝ) ≤ ρ * r ∧
        (planeDist j (a + (σ₁ * r, σ₂ * r)) : ℝ) ≤ ρ * r ∧
        cρ * (r : ℝ) ^ (-(2 : ℝ)) ≤ ‖A⁻¹ i j‖ := by
  obtain ⟨c, Cw, cw, r₀, hc, hcw, H⟩ := wave_packet κ' ρ hκ' hρ hρ'
  obtain ⟨R, hR⟩ := le_asymp c Cw cw long_sumConst hc hcw
  set Rs : ℝ := max (max R (r₀ : ℝ)) (max (40 / ρ) 1) with hRs
  have hRs1 : 1 ≤ Rs := (le_max_right _ _).trans' (le_max_right _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max (4 / cw) (Rs / Real.log 2), c / 32, by positivity, ?_⟩
  intro C₀ hC₀ L hL e he V F₀ A hFV hA hunit hAn hΓn hfree a σ₁ σ₂ r hσ₁ hσ₂ hr hT
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogL : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL2
  have hlogL0 : 0 ≤ Real.log L := hlog2.le.trans hlogL
  set Cρ : ℝ := max (4 / cw) (Rs / Real.log 2) with hCρ
  have hCρ0 : 0 < Cρ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hrRs : Rs ≤ r := by
    have h1 : Rs / Real.log 2 ≤ Cρ := le_max_right _ _
    calc Rs = Rs / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ Cρ * Real.log 2 := by gcongr
      _ ≤ Cρ * ((1 + C₀) * Real.log L) := by
          gcongr
          nlinarith
      _ = Cρ * (1 + C₀) * Real.log L := by ring
      _ ≤ r := hr
  have hrR : R ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hrRs)
  have hrr₀ : (r₀ : ℝ) ≤ r :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hrRs)
  have hr40 : 40 / ρ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hrRs)
  have hr1 : (1 : ℝ) ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hrRs)
  have hρr : 40 ≤ ρ * r := by
    rw [div_le_iff₀ hρ] at hr40
    linarith
  have hr0 : r₀ ≤ r := by exact_mod_cast hrr₀
  have hΛ : (L : ℝ) ^ C₀ ≤ Real.exp (cw * r / 4) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.2
    have h1 : 4 / cw ≤ Cρ := le_max_left _ _
    have h2 : 4 / cw * ((1 + C₀) * Real.log L) ≤ r := by
      calc 4 / cw * ((1 + C₀) * Real.log L) ≤ Cρ * ((1 + C₀) * Real.log L) := by gcongr
        _ = Cρ * (1 + C₀) * Real.log L := by ring
        _ ≤ r := hr
    have h3 : 4 * ((1 + C₀) * Real.log L) ≤ cw * r := by
      have := mul_le_mul_of_nonneg_left h2 hcw.le
      rw [show cw * (4 / cw * ((1 + C₀) * Real.log L)) = 4 * ((1 + C₀) * Real.log L) by
        field_simp] at this
      exact this
    nlinarith
  obtain ⟨w, h1, h2, h3, -, h5⟩ := H e he σ₂ hσ₂ r hr0
  set B : ℝ := |Cw| * Real.exp (-(cw * r)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hdec : ∀ n l : ℤ, -2 ≤ n → n ≤ r + 2 → ρ * r / 8 ≤ |((l - σ₂ * n : ℤ) : ℝ)| →
      ‖w (n, l)‖ ≤ B / (1 + |((l - σ₂ * n : ℤ) : ℝ)|) := by
    intro n l hn1 hn2 hD
    refine (h3 n l hn1 hn2 hD).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self Cw) (Real.exp_pos _).le) (by positivity)
  have hflux : c * Real.sqrt r ≤
      ‖∑' l : ℤ, (star (w (3, l)) * w (4, l) - star (w (4, l)) * w (3, l))‖ := by
    simpa using h5 3
  by_contra hcon
  push Not at hcon
  set M : ℝ := c / 32 * (r : ℝ) ^ (-(2 : ℝ)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hmain := le_core hσ₁ hσ₂ ρ hρ hρ' c B ((L : ℝ) ^ C₀) M hc hB0 (by positivity) hM0 r hρr e V
    F₀ A hFV hA hunit hΓn (fun x hx => (hfree x hx).2) a hT w h1 h2 hdec hflux
    (fun i j hi hj => (hcon i j hi hj).le)
  -- the numerical contradiction
  have hrpos : (0 : ℝ) < r := by linarith
  have hM2 : 8 * M * (r : ℝ) ^ 2 = c / 4 := by
    rw [hM, Real.rpow_neg hrpos.le, Real.rpow_two]
    field_simp
    ring
  have hE1 : 16 * (r : ℝ) ^ 2 * (L : ℝ) ^ C₀ * B ≤ 16 * |Cw| * (r : ℝ) ^ 2 *
      Real.exp (-(3 * cw / 4) * r) := by
    have h1 : (L : ℝ) ^ C₀ * B ≤ Real.exp (cw * r / 4) * (|Cw| * Real.exp (-(cw * r))) := by
      gcongr
    have h2 : Real.exp (cw * r / 4) * Real.exp (-(cw * r)) = Real.exp (-(3 * cw / 4) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 16 * (r : ℝ) ^ 2 * (L : ℝ) ^ C₀ * B = 16 * (r : ℝ) ^ 2 * ((L : ℝ) ^ C₀ * B) := by ring
      _ ≤ 16 * (r : ℝ) ^ 2 * (Real.exp (cw * r / 4) * (|Cw| * Real.exp (-(cw * r)))) := by
          gcongr
      _ = 16 * |Cw| * (r : ℝ) ^ 2 * (Real.exp (cw * r / 4) * Real.exp (-(cw * r))) := by ring
      _ = _ := by rw [h2]
  have hE2 : 4 * B ^ 2 * long_sumConst ≤
      4 * |Cw| ^ 2 * long_sumConst * Real.exp (-(3 * cw / 4) * r) := by
    have hS0 : 0 ≤ long_sumConst := tsum_nonneg fun k => by positivity
    have h1 : Real.exp (-(cw * r)) ^ 2 ≤ Real.exp (-(3 * cw / 4) * r) := by
      rw [← Real.exp_natCast_mul]
      apply Real.exp_le_exp.2
      push_cast
      nlinarith
    calc 4 * B ^ 2 * long_sumConst = 4 * |Cw| ^ 2 * long_sumConst * Real.exp (-(cw * r)) ^ 2 := by
          rw [hB]; ring
      _ ≤ _ := by gcongr
  have hφ := hR r hrR
  have hsq : (1 : ℝ) ≤ Real.sqrt r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hr1
  nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]

end Anderson2D.Transmission.Resonant
