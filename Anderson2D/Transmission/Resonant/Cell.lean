module

public import Anderson2D.MainDefs
public import Anderson2D.Transmission.Params
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# The resonant cell and the free shell, §37.4.1 and §37.5.1

The sets of the resonant cell, the lattice adjacency on a finite set of the plane, the cell
matrix with its Schur identity at the root, the embedding of the cell into the torus, and the
hypotheses of the propagation through the free shell.
-/

@[expose] public section

open Matrix Filter MeasureTheory

noncomputable section

namespace Anderson2D.Transmission.Resonant

/-- The core `C = {|x|_∞ ≤ L}` of §37.4.1. -/
def coreSet (L : ℕ) : Finset Plane :=
  Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L

/-- The cell `Ω`: the square of radius `10L` with its four corners removed, §37.4.1. -/
def cellSet (L : ℕ) : Finset Plane :=
  (Finset.Icc (-(10 * L : ℤ)) (10 * L) ×ˢ Finset.Icc (-(10 * L : ℤ)) (10 * L)).filter
    fun x => ¬ (x.1.natAbs = 10 * L ∧ x.2.natAbs = 10 * L)

/-- `J = Ω ∖ {0}`, §37.4.1. -/
def punctSet (L : ℕ) : Finset Plane := (cellSet L).erase 0

/-- The shell `Σ = Ω ∖ C`, §37.4.1. -/
def shellSet (L : ℕ) : Finset Plane := cellSet L \ coreSet L

/-- The outer layer `Z = {x ∈ Ω : |x|_∞ = 10L}` of §37.5.1. -/
def rimSet (L : ℕ) : Finset Plane := (cellSet L).filter fun x => planeDist x 0 = 10 * L

/-- `Z⁺`: `Z` and its lattice neighbours in `Ω`, i.e. `10L - 1 ≤ |x|_∞`, §37.5.1. -/
def rimPlus (L : ℕ) : Finset Plane := (cellSet L).filter fun x => 10 * L ≤ planeDist x 0 + 1

/-- `Σ' = {x ∈ Σ : |x|_∞ ≥ L + 2}` of §37.5.1. -/
def farShell (L : ℕ) : Finset Plane := (shellSet L).filter fun x => L + 2 ≤ planeDist x 0

/-- `𝒰 = {L + 2 ≤ |x|_∞ ≤ 10L - 1}` of §37.5.4. -/
def midSet (L : ℕ) : Finset Plane :=
  (cellSet L).filter fun x => L + 2 ≤ planeDist x 0 ∧ planeDist x 0 + 1 ≤ 10 * L

/-- The free region `L + 1 ≤ |x|_∞ ≤ 10L - 2` of §37.5.4, equal to `Σ ∖ Z⁺`. -/
def freeSet (L : ℕ) : Finset Plane :=
  (cellSet L).filter fun x => L + 1 ≤ planeDist x 0 ∧ planeDist x 0 + 2 ≤ 10 * L

/-- Lattice adjacency on `ℤ²`. -/
def planeAdj (x y : Plane) : Prop := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs = 1

instance : DecidableRel planeAdj := fun x y => by unfold planeAdj; infer_instance

/-- The adjacency matrix `Adj_S` of a finite set `S ⊂ ℤ²`. -/
def cellAdj (S : Finset Plane) : Matrix S S ℝ :=
  Matrix.of fun x y => if planeAdj x y then 1 else 0

/-- The root column `p`: the indicator of the four neighbours of `0`, §37.4.1. -/
def rootCol (L : ℕ) : punctSet L → ℝ := fun x => if planeAdj (x : Plane) 0 then 1 else 0

/-- `A = Adj_J + diag(v_J) - E` of §37.4.1. -/
def cellMat (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) : Matrix (punctSet L) (punctSet L) ℝ :=
  cellAdj (punctSet L) + Matrix.diagonal v - E • 1

/-- The calibrated root `c = E + pᵀ A⁻¹ p` of Lemma 25. -/
def calRoot (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) : ℝ :=
  E + rootCol L ⬝ᵥ ((cellMat L v E)⁻¹ *ᵥ rootCol L)

/-- `ε_c = ‖1_Σ A⁻¹ p‖` of (37.11). -/
def shellResp (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) : ℝ :=
  Real.sqrt (∑ x : punctSet L,
    if (x : Plane) ∈ coreSet L then 0 else ((cellMat L v E)⁻¹ *ᵥ rootCol L) x ^ 2)

/-- The `ℓ² → ℓ²` operator norm of a square matrix is at most `t`. -/
def resOpLe {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜) (t : ℝ) : Prop :=
  ∀ u : ι → 𝕜, ∑ i, ‖(A *ᵥ u) i‖ ^ 2 ≤ t ^ 2 * ∑ i, ‖u i‖ ^ 2

/-- Membership in `Ω` bounds both coordinates by `10L`. -/
private theorem mem_cellSet_bounds {L : ℕ} {x : Plane} (hx : x ∈ cellSet L) :
    (-(10 * L : ℤ) ≤ x.1 ∧ x.1 ≤ 10 * L) ∧ (-(10 * L : ℤ) ≤ x.2 ∧ x.2 ≤ 10 * L) := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
  exact hx.1

/-- Two integers with `|a - b| < l` and equal residues mod `l` are equal. -/
private theorem intCast_eq_of_natAbs_lt {l : ℕ} {a b : ℤ} (h : (a - b).natAbs < l)
    (hab : (a : ZMod l) = (b : ZMod l)) : a = b := by
  have hd : (l : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).mp hab
  have h0 : b - a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast, ← Int.natAbs_neg, neg_sub]; exact h)
  omega

/-- The cell embedded in the torus about a candidate `c`. -/
def cellEmb (l : ℕ) [NeZero l] (c : Site l) (x : Plane) : Site l :=
  c + ((x.1 : ZMod l), (x.2 : ZMod l))

/-- For torus side `l ≥ 20L + 3` the embedding of `Ω` is injective. -/
theorem cellEmb_injOn (l L : ℕ) [NeZero l] (hl : 20 * L + 3 ≤ l) (c : Site l) :
    Set.InjOn (cellEmb l c) (cellSet L : Set Plane) := by
  intro x hx y hy hxy
  have hx' := mem_cellSet_bounds hx
  have hy' := mem_cellSet_bounds hy
  have h : ((x.1 : ZMod l), (x.2 : ZMod l)) = ((y.1 : ZMod l), (y.2 : ZMod l)) :=
    add_left_cancel hxy
  rw [Prod.mk.injEq] at h
  exact Prod.ext (intCast_eq_of_natAbs_lt (by omega) h.1) (intCast_eq_of_natAbs_lt (by omega) h.2)

/-- For torus side `l ≥ 20L + 3` the torus hopping restricted to the embedded cell is `Adj_Ω`. -/
theorem hopping_cellEmb (l L : ℕ) [NeZero l] (hl : 20 * L + 3 ≤ l) (c : Site l) (x y : Plane)
    (hx : x ∈ cellSet L) (hy : y ∈ cellSet L) :
    hopping l (cellEmb l c x) (cellEmb l c y) = if planeAdj x y then 1 else 0 := by
  have hx' := mem_cellSet_bounds hx
  have hy' := mem_cellSet_bounds hy
  have h1 : ∀ a b : ℤ, (-(10 * L : ℤ) ≤ a ∧ a ≤ 10 * L) → (-(10 * L : ℤ) ≤ b ∧ b ≤ 10 * L) →
      ∀ d : ℤ, -1 ≤ d → d ≤ 1 → ((a : ZMod l) = (b : ZMod l) + (d : ZMod l) ↔ a = b + d) := by
    intro a b ha hb d hd1 hd2
    refine ⟨fun h => ?_, fun h => by rw [h]; push_cast; rfl⟩
    have h' : (a : ZMod l) = ((b + d : ℤ) : ZMod l) := by push_cast; exact h
    exact intCast_eq_of_natAbs_lt (by omega) h'
  have key : ∀ (v : Site l) (e : Plane), -1 ≤ e.1 → e.1 ≤ 1 → -1 ≤ e.2 → e.2 ≤ 1 →
      v = ((e.1 : ZMod l), (e.2 : ZMod l)) →
      (cellEmb l c y = cellEmb l c x + v ↔ y.1 = x.1 + e.1 ∧ y.2 = x.2 + e.2) := by
    intro v e he1 he2 he3 he4 hv
    subst hv
    unfold cellEmb
    rw [add_assoc, add_right_inj, Prod.ext_iff]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [h1 _ _ hy'.1 hx'.1 _ he1 he2, h1 _ _ hy'.2 hx'.2 _ he3 he4]
  have c1 := key (1, 0) (1, 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
  have c3 := key (0, 1) (0, 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
  have c2 := key (-(1, 0)) (-1, 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp)
  have c4 := key (-(0, 1)) (0, -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp)
  rw [← sub_eq_add_neg] at c2 c4
  simp only [hopping, Matrix.of_apply, c1, c2, c3, c4]
  unfold planeAdj
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- A path `x = p₀, …, p_s = y` of distinct points of `S` with `|Γ_{p_k p_{k+1}}| ≥ τ`,
§37.5.1. -/
def IsGammaPath {ι : Type*} (Γ : Matrix ι ι ℂ) (τ : ℝ) (S : ι → Prop) (x y : ι) (s : ℕ) :
    Prop :=
  ∃ p : Fin (s + 1) → ι, Function.Injective p ∧ p 0 = x ∧ p (Fin.last s) = y ∧
    (∀ k, S (p k)) ∧ ∀ k : Fin s, τ ≤ ‖Γ (p k.castSucc) (p k.succ)‖

/-- The hypotheses of §37.5.1 on a complex symmetric matrix `𝒜` on `J`. -/
structure IsShellMatrix (L : ℕ) (C₀ κ' Kd e : ℝ) (A : Matrix (punctSet L) (punctSet L) ℂ) :
    Prop where
  /-- `𝒜ᵀ = 𝒜`. -/
  symm : Aᵀ = A
  /-- `𝒜` is invertible. -/
  unit : IsUnit A.det
  /-- `‖𝒜‖ ≤ L^{C₀}`. -/
  norm_le : resOpLe A ((L : ℝ) ^ C₀)
  /-- `‖𝒜⁻¹‖ ≤ L^{C₀}`. -/
  inv_norm_le : resOpLe A⁻¹ ((L : ℝ) ^ C₀)
  /-- `e` lies in the compact set `|e| ≤ 4 - κ'`. -/
  energy : |e| ≤ 4 - κ'
  /-- On `Σ ∖ Z` a row is lattice adjacency plus a real diagonal entry of modulus `≤ K_d`. -/
  row_shell : ∀ x : punctSet L, (x : Plane) ∉ coreSet L → (x : Plane) ∉ rimSet L →
    ∃ d : ℝ, |d| ≤ Kd ∧ ∀ y, A x y = (cellAdj (punctSet L) x y : ℂ) + if x = y then (d : ℂ) else 0
  /-- On `Σ ∖ Z⁺` the diagonal is `-e`. -/
  row_free : ∀ x : punctSet L, (x : Plane) ∉ coreSet L → (x : Plane) ∉ rimPlus L →
    A x x = -(e : ℂ)
  /-- Rows from `Z` to `J ∖ Z` are the inward adjacency. -/
  row_rim : ∀ x y : punctSet L, (x : Plane) ∈ rimSet L → (y : Plane) ∉ rimSet L →
    A x y = (cellAdj (punctSet L) x y : ℂ)

end Anderson2D.Transmission.Resonant
