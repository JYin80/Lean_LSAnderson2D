module

public import AndersonEdge.Pins.Response
public import AndersonEdge.Readings.Coercive
public import AndersonEdge.Readings.Column

/-!
# Reconstruction from the readings

The interior bound, the expansion in real lifts and the reduction of a current to near pairs, (49.4)
[eq:P68], §49.3 [sub:readings-3].
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge.Readings

open Packet Pins

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `L_h` on complex functions. -/
def lapC (h : ℝ) (v : Site N → ℂ) (x : Site N) : ℂ :=
  ((h : ℂ) ^ 2)⁻¹ *
    (4 * v x - (v (x + (1, 0)) + v (x - (1, 0)) + v (x + (0, 1)) + v (x - (0, 1))))

/-- The equation on the cells in `T`: height `ε`, a coefficient `z₀` at the central reading,
arbitrary multiples of the readings of the cells in `T`, and a further forcing `φ`. -/
def Patch.SolvesCells (p : Patch N κ) (T : Finset κ) (ε : ℝ) (z₀ : ℂ) (v φ : Site N → ℂ) : Prop :=
  ∃ a : κ → ℂ, ∀ x ∈ p.regionOf T, lapC p.h v x + (p.V x : ℂ) * v x =
    (ε : ℂ) * Complex.I * v x - z₀ * pairC p.h p.o v * p.o x + (∑ l ∈ T, a l * p.e l x) + φ x

/-- The reading columns of the cells in `T`, with zero columns for the other cells, for the counting
measure on the sites. -/
def Patch.colsOf (p : Patch N κ) (T : Finset κ) : Matrix (Site N) κ ℝ :=
  Matrix.of fun x l => if l ∈ T then p.h ^ 2 * p.e l x else 0

/-- A symmetric passive matrix on the torus which is `h² (L_h + V)` plus the central term `z₀ o oᵀ`
on the rows of the cells in `T`. It is arbitrary on the other sites. -/
structure Patch.IsExt (p : Patch N κ) (T : Finset κ) (z₀ : ℂ) (Z : Matrix (Site N) (Site N) ℂ) :
    Prop where
  /-- Symmetry and passivity. -/
  passive : HasHeight 0 Z
  /-- The rows of the patch. -/
  loc : ∀ x ∈ p.regionOf T, ∀ y, Z x y =
    latForm p.h p.V x y + z₀ * (p.h ^ 4 * p.o x * p.o y : ℝ)

/-- The pencil with the height `-i ε`, for the counting measure on the sites. -/
def Patch.matOf (p : Patch N κ) (ε : ℝ) (Z : Matrix (Site N) (Site N) ℂ) :
    Matrix (Site N) (Site N) ℂ :=
  Z - (((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Site N) (Site N) ℂ)

/-! ### The matrix form -/

/-- A row of `h² (L_h + V)`. -/
private lemma rec_row {h : ℝ} (hh : h ≠ 0) (V : Site N → ℝ) (v : Site N → ℂ) (x : Site N) :
    ∑ y, latForm h V x y * v y = (h : ℂ) ^ 2 * (lapC h v x + (V x : ℂ) * v x) := by
  have hhop : ∑ y, hopping N x y * v y =
      v (x + (1, 0)) + v (x - (1, 0)) + v (x + (0, 1)) + v (x - (0, 1)) := by
    simp only [hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e : ∀ y, latForm h V x y * v y = (4 * if x = y then v y else 0) - hopping N x y * v y +
      if x = y then ((h ^ 2 * V x : ℝ) : ℂ) * v y else 0 := fun y => by
    simp only [latForm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have h0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hhop,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, lapC]
  push_cast
  field_simp

omit [NeZero N] [Fintype κ] [DecidableEq κ] in
private lemma rec_matOf_height {ε : ℝ} (p : Patch N κ) {Z : Matrix (Site N) (Site N) ℂ}
    (hZ : HasHeight 0 Z) : HasHeight (ε * p.h ^ 2) (p.matOf ε Z) := by
  refine ⟨?_, ?_⟩
  · rw [Patch.matOf, Matrix.transpose_sub, hZ.symm, Matrix.transpose_smul, Matrix.transpose_one]
  · have e : (2 * Complex.I)⁻¹ • ((p.matOf ε Z)ᴴ - p.matOf ε Z) -
        ((ε * p.h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) =
        (2 * Complex.I)⁻¹ • (Zᴴ - Z) - ((0 : ℝ) : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) := by
      rw [Patch.matOf, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_zero, zero_mul,
        sub_zero]
      have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      linear_combination
        (((ε * p.h ^ 2 : ℝ) : ℂ) * (1 : Matrix (Site N) (Site N) ℂ) x y) * hI
    rw [e]
    exact hZ.height

/-- The matrix form: the pencil has the height `ε h²`, and a response to a source outside the
patch, or to a reading of a cell in `T`, solves the equation on the patch. -/
theorem ext_solves {C η ε : ℝ} {p : Patch N κ} (hp : IsPatch C η p) (hε : 0 < ε) {T : Finset κ}
    {z₀ : ℂ} {Z : Matrix (Site N) (Site N) ℂ} (hZ : p.IsExt T z₀ Z) :
    HasHeight (ε * p.h ^ 2) (p.matOf ε Z) ∧ ∀ (z : κ → ℂ) (q : Site N → ℂ), (∀ l, (z l).im ≤ 0) →
      ((∀ x ∈ p.regionOf T, q x = 0) ∨ ∃ m ∈ T, ∀ x, q x = (p.h ^ 2 * p.e m x : ℝ)) →
      p.SolvesCells T ε z₀ (arrG (p.matOf ε Z) (p.colsOf T) z *ᵥ q) 0 ∧
        ∀ l ∈ T, pairC p.h (p.e l) (arrG (p.matOf ε Z) (p.colsOf T) z *ᵥ q) =
          arrR (p.matOf ε Z) (p.colsOf T) z q l := by
  have hh := hp.mesh_pos
  have hH := rec_matOf_height (ε := ε) p hZ.passive
  refine ⟨hH, fun z q hz hq => ?_⟩
  set v := arrG (p.matOf ε Z) (p.colsOf T) z *ᵥ q with hv
  have read : ∀ l ∈ T, ∑ y, (p.colsOf T y l : ℂ) * v y = pairC p.h (p.e l) v := fun l hl => by
    simp only [Patch.colsOf, Matrix.of_apply, ite_eq_left hl, pairC, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by push_cast; ring
  refine ⟨?_, fun l hl => ?_⟩
  swap
  · rw [← read l hl, arrR, arrV, ← hv, dotProduct]
  have hu := (arr_isUnit (by positivity) hH (p.colsOf T) hz).1
  have hAv : arrA (p.matOf ε Z) (p.colsOf T) z *ᵥ v = q := by
    rw [hv, arrG, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  obtain ⟨b, hb⟩ : ∃ b : κ → ℂ, ∀ x ∈ p.regionOf T,
      q x = (p.h : ℂ) ^ 2 * ∑ l ∈ T, b l * p.e l x := by
    rcases hq with h0 | ⟨m, hm, h0⟩
    · exact ⟨0, fun x hx => by simp [h0 x hx]⟩
    · refine ⟨fun l => if l = m then 1 else 0, fun x _ => ?_⟩
      rw [h0 x]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left hm]
      push_cast
      ring
  refine ⟨fun l => b l - z l * pairC p.h (p.e l) v, fun x hx => ?_⟩
  have row := congrFun hAv x
  have r1 : (arrA (p.matOf ε Z) (p.colsOf T) z *ᵥ v) x =
      (∑ y, Z x y * v y) - ((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * v x +
        ∑ l ∈ T, (p.h : ℂ) ^ 2 * p.e l x * (z l * pairC p.h (p.e l) v) := by
    have s1 : ((colC (p.colsOf T) * diagonal z * (colC (p.colsOf T))ᵀ) *ᵥ v) x =
        ∑ l, (p.colsOf T x l : ℂ) * (z l * ∑ y, (p.colsOf T y l : ℂ) * v y) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, colC, Matrix.map_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [arrA, Matrix.add_mulVec, Pi.add_apply, s1, Patch.matOf, Matrix.sub_mulVec, Pi.sub_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    refine congrArg _ ?_
    rw [← Finset.sum_subset (Finset.subset_univ T) fun l _ hl => by
      simp only [Patch.colsOf, Matrix.of_apply, ite_eq_right hl, Complex.ofReal_zero, zero_mul]]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [read l hl]
    simp only [Patch.colsOf, Matrix.of_apply, ite_eq_left hl]
    push_cast
    ring
  have r2 : ∑ y, Z x y * v y = (p.h : ℂ) ^ 2 * (lapC p.h v x + (p.V x : ℂ) * v x) +
      z₀ * (p.h : ℂ) ^ 2 * p.o x * pairC p.h p.o v := by
    rw [← rec_row hh.ne', pairC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hZ.loc x hx y]
    push_cast
    ring
  rw [r1, r2, hb x hx] at row
  have h2 : (p.h : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hh.ne')
  refine mul_left_cancel₀ h2 ?_
  have s2 : ∑ l ∈ T, (b l - z l * pairC p.h (p.e l) v) * p.e l x =
      (∑ l ∈ T, b l * p.e l x) - ∑ l ∈ T, p.e l x * (z l * pairC p.h (p.e l) v) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have s3 : ∑ l ∈ T, (p.h : ℂ) ^ 2 * p.e l x * (z l * pairC p.h (p.e l) v) =
      (p.h : ℂ) ^ 2 * ∑ l ∈ T, p.e l x * (z l * pairC p.h (p.e l) v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [s2, Pi.zero_apply]
  rw [s3] at row
  push_cast at row
  linear_combination row

private lemma rec_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private lemma rec_dist (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, rec_cyc, rec_cyc]

private lemma rec_self (h : ℝ) (x : Site N) : sdist h x x = 0 := by
  simp [sdist, rec_dist]

omit [NeZero N] in
private lemma rec_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  simp only [sdist, torusDist, cyclicDist, min_comm]

omit [NeZero N] in
private lemma rec_dist_nonneg {h : ℝ} (hh : 0 < h) (x y : Site N) : 0 ≤ sdist h x y :=
  mul_nonneg hh.le (Nat.cast_nonneg _)

private lemma rec_tri {h : ℝ} (hh : 0 < h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  have h3 : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [rec_dist]
    omega
  have h4 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h3
  simp only [sdist]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h4 hh.le

private lemma rec_unit : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod N).trans_le (Nat.mod_le _ _))

private lemma rec_step {h : ℝ} (hh : 0 < h) {e : Site N} (he : e = (1, 0) ∨ e = (0, 1))
    (x : Site N) : sdist h x (x + e) ≤ h ∧ sdist h x (x - e) ≤ h := by
  have h1 := rec_unit (N := N)
  have h2 : (-1 : ZMod N).valMinAbs.natAbs ≤ 1 := by rwa [ZMod.natAbs_valMinAbs_neg]
  have a : torusDist x (x + e) ≤ 1 ∧ torusDist x (x - e) ≤ 1 := by
    rcases he with rfl | rfl <;> constructor <;> simpa [rec_dist] using by assumption
  have b : ∀ n : ℕ, n ≤ 1 → h * (n : ℝ) ≤ h := fun n hn => by
    have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    nlinarith
  exact ⟨b _ a.1, b _ a.2⟩

omit [NeZero N] in
/-- Two sites of a rectangle of scale `ρ` are at distance at most `C ρ`. -/
private lemma rec_diam {h ρ C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h ρ C Q)
    {x y : Site N} (hx : x ∈ Q) (hy : y ∈ Q) : sdist h x y ≤ C * ρ := by
  obtain ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩ := hQ
  have key : ∀ (c : ZMod N) (i j m : ℕ), i < m → j < m →
      cyclicDist (c + (i : ZMod N)) (c + (j : ZMod N)) ≤ m := by
    intro c i j m hi hj
    rw [cyclicDist, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    rcases le_total i j with hij | hij
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_right _ _).trans ((Nat.mod_le _ _).trans (by omega))
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hy
  obtain ⟨i, ⟨i1, i2⟩, rfl⟩ := hx
  obtain ⟨j, ⟨j1, j2⟩, rfl⟩ := hy
  have h1 := key a.1 _ _ _ i1 j1
  have h2 := key a.2 _ _ _ i2 j2
  rw [sdist, torusDist]
  rcases le_total (cyclicDist (a.1 + (i.1 : ZMod N)) (a.1 + (j.1 : ZMod N)))
    (cyclicDist (a.2 + (i.2 : ZMod N)) (a.2 + (j.2 : ZMod N))) with hm | hm
  · rw [max_eq_right hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) hh.le).trans u2
  · rw [max_eq_left hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h1) hh.le).trans u1

/-- The distance to a set which is not empty. -/
private lemma rec_distTo (h : ℝ) {Z : Set (Site N)} (hZ : Z.Nonempty) :
    ∃ d : Site N → ℝ, ∀ x, (∀ y ∈ Z, d x ≤ sdist h x y) ∧ ∃ y ∈ Z, d x = sdist h x y := by
  have H : ∀ x, ∃ y ∈ Z, ∀ z ∈ Z, sdist h x y ≤ sdist h x z := fun x =>
    Set.exists_min_image Z (sdist h x) (Set.toFinite Z) hZ
  choose y hy hm using H
  exact ⟨fun x => sdist h x (y x), fun x => ⟨hm x, y x, hy x, rfl⟩⟩

private lemma rec_distTo_lip {h : ℝ} (hh : 0 < h) {Z : Set (Site N)} {d : Site N → ℝ}
    (hd : ∀ x, (∀ y ∈ Z, d x ≤ sdist h x y) ∧ ∃ y ∈ Z, d x = sdist h x y) (x y : Site N) :
    d x ≤ d y + sdist h x y := by
  obtain ⟨z, hz, e⟩ := (hd y).2
  have := (hd x).1 z hz
  have := rec_tri hh x y z
  linarith

private lemma rec_shift (F : Site N → ℝ) (v : Site N) : ∑ x, F (x + v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight v) F

private lemma rec_mass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma rec_grad_nonneg (f : Site N → ℝ) : 0 ≤ latGrad f :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [Fintype κ] [DecidableEq κ] in
open Classical in
private lemma rec_normOn (p : Patch N κ) (S : Set (Site N)) (f : Site N → ℝ) :
    p.normOn S f = (∑ x, ((if x ∈ S ∧ x + (1, 0) ∈ S then (f (x + (1, 0)) - f x) ^ 2 else 0) +
      if x ∈ S ∧ x + (0, 1) ∈ S then (f (x + (0, 1)) - f x) ^ 2 else 0)) +
        p.h ^ 2 * (∑ x, if x ∈ S then f x ^ 2 else 0) / p.ρ ^ 2 := by
  simp only [Patch.normOn, bondOn, massOn, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_normOn_univ (p : Patch N κ) (f : Site N → ℝ) :
    p.normOn Set.univ f = latGrad f + latMass p.h f / p.ρ ^ 2 := by
  classical
  rw [rec_normOn]
  simp [latGrad, latMass]

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_norm_nonneg (p : Patch N κ) (S : Set (Site N)) (f : Site N → ℝ) :
    0 ≤ p.normOn S f := by
  classical
  rw [rec_normOn]
  refine add_nonneg (Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_)
    (div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => ?_)) (sq_nonneg _)) <;>
    split_ifs <;> positivity

private lemma rec_pair_add (h : ℝ) (f g₁ g₂ : Site N → ℝ) :
    latPair h f (fun x => g₁ x + g₂ x) = latPair h f g₁ + latPair h f g₂ := by
  simp only [latPair, mul_add, Finset.sum_add_distrib]

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_form (p : Patch N κ) (hh : p.h ≠ 0) (f g : Site N → ℝ) :
    p.formOf f g = (∑ x, ((f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
      (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x))) +
        latPair p.h f fun x => p.V x * g x := by
  rw [Patch.formOf, rec_pair_add p.h f (latLap p.h g) fun x => p.V x * g x,
    latPair_latLap hh]

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_form_self (p : Patch N κ) (hh : p.h ≠ 0) (f : Site N → ℝ) :
    p.formOf f f = latGrad f + latPair p.h f fun x => p.V x * f x := by
  rw [rec_form p hh, latGrad]
  simp only [sq]

omit [Fintype κ] [DecidableEq κ] in
/-- The support of a reading is not empty and lies in its cell. -/
private lemma rec_supp {C : ℝ} {p : Patch N κ} (hp : IsPatch C (1 / 2) p) (l : κ) :
    {x | p.e l x ≠ 0}.Nonempty ∧ ∀ x, p.e l x ≠ 0 → x ∈ p.cell l := by
  constructor
  · by_contra h0
    have h1 : ∀ x, p.e l x = 0 := fun x => by
      by_contra hx
      exact h0 ⟨x, hx⟩
    have h2 := (hp.read l).total
    simp only [latPair, h1, zero_mul, Finset.sum_const_zero, mul_zero] at h2
    norm_num at h2
  · intro x hx
    obtain ⟨Q', hs, -, hz⟩ := (hp.read l).supp
    by_contra h0
    exact hx (hz x fun h' => h0 (hs h'))

omit [Fintype κ] [DecidableEq κ] in
/-- A weight of slope `(1 + C²)/ρ`, zero on `Z`, constant on the support of each reading, and equal
to the distance from `Z` in units of `ρ` up to `C`. -/
private lemma rec_weight {C : ℝ} (hC : 1 ≤ C) [Finite κ] {p : Patch N κ}
    (hp : IsPatch C (1 / 2) p) {Z : Set (Site N)} (hZ : Z.Nonempty) :
    ∃ φ : Site N → ℝ, (∀ x, 0 ≤ φ x) ∧ (∀ x ∈ Z, φ x = 0) ∧
      (∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → φ x = m) ∧
      (∀ x y, φ x ≤ φ y + (1 + C ^ 2) / p.ρ * sdist p.h x y) ∧
      ∀ s x, x ∈ p.awayFrom Z s → s / p.ρ - C ≤ φ x := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have hC0 : 0 < C := by linarith
  obtain ⟨D, hD⟩ := rec_distTo p.h hZ
  have hδ := fun l => rec_distTo p.h (rec_supp hp l).1
  choose δ hδ using hδ
  have hm : ∀ l, ∃ y, p.e l y ≠ 0 ∧ ∀ x, p.e l x ≠ 0 → D y ≤ D x := fun l =>
    Set.exists_min_image {x | p.e l x ≠ 0} D (Set.toFinite _) (rec_supp hp l).1
  choose y hy hym using hm
  have D0 : ∀ x, 0 ≤ D x := fun x => by
    obtain ⟨z, -, e⟩ := (hD x).2
    rw [e]
    exact rec_dist_nonneg hh _ _
  have δ0 : ∀ l x, 0 ≤ δ l x := fun l x => by
    obtain ⟨z, -, e⟩ := (hδ l x).2
    rw [e]
    exact rec_dist_nonneg hh _ _
  have diam : ∀ l x z, p.e l x ≠ 0 → p.e l z ≠ 0 → sdist p.h x z ≤ C * p.ρ := fun l x z hx hz =>
    rec_diam hh (hp.box l) ((rec_supp hp l).2 x hx) ((rec_supp hp l).2 z hz)
  -- the distance from `Z` against the values at the readings
  have cmp : ∀ l x, D x ≤ D (y l) + δ l x + C * p.ρ := fun l x => by
    obtain ⟨z, hz, e⟩ := (hδ l x).2
    have a := rec_distTo_lip hh hD x (y l)
    have b := rec_tri hh x z (y l)
    have c := diam l z (y l) hz (hy l)
    linarith
  have H : ∀ x, ∃ v : ℝ, v ≤ D x ∧ (∀ l, v ≤ D (y l) + (1 + C ^ 2) * δ l x) ∧
      (v = D x ∨ ∃ l, v = D (y l) + (1 + C ^ 2) * δ l x) := fun x => by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option κ =>
      o.elim (D x) fun l => D (y l) + (1 + C ^ 2) * δ l x
    refine ⟨_, ho none, fun l => ho (some l), ?_⟩
    cases o with
    | none => exact Or.inl rfl
    | some l => exact Or.inr ⟨l, rfl⟩
  choose φ h1 h2 h3 using H
  have φ0 : ∀ x, 0 ≤ φ x := fun x => by
    rcases h3 x with e | ⟨l, e⟩ <;> rw [e]
    · exact D0 x
    · have := D0 (y l)
      have := δ0 l x
      positivity
  refine ⟨fun x => φ x / p.ρ, fun x => div_nonneg (φ0 x) hρ.le, fun x hx => ?_,
    fun l => ⟨D (y l) / p.ρ, fun x hx => ?_⟩, fun x z => ?_, fun s x hx => ?_⟩
  · have a := (hD x).1 x hx
    rw [rec_self] at a
    have : φ x = 0 := le_antisymm ((h1 x).trans a) (φ0 x)
    simp only [this, zero_div]
  · have a := (hδ l x).1 x hx
    rw [rec_self] at a
    have b : δ l x = 0 := le_antisymm a (δ0 l x)
    have c := h2 x l
    rw [b, mul_zero, add_zero] at c
    refine congrArg (· / p.ρ) (le_antisymm c ?_)
    rcases h3 x with e | ⟨m, e⟩ <;> rw [e]
    · exact hym l x hx
    · by_cases hlm : m = l
      · rw [hlm, b, mul_zero, add_zero]
      · obtain ⟨z, hz, e'⟩ := (hδ m x).2
        have hxm : x ∉ p.cell m := fun h' =>
          Finset.disjoint_left.1 (hp.disj m l hlm) h' ((rec_supp hp l).2 x hx)
        have d := (hp.read m).margin z hz x hxm
        rw [rec_comm, ← e', div_le_iff₀ hC0] at d
        have := cmp m x
        have := hym l x hx
        nlinarith
  · have key : φ x ≤ φ z + (1 + C ^ 2) * sdist p.h x z := by
      have d0 := rec_dist_nonneg hh x z
      have : 0 ≤ C ^ 2 * sdist p.h x z := by positivity
      rcases h3 z with e | ⟨l, e⟩ <;> rw [e]
      · have := h1 x
        have := rec_distTo_lip hh hD x z
        linarith
      · have a := h2 x l
        have b := rec_distTo_lip hh (hδ l) x z
        have : (1 + C ^ 2) * δ l x ≤ (1 + C ^ 2) * (δ l z + sdist p.h x z) := by gcongr
        linarith
    have := div_le_div_of_nonneg_right key hρ.le
    refine this.trans_eq ?_
    ring
  · obtain ⟨z, hz, e⟩ := (hD x).2
    have a := hx z hz
    rw [← e] at a
    have b : s - C * p.ρ ≤ φ x := by
      rcases h3 x with e' | ⟨l, e'⟩ <;> rw [e']
      · have : 0 < C * p.ρ := by positivity
        linarith
      · have := cmp l x
        have := mul_nonneg (sq_nonneg C) (δ0 l x)
        linarith
    rw [le_div_iff₀ hρ, sub_mul, div_mul_cancel₀ _ hρ.ne']
    exact b

/-- The increment of an exponential along a bond. -/
private lemma rec_exp {a b δ : ℝ} (h1 : a ≤ b + δ) (h2 : b ≤ a + δ) (hδ : δ ≤ 1) :
    |Real.exp a - Real.exp b| ≤ 2 * δ * Real.exp b := by
  have h3 : |a - b| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 := Real.abs_exp_sub_one_le (h3.trans hδ)
  have e : Real.exp a - Real.exp b = (Real.exp (a - b) - 1) * Real.exp b := by
    rw [sub_mul, ← Real.exp_add, sub_add_cancel, one_mul]
  rw [e, abs_mul, abs_of_pos (Real.exp_pos b)]
  exact mul_le_mul_of_nonneg_right (h4.trans (by linarith)) (Real.exp_pos b).le

/-- One bond of the conjugated form. -/
private lemma rec_bond {w w' f f' δ : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (h1 : |w' - w| ≤ 2 * δ * w) (h2 : |w' - w| ≤ 2 * δ * w') :
    (w' * f' - w * f) ^ 2 - 2 * δ ^ 2 * ((w * f) ^ 2 + (w' * f') ^ 2) ≤
      (w' * (w' * f') - w * (w * f)) * (f' - f) := by
  have hδ : 0 ≤ 2 * δ := by
    by_contra h0
    have := (abs_nonneg _).trans h1
    nlinarith
  have a : (w' - w) ^ 2 ≤ 4 * δ ^ 2 * (w * w') := by
    calc (w' - w) ^ 2 = |w' - w| * |w' - w| := by rw [← sq, sq_abs]
      _ ≤ (2 * δ * w) * (2 * δ * w') := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have b : (w' - w) ^ 2 * (f * f') ≤ 2 * δ ^ 2 * ((w * f) ^ 2 + (w' * f') ^ 2) := by
    calc (w' - w) ^ 2 * (f * f') ≤ (w' - w) ^ 2 * |f * f'| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ 4 * δ ^ 2 * (w * w') * |f * f'| := mul_le_mul_of_nonneg_right a (abs_nonneg _)
      _ = 2 * δ ^ 2 * (2 * |(w * f) * (w' * f')|) := by
          rw [show (w * f) * (w' * f') = (w * w') * (f * f') by ring, abs_mul (w * w'),
            abs_of_pos (mul_pos hw hw')]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [abs_mul, ← sq_abs (w * f), ← sq_abs (w' * f')]
          nlinarith [sq_nonneg (|w * f| - |w' * f'|)]
  have e : (w' * (w' * f') - w * (w * f)) * (f' - f) =
      (w' * f' - w * f) ^ 2 - (w' - w) ^ 2 * (f * f') := by ring
  linarith

omit [Fintype κ] [DecidableEq κ] in
/-- The form at `e^{2φ} f` and `f` against the form at `e^φ f`. -/
private lemma rec_conj (p : Patch N κ) (hh : p.h ≠ 0) {φ : Site N → ℝ} {δ : ℝ} (hδ : δ ≤ 1)
    (hφ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      φ (x + e) ≤ φ x + δ ∧ φ x ≤ φ (x + e) + δ) (f : Site N → ℝ) :
    p.formOf (fun x => Real.exp (φ x) * f x) (fun x => Real.exp (φ x) * f x) -
      8 * δ ^ 2 * ∑ x, (Real.exp (φ x) * f x) ^ 2 ≤
        p.formOf (fun x => Real.exp (φ x) * (Real.exp (φ x) * f x)) f := by
  set G : Site N → ℝ := fun x => Real.exp (φ x) * f x with hG
  have key : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      (G (x + e) - G x) ^ 2 - 2 * δ ^ 2 * (G x ^ 2 + G (x + e) ^ 2) ≤
        (Real.exp (φ (x + e)) * G (x + e) - Real.exp (φ x) * G x) * (f (x + e) - f x) := by
    intro e he x
    refine rec_bond (Real.exp_pos _) (Real.exp_pos _)
      (rec_exp (hφ e he x).1 (hφ e he x).2 hδ) ?_
    rw [abs_sub_comm]
    exact rec_exp (hφ e he x).2 (hφ e he x).1 hδ
  have pot : (latPair p.h (fun x => Real.exp (φ x) * G x) fun x => p.V x * f x) =
      latPair p.h G fun x => p.V x * G x := by
    simp only [latPair, hG]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  have s1 := rec_shift (fun x => G x ^ 2) (1, 0)
  have s2 := rec_shift (fun x => G x ^ 2) (0, 1)
  have sum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    add_le_add (key (1, 0) (Or.inl rfl) x) (key (0, 1) (Or.inr rfl) x)
  rw [rec_form_self p hh, rec_form p hh, pot]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2] at sum
  simp only [latGrad, Finset.sum_add_distrib]
  linarith

/-- One bond of the solution against the conjugated solution. -/
private lemma rec_back {w w' f f' δ m : ℝ} (hm : 0 < m) (hw' : m ≤ w')
    (h : |w' - w| ≤ 2 * δ * w) :
    (f' - f) ^ 2 ≤ (m ^ 2)⁻¹ * (2 * (w' * f' - w * f) ^ 2 + 8 * δ ^ 2 * (w * f) ^ 2) := by
  have a : (w' - w) ^ 2 ≤ (2 * δ * w) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have b : m ^ 2 ≤ w' ^ 2 := pow_le_pow_left₀ hm.le hw' 2
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  calc (f' - f) ^ 2 * m ^ 2 ≤ (f' - f) ^ 2 * w' ^ 2 := by gcongr
    _ = ((w' * f' - w * f) - (w' - w) * f) ^ 2 := by ring
    _ ≤ 2 * (w' * f' - w * f) ^ 2 + 2 * ((w' - w) ^ 2 * f ^ 2) := by
        nlinarith [sq_nonneg ((w' * f' - w * f) + (w' - w) * f)]
    _ ≤ 2 * (w' * f' - w * f) ^ 2 + 2 * ((2 * δ * w) ^ 2 * f ^ 2) := by gcongr
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- The norm on a set where the weight is at least `μ`. -/
private lemma rec_far (p : Patch N κ) {φ : Site N → ℝ} {δ μ : ℝ} (hδ : δ ≤ 1)
    (hs : 16 * δ ^ 2 ≤ p.h ^ 2 / p.ρ ^ 2)
    (hφ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      φ (x + e) ≤ φ x + δ ∧ φ x ≤ φ (x + e) + δ) {S : Set (Site N)} (hS : ∀ x ∈ S, μ ≤ φ x)
    (f : Site N → ℝ) :
    p.normOn S f ≤ (Real.exp μ ^ 2)⁻¹ *
      (2 * p.normOn Set.univ fun x => Real.exp (φ x) * f x) := by
  classical
  set G : Site N → ℝ := fun x => Real.exp (φ x) * f x with hG
  set E := (Real.exp μ ^ 2)⁻¹ with hE
  have E0 : 0 < E := by positivity
  have lo : ∀ x ∈ S, Real.exp μ ≤ Real.exp (φ x) := fun x hx => Real.exp_le_exp.2 (hS x hx)
  have key : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      (if x ∈ S ∧ x + e ∈ S then (f (x + e) - f x) ^ 2 else 0) ≤
        E * (2 * (G (x + e) - G x) ^ 2 + 8 * δ ^ 2 * G x ^ 2) := by
    intro e he x
    split_ifs with h
    · exact rec_back (Real.exp_pos μ) (lo _ h.2)
        (rec_exp (hφ e he x).1 (hφ e he x).2 hδ)
    · positivity
  have mass : ∀ x, (if x ∈ S then f x ^ 2 else 0) ≤ E * G x ^ 2 := by
    intro x
    split_ifs with h
    · rw [hE, ← div_eq_inv_mul, le_div_iff₀ (by positivity), hG, mul_pow, mul_comm]
      have := pow_le_pow_left₀ (Real.exp_pos μ).le (lo x h) 2
      gcongr
    · positivity
  have s1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    add_le_add (key (1, 0) (Or.inl rfl) x) (key (0, 1) (Or.inr rfl) x)
  have s2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => mass x
  rw [← Finset.mul_sum] at s2
  have e1 : ∑ x, (E * (2 * (G (x + (1, 0)) - G x) ^ 2 + 8 * δ ^ 2 * G x ^ 2) +
      E * (2 * (G (x + (0, 1)) - G x) ^ 2 + 8 * δ ^ 2 * G x ^ 2)) =
      E * (2 * latGrad G + 16 * δ ^ 2 * ∑ x, G x ^ 2) := by
    rw [latGrad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1] at s1
  have Q0 : 0 ≤ ∑ x, G x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s3 := mul_le_mul_of_nonneg_right hs Q0
  have s4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s2 (sq_nonneg p.h))
    (sq_nonneg p.ρ)
  rw [rec_normOn, rec_normOn_univ, latMass]
  refine (add_le_add s1 s4).trans ?_
  calc _ ≤ E * (2 * latGrad G + p.h ^ 2 / p.ρ ^ 2 * ∑ x, G x ^ 2) +
        p.h ^ 2 * (E * ∑ x, G x ^ 2) / p.ρ ^ 2 := by gcongr
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- Multiplication by a function constant on the support of each reading preserves `𝒳`. -/
private lemma rec_null_mul {p : Patch N κ} {T : Finset κ} {f w : Site N → ℝ}
    (hf : p.NullOn T f) (hw : ∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → w x = m) :
    p.NullOn T fun x => w x * f x := by
  refine ⟨fun x hx => by simp only [hf.1 x hx, mul_zero], fun l hl => ?_⟩
  obtain ⟨m, hm⟩ := hw l
  have e : latPair p.h (p.e l) (fun x => w x * f x) = m * latPair p.h (p.e l) f := by
    simp only [latPair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : p.e l x = 0
    · rw [hx]; ring
    · rw [hm x hx]; ring
  rw [e, hf.2 l hl, mul_zero]

/-! ### Sums over the cells -/

/-- The sum of a decreasing exponential over a cycle. -/
private lemma rec_cycle_sum {θ : ℝ} (hθ : 0 < θ) (x : ZMod N) :
    ∑ y, Real.exp (-(θ * cyclicDist x y)) ≤ 2 * ((1 + θ) / θ) := by
  set r := Real.exp (-θ) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r ≤ (1 + θ)⁻¹ := by
    rw [hr, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp θ])
  have pw : ∀ n : ℕ, Real.exp (-(θ * n)) = r ^ n := fun n => by
    rw [hr, ← Real.exp_natCast_mul]
    exact congrArg _ (by ring)
  have geo : ∑ z : ZMod N, r ^ z.val ≤ (1 + θ) / θ := by
    have e : ∑ z : ZMod N, r ^ z.val = ∑ k ∈ Finset.range N, r ^ k := by
      refine Finset.sum_nbij ZMod.val (fun z _ => Finset.mem_range.2 (ZMod.val_lt z))
        (ZMod.val_injective N).injOn (fun k hk => ?_) fun _ _ => rfl
      exact ⟨(k : ZMod N), Finset.mem_coe.2 (Finset.mem_univ _),
        ZMod.val_natCast_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 hk))⟩
    have g := geom_sum_mul_neg r N
    have a : θ / (1 + θ) ≤ 1 - r := by
      have : θ / (1 + θ) = 1 - (1 + θ)⁻¹ := by field_simp; ring
      linarith
    have s0 : 0 ≤ ∑ k ∈ Finset.range N, r ^ k := Finset.sum_nonneg fun _ _ => by positivity
    have b := mul_le_mul_of_nonneg_left a s0
    rw [e, le_div_iff₀ hθ]
    have c : (∑ k ∈ Finset.range N, r ^ k) * (θ / (1 + θ)) ≤ 1 :=
      b.trans (g.trans_le (by linarith [pow_pos r0 N]))
    rwa [← mul_div_assoc, div_le_one (by positivity)] at c
  have s1 : ∑ y, r ^ (x - y).val = ∑ z : ZMod N, r ^ z.val :=
    Equiv.sum_comp (Equiv.subLeft x) fun z => r ^ z.val
  have s2 : ∑ y, r ^ (y - x).val = ∑ z : ZMod N, r ^ z.val :=
    Equiv.sum_comp (Equiv.subRight x) fun z => r ^ z.val
  calc _ ≤ ∑ y, (r ^ (x - y).val + r ^ (y - x).val) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [pw, cyclicDist]
        rcases min_choice (x - y).val (y - x).val with h | h <;> rw [h]
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by rw [Finset.sum_add_distrib, s1, s2]; linarith

/-- The sum of a decreasing exponential over the torus. -/
private lemma rec_torus_sum {θ : ℝ} (hθ : 0 < θ) (x : Site N) :
    ∑ y, Real.exp (-(θ * torusDist x y)) ≤ (2 * ((2 + θ) / θ)) ^ 2 := by
  have h2 : 0 < θ / 2 := by positivity
  have e : 2 * ((1 + θ / 2) / (θ / 2)) = 2 * ((2 + θ) / θ) := by field_simp
  have a := rec_cycle_sum h2 x.1
  have b := rec_cycle_sum h2 x.2
  rw [e] at a b
  calc _ ≤ ∑ y : Site N, Real.exp (-(θ / 2 * cyclicDist x.1 y.1)) *
        Real.exp (-(θ / 2 * cyclicDist x.2 y.2)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have m1 : (cyclicDist x.1 y.1 : ℝ) ≤ torusDist x y := by
          exact_mod_cast le_max_left _ _
        have m2 : (cyclicDist x.2 y.2 : ℝ) ≤ torusDist x y := by
          exact_mod_cast le_max_right _ _
        nlinarith
    _ = (∑ y, Real.exp (-(θ / 2 * cyclicDist x.1 y))) *
        ∑ y, Real.exp (-(θ / 2 * cyclicDist x.2 y)) := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    _ ≤ _ := by
        rw [sq]
        exact mul_le_mul a b (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)

omit [Fintype κ] [DecidableEq κ] in
/-- The distance between two cells. -/
private lemma rec_cellDist {C : ℝ} {p : Patch N κ} (hp : IsPatch C (1 / 2) p) :
    ∃ d : κ → κ → ℝ, ∀ l m, (∀ x ∈ p.cell l, ∀ y ∈ p.cell m, d l m ≤ sdist p.h x y) ∧
      ∃ x ∈ p.cell l, ∃ y ∈ p.cell m, d l m = sdist p.h x y := by
  have H : ∀ l m, ∃ q ∈ p.cell l ×ˢ p.cell m, ∀ q' ∈ p.cell l ×ˢ p.cell m,
      sdist p.h q.1 q.2 ≤ sdist p.h q'.1 q'.2 := fun l m => by
    obtain ⟨x, hx⟩ := (rec_supp hp l).1
    obtain ⟨y, hy⟩ := (rec_supp hp m).1
    exact Finset.exists_min_image _ (fun q : Site N × Site N => sdist p.h q.1 q.2)
      ⟨(x, y), Finset.mem_product.2 ⟨(rec_supp hp l).2 x hx, (rec_supp hp m).2 y hy⟩⟩
  choose q hq hm using H
  refine ⟨fun l m => sdist p.h (q l m).1 (q l m).2, fun l m => ⟨fun x hx y hy =>
    hm l m (x, y) (Finset.mem_product.2 ⟨hx, hy⟩), ?_⟩⟩
  have := Finset.mem_product.1 (hq l m)
  exact ⟨_, this.1, _, this.2, rfl⟩

/-- The property which defines the distance between the cells. -/
def reconstruct_IsDist (p : Patch N κ) (d : κ → κ → ℝ) : Prop :=
  ∀ l m, (∀ x ∈ p.cell l, ∀ y ∈ p.cell m, d l m ≤ sdist p.h x y) ∧
    ∃ x ∈ p.cell l, ∃ y ∈ p.cell m, d l m = sdist p.h x y

omit [Fintype κ] [DecidableEq κ] [NeZero N] in
private lemma rec_dist_symm {p : Patch N κ} {d : κ → κ → ℝ} (hd : reconstruct_IsDist p d)
    (l m : κ) : d l m = d m l := by
  have key : ∀ l m, d l m ≤ d m l := fun l m => by
    obtain ⟨x, hx, y, hy, e⟩ := (hd m l).2
    rw [e, rec_comm]
    exact (hd l m).1 y hy x hx
  exact le_antisymm (key l m) (key m l)

omit [NeZero N] in
/-- The number of sites of a rectangle of scale `ρ`. -/
private lemma rec_card {h ρ C : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hC : 0 < C) {Q : Finset (Site N)}
    (hQ : IsBox h ρ C Q) : (ρ / (C * h)) ^ 2 ≤ Q.card := by
  obtain ⟨a, m₁, m₂, rfl, -, -, n1, n2, l1, -, l2, -⟩ := hQ
  have card : (latBox a m₁ m₂).card = m₁ * m₂ := by
    rw [latBox, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
      Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hi hj
    rw [Prod.mk.injEq, add_right_inj, add_right_inj, ZMod.natCast_eq_natCast_iff',
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
    exact Prod.ext hij.1 hij.2
  have key : ∀ m : ℕ, ρ / C ≤ h * m → ρ / (C * h) ≤ m := fun m hm => by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hC] at hm
    linarith
  rw [card, Nat.cast_mul, sq]
  exact mul_le_mul (key _ l1) (key _ l2) (by positivity) (Nat.cast_nonneg _)

omit [DecidableEq κ] in
/-- The number of cells by their distance from one cell. -/
private lemma rec_count {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) {p : Patch N κ}
    (hp : IsPatch C (1 / 2) p) {d : κ → κ → ℝ} (hd : reconstruct_IsDist p d) (l : κ) :
    ∑ m, Real.exp (-(c * d l m / p.ρ)) ≤
      Real.exp (2 * C * c) * C ^ 2 * (2 * ((2 + c) / c)) ^ 2 := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have hC0 : 0 < C := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x ∈ p.cell l := by
    obtain ⟨x, hx⟩ := (rec_supp hp l).1
    exact ⟨x, (rec_supp hp l).2 x hx⟩
  set θ := c * p.h / p.ρ with hθ
  have θ0 : 0 < θ := by positivity
  set A := (p.ρ / (C * p.h)) ^ 2 with hA
  have A0 : 0 < A := by positivity
  have one : ∀ m, Real.exp (-(c * d l m / p.ρ)) * A ≤
      Real.exp (2 * C * c) * ∑ y ∈ p.cell m, Real.exp (-(θ * torusDist x y)) := fun m => by
    have pt : ∀ y ∈ p.cell m, Real.exp (-(c * d l m / p.ρ)) ≤
        Real.exp (2 * C * c) * Real.exp (-(θ * torusDist x y)) := fun y hy => by
      obtain ⟨x', hx', y', hy', e⟩ := (hd l m).2
      have a := rec_tri hh x x' y
      have b := rec_tri hh x' y' y
      have a' := rec_diam hh (hp.box l) hx hx'
      have b' := rec_diam hh (hp.box m) hy' hy
      rw [← Real.exp_add, Real.exp_le_exp]
      have k : c / p.ρ * sdist p.h x y ≤ c / p.ρ * (d l m + 2 * C * p.ρ) := by
        gcongr
        linarith
      have k1 : c / p.ρ * sdist p.h x y = θ * torusDist x y := by rw [hθ, sdist]; ring
      have k2 : c / p.ρ * (d l m + 2 * C * p.ρ) = c * d l m / p.ρ + 2 * C * c := by
        field_simp
      linarith
    have s := Finset.card_nsmul_le_sum (p.cell m) _ _ pt
    rw [nsmul_eq_mul, ← Finset.mul_sum] at s
    refine le_trans ?_ s
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (rec_card hh hρ hC0 (hp.box m)) (Real.exp_pos _).le
  have tot : (∑ m, Real.exp (-(c * d l m / p.ρ))) * A ≤
      Real.exp (2 * C * c) * (2 * ((2 + θ) / θ)) ^ 2 := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun m _ => one m).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (rec_torus_sum θ0 x)) (Real.exp_pos _).le
    classical
    rw [← Finset.sum_biUnion fun m _ m' _ hm => hp.disj m m' hm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => (Real.exp_pos _).le
  have θc : θ ≤ c := by
    rw [hθ, div_le_iff₀ hρ]
    exact mul_le_mul_of_nonneg_left hp.mesh_le hc.le
  have fin : (2 * ((2 + θ) / θ)) ^ 2 ≤ C ^ 2 * (2 * ((2 + c) / c)) ^ 2 * A := by
    have : 2 * ((2 + θ) / θ) ≤ C * (2 * ((2 + c) / c)) * (p.ρ / (C * p.h)) := by
      have e : C * (2 * ((2 + c) / c)) * (p.ρ / (C * p.h)) = 2 * ((2 + c) / θ) := by
        rw [hθ]; field_simp
      rw [e]
      gcongr
    calc _ ≤ (C * (2 * ((2 + c) / c)) * (p.ρ / (C * p.h))) ^ 2 := by gcongr
      _ = _ := by rw [hA]; ring
  refine le_of_mul_le_mul_right (tot.trans ?_) A0
  calc _ ≤ Real.exp (2 * C * c) * (C ^ 2 * (2 * ((2 + c) / c)) ^ 2 * A) := by gcongr
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- A symmetric kernel with bounded row sums. -/
private lemma rec_schur [Fintype κ] {k : κ → κ → ℝ} (h0 : ∀ l m, 0 ≤ k l m)
    (hk : ∀ l m, k l m = k m l) {M : ℝ} (hM : ∀ l, ∑ m, k l m ≤ M) (T : Finset κ) (α : κ → ℝ) :
    ∑ l ∈ T, ∑ m ∈ T, k l m * (α l * α m) ≤ M * ∑ l ∈ T, α l ^ 2 := by
  have row : ∀ l, ∑ m ∈ T, k l m ≤ M := fun l =>
    (Finset.sum_le_univ_sum_of_nonneg fun m => h0 l m).trans (hM l)
  have a : ∑ l ∈ T, ∑ m ∈ T, k l m * α l ^ 2 ≤ M * ∑ l ∈ T, α l ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row l) (sq_nonneg _)
  have b : ∑ l ∈ T, ∑ m ∈ T, k l m * α m ^ 2 = ∑ l ∈ T, ∑ m ∈ T, k l m * α l ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [hk]
  have c : ∑ l ∈ T, ∑ m ∈ T, k l m * (α l * α m) ≤
      ∑ l ∈ T, ∑ m ∈ T, (k l m * α l ^ 2 + k l m * α m ^ 2) / 2 := by
    refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => ?_
    nlinarith [mul_nonneg (h0 l m) (sq_nonneg (α l - α m))]
  refine c.trans ?_
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [b]
  linarith

/-! ### The norm of a complex function, site by site -/

/-- The two differences of `f` at a site and `(h/ρ) f`. -/
def reconstruct_vec (p : Patch N κ) (f : Site N → ℂ) (x : Site N) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![f (x + (1, 0)) - f x, f (x + (0, 1)) - f x, ((p.h / p.ρ : ℝ) : ℂ) * f x]

/-- `‖∇_h f‖² + ρ⁻² ‖f‖²` on a set, for a complex function. -/
def reconstruct_norm (p : Patch N κ) (S : Set (Site N)) (f : Site N → ℂ) : ℝ :=
  bondOn S f + massOn p.h S f / p.ρ ^ 2

omit [NeZero N] [Fintype κ] [DecidableEq κ] in
private lemma rec_vec_sq (p : Patch N κ) (f : Site N → ℂ) (x : Site N) :
    ‖reconstruct_vec p f x‖ ^ 2 = ‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2 +
      (p.h / p.ρ) ^ 2 * ‖f x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [reconstruct_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]

omit [NeZero N] [Fintype κ] [DecidableEq κ] in
private lemma rec_vec_sum (p : Patch N κ) (T : Finset κ) (a : κ → ℂ) (W : κ → Site N → ℂ)
    (x : Site N) : reconstruct_vec p (fun x => ∑ l ∈ T, a l * W l x) x =
      ∑ l ∈ T, a l • reconstruct_vec p (W l) x := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  fin_cases i
  · simp [reconstruct_vec, mul_sub]
  · simp [reconstruct_vec, mul_sub]
  · simp only [reconstruct_vec, Fin.reduceFinMk, Matrix.cons_val, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_nC_univ (p : Patch N κ) (f : Site N → ℂ) :
    reconstruct_norm p Set.univ f = ∑ x, ‖reconstruct_vec p f x‖ ^ 2 := by
  simp only [reconstruct_norm, bondOn, massOn, Set.mem_univ, and_self, ite_true, rec_vec_sq,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_nC_mono (p : Patch N κ) {S S' : Set (Site N)} (hS : S ⊆ S') (f : Site N → ℂ) :
    reconstruct_norm p S f ≤ reconstruct_norm p S' f := by
  classical
  have key : ∀ (P P' : Prop) [Decidable P] [Decidable P'] (a : ℝ), (P → P') →
      (if P then a ^ 2 else 0) ≤ if P' then a ^ 2 else 0 := by
    intro P P' _ _ a h
    by_cases hP : P
    · rw [ite_eq_left hP, ite_eq_left (h hP)]
    · rw [ite_eq_right hP]
      split_ifs <;> positivity
  refine add_le_add (Finset.sum_le_sum fun x _ => add_le_add
      (key _ _ _ fun h => ⟨hS h.1, hS h.2⟩) (key _ _ _ fun h => ⟨hS h.1, hS h.2⟩))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      key _ _ _ fun h => hS h) (sq_nonneg _)) (sq_nonneg _))

omit [Fintype κ] [DecidableEq κ] in
/-- The sites with both steps in `S` contribute at most the norm on `S`. -/
private lemma rec_nC_on (p : Patch N κ) {A S : Set (Site N)} [DecidablePred (· ∈ A)]
    (hA : ∀ x ∈ A, x ∈ S ∧ x + (1, 0) ∈ S ∧ x + (0, 1) ∈ S) (f : Site N → ℂ) :
    ∑ x, (if x ∈ A then ‖reconstruct_vec p f x‖ ^ 2 else 0) ≤ reconstruct_norm p S f := by
  classical
  have e : reconstruct_norm p S f = ∑ x, (((if x ∈ S ∧ x + (1, 0) ∈ S then
      ‖f (x + (1, 0)) - f x‖ ^ 2 else 0) + if x ∈ S ∧ x + (0, 1) ∈ S then
      ‖f (x + (0, 1)) - f x‖ ^ 2 else 0) + (p.h / p.ρ) ^ 2 * if x ∈ S then ‖f x‖ ^ 2 else 0) := by
    simp only [reconstruct_norm, bondOn, massOn, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [e]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ A
  · obtain ⟨h1, h2, h3⟩ := hA x hx
    rw [ite_eq_left hx, ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h3⟩, ite_eq_left h1, rec_vec_sq]
  · rw [ite_eq_right hx]
    refine add_nonneg (add_nonneg ?_ ?_) (mul_nonneg (sq_nonneg _) ?_) <;> split_ifs <;> positivity

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_nC_nonneg (p : Patch N κ) (S : Set (Site N)) (f : Site N → ℂ) :
    0 ≤ reconstruct_norm p S f := by
  classical
  refine le_trans ?_ (rec_nC_on p (A := ∅) (fun x hx => absurd hx (Set.notMem_empty x)) f)
  simp

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_nC_real (p : Patch N κ) (S : Set (Site N)) (f : Site N → ℝ) :
    reconstruct_norm p S (fun x => (f x : ℂ)) = p.normOn S f := by
  rw [reconstruct_norm, Patch.normOn]

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_nC_parts (p : Patch N κ) (S : Set (Site N)) (f : Site N → ℂ) :
    reconstruct_norm p S f = p.normOn S (fun x => (f x).re) + p.normOn S fun x => (f x).im := by
  classical
  have n2 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have key : ∀ (P : Prop) [Decidable P] (a b : ℝ), (if P then a + b else 0) =
      (if P then a else 0) + if P then b else 0 := fun P _ a b => by split_ifs <;> simp
  rw [rec_normOn, rec_normOn, reconstruct_norm, bondOn, massOn]
  simp only [n2, key, Complex.sub_re, Complex.sub_im, Finset.sum_add_distrib]
  ring

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_nC_add (p : Patch N κ) (S : Set (Site N)) (f g : Site N → ℂ) :
    reconstruct_norm p S (fun x => f x + g x) ≤
      2 * reconstruct_norm p S f + 2 * reconstruct_norm p S g := by
  classical
  have key : ∀ (P : Prop) [Decidable P] (a b : ℂ), (if P then ‖a + b‖ ^ 2 else 0) ≤
      2 * (if P then ‖a‖ ^ 2 else 0) + 2 * if P then ‖b‖ ^ 2 else 0 := by
    intro P _ a b
    split_ifs
    · have := norm_add_le a b
      have := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    · simp
  have h1 : bondOn S (fun x => f x + g x) ≤ 2 * bondOn S f + 2 * bondOn S g := by
    simp only [bondOn]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have a := key (x ∈ S ∧ x + (1, 0) ∈ S) (f (x + (1, 0)) - f x) (g (x + (1, 0)) - g x)
    have b := key (x ∈ S ∧ x + (0, 1) ∈ S) (f (x + (0, 1)) - f x) (g (x + (0, 1)) - g x)
    rw [← add_sub_add_comm] at a b
    linarith
  have h2 : massOn p.h S (fun x => f x + g x) ≤ 2 * massOn p.h S f + 2 * massOn p.h S g := by
    have : (∑ x, if x ∈ S then ‖f x + g x‖ ^ 2 else 0) ≤
        2 * (∑ x, if x ∈ S then ‖f x‖ ^ 2 else 0) + 2 * ∑ x, if x ∈ S then ‖g x‖ ^ 2 else 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => key _ _ _
    simp only [massOn]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg p.h)
    linarith
  have h3 := div_le_div_of_nonneg_right h2 (sq_nonneg p.ρ)
  simp only [reconstruct_norm]
  refine (add_le_add h1 h3).trans_eq ?_
  ring

private lemma rec_massOn_univ (h : ℝ) (f : Site N → ℂ) :
    massOn h Set.univ f = h ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  simp [massOn]

private lemma rec_massOn_nonneg (h : ℝ) (f : Site N → ℂ) : 0 ≤ massOn h Set.univ f := by
  rw [rec_massOn_univ]
  positivity

private lemma rec_shiftC (F : Site N → ℝ) (v : Site N) : ∑ x, F (x - v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.subRight v) F

omit [Fintype κ] [DecidableEq κ] in
/-- The norm against the second norm. -/
private lemma rec_nC_crude (p : Patch N κ) (hh : 0 < p.h) (hhρ : p.h ≤ p.ρ) (f : Site N → ℂ) :
    reconstruct_norm p Set.univ f ≤ 9 * (p.h ^ 2)⁻¹ * massOn p.h Set.univ f := by
  have hρ : 0 < p.ρ := hh.trans_le hhρ
  have pt : ∀ x, ‖reconstruct_vec p f x‖ ^ 2 ≤
      2 * ‖f (x + (1, 0))‖ ^ 2 + 2 * ‖f (x + (0, 1))‖ ^ 2 + 5 * ‖f x‖ ^ 2 := fun x => by
    have key : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have q : (p.h / p.ρ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hρ).2 hhρ)
    have := mul_le_mul_of_nonneg_right q (sq_nonneg ‖f x‖)
    have a := key (f (x + (1, 0))) (f x)
    have b := key (f (x + (0, 1))) (f x)
    rw [rec_vec_sq]
    linarith
  have s := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => pt x
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s
  rw [rec_shift (fun x => ‖f x‖ ^ 2), rec_shift (fun x => ‖f x‖ ^ 2)] at s
  rw [rec_nC_univ, rec_massOn_univ, mul_assoc, inv_mul_cancel_left₀ (by positivity)]
  linarith

omit [Fintype κ] [DecidableEq κ] in
/-- The Cauchy-Schwarz inequality when each site is far from one of two sets. -/
private lemma rec_split (p : Patch N κ) {S₁ S₂ : Set (Site N)}
    (hS : ∀ x, (x ∈ S₁ ∧ x + (1, 0) ∈ S₁ ∧ x + (0, 1) ∈ S₁) ∨
      (x ∈ S₂ ∧ x + (1, 0) ∈ S₂ ∧ x + (0, 1) ∈ S₂)) (f g : Site N → ℂ) :
    ∑ x, ‖reconstruct_vec p f x‖ * ‖reconstruct_vec p g x‖ ≤
      Real.sqrt (reconstruct_norm p S₁ f) * Real.sqrt (reconstruct_norm p Set.univ g) +
        Real.sqrt (reconstruct_norm p Set.univ f) * Real.sqrt (reconstruct_norm p S₂ g) := by
  classical
  set A : Set (Site N) := {x | x ∈ S₁ ∧ x + (1, 0) ∈ S₁ ∧ x + (0, 1) ∈ S₁}
  have hA : ∀ x ∈ Aᶜ, x ∈ S₂ ∧ x + (1, 0) ∈ S₂ ∧ x + (0, 1) ∈ S₂ :=
    fun x hx => (hS x).resolve_left hx
  have sq_ite : ∀ (P : Prop) [Decidable P] (a : ℝ), (if P then a else 0) ^ 2 =
      if P then a ^ 2 else 0 := fun P _ a => by split_ifs <;> simp
  have a := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun x => if x ∈ A then ‖reconstruct_vec p f x‖ else 0) fun x => ‖reconstruct_vec p g x‖
  have b := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖reconstruct_vec p f x‖)
    fun x => if x ∈ Aᶜ then ‖reconstruct_vec p g x‖ else 0
  simp only [sq_ite, ← rec_nC_univ] at a b
  have a' := a.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (rec_nC_on p (fun x hx => hx) f)) (Real.sqrt_nonneg _))
  have b' := b.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (rec_nC_on p hA g)) (Real.sqrt_nonneg _))
  refine le_trans (le_of_eq ?_) (add_le_add a' b')
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx, ite_eq_right (fun h : x ∈ Aᶜ => h hx), mul_zero, add_zero]
  · rw [ite_eq_right hx, ite_eq_left (show x ∈ Aᶜ from hx), zero_mul, zero_add]

omit [Fintype κ] [DecidableEq κ] in
/-- The product of two lifts decays in the distance of their cells. -/
private lemma rec_pair {c K : ℝ} (hc : 0 < c) (hK : 0 < K) {p : Patch N κ}
    (hh : 0 < p.h) (hhρ : p.h ≤ p.ρ) {d : κ → κ → ℝ} (hd : reconstruct_IsDist p d)
    {W : κ → Site N → ℝ} {l m : κ}
    (hl : ∀ s : ℝ, 0 ≤ s → p.normOn (p.awayFrom (p.cell l) s) (W l) ≤
      K * Real.exp (-(c * s / p.ρ)))
    (hm : ∀ s : ℝ, 0 ≤ s → p.normOn (p.awayFrom (p.cell m) s) (W m) ≤
      K * Real.exp (-(c * s / p.ρ))) :
    ∑ x, ‖reconstruct_vec p (fun x => (W l x : ℂ)) x‖ *
        ‖reconstruct_vec p (fun x => (W m x : ℂ)) x‖ ≤
      2 * (K * Real.exp c) * Real.exp (-(c / 4 * d l m / p.ρ)) := by
  have hρ : 0 < p.ρ := hh.trans_le hhρ
  set s := max 0 (d l m / 2 - p.h) with hs
  have s0 : 0 ≤ s := le_max_left _ _
  have step : ∀ (j : κ) (x : Site N), (∀ y ∈ p.cell j, d l m / 2 ≤ sdist p.h x y) →
      x ∈ p.awayFrom (p.cell j) s ∧ x + (1, 0) ∈ p.awayFrom (p.cell j) s ∧
        x + (0, 1) ∈ p.awayFrom (p.cell j) s := by
    intro j x hx
    have st : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → x + e ∈ p.awayFrom (p.cell j) s := by
      intro e he y hy
      have a := (rec_step hh he x).1
      have b := rec_tri hh x (x + e) y
      have := hx y hy
      exact max_le (rec_dist_nonneg hh _ _) (by linarith)
    refine ⟨fun y hy => ?_, st _ (Or.inl rfl), st _ (Or.inr rfl)⟩
    have := hx y hy
    exact max_le (rec_dist_nonneg hh _ _) (by linarith)
  have cover : ∀ x, (x ∈ p.awayFrom (p.cell l) s ∧ x + (1, 0) ∈ p.awayFrom (p.cell l) s ∧
      x + (0, 1) ∈ p.awayFrom (p.cell l) s) ∨ (x ∈ p.awayFrom (p.cell m) s ∧
        x + (1, 0) ∈ p.awayFrom (p.cell m) s ∧ x + (0, 1) ∈ p.awayFrom (p.cell m) s) := by
    intro x
    by_cases h1 : ∀ y ∈ p.cell l, d l m / 2 ≤ sdist p.h x y
    · exact Or.inl (step l x h1)
    · push Not at h1
      obtain ⟨y, hy, hlt⟩ := h1
      refine Or.inr (step m x fun y' hy' => ?_)
      have a := (hd l m).1 y hy y' hy'
      have b := rec_tri hh y x y'
      rw [rec_comm p.h y x] at b
      linarith
  have ex : Real.exp (-(c * s / p.ρ)) ≤ (Real.exp c * Real.exp (-(c / 4 * d l m / p.ρ))) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul, Real.exp_le_exp]
    have a : c / p.ρ * (d l m / 2 - p.h) ≤ c / p.ρ * s := by
      gcongr
      exact le_max_right _ _
    have b : c / p.ρ * p.h ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left hhρ hc.le
    have e1 : c * s / p.ρ = c / p.ρ * s := by ring
    have e2 : ((2 : ℕ) : ℝ) * (c + -(c / 4 * d l m / p.ρ)) =
        2 * c - c / p.ρ * (d l m / 2) := by push_cast; ring
    rw [e1, e2]
    linarith
  have far : ∀ j, (∀ s : ℝ, 0 ≤ s → p.normOn (p.awayFrom (p.cell j) s) (W j) ≤
      K * Real.exp (-(c * s / p.ρ))) →
      Real.sqrt (reconstruct_norm p (p.awayFrom (p.cell j) s) fun x => (W j x : ℂ)) ≤
        Real.sqrt K * (Real.exp c * Real.exp (-(c / 4 * d l m / p.ρ))) ∧
      Real.sqrt (reconstruct_norm p Set.univ fun x => (W j x : ℂ)) ≤ Real.sqrt K := by
    intro j hj
    rw [rec_nC_real, rec_nC_real]
    constructor
    · rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp c * Real.exp (-(c / 4 * d l m / p.ρ))),
        ← Real.sqrt_mul hK.le]
      exact Real.sqrt_le_sqrt ((hj s s0).trans (mul_le_mul_of_nonneg_left ex hK.le))
    · refine Real.sqrt_le_sqrt ?_
      have a := hj 0 le_rfl
      have e : p.awayFrom (p.cell j) 0 = Set.univ :=
        Set.eq_univ_of_forall fun x y _ => rec_dist_nonneg hh _ _
      rwa [e, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at a
  refine (rec_split p cover _ _).trans ?_
  obtain ⟨l1, l2⟩ := far l hl
  obtain ⟨m1, m2⟩ := far m hm
  have k := Real.mul_self_sqrt hK.le
  calc _ ≤ Real.sqrt K * (Real.exp c * Real.exp (-(c / 4 * d l m / p.ρ))) * Real.sqrt K +
        Real.sqrt K * (Real.sqrt K * (Real.exp c * Real.exp (-(c / 4 * d l m / p.ρ)))) := by gcongr
    _ = 2 * (Real.sqrt K * Real.sqrt K * Real.exp c) * Real.exp (-(c / 4 * d l m / p.ρ)) := by ring
    _ = _ := by rw [k]

omit [DecidableEq κ] in
/-- The norm of a combination of the lifts. -/
private lemma rec_lift_norm {c K : ℝ} (hc : 0 < c) (hK : 0 < K) {p : Patch N κ}
    (hh : 0 < p.h) (hhρ : p.h ≤ p.ρ) {d : κ → κ → ℝ} (hd : reconstruct_IsDist p d) {M : ℝ}
    (hM : ∀ l, ∑ m, Real.exp (-(c / 4 * d l m / p.ρ)) ≤ M) {T : Finset κ}
    {W : κ → Site N → ℝ} (hW : ∀ l ∈ T, ∀ s : ℝ, 0 ≤ s →
      p.normOn (p.awayFrom (p.cell l) s) (W l) ≤ K * Real.exp (-(c * s / p.ρ))) (a : κ → ℂ) :
    reconstruct_norm p Set.univ (fun x => ∑ l ∈ T, a l * (W l x : ℂ)) ≤
      2 * (K * Real.exp c) * (M * ∑ l ∈ T, ‖a l‖ ^ 2) := by
  set w : κ → Site N → ℝ := fun l x => ‖reconstruct_vec p (fun x => (W l x : ℂ)) x‖ with hw
  have pt : ∀ x, ‖reconstruct_vec p (fun x => ∑ l ∈ T, a l * (W l x : ℂ)) x‖ ^ 2 ≤
      ∑ l ∈ T, ∑ m ∈ T, ‖a l‖ * ‖a m‖ * (w l x * w m x) := fun x => by
    rw [rec_vec_sum p T a fun l x => (W l x : ℂ)]
    have b : ‖∑ l ∈ T, a l • reconstruct_vec p (fun x => (W l x : ℂ)) x‖ ≤
        ∑ l ∈ T, ‖a l‖ * w l x := (norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun l _ => norm_smul _ _)
    refine (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq ?_
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  rw [rec_nC_univ]
  refine (Finset.sum_le_sum fun x _ => pt x).trans ?_
  rw [Finset.sum_comm]
  have swap : ∀ l ∈ T, ∑ x, ∑ m ∈ T, ‖a l‖ * ‖a m‖ * (w l x * w m x) ≤
      ∑ m ∈ T, 2 * (K * Real.exp c) *
        (Real.exp (-(c / 4 * d l m / p.ρ)) * (‖a l‖ * ‖a m‖)) := fun l hl => by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (rec_pair hc hK hh hhρ hd (hW l hl) (hW m hm))
      (by positivity)).trans_eq ?_
    ring
  refine (Finset.sum_le_sum swap).trans ?_
  simp only [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact rec_schur (fun _ _ => (Real.exp_pos _).le) (fun l m => by rw [rec_dist_symm hd]) hM T _

/-! ### The weighted estimate -/

/-- The pairing with a real function, by real and imaginary parts. -/
private lemma rec_pairC (h : ℝ) (e : Site N → ℝ) (f : Site N → ℂ) :
    pairC h e f = (latPair h e fun x => (f x).re : ℝ) +
      (latPair h e fun x => (f x).im : ℝ) * Complex.I := by
  simp only [pairC, latPair]
  push_cast
  rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  conv_lhs => rw [← Complex.re_add_im (f x)]
  ring

private lemma rec_pairC_norm (h : ℝ) (e : Site N → ℝ) (f : Site N → ℂ) :
    ‖pairC h e f‖ ≤ h ^ 2 * ∑ x, |e x| * ‖f x‖ := by
  rw [pairC, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (sq_nonneg _)
  exact Finset.sum_congr rfl fun x _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The Cauchy-Schwarz inequality for the pairing. -/
private lemma rec_pair_sq (h : ℝ) (e : Site N → ℝ) (f : Site N → ℂ) :
    (h ^ 2 * ∑ x, |e x| * ‖f x‖) ^ 2 ≤ latMass h e * massOn h Set.univ f := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |e x|) fun x => ‖f x‖
  simp only [sq_abs] at a
  rw [rec_massOn_univ, latMass]
  calc _ = (h ^ 2) ^ 2 * (∑ x, |e x| * ‖f x‖) ^ 2 := by ring
    _ ≤ (h ^ 2) ^ 2 * ((∑ x, e x ^ 2) * ∑ x, ‖f x‖ ^ 2) := by gcongr
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_mass_le (p : Patch N κ) (hρ : 0 < p.ρ) (f : Site N → ℂ) :
    massOn p.h Set.univ f ≤ p.ρ ^ 2 * reconstruct_norm p Set.univ f := by
  have b0 : 0 ≤ bondOn Set.univ f := Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  rw [reconstruct_norm, mul_add, mul_div_cancel₀ _ (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

omit [Fintype κ] [DecidableEq κ] in
/-- A function in the dual of `‖·‖_ρ`. -/
private lemma rec_dual (p : Patch N κ) (hρ : 0 < p.ρ) (g : Site N → ℝ) (F : Site N → ℂ) :
    ‖pairC p.h g F‖ ≤
      p.ρ * Real.sqrt (massOn p.h Set.univ F) * Real.sqrt (p.normOn Set.univ g) := by
  have a := (rec_pairC_norm p.h g F).trans (Real.le_sqrt_of_sq_le (rec_pair_sq p.h g F))
  have m : latMass p.h g ≤ p.ρ ^ 2 * p.normOn Set.univ g := by
    have := rec_mass_le p hρ fun x => (g x : ℂ)
    rw [rec_nC_real, rec_massOn_univ] at this
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, latMass] using this
  refine a.trans ?_
  have n0 := rec_norm_nonneg p Set.univ g
  calc _ ≤ Real.sqrt (p.ρ ^ 2 * p.normOn Set.univ g * massOn p.h Set.univ F) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right m (rec_massOn_nonneg _ _))
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hρ.le]
        ring

omit [Fintype κ] [DecidableEq κ] in
/-- Multiplication by the weight costs its largest value. -/
private lemma rec_mult (p : Patch N κ) {φ : Site N → ℝ} {δ μ : ℝ} (hδ : δ ≤ 1)
    (hs : 16 * δ ^ 2 ≤ p.h ^ 2 / p.ρ ^ 2) (hμ : ∀ x, φ x ≤ μ)
    (hφ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      φ (x + e) ≤ φ x + δ ∧ φ x ≤ φ (x + e) + δ) (G : Site N → ℝ) :
    p.normOn Set.univ (fun x => Real.exp (φ x) * G x) ≤
      2 * Real.exp μ ^ 2 * p.normOn Set.univ G := by
  have key : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      (Real.exp (φ (x + e)) * G (x + e) - Real.exp (φ x) * G x) ^ 2 ≤
        Real.exp μ ^ 2 * (2 * (G (x + e) - G x) ^ 2 + 8 * δ ^ 2 * G x ^ 2) := by
    intro e he x
    have a := rec_exp (hφ e he x).1 (hφ e he x).2 hδ
    have b : (Real.exp (φ (x + e)) - Real.exp (φ x)) ^ 2 ≤ (2 * δ * Real.exp (φ x)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) a 2
    have c1 := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (hμ (x + e))) 2
    have c2 := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (hμ x)) 2
    calc _ ≤ 2 * (Real.exp (φ (x + e)) ^ 2 * (G (x + e) - G x) ^ 2) +
          2 * ((Real.exp (φ (x + e)) - Real.exp (φ x)) ^ 2 * G x ^ 2) := by
          nlinarith [sq_nonneg (Real.exp (φ (x + e)) * (G (x + e) - G x) -
            (Real.exp (φ (x + e)) - Real.exp (φ x)) * G x)]
      _ ≤ 2 * (Real.exp μ ^ 2 * (G (x + e) - G x) ^ 2) +
          2 * ((2 * δ * Real.exp (φ x)) ^ 2 * G x ^ 2) := by gcongr
      _ = 2 * (Real.exp μ ^ 2 * (G (x + e) - G x) ^ 2) +
          8 * δ ^ 2 * (Real.exp (φ x) ^ 2 * G x ^ 2) := by ring
      _ ≤ 2 * (Real.exp μ ^ 2 * (G (x + e) - G x) ^ 2) +
          8 * δ ^ 2 * (Real.exp μ ^ 2 * G x ^ 2) := by gcongr
      _ = _ := by ring
  have Q0 : 0 ≤ ∑ x, G x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have gr : latGrad (fun x => Real.exp (φ x) * G x) ≤
      Real.exp μ ^ 2 * (2 * latGrad G + 16 * δ ^ 2 * ∑ x, G x ^ 2) := by
    refine (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      add_le_add (key (1, 0) (Or.inl rfl) x) (key (0, 1) (Or.inr rfl) x)).trans_eq ?_
    simp only [latGrad, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have ma : latMass p.h (fun x => Real.exp (φ x) * G x) ≤ Real.exp μ ^ 2 * latMass p.h G := by
    rw [latMass, latMass, mul_left_comm, Finset.mul_sum _ _ (Real.exp μ ^ 2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
    rw [mul_pow]
    have := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (hμ x)) 2
    gcongr
  rw [rec_normOn_univ, rec_normOn_univ]
  have s3 := mul_le_mul_of_nonneg_right hs Q0
  calc _ ≤ Real.exp μ ^ 2 * (2 * latGrad G + p.h ^ 2 / p.ρ ^ 2 * ∑ x, G x ^ 2) +
        Real.exp μ ^ 2 * latMass p.h G / p.ρ ^ 2 := by
        refine add_le_add (gr.trans ?_) (div_le_div_of_nonneg_right ma (sq_nonneg _))
        gcongr
    _ = _ := by rw [latMass]; ring

/-- The end of the energy estimate. -/
private lemma rec_close {K₁ b n P X : ℝ} (hK : 1 ≤ K₁) (hb0 : 0 ≤ b) (hb : 8 * b * K₁ ≤ 1)
    (n0 : 0 ≤ n) (P0 : 0 ≤ P) (h1 : n ≤ K₁ * (8 * b ^ 2 * n + X))
    (h2 : X ≤ n / (8 * K₁) + n / (8 * K₁) + 4 * P * Real.sqrt n) :
    n ≤ 64 * K₁ ^ 2 * P ^ 2 := by
  have K0 : 0 < K₁ := by linarith
  have hb1 : 8 * b ≤ 1 := by nlinarith
  have fin := h1.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (8 * b ^ 2 * n)) h2) K0.le)
  have f1 : K₁ * (8 * b ^ 2 * n) ≤ n / 8 := by
    have : 8 * b ^ 2 * K₁ ≤ 1 / 8 := by nlinarith
    nlinarith
  have f2 : K₁ * (n / (8 * K₁)) = n / 8 := by field_simp
  have f3 : n ≤ 8 * K₁ * P * Real.sqrt n := by
    have : 0 ≤ K₁ * P * Real.sqrt n := by positivity
    rw [mul_add, mul_add, mul_add, f2] at fin
    linarith
  have f4 : Real.sqrt n ≤ 8 * K₁ * P := by
    rcases (Real.sqrt_nonneg n).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      rwa [Real.mul_self_sqrt n0]
  calc n = Real.sqrt n ^ 2 := (Real.sq_sqrt n0).symm
    _ ≤ (8 * K₁ * P) ^ 2 := by gcongr
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- The energy estimate with a weight which is zero on `Z` and constant on the supports of the
readings, for a forcing `R` and a forcing `F` on `Z`. The height does not contribute, and a small
central term is absorbed. -/
private lemma rec_weighted {C K₁ μ b ε τ σ : ℝ} {p : Patch N κ}
    (hp : IsPatch C (1 / 2) p) {T : Finset κ} (hK : 1 ≤ K₁)
    (co : ∀ g, p.NullOn T g → p.normOn Set.univ g ≤ K₁ * p.formOf g g) {φ : Site N → ℝ}
    (φμ : ∀ x, φ x ≤ μ) (φe : ∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → φ x = m) (hb0 : 0 ≤ b)
    (hb : 8 * b * K₁ ≤ 1) (hφ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      φ (x + e) ≤ φ x + b * (p.h / p.ρ) ∧ φ x ≤ φ (x + e) + b * (p.h / p.ρ))
    (φo : ∀ x y, p.o x ≠ 0 → p.o y ≠ 0 → φ x ≤ φ y + 1) {Z : Set (Site N)}
    (φZ : ∀ x ∈ Z, φ x = 0) {f : Site N → ℂ} (h1 : p.NullOn T fun x => (f x).re)
    (h2 : p.NullOn T fun x => (f x).im) {z₀ : ℂ}
    (hz : 8 * K₁ * C ^ 2 * Real.exp 1 * ‖z₀‖ ≤ 1) {R F : Site N → ℂ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hF : ∀ x ∉ Z, F x = 0)
    (dR : ∀ g, SuppIn (p.regionOf T) g → ‖pairC p.h g R‖ ≤ τ * Real.sqrt (p.normOn Set.univ g))
    (dF : ∀ g, ‖pairC p.h g F‖ ≤ σ * Real.sqrt (p.normOn Set.univ g))
    (eq : ∀ g, p.NullOn T g →
      (p.formOf g (fun x => (f x).re) : ℂ) + (p.formOf g (fun x => (f x).im) : ℂ) * Complex.I =
        (ε : ℂ) * Complex.I * pairC p.h g f -
          z₀ * (pairC p.h p.o f * pairC p.h p.o fun x => (g x : ℂ)) + pairC p.h g R +
            pairC p.h g F) :
    reconstruct_norm p Set.univ (fun x => (Real.exp (φ x) : ℂ) * f x) ≤
      64 * K₁ ^ 2 * (Real.exp μ * τ + σ) ^ 2 := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have K0 : 0 < K₁ := by linarith
  have hb1 : 8 * b ≤ 1 := by nlinarith
  have q1 : p.h / p.ρ ≤ 1 := (div_le_one hρ).2 hp.mesh_le
  have q0 : 0 ≤ p.h / p.ρ := by positivity
  set δ := b * (p.h / p.ρ) with hδ
  have δ1 : δ ≤ 1 := by rw [hδ]; nlinarith
  have δ2 : δ ^ 2 = b ^ 2 * (p.h ^ 2 / p.ρ ^ 2) := by rw [hδ]; ring
  have δ3 : 16 * δ ^ 2 ≤ p.h ^ 2 / p.ρ ^ 2 := by
    have : 0 ≤ p.h ^ 2 / p.ρ ^ 2 := by positivity
    have : 16 * b ^ 2 ≤ 1 := by nlinarith
    rw [δ2]
    nlinarith
  have cst : ∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → Real.exp (φ x) = m := fun l => by
    obtain ⟨m, hm⟩ := φe l
    exact ⟨Real.exp m, fun x hx => by rw [hm x hx]⟩
  set G : Site N → ℂ := fun x => (Real.exp (φ x) : ℂ) * f x with hG
  set n := reconstruct_norm p Set.univ G with hn
  have n0 : 0 ≤ n := rec_nC_nonneg p _ _
  -- the central term
  have cen : ∀ g : Site N → ℝ, (∀ x, |g x| ≤ Real.exp (φ x) * (Real.exp (φ x) * ‖f x‖)) →
      ‖z₀ * (pairC p.h p.o f * pairC p.h p.o fun x => (g x : ℂ))‖ ≤ n / (8 * K₁) := by
    intro g hg
    set q := p.h ^ 2 * ∑ x, |p.o x| * ‖G x‖ with hq
    have Gn : ∀ x, ‖G x‖ = Real.exp (φ x) * ‖f x‖ := fun x => by
      rw [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have a : ‖pairC p.h p.o f‖ * ‖pairC p.h p.o fun x => (g x : ℂ)‖ ≤ Real.exp 1 * q ^ 2 := by
      refine (mul_le_mul (rec_pairC_norm _ _ _) (rec_pairC_norm _ _ _) (norm_nonneg _)
        (by positivity)).trans ?_
      have e1 : ∀ s t : ℝ, p.h ^ 2 * s * (p.h ^ 2 * t) = (p.h ^ 2) ^ 2 * (s * t) :=
        fun s t => by ring
      have e2 : Real.exp 1 * q ^ 2 = (p.h ^ 2) ^ 2 *
          ∑ x, ∑ y, Real.exp 1 * (|p.o x| * ‖G x‖ * (|p.o y| * ‖G y‖)) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        rw [hq]
        ring
      rw [e1, e2, Finset.sum_mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum
        fun y _ => ?_) (sq_nonneg _)
      by_cases hx : p.o x = 0
      · simp [hx]
      by_cases hy : p.o y = 0
      · simp [hy]
      have ex : Real.exp (φ y) ≤ Real.exp 1 * Real.exp (φ x) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [φo y x hy hx]
      rw [Gn, Gn, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ |p.o x| * ‖f x‖ * (|p.o y| * (Real.exp (φ y) * (Real.exp (φ y) * ‖f y‖))) := by
            gcongr
            exact hg y
        _ ≤ |p.o x| * ‖f x‖ *
            (|p.o y| * (Real.exp 1 * Real.exp (φ x) * (Real.exp (φ y) * ‖f y‖))) := by gcongr
        _ = _ := by ring
    have c : q ^ 2 ≤ C ^ 2 * n := by
      obtain ⟨l, hl⟩ := hp.read_o
      refine (rec_pair_sq p.h p.o G).trans ?_
      calc _ ≤ (C / p.ρ) ^ 2 * (p.ρ ^ 2 * n) :=
            mul_le_mul hl.mass (rec_mass_le p hρ G) (rec_massOn_nonneg _ _) (sq_nonneg _)
        _ = _ := by field_simp
    rw [norm_mul, norm_mul, le_div_iff₀ (by positivity)]
    have a' := a.trans (mul_le_mul_of_nonneg_left c (Real.exp_pos 1).le)
    calc _ ≤ ‖z₀‖ * (Real.exp 1 * (C ^ 2 * n)) * (8 * K₁) := by gcongr
      _ = (8 * K₁ * C ^ 2 * Real.exp 1 * ‖z₀‖) * n := by ring
      _ ≤ 1 * n := by gcongr
      _ = n := one_mul n
  -- one component
  have comp : ∀ u : Site N → ℝ, p.NullOn T u → (∀ x, |u x| ≤ ‖f x‖) →
      let g := fun x => Real.exp (φ x) * (Real.exp (φ x) * u x)
      let H := fun x => Real.exp (φ x) * u x
      p.NullOn T g ∧ p.normOn Set.univ H ≤
          K₁ * (8 * b ^ 2 * p.normOn Set.univ H + p.formOf g u) ∧
        ‖z₀ * (pairC p.h p.o f * pairC p.h p.o fun x => (g x : ℂ))‖ ≤ n / (8 * K₁) ∧
        ‖pairC p.h g R‖ + ‖pairC p.h g F‖ ≤
          2 * (Real.exp μ * τ + σ) * Real.sqrt (p.normOn Set.univ H) := by
    intro u hu huf g H
    have hH : p.NullOn T H := rec_null_mul hu cst
    have hg : p.NullOn T g := rec_null_mul hH cst
    have N0 := rec_norm_nonneg p Set.univ H
    refine ⟨hg, ?_, cen g fun x => ?_, ?_⟩
    · have a := rec_conj p hh.ne' δ1 hφ u
      have c : 8 * δ ^ 2 * ∑ x, H x ^ 2 ≤ 8 * b ^ 2 * p.normOn Set.univ H := by
        rw [rec_normOn_univ, δ2]
        have := rec_grad_nonneg H
        calc _ = 8 * b ^ 2 * (latMass p.h H / p.ρ ^ 2) := by rw [latMass]; ring
          _ ≤ _ := by gcongr; linarith
      refine (co H hH).trans (mul_le_mul_of_nonneg_left ?_ K0.le)
      linarith
    · simp only [g, abs_mul, abs_of_pos (Real.exp_pos _)]
      gcongr
      exact huf x
    · have e : pairC p.h g F = pairC p.h H F := by
        simp only [pairC]
        refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
        by_cases hx : x ∈ Z
        · simp only [g, H, φZ x hx, Real.exp_zero, one_mul]
        · rw [hF x hx, mul_zero, mul_zero]
      have a := dR g hg.1
      have c : Real.sqrt (p.normOn Set.univ g) ≤
          2 * Real.exp μ * Real.sqrt (p.normOn Set.univ H) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt N0]
        refine (rec_mult p δ1 δ3 φμ hφ H).trans (mul_le_mul_of_nonneg_right ?_ N0)
        nlinarith [sq_nonneg (Real.exp μ)]
      have d := mul_le_mul_of_nonneg_left c hτ
      have d' := dF H
      have s0 := mul_nonneg hσ (Real.sqrt_nonneg (p.normOn Set.univ H))
      rw [e]
      linarith
  obtain ⟨g1, a1, c1, r1⟩ := comp _ h1 fun x => Complex.abs_re_le_norm (f x)
  obtain ⟨g2, a2, c2, r2⟩ := comp _ h2 fun x => Complex.abs_im_le_norm (f x)
  have E1 := congrArg Complex.re (eq _ g1)
  have E2 := congrArg Complex.im (eq _ g2)
  set g₁ : Site N → ℝ := fun x => Real.exp (φ x) * (Real.exp (φ x) * (f x).re) with hg₁
  set g₂ : Site N → ℝ := fun x => Real.exp (φ x) * (Real.exp (φ x) * (f x).im) with hg₂
  have ht : (pairC p.h g₁ f).im = (pairC p.h g₂ f).re := by
    rw [rec_pairC, rec_pairC]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.add_re, Complex.mul_re, sub_zero]
    simp only [latPair, hg₁, hg₂]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  have w1 : ((ε : ℂ) * Complex.I * pairC p.h g₁ f).re = -(ε * (pairC p.h g₁ f).im) := by
    simp [Complex.mul_re]
  have w2 : ((ε : ℂ) * Complex.I * pairC p.h g₂ f).im = ε * (pairC p.h g₂ f).re := by
    simp [Complex.mul_im]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, w1, w2, ht,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at E1 E2
  have nn : n = p.normOn Set.univ (fun x => Real.exp (φ x) * (f x).re) +
      p.normOn Set.univ fun x => Real.exp (φ x) * (f x).im := by
    rw [hn, rec_nC_parts]
    simp only [hG, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  set n₁ := p.normOn Set.univ fun x => Real.exp (φ x) * (f x).re
  set n₂ := p.normOn Set.univ fun x => Real.exp (φ x) * (f x).im
  have n1 : 0 ≤ n₁ := rec_norm_nonneg p _ _
  have n2 : 0 ≤ n₂ := rec_norm_nonneg p _ _
  have s1 : Real.sqrt n₁ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have s2 : Real.sqrt n₂ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  set P := Real.exp μ * τ + σ with hP
  have P0 : 0 ≤ P := by positivity
  have r1' := r1.trans (mul_le_mul_of_nonneg_left s1 (by positivity))
  have r2' := r2.trans (mul_le_mul_of_nonneg_left s2 (by positivity))
  have t1 := abs_le.1 (Complex.abs_re_le_norm (z₀ * (pairC p.h p.o f * pairC p.h p.o
    fun x => (g₁ x : ℂ))))
  have t2 := abs_le.1 (Complex.abs_im_le_norm (z₀ * (pairC p.h p.o f * pairC p.h p.o
    fun x => (g₂ x : ℂ))))
  have t3 := Complex.re_le_norm (pairC p.h g₁ R)
  have t4 := Complex.re_le_norm (pairC p.h g₁ F)
  have t5 := (abs_le.1 (Complex.abs_im_le_norm (pairC p.h g₂ R))).2
  have t6 := (abs_le.1 (Complex.abs_im_le_norm (pairC p.h g₂ F))).2
  refine rec_close hK hb0 hb n0 P0 (X := p.formOf g₁ (fun x => (f x).re) +
    p.formOf g₂ fun x => (f x).im) ?_ ?_
  · rw [nn]
    linarith
  · linarith [t1.1, t2.1]

/-! ### The truncation to the patch -/

private lemma rec_pairC_add (h : ℝ) (e : Site N → ℝ) (f g : Site N → ℂ) :
    pairC h e (fun x => f x + g x) = pairC h e f + pairC h e g := by
  simp only [pairC, mul_add, Finset.sum_add_distrib]

private lemma rec_pairC_mul (h : ℝ) (e : Site N → ℝ) (c : ℂ) (f : Site N → ℂ) :
    pairC h e (fun x => c * f x) = c * pairC h e f := by
  simp only [pairC, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_pairC_sum (h : ℝ) (e : Site N → ℝ) (T : Finset κ) (a : κ → ℂ)
    (f : κ → Site N → ℂ) :
    pairC h e (fun x => ∑ l ∈ T, a l * f l x) = ∑ l ∈ T, a l * pairC h e (f l) := by
  simp only [pairC, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring

private lemma rec_pairC_symm (h : ℝ) (e g : Site N → ℝ) :
    (pairC h e fun x => (g x : ℂ)) = pairC h g fun x => (e x : ℂ) := by
  simp only [pairC]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => mul_comm _ _)

private lemma rec_pairC_real (h : ℝ) (e g : Site N → ℝ) :
    (pairC h e fun x => (g x : ℂ)) = (latPair h e g : ℝ) := by
  simp only [pairC, latPair]
  push_cast
  rfl

omit [Fintype κ] [DecidableEq κ] in
/-- The form at a complex function, by real and imaginary parts. -/
private lemma rec_formC (p : Patch N κ) (g : Site N → ℝ) (f : Site N → ℂ) :
    (p.formOf g (fun x => (f x).re) : ℂ) + (p.formOf g (fun x => (f x).im) : ℂ) * Complex.I =
      pairC p.h g fun x => lapC p.h f x + (p.V x : ℂ) * f x := by
  have e1 : ∀ x, (lapC p.h f x + (p.V x : ℂ) * f x).re =
      latLap p.h (fun x => (f x).re) x + p.V x * (f x).re := fun x => by
    rw [lapC, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, latLap]
    simp [Complex.mul_re]
  have e2 : ∀ x, (lapC p.h f x + (p.V x : ℂ) * f x).im =
      latLap p.h (fun x => (f x).im) x + p.V x * (f x).im := fun x => by
    rw [lapC, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.add_im, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul, latLap]
    simp [Complex.mul_im]
  rw [rec_pairC]
  simp only [e1, e2, Patch.formOf]

omit [Fintype κ] [DecidableEq κ] in
/-- The form at a function minus real lifts of zero form. -/
private lemma rec_form_lift (p : Patch N κ) (g : Site N → ℝ) (T : Finset κ) {W : κ → Site N → ℝ}
    (hW : ∀ l ∈ T, p.formOf g (W l) = 0) (a : κ → ℂ) (u : Site N → ℂ) :
    (pairC p.h g fun x => lapC p.h (fun y => u y - ∑ l ∈ T, a l * (W l y : ℂ)) x +
      (p.V x : ℂ) * (u x - ∑ l ∈ T, a l * (W l x : ℂ))) =
        pairC p.h g fun x => lapC p.h u x + (p.V x : ℂ) * u x := by
  have z : ∀ l ∈ T, (pairC p.h g fun x => lapC p.h (fun y => (W l y : ℂ)) x +
      (p.V x : ℂ) * (W l x : ℂ)) = 0 := fun l hl => by
    have e : p.formOf g (fun _ => 0) = 0 := by simp [Patch.formOf, latPair, latLap]
    have a := rec_formC p g fun x => (W l x : ℂ)
    simp only [Complex.ofReal_re, Complex.ofReal_im] at a
    rw [← a, hW l hl, e]
    simp
  have s : (fun x => lapC p.h u x + (p.V x : ℂ) * u x) = fun x =>
      (lapC p.h (fun y => u y - ∑ l ∈ T, a l * (W l y : ℂ)) x +
        (p.V x : ℂ) * (u x - ∑ l ∈ T, a l * (W l x : ℂ))) +
      ∑ l ∈ T, a l * (lapC p.h (fun y => (W l y : ℂ)) x + (p.V x : ℂ) * (W l x : ℂ)) := by
    funext x
    have q : ∑ l ∈ T, a l * (lapC p.h (fun y => (W l y : ℂ)) x + (p.V x : ℂ) * (W l x : ℂ)) =
        lapC p.h (fun y => ∑ l ∈ T, a l * (W l y : ℂ)) x +
          (p.V x : ℂ) * ∑ l ∈ T, a l * (W l x : ℂ) := by
      simp only [lapC, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [q]
    simp only [lapC]
    ring
  rw [s]
  refine ((rec_pairC_add p.h g _ _).trans ?_).symm
  rw [rec_pairC_sum p.h g T a fun l x =>
    lapC p.h (fun y => (W l y : ℂ)) x + (p.V x : ℂ) * (W l x : ℂ),
    Finset.sum_eq_zero fun l hl => by rw [z l hl, mul_zero], add_zero]

open Classical in
/-- The hopping commutator of the truncation to a set: its support and its second norm. -/
private lemma rec_trunc {h : ℝ} (hh : 0 < h) (S : Set (Site N)) (v : Site N → ℂ) :
    ∃ F : Site N → ℂ, (∀ x ∉ {x | ∃ y ∈ Sᶜ, sdist h x y ≤ h}, F x = 0) ∧
      massOn h Set.univ F ≤ 16 * (h ^ 4)⁻¹ * massOn h Set.univ v ∧
      ∀ x ∈ S, lapC h (fun y => if y ∈ S then v y else 0) x = lapC h v x + F x := by
  set u : Site N → ℂ := fun y => if y ∈ S then v y else 0 with hu
  set g : Site N → ℂ := fun y => if y ∈ S then 0 else v y with hg
  have ug : ∀ y, u y = v y - g y := fun y => by
    simp only [hu, hg]
    split_ifs <;> simp
  have g1 : ∀ y, ‖g y‖ ≤ ‖v y‖ := fun y => by
    simp only [hg]
    split_ifs <;> simp
  refine ⟨fun x => ((h : ℂ) ^ 2)⁻¹ *
    (g (x + (1, 0)) + g (x - (1, 0)) + g (x + (0, 1)) + g (x - (0, 1))), fun x hx => ?_, ?_,
    fun x hx => ?_⟩
  · have nb : ∀ y, sdist h x y ≤ h → g y = 0 := fun y hy => by
      by_contra h0
      refine hx ⟨y, fun hyS => h0 ?_, hy⟩
      simp only [hg, ite_eq_left hyS]
    have a1 := rec_step hh (Or.inl rfl) x
    have a2 := rec_step hh (Or.inr rfl) x
    simp only [nb _ a1.1, nb _ a1.2, nb _ a2.1, nb _ a2.2, add_zero, mul_zero]
  · have pt : ∀ x, ‖((h : ℂ) ^ 2)⁻¹ *
        (g (x + (1, 0)) + g (x - (1, 0)) + g (x + (0, 1)) + g (x - (0, 1)))‖ ^ 2 ≤
        (h ^ 4)⁻¹ * (4 * (‖v (x + (1, 0))‖ ^ 2 + ‖v (x - (1, 0))‖ ^ 2 + ‖v (x + (0, 1))‖ ^ 2 +
          ‖v (x - (0, 1))‖ ^ 2)) := fun x => by
      have e : ‖((h : ℂ) ^ 2)⁻¹‖ ^ 2 = (h ^ 4)⁻¹ := by
        rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      rw [norm_mul, mul_pow, e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set a := g (x + (1, 0))
      set b := g (x - (1, 0))
      set c := g (x + (0, 1))
      set d := g (x - (0, 1))
      have t : ‖a + b + c + d‖ ≤ ‖v (x + (1, 0))‖ + ‖v (x - (1, 0))‖ + ‖v (x + (0, 1))‖ +
          ‖v (x - (0, 1))‖ := by
        have t1 := norm_add_le (a + b + c) d
        have t2 := norm_add_le (a + b) c
        have t3 := norm_add_le a b
        linarith [g1 (x + (1, 0)), g1 (x - (1, 0)), g1 (x + (0, 1)), g1 (x - (0, 1))]
      refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
      generalize ‖v (x + (1, 0))‖ = a'
      generalize ‖v (x - (1, 0))‖ = b'
      generalize ‖v (x + (0, 1))‖ = c'
      generalize ‖v (x - (0, 1))‖ = d'
      nlinarith [sq_nonneg (a' - b'), sq_nonneg (a' - c'), sq_nonneg (a' - d'),
        sq_nonneg (b' - c'), sq_nonneg (b' - d'), sq_nonneg (c' - d')]
    have s := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => pt x
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at s
    rw [rec_shift (fun x => ‖v x‖ ^ 2), rec_shift (fun x => ‖v x‖ ^ 2),
      rec_shiftC (fun x => ‖v x‖ ^ 2), rec_shiftC (fun x => ‖v x‖ ^ 2)] at s
    rw [rec_massOn_univ, rec_massOn_univ]
    refine (mul_le_mul_of_nonneg_left s (sq_nonneg h)).trans_eq ?_
    ring
  · have gx : g x = 0 := by simp only [hg, ite_eq_left hx]
    simp only [lapC, ug, gx]
    ring

omit [Fintype κ] [DecidableEq κ] in
/-- The weight, cut at the value which it has at distance `s` from `Z`. -/
private lemma rec_cutoff {C c₀ : ℝ} (hC : 1 ≤ C) [Finite κ] {p : Patch N κ}
    (hp : IsPatch C (1 / 2) p) (hc : 0 < c₀) (hcC : c₀ * (1 + C ^ 2) * C ≤ 1) (Z : Set (Site N))
    (s : ℝ) : ∃ (φ : Site N → ℝ) (μ : ℝ), 0 ≤ μ ∧ c₀ * (s / p.ρ - C) ≤ μ ∧ (∀ x ∈ Z, φ x = 0) ∧
      (∀ x, φ x ≤ μ) ∧ (∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → φ x = m) ∧
      (∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
        φ (x + e) ≤ φ x + c₀ * (1 + C ^ 2) * (p.h / p.ρ) ∧
          φ x ≤ φ (x + e) + c₀ * (1 + C ^ 2) * (p.h / p.ρ)) ∧
      (∀ x y, p.o x ≠ 0 → p.o y ≠ 0 → φ x ≤ φ y + 1) ∧ ∀ x ∈ p.awayFrom Z s, μ ≤ φ x := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have b0 : 0 ≤ c₀ * (1 + C ^ 2) * (p.h / p.ρ) := by positivity
  set μ := max 0 (c₀ * (s / p.ρ - C)) with hμ
  rcases Z.eq_empty_or_nonempty with hZ | hZ
  · refine ⟨fun _ => μ, μ, le_max_left _ _, le_max_right _ _, fun x hx => ?_, fun _ => le_rfl,
      fun _ => ⟨μ, fun _ _ => rfl⟩, fun _ _ _ => ⟨?_, ?_⟩, fun _ _ _ _ => ?_, fun _ _ => le_rfl⟩
    · rw [hZ] at hx
      exact absurd hx (Set.notMem_empty x)
    all_goals linarith
  obtain ⟨ψ, ψ0, ψZ, ψe, ψl, ψs⟩ := rec_weight hC hp hZ
  have lip : ∀ x y, min (c₀ * ψ x) μ ≤ min (c₀ * ψ y) μ +
      c₀ * (1 + C ^ 2) / p.ρ * sdist p.h x y := fun x y => by
    have a := mul_le_mul_of_nonneg_left (ψl x y) hc.le
    have d : 0 ≤ c₀ * (1 + C ^ 2) / p.ρ * sdist p.h x y :=
      mul_nonneg (by positivity) (rec_dist_nonneg hh _ _)
    have e : c₀ * ((1 + C ^ 2) / p.ρ * sdist p.h x y) =
        c₀ * (1 + C ^ 2) / p.ρ * sdist p.h x y := by ring
    rw [mul_add, e] at a
    simp only [min_def]
    split_ifs <;> linarith
  refine ⟨fun x => min (c₀ * ψ x) μ, μ, le_max_left _ _, le_max_right _ _, fun x hx => ?_,
    fun x => min_le_right _ _, fun l => ?_, fun e he x => ?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · simp only [ψZ x hx, mul_zero]
    exact min_eq_left (le_max_left _ _)
  · obtain ⟨m, hm⟩ := ψe l
    exact ⟨min (c₀ * m) μ, fun x hx => by simp only [hm x hx]⟩
  · have st := (rec_step hh he x).1
    have a := lip (x + e) x
    have b := lip x (x + e)
    rw [rec_comm] at a
    have d : c₀ * (1 + C ^ 2) / p.ρ * sdist p.h x (x + e) ≤ c₀ * (1 + C ^ 2) / p.ρ * p.h := by
      gcongr
    have e1 : c₀ * (1 + C ^ 2) * (p.h / p.ρ) = c₀ * (1 + C ^ 2) / p.ρ * p.h := by ring
    rw [e1]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨l, hl⟩ := hp.read_o
    obtain ⟨Q', hs, -, hz⟩ := hl.supp
    have mem : ∀ x, p.o x ≠ 0 → x ∈ p.cell l := fun x hx => by
      by_contra h0
      exact hx (hz x fun h' => h0 (hs h'))
    have a := rec_diam hh (hp.box l) (mem x hx) (mem y hy)
    have b : c₀ * (1 + C ^ 2) / p.ρ * sdist p.h x y ≤ c₀ * (1 + C ^ 2) / p.ρ * (C * p.ρ) := by
      gcongr
    have e1 : c₀ * (1 + C ^ 2) / p.ρ * (C * p.ρ) = c₀ * (1 + C ^ 2) * C := by field_simp
    linarith [lip x y]
  · refine le_min ?_ le_rfl
    refine max_le (mul_nonneg hc.le (ψ0 x)) (mul_le_mul_of_nonneg_left (ψs s x hx) hc.le)

private lemma rec_pairC_congr {h : ℝ} {e : Site N → ℝ} {f g : Site N → ℂ}
    (H : ∀ x, e x ≠ 0 → f x = g x) : pairC h e f = pairC h e g := by
  simp only [pairC]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : e x = 0
  · rw [hx, Complex.ofReal_zero, zero_mul, zero_mul]
  · rw [H x hx]

omit [Fintype κ] [DecidableEq κ] in
/-- The reading at the centre in the norm `‖·‖_ρ`. -/
private lemma rec_centre {C : ℝ} (hC : 1 ≤ C) {p : Patch N κ} (hp : IsPatch C (1 / 2) p)
    (f : Site N → ℂ) :
    ‖pairC p.h p.o f‖ ≤ C * Real.sqrt (reconstruct_norm p Set.univ f) := by
  have hρ : 0 < p.ρ := hp.mesh_pos.trans_le hp.mesh_le
  have hC0 : 0 < C := by linarith
  obtain ⟨l, hl⟩ := hp.read_o
  have n0 := rec_nC_nonneg p Set.univ f
  refine (rec_pairC_norm _ _ _).trans ((le_abs_self _).trans
    (abs_le_of_sq_le_sq ?_ (by positivity)))
  refine (rec_pair_sq p.h p.o f).trans ?_
  rw [mul_pow, Real.sq_sqrt n0]
  calc _ ≤ (C / p.ρ) ^ 2 * (p.ρ ^ 2 * reconstruct_norm p Set.univ f) :=
        mul_le_mul hl.mass (rec_mass_le p hρ f) (rec_massOn_nonneg _ _) (sq_nonneg _)
    _ = _ := by field_simp

omit [Fintype κ] [DecidableEq κ] in
/-- A function supported in the cells of `T` does not see the central reading, or the central cell
is one of them. -/
private lemma rec_centre_supp {C : ℝ} {p : Patch N κ} (hp : IsPatch C (1 / 2) p) (T : Finset κ)
    {g : Site N → ℝ} (hg : SuppIn (p.regionOf T) g) :
    (pairC p.h p.o fun x => (g x : ℂ)) = 0 ∨ ∀ x, p.o x ≠ 0 → x ∈ p.regionOf T := by
  obtain ⟨l, hl⟩ := hp.read_o
  obtain ⟨Q', hs, -, hz⟩ := hl.supp
  have mem : ∀ x, p.o x ≠ 0 → x ∈ p.cell l := fun x hx => by
    by_contra h0
    exact hx (hz x fun h' => h0 (hs h'))
  by_cases hlT : l ∈ T
  · exact Or.inr fun x hx => ⟨l, hlT, mem x hx⟩
  · refine Or.inl ?_
    rw [pairC, Finset.sum_eq_zero, mul_zero]
    intro x _
    by_cases hx : p.o x = 0
    · rw [hx, Complex.ofReal_zero, zero_mul]
    · have : g x = 0 := hg x fun ⟨m, hm, hxm⟩ =>
        Finset.disjoint_left.1 (hp.disj m l fun e => hlT (e ▸ hm)) hxm (mem x hx)
      rw [this, Complex.ofReal_zero, mul_zero]

open Classical in
omit [Fintype κ] [DecidableEq κ] in
/-- The equation on `𝒳` of a solution on the patch, truncated and without its lifts. -/
private lemma rec_equation {C ε : ℝ} {p : Patch N κ} (hp : IsPatch C (1 / 2) p) {T : Finset κ}
    {z₀ : ℂ} {v φ F : Site N → ℂ} (hv : p.SolvesCells T ε z₀ v φ)
    (hF : ∀ x ∈ p.regionOf T, lapC p.h (fun y => if y ∈ p.regionOf T then v y else 0) x =
      lapC p.h v x + F x)
    (w : Site N → ℂ) {g : Site N → ℝ} (hg : p.NullOn T g) :
    (pairC p.h g fun x => lapC p.h (fun y => if y ∈ p.regionOf T then v y else 0) x +
      (p.V x : ℂ) * if x ∈ p.regionOf T then v x else 0) =
      (ε : ℂ) * Complex.I * pairC p.h g (fun x => (if x ∈ p.regionOf T then v x else 0) - w x) -
        z₀ * (pairC p.h p.o (fun x => (if x ∈ p.regionOf T then v x else 0) - w x) *
          pairC p.h p.o fun x => (g x : ℂ)) +
        pairC p.h g (fun x => (ε : ℂ) * Complex.I * w x +
          (φ x + -(z₀ * pairC p.h p.o w) * (p.o x : ℂ))) + pairC p.h g F := by
  obtain ⟨a, ha⟩ := hv
  set u : Site N → ℂ := fun x => if x ∈ p.regionOf T then v x else 0 with hu
  have sub : ∀ e : Site N → ℝ, pairC p.h e (fun x => u x - w x) =
      pairC p.h e u - pairC p.h e w := fun e => by
    simp only [pairC, mul_sub, Finset.sum_sub_distrib]
  have e1 : (pairC p.h g fun x => lapC p.h u x + (p.V x : ℂ) * u x) =
      pairC p.h g fun x => ((ε : ℂ) * Complex.I * u x + -(z₀ * pairC p.h p.o v) * (p.o x : ℂ)) +
        ((∑ l ∈ T, a l * (p.e l x : ℂ)) + (φ x + F x)) := by
    refine rec_pairC_congr fun x hx0 => ?_
    have hx : x ∈ p.regionOf T := by
      by_contra h0
      exact hx0 (hg.1 x h0)
    have b := ha x hx
    have ux : u x = v x := by simp only [hu, ite_eq_left hx]
    rw [hF x hx, ux]
    linear_combination b
  have e2 : (pairC p.h g fun x => ∑ l ∈ T, a l * (p.e l x : ℂ)) = 0 := by
    rw [rec_pairC_sum p.h g T a fun l x => (p.e l x : ℂ)]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [← rec_pairC_symm, rec_pairC_real, hg.2 l hl, Complex.ofReal_zero, mul_zero]
  have e3 : pairC p.h p.o v * (pairC p.h p.o fun x => (g x : ℂ)) =
      pairC p.h p.o u * pairC p.h p.o fun x => (g x : ℂ) := by
    rcases rec_centre_supp hp T hg.1 with h0 | h0
    · rw [h0, mul_zero, mul_zero]
    · refine congrArg (· * _) (rec_pairC_congr fun x hx => ?_)
      simp only [hu, ite_eq_left (h0 x hx)]
  rw [e1, rec_pairC_add p.h g (fun x => (ε : ℂ) * Complex.I * u x +
      -(z₀ * pairC p.h p.o v) * (p.o x : ℂ)),
    rec_pairC_add p.h g (fun x => ∑ l ∈ T, a l * (p.e l x : ℂ)), e2,
    rec_pairC_add p.h g (fun x => (ε : ℂ) * Complex.I * u x), rec_pairC_add p.h g φ,
    rec_pairC_add p.h g (fun x => (ε : ℂ) * Complex.I * w x), rec_pairC_add p.h g φ,
    rec_pairC_mul, rec_pairC_mul, rec_pairC_mul, rec_pairC_mul, sub, sub,
    rec_pairC_symm p.h g p.o]
  linear_combination (-z₀) * e3

/-- The constants of the remainder. -/
private lemma rec_combine {C K₁ K₂ Q ε t X E M H Z r a b : ℝ} (hK : 1 ≤ K₁) (hC : 1 ≤ C)
    (hK₂ : 0 ≤ K₂) (Q0 : 0 ≤ Q) (hX : 0 < X)
    (eμ : (X ^ 2)⁻¹ ≤ Real.exp 2 * E) (E0 : 0 < E) (M0 : 0 ≤ M) (r2 : r ^ 2 = K₂ * Q)
    (ha : a ≤ (X ^ 2)⁻¹ * (2 * (64 * K₁ ^ 2 *
      (X * ((ε + Z * C ^ 2) * r + t) + 4 * H * Real.sqrt M) ^ 2)))
    (hb : b ≤ 9 * H ^ 2 * E * M) :
    2 * a + 2 * b ≤ (512 * K₁ ^ 2 * (4 * C ^ 4 * K₂ + 2 + 16 * Real.exp 2) + 18) *
      ((ε ^ 2 + Z ^ 2) * Q + t ^ 2 + H ^ 2 * E * M) := by
  have m2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt M0
  have C4 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  have s1 : (X * ((ε + Z * C ^ 2) * r + t) + 4 * H * Real.sqrt M) ^ 2 ≤
      2 * X ^ 2 * (4 * C ^ 4 * (ε ^ 2 + Z ^ 2) * (K₂ * Q) + 2 * t ^ 2) + 32 * H ^ 2 * M := by
    have a1 : (X * ((ε + Z * C ^ 2) * r + t) + 4 * H * Real.sqrt M) ^ 2 ≤
        2 * (X * ((ε + Z * C ^ 2) * r + t)) ^ 2 + 2 * (4 * H * Real.sqrt M) ^ 2 := by
      nlinarith [sq_nonneg (X * ((ε + Z * C ^ 2) * r + t) - 4 * H * Real.sqrt M)]
    have a2 : ((ε + Z * C ^ 2) * r + t) ^ 2 ≤ 2 * ((ε + Z * C ^ 2) ^ 2 * r ^ 2) + 2 * t ^ 2 := by
      nlinarith [sq_nonneg ((ε + Z * C ^ 2) * r - t)]
    have a3 : (ε + Z * C ^ 2) ^ 2 ≤ 2 * C ^ 4 * (ε ^ 2 + Z ^ 2) := by
      have : ε ^ 2 ≤ C ^ 4 * ε ^ 2 := le_mul_of_one_le_left (sq_nonneg _) C4
      nlinarith [sq_nonneg (ε - Z * C ^ 2)]
    have a4 := mul_le_mul_of_nonneg_right a3 (sq_nonneg r)
    calc _ ≤ _ := a1
      _ = 2 * X ^ 2 * ((ε + Z * C ^ 2) * r + t) ^ 2 + 32 * H ^ 2 * Real.sqrt M ^ 2 := by ring
      _ ≤ 2 * X ^ 2 * (4 * C ^ 4 * (ε ^ 2 + Z ^ 2) * (K₂ * Q) + 2 * t ^ 2) +
          32 * H ^ 2 * Real.sqrt M ^ 2 := by
          rw [← r2]
          gcongr
          linarith
      _ = _ := by rw [m2]
  have s2 : a ≤ 256 * K₁ ^ 2 * (4 * C ^ 4 * (ε ^ 2 + Z ^ 2) * (K₂ * Q) + 2 * t ^ 2) +
      4096 * K₁ ^ 2 * (Real.exp 2 * E) * (H ^ 2 * M) := by
    calc a ≤ _ := ha
      _ ≤ (X ^ 2)⁻¹ * (2 * (64 * K₁ ^ 2 * (2 * X ^ 2 * (4 * C ^ 4 * (ε ^ 2 + Z ^ 2) * (K₂ * Q) +
          2 * t ^ 2) + 32 * H ^ 2 * M))) := by gcongr
      _ = 256 * K₁ ^ 2 * (4 * C ^ 4 * (ε ^ 2 + Z ^ 2) * (K₂ * Q) + 2 * t ^ 2) +
          4096 * K₁ ^ 2 * (X ^ 2)⁻¹ * (H ^ 2 * M) := by field_simp; ring
      _ ≤ _ := by gcongr
  have p1 : 0 ≤ (ε ^ 2 + Z ^ 2) * Q := by positivity
  have p2 : 0 ≤ t ^ 2 := sq_nonneg t
  have p3 : 0 ≤ H ^ 2 * E * M := by positivity
  have k0 : 0 ≤ K₁ ^ 2 := sq_nonneg _
  have k1 : 0 ≤ K₁ ^ 2 * (C ^ 4 * K₂) := by positivity
  have k2 : 0 ≤ K₁ ^ 2 * Real.exp 2 := by positivity
  set A := (ε ^ 2 + Z ^ 2) * Q
  set D := H ^ 2 * E * M
  have s3 : a ≤ 256 * K₁ ^ 2 * (4 * C ^ 4 * K₂ * A + 2 * t ^ 2) +
      4096 * K₁ ^ 2 * Real.exp 2 * D := s2.trans_eq (by ring)
  have s4 : b ≤ 9 * D := hb.trans_eq (by ring)
  nlinarith [mul_nonneg k0 p1, mul_nonneg k0 p2, mul_nonneg k0 p3, mul_nonneg k1 p2,
    mul_nonneg k1 p3, mul_nonneg k2 p1, mul_nonneg k2 p2, p1, p2, p3]

omit [Fintype κ] [DecidableEq κ] in
/-- The norm on a set where the weight is at least `μ`, for a complex function. -/
private lemma rec_farC (p : Patch N κ) {φ : Site N → ℝ} {δ μ : ℝ} (hδ : δ ≤ 1)
    (hs : 16 * δ ^ 2 ≤ p.h ^ 2 / p.ρ ^ 2)
    (hφ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      φ (x + e) ≤ φ x + δ ∧ φ x ≤ φ (x + e) + δ) {S : Set (Site N)} (hS : ∀ x ∈ S, μ ≤ φ x)
    (f : Site N → ℂ) :
    reconstruct_norm p S f ≤ (Real.exp μ ^ 2)⁻¹ *
      (2 * reconstruct_norm p Set.univ fun x => (Real.exp (φ x) : ℂ) * f x) := by
  have a := rec_far p hδ hs hφ hS fun x => (f x).re
  have b := rec_far p hδ hs hφ hS fun x => (f x).im
  rw [rec_nC_parts, rec_nC_parts]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linarith

omit [Fintype κ] in
open Classical in
/-- The remainder after the lifts are subtracted: a source which decays from the outside of the
patch, and the terms with the height, the central reading and the forcing `φ`. -/
private lemma rec_remainder [Finite κ] {C K₁ K₂ c₀ ε t s : ℝ} {p : Patch N κ} (hC : 1 ≤ C)
    (hp : IsPatch C (1 / 2) p) {T : Finset κ} (hK : 1 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (co : ∀ g, p.NullOn T g → p.normOn Set.univ g ≤ K₁ * p.formOf g g) (hc : 0 < c₀)
    (hb : 8 * (c₀ * (1 + C ^ 2)) * K₁ ≤ 1) (hcC : c₀ * (1 + C ^ 2) * C ≤ 1)
    {W : κ → Site N → ℝ} (W0 : ∀ l ∈ T, SuppIn (p.regionOf T) (W l))
    (W1 : ∀ l ∈ T, ∀ m ∈ T, latPair p.h (p.e m) (W l) = if m = l then 1 else 0)
    (W2 : ∀ l ∈ T, ∀ g, p.NullOn T g → p.formOf g (W l) = 0)
    (W3 : ∀ a : κ → ℂ, reconstruct_norm p Set.univ (fun x => ∑ l ∈ T, a l * (W l x : ℂ)) ≤
      K₂ * ∑ l ∈ T, ‖a l‖ ^ 2)
    {z₀ : ℂ} (hz : 8 * K₁ * C ^ 2 * Real.exp 1 * ‖z₀‖ ≤ 1) {v φ : Site N → ℂ} (hε : 0 ≤ ε)
    (hv : p.SolvesCells T ε z₀ v φ) (ht : 0 ≤ t)
    (dφ : ∀ g, SuppIn (p.regionOf T) g → ‖pairC p.h g φ‖ ≤ t * Real.sqrt (latH1 p.h g))
    (hs : 0 ≤ s) :
    reconstruct_norm p (p.awayFrom (p.regionOf T)ᶜ s)
        (fun x => v x - ∑ l ∈ T, pairC p.h (p.e l) v * (W l x : ℂ)) ≤
      (512 * K₁ ^ 2 * (4 * C ^ 4 * K₂ + 2 + 16 * Real.exp 2) + 18) *
        ((ε ^ 2 + ‖z₀‖ ^ 2) * (∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2) + t ^ 2 +
          (p.h ^ 4)⁻¹ * Real.exp (-(2 * c₀ * s / p.ρ)) * massOn p.h Set.univ v) := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have hC0 : 0 < C := by linarith
  have h1 : p.h ≤ 1 := hp.mesh_le.trans hp.scale_le
  set Q := ∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2 with hQ
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set E := Real.exp (-(2 * c₀ * s / p.ρ)) with hE
  have E0 : 0 < E := Real.exp_pos _
  set M := massOn p.h Set.univ v with hM
  have M0 : 0 ≤ M := rec_massOn_nonneg _ _
  set w : Site N → ℂ := fun x => ∑ l ∈ T, pairC p.h (p.e l) v * (W l x : ℂ) with hw
  have nw : reconstruct_norm p Set.univ w ≤ K₂ * Q := W3 _
  have nw' : Real.sqrt (reconstruct_norm p Set.univ w) ≤ Real.sqrt (K₂ * Q) := Real.sqrt_le_sqrt nw
  set u : Site N → ℂ := fun x => if x ∈ p.regionOf T then v x else 0 with hu
  set f : Site N → ℂ := fun x => u x - w x with hf
  obtain ⟨F, F1, F2, F3⟩ := rec_trunc hh (p.regionOf T) v
  -- the remainder has zero readings
  have f0 : ∀ x ∉ p.regionOf T, f x = 0 := fun x hx => by
    have a : w x = 0 := Finset.sum_eq_zero fun l hl => by
      rw [W0 l hl x hx, Complex.ofReal_zero, mul_zero]
    simp only [hf, hu, a, ite_eq_right hx, sub_zero]
  have fr : ∀ m ∈ T, pairC p.h (p.e m) f = 0 := fun m hm => by
    have a : pairC p.h (p.e m) u = pairC p.h (p.e m) v := rec_pairC_congr fun x hx => by
      simp only [hu, ite_eq_left (show x ∈ p.regionOf T from ⟨m, hm, (rec_supp hp m).2 x hx⟩)]
    have b : pairC p.h (p.e m) w = pairC p.h (p.e m) v := by
      rw [hw, rec_pairC_sum p.h (p.e m) T (fun l => pairC p.h (p.e l) v) fun l x => (W l x : ℂ)]
      have : ∀ l ∈ T, pairC p.h (p.e l) v * pairC p.h (p.e m) (fun x => (W l x : ℂ)) =
          if m = l then pairC p.h (p.e l) v else 0 := fun l hl => by
        rw [rec_pairC_real, W1 l hl m hm]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, ite_eq_left hm]
    have c : pairC p.h (p.e m) f = pairC p.h (p.e m) u - pairC p.h (p.e m) w := by
      simp only [hf, pairC, mul_sub, Finset.sum_sub_distrib]
    rw [c, a, b, sub_self]
  have n1 : p.NullOn T fun x => (f x).re := ⟨fun x hx => by simp only [f0 x hx, Complex.zero_re],
    fun m hm => by
      have := congrArg Complex.re (rec_pairC p.h (p.e m) f)
      rw [fr m hm] at this
      simpa using this.symm⟩
  have n2 : p.NullOn T fun x => (f x).im := ⟨fun x hx => by simp only [f0 x hx, Complex.zero_im],
    fun m hm => by
      have := congrArg Complex.im (rec_pairC p.h (p.e m) f)
      rw [fr m hm] at this
      simpa using this.symm⟩
  -- the forcings
  set R : Site N → ℂ := fun x => (ε : ℂ) * Complex.I * w x +
    (φ x + -(z₀ * pairC p.h p.o w) * (p.o x : ℂ)) with hR
  set r := Real.sqrt (K₂ * Q) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r ^ 2 = K₂ * Q := Real.sq_sqrt (mul_nonneg hK₂ Q0)
  have dR : ∀ g, SuppIn (p.regionOf T) g → ‖pairC p.h g R‖ ≤
      ((ε + ‖z₀‖ * C ^ 2) * r + t) * Real.sqrt (p.normOn Set.univ g) := fun g hg => by
    set y := Real.sqrt (p.normOn Set.univ g) with hy
    have y0 : 0 ≤ y := Real.sqrt_nonneg _
    have a1 : ‖pairC p.h g w‖ ≤ r * y := by
      refine (rec_dual p hρ g w).trans (mul_le_mul_of_nonneg_right ?_ y0)
      have b : Real.sqrt (massOn p.h Set.univ w) ≤ r := by
        refine le_trans (Real.sqrt_le_sqrt ((rec_mass_le p hρ w).trans ?_)) nw'
        have : p.ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hp.scale_le
        exact mul_le_of_le_one_left (rec_nC_nonneg p _ _) this
      calc p.ρ * Real.sqrt (massOn p.h Set.univ w) ≤ 1 * r :=
            mul_le_mul hp.scale_le b (Real.sqrt_nonneg _) zero_le_one
        _ = r := one_mul r
    have a2 : ‖pairC p.h g φ‖ ≤ t * y := by
      refine (dφ g hg).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) ht)
      have m0 := rec_mass_nonneg p.h g
      have : latMass p.h g ≤ latMass p.h g / p.ρ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_of_le_one_right m0 (pow_le_one₀ hρ.le hp.scale_le)
      rw [rec_normOn_univ, latH1]
      linarith
    have a3 : ‖pairC p.h p.o w‖ ≤ C * r :=
      (rec_centre hC hp w).trans (mul_le_mul_of_nonneg_left nw' hC0.le)
    have a4 : ‖pairC p.h g fun x => (p.o x : ℂ)‖ ≤ C * y := by
      rw [← rec_pairC_symm]
      have := rec_centre hC hp fun x => (g x : ℂ)
      rwa [rec_nC_real] at this
    have e : pairC p.h g R = (ε : ℂ) * Complex.I * pairC p.h g w + (pairC p.h g φ +
        -(z₀ * pairC p.h p.o w) * pairC p.h g fun x => (p.o x : ℂ)) := by
      rw [hR, rec_pairC_add p.h g (fun x => (ε : ℂ) * Complex.I * w x), rec_pairC_add p.h g φ,
        rec_pairC_mul, rec_pairC_mul]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have b1 : ‖(ε : ℂ) * Complex.I * pairC p.h g w‖ ≤ ε * (r * y) := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left a1 hε
    have b2 : ‖-(z₀ * pairC p.h p.o w) * pairC p.h g fun x => (p.o x : ℂ)‖ ≤
        ‖z₀‖ * (C * r) * (C * y) := by
      rw [norm_mul, norm_neg, norm_mul]
      gcongr
    have b3 := norm_add_le (pairC p.h g φ)
      (-(z₀ * pairC p.h p.o w) * pairC p.h g fun x => (p.o x : ℂ))
    calc _ ≤ ε * (r * y) + (t * y + ‖z₀‖ * (C * r) * (C * y)) := by linarith
      _ = _ := by ring
  have dF : ∀ g, ‖pairC p.h g F‖ ≤
      4 * (p.h ^ 2)⁻¹ * Real.sqrt M * Real.sqrt (p.normOn Set.univ g) := fun g => by
    refine (rec_dual p hρ g F).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have b : Real.sqrt (massOn p.h Set.univ F) ≤ 4 * (p.h ^ 2)⁻¹ * Real.sqrt M := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt M0]
      refine F2.trans_eq ?_
      ring
    calc _ ≤ 1 * (4 * (p.h ^ 2)⁻¹ * Real.sqrt M) :=
          mul_le_mul hp.scale_le b (Real.sqrt_nonneg _) zero_le_one
      _ = _ := one_mul _
  -- the weight
  obtain ⟨ψ, μ, μ0, μs, ψZ, ψμ, ψe, ψb, ψo, ψs⟩ :=
    rec_cutoff hC hp hc hcC {x | ∃ y ∈ (p.regionOf T)ᶜ, sdist p.h x y ≤ p.h} (s - p.h)
  have main := rec_weighted (ε := ε) (τ := (ε + ‖z₀‖ * C ^ 2) * r + t)
    (σ := 4 * (p.h ^ 2)⁻¹ * Real.sqrt M) hp hK co ψμ ψe (by positivity) hb ψb ψo ψZ n1 n2 hz
    (R := R) (F := F) (by positivity) (by positivity) F1 dR dF fun g hg => by
      rw [rec_formC, rec_form_lift p g T (fun l hl => W2 l hl g hg)]
      exact rec_equation hp hv F3 w hg
  have q1 : p.h / p.ρ ≤ 1 := (div_le_one hρ).2 hp.mesh_le
  have b1 : 8 * (c₀ * (1 + C ^ 2)) ≤ 1 := by
    have : 0 ≤ 8 * (c₀ * (1 + C ^ 2)) := by positivity
    nlinarith
  have far := rec_farC p (δ := c₀ * (1 + C ^ 2) * (p.h / p.ρ)) (by
      have : 0 ≤ p.h / p.ρ := by positivity
      nlinarith) (by
      have b2 : 16 * (c₀ * (1 + C ^ 2)) ^ 2 ≤ 1 := by
        have : 0 ≤ c₀ * (1 + C ^ 2) := by positivity
        nlinarith
      calc _ = 16 * (c₀ * (1 + C ^ 2)) ^ 2 * (p.h ^ 2 / p.ρ ^ 2) := by ring
        _ ≤ 1 * (p.h ^ 2 / p.ρ ^ 2) := by gcongr
        _ = _ := one_mul _) ψb (S := p.awayFrom (p.regionOf T)ᶜ s) (μ := μ) (fun x hx => by
      refine ψs x fun z hz => ?_
      obtain ⟨y, hy, hzy⟩ := hz
      have a := hx y hy
      have b := rec_tri hh x z y
      linarith) f
  have eμ : (Real.exp μ ^ 2)⁻¹ ≤ Real.exp 2 * E := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg, hE, ← Real.exp_add, Real.exp_le_exp]
    have a : c₀ * ((s - p.h) / p.ρ - C) = c₀ * s / p.ρ - c₀ * (p.h / p.ρ) - c₀ * C := by ring
    have b : c₀ * (p.h / p.ρ) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left q1 hc.le
    have d : c₀ * 1 + c₀ * C ≤ 1 := by
      have : c₀ * (1 + C) ≤ c₀ * ((1 + C ^ 2) * C) := by
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        nlinarith [mul_nonneg (sub_nonneg.2 hC) hC0.le, pow_pos hC0 3,
          mul_nonneg (sub_nonneg.2 hC) (sq_nonneg C)]
      linarith
    have e : 2 * c₀ * s / p.ρ = 2 * (c₀ * s / p.ρ) := by ring
    rw [e]
    push_cast
    linarith
  -- the part outside the patch
  have out : reconstruct_norm p (p.awayFrom (p.regionOf T)ᶜ s) (fun x => v x - u x) ≤
      9 * (p.h ^ 4)⁻¹ * E * M := by
    rcases hs.eq_or_lt with h0 | h0
    · have e : E = 1 := by rw [hE, ← h0, mul_zero, zero_div, neg_zero, Real.exp_zero]
      have m : massOn p.h Set.univ (fun x => v x - u x) ≤ M := by
        rw [hM, rec_massOn_univ, rec_massOn_univ]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
        simp only [hu]
        split_ifs
        · rw [sub_self, norm_zero, sq, mul_zero]
          positivity
        · rw [sub_zero]
      have i : (p.h ^ 2)⁻¹ ≤ (p.h ^ 4)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_of_le_one hh.le h1 (by norm_num))
      rw [e, mul_one]
      refine (rec_nC_mono p (Set.subset_univ _) _).trans ((rec_nC_crude p hh hp.mesh_le _).trans ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left i (by norm_num)) m (rec_massOn_nonneg _ _)
        (by positivity)
    · have z : ∀ x ∈ p.awayFrom (p.regionOf T)ᶜ s, v x - u x = 0 := fun x hx => by
        have : x ∈ p.regionOf T := by
          by_contra hn
          have := hx x hn
          rw [rec_self] at this
          linarith
        simp only [hu, ite_eq_left this, sub_self]
      have : reconstruct_norm p (p.awayFrom (p.regionOf T)ᶜ s) (fun x => v x - u x) = 0 := by
        have k : ∀ x, x ∈ p.awayFrom (p.regionOf T)ᶜ s → ‖v x - u x‖ ^ 2 = 0 := fun x hx => by
          rw [z x hx, norm_zero, sq, mul_zero]
        rw [reconstruct_norm, bondOn, massOn, Finset.sum_eq_zero, Finset.sum_eq_zero, mul_zero,
          zero_div, add_zero]
        · intro x _
          split_ifs with hx
          · exact k x hx
          · rfl
        · intro x _
          have key : ∀ e : Site N, (if x ∈ p.awayFrom (p.regionOf T)ᶜ s ∧
              x + e ∈ p.awayFrom (p.regionOf T)ᶜ s then
              ‖v (x + e) - u (x + e) - (v x - u x)‖ ^ 2 else 0) = 0 := fun e => by
            split_ifs with hx
            · rw [z x hx.1, z _ hx.2, sub_zero, norm_zero, sq, mul_zero]
            · rfl
          rw [key, key, add_zero]
      rw [this]
      positivity
  have split : (fun x => v x - w x) = fun x => f x + (v x - u x) := by
    funext x
    simp only [hf]
    ring
  rw [split]
  refine (rec_nC_add p _ _ _).trans ?_
  have fin1 := far.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left main two_pos.le)
    (by positivity))
  have i4 : (p.h ^ 4)⁻¹ = ((p.h ^ 2)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  rw [i4] at out ⊢
  exact rec_combine hK hC hK₂ Q0 (Real.exp_pos μ) eμ E0 M0 r2 fin1 out

/-! ### The expansion with its constants -/

omit [Fintype κ] [DecidableEq κ] in
/-- The readings against the second norm. -/
private lemma rec_readings {C : ℝ} {p : Patch N κ} (hp : IsPatch C (1 / 2) p) (T : Finset κ)
    (v : Site N → ℂ) : ∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2 ≤
      C ^ 2 * (p.ρ ^ 2)⁻¹ * massOn p.h Set.univ v := by
  classical
  have hρ : 0 < p.ρ := hp.mesh_pos.trans_le hp.mesh_le
  have one : ∀ l, ‖pairC p.h (p.e l) v‖ ^ 2 ≤
      (C / p.ρ) ^ 2 * (p.h ^ 2 * ∑ x ∈ p.cell l, ‖v x‖ ^ 2) := fun l => by
    have e : pairC p.h (p.e l) v = pairC p.h (p.e l) fun x => if x ∈ p.cell l then v x else 0 :=
      rec_pairC_congr fun x hx => by rw [ite_eq_left ((rec_supp hp l).2 x hx)]
    have m : massOn p.h Set.univ (fun x => if x ∈ p.cell l then v x else 0) =
        p.h ^ 2 * ∑ x ∈ p.cell l, ‖v x‖ ^ 2 := by
      rw [rec_massOn_univ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ p.cell l),
        Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ p.cell l)) fun x hx => by
          rw [ite_eq_right (Finset.mem_filter.1 hx).2, norm_zero, sq, mul_zero], add_zero,
        Finset.filter_univ_mem]
      exact congrArg _ (Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx])
    rw [← m, e]
    refine (pow_le_pow_left₀ (norm_nonneg _) (rec_pairC_norm _ _ _) 2).trans
      ((rec_pair_sq _ _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (hp.read l).mass (rec_massOn_nonneg _ _)
  refine (Finset.sum_le_sum fun l _ => one l).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_biUnion fun m _ m' _ hm => hp.disj m m' hm, rec_massOn_univ, div_pow,
    div_eq_mul_inv]
  gcongr
  exact Finset.subset_univ _

/-- The lifts and the remainder, with constants which depend on `C` and `C_g` only. -/
private lemma rec_core : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ c K : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < c ∧
    0 < K ∧ ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ : ℝ)
    (T : Finset κ), IsPatch C (1 / 2) p → 1 ≤ m₀ → GuardOK Cg m₀ p.h (p.regionOf T) p.V →
    m₀ * p.ρ ≤ c₁ → ∃ W : κ → Site N → ℝ,
      (∀ l ∈ T, ∀ s : ℝ, 0 ≤ s → p.normOn (p.awayFrom (p.cell l) s) (W l) ≤
        K * Real.exp (-(c * s / p.ρ))) ∧
      (∀ a : κ → ℂ, reconstruct_norm p Set.univ (fun x => ∑ l ∈ T, a l * (W l x : ℂ)) ≤
        K * ∑ l ∈ T, ‖a l‖ ^ 2) ∧
      ∀ (ε t : ℝ) (z₀ : ℂ) (v φ : Site N → ℂ), 0 ≤ ε → ‖z₀‖ ≤ c₁ →
        p.SolvesCells T ε z₀ v φ → 0 ≤ t → (∀ g, SuppIn (p.regionOf T) g →
          ‖pairC p.h g φ‖ ≤ t * Real.sqrt (latH1 p.h g)) → ∀ s : ℝ, 0 ≤ s →
        reconstruct_norm p (p.awayFrom (p.regionOf T)ᶜ s)
          (fun x => v x - ∑ l ∈ T, pairC p.h (p.e l) v * (W l x : ℂ)) ≤
        K * ((ε ^ 2 + ‖z₀‖ ^ 2) * (∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2) + t ^ 2 +
          (p.h ^ 4)⁻¹ * Real.exp (-(c * s / p.ρ)) * massOn p.h Set.univ v) := by
  intro C Cg hC hCg
  have hC0 : 0 < C := by linarith
  obtain ⟨c₂, Kc, hc₂, hKc, H₂⟩ := pinned_coercive C Cg hC hCg
  obtain ⟨c₃, cL, KL, hc₃, hcL, hKL, H₃⟩ := exists_lifts C Cg hC hCg
  set K₁ := Kc + 1 with hK₁
  have K1 : 1 ≤ K₁ := by linarith
  have K0 : 0 < K₁ := by linarith
  set M := Real.exp (2 * C * (cL / 4)) * C ^ 2 * (2 * ((2 + cL / 4) / (cL / 4))) ^ 2 with hM
  set K₂ := 2 * (KL * Real.exp cL) * M with hK₂
  have hM0 : 0 < M := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  set c₀ := 1 / (8 * (1 + C ^ 2) * C * K₁) with hc₀
  have c0 : 0 < c₀ := by positivity
  have k1 : 8 * (c₀ * (1 + C ^ 2)) * K₁ ≤ 1 := by
    have : 8 * (c₀ * (1 + C ^ 2)) * K₁ = C⁻¹ := by rw [hc₀]; field_simp
    rw [this]
    exact inv_le_one_of_one_le₀ hC
  have k2 : c₀ * (1 + C ^ 2) * C ≤ 1 := by
    have : c₀ * (1 + C ^ 2) * C = (8 * K₁)⁻¹ := by rw [hc₀]; field_simp
    rw [this]
    exact inv_le_one_of_one_le₀ (by linarith)
  set K₃ := 512 * K₁ ^ 2 * (4 * C ^ 4 * K₂ + 2 + 16 * Real.exp 2) + 18 with hK₃
  have hK₃0 : 0 < K₃ := by positivity
  set c := min cL (2 * c₀) with hc
  have hc0 : 0 < c := lt_min hcL (by positivity)
  refine ⟨min (min c₂ c₃) (min 1 (1 / (8 * K₁ * C ^ 2 * Real.exp 1))), c, KL + K₂ + K₃,
    by positivity, (min_le_right _ _).trans (min_le_left _ _), hc0, by positivity, ?_⟩
  intro N _ κ _ _ p m₀ T hp hm hg hs
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have co : ∀ g, p.NullOn T g → p.normOn Set.univ g ≤ K₁ * p.formOf g g := fun g hg' => by
    have a := H₂ N κ p m₀ T hp hm hg (hs.trans ((min_le_left _ _).trans (min_le_left _ _))) g hg'
    have b := rec_norm_nonneg p Set.univ g
    have : 0 ≤ p.formOf g g := by
      by_contra h0
      have := mul_neg_of_pos_of_neg hKc (not_le.1 h0)
      linarith
    linarith
  obtain ⟨W, hW⟩ := H₃ N κ p m₀ T hp hm hg (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨d, hd⟩ := rec_cellDist hp
  have W3 : ∀ a : κ → ℂ, reconstruct_norm p Set.univ (fun x => ∑ l ∈ T, a l * (W l x : ℂ)) ≤
      K₂ * ∑ l ∈ T, ‖a l‖ ^ 2 := fun a => by
    refine (rec_lift_norm hcL hKL hh hp.mesh_le (d := d) hd
      (fun l => rec_count hC (by positivity : 0 < cL / 4) hp hd l) (fun l hl => (hW l hl).2.2.2)
      a).trans_eq ?_
    rw [hK₂]
    ring
  have mono : ∀ (c' : ℝ), c ≤ c' → ∀ s : ℝ, 0 ≤ s →
      Real.exp (-(c' * s / p.ρ)) ≤ Real.exp (-(c * s / p.ρ)) := fun c' h' s hs0 => by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    gcongr
  refine ⟨W, fun l hl s hs0 => ?_, fun a => (W3 a).trans ?_, ?_⟩
  · refine ((hW l hl).2.2.2 s hs0).trans ?_
    exact mul_le_mul (by linarith) (mono cL (min_le_left _ _) s hs0) (Real.exp_pos _).le
      (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro ε t z₀ v φ hε hz hv ht dφ s hs0
  have hz' : 8 * K₁ * C ^ 2 * Real.exp 1 * ‖z₀‖ ≤ 1 := by
    have := hz.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine (rec_remainder hC hp K1 hK₂0.le co c0 k1 k2 (fun l hl => (hW l hl).1)
    (fun l hl => (hW l hl).2.1) (fun l hl => (hW l hl).2.2.1) W3 hz' hε hv ht dφ hs0).trans ?_
  have Q0 : 0 ≤ ∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have M0 := rec_massOn_nonneg p.h v
  have e := mono (2 * c₀) (min_le_right _ _) s hs0
  refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
  gcongr

/-- An integral power of a small number against a real power. -/
private lemma rec_pow {x K : ℝ} (hx : 0 < x) (h1 : x ≤ 1) (n : ℕ) (hn : (n : ℝ) ≤ K) :
    (x ^ n)⁻¹ ≤ x ^ (-K) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg hx.le]
  exact Real.rpow_le_rpow_of_exponent_ge hx h1 (neg_le_neg hn)

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_unweighted {p : Patch N κ} (hρ : 0 < p.ρ) (h1 : p.ρ ≤ 1) (S : Set (Site N))
    (f : Site N → ℂ) : bondOn S f + massOn p.h S f ≤ reconstruct_norm p S f := by
  classical
  have m0 : 0 ≤ massOn p.h S f :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by split_ifs <;> positivity)
  refine add_le_add le_rfl ?_
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right m0 (pow_le_one₀ hρ.le h1)

/-- The first bound of (49.4) [eq:P68], with explicit dependence on the mesh, the scale of the cells
and the distance `s` from the outside of the patch. The boundary term has the global norm of `v`.
The coefficients of the readings do not occur. -/
theorem interior_bound : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ c K : ℝ, 0 < c₁ ∧ 0 < c ∧ 0 < K ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ : ℝ)
    (T : Finset κ), IsPatch C (1 / 2) p → 1 ≤ m₀ → GuardOK Cg m₀ p.h (p.regionOf T) p.V →
    m₀ * p.ρ ≤ c₁ → ∀ (ε t : ℝ) (z₀ : ℂ) (v φ : Site N → ℂ), 0 ≤ ε → ε ≤ 1 → ‖z₀‖ ≤ c₁ →
    p.SolvesCells T ε z₀ v φ → 0 ≤ t → (∀ g, SuppIn (p.regionOf T) g →
      ‖pairC p.h g φ‖ ≤ t * Real.sqrt (latH1 p.h g)) → ∀ s : ℝ, 0 ≤ s →
    let S := p.awayFrom (p.regionOf T)ᶜ s
    bondOn S v + massOn p.h S v ≤
      K * p.ρ ^ (-K) * ((∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2) + t ^ 2) +
        K * p.h ^ (-K) * Real.exp (-(c * s / p.ρ)) * massOn p.h Set.univ v := by
  intro C Cg hC hCg
  obtain ⟨c₁, c, K, hc₁, c1, hc, hK, H⟩ := rec_core C Cg hC hCg
  refine ⟨c₁, c, 6 * K + 4, hc₁, hc, by positivity, ?_⟩
  intro N _ κ _ _ p m₀ T hp hm hg hs ε t z₀ v φ hε hε1 hz hv ht dφ s hs0 S
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  obtain ⟨W, -, W3, R⟩ := H N κ p m₀ T hp hm hg hs
  have r := R ε t z₀ v φ hε hz hv ht dφ s hs0
  have w := (rec_nC_mono p (Set.subset_univ S) _).trans (W3 fun l => pairC p.h (p.e l) v)
  set Q := ∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set M := massOn p.h Set.univ v
  have M0 : 0 ≤ M := rec_massOn_nonneg _ _
  set E := Real.exp (-(c * s / p.ρ))
  have E0 : 0 < E := Real.exp_pos _
  have add := rec_nC_add p S (fun x => v x - ∑ l ∈ T, pairC p.h (p.e l) v * (W l x : ℂ))
    fun x => ∑ l ∈ T, pairC p.h (p.e l) v * (W l x : ℂ)
  simp only [sub_add_cancel] at add
  have z2 : ‖z₀‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hz.trans c1)
  have e2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε hε1
  have pρ : 1 ≤ p.ρ ^ (-(6 * K + 4)) := by
    have := rec_pow hρ hp.scale_le 0 (K := 6 * K + 4) (by push_cast; positivity)
    rwa [pow_zero, inv_one] at this
  have ph := rec_pow hh (hp.mesh_le.trans hp.scale_le) 4 (K := 6 * K + 4) (by push_cast; linarith)
  refine (rec_unweighted hρ hp.scale_le S _).trans (add.trans ?_)
  calc _ ≤ 2 * (K * ((1 + 1) * Q + t ^ 2 + (p.h ^ 4)⁻¹ * E * M)) + 2 * (K * Q) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (r.trans ?_) two_pos.le)
          (mul_le_mul_of_nonneg_left w two_pos.le)
        gcongr
    _ ≤ (6 * K + 4) * 1 * (Q + t ^ 2) + (6 * K + 4) * (p.h ^ 4)⁻¹ * E * M := by
        have x1 : 0 ≤ (p.h ^ 4)⁻¹ * E * M := by positivity
        have x2 := sq_nonneg t
        nlinarith [mul_nonneg hK.le x1, mul_nonneg hK.le x2]
    _ ≤ _ := by gcongr

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_dual_zero (p : Patch N κ) (S : Set (Site N)) (g : Site N → ℝ) (_ : SuppIn S g) :
    ‖pairC p.h g (0 : Site N → ℂ)‖ ≤ 0 * Real.sqrt (latH1 p.h g) := by
  simp [pairC]

/-! ### Currents -/

/-- The antisymmetric form on one bond. -/
private lemma rec_im (w r w' r' : ℂ) :
    |(star (w + r) * (w' + r')).im - (star w * w').im| ≤
      ‖w‖ * ‖r' - r‖ + ‖r‖ * ‖w' - w‖ + ‖r‖ * ‖r' - r‖ := by
  have e : (star (w + r) * (w' + r')).im - (star w * w').im =
      (star w * (r' - r)).im + (star r * (w' - w)).im + (star r * (r' - r)).im := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have key : ∀ a b : ℂ, |(star a * b).im| ≤ ‖a‖ * ‖b‖ := fun a b => by
    refine (Complex.abs_im_le_norm _).trans_eq ?_
    rw [norm_mul, norm_star]
  rw [e]
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (key _ _) (key _ _)) (key _ _))

omit [Fintype κ] [DecidableEq κ] in
/-- The change of a current in one direction, when the bonds which carry it lie in `S`. -/
private lemma rec_current {p : Patch N κ} (hh : 0 < p.h) (hρ : 0 < p.ρ) (h1 : p.ρ ≤ 1)
    {S : Set (Site N)} {B : ℝ} (hB : 0 ≤ B) {β : Site N → ℝ} (hβ : ∀ x, |β x| ≤ p.h * B)
    {e : Site N} (he : e = (1, 0) ∨ e = (0, 1)) (hS : ∀ x, β x ≠ 0 → x ∈ S ∧ x + e ∈ S)
    (w r : Site N → ℂ) :
    |(∑ x, β x * (star (w x + r x) * (w (x + e) + r (x + e))).im) -
        ∑ x, β x * (star (w x) * w (x + e)).im| ≤
      B * (2 * (Real.sqrt (reconstruct_norm p Set.univ w) * Real.sqrt (reconstruct_norm p S r)) +
        reconstruct_norm p S r) := by
  classical
  set D : Site N → ℝ := fun x => if x ∈ S ∧ x + e ∈ S then ‖r (x + e) - r x‖ else 0 with hD
  set m : Site N → ℝ := fun x => if x ∈ S then ‖r x‖ else 0 with hm
  have sq_ite : ∀ (P : Prop) [Decidable P] (a : ℝ), (if P then a else 0) ^ 2 =
      if P then a ^ 2 else 0 := fun P _ a => by split_ifs <;> simp
  have hρ2 : p.ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le h1
  have grad : ∀ (S : Set (Site N)) (f : Site N → ℂ),
      ∑ x, (if x ∈ S ∧ x + e ∈ S then ‖f (x + e) - f x‖ ^ 2 else 0) ≤
        reconstruct_norm p S f := fun S f => by
    have m0 : 0 ≤ massOn p.h S f / p.ρ ^ 2 := div_nonneg (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun x _ => by split_ifs <;> positivity)) (sq_nonneg _)
    refine le_trans ?_ (le_add_of_nonneg_right m0)
    refine Finset.sum_le_sum fun x _ => ?_
    rcases he with rfl | rfl
    · exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    · exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  have mass : ∀ (S : Set (Site N)) (f : Site N → ℂ),
      p.h ^ 2 * ∑ x, (if x ∈ S then ‖f x‖ ^ 2 else 0) ≤ reconstruct_norm p S f := fun S f => by
    have b0 : 0 ≤ bondOn S f := Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
    refine le_trans ?_ (rec_unweighted hρ h1 S f)
    exact le_add_of_nonneg_left b0
  have nr := rec_nC_nonneg p S r
  -- the products of a value and a difference
  have cs : ∀ (a b : Site N → ℝ) (α β : ℝ), p.h ^ 2 * ∑ x, a x ^ 2 ≤ α → ∑ x, b x ^ 2 ≤ β →
      p.h * ∑ x, a x * b x ≤ Real.sqrt α * Real.sqrt β := fun a b α β ha hb => by
    have c := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
    have q : p.h * Real.sqrt (∑ x, a x ^ 2) = Real.sqrt (p.h ^ 2 * ∑ x, a x ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.le]
    calc _ ≤ p.h * (Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ x, b x ^ 2)) := by gcongr
      _ = Real.sqrt (p.h ^ 2 * ∑ x, a x ^ 2) * Real.sqrt (∑ x, b x ^ 2) := by rw [← q]; ring
      _ ≤ _ := by gcongr
  have wm := mass Set.univ w
  have wg := grad Set.univ w
  have rm := mass S r
  have rg := grad S r
  simp only [Set.mem_univ, and_self, ite_true] at wm wg
  simp only [← sq_ite] at rm rg
  have c1 := cs (fun x => ‖w x‖) D _ _ wm rg
  have c2 := cs m (fun x => ‖w (x + e) - w x‖) _ _ rm wg
  have c3 := cs m D _ _ rm rg
  rw [Real.mul_self_sqrt nr] at c3
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have pt : ∀ x, |β x * (star (w x + r x) * (w (x + e) + r (x + e))).im -
      β x * (star (w x) * w (x + e)).im| ≤
      p.h * B * (‖w x‖ * D x + m x * ‖w (x + e) - w x‖ + m x * D x) := fun x => by
    have D0 : 0 ≤ D x := by simp only [hD]; split_ifs <;> positivity
    have m0 : 0 ≤ m x := by simp only [hm]; split_ifs <;> positivity
    by_cases hx : β x = 0
    · rw [hx, zero_mul, zero_mul, sub_zero, abs_zero]
      positivity
    · obtain ⟨s1, s2⟩ := hS x hx
      have eD : D x = ‖r (x + e) - r x‖ := ite_eq_left ⟨s1, s2⟩
      have em : m x = ‖r x‖ := ite_eq_left s1
      rw [← mul_sub, abs_mul, eD, em]
      exact mul_le_mul (hβ x) (rec_im _ _ _ _) (abs_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun x _ => pt x).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  have fin : p.h * (∑ x, ‖w x‖ * D x) + p.h * (∑ x, m x * ‖w (x + e) - w x‖) +
      p.h * (∑ x, m x * D x) ≤
      2 * (Real.sqrt (reconstruct_norm p Set.univ w) * Real.sqrt (reconstruct_norm p S r)) +
        reconstruct_norm p S r := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left fin hB)
  ring

/-- The coefficient of a pair: the antisymmetric part of the bond form of two real functions. -/
def reconstruct_pair (β₁ β₂ f g : Site N → ℝ) : ℝ :=
  (∑ x, (β₁ x * (f x * g (x + (1, 0)) - g x * f (x + (1, 0))) +
    β₂ x * (f x * g (x + (0, 1)) - g x * f (x + (0, 1))))) / 2

private lemma rec_pair_self (β₁ β₂ f : Site N → ℝ) : reconstruct_pair β₁ β₂ f f = 0 := by
  simp [reconstruct_pair]

omit [Fintype κ] [DecidableEq κ] in
private lemma rec_pair_le {p : Patch N κ} (hh : 0 < p.h) (hρ : 0 < p.ρ) (h1 : p.ρ ≤ 1) {B : ℝ}
    (hB : 0 ≤ B) {β₁ β₂ : Site N → ℝ} (hβ : ∀ x, |β₁ x| ≤ p.h * B ∧ |β₂ x| ≤ p.h * B)
    (f g : Site N → ℝ) : |reconstruct_pair β₁ β₂ f g| ≤
      2 * B * ∑ x, ‖reconstruct_vec p (fun x => (f x : ℂ)) x‖ *
        ‖reconstruct_vec p (fun x => (g x : ℂ)) x‖ := by
  have comp : ∀ (f : Site N → ℝ) (x : Site N),
      |f (x + (1, 0)) - f x| ≤ ‖reconstruct_vec p (fun x => (f x : ℂ)) x‖ ∧
      |f (x + (0, 1)) - f x| ≤ ‖reconstruct_vec p (fun x => (f x : ℂ)) x‖ ∧
      p.h * |f x| ≤ ‖reconstruct_vec p (fun x => (f x : ℂ)) x‖ := fun f x => by
    have e := rec_vec_sq p (fun x => (f x : ℂ)) x
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at e
    have n0 := norm_nonneg (reconstruct_vec p (fun x => (f x : ℂ)) x)
    have a1 := sq_nonneg (f (x + (1, 0)) - f x)
    have a2 := sq_nonneg (f (x + (0, 1)) - f x)
    have a3 : 0 ≤ (p.h / p.ρ) ^ 2 * f x ^ 2 := by positivity
    refine ⟨abs_le_of_sq_le_sq (by linarith) n0, abs_le_of_sq_le_sq (by linarith) n0, ?_⟩
    have a4 : p.h * |f x| ≤ p.h / p.ρ * |f x| :=
      mul_le_mul_of_nonneg_right (by
        rw [le_div_iff₀ hρ]
        exact mul_le_of_le_one_right hh.le h1) (abs_nonneg _)
    refine a4.trans ((le_abs_self _).trans (abs_le_of_sq_le_sq ?_ n0))
    rw [mul_pow, sq_abs]
    linarith
  have one : ∀ (β : ℝ), |β| ≤ p.h * B → ∀ (F G a a' b b' : ℝ), p.h * |a| ≤ F → |a' - a| ≤ F →
      p.h * |b| ≤ G → |b' - b| ≤ G → |β * (a * b' - b * a')| ≤ 2 * B * (F * G) := by
    intro β h F G a a' b b' h1 h2 h3 h4
    have F0 : 0 ≤ F := (abs_nonneg _).trans h2
    have G0 : 0 ≤ G := (abs_nonneg _).trans h4
    have e : a * b' - b * a' = a * (b' - b) - b * (a' - a) := by ring
    rw [abs_mul, e]
    calc _ ≤ p.h * B * (|a| * |b' - b| + |b| * |a' - a|) := by
          refine mul_le_mul h ?_ (abs_nonneg _) (by positivity)
          rw [← abs_mul, ← abs_mul]
          exact abs_sub _ _
      _ = B * ((p.h * |a|) * |b' - b| + (p.h * |b|) * |a' - a|) := by ring
      _ ≤ B * (F * G + G * F) := by gcongr
      _ = _ := by ring
  rw [reconstruct_pair, abs_div, abs_two, div_le_iff₀ two_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨f1, f2, f3⟩ := comp f x
  obtain ⟨g1, g2, g3⟩ := comp g x
  have a := one _ (hβ x).1 _ _ _ _ _ _ f3 f1 g3 g1
  have b := one _ (hβ x).2 _ _ _ _ _ _ f3 f2 g3 g2
  refine (abs_add_le _ _).trans ((add_le_add a b).trans_eq ?_)
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- The current of a combination of real functions is a combination of pair currents. -/
private lemma rec_current_sum (T : Finset κ) (a : κ → ℂ) (W : κ → Site N → ℝ)
    (β₁ β₂ : Site N → ℝ) :
    (∑ x, β₁ x * (star (∑ l ∈ T, a l * (W l x : ℂ)) * ∑ l ∈ T, a l * (W l (x + (1, 0)) : ℂ)).im) +
      ∑ x, β₂ x * (star (∑ l ∈ T, a l * (W l x : ℂ)) *
        ∑ l ∈ T, a l * (W l (x + (0, 1)) : ℂ)).im =
      ∑ l ∈ T, ∑ m ∈ T, reconstruct_pair β₁ β₂ (W l) (W m) * (star (a l) * a m).im := by
  set I : κ → κ → ℝ := fun l m => (star (a l) * a m).im with hI
  have anti : ∀ l m, I l m = -I m l := fun l m => by
    simp only [hI, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  set X : κ → κ → ℝ := fun l m => ∑ x, (β₁ x * (W l x * W m (x + (1, 0))) +
    β₂ x * (W l x * W m (x + (0, 1)))) with hX
  have one : ∀ (β : Site N → ℝ) (e : Site N),
      ∑ x, β x * (star (∑ l ∈ T, a l * (W l x : ℂ)) * ∑ l ∈ T, a l * (W l (x + e) : ℂ)).im =
        ∑ l ∈ T, ∑ m ∈ T, (∑ x, β x * (W l x * W m (x + e))) * I l m := fun β e => by
    have pt : ∀ x, β x * (star (∑ l ∈ T, a l * (W l x : ℂ)) *
        ∑ l ∈ T, a l * (W l (x + e) : ℂ)).im =
        ∑ l ∈ T, ∑ m ∈ T, β x * (W l x * W m (x + e)) * I l m := fun x => by
      rw [star_sum, Finset.sum_mul_sum, Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have : star (a l * (W l x : ℂ)) * (a m * (W m (x + e) : ℂ)) =
          ((W l x * W m (x + e) : ℝ) : ℂ) * (star (a l) * a m) := by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      rw [this, Complex.im_ofReal_mul]
      ring
    simp only [pt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
  have tot : (∑ l ∈ T, ∑ m ∈ T, X l m * I l m) = -∑ l ∈ T, ∑ m ∈ T, X m l * I l m := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [anti m l]; ring
  have pr : ∀ l m, reconstruct_pair β₁ β₂ (W l) (W m) = (X l m - X m l) / 2 := fun l m => by
    simp only [reconstruct_pair, hX]
    rw [← Finset.sum_sub_distrib]
    exact congrArg (· / 2) (Finset.sum_congr rfl fun x _ => by ring)
  have L : (∑ l ∈ T, ∑ m ∈ T, (∑ x, β₁ x * (W l x * W m (x + (1, 0)))) * I l m) +
      ∑ l ∈ T, ∑ m ∈ T, (∑ x, β₂ x * (W l x * W m (x + (0, 1)))) * I l m =
      ∑ l ∈ T, ∑ m ∈ T, X l m * I l m := by
    simp only [hX, ← Finset.sum_add_distrib, ← add_mul]
  have P : ∑ l ∈ T, ∑ m ∈ T, reconstruct_pair β₁ β₂ (W l) (W m) * I l m =
      ((∑ l ∈ T, ∑ m ∈ T, X l m * I l m) - ∑ l ∈ T, ∑ m ∈ T, X m l * I l m) / 2 := by
    simp only [pr, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  rw [one, one, L, P]
  linarith

/-- The product of the norms of the combination of lifts and of the remainder. -/
private lemma rec_products {K q ε M E H n₁ n₂ : ℝ} (hK : 0 < K) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hE : 0 ≤ E) (hE1 : E ≤ 1) (hM : 0 ≤ M) (hH : 1 ≤ H) (hqH : q ≤ H)
    (h1 : n₁ ≤ K * (q ^ 2 * M))
    (h2 : n₂ ≤ K * (ε ^ 2 * (q ^ 2 * M) + H ^ 4 * E ^ 2 * M)) :
    2 * (Real.sqrt n₁ * Real.sqrt n₂) + n₂ ≤ 3 * K * (H ^ 4 * E + q ^ 2 * ε) * M := by
  have H0 : 0 ≤ H := by linarith
  have a1 : Real.sqrt n₁ ≤ Real.sqrt (K * M) * q := by
    rw [← Real.sqrt_sq hq, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (h1.trans_eq (by ring))
  have a2 : Real.sqrt n₂ ≤ Real.sqrt (K * M) * (ε * q + H ^ 2 * E) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε * q + H ^ 2 * E), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt (h2.trans ?_)
    have : 0 ≤ K * M * (2 * (ε * q) * (H ^ 2 * E)) := by positivity
    linarith
  have a3 : Real.sqrt n₁ * Real.sqrt n₂ ≤ K * M * (q * (ε * q + H ^ 2 * E)) := by
    refine (mul_le_mul a1 a2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
  have H3 : q * H ^ 2 ≤ H ^ 4 := by
    calc q * H ^ 2 ≤ H * H ^ 2 := by gcongr
      _ = H ^ 3 := by ring
      _ ≤ H ^ 4 := pow_le_pow_right₀ hH (by norm_num)
  have e1 : ε ^ 2 ≤ ε := by nlinarith
  have e2 : E ^ 2 ≤ E := by nlinarith
  have b1 : K * M * (q * (ε * q + H ^ 2 * E)) ≤ K * M * (q ^ 2 * ε + H ^ 4 * E) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right H3 hE
    linarith
  have b2 : K * (ε ^ 2 * (q ^ 2 * M) + H ^ 4 * E ^ 2 * M) ≤
      K * (ε * (q ^ 2 * M) + H ^ 4 * E * M) := by gcongr
  linarith

/-- The end of §49.3 [sub:readings-3]: a current with real weights `β` of size `h B` on the bonds in
the interior of the patch is a combination of the pair currents of readings at distance at most
`s₁`, with real coefficients which depend on the patch and on `β` only. -/
theorem current_pairs : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ c K : ℝ, 0 < c₁ ∧ 0 < c ∧ 0 < K ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ : ℝ)
    (T : Finset κ), IsPatch C (1 / 2) p → 1 ≤ m₀ → GuardOK Cg m₀ p.h (p.regionOf T) p.V →
    m₀ * p.ρ ≤ c₁ → ∀ (s s₁ B : ℝ) (β₁ β₂ : Site N → ℝ), 0 ≤ s → 0 ≤ s₁ → 0 ≤ B →
    (∀ x, |β₁ x| ≤ p.h * B ∧ |β₂ x| ≤ p.h * B) →
    (∀ x, β₁ x ≠ 0 → x ∈ p.awayFrom (p.regionOf T)ᶜ s ∧ x + (1, 0) ∈ p.awayFrom (p.regionOf T)ᶜ s) →
    (∀ x, β₂ x ≠ 0 → x ∈ p.awayFrom (p.regionOf T)ᶜ s ∧ x + (0, 1) ∈ p.awayFrom (p.regionOf T)ᶜ s) →
    ∃ γ : κ → κ → ℝ, (∀ l m, |γ l m| ≤ K * p.ρ ^ (-K) * B) ∧
      (∀ l m, γ l m ≠ 0 → l ≠ m ∧ ∃ x ∈ p.cell l, ∃ y ∈ p.cell m, sdist p.h x y ≤ s₁) ∧
      ∀ (ε : ℝ) (v : Site N → ℂ), 0 ≤ ε → ε ≤ 1 → p.SolvesCells T ε 0 v 0 →
        |(∑ x, (β₁ x * (star (v x) * v (x + (1, 0))).im +
            β₂ x * (star (v x) * v (x + (0, 1))).im)) -
          ∑ l ∈ T, ∑ m ∈ T,
            γ l m * (star (pairC p.h (p.e l) v) * pairC p.h (p.e m) v).im| ≤
        K * B * (p.h ^ (-K) * Real.exp (-(c * s / p.ρ)) + p.ρ ^ (-K) *
          (Real.exp (-(c * s₁ / p.ρ)) + ε)) * massOn p.h Set.univ v := by
  intro C Cg hC hCg
  have hC0 : 0 < C := by linarith
  have C2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  obtain ⟨c₁, c, K, hc₁, -, hc, hK, H⟩ := rec_core C Cg hC hCg
  set M' := Real.exp (2 * C * (c / 8)) * C ^ 2 * (2 * ((2 + c / 8) / (c / 8))) ^ 2 with hM'
  have M'0 : 0 < M' := by positivity
  set L := 4 * (K * Real.exp c) with hL
  have L0 : 0 < L := by positivity
  set K' := 6 * (K * C ^ 2) + L * (1 + M') * C ^ 2 + 4 with hK'
  have x1 : 0 ≤ K * C ^ 2 := by positivity
  have x2 : 0 ≤ L * M' * C ^ 2 := by positivity
  have x3 : L ≤ L * C ^ 2 := le_mul_of_one_le_right L0.le C2
  refine ⟨c₁, c / 8, K', hc₁, by positivity, by positivity, ?_⟩
  intro N _ κ _ _ p m₀ T hp hm hg hs s s₁ B β₁ β₂ hs0 hs₁ hB hβ hb1 hb2
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have h1 := hp.scale_le
  obtain ⟨W, W1, W3, R⟩ := H N κ p m₀ T hp hm hg hs
  obtain ⟨d, hd⟩ := rec_cellDist hp
  have pρ1 : 1 ≤ p.ρ ^ (-K') := by
    have := rec_pow hρ h1 0 (K := K') (by push_cast; positivity)
    rwa [pow_zero, inv_one] at this
  have pρ2 := rec_pow hρ h1 2 (K := K') (by push_cast; linarith)
  have ph := rec_pow hh (hp.mesh_le.trans h1) 4 (K := K') (by push_cast; linarith)
  have d0 : ∀ l m, 0 ≤ d l m := fun l m => by
    obtain ⟨x, -, y, -, e⟩ := (hd l m).2
    rw [e]
    exact rec_dist_nonneg hh _ _
  -- the coefficients of all pairs
  have G : ∀ l ∈ T, ∀ m ∈ T, |reconstruct_pair β₁ β₂ (W l) (W m)| ≤
      L * B * Real.exp (-(c / 4 * d l m / p.ρ)) := fun l hl m hm' => by
    refine (rec_pair_le hh hρ h1 hB hβ _ _).trans ?_
    calc _ ≤ 2 * B * (2 * (K * Real.exp c) * Real.exp (-(c / 4 * d l m / p.ρ))) :=
          mul_le_mul_of_nonneg_left (rec_pair hc hK hh hp.mesh_le hd (W1 l hl) (W1 m hm'))
            (by positivity)
      _ = _ := by ring
  classical
  set γ : κ → κ → ℝ := fun l m => if l ∈ T ∧ m ∈ T ∧ l ≠ m ∧ d l m ≤ s₁ then
    reconstruct_pair β₁ β₂ (W l) (W m) else 0 with hγ
  refine ⟨γ, fun l m => ?_, fun l m h0 => ?_, ?_⟩
  · have key : L * B ≤ K' * p.ρ ^ (-K') * B := by
      have : L * 1 ≤ K' * p.ρ ^ (-K') := by
        refine mul_le_mul ?_ pρ1 zero_le_one (by positivity)
        linarith
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this hB
    refine le_trans ?_ key
    simp only [hγ]
    split_ifs with h
    · refine (G l h.1 m h.2.1).trans (mul_le_of_le_one_right (by positivity) ?_)
      rw [Real.exp_le_one_iff]
      have := d0 l m
      have : 0 ≤ c / 4 * d l m / p.ρ := by positivity
      linarith
    · rw [abs_zero]
      positivity
  · have h : l ∈ T ∧ m ∈ T ∧ l ≠ m ∧ d l m ≤ s₁ := by
      by_contra h
      exact h0 (ite_eq_right h)
    obtain ⟨x, hx, y, hy, e⟩ := (hd l m).2
    exact ⟨h.2.2.1, x, hx, y, hy, e ▸ h.2.2.2⟩
  intro ε v hε hε1 hv
  set a : κ → ℂ := fun l => pairC p.h (p.e l) v with ha
  set w : Site N → ℂ := fun x => ∑ l ∈ T, a l * (W l x : ℂ) with hw
  set r : Site N → ℂ := fun x => v x - w x with hr
  set S := p.awayFrom (p.regionOf T)ᶜ s with hS
  have rem := R ε 0 0 v 0 hε (by rw [norm_zero]; exact hc₁.le) hv le_rfl
    (fun g hg => rec_dual_zero p _ g hg) s hs0
  have nw := W3 a
  have q := rec_readings hp T v
  set Q := ∑ l ∈ T, ‖pairC p.h (p.e l) v‖ ^ 2 with hQ
  set M := massOn p.h Set.univ v with hM
  have M0 : 0 ≤ M := rec_massOn_nonneg _ _
  set E := Real.exp (-(c / 8 * s / p.ρ)) with hE
  set E₁ := Real.exp (-(c / 8 * s₁ / p.ρ)) with hE₁
  have E₁0 : 0 < E₁ := Real.exp_pos _
  -- the change of the current
  have hE2 : Real.exp (-(c * s / p.ρ)) ≤ E ^ 2 := by
    rw [hE, ← Real.exp_natCast_mul, Real.exp_le_exp]
    have : 0 ≤ c * s / p.ρ := by positivity
    have e : c / 8 * s / p.ρ = c * s / p.ρ / 8 := by ring
    rw [e]
    push_cast
    linarith
  have E1 : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff]
    have : 0 ≤ c / 8 * s / p.ρ := by positivity
    linarith
  have hH : 1 ≤ p.h⁻¹ := (one_le_inv₀ hh).2 (hp.mesh_le.trans h1)
  have prod := rec_products (K := K * C ^ 2) (q := p.ρ⁻¹) (ε := ε) (M := M) (E := E) (H := p.h⁻¹)
    (n₁ := reconstruct_norm p Set.univ w) (n₂ := reconstruct_norm p S r) (by positivity)
    (by positivity) hε hε1 (Real.exp_pos _).le E1 M0 hH (inv_anti₀ hh hp.mesh_le) (by
      refine nw.trans ((mul_le_mul_of_nonneg_left q hK.le).trans_eq ?_)
      rw [inv_pow]
      ring) (by
      refine rem.trans ?_
      rw [norm_zero]
      calc _ ≤ K * ((ε ^ 2 + 0 ^ 2) * (C ^ 2 * (p.ρ ^ 2)⁻¹ * M) + 0 ^ 2 +
            (p.h ^ 4)⁻¹ * E ^ 2 * M) := by gcongr
        _ = K * (ε ^ 2 * (C ^ 2 * (p.ρ ^ 2)⁻¹ * M) + 1 * ((p.h ^ 4)⁻¹ * E ^ 2 * M)) := by ring
        _ ≤ K * (ε ^ 2 * (C ^ 2 * (p.ρ ^ 2)⁻¹ * M) + C ^ 2 * ((p.h ^ 4)⁻¹ * E ^ 2 * M)) := by
            gcongr
        _ = _ := by rw [inv_pow, inv_pow]; ring)
  rw [inv_pow, inv_pow] at prod
  have J1 := rec_current hh hρ h1 (S := S) hB (fun x => (hβ x).1) (Or.inl rfl) hb1 w r
  have J2 := rec_current hh hρ h1 (S := S) hB (fun x => (hβ x).2) (Or.inr rfl) hb2 w r
  have vw : ∀ x, w x + r x = v x := fun x => by simp only [hr, add_sub_cancel]
  simp only [vw] at J1 J2
  have cur := rec_current_sum T a W β₁ β₂
  -- the pairs which are left out
  have drop : |(∑ l ∈ T, ∑ m ∈ T, reconstruct_pair β₁ β₂ (W l) (W m) * (star (a l) * a m).im) -
      ∑ l ∈ T, ∑ m ∈ T, γ l m * (star (a l) * a m).im| ≤ L * B * E₁ * (M' * Q) := by
    have sch := rec_schur (k := fun l m => Real.exp (-(c / 8 * d l m / p.ρ)))
      (fun _ _ => (Real.exp_pos _).le) (fun l m => by rw [rec_dist_symm hd])
      (fun l => rec_count hC (by positivity : 0 < c / 8) hp hd l) T fun l => ‖a l‖
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sch (by positivity))
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm' => ?_)
    have i : |(star (a l) * a m).im| ≤ ‖a l‖ * ‖a m‖ := by
      refine (Complex.abs_im_le_norm _).trans_eq ?_
      rw [norm_mul, norm_star]
    have g : |reconstruct_pair β₁ β₂ (W l) (W m) - γ l m| ≤
        L * B * E₁ * Real.exp (-(c / 8 * d l m / p.ρ)) := by
      by_cases h : l ≠ m ∧ d l m ≤ s₁
      · have : γ l m = reconstruct_pair β₁ β₂ (W l) (W m) := ite_eq_left ⟨hl, hm', h⟩
        rw [this, sub_self, abs_zero]
        positivity
      · have : γ l m = 0 := ite_eq_right fun h' => h h'.2.2
        rw [this, sub_zero]
        by_cases hlm : l = m
        · rw [hlm, rec_pair_self, abs_zero]
          positivity
        · have far : s₁ < d l m := by
            by_contra h'
            exact h ⟨hlm, not_lt.1 h'⟩
          refine (G l hl m hm').trans ?_
          rw [mul_assoc (L * B), hE₁, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have k : c / 8 / p.ρ * s₁ ≤ c / 8 / p.ρ * d l m := by gcongr
          have k1 : c / 8 * s₁ / p.ρ = c / 8 / p.ρ * s₁ := by ring
          have k2 : c / 8 * d l m / p.ρ = c / 8 / p.ρ * d l m := by ring
          have k3 : c / 4 * d l m / p.ρ = 2 * (c / 8 / p.ρ * d l m) := by ring
          rw [k1, k2, k3]
          linarith
    rw [← sub_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul g i (abs_nonneg _) (by positivity)
  have q' : L * B * E₁ * (M' * Q) ≤ L * M' * C ^ 2 * (B * E₁ * (p.ρ ^ 2)⁻¹ * M) := by
    calc _ ≤ L * B * E₁ * (M' * (C ^ 2 * (p.ρ ^ 2)⁻¹ * M)) := by gcongr
      _ = _ := by ring
  have prod' := mul_le_mul_of_nonneg_left prod hB
  have start : |(∑ x, (β₁ x * (star (v x) * v (x + (1, 0))).im +
      β₂ x * (star (v x) * v (x + (0, 1))).im)) -
      ∑ l ∈ T, ∑ m ∈ T, γ l m * (star (a l) * a m).im| ≤
      2 * (B * (3 * (K * C ^ 2) * ((p.h ^ 4)⁻¹ * E + (p.ρ ^ 2)⁻¹ * ε) * M)) +
        L * M' * C ^ 2 * (B * E₁ * (p.ρ ^ 2)⁻¹ * M) := by
    rw [Finset.sum_add_distrib]
    have j1 := abs_le.1 (J1.trans prod')
    have j2 := abs_le.1 (J2.trans prod')
    have j3 := abs_le.1 (drop.trans q')
    rw [← cur] at j3
    rw [abs_le]
    constructor <;> linarith [j1.1, j1.2, j2.1, j2.2, j3.1, j3.2]
  refine start.trans ?_
  have y1 : 0 ≤ B * (p.h ^ 4)⁻¹ * E * M := by positivity
  have y2 : 0 ≤ B * (p.ρ ^ 2)⁻¹ * ε * M := by positivity
  have y3 : 0 ≤ B * (p.ρ ^ 2)⁻¹ * E₁ * M := by positivity
  calc _ = 6 * (K * C ^ 2) * (B * (p.h ^ 4)⁻¹ * E * M) +
        6 * (K * C ^ 2) * (B * (p.ρ ^ 2)⁻¹ * ε * M) +
        L * M' * C ^ 2 * (B * (p.ρ ^ 2)⁻¹ * E₁ * M) := by ring
    _ ≤ K' * (B * (p.h ^ 4)⁻¹ * E * M) + K' * (B * (p.ρ ^ 2)⁻¹ * ε * M) +
        K' * (B * (p.ρ ^ 2)⁻¹ * E₁ * M) := by
        gcongr <;> linarith
    _ = K' * B * ((p.h ^ 4)⁻¹ * E + (p.ρ ^ 2)⁻¹ * (E₁ + ε)) * M := by ring
    _ ≤ _ := by gcongr

end AndersonEdge.Readings
