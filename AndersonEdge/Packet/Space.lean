module

public import AndersonEdge.MainDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Lattice functions at the physical mesh

Norms of real functions on a periodic square with mesh `h`, §45.1 [sub:packet-1], and the embedding
and Poincaré inequalities used in §§45, 47.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Packet

variable {N : ℕ} [NeZero N]

/-- `‖f‖_2²` with mass `h²` per site. -/
def latMass (h : ℝ) (f : Site N → ℝ) : ℝ := h ^ 2 * ∑ x, f x ^ 2

/-- `‖∇_h f‖_2²`; it does not depend on `h`. -/
def latGrad (f : Site N → ℝ) : ℝ :=
  ∑ x, ((f (x + (1, 0)) - f x) ^ 2 + (f (x + (0, 1)) - f x) ^ 2)

/-- `‖f‖_{H¹}²`. -/
def latH1 (h : ℝ) (f : Site N → ℝ) : ℝ := latMass h f + latGrad f

/-- The pairing with mass `h²` per site. -/
def latPair (h : ℝ) (f g : Site N → ℝ) : ℝ := h ^ 2 * ∑ x, f x * g x

/-- `f` is zero outside `D`. -/
def SuppIn (D : Set (Site N)) (f : Site N → ℝ) : Prop := ∀ x ∉ D, f x = 0

/-- The norm of `F` in the dual `H⁻¹(D)` of `H¹` on functions supported in `D` is at most `t`. -/
def DualLe (h : ℝ) (D : Set (Site N)) (F : Site N → ℝ) (t : ℝ) : Prop :=
  ∀ f, SuppIn D f → |latPair h f F| ≤ t * Real.sqrt (latH1 h f)

/-- `(L_h f)(x) = h⁻² Σ_{y ∼ x} (f x - f y)`. -/
def latLap (h : ℝ) (f : Site N → ℝ) (x : Site N) : ℝ :=
  (h ^ 2)⁻¹ * (4 * f x - (f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1))))

/-- The coordinates of least absolute value. -/
def cen (x : Site N) : ℤ × ℤ := (ZMod.valMinAbs x.1, ZMod.valMinAbs x.2)

/-- The rectangle of `m₁ × m₂` sites with corner `a`. -/
def latBox (a : Site N) (m₁ m₂ : ℕ) : Finset (Site N) :=
  (Finset.range m₁ ×ˢ Finset.range m₂).image fun i => (a.1 + (i.1 : ZMod N), a.2 + (i.2 : ZMod N))

/-- The kinetic energy of the bonds inside a set. -/
def gradOn (S : Finset (Site N)) (f : Site N → ℝ) : ℝ :=
  ∑ x ∈ S, ((if x + (1, 0) ∈ S then (f (x + (1, 0)) - f x) ^ 2 else 0) +
    if x + (0, 1) ∈ S then (f (x + (0, 1)) - f x) ^ 2 else 0)

/-! ### Translations and cycles -/

/-- The Cauchy-Schwarz inequality against the constant one. -/
private lemma sq_sum_card {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

private lemma sum_shift (F : Site N → ℝ) (v : Site N) : ∑ x, F (x + v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight v) F

/-- Summation by parts along one step `v`. -/
private lemma sum_step (f g : Site N → ℝ) (v : Site N) :
    ∑ x, (f (x + v) - f x) * (g (x + v) - g x) =
      ∑ x, f x * (2 * g x - g (x + v) - g (x - v)) := by
  have h1 : ∑ x, f (x + v) * g (x + v) = ∑ x, f x * g x := sum_shift (fun x => f x * g x) v
  have h2 : ∑ x, f (x + v) * g x = ∑ x, f x * g (x - v) := by
    have h := sum_shift (fun x => f x * g (x - v)) v
    simpa only [add_sub_cancel_right] using h
  have e1 : ∀ x, (f (x + v) - f x) * (g (x + v) - g x) =
      (f (x + v) * g (x + v) - f (x + v) * g x) + (f x * g x - f x * g (x + v)) :=
    fun x => by ring
  have e2 : ∀ x, f x * (2 * g x - g (x + v) - g (x - v)) =
      (f x * g x - f x * g (x - v)) + (f x * g x - f x * g (x + v)) := fun x => by ring
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]

/-- The supremum on a cycle: the mean plus twice the product of the two norms. -/
private lemma cycle_sup {L : ℕ} [NeZero L] (u : ZMod L → ℝ) (t : ZMod L) :
    u t ^ 2 ≤ (∑ s, u s ^ 2) / L +
      2 * (Real.sqrt (∑ s, u s ^ 2) * Real.sqrt (∑ s, (u (s + 1) - u s) ^ 2)) := by
  set A := ∑ s, u s ^ 2 with hA
  set B := ∑ s, (u (s + 1) - u s) ^ 2 with hB
  have hpath : ∀ s, u t ^ 2 - u s ^ 2 ≤ 2 * (Real.sqrt A * Real.sqrt B) := by
    intro s
    set n := (t - s).val with hn
    have hnL : n < L := ZMod.val_lt _
    have hend : s + (n : ZMod L) = t := by rw [hn, ZMod.natCast_zmod_val, add_sub_cancel]
    have htel : u t ^ 2 - u s ^ 2 =
        ∑ i ∈ Finset.range n, (u (s + (i : ZMod L) + 1) ^ 2 - u (s + (i : ZMod L)) ^ 2) := by
      have h := Finset.sum_range_sub (fun i : ℕ => u (s + (i : ZMod L)) ^ 2) n
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc, hend] at h
      exact h.symm
    have hinj : Set.InjOn (fun i : ℕ => s + (i : ZMod L)) (Finset.range n) := by
      intro i hi j hj hij
      have hi' : i < L := (Finset.mem_range.1 hi).trans hnL
      have hj' : j < L := (Finset.mem_range.1 hj).trans hnL
      have := congrArg ZMod.val (add_left_cancel hij)
      rwa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at this
    set F : ZMod L → ℝ := fun z => |u (z + 1) - u z| * (|u (z + 1)| + |u z|) with hF
    have hterm : ∀ z, u (z + 1) ^ 2 - u z ^ 2 ≤ F z := by
      intro z
      calc u (z + 1) ^ 2 - u z ^ 2 = (u (z + 1) - u z) * (u (z + 1) + u z) := by ring
        _ ≤ |(u (z + 1) - u z) * (u (z + 1) + u z)| := le_abs_self _
        _ = |u (z + 1) - u z| * |u (z + 1) + u z| := abs_mul _ _
        _ ≤ F z := mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    have h2 : u t ^ 2 - u s ^ 2 ≤ ∑ z, F z := by
      rw [htel]
      calc _ ≤ ∑ i ∈ Finset.range n, F (s + (i : ZMod L)) := Finset.sum_le_sum fun i _ => hterm _
        _ = ∑ z ∈ (Finset.range n).image (fun i : ℕ => s + (i : ZMod L)), F z :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ z, F z := Finset.sum_le_univ_sum_of_nonneg fun z => by positivity
    have h3 : ∑ z, (|u (z + 1)| + |u z|) ^ 2 ≤ 4 * A := by
      have hs : ∑ z, u (z + 1) ^ 2 = A := Equiv.sum_comp (Equiv.addRight 1) fun z => u z ^ 2
      calc _ ≤ ∑ z, (2 * u (z + 1) ^ 2 + 2 * u z ^ 2) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [← sq_abs (u (z + 1)), ← sq_abs (u z)]
            nlinarith [sq_nonneg (|u (z + 1)| - |u z|)]
        _ = 4 * A := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, ← hA]
            ring
    have h4 : ∑ z, F z ≤ Real.sqrt B * Real.sqrt (4 * A) := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => |u (z + 1) - u z|)
        (fun z => |u (z + 1)| + |u z|)
      simp only [sq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _))
    have h5 : Real.sqrt (4 * A) = 2 * Real.sqrt A := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    calc u t ^ 2 - u s ^ 2 ≤ Real.sqrt B * Real.sqrt (4 * A) := h2.trans h4
      _ = 2 * (Real.sqrt A * Real.sqrt B) := by rw [h5]; ring
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpath s
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, nsmul_eq_mul, ← hA] at hsum
  rw [div_add' _ _ _ hL.ne', le_div_iff₀ hL]
  linarith

/-! ### Rectangles of indices -/

private lemma path_sq (h : ℕ → ℝ) {m i j : ℕ} (hi : i < m) (hj : j < m) :
    (h j - h i) ^ 2 ≤ m * ∑ k ∈ Finset.range (m - 1), (h (k + 1) - h k) ^ 2 := by
  wlog hij : i ≤ j generalizing i j
  · have := this hj hi (le_of_not_ge hij)
    linarith [show (h j - h i) ^ 2 = (h i - h j) ^ 2 by ring]
  have htel : h j - h i = ∑ k ∈ Finset.Ico i j, (h (k + 1) - h k) := by
    rw [Finset.sum_Ico_eq_sub _ hij, Finset.sum_range_sub, Finset.sum_range_sub]
    ring
  rw [htel]
  refine (sq_sum_card _ _).trans ?_
  rw [Nat.card_Ico]
  refine mul_le_mul (by exact_mod_cast (by omega : j - i ≤ m))
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  intro k hk
  simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
  omega

/-- The sum of the squared differences over all pairs of points of a rectangle. -/
private lemma rect_pairs (g : ℕ → ℕ → ℝ) {m₁ m₂ : ℕ} (h12 : m₁ ≤ 8 * m₂) (h21 : m₂ ≤ 8 * m₁) :
    ∑ x ∈ Finset.range m₁ ×ˢ Finset.range m₂, ∑ y ∈ Finset.range m₁ ×ˢ Finset.range m₂,
        (g y.1 y.2 - g x.1 x.2) ^ 2 ≤
      16 * ((m₁ : ℝ) * m₂) ^ 2 *
        ((∑ k ∈ Finset.range (m₁ - 1) ×ˢ Finset.range m₂, (g (k.1 + 1) k.2 - g k.1 k.2) ^ 2) +
          ∑ k ∈ Finset.range m₁ ×ˢ Finset.range (m₂ - 1), (g k.1 (k.2 + 1) - g k.1 k.2) ^ 2) := by
  set R : ℕ → ℝ := fun j => ∑ k ∈ Finset.range (m₁ - 1), (g (k + 1) j - g k j) ^ 2 with hRdef
  set V : ℕ → ℝ := fun i => ∑ k ∈ Finset.range (m₂ - 1), (g i (k + 1) - g i k) ^ 2 with hVdef
  have hR : ∑ k ∈ Finset.range (m₁ - 1) ×ˢ Finset.range m₂, (g (k.1 + 1) k.2 - g k.1 k.2) ^ 2 =
      ∑ j ∈ Finset.range m₂, R j := by rw [Finset.sum_product_right]
  have hV : ∑ k ∈ Finset.range m₁ ×ˢ Finset.range (m₂ - 1), (g k.1 (k.2 + 1) - g k.1 k.2) ^ 2 =
      ∑ i ∈ Finset.range m₁, V i := by rw [Finset.sum_product]
  have hb : ∀ x ∈ Finset.range m₁ ×ˢ Finset.range m₂, ∀ y ∈ Finset.range m₁ ×ˢ Finset.range m₂,
      (g y.1 y.2 - g x.1 x.2) ^ 2 ≤ 2 * m₁ * R x.2 + 2 * m₂ * V y.1 := by
    intro x hx y hy
    simp only [Finset.mem_product, Finset.mem_range] at hx hy
    have a := path_sq (fun i => g i x.2) hx.1 hy.1
    have b := path_sq (fun j => g y.1 j) hx.2 hy.2
    simp only [hRdef, hVdef]
    nlinarith [sq_nonneg (g y.1 x.2 - g x.1 x.2 - (g y.1 y.2 - g y.1 x.2))]
  have e1 : ∑ x ∈ Finset.range m₁ ×ˢ Finset.range m₂, R x.2 = m₁ * ∑ j ∈ Finset.range m₂, R j := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e2 : ∑ x ∈ Finset.range m₁ ×ˢ Finset.range m₂, V x.1 = m₂ * ∑ i ∈ Finset.range m₁, V i := by
    rw [Finset.sum_product, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hb x hx y hy).trans ?_
  have hsum : ∑ x ∈ Finset.range m₁ ×ˢ Finset.range m₂, ∑ y ∈ Finset.range m₁ ×ˢ Finset.range m₂,
      (2 * (m₁ : ℝ) * R x.2 + 2 * m₂ * V y.1) =
      2 * ((m₁ : ℝ) * m₂) * (((m₁ : ℝ) ^ 2 * ∑ j ∈ Finset.range m₂, R j) +
        (m₂ : ℝ) ^ 2 * ∑ i ∈ Finset.range m₁, V i) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, e1, e2]
    push_cast
    ring
  rw [hsum, hR, hV]
  have hR0 : 0 ≤ ∑ j ∈ Finset.range m₂, R j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV0 : 0 ≤ ∑ i ∈ Finset.range m₁, V i :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have c1 : (m₁ : ℝ) ^ 2 ≤ 8 * ((m₁ : ℝ) * m₂) := by
    have : (m₁ : ℝ) ≤ 8 * m₂ := by exact_mod_cast h12
    nlinarith [(Nat.cast_nonneg m₁ : (0 : ℝ) ≤ m₁)]
  have c2 : (m₂ : ℝ) ^ 2 ≤ 8 * ((m₁ : ℝ) * m₂) := by
    have : (m₂ : ℝ) ≤ 8 * m₁ := by exact_mod_cast h21
    nlinarith [(Nat.cast_nonneg m₂ : (0 : ℝ) ≤ m₂)]
  have h := add_le_add (mul_le_mul_of_nonneg_right c1 hR0) (mul_le_mul_of_nonneg_right c2 hV0)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * ((m₁ : ℝ) * m₂) by positivity)
  exact h'.trans_eq (by ring)

/-- The Poincaré inequality on a rectangle of indices with one vanishing weighted mean. -/
private lemma rect_weighted (g χ : ℕ → ℕ → ℝ) {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    (h12 : m₁ ≤ 8 * m₂) (h21 : m₂ ≤ 8 * m₁) {c : ℝ} (hc : 0 < c)
    (hχ : ∀ i j, 0 ≤ χ i j ∧ χ i j ≤ 1)
    (hW : c * (m₁ * m₂) ≤ ∑ x ∈ Finset.range m₁ ×ˢ Finset.range m₂, χ x.1 x.2)
    (h0 : ∑ x ∈ Finset.range m₁ ×ˢ Finset.range m₂, χ x.1 x.2 * g x.1 x.2 = 0) :
    ∑ x ∈ Finset.range m₁ ×ˢ Finset.range m₂, g x.1 x.2 ^ 2 ≤ 16 / c * (m₁ * m₂) *
      ((∑ k ∈ Finset.range (m₁ - 1) ×ˢ Finset.range m₂, (g (k.1 + 1) k.2 - g k.1 k.2) ^ 2) +
        ∑ k ∈ Finset.range m₁ ×ˢ Finset.range (m₂ - 1), (g k.1 (k.2 + 1) - g k.1 k.2) ^ 2) := by
  have hp := rect_pairs g h12 h21
  set P := Finset.range m₁ ×ˢ Finset.range m₂ with hP
  set E := (∑ k ∈ Finset.range (m₁ - 1) ×ˢ Finset.range m₂, (g (k.1 + 1) k.2 - g k.1 k.2) ^ 2) +
    ∑ k ∈ Finset.range m₁ ×ˢ Finset.range (m₂ - 1), (g k.1 (k.2 + 1) - g k.1 k.2) ^ 2 with hE
  set W := ∑ x ∈ P, χ x.1 x.2 with hWdef
  have hm : (0 : ℝ) < (m₁ : ℝ) * m₂ := by
    have a : (0 : ℝ) < m₁ := by exact_mod_cast h1
    have b : (0 : ℝ) < m₂ := by exact_mod_cast h2
    positivity
  have hW0 : 0 < W := lt_of_lt_of_le (mul_pos hc hm) hW
  have hx : ∀ x ∈ P, W * g x.1 x.2 ^ 2 ≤ ∑ y ∈ P, (g y.1 y.2 - g x.1 x.2) ^ 2 := by
    intro x _
    have e : W * g x.1 x.2 = ∑ y ∈ P, χ y.1 y.2 * (g x.1 x.2 - g y.1 y.2) := by
      simp only [mul_sub, Finset.sum_sub_distrib, h0, sub_zero, ← Finset.sum_mul, ← hWdef]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun y => χ y.1 y.2)
      (fun y => g x.1 x.2 - g y.1 y.2)
    rw [← e] at hcs
    have hχ2 : ∑ y ∈ P, χ y.1 y.2 ^ 2 ≤ W := Finset.sum_le_sum fun y _ => by
      have := hχ y.1 y.2
      nlinarith
    have hS : ∑ y ∈ P, (g x.1 x.2 - g y.1 y.2) ^ 2 = ∑ y ∈ P, (g y.1 y.2 - g x.1 x.2) ^ 2 :=
      Finset.sum_congr rfl fun y _ => by ring
    rw [hS] at hcs
    have h := hcs.trans (mul_le_mul_of_nonneg_right hχ2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h' : W * (W * g x.1 x.2 ^ 2) ≤ W * ∑ y ∈ P, (g y.1 y.2 - g x.1 x.2) ^ 2 := by
      refine le_trans (le_of_eq ?_) h
      ring
    exact le_of_mul_le_mul_left h' hW0
  have hsum : W * ∑ x ∈ P, g x.1 x.2 ^ 2 ≤ 16 * ((m₁ : ℝ) * m₂) ^ 2 * E := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hx).trans hp
  have hsq : 0 ≤ ∑ x ∈ P, g x.1 x.2 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 := (mul_le_mul_of_nonneg_right hW hsq).trans hsum
  have h4 : c * ∑ x ∈ P, g x.1 x.2 ^ 2 ≤ 16 * ((m₁ : ℝ) * m₂) * E := by
    refine le_of_mul_le_mul_left ?_ hm
    calc (m₁ : ℝ) * m₂ * (c * ∑ x ∈ P, g x.1 x.2 ^ 2)
        = c * (m₁ * m₂) * ∑ x ∈ P, g x.1 x.2 ^ 2 := by ring
      _ ≤ 16 * ((m₁ : ℝ) * m₂) ^ 2 * E := h3
      _ = (m₁ : ℝ) * m₂ * (16 * ((m₁ : ℝ) * m₂) * E) := by ring
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-! ### Dyadic flows from a point of a rectangle -/

/-- The mean over an interval through the differences of consecutive values. -/
private lemma mean_rep (h : ℕ → ℝ) {m t s : ℕ} (hs : 0 < s) (ht : t + s ≤ m) :
    (∑ y ∈ Finset.Ico t (t + s), h y) / s = h 0 + ∑ k ∈ Finset.range (m - 1),
      (((Finset.Ico t (t + s)).filter fun y => k < y).card : ℝ) / s * (h (k + 1) - h k) := by
  have hy : ∀ y ∈ Finset.Ico t (t + s),
      h y = h 0 + ∑ k ∈ Finset.range (m - 1), if k < y then h (k + 1) - h k else 0 := by
    intro y hy
    rw [Finset.mem_Ico] at hy
    have e : (Finset.range (m - 1)).filter (fun k => k < y) = Finset.range y := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, e, Finset.sum_range_sub]
    ring
  have e : ∀ k, (∑ y ∈ Finset.Ico t (t + s), if k < y then h (k + 1) - h k else 0) =
      (((Finset.Ico t (t + s)).filter fun y => k < y).card : ℝ) * (h (k + 1) - h k) := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.ne'
  rw [Finset.sum_congr rfl hy, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    Finset.sum_comm]
  simp only [e]
  rw [add_tsub_cancel_left, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hs', Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The difference of the two weights of nested intervals lives on the larger one. -/
private lemma weight_diff {t s t' s' k : ℕ} (hs : 0 < s) (hs' : 0 < s') (h1 : t' ≤ t)
    (h2 : t + s ≤ t' + s') :
    |(((Finset.Ico t' (t' + s')).filter fun y => k < y).card : ℝ) / s' -
        (((Finset.Ico t (t + s)).filter fun y => k < y).card : ℝ) / s| ≤
      if k ∈ Finset.Ico t' (t' + s') then 1 else 0 := by
  have hw : ∀ a b : ℕ, 0 < b →
      0 ≤ (((Finset.Ico a (a + b)).filter fun y => k < y).card : ℝ) / b ∧
        (((Finset.Ico a (a + b)).filter fun y => k < y).card : ℝ) / b ≤ 1 := by
    intro a b hb
    have hc : ((Finset.Ico a (a + b)).filter fun y => k < y).card ≤ b :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact ⟨by positivity, (div_le_one (Nat.cast_pos.2 hb)).2 (by exact_mod_cast hc)⟩
  split_ifs with hk
  · have a := hw t' s' hs'
    have b := hw t s hs
    rw [abs_sub_le_iff]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    rcases hk with hk | hk
    · have e : ∀ a b : ℕ, t' ≤ a → (Finset.Ico a (a + b)).filter (fun y => k < y) =
          Finset.Ico a (a + b) := fun a b ha => Finset.filter_true_of_mem fun y hy => by
        rw [Finset.mem_Ico] at hy
        omega
      rw [e t' s' le_rfl, e t s h1]
      simp [hs.ne', hs'.ne']
    · have e : ∀ a b : ℕ, a + b ≤ t' + s' → (Finset.Ico a (a + b)).filter (fun y => k < y) =
          ∅ := fun a b ha => Finset.filter_false_of_mem fun y hy => by
        rw [Finset.mem_Ico] at hy
        omega
      rw [e t' s' le_rfl, e t s h2]
      simp

/-- The difference of the means over two rectangles as a pairing of flows with differences. -/
private lemma rect_mean_step (g : ℕ → ℕ → ℝ) {m₁ m₂ a s b r a' s' b' r' : ℕ}
    (hs : 0 < s) (hr : 0 < r) (hs' : 0 < s') (hr' : 0 < r')
    (h1 : a + s ≤ m₁) (h2 : b + r ≤ m₂) (h1' : a' + s' ≤ m₁) (h2' : b' + r' ≤ m₂) :
    (∑ x ∈ Finset.Ico a' (a' + s'), ∑ y ∈ Finset.Ico b' (b' + r'), g x y) / (s' * r') -
        (∑ x ∈ Finset.Ico a (a + s), ∑ y ∈ Finset.Ico b (b + r), g x y) / (s * r) =
      (∑ k ∈ Finset.range (m₁ - 1) ×ˢ Finset.range m₂,
        ((((Finset.Ico a' (a' + s')).filter fun y => k.1 < y).card : ℝ) / s' -
            (((Finset.Ico a (a + s)).filter fun y => k.1 < y).card : ℝ) / s) *
          (if k.2 ∈ Finset.Ico b' (b' + r') then (r' : ℝ)⁻¹ else 0) *
          (g (k.1 + 1) k.2 - g k.1 k.2)) +
      ∑ k ∈ Finset.range m₁ ×ˢ Finset.range (m₂ - 1),
        (if k.1 ∈ Finset.Ico a (a + s) then (s : ℝ)⁻¹ else 0) *
          ((((Finset.Ico b' (b' + r')).filter fun y => k.2 < y).card : ℝ) / r' -
            (((Finset.Ico b (b + r)).filter fun y => k.2 < y).card : ℝ) / r) *
          (g k.1 (k.2 + 1) - g k.1 k.2) := by
  set θ₁ : ℕ → ℝ := fun k => (((Finset.Ico a' (a' + s')).filter fun y => k < y).card : ℝ) / s' -
    (((Finset.Ico a (a + s)).filter fun y => k < y).card : ℝ) / s with hθ₁
  set θ₂ : ℕ → ℝ := fun k => (((Finset.Ico b' (b' + r')).filter fun y => k < y).card : ℝ) / r' -
    (((Finset.Ico b (b + r)).filter fun y => k < y).card : ℝ) / r with hθ₂
  have r1 : ∀ y, (∑ x ∈ Finset.Ico a' (a' + s'), g x y) / s' -
      (∑ x ∈ Finset.Ico a (a + s), g x y) / s =
      ∑ k ∈ Finset.range (m₁ - 1), θ₁ k * (g (k + 1) y - g k y) := by
    intro y
    rw [mean_rep (fun x => g x y) hs' h1', mean_rep (fun x => g x y) hs h1,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hθ₁]; ring
  have r2 : ∀ x, (∑ y ∈ Finset.Ico b' (b' + r'), g x y) / r' -
      (∑ y ∈ Finset.Ico b (b + r), g x y) / r =
      ∑ k ∈ Finset.range (m₂ - 1), θ₂ k * (g x (k + 1) - g x k) := by
    intro x
    rw [mean_rep (fun y => g x y) hr' h2', mean_rep (fun y => g x y) hr h2,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hθ₂]; ring
  have p1 : ∑ k ∈ Finset.range (m₁ - 1) ×ˢ Finset.range m₂,
      θ₁ k.1 * (if k.2 ∈ Finset.Ico b' (b' + r') then (r' : ℝ)⁻¹ else 0) *
        (g (k.1 + 1) k.2 - g k.1 k.2) =
      (∑ y ∈ Finset.Ico b' (b' + r'), ((∑ x ∈ Finset.Ico a' (a' + s'), g x y) / s' -
        (∑ x ∈ Finset.Ico a (a + s), g x y) / s)) / r' := by
    have hsub : Finset.Ico b' (b' + r') ⊆ Finset.range m₂ := fun y hy => by
      rw [Finset.mem_Ico] at hy
      rw [Finset.mem_range]
      omega
    have e : ∀ y, (∑ k ∈ Finset.range (m₁ - 1),
        θ₁ k * (if y ∈ Finset.Ico b' (b' + r') then (r' : ℝ)⁻¹ else 0) * (g (k + 1) y - g k y)) =
        if y ∈ Finset.Ico b' (b' + r') then
          (∑ k ∈ Finset.range (m₁ - 1), θ₁ k * (g (k + 1) y - g k y)) / r' else 0 := by
      intro y
      split_ifs
      · rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
      · simp
    rw [Finset.sum_product_right]
    simp only [e, r1]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, ← Finset.sum_div]
  have p2 : ∑ k ∈ Finset.range m₁ ×ˢ Finset.range (m₂ - 1),
      (if k.1 ∈ Finset.Ico a (a + s) then (s : ℝ)⁻¹ else 0) * θ₂ k.2 *
        (g k.1 (k.2 + 1) - g k.1 k.2) =
      (∑ x ∈ Finset.Ico a (a + s), ((∑ y ∈ Finset.Ico b' (b' + r'), g x y) / r' -
        (∑ y ∈ Finset.Ico b (b + r), g x y) / r)) / s := by
    have hsub : Finset.Ico a (a + s) ⊆ Finset.range m₁ := fun x hx => by
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_range]
      omega
    have e : ∀ x, (∑ k ∈ Finset.range (m₂ - 1),
        (if x ∈ Finset.Ico a (a + s) then (s : ℝ)⁻¹ else 0) * θ₂ k * (g x (k + 1) - g x k)) =
        if x ∈ Finset.Ico a (a + s) then
          (∑ k ∈ Finset.range (m₂ - 1), θ₂ k * (g x (k + 1) - g x k)) / s else 0 := by
      intro x
      split_ifs
      · rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
      · simp
    rw [Finset.sum_product]
    simp only [e, r2]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, ← Finset.sum_div]
  change _ = (∑ k ∈ Finset.range (m₁ - 1) ×ˢ Finset.range m₂,
      θ₁ k.1 * (if k.2 ∈ Finset.Ico b' (b' + r') then (r' : ℝ)⁻¹ else 0) *
        (g (k.1 + 1) k.2 - g k.1 k.2)) +
    ∑ k ∈ Finset.range m₁ ×ˢ Finset.range (m₂ - 1),
      (if k.1 ∈ Finset.Ico a (a + s) then (s : ℝ)⁻¹ else 0) * θ₂ k.2 *
        (g k.1 (k.2 + 1) - g k.1 k.2)
  rw [p1, p2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_comm (s := Finset.Ico b' (b' + r')) (t := Finset.Ico a' (a' + s')),
    Finset.sum_comm (s := Finset.Ico b' (b' + r')) (t := Finset.Ico a (a + s))]
  have n1 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.ne'
  have n2 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have n3 : (s' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs'.ne'
  have n4 : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr'.ne'
  field_simp
  ring

/-- Flows of size `2^{-j}` on at most `4^{j+1}` bonds: the squared norm of their sum grows
linearly in the number of scales. -/
private lemma flow_sq {ι : Type*} [DecidableEq ι] (P : Finset ι) (θ : ℕ → ι → ℝ) {K : ℕ}
    (hθ : ∀ j < K, ∃ S : Finset ι, S.card ≤ 4 ^ (j + 1) ∧
      ∀ e, |θ j e| ≤ if e ∈ S then 8 * (1 / 2 : ℝ) ^ j else 0) :
    ∑ e ∈ P, (∑ j ∈ Finset.range K, θ j e) ^ 2 ≤ 768 * K := by
  have hsup : ∀ j < K, ∀ e, |θ j e| ≤ 8 * (1 / 2 : ℝ) ^ j := by
    intro j hj e
    obtain ⟨S, -, hS⟩ := hθ j hj
    refine (hS e).trans ?_
    split_ifs
    · exact le_rfl
    · positivity
  have hl1 : ∀ j < K, ∑ e ∈ P, |θ j e| ≤ 32 * (2 : ℝ) ^ j := by
    intro j hj
    obtain ⟨S, hcard, hS⟩ := hθ j hj
    refine (Finset.sum_le_sum fun e _ => hS e).trans ?_
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    have h1 : ((P ∩ S).card : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hcard
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    have e : (4 : ℝ) ^ j * (1 / 2) ^ j = 2 ^ j := by rw [← mul_pow]; norm_num
    rw [pow_succ, ← e]
    ring
  have hprod : ∀ n : ℕ, (8 * (1 / 2 : ℝ) ^ n) * (32 * 2 ^ n) = 256 := by
    intro n
    have e : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination 256 * e
  have main : ∀ n ≤ K, ∑ e ∈ P, (∑ j ∈ Finset.range n, θ j e) ^ 2 ≤ 768 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hnK : n < K := hn
      have hT : ∑ e ∈ P, |∑ j ∈ Finset.range n, θ j e| ≤ 32 * (2 : ℝ) ^ n := by
        refine (Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_comm]
        refine (Finset.sum_le_sum fun j hj => hl1 j ((Finset.mem_range.1 hj).trans hnK)).trans ?_
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        norm_num
      have hcross : ∑ e ∈ P, (∑ j ∈ Finset.range n, θ j e) * θ n e ≤ 256 := by
        refine le_trans (Finset.sum_le_sum fun e _ => ?_ : _ ≤ ∑ e ∈ P,
          (8 * (1 / 2 : ℝ) ^ n) * |∑ j ∈ Finset.range n, θ j e|) ?_
        · refine (le_abs_self _).trans ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hsup n hnK e) (abs_nonneg _)
        · rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq (hprod n)
      have hself : ∑ e ∈ P, θ n e ^ 2 ≤ 256 := by
        refine le_trans (Finset.sum_le_sum fun e _ => ?_ : _ ≤ ∑ e ∈ P,
          (8 * (1 / 2 : ℝ) ^ n) * |θ n e|) ?_
        · rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (hsup n hnK e) (abs_nonneg _)
        · rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left (hl1 n hnK) (by positivity)).trans_eq (hprod n)
      have e : ∑ e ∈ P, (∑ j ∈ Finset.range (n + 1), θ j e) ^ 2 =
          (∑ e ∈ P, (∑ j ∈ Finset.range n, θ j e) ^ 2) +
            (2 * ∑ e ∈ P, (∑ j ∈ Finset.range n, θ j e) * θ n e) + ∑ e ∈ P, θ n e ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by rw [Finset.sum_range_succ]; ring
      rw [e]
      have := ih (by omega)
      push_cast
      linarith
  exact main K le_rfl

/-- The value at one point differs from the mean of the rectangle by the energy times one
logarithm. -/
private lemma rect_point (g : ℕ → ℕ → ℝ) {m₁ m₂ q₁ q₂ : ℕ} (hq1 : q₁ < m₁) (hq2 : q₂ < m₂)
    (h12 : m₁ ≤ 8 * m₂) (h21 : m₂ ≤ 8 * m₁) :
    (g q₁ q₂ - (∑ x ∈ Finset.range m₁ ×ˢ Finset.range m₂, g x.1 x.2) / (m₁ * m₂)) ^ 2 ≤
      6144 * (1 + Real.log m₁) *
        ((∑ k ∈ Finset.range (m₁ - 1) ×ˢ Finset.range m₂, (g (k.1 + 1) k.2 - g k.1 k.2) ^ 2) +
          ∑ k ∈ Finset.range m₁ ×ˢ Finset.range (m₂ - 1), (g k.1 (k.2 + 1) - g k.1 k.2) ^ 2) := by
  set K := Nat.clog 2 (max m₁ m₂) with hK
  set s₁ : ℕ → ℕ := fun j => min (2 ^ j) m₁ with hs₁
  set s₂ : ℕ → ℕ := fun j => min (2 ^ j) m₂ with hs₂
  set t₁ : ℕ → ℕ := fun j => min q₁ (m₁ - s₁ j) with ht₁
  set t₂ : ℕ → ℕ := fun j => min q₂ (m₂ - s₂ j) with ht₂
  have hp : ∀ j : ℕ, 1 ≤ 2 ^ j := fun j => Nat.one_le_two_pow
  have pos1 : ∀ j, 0 < s₁ j := fun j => lt_min (hp j) (by omega)
  have pos2 : ∀ j, 0 < s₂ j := fun j => lt_min (hp j) (by omega)
  have fit1 : ∀ j, t₁ j + s₁ j ≤ m₁ := fun j => by
    have := min_le_right (2 ^ j) m₁
    simp only [ht₁, hs₁]
    omega
  have fit2 : ∀ j, t₂ j + s₂ j ≤ m₂ := fun j => by
    have := min_le_right (2 ^ j) m₂
    simp only [ht₂, hs₂]
    omega
  have nest1 : ∀ j, t₁ (j + 1) ≤ t₁ j ∧ t₁ j + s₁ j ≤ t₁ (j + 1) + s₁ (j + 1) := fun j => by
    have : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ j)
    simp only [ht₁, hs₁]
    omega
  have nest2 : ∀ j, t₂ (j + 1) ≤ t₂ j ∧ t₂ j + s₂ j ≤ t₂ (j + 1) + s₂ (j + 1) := fun j => by
    have : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ j)
    simp only [ht₂, hs₂]
    omega
  set M : ℕ → ℝ := fun j => (∑ x ∈ Finset.Ico (t₁ j) (t₁ j + s₁ j),
    ∑ y ∈ Finset.Ico (t₂ j) (t₂ j + s₂ j), g x y) / (s₁ j * s₂ j) with hM
  have M0 : M 0 = g q₁ q₂ := by
    have a : s₁ 0 = 1 := by simp only [hs₁, pow_zero]; omega
    have b : s₂ 0 = 1 := by simp only [hs₂, pow_zero]; omega
    have c : t₁ 0 = q₁ := by simp only [ht₁, a]; omega
    have d : t₂ 0 = q₂ := by simp only [ht₂, b]; omega
    simp [hM, a, b, c, d]
  have MK : M K = (∑ x ∈ Finset.range m₁ ×ˢ Finset.range m₂, g x.1 x.2) / (m₁ * m₂) := by
    have hmax : max m₁ m₂ ≤ 2 ^ K := Nat.le_pow_clog one_lt_two _
    have a : s₁ K = m₁ := by simp only [hs₁]; omega
    have b : s₂ K = m₂ := by simp only [hs₂]; omega
    have c : t₁ K = 0 := by simp only [ht₁, a]; omega
    have d : t₂ K = 0 := by simp only [ht₂, b]; omega
    simp only [hM, a, b, c, d, zero_add, Finset.sum_product, Finset.range_eq_Ico]
  set θh : ℕ → ℕ × ℕ → ℝ := fun j k =>
    ((((Finset.Ico (t₁ (j + 1)) (t₁ (j + 1) + s₁ (j + 1))).filter fun y => k.1 < y).card : ℝ) /
          s₁ (j + 1) -
        (((Finset.Ico (t₁ j) (t₁ j + s₁ j)).filter fun y => k.1 < y).card : ℝ) / s₁ j) *
      (if k.2 ∈ Finset.Ico (t₂ (j + 1)) (t₂ (j + 1) + s₂ (j + 1)) then (s₂ (j + 1) : ℝ)⁻¹
        else 0) with hθh
  set θv : ℕ → ℕ × ℕ → ℝ := fun j k =>
    (if k.1 ∈ Finset.Ico (t₁ j) (t₁ j + s₁ j) then (s₁ j : ℝ)⁻¹ else 0) *
      ((((Finset.Ico (t₂ (j + 1)) (t₂ (j + 1) + s₂ (j + 1))).filter fun y => k.2 < y).card : ℝ) /
          s₂ (j + 1) -
        (((Finset.Ico (t₂ j) (t₂ j + s₂ j)).filter fun y => k.2 < y).card : ℝ) / s₂ j) with hθv
  set Ph := Finset.range (m₁ - 1) ×ˢ Finset.range m₂ with hPh
  set Pv := Finset.range m₁ ×ˢ Finset.range (m₂ - 1) with hPv
  set Dh : ℕ × ℕ → ℝ := fun k => g (k.1 + 1) k.2 - g k.1 k.2 with hDh
  set Dv : ℕ × ℕ → ℝ := fun k => g k.1 (k.2 + 1) - g k.1 k.2 with hDv
  have hstep : ∀ j, M (j + 1) - M j = (∑ k ∈ Ph, θh j k * Dh k) + ∑ k ∈ Pv, θv j k * Dv k :=
    fun j => rect_mean_step g (pos1 j) (pos2 j) (pos1 (j + 1)) (pos2 (j + 1)) (fit1 j) (fit2 j)
      (fit1 (j + 1)) (fit2 (j + 1))
  have htel : M K - M 0 = (∑ k ∈ Ph, (∑ j ∈ Finset.range K, θh j k) * Dh k) +
      ∑ k ∈ Pv, (∑ j ∈ Finset.range K, θv j k) * Dv k := by
    rw [← Finset.sum_range_sub M K]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (t := Ph), Finset.sum_comm (t := Pv)]
  have hscale : ∀ j < K, ∀ n : ℕ, 2 ^ j ≤ 8 * n → (n : ℝ)⁻¹ ≤ 8 * (1 / 2 : ℝ) ^ j := by
    intro j _ n hn
    have hn0 : 0 < n := by have := hp j; omega
    have h : (2 : ℝ) ^ j ≤ 8 * n := by exact_mod_cast hn
    rw [one_div, inv_pow, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by exact_mod_cast hn0) (by positivity), one_mul]
    exact h
  have hbig : ∀ j < K, 2 ^ j ≤ 8 * s₁ j ∧ 2 ^ j ≤ 8 * s₂ j := by
    intro j hj
    have h : 2 ^ j < max m₁ m₂ := (Nat.lt_clog_iff_pow_lt one_lt_two).1 hj
    simp only [hs₁, hs₂]
    omega
  have hA : ∑ k ∈ Ph, (∑ j ∈ Finset.range K, θh j k) ^ 2 ≤ 768 * K := by
    refine flow_sq Ph θh fun j hj => ?_
    refine ⟨Finset.Ico (t₁ (j + 1)) (t₁ (j + 1) + s₁ (j + 1)) ×ˢ
      Finset.Ico (t₂ (j + 1)) (t₂ (j + 1) + s₂ (j + 1)), ?_, fun e => ?_⟩
    · rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico, add_tsub_cancel_left,
        add_tsub_cancel_left, show 4 ^ (j + 1) = 2 ^ (j + 1) * 2 ^ (j + 1) by
          rw [← mul_pow]; norm_num]
      exact Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _)
    · have hw := weight_diff (k := e.1) (pos1 j) (pos1 (j + 1)) (nest1 j).1 (nest1 j).2
      have hr : (s₂ (j + 1) : ℝ)⁻¹ ≤ 8 * (1 / 2 : ℝ) ^ j := by
        refine hscale j hj _ ?_
        have := (hbig j hj).2
        have := nest2 j
        omega
      simp only [hθh, Finset.mem_product]
      rw [abs_mul]
      by_cases he2 : e.2 ∈ Finset.Ico (t₂ (j + 1)) (t₂ (j + 1) + s₂ (j + 1))
      · rw [ite_eq_left he2, abs_of_nonneg (show (0 : ℝ) ≤ (s₂ (j + 1) : ℝ)⁻¹ by positivity)]
        by_cases he1 : e.1 ∈ Finset.Ico (t₁ (j + 1)) (t₁ (j + 1) + s₁ (j + 1))
        · rw [ite_eq_left he1] at hw
          rw [ite_eq_left ⟨he1, he2⟩]
          exact (mul_le_mul hw hr (inv_nonneg.2 (Nat.cast_nonneg _)) zero_le_one).trans_eq
            (one_mul _)
        · rw [ite_eq_right he1] at hw
          rw [ite_eq_right (fun h => he1 h.1)]
          exact mul_nonpos_of_nonpos_of_nonneg hw (inv_nonneg.2 (Nat.cast_nonneg _))
      · rw [ite_eq_right he2, abs_zero, mul_zero, ite_eq_right (fun h => he2 h.2)]
  have hB : ∑ k ∈ Pv, (∑ j ∈ Finset.range K, θv j k) ^ 2 ≤ 768 * K := by
    refine flow_sq Pv θv fun j hj => ?_
    refine ⟨Finset.Ico (t₁ j) (t₁ j + s₁ j) ×ˢ
      Finset.Ico (t₂ (j + 1)) (t₂ (j + 1) + s₂ (j + 1)), ?_, fun e => ?_⟩
    · rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico, add_tsub_cancel_left,
        add_tsub_cancel_left, show 4 ^ (j + 1) = 2 ^ (j + 1) * 2 ^ (j + 1) by
          rw [← mul_pow]; norm_num]
      exact Nat.mul_le_mul ((min_le_left _ _).trans (Nat.pow_le_pow_right two_pos j.le_succ))
        (min_le_left _ _)
    · have hw := weight_diff (k := e.2) (pos2 j) (pos2 (j + 1)) (nest2 j).1 (nest2 j).2
      have hr : (s₁ j : ℝ)⁻¹ ≤ 8 * (1 / 2 : ℝ) ^ j := hscale j hj _ (hbig j hj).1
      simp only [hθv, Finset.mem_product]
      rw [abs_mul]
      by_cases he1 : e.1 ∈ Finset.Ico (t₁ j) (t₁ j + s₁ j)
      · rw [ite_eq_left he1, abs_of_nonneg (show (0 : ℝ) ≤ (s₁ j : ℝ)⁻¹ by positivity)]
        by_cases he2 : e.2 ∈ Finset.Ico (t₂ (j + 1)) (t₂ (j + 1) + s₂ (j + 1))
        · rw [ite_eq_left he2] at hw
          rw [ite_eq_left ⟨he1, he2⟩]
          exact (mul_le_mul hr hw (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        · rw [ite_eq_right he2] at hw
          rw [ite_eq_right (fun h => he2 h.2)]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg _)) hw
      · rw [ite_eq_right he1, abs_zero, zero_mul, ite_eq_right (fun h => he1 h.1)]
  have hKle : (K : ℝ) ≤ 4 * (1 + Real.log m₁) := by
    have h1 : K ≤ Nat.clog 2 m₁ + 3 := by
      refine Nat.clog_le_of_le_pow ?_
      have := Nat.le_pow_clog one_lt_two m₁
      rw [pow_add]
      omega
    have hlog : 0 ≤ Real.log m₁ := Real.log_natCast_nonneg _
    have h2 : (Nat.clog 2 m₁ : ℝ) ≤ 1 + 2 * Real.log m₁ := by
      rcases le_or_gt m₁ 1 with h | h
      · rw [Nat.clog_of_right_le_one h]
        simp only [Nat.cast_zero]
        linarith
      · have h3 : 2 ^ (Nat.clog 2 m₁).pred < m₁ := Nat.pow_pred_clog_lt_self 2 h
        have h4 : 0 < Nat.clog 2 m₁ := Nat.clog_pos one_lt_two h
        have h5 : (2 : ℝ) ^ (Nat.clog 2 m₁ - 1) ≤ m₁ := by
          exact_mod_cast (Nat.pred_eq_sub_one ▸ h3).le
        have h6 := Real.log_le_log (by positivity) h5
        rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 m₁), Nat.cast_one] at h6
        have h7 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        have h8 : (1 : ℝ) ≤ Nat.clog 2 m₁ := by exact_mod_cast h4
        nlinarith
    have h9 : (K : ℝ) ≤ Nat.clog 2 m₁ + 3 := by exact_mod_cast h1
    linarith
  have hDh0 : 0 ≤ ∑ k ∈ Ph, Dh k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDv0 : 0 ≤ ∑ k ∈ Pv, Dv k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ca := (Finset.sum_mul_sq_le_sq_mul_sq Ph (fun k => ∑ j ∈ Finset.range K, θh j k) Dh).trans
    (mul_le_mul_of_nonneg_right hA hDh0)
  have cb := (Finset.sum_mul_sq_le_sq_mul_sq Pv (fun k => ∑ j ∈ Finset.range K, θv j k) Dv).trans
    (mul_le_mul_of_nonneg_right hB hDv0)
  rw [← M0, ← MK,
    show (M 0 - M K) ^ 2 = (M K - M 0) ^ 2 by ring, htel]
  change _ ≤ 6144 * (1 + Real.log m₁) * ((∑ k ∈ Ph, Dh k ^ 2) + ∑ k ∈ Pv, Dv k ^ 2)
  have hfin := mul_le_mul_of_nonneg_right hKle (add_nonneg hDh0 hDv0)
  nlinarith [sq_nonneg ((∑ k ∈ Ph, (∑ j ∈ Finset.range K, θh j k) * Dh k) -
    ∑ k ∈ Pv, (∑ j ∈ Finset.range K, θv j k) * Dv k)]

/-! ### From sites to indices -/

omit [NeZero N] in
private lemma box_sum (a : Site N) {m₁ m₂ : ℕ} (h1 : m₁ ≤ N) (h2 : m₂ ≤ N) (F : Site N → ℝ) :
    ∑ x ∈ latBox a m₁ m₂, F x = ∑ i ∈ Finset.range m₁ ×ˢ Finset.range m₂,
      F (a.1 + (i.1 : ZMod N), a.2 + (i.2 : ZMod N)) := by
  refine Finset.sum_image fun i hi j hj hij => ?_
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hi hj
  rw [Prod.mk.injEq, add_right_inj, add_right_inj] at hij
  have e1 := congrArg ZMod.val hij.1
  have e2 := congrArg ZMod.val hij.2
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e1 e2
  exact Prod.ext e1 e2

omit [NeZero N] in
/-- The energy of the bonds between consecutive indices is part of the energy inside the box. -/
private lemma box_energy (a : Site N) {m₁ m₂ : ℕ} (h1 : m₁ ≤ N) (h2 : m₂ ≤ N) (f : Site N → ℝ) :
    (∑ k ∈ Finset.range (m₁ - 1) ×ˢ Finset.range m₂,
          (f (a.1 + ((k.1 + 1 : ℕ) : ZMod N), a.2 + (k.2 : ZMod N)) -
            f (a.1 + (k.1 : ZMod N), a.2 + (k.2 : ZMod N))) ^ 2) +
        ∑ k ∈ Finset.range m₁ ×ˢ Finset.range (m₂ - 1),
          (f (a.1 + (k.1 : ZMod N), a.2 + ((k.2 + 1 : ℕ) : ZMod N)) -
            f (a.1 + (k.1 : ZMod N), a.2 + (k.2 : ZMod N))) ^ 2 ≤
      gradOn (latBox a m₁ m₂) f := by
  unfold gradOn
  rw [box_sum a h1 h2, Finset.sum_add_distrib]
  have key : ∀ (v : Site N) (w : ℕ × ℕ) (Q : Finset (ℕ × ℕ)),
      Q ⊆ Finset.range m₁ ×ˢ Finset.range m₂ →
      (∀ k ∈ Q, k + w ∈ Finset.range m₁ ×ˢ Finset.range m₂) →
      v = ((w.1 : ZMod N), (w.2 : ZMod N)) →
      ∑ k ∈ Q, (f (a.1 + ((k.1 + w.1 : ℕ) : ZMod N), a.2 + ((k.2 + w.2 : ℕ) : ZMod N)) -
          f (a.1 + (k.1 : ZMod N), a.2 + (k.2 : ZMod N))) ^ 2 ≤
        ∑ k ∈ Finset.range m₁ ×ˢ Finset.range m₂,
          if (a.1 + (k.1 : ZMod N), a.2 + (k.2 : ZMod N)) + v ∈ latBox a m₁ m₂ then
            (f ((a.1 + (k.1 : ZMod N), a.2 + (k.2 : ZMod N)) + v) -
              f (a.1 + (k.1 : ZMod N), a.2 + (k.2 : ZMod N))) ^ 2 else 0 := by
    intro v w Q hQ hQw hv
    have e : ∀ k : ℕ × ℕ, (a.1 + (k.1 : ZMod N), a.2 + (k.2 : ZMod N)) + v =
        (a.1 + ((k.1 + w.1 : ℕ) : ZMod N), a.2 + ((k.2 + w.2 : ℕ) : ZMod N)) := by
      intro k
      rw [hv, Prod.mk_add_mk, Nat.cast_add, Nat.cast_add, add_assoc, add_assoc]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hQ fun k _ _ => by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl)
    have hmem : (a.1 + (k.1 : ZMod N), a.2 + (k.2 : ZMod N)) + v ∈ latBox a m₁ m₂ := by
      rw [e]
      exact Finset.mem_image.2 ⟨k + w, hQw k hk, rfl⟩
    rw [ite_eq_left hmem, e]
  refine add_le_add ?_ ?_
  · have h := key (1, 0) (1, 0) (Finset.range (m₁ - 1) ×ˢ Finset.range m₂)
      (Finset.product_subset_product_left (Finset.range_subset_range.2 (Nat.sub_le _ _)))
      (fun k hk => by
        simp only [Finset.mem_product, Finset.mem_range, Prod.fst_add, Prod.snd_add] at hk ⊢
        omega)
      (by simp)
    simpa only [add_zero] using h
  · have h := key (0, 1) (0, 1) (Finset.range m₁ ×ˢ Finset.range (m₂ - 1))
      (Finset.product_subset_product_right (Finset.range_subset_range.2 (Nat.sub_le _ _)))
      (fun k hk => by
        simp only [Finset.mem_product, Finset.mem_range, Prod.fst_add, Prod.snd_add] at hk ⊢
        omega)
      (by simp)
    simpa only [add_zero] using h

private lemma gradOn_le_latGrad (S : Finset (Site N)) (f : Site N → ℝ) :
    gradOn S f ≤ latGrad f := by
  refine (Finset.sum_le_sum fun x _ => ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun x => by positivity)
  refine add_le_add ?_ ?_ <;> split_ifs
  exacts [le_rfl, sq_nonneg _, le_rfl, sq_nonneg _]

/-! ### The inequalities -/

/-- Summation by parts. -/
theorem latPair_latLap {h : ℝ} (hh : h ≠ 0) (f g : Site N → ℝ) :
    latPair h f (latLap h g) = ∑ x, ((f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
      (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x)) := by
  have h1 : latPair h f (latLap h g) =
      ∑ x, (f x * (2 * g x - g (x + (1, 0)) - g (x - (1, 0))) +
        f x * (2 * g x - g (x + (0, 1)) - g (x - (0, 1)))) := by
    unfold latPair latLap
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
    ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_step f g (1, 0),
    sum_step f g (0, 1)]

/-- `H^{3/4} ⊂ L⁴` in interpolated form (§45.2), on a periodic square of side at least one. -/
theorem lat_ladyzhenskaya : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * N → ∀ f : Site N → ℝ, h ^ 2 * ∑ x, f x ^ 4 ≤ C * latMass h f * latH1 h f := by
  refine ⟨4, by norm_num, fun N _ h hh _ hN f => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set A := ∑ x, f x ^ 2 with hA
  set B₁ := ∑ x : Site N, (f (x + (1, 0)) - f x) ^ 2 with hB₁
  set B₂ := ∑ x : Site N, (f (x + (0, 1)) - f x) ^ 2 with hB₂
  set R : ZMod N → ℝ := fun b => (∑ s, f (s, b) ^ 2) / N +
    2 * (Real.sqrt (∑ s, f (s, b) ^ 2) * Real.sqrt (∑ s, (f (s + 1, b) - f (s, b)) ^ 2)) with hR
  set V : ZMod N → ℝ := fun a => (∑ s, f (a, s) ^ 2) / N +
    2 * (Real.sqrt (∑ s, f (a, s) ^ 2) * Real.sqrt (∑ s, (f (a, s + 1) - f (a, s)) ^ 2)) with hV
  have hfR : ∀ x : Site N, f x ^ 2 ≤ R x.2 := fun x => cycle_sup (fun s => f (s, x.2)) x.1
  have hfV : ∀ x : Site N, f x ^ 2 ≤ V x.1 := fun x => cycle_sup (fun s => f (x.1, s)) x.2
  have h4 : ∑ x, f x ^ 4 ≤ (∑ a, V a) * ∑ b, R b := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rw [show f (a, b) ^ 4 = f (a, b) ^ 2 * f (a, b) ^ 2 by ring]
    exact mul_le_mul (hfV (a, b)) (hfR (a, b)) (sq_nonneg _)
      (le_trans (sq_nonneg _) (hfV (a, b)))
  have hsum : ∀ (P Q : ZMod N → ℝ) (p q : ℝ), (∀ i, 0 ≤ P i) → (∀ i, 0 ≤ Q i) →
      ∑ i, P i = p → ∑ i, Q i = q →
      ∑ i, (P i / N + 2 * (Real.sqrt (P i) * Real.sqrt (Q i))) ≤
        p / N + 2 * (Real.sqrt p * Real.sqrt q) := by
    intro P Q p q hP hQ hp hq
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hp]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (Real.sum_sqrt_mul_sqrt_le _ hP hQ).trans_eq (by rw [hp, hq])
  have hsumR : ∑ b, R b ≤ A / N + 2 * (Real.sqrt A * Real.sqrt B₁) := by
    refine hsum _ _ _ _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ ?_
    · rw [hA, Fintype.sum_prod_type_right]
    · rw [hB₁, Fintype.sum_prod_type_right]
      simp only [Prod.mk_add_mk, add_zero]
  have hsumV : ∑ a, V a ≤ A / N + 2 * (Real.sqrt A * Real.sqrt B₂) := by
    refine hsum _ _ _ _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ ?_
    · rw [hA, Fintype.sum_prod_type]
    · rw [hB₂, Fintype.sum_prod_type]
      simp only [Prod.mk_add_mk, add_zero]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB10 : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB20 : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : latGrad f = B₁ + B₂ := by rw [latGrad, Finset.sum_add_distrib]
  have hmass : latMass h f = h ^ 2 * A := rfl
  rw [latH1, hmass, hG]
  have hR0 : 0 ≤ ∑ b, R b := Finset.sum_nonneg fun b _ => by
    simp only [hR]
    positivity
  have hinv : (N : ℝ)⁻¹ ≤ h := (inv_le_iff_one_le_mul₀ hNpos).2 hN
  set α := Real.sqrt A with hα
  set β₁ := Real.sqrt B₁ with hβ₁
  set β₂ := Real.sqrt B₂ with hβ₂
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hβ10 : 0 ≤ β₁ := Real.sqrt_nonneg _
  have hβ20 : 0 ≤ β₂ := Real.sqrt_nonneg _
  have eA : A = α ^ 2 := (Real.sq_sqrt hA0).symm
  have eB1 : B₁ = β₁ ^ 2 := (Real.sq_sqrt hB10).symm
  have eB2 : B₂ = β₂ ^ 2 := (Real.sq_sqrt hB20).symm
  have hAN : A / N ≤ h * A := by
    rw [div_eq_mul_inv, mul_comm h]
    exact mul_le_mul_of_nonneg_left hinv hA0
  have h5 : ∑ x, f x ^ 4 ≤ (h * α ^ 2 + 2 * (α * β₂)) * (h * α ^ 2 + 2 * (α * β₁)) := by
    rw [← eA]
    exact h4.trans (mul_le_mul (hsumV.trans (add_le_add hAN le_rfl))
      (hsumR.trans (add_le_add hAN le_rfl)) hR0 (by positivity))
  have h6 : (h * α ^ 2 + 2 * (α * β₂)) * (h * α ^ 2 + 2 * (α * β₁)) ≤
      4 * α ^ 2 * (h ^ 2 * α ^ 2 + β₁ ^ 2 + β₂ ^ 2) := by
    have h7 : (h * α + 2 * β₂) * (h * α + 2 * β₁) ≤ 4 * (h ^ 2 * α ^ 2 + β₁ ^ 2 + β₂ ^ 2) := by
      nlinarith [sq_nonneg (h * α + 2 * β₂ - (h * α + 2 * β₁)), sq_nonneg (h * α - 2 * β₁),
        sq_nonneg (h * α - 2 * β₂)]
    have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg α)
    calc _ = α ^ 2 * ((h * α + 2 * β₂) * (h * α + 2 * β₁)) := by ring
      _ ≤ α ^ 2 * (4 * (h ^ 2 * α ^ 2 + β₁ ^ 2 + β₂ ^ 2)) := h8
      _ = _ := by ring
  have h9 := mul_le_mul_of_nonneg_left (h5.trans h6) (sq_nonneg h)
  rw [eA, eB1, eB2]
  exact h9.trans_eq (by ring)

/-- The supremum is at most `C √(1 + log (1/h))` times the `H¹` norm (§47.2). -/
theorem lat_sup_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * N → ∀ (f : Site N → ℝ) (x : Site N),
      f x ^ 2 ≤ C * (1 + Real.log (1 / h)) * latH1 h f := by
  refine ⟨24576, by norm_num, fun N _ h hh h1 hN f x => ?_⟩
  set m := ⌈1 / h⌉₊ with hm
  have hm1 : 0 < m := Nat.ceil_pos.2 (by positivity)
  have hmN : m ≤ N := Nat.ceil_le.2 (by rw [div_le_iff₀ hh]; linarith [mul_comm h (N : ℝ)])
  have hmh : 1 / h ≤ m := Nat.le_ceil _
  have hinv : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
  have hm2 : (m : ℝ) ≤ 2 / h := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 / h by positivity)
    rw [← hm] at this
    have e : 2 / h = 1 / h + 1 / h := by ring
    rw [e]
    linarith
  set g : ℕ → ℕ → ℝ := fun i j => f (x.1 + (i : ZMod N), x.2 + (j : ZMod N)) with hg
  have hg0 : g 0 0 = f x := by simp [hg]
  have hpt := rect_point g (m₁ := m) (m₂ := m) hm1 hm1 (by omega) (by omega)
  have hE := (box_energy x hmN hmN f).trans (gradOn_le_latGrad _ f)
  have hmass : ∑ i ∈ Finset.range m ×ˢ Finset.range m, g i.1 i.2 ^ 2 ≤ ∑ y, f y ^ 2 := by
    rw [← box_sum x hmN hmN (fun y => f y ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg _
  have hcs := sq_sum_card (Finset.range m ×ˢ Finset.range m) (fun i => g i.1 i.2)
  rw [Finset.card_product, Finset.card_range, Nat.cast_mul] at hcs
  set S := ∑ i ∈ Finset.range m ×ˢ Finset.range m, g i.1 i.2 with hS
  set μ := S / ((m : ℝ) * m) with hμ
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have hF0 : 0 ≤ ∑ y, f y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmu : μ ^ 2 ≤ latMass h f := by
    have h2 : μ ^ 2 ≤ (∑ y, f y ^ 2) * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) := by
      have h3 := hcs.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
      rw [hμ, div_pow, div_le_iff₀ (by positivity)]
      refine h3.trans_eq ?_
      field_simp
    have h4 : (m : ℝ)⁻¹ ≤ h := by
      rw [inv_le_comm₀ hmr hh, inv_eq_one_div]
      exact hmh
    refine h2.trans ?_
    rw [latMass, mul_comm (h ^ 2), sq h]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h4 h4 (by positivity) hh.le) hF0
  have hlog : 1 + Real.log m ≤ 2 * (1 + Real.log (1 / h)) := by
    have h2 : Real.log m ≤ Real.log 2 + Real.log (1 / h) := by
      rw [← Real.log_mul two_ne_zero (by positivity), mul_one_div]
      exact Real.log_le_log hmr hm2
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h4 := Real.log_nonneg hinv
    linarith
  have hlog0 : 0 ≤ Real.log (1 / h) := Real.log_nonneg hinv
  have hG0 : 0 ≤ latGrad f := Finset.sum_nonneg fun _ _ => by positivity
  have hM0 : 0 ≤ latMass h f := mul_nonneg (sq_nonneg _) hF0
  have h5 : (f x - μ) ^ 2 ≤ 6144 * (2 * (1 + Real.log (1 / h))) * latGrad f := by
    rw [← hg0]
    refine hpt.trans ?_
    have h6 : 0 ≤ 1 + Real.log m := by
      have := Real.log_natCast_nonneg m
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (by norm_num)) hE
      (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  rw [latH1]
  have h7 : f x ^ 2 ≤ 2 * (f x - μ) ^ 2 + 2 * μ ^ 2 := by nlinarith [sq_nonneg (f x - 2 * μ)]
  nlinarith [mul_nonneg hlog0 hM0]

/-- The Poincaré inequality on a rectangle for functions with one vanishing weighted mean, §45.3:
the weight is between zero and one and has mean at least `c`. -/
theorem box_poincare (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (a : Site N)
    (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ N → m₂ ≤ N → m₁ ≤ 8 * m₂ → m₂ ≤ 8 * m₁ →
    ∀ χ f : Site N → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → c * (m₁ * m₂) ≤ ∑ x ∈ latBox a m₁ m₂, χ x →
      ∑ x ∈ latBox a m₁ m₂, χ x * f x = 0 →
      ∑ x ∈ latBox a m₁ m₂, f x ^ 2 ≤ C * (m₁ * m₂) * gradOn (latBox a m₁ m₂) f := by
  refine ⟨16 / c, by positivity, fun N _ a m₁ m₂ h1 h2 hN1 hN2 h12 h21 χ f hχ hW h0 => ?_⟩
  rw [box_sum a hN1 hN2] at hW h0 ⊢
  refine (rect_weighted (fun i j => f (a.1 + (i : ZMod N), a.2 + (j : ZMod N)))
    (fun i j => χ (a.1 + (i : ZMod N), a.2 + (j : ZMod N))) h1 h2 h12 h21 hc (fun _ _ => hχ _)
    hW h0).trans ?_
  exact mul_le_mul_of_nonneg_left (box_energy a hN1 hN2 f) (by positivity)

/-- The Poincaré inequality on a rectangle for functions with one zero, with the logarithmic loss of
one point in two dimensions (§47.2). -/
theorem box_pinned_poincare : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (a : Site N) (m₁ m₂ : ℕ),
    1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ N → m₂ ≤ N → m₁ ≤ 8 * m₂ → m₂ ≤ 8 * m₁ →
    ∀ f : Site N → ℝ, (∃ p ∈ latBox a m₁ m₂, f p = 0) →
      ∑ x ∈ latBox a m₁ m₂, f x ^ 2 ≤
        C * (m₁ * m₂) * (1 + Real.log m₁) * gradOn (latBox a m₁ m₂) f := by
  refine ⟨12320, by norm_num, fun N _ a m₁ m₂ h1 h2 hN1 hN2 h12 h21 f ⟨p, hp, hfp⟩ => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  simp only [Finset.mem_product, Finset.mem_range] at hq
  rw [box_sum a hN1 hN2]
  set g : ℕ → ℕ → ℝ := fun i j => f (a.1 + (i : ZMod N), a.2 + (j : ZMod N)) with hg
  have hgq : g q.1 q.2 = 0 := hfp
  have hpt := rect_point g hq.1 hq.2 h12 h21
  have hE := box_energy a hN1 hN2 f
  set P := Finset.range m₁ ×ˢ Finset.range m₂ with hP
  set μ := (∑ x ∈ P, g x.1 x.2) / ((m₁ : ℝ) * m₂) with hμ
  rw [hgq, zero_sub, neg_sq] at hpt
  have hm : (0 : ℝ) < (m₁ : ℝ) * m₂ := by
    have a : (0 : ℝ) < m₁ := by exact_mod_cast h1
    have b : (0 : ℝ) < m₂ := by exact_mod_cast h2
    positivity
  have hcard : (P.card : ℝ) = (m₁ : ℝ) * m₂ := by
    rw [hP, Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
  have hcent := rect_weighted (fun i j => g i j - μ) (fun _ _ => 1) h1 h2 h12 h21 one_pos
    (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, ← hP, hcard])
    (by
      simp only [one_mul]
      rw [← hP, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hμ]
      field_simp
      ring)
  simp only [sub_sub_sub_cancel_right] at hcent
  rw [← hP] at hcent
  have hsq : ∑ x ∈ P, g x.1 x.2 ^ 2 ≤
      (2 * ∑ x ∈ P, (g x.1 x.2 - μ) ^ 2) + 2 * ((m₁ : ℝ) * m₂) * μ ^ 2 := by
    have h := Finset.sum_le_sum fun x (_ : x ∈ P) =>
      show g x.1 x.2 ^ 2 ≤ 2 * (g x.1 x.2 - μ) ^ 2 + 2 * μ ^ 2 by
        nlinarith [sq_nonneg (g x.1 x.2 - 2 * μ)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard] at h
    exact h.trans_eq (by ring)
  have hlog : 0 ≤ Real.log m₁ := Real.log_natCast_nonneg _
  have hE0 : 0 ≤ gradOn (latBox a m₁ m₂) f := Finset.sum_nonneg fun _ _ => by
    refine add_nonneg ?_ ?_ <;> split_ifs
    exacts [sq_nonneg _, le_rfl, sq_nonneg _, le_rfl]
  have c1 : ∑ x ∈ P, (g x.1 x.2 - μ) ^ 2 ≤
      16 * ((m₁ : ℝ) * m₂) * gradOn (latBox a m₁ m₂) f := by
    refine hcent.trans ?_
    rw [div_one]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have c2 : μ ^ 2 ≤ 6144 * (1 + Real.log m₁) * gradOn (latBox a m₁ m₂) f :=
    hpt.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have c3 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ 2 * ((m₁ : ℝ) * m₂) by positivity)
  have c4 : 0 ≤ (m₁ : ℝ) * m₂ * gradOn (latBox a m₁ m₂) f * Real.log m₁ :=
    mul_nonneg (mul_nonneg hm.le hE0) hlog
  nlinarith

end AndersonEdge.Packet
