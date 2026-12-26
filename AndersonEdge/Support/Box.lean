module

public import AndersonEdge.Packet.Space
public import AndersonEdge.Form.Fields
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The lowest Dirichlet state of a square of the grid

The explicit product of cosines on a square of a periodic grid, its energy, and the spectral gap
above it. The gap is the quantitative form of the uniqueness up to sign of the free ground state
that §71.3 [ss:support:3] uses.
-/

@[expose] public section

open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- The square of `2 n + 1` sites per side with centre `p`. -/
def boxSet (p : Site N) (n : ℕ) : Set (Site N) := {x | torusDist x p ≤ n}

/-- The product of cosines on `boxSet p n`, zero outside, with sum of squares one. -/
def boxState (p : Site N) (n : ℕ) (x : Site N) : ℝ :=
  if torusDist x p ≤ n then Real.cos (Real.pi * (x.1 - p.1).valMinAbs / (2 * (n + 1))) *
    Real.cos (Real.pi * (x.2 - p.2).valMinAbs / (2 * (n + 1))) / (n + 1) else 0

/-- The lowest Dirichlet eigenvalue of `latLap h` on a square of `2 n + 1` sites per side. -/
def boxLow (h : ℝ) (n : ℕ) : ℝ := 8 / h ^ 2 * Real.sin (Real.pi / (4 * (n + 1))) ^ 2

/-- The distance of the two lowest Dirichlet eigenvalues. -/
def boxGap (h : ℝ) (n : ℕ) : ℝ :=
  4 / h ^ 2 * (Real.sin (Real.pi / (2 * (n + 1))) ^ 2 - Real.sin (Real.pi / (4 * (n + 1))) ^ 2)

/-! ### Coordinates of the square -/

/-- The periodic distance on a cycle is the modulus of the least representative. -/
private lemma box_cyclicDist (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · simp

/-- A site lies in the square if both of its offsets from the centre are at most `n`. -/
private lemma box_mem (p x : Site N) (n : ℕ) : torusDist x p ≤ n ↔
    (x.1 - p.1).valMinAbs.natAbs ≤ n ∧ (x.2 - p.2).valMinAbs.natAbs ≤ n := by
  rw [torusDist, box_cyclicDist, box_cyclicDist, max_le_iff]

/-- The state is the product of its two one-dimensional factors. -/
private lemma box_state_eq (p x : Site N) (n : ℕ) : boxState p n x =
    (if (x.1 - p.1).valMinAbs.natAbs ≤ n then
      Real.cos (Real.pi * (x.1 - p.1).valMinAbs / (2 * (n + 1))) else 0) *
    (if (x.2 - p.2).valMinAbs.natAbs ≤ n then
      Real.cos (Real.pi * (x.2 - p.2).valMinAbs / (2 * (n + 1))) else 0) / (n + 1) := by
  unfold boxState
  by_cases h1 : (x.1 - p.1).valMinAbs.natAbs ≤ n
  · by_cases h2 : (x.2 - p.2).valMinAbs.natAbs ≤ n
    · rw [ite_eq_left ((box_mem p x n).2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 ((box_mem p x n).1 h).2), ite_eq_right h2, mul_zero, zero_div]
  · rw [ite_eq_right (fun h => h1 ((box_mem p x n).1 h).1), ite_eq_right h1, zero_mul, zero_div]

/-- A sum over the torus in coordinates centred at `p`. -/
private lemma box_sites (p : Site N) (F : Site N → ℝ) :
    ∑ x, F x = ∑ a, ∑ b, F (p.1 + a, p.2 + b) := by
  rw [← Equiv.sum_comp (Equiv.addLeft p) F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.coe_addLeft, Prod.add_def]

/-! ### The segment -/

/-- Extension by zero off the segment of a function that vanishes at the two adjacent points. -/
private lemma box_ext {n : ℕ} (hn : 2 * n + 2 ≤ N) (φ : ℤ → ℝ) (h1 : φ (n + 1) = 0)
    (h2 : φ (-(n + 1)) = 0) (b : ℤ) (hb : b.natAbs ≤ n + 1) :
    (if (b : ZMod N).valMinAbs.natAbs ≤ n then φ (b : ZMod N).valMinAbs else 0) = φ b := by
  rcases hb.lt_or_eq with hb | hb
  · have e : (b : ZMod N).valMinAbs = b :=
      (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
    rw [e, ite_eq_left (by omega)]
  · have hm : ((n + 1 : ℕ) : ZMod N).valMinAbs = ((n + 1 : ℕ) : ℤ) :=
      ZMod.valMinAbs_natCast_of_le_half (by omega)
    have hb' : b = ((n + 1 : ℕ) : ℤ) ∨ b = -((n + 1 : ℕ) : ℤ) := by omega
    have e : (b : ZMod N).valMinAbs.natAbs = n + 1 := by
      rcases hb' with h | h
      · rw [h, Int.cast_natCast, hm, Int.natAbs_natCast]
      · rw [h, Int.cast_neg, Int.cast_natCast, ZMod.natAbs_valMinAbs_neg, hm, Int.natAbs_natCast]
    rw [ite_eq_right (by omega)]
    rcases hb' with h | h
    · rw [h, Nat.cast_add_one, h1]
    · rw [h, Nat.cast_add_one, h2]

/-- The two neighbours of a point of the segment. -/
private lemma box_step {n : ℕ} (hn : 2 * n + 2 ≤ N) (φ : ℤ → ℝ) (h1 : φ (n + 1) = 0)
    (h2 : φ (-(n + 1)) = 0) (t : ZMod N) (ht : t.valMinAbs.natAbs ≤ n) :
    (if (t + 1).valMinAbs.natAbs ≤ n then φ (t + 1).valMinAbs else 0) = φ (t.valMinAbs + 1) ∧
      (if (t - 1).valMinAbs.natAbs ≤ n then φ (t - 1).valMinAbs else 0) =
        φ (t.valMinAbs - 1) := by
  have e1 : t + 1 = ((t.valMinAbs + 1 : ℤ) : ZMod N) := by
    rw [Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs]
  have e2 : t - 1 = ((t.valMinAbs - 1 : ℤ) : ZMod N) := by
    rw [Int.cast_sub, Int.cast_one, ZMod.coe_valMinAbs]
  constructor
  · rw [e1]
    exact box_ext hn φ h1 h2 _ (by omega)
  · rw [e2]
    exact box_ext hn φ h1 h2 _ (by omega)

/-- The representative of the `i`-th point of the segment. -/
private lemma box_index {n : ℕ} (hn : 2 * n + 2 ≤ N) (i : Fin (2 * n + 1)) :
    ((((i : ℕ) - (n : ℤ) : ℤ) : ZMod N)).valMinAbs = ((i : ℕ) : ℤ) - n :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by have := i.isLt; constructor <;> omega⟩

omit [NeZero N] in
/-- Every point of the segment has an index. -/
private lemma box_surj {n : ℕ} (t : ZMod N) (ht : t.valMinAbs.natAbs ≤ n) :
    ∃ i : Fin (2 * n + 1), (((i : ℕ) - (n : ℤ) : ℤ) : ZMod N) = t := by
  refine ⟨⟨(t.valMinAbs + n).toNat, by omega⟩, ?_⟩
  have e : (((t.valMinAbs + n).toNat : ℕ) : ℤ) - n = t.valMinAbs := by omega
  simp only [e, ZMod.coe_valMinAbs]

/-- A sum over the cycle of a function that vanishes off the segment. -/
private lemma box_sum {n : ℕ} (hn : 2 * n + 2 ≤ N) (H : ZMod N → ℝ)
    (hH : ∀ t, ¬ t.valMinAbs.natAbs ≤ n → H t = 0) :
    ∑ t, H t = ∑ i : Fin (2 * n + 1), H (((i : ℕ) - (n : ℤ) : ℤ) : ZMod N) := by
  symm
  refine Fintype.sum_of_injective (fun i : Fin (2 * n + 1) => (((i : ℕ) - (n : ℤ) : ℤ) : ZMod N))
    ?_ _ H ?_ (fun _ => rfl)
  · intro i j hij
    have h := congrArg ZMod.valMinAbs hij
    simp only [box_index hn] at h
    exact Fin.ext (by omega)
  · intro t ht
    exact hH t fun h => ht (box_surj t h)

/-- The sum of the squares of the first sine wave on the segment. -/
private lemma box_sum_sin_sq (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), Real.sin (Real.pi * (i + 1) / (2 * (n + 1))) ^ 2 =
      n + 1 := by
  set θ : ℝ := Real.pi / (n + 1) with hθ
  have hm : (0 : ℝ) < n + 1 := by positivity
  have hθm : θ * (n + 1) = Real.pi := div_mul_cancel₀ _ hm.ne'
  have hs : 0 < Real.sin (θ / 2) := by
    have h1 : θ ≤ Real.pi := div_le_self Real.pi_pos.le (by simp)
    have h0 : 0 < θ := div_pos Real.pi_pos hm
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hfull : ∑ k ∈ Finset.range (2 * n + 1 + 1), Real.cos (θ * k) = 0 := by
    have e : ∀ k : ℕ, 2 * Real.sin (θ / 2) * Real.cos (θ * k) =
        Real.sin (θ * ((k + 1 : ℕ) : ℝ) - θ / 2) - Real.sin (θ * k - θ / 2) := by
      intro k
      have a : θ * ((k + 1 : ℕ) : ℝ) - θ / 2 = θ * k + θ / 2 := by push_cast; ring
      rw [a, Real.sin_add, Real.sin_sub]
      ring
    have h : 2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range (2 * n + 1 + 1), Real.cos (θ * k) = 0 := by
      rw [Finset.mul_sum]
      simp only [e]
      rw [Finset.sum_range_sub (fun k : ℕ => Real.sin (θ * k - θ / 2))]
      have a : θ * ((2 * n + 1 + 1 : ℕ) : ℝ) - θ / 2 = 2 * Real.pi - θ / 2 := by
        push_cast
        linear_combination 2 * hθm
      have b : θ * ((0 : ℕ) : ℝ) - θ / 2 = -(θ / 2) := by push_cast; ring
      rw [a, b, Real.sin_two_pi_sub, Real.sin_neg, sub_self]
    exact (mul_eq_zero.1 h).resolve_left (by positivity)
  have hcos : ∑ i ∈ Finset.range (2 * n + 1), Real.cos (θ * ((i + 1 : ℕ) : ℝ)) = -1 := by
    rw [Finset.sum_range_succ'] at hfull
    rw [Nat.cast_zero, mul_zero, Real.cos_zero] at hfull
    linarith
  have e : ∀ i : ℕ, Real.sin (Real.pi * (i + 1) / (2 * (n + 1))) ^ 2 =
      1 / 2 - Real.cos (θ * ((i + 1 : ℕ) : ℝ)) / 2 := by
    intro i
    rw [Real.sin_sq_eq_half_sub]
    have a : 2 * (Real.pi * (i + 1) / (2 * (n + 1))) = θ * ((i + 1 : ℕ) : ℝ) := by
      rw [hθ]
      push_cast
      field_simp
    rw [a]
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hcos, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The sum of the squares of the one-dimensional ground state. -/
private lemma box_norm {n : ℕ} (hn : 2 * n + 2 ≤ N) :
    ∑ t : ZMod N, (if t.valMinAbs.natAbs ≤ n then
      Real.cos (Real.pi * t.valMinAbs / (2 * (n + 1))) else 0) ^ 2 = n + 1 := by
  refine Eq.trans ?_ (box_sum_sin_sq n)
  rw [box_sum hn _ (fun t ht => by rw [ite_eq_right ht]; ring),
    ← Fin.sum_univ_eq_sum_range (fun i => Real.sin (Real.pi * (i + 1) / (2 * (n + 1))) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [box_index hn, ite_eq_left (by omega)]
  have a : Real.pi * (((i : ℕ) : ℤ) - n : ℤ) / (2 * (n + 1)) =
      Real.pi * ((i : ℕ) + 1) / (2 * (n + 1)) - Real.pi / 2 := by
    push_cast
    field_simp
    ring
  rw [a, Real.cos_sub_pi_div_two]

/-- The Poincaré inequality of the segment with the second eigenvalue, corrected along the ground
state. -/
private lemma box_line {n : ℕ} (hn : 2 * n + 2 ≤ N) (V : ZMod N → ℝ)
    (hV : ∀ t, ¬ t.valMinAbs.natAbs ≤ n → V t = 0) :
    (2 - 2 * Real.cos (Real.pi / (n + 1))) * (∑ t, V t ^ 2) -
      (2 - 2 * Real.cos (Real.pi / (n + 1)) -
          (2 - 2 * Real.cos (Real.pi / (2 * (n + 1))))) *
        (∑ t : ZMod N, (if t.valMinAbs.natAbs ≤ n then
          Real.cos (Real.pi * t.valMinAbs / (2 * (n + 1))) else 0) * V t) ^ 2 / (n + 1) ≤
      ∑ t, (V (t + 1) - V t) ^ 2 := by
  have hm : (0 : ℝ) < n + 1 := by positivity
  set θ : ℝ := Real.pi / (2 * (n + 1)) with hθ
  have hθ0 : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθm : θ * (2 * (n + 1)) = Real.pi := div_mul_cancel₀ _ (by positivity)
  have h2θ : Real.pi / (n + 1) = 2 * θ := by
    rw [hθ]
    field_simp
  rw [h2θ]
  -- the sine waves of the segment
  set F : Fin (2 * n + 1) → ZMod N → ℝ := fun j t => if t.valMinAbs.natAbs ≤ n then
    Real.sin (((j : ℕ) + 1) * θ * ((t.valMinAbs : ℝ) + (n + 1))) else 0 with hF
  set c : Fin (2 * n + 1) → ℝ := fun j => Real.cos (((j : ℕ) + 1) * θ) with hc
  have hang : ∀ j : Fin (2 * n + 1), 0 < ((j : ℕ) + 1) * θ ∧ ((j : ℕ) + 1) * θ < Real.pi := by
    intro j
    have h1 : (((j : ℕ) : ℝ) + 1) < 2 * (n + 1) := by
      have h : (j : ℕ) + 1 < 2 * (n + 1) := by have := j.isLt; omega
      exact_mod_cast h
    refine ⟨by positivity, ?_⟩
    calc (((j : ℕ) : ℝ) + 1) * θ < 2 * (n + 1) * θ := mul_lt_mul_of_pos_right h1 hθ0
      _ = Real.pi := by rw [mul_comm, hθm]
  have hFoff : ∀ j t, ¬ t.valMinAbs.natAbs ≤ n → F j t = 0 := fun j t h => ite_eq_right h
  have heig : ∀ j t, t.valMinAbs.natAbs ≤ n → F j (t + 1) + F j (t - 1) = 2 * c j * F j t := by
    intro j t ht
    set φ : ℤ → ℝ := fun a => Real.sin (((j : ℕ) + 1) * θ * ((a : ℝ) + (n + 1))) with hφ
    have z1 : φ (n + 1) = 0 := by
      have a : (((j : ℕ) : ℝ) + 1) * θ * ((((n : ℤ) + 1 : ℤ) : ℝ) + (n + 1)) =
          (((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast
        linear_combination (((j : ℕ) : ℝ) + 1) * hθm
      simp only [hφ]
      rw [a, Real.sin_nat_mul_pi]
    have z2 : φ (-(n + 1)) = 0 := by
      have a : (((j : ℕ) : ℝ) + 1) * θ * (((-((n : ℤ) + 1) : ℤ) : ℝ) + (n + 1)) = 0 := by
        push_cast
        ring
      simp only [hφ]
      rw [a, Real.sin_zero]
    obtain ⟨s1, s2⟩ := box_step hn φ z1 z2 t ht
    have s0 : F j t = φ t.valMinAbs := ite_eq_left ht
    have s1' : F j (t + 1) = φ (t.valMinAbs + 1) := s1
    have s2' : F j (t - 1) = φ (t.valMinAbs - 1) := s2
    rw [s0, s1', s2']
    have a1 : (((j : ℕ) : ℝ) + 1) * θ * (((t.valMinAbs + 1 : ℤ) : ℝ) + (n + 1)) =
        ((j : ℕ) + 1) * θ * ((t.valMinAbs : ℝ) + (n + 1)) + ((j : ℕ) + 1) * θ := by
      push_cast
      ring
    have a2 : (((j : ℕ) : ℝ) + 1) * θ * (((t.valMinAbs - 1 : ℤ) : ℝ) + (n + 1)) =
        ((j : ℕ) + 1) * θ * ((t.valMinAbs : ℝ) + (n + 1)) - ((j : ℕ) + 1) * θ := by
      push_cast
      ring
    simp only [hφ, hc]
    rw [a1, a2, Real.sin_add, Real.sin_sub]
    ring
  have hshift : ∀ (G : ZMod N → ℝ) (s : ZMod N), ∑ t, G (t + s) = ∑ t, G t := fun G s =>
    Equiv.sum_comp (Equiv.addRight s) G
  -- orthogonality
  have hsym : ∀ G K : ZMod N → ℝ, ∑ t, G t * (K (t + 1) + K (t - 1)) =
      ∑ t, (G (t + 1) + G (t - 1)) * K t := by
    intro G K
    have h1 := hshift (fun t => G (t - 1) * K t) 1
    have h2 := hshift (fun t => G t * K (t - 1)) 1
    simp only [add_sub_cancel_right] at h1 h2
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    rw [h1, ← h2, add_comm]
  have hmul : ∀ (j : Fin (2 * n + 1)) (G : ZMod N → ℝ),
      (∀ t, ¬ t.valMinAbs.natAbs ≤ n → G t = 0) →
      ∑ t, G t * (F j (t + 1) + F j (t - 1)) = 2 * c j * ∑ t, G t * F j t := by
    intro j G hG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.valMinAbs.natAbs ≤ n
    · rw [heig j t ht]
      ring
    · rw [hG t ht]
      ring
  have hortho : ∀ j k, j ≠ k → ∑ t, F j t * F k t = 0 := by
    intro j k hjk
    have hne : c k - c j ≠ 0 := by
      refine sub_ne_zero.2 fun h => hjk ?_
      have h' := Real.injOn_cos ⟨(hang k).1.le, (hang k).2.le⟩
        ⟨(hang j).1.le, (hang j).2.le⟩ h
      have h'' := mul_right_cancel₀ hθ0.ne' h'
      have h3 : (k : ℕ) = (j : ℕ) := by exact_mod_cast add_right_cancel h''
      exact Fin.ext h3.symm
    have h1 := hmul k (F j) (hFoff j)
    have h2 := hmul j (F k) (hFoff k)
    have h3 : ∑ t, (F j (t + 1) + F j (t - 1)) * F k t =
        ∑ t, F k t * (F j (t + 1) + F j (t - 1)) :=
      Finset.sum_congr rfl fun t _ => mul_comm _ _
    have h4 : ∑ t, F k t * F j t = ∑ t, F j t * F k t :=
      Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [hsym, h3, h2, h4] at h1
    have h5 : (c k - c j) * ∑ t, F j t * F k t = 0 := by linear_combination -(1 / 2 : ℝ) * h1
    exact (mul_eq_zero.1 h5).resolve_left hne
  -- the waves form a basis
  set ι : Fin (2 * n + 1) → ZMod N := fun i => (((i : ℕ) - (n : ℤ) : ℤ) : ZMod N) with hι
  set S : Fin (2 * n + 1) → ℝ := fun j => ∑ t, F j t * F j t with hS
  have hSpos : ∀ j, 0 < S j := by
    intro j
    refine Finset.sum_pos' (fun t _ => mul_self_nonneg _) ⟨ι 0, Finset.mem_univ _, ?_⟩
    have h0 : (ι 0).valMinAbs = -(n : ℤ) := by
      have h := box_index hn (0 : Fin (2 * n + 1))
      simpa only [hι, Fin.val_zero, Nat.cast_zero, zero_sub] using h
    have a : (((j : ℕ) : ℝ) + 1) * θ * (((-(n : ℤ) : ℤ) : ℝ) + (n + 1)) = ((j : ℕ) + 1) * θ := by
      push_cast
      ring
    have v : F j (ι 0) = Real.sin (((j : ℕ) + 1) * θ) := by
      simp only [hF]
      rw [h0, ite_eq_left (by omega), a]
    rw [v]
    have := Real.sin_pos_of_pos_of_lt_pi (hang j).1 (hang j).2
    positivity
  have hcomp : ∀ i i', ∑ j, F j (ι i) * (F j (ι i') / S j) = if i = i' then 1 else 0 := by
    have h : (Matrix.of fun j i => F j (ι i) / S j) * (Matrix.of fun i j => F j (ι i)) =
        (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) := by
      ext j k
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.of_apply, div_mul_eq_mul_div]
      rw [← Finset.sum_div, ← box_sum hn (fun t => F j t * F k t)
        (fun t ht => by rw [hFoff j t ht, zero_mul])]
      split_ifs with hjk
      · subst hjk
        exact div_self (hSpos j).ne'
      · rw [hortho j k hjk, zero_div]
    have h' := mul_eq_one_comm.mp h
    intro i i'
    have h'' := congrFun (congrFun h' i) i'
    rwa [Matrix.mul_apply, Matrix.one_apply] at h''
  set d : Fin (2 * n + 1) → ℝ := fun j => ∑ t, V t * F j t with hd
  have hexp : ∀ t, V t = ∑ j, d j / S j * F j t := by
    intro t
    by_cases ht : t.valMinAbs.natAbs ≤ n
    · obtain ⟨i, hi⟩ := box_surj t ht
      have hi' : ι i = t := hi
      rw [← hi']
      have e : ∀ j, d j / S j * F j (ι i) =
          ∑ i', V (ι i') * (F j (ι i) * (F j (ι i') / S j)) := by
        intro j
        have a : d j = ∑ i', V (ι i') * F j (ι i') :=
          box_sum hn (fun t => V t * F j t) (fun t ht => by rw [hV t ht, zero_mul])
        rw [a, Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i' _ => by ring
      simp only [e]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hcomp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    · rw [hV t ht]
      exact (Finset.sum_eq_zero fun j _ => by rw [hFoff j t ht, mul_zero]).symm
  have hpair : ∀ a : Fin (2 * n + 1) → ℝ, ∑ t, V t * ∑ j, a j * F j t = ∑ j, a j * d j := by
    intro a
    simp only [hd, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
  -- the two quadratic forms in the basis
  have hnorm : ∑ t, V t ^ 2 = ∑ j, d j / S j * d j :=
    calc ∑ t, V t ^ 2 = ∑ t, V t * ∑ j, d j / S j * F j t :=
          Finset.sum_congr rfl fun t _ => by rw [← hexp t, sq]
      _ = ∑ j, d j / S j * d j := hpair fun j => d j / S j
  have hparts : ∑ t, (V (t + 1) - V t) ^ 2 = ∑ t, V t * (2 * V t - (V (t + 1) + V (t - 1))) := by
    have h1 : ∑ t, V (t + 1) ^ 2 = ∑ t, V t ^ 2 := hshift (fun t => V t ^ 2) 1
    have h2 : ∑ t, V t * V (t - 1) = ∑ t, V t * V (t + 1) := by
      have h := hshift (fun t => V t * V (t - 1)) 1
      simp only [add_sub_cancel_right] at h
      rw [← h]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    have e1 : ∀ t, (V (t + 1) - V t) ^ 2 =
        V (t + 1) ^ 2 - 2 * (V t * V (t + 1)) + V t ^ 2 := fun t => by ring
    have e2 : ∀ t, V t * (2 * V t - (V (t + 1) + V (t - 1))) =
        2 * V t ^ 2 - V t * V (t + 1) - V t * V (t - 1) := fun t => by ring
    simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    ring
  have henergy : ∑ t, (V (t + 1) - V t) ^ 2 = ∑ j, (2 - 2 * c j) * (d j / S j) * d j := by
    rw [hparts, ← hpair fun j => (2 - 2 * c j) * (d j / S j)]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.valMinAbs.natAbs ≤ n
    · have key : 2 * V t - (V (t + 1) + V (t - 1)) =
          ∑ j, (2 - 2 * c j) * (d j / S j) * F j t := by
        rw [hexp t, hexp (t + 1), hexp (t - 1), Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination -(d j / S j) * heig j t ht
      rw [key]
    · rw [hV t ht, zero_mul, zero_mul]
  -- the ground state is the first wave
  have hg : ∀ t : ZMod N, (if t.valMinAbs.natAbs ≤ n then
      Real.cos (Real.pi * t.valMinAbs / (2 * (n + 1))) else 0) = F 0 t := by
    intro t
    by_cases ht : t.valMinAbs.natAbs ≤ n
    · have a : (((0 : Fin (2 * n + 1)) : ℕ) + 1 : ℝ) * θ * ((t.valMinAbs : ℝ) + (n + 1)) =
          Real.pi * t.valMinAbs / (2 * (n + 1)) + Real.pi / 2 := by
        rw [Fin.val_zero, Nat.cast_zero, hθ]
        field_simp
        ring
      simp only [hF, ite_eq_left ht]
      rw [a, Real.sin_add_pi_div_two]
    · rw [ite_eq_right ht, hFoff 0 t ht]
  have hS0 : S 0 = n + 1 :=
    calc S 0 = ∑ t : ZMod N, (if t.valMinAbs.natAbs ≤ n then
          Real.cos (Real.pi * t.valMinAbs / (2 * (n + 1))) else 0) ^ 2 :=
          Finset.sum_congr rfl fun t _ => by rw [hg t, sq]
      _ = n + 1 := box_norm hn
  have hd0 : ∑ t : ZMod N, (if t.valMinAbs.natAbs ≤ n then
      Real.cos (Real.pi * t.valMinAbs / (2 * (n + 1))) else 0) * V t = d 0 :=
    Finset.sum_congr rfl fun t _ => by rw [hg t, mul_comm]
  have hc0 : c 0 = Real.cos θ := by
    simp only [hc, Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
  have hcj : ∀ j : Fin (2 * n + 1), j ≠ 0 → c j ≤ Real.cos (2 * θ) := by
    intro j hj
    have h1 : 1 ≤ (j : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => hj (Fin.ext h)
    have h2 : (2 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by
      have : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (hang j).2.le
      (mul_le_mul_of_nonneg_right h2 hθ0.le)
  have hterm : ∀ j : Fin (2 * n + 1),
      (2 - 2 * Real.cos (2 * θ)) * (d j / S j * d j) -
        (if j = 0 then (2 - 2 * Real.cos (2 * θ) - (2 - 2 * Real.cos θ)) * (d j / S j * d j)
          else 0) ≤ (2 - 2 * c j) * (d j / S j) * d j := by
    intro j
    have h0 : 0 ≤ d j / S j * d j := by
      have a : d j / S j * d j = d j ^ 2 / S j := by ring
      rw [a]
      exact div_nonneg (sq_nonneg _) (hSpos j).le
    rw [mul_assoc (2 - 2 * c j)]
    split_ifs with hj
    · rw [hj, hc0]
      exact le_of_eq (by ring)
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (by linarith [hcj j hj]) h0
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ,
    ite_eq_left (Finset.mem_univ _), ← hnorm, ← henergy, hS0] at hsum
  rw [hd0]
  refine le_trans (le_of_eq ?_) hsum
  ring

/-! ### The square -/

/-- The two partial projections along a vector with sum of squares `m` against the full one. -/
private lemma box_bessel {α : Type*} [Fintype α] (g : α → ℝ) (W : α → α → ℝ) {m : ℝ}
    (hm : 0 < m) (hg : ∑ a, g a ^ 2 = m) :
    (∑ b, (∑ a, g a * W a b) ^ 2) + ∑ a, (∑ b, g b * W a b) ^ 2 ≤
      m * (∑ a, ∑ b, W a b ^ 2) + (∑ a, g a * ∑ b, g b * W a b) ^ 2 / m := by
  set A : α → ℝ := fun b => ∑ a, g a * W a b with hA
  set B : α → ℝ := fun a => ∑ b, g b * W a b with hB
  set C := ∑ a, g a * B a with hC
  have hC' : ∑ b, g b * A b = C := by
    simp only [hC, hA, hB, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hr : ∑ a, ∑ b, (W a b - g a * A b / m) ^ 2 =
      (∑ a, ∑ b, W a b ^ 2) - (∑ b, A b ^ 2) / m := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun a b => W a b ^ 2), Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ∀ a, (W a b - g a * A b / m) ^ 2 =
        W a b ^ 2 - 2 * A b / m * (g a * W a b) + (A b / m) ^ 2 * g a ^ 2 := fun a => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hg]
    have a : ∑ a, g a * W a b = A b := by simp only [hA]
    rw [a]
    field_simp
    ring
  have hcs : ∀ a, (B a - g a * C / m) ^ 2 ≤ m * ∑ b, (W a b - g a * A b / m) ^ 2 := by
    intro a
    have e : B a - g a * C / m = ∑ b, g b * (W a b - g a * A b / m) := by
      have e' : ∀ b, g b * (W a b - g a * A b / m) = g b * W a b - g a / m * (g b * A b) :=
        fun b => by ring
      simp only [e', Finset.sum_sub_distrib, ← Finset.mul_sum, hC']
      simp only [hB]
      ring
    rw [e, ← hg]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hl : ∑ a, (B a - g a * C / m) ^ 2 = (∑ a, B a ^ 2) - C ^ 2 / m := by
    have e : ∀ a, (B a - g a * C / m) ^ 2 =
        B a ^ 2 - 2 * C / m * (g a * B a) + (C / m) ^ 2 * g a ^ 2 := fun a => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hg, ← hC]
    field_simp
    ring
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hcs a
  rw [← Finset.mul_sum, hr, hl, mul_sub, mul_div_cancel₀ _ hm.ne'] at hsum
  linarith

/-- The lowest eigenvalue through the cosine of the step angle. -/
private lemma box_low_eq (h : ℝ) (n : ℕ) :
    boxLow h n = (4 - 4 * Real.cos (Real.pi / (2 * (n + 1)))) / h ^ 2 := by
  have a : 2 * (Real.pi / (4 * ((n : ℝ) + 1))) = Real.pi / (2 * (n + 1)) := by
    field_simp
    ring
  rw [boxLow, Real.sin_sq_eq_half_sub, a]
  ring

/-- The gap through the cosines of the two lowest angles. -/
private lemma box_gap_eq (h : ℝ) (n : ℕ) : boxGap h n =
    (2 - 2 * Real.cos (Real.pi / (n + 1)) -
      (2 - 2 * Real.cos (Real.pi / (2 * (n + 1))))) / h ^ 2 := by
  have a : 2 * (Real.pi / (4 * ((n : ℝ) + 1))) = Real.pi / (2 * (n + 1)) := by
    field_simp
    ring
  have b : 2 * (Real.pi / (2 * ((n : ℝ) + 1))) = Real.pi / (n + 1) := by
    field_simp
  rw [boxGap, Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub, a, b]
  ring

/-- The state is normalized and solves the Dirichlet equation on the square. -/
theorem boxState_spec {h : ℝ} (hh : 0 < h) (p : Site N) {n : ℕ} (hn : 2 * n + 2 ≤ N) :
    SuppIn (boxSet p n) (boxState p n) ∧ ∑ x, boxState p n x ^ 2 = 1 ∧
      (∀ x ∈ boxSet p n, latLap h (boxState p n) x = boxLow h n * boxState p n x) ∧
        latGrad (fun x => h⁻¹ * boxState p n x) = boxLow h n := by
  have hm : (0 : ℝ) < n + 1 := by positivity
  set g : ZMod N → ℝ := fun t => if t.valMinAbs.natAbs ≤ n then
    Real.cos (Real.pi * t.valMinAbs / (2 * (n + 1))) else 0 with hg
  have hu : ∀ x : Site N, boxState p n x = g (x.1 - p.1) * g (x.2 - p.2) / (n + 1) :=
    fun x => box_state_eq p x n
  have hsupp : SuppIn (boxSet p n) (boxState p n) := fun x hx => ite_eq_right hx
  have hsq : ∑ x, boxState p n x ^ 2 = 1 := by
    have hg2 : ∑ t, g t ^ 2 = n + 1 := box_norm hn
    have e : ∀ a b, boxState p n (p.1 + a, p.2 + b) ^ 2 =
        g a ^ 2 * g b ^ 2 / (n + 1) ^ 2 := by
      intro a b
      rw [hu]
      simp only [add_sub_cancel_left]
      rw [div_pow, mul_pow]
    rw [box_sites p]
    simp only [e, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, hg2]
    field_simp
  have heq : ∀ x ∈ boxSet p n, latLap h (boxState p n) x = boxLow h n * boxState p n x := by
    intro x hx
    obtain ⟨h1, h2⟩ := (box_mem p x n).1 hx
    have hstep : ∀ t : ZMod N, t.valMinAbs.natAbs ≤ n →
        g (t + 1) + g (t - 1) = 2 * Real.cos (Real.pi / (2 * (n + 1))) * g t := by
      intro t ht
      set φ : ℤ → ℝ := fun a => Real.cos (Real.pi * a / (2 * (n + 1))) with hφ
      have z1 : φ (n + 1) = 0 := by
        have a : Real.pi * (((n : ℤ) + 1 : ℤ) : ℝ) / (2 * (n + 1)) = Real.pi / 2 := by
          push_cast
          field_simp
        simp only [hφ]
        rw [a, Real.cos_pi_div_two]
      have z2 : φ (-(n + 1)) = 0 := by
        have a : Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) / (2 * (n + 1)) = -(Real.pi / 2) := by
          push_cast
          field_simp
        simp only [hφ]
        rw [a, Real.cos_neg, Real.cos_pi_div_two]
      obtain ⟨s1, s2⟩ := box_step hn φ z1 z2 t ht
      have s0 : g t = φ t.valMinAbs := ite_eq_left ht
      have s1' : g (t + 1) = φ (t.valMinAbs + 1) := s1
      have s2' : g (t - 1) = φ (t.valMinAbs - 1) := s2
      rw [s0, s1', s2']
      have a1 : Real.pi * ((t.valMinAbs + 1 : ℤ) : ℝ) / (2 * (n + 1)) =
          Real.pi * t.valMinAbs / (2 * (n + 1)) + Real.pi / (2 * (n + 1)) := by
        push_cast
        ring
      have a2 : Real.pi * ((t.valMinAbs - 1 : ℤ) : ℝ) / (2 * (n + 1)) =
          Real.pi * t.valMinAbs / (2 * (n + 1)) - Real.pi / (2 * (n + 1)) := by
        push_cast
        ring
      simp only [hφ]
      rw [a1, a2, Real.cos_add, Real.cos_sub]
      ring
    have q1 : x.1 + 1 - p.1 = x.1 - p.1 + 1 := by ring
    have q2 : x.2 + 1 - p.2 = x.2 - p.2 + 1 := by ring
    have q3 : x.1 - 1 - p.1 = x.1 - p.1 - 1 := by ring
    have q4 : x.2 - 1 - p.2 = x.2 - p.2 - 1 := by ring
    rw [latLap, box_low_eq]
    simp only [hu, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero,
      q1, q2, q3, q4]
    have s1 := hstep _ h1
    have s2 := hstep _ h2
    linear_combination (-(g (x.2 - p.2)) * (h ^ 2)⁻¹ * ((n : ℝ) + 1)⁻¹) * s1 +
      (-(g (x.1 - p.1)) * (h ^ 2)⁻¹ * ((n : ℝ) + 1)⁻¹) * s2
  refine ⟨hsupp, hsq, heq, ?_⟩
  have hgrad : latGrad (boxState p n) = h ^ 2 * boxLow h n := by
    have h1 := latPair_latLap hh.ne' (boxState p n) (boxState p n)
    have h2 : latPair h (boxState p n) (latLap h (boxState p n)) = h ^ 2 * boxLow h n := by
      have e : ∀ x, boxState p n x * latLap h (boxState p n) x =
          boxLow h n * boxState p n x ^ 2 := by
        intro x
        by_cases hx : x ∈ boxSet p n
        · rw [heq x hx]
          ring
        · rw [hsupp x hx]
          ring
      rw [latPair]
      simp only [e, ← Finset.mul_sum, hsq, mul_one]
    rw [← h2, h1, latGrad]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hscale : latGrad (fun x => h⁻¹ * boxState p n x) = h⁻¹ ^ 2 * latGrad (boxState p n) := by
    rw [latGrad, latGrad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hscale, hgrad]
  field_simp

/-- The two eigenvalues against those of the continuous square of half side `(n + 1) h`. -/
theorem boxLow_bounds {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) :
    Real.pi ^ 2 / (2 * ((n + 1) * h) ^ 2) * (1 - ((n : ℝ) + 1)⁻¹ ^ 2) ≤ boxLow h n ∧
      boxLow h n ≤ Real.pi ^ 2 / (2 * ((n + 1) * h) ^ 2) ∧
        Real.pi ^ 2 / (2 * ((n + 1) * h) ^ 2) ≤ boxGap h n := by
  set x : ℝ := Real.pi / (4 * (n + 1)) with hx
  have hm : (2 : ℝ) ≤ n + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hx0 : 0 < x := div_pos Real.pi_pos (by positivity)
  have hx1 : x ≤ 2 / 5 := by
    rw [hx, div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  have e0 : Real.pi ^ 2 / (2 * ((n + 1) * h) ^ 2) = 8 / h ^ 2 * x ^ 2 := by
    rw [hx]
    field_simp
    ring
  have e2 : Real.pi / (2 * ((n : ℝ) + 1)) = 2 * x := by
    rw [hx]
    field_simp
    ring
  have hs0 : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith [Real.pi_gt_three])
  have hsx : Real.sin x ≤ x := Real.sin_le hx0.le
  have hx2 : x ^ 2 ≤ 4 / 25 := by
    have := pow_le_pow_left₀ hx0.le hx1 2
    norm_num at this ⊢
    exact this
  have hlo : x ^ 2 * (1 - x ^ 2 / 3) ≤ Real.sin x ^ 2 := by
    have h6 : 0 ≤ 1 - x ^ 2 / 6 := by linarith
    have hl : x * (1 - x ^ 2 / 6) ≤ Real.sin x := by
      have a : x * (1 - x ^ 2 / 6) = x - x ^ 3 / 6 := by ring
      rw [a]
      exact (Real.sin_gt_sub_cube hx0).le
    calc x ^ 2 * (1 - x ^ 2 / 3) ≤ (x * (1 - x ^ 2 / 6)) ^ 2 := by
          nlinarith [sq_nonneg (x ^ 3)]
      _ ≤ Real.sin x ^ 2 := pow_le_pow_left₀ (mul_nonneg hx0.le h6) hl 2
  have hrel : x ^ 2 / 3 ≤ ((n : ℝ) + 1)⁻¹ ^ 2 := by
    have a : x = Real.pi / 4 * ((n : ℝ) + 1)⁻¹ := by
      rw [hx]
      field_simp
    have hpi : Real.pi ^ 2 ≤ 48 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [a, mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.2 hpi) (sq_nonneg (((n : ℝ) + 1)⁻¹))]
  have hlow : boxLow h n = 8 / h ^ 2 * Real.sin x ^ 2 := by rw [boxLow, ← hx]
  have h8 : (0 : ℝ) ≤ 8 / h ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, hlow, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hlo) h8
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
  · rw [e0, hlow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsx 2) h8
  · have hgap : boxGap h n = 4 / h ^ 2 * (3 * Real.sin x ^ 2 - 4 * Real.sin x ^ 4) := by
      rw [boxGap, ← hx, e2, Real.sin_two_mul]
      have c : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
      linear_combination (16 / h ^ 2 * Real.sin x ^ 2) * c
    have hs2 : Real.sin x ^ 2 ≤ 4 / 25 := (pow_le_pow_left₀ hs0 hsx 2).trans hx2
    have hs9 : 9 / 10 * x ^ 2 ≤ Real.sin x ^ 2 := by
      refine le_trans ?_ hlo
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
    have key : 2 * x ^ 2 ≤ 3 * Real.sin x ^ 2 - 4 * Real.sin x ^ 4 := by
      have a : 3 * Real.sin x ^ 2 - 4 * Real.sin x ^ 4 =
          Real.sin x ^ 2 * (3 - 4 * Real.sin x ^ 2) := by ring
      have b : 9 / 10 * x ^ 2 * (23 / 10) ≤ Real.sin x ^ 2 * (3 - 4 * Real.sin x ^ 2) :=
        mul_le_mul hs9 (by linarith) (by norm_num) (sq_nonneg _)
      rw [a]
      linarith [sq_nonneg x]
    have f : 8 / h ^ 2 * x ^ 2 = 4 / h ^ 2 * (2 * x ^ 2) := by ring
    rw [e0, hgap, f]
    exact mul_le_mul_of_nonneg_left key (by positivity)

/-- The spectral gap: a function on the square with energy close to the lowest one is close to a
multiple of the ground state, §71.3 [ss:support:3]. -/
theorem box_gap {h : ℝ} (hh : 0 < h) (p : Site N) {n : ℕ} (hn : 2 * n + 2 ≤ N) {w : Site N → ℝ}
    (hw : SuppIn (boxSet p n) w) : boxLow h n * latMass h w +
      boxGap h n * (latMass h w - h ^ 2 * (∑ x, boxState p n x * w x) ^ 2) ≤ latGrad w := by
  have hm : (0 : ℝ) < n + 1 := by positivity
  set W : ZMod N → ZMod N → ℝ := fun a b => w (p.1 + a, p.2 + b) with hW
  set g : ZMod N → ℝ := fun t => if t.valMinAbs.natAbs ≤ n then
    Real.cos (Real.pi * t.valMinAbs / (2 * (n + 1))) else 0 with hg
  have hW1 : ∀ a b, ¬ a.valMinAbs.natAbs ≤ n → W a b = 0 := by
    intro a b ha
    refine hw _ fun hx => ha ?_
    have h1 := ((box_mem p _ n).1 hx).1
    simpa only [add_sub_cancel_left] using h1
  have hW2 : ∀ a b, ¬ b.valMinAbs.natAbs ≤ n → W a b = 0 := by
    intro a b hb
    refine hw _ fun hx => hb ?_
    have h2 := ((box_mem p _ n).1 hx).2
    simpa only [add_sub_cancel_left] using h2
  have hgrad : latGrad w = (∑ b, ∑ a, (W (a + 1) b - W a b) ^ 2) +
      ∑ a, ∑ b, (W a (b + 1) - W a b) ^ 2 := by
    have e : ∀ a b, (w ((p.1 + a, p.2 + b) + (1, 0)) - w (p.1 + a, p.2 + b)) ^ 2 +
        (w ((p.1 + a, p.2 + b) + (0, 1)) - w (p.1 + a, p.2 + b)) ^ 2 =
        (W (a + 1) b - W a b) ^ 2 + (W a (b + 1) - W a b) ^ 2 := by
      intro a b
      simp only [hW, Prod.mk_add_mk, add_zero, add_assoc]
    rw [latGrad, box_sites p]
    simp only [e, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  have hmass : latMass h w = h ^ 2 * ∑ a, ∑ b, W a b ^ 2 := by
    rw [latMass, box_sites p]
  have hdot : ∑ x, boxState p n x * w x = (∑ a, g a * ∑ b, g b * W a b) / (n + 1) := by
    have e : ∀ a b, boxState p n (p.1 + a, p.2 + b) * w (p.1 + a, p.2 + b) =
        g a * (g b * W a b) / (n + 1) := by
      intro a b
      have u : boxState p n (p.1 + a, p.2 + b) = g a * g b / (n + 1) := by
        rw [box_state_eq]
        simp only [add_sub_cancel_left, hg]
      rw [u]
      simp only [hW]
      ring
    rw [box_sites p]
    simp only [e, ← Finset.sum_div, ← Finset.mul_sum]
  have h1 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    box_line hn (fun a => W a b) (fun a ha => hW1 a b ha)
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    box_line hn (fun b => W a b) (fun b hb => hW2 a b hb)
  have hbes := box_bessel g W hm (box_norm hn)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h1 h2
  rw [Finset.sum_comm (f := fun b a => W a b ^ 2)] at h1
  rw [hgrad, hmass, hdot, box_low_eq, box_gap_eq]
  set μ₁ := 2 - 2 * Real.cos (Real.pi / (2 * (n + 1))) with hμ₁
  set μ₂ := 2 - 2 * Real.cos (Real.pi / (n + 1)) with hμ₂
  have hμ : μ₁ ≤ μ₂ := by
    have hle : Real.pi / (2 * (n + 1)) ≤ Real.pi / (n + 1) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hm (by linarith)
    have hπ : Real.pi / (n + 1) ≤ Real.pi := div_le_self Real.pi_pos.le (by simp)
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ hle
    simp only [hμ₁, hμ₂]
    linarith
  have h4 : 4 - 4 * Real.cos (Real.pi / (2 * (n + 1))) = 2 * μ₁ := by
    rw [hμ₁]
    ring
  rw [h4]
  set T := ∑ a, ∑ b, W a b ^ 2 with hT
  set C := ∑ a, g a * ∑ b, g b * W a b with hC
  set SA := ∑ b, (∑ a, g a * W a b) ^ 2 with hSA
  set SB := ∑ a, (∑ b, g b * W a b) ^ 2 with hSB
  have hlhs : 2 * μ₁ / h ^ 2 * (h ^ 2 * T) +
      (μ₂ - μ₁) / h ^ 2 * (h ^ 2 * T - h ^ 2 * (C / (n + 1)) ^ 2) =
      (μ₂ + μ₁) * T - (μ₂ - μ₁) * (C / (n + 1)) ^ 2 := by
    field_simp
    ring
  rw [hlhs]
  have hb' : (SA + SB) / (n + 1) ≤ T + (C / (n + 1)) ^ 2 := by
    rw [div_le_iff₀ hm]
    have a : (T + (C / (n + 1)) ^ 2) * (n + 1) = (n + 1) * T + C ^ 2 / (n + 1) := by
      field_simp
    rw [a]
    exact hbes
  have h3 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.2 hμ)
  have h5 : (μ₂ - μ₁) * ((SA + SB) / (n + 1)) =
      μ₂ * SA / (n + 1) - μ₁ * SA / (n + 1) + (μ₂ * SB / (n + 1) - μ₁ * SB / (n + 1)) := by
    ring
  have h6 : (μ₂ - μ₁) * SA / (n + 1) = μ₂ * SA / (n + 1) - μ₁ * SA / (n + 1) := by ring
  have h7 : (μ₂ - μ₁) * SB / (n + 1) = μ₂ * SB / (n + 1) - μ₁ * SB / (n + 1) := by ring
  rw [h6] at h1
  rw [h7] at h2
  linarith

end AndersonEdge
