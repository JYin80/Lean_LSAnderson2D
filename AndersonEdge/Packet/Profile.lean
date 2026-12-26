module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The deterministic profile

The carrier, the stretched coordinate, the weight and the potential of §45.3 [sub:packet-3] on the
square lattice of mesh `h`, with the bounds (45.6) [eq:P47].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Packet

/-- `a_t = cos (k t + α)` at `t = h n`, with `k = h⁻¹ arccos (1 - h²/4)`. -/
def carrier (h α : ℝ) (n : ℤ) : ℝ := Real.cos (n * Real.arccos (1 - h ^ 2 / 4) + α)

/-- The increment `h tanh (t + h/2) a_t² a_{t+h}²` at `t = h n`. -/
def stretchInc (h α : ℝ) (n : ℤ) : ℝ :=
  h * Real.tanh (h * (n + 1 / 2)) * carrier h α n ^ 2 * carrier h α (n + 1) ^ 2

/-- The function `g` with `g(0) = 0` and increments `stretchInc`. -/
def stretch (h α : ℝ) (n : ℤ) : ℝ :=
  (∑ j ∈ Finset.Ico 0 n, stretchInc h α j) - ∑ j ∈ Finset.Ico n 0, stretchInc h α j

/-- `A = B₀ + g(t) + z²` at the site `x`, with `t = h (x₁ + x₂)` and `z = h (x₁ - x₂)`. -/
def profA (h α B₀ : ℝ) (x : ℤ × ℤ) : ℝ := B₀ + stretch h α (x.1 + x.2) + (h * (x.1 - x.2)) ^ 2

/-- `W = exp (A^ζ - B₀^ζ)`, `ζ = 0.01`. -/
def profW (h α B₀ : ℝ) (x : ℤ × ℤ) : ℝ :=
  Real.exp (profA h α B₀ x ^ (0.01 : ℝ) - B₀ ^ (0.01 : ℝ))

/-- `φ = W⁻¹ a_t`. -/
def profPhi (h α B₀ : ℝ) (x : ℤ × ℤ) : ℝ := (profW h α B₀ x)⁻¹ * carrier h α (x.1 + x.2)

/-- `V⁰ = -(L_h - 1) φ / φ`. -/
def profV (h α B₀ : ℝ) (x : ℤ × ℤ) : ℝ :=
  -((h ^ 2)⁻¹ * (4 * profPhi h α B₀ x - (profPhi h α B₀ (x.1 + 1, x.2) +
    profPhi h α B₀ (x.1 - 1, x.2) + profPhi h α B₀ (x.1, x.2 + 1) +
    profPhi h α B₀ (x.1, x.2 - 1))) - profPhi h α B₀ x) / profPhi h α B₀ x

/-! ### The phase -/

/-- The phase can avoid all zeros of the carrier. -/
theorem exists_phase (h : ℝ) : ∃ α : ℝ, |α| ≤ 1 / 10 ∧ ∀ n : ℤ, carrier h α n ≠ 0 := by
  have hcount : (⋃ n : ℤ, ⋃ k : ℤ,
      {(2 * (k : ℝ) + 1) * Real.pi / 2 - n * Real.arccos (1 - h ^ 2 / 4)}).Countable :=
    Set.countable_iUnion fun n => Set.countable_iUnion fun k => Set.countable_singleton _
  obtain ⟨α, hα, hmem⟩ := (hcount.dense_compl ℝ).exists_between
    (show (-(1 / 10) : ℝ) < 1 / 10 by norm_num)
  refine ⟨α, abs_le.2 ⟨hmem.1.le, hmem.2.le⟩, fun n hn => hα ?_⟩
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hn
  refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨k, ?_⟩⟩
  rw [Set.mem_singleton_iff]
  linarith

/-! ### The stretched coordinate -/

private theorem tanh_nonneg_aux {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) (by positivity)

private theorem half_le_tanh {x : ℝ} (hx : 1 ≤ x) : 1 / 2 ≤ Real.tanh x := by
  rw [Real.tanh_eq, le_div_iff₀ (by positivity)]
  have h2 : 3 ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have h3 : Real.exp x = Real.exp (2 * x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (-x)]

private theorem stretchInc_abs_le {h α : ℝ} (hh : 0 ≤ h) (n : ℤ) : |stretchInc h α n| ≤ h := by
  have h1 : |Real.tanh (h * (n + 1 / 2))| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have h2 : ∀ m : ℤ, |carrier h α m ^ 2| ≤ 1 := fun m => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold stretchInc
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh]
  calc _ ≤ h * 1 * 1 * 1 := by
        gcongr
        exacts [h2 n, h2 (n + 1)]
    _ = h := by ring

private theorem stretchInc_ge {h α c : ℝ} (hh : 0 ≤ h) {n : ℤ}
    (hc : c ≤ Real.tanh (h * (n + 1 / 2))) :
    h * c * (carrier h α n * carrier h α (n + 1)) ^ 2 ≤ stretchInc h α n := by
  unfold stretchInc
  rw [mul_pow, ← mul_assoc]
  gcongr

private theorem stretch_zero (h α : ℝ) : stretch h α 0 = 0 := by simp [stretch]

private theorem stretch_succ (h α : ℝ) (n : ℤ) :
    stretch h α (n + 1) = stretch h α n + stretchInc h α n := by
  unfold stretch
  rcases le_or_gt 0 n with hn | hn
  · have h1 : Finset.Ico (n + 1) 0 = ∅ := Finset.Ico_eq_empty_of_le (by lia)
    have h2 : Finset.Ico n 0 = ∅ := Finset.Ico_eq_empty_of_le hn
    have h3 : Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    rw [h1, h2, h3, Finset.sum_insert (by simp)]
    simp [add_comm]
  · have h1 : Finset.Ico 0 (n + 1) = ∅ := Finset.Ico_eq_empty_of_le (by lia)
    have h2 : Finset.Ico 0 n = ∅ := Finset.Ico_eq_empty_of_le hn.le
    have h3 : Finset.Ico n 0 = insert n (Finset.Ico (n + 1) 0) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    rw [h1, h2, h3, Finset.sum_insert (by simp)]
    simp

/-- The reflection `n ↦ -n` changes the sign of the phase. -/
private theorem stretch_neg (h α : ℝ) (m : ℕ) : stretch h α (-(m : ℤ)) = stretch h (-α) m := by
  induction m with
  | zero => simp [stretch_zero]
  | succ m ih =>
    have hc : ∀ j : ℤ, carrier h α (-j) = carrier h (-α) j := fun j => by
      unfold carrier
      rw [← Real.cos_neg]
      congr 1
      push_cast; ring
    have hinc : stretchInc h α (-(m : ℤ) - 1) = -stretchInc h (-α) m := by
      unfold stretchInc
      have e1 : (-(m : ℤ) - 1) = -((m : ℤ) + 1) := by ring
      have e2 : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
      have e3 : h * (((-((m : ℤ) + 1) : ℤ) : ℝ) + 1 / 2) = -(h * (((m : ℤ) : ℝ) + 1 / 2)) := by
        push_cast; ring
      rw [e1, e2, e3, Real.tanh_neg, hc, hc]
      ring
    have h1 := stretch_succ h α (-(m : ℤ) - 1)
    rw [sub_add_cancel, ih, hinc] at h1
    have h2 := stretch_succ h (-α) m
    have e : (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 := by push_cast; ring
    rw [e, Nat.cast_add_one, h2]
    linarith

private theorem stretch_nat {h : ℝ} (α : ℝ) (hh : 0 ≤ h) (m : ℕ) :
    0 ≤ stretch h α m ∧ stretch h α m ≤ h * m := by
  induction m with
  | zero => simp [stretch_zero]
  | succ m ih =>
    rw [Nat.cast_add_one, stretch_succ]
    have h1 : 0 ≤ stretchInc h α m := by
      have := stretchInc_ge (α := α) (c := 0) hh (n := m)
        (tanh_nonneg_aux (by have : (0 : ℝ) ≤ ((m : ℤ) : ℝ) := by positivity
                             positivity))
      simpa using this
    have h2 := (le_abs_self _).trans (stretchInc_abs_le (α := α) hh m)
    push_cast
    constructor <;> linarith [ih.1, ih.2]

private theorem stretch_range {h : ℝ} (α : ℝ) (hh : 0 ≤ h) (n : ℤ) :
    0 ≤ stretch h α n ∧ stretch h α n ≤ h * |(n : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using stretch_nat α hh m
  · rw [stretch_neg]
    simpa using stretch_nat (-α) hh m

private theorem stretch_step {h : ℝ} (α : ℝ) (hh : 0 ≤ h) (n : ℤ) :
    |stretch h α (n + 1) - stretch h α n| ≤ h ∧ |stretch h α (n - 1) - stretch h α n| ≤ h := by
  constructor
  · rw [stretch_succ, add_sub_cancel_left]
    exact stretchInc_abs_le hh n
  · have h1 := stretch_succ h α (n - 1)
    rw [sub_add_cancel] at h1
    rw [h1, sub_add_cancel_left, abs_neg]
    exact stretchInc_abs_le hh (n - 1)

/-- A geometric-series bound for sums of cosines along an arithmetic progression. -/
private theorem abs_sum_cos_le (δ β : ℝ) (k : ℕ) (hδ : 0 < Real.sin δ) :
    |∑ i ∈ Finset.range k, Real.cos (2 * δ * i + β)| ≤ 1 / Real.sin δ := by
  have key : 2 * Real.sin δ * ∑ i ∈ Finset.range k, Real.cos (2 * δ * i + β) =
      Real.sin (2 * δ * k + β - δ) - Real.sin (β - δ) := by
    have e : ∀ i : ℕ, 2 * Real.sin δ * Real.cos (2 * δ * i + β) =
        Real.sin (2 * δ * ((i + 1 : ℕ) : ℝ) + β - δ) - Real.sin (2 * δ * (i : ℝ) + β - δ) := by
      intro i
      rw [Real.sin_sub_sin]
      congr 2
      · congr 1; push_cast; ring
      · push_cast; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => e i),
      Finset.sum_range_sub (fun i : ℕ => Real.sin (2 * δ * (i : ℝ) + β - δ))]
    simp
  have h2 : |2 * Real.sin δ * ∑ i ∈ Finset.range k, Real.cos (2 * δ * i + β)| ≤ 2 := by
    rw [key]
    exact (abs_sub _ _).trans (by
      linarith [Real.abs_sin_le_one (2 * δ * k + β - δ), Real.abs_sin_le_one (β - δ)])
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sin δ)] at h2
  rw [le_div_iff₀ hδ]
  linarith

private theorem theta_bounds {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 10) :
    Real.cos (Real.arccos (1 - h ^ 2 / 4)) = 1 - h ^ 2 / 4 ∧
      h / 2 ≤ Real.sin (Real.arccos (1 - h ^ 2 / 4)) ∧
      Real.sin (Real.arccos (1 - h ^ 2 / 4)) ≤ h := by
  have hsq : h ^ 2 ≤ 1 / 100 := by nlinarith
  refine ⟨Real.cos_arccos (by nlinarith) (by nlinarith), ?_, ?_⟩
  · rw [Real.sin_arccos]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  · rw [Real.sin_arccos, Real.sqrt_le_left h0.le]
    nlinarith [sq_nonneg (h ^ 2)]

/-- Lower bound for a block of the squared products of neighbouring carrier values. -/
private theorem carrier_block {h : ℝ} (α : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 10) (J k : ℕ) :
    (k : ℝ) * ((1 - h ^ 2 / 4) ^ 2 / 4 + 1 / 8) -
        (1 - h ^ 2 / 4) / 2 * (1 / Real.sin (Real.arccos (1 - h ^ 2 / 4))) -
        1 / 8 * (1 / Real.sin (2 * Real.arccos (1 - h ^ 2 / 4))) ≤
      ∑ i ∈ Finset.range k,
        (carrier h α ((J + i : ℕ) : ℤ) * carrier h α (((J + i : ℕ) : ℤ) + 1)) ^ 2 := by
  obtain ⟨hc, hs, _⟩ := theta_bounds h0 h1
  set θ := Real.arccos (1 - h ^ 2 / 4) with hθ
  set c := 1 - h ^ 2 / 4 with hcdef
  have hsq : h ^ 2 ≤ 1 / 100 := by nlinarith
  have hc0 : 0 < c := by rw [hcdef]; linarith
  have hs0 : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hs
  have hs2 : 0 < Real.sin (2 * θ) := by
    rw [Real.sin_two_mul, hc]; positivity
  set β := (2 * (J : ℝ) + 1) * θ + 2 * α with hβ
  have term : ∀ i : ℕ, (carrier h α ((J + i : ℕ) : ℤ) * carrier h α (((J + i : ℕ) : ℤ) + 1)) ^ 2 =
      (c ^ 2 / 4 + 1 / 8) + c / 2 * Real.cos (2 * θ * i + β) +
        1 / 8 * Real.cos (2 * (2 * θ) * i + 2 * β) := by
    intro i
    have hprod : carrier h α ((J + i : ℕ) : ℤ) * carrier h α (((J + i : ℕ) : ℤ) + 1) =
        (c + Real.cos (2 * θ * i + β)) / 2 := by
      unfold carrier
      rw [← hθ]
      set A := (((J + i : ℕ) : ℤ) : ℝ) * θ + α with hA
      have e1 : (((((J + i : ℕ) : ℤ) + 1 : ℤ)) : ℝ) * θ + α = A + θ := by
        rw [hA]; push_cast; ring
      have e2 : 2 * θ * i + β = A + (A + θ) := by
        rw [hA, hβ]; push_cast; ring
      have e3 : c = Real.cos (A + θ - A) := by rw [add_sub_cancel_left, hc]
      rw [e1, e2, e3, Real.cos_sub, Real.cos_add A (A + θ)]
      ring
    have e4 : 2 * (2 * θ) * (i : ℝ) + 2 * β = 2 * (2 * θ * i + β) := by ring
    rw [hprod, e4]
    have := Real.cos_sq (2 * θ * i + β)
    linear_combination (1 / 4 : ℝ) * this
  rw [Finset.sum_congr rfl (fun i _ => term i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have b1 := (abs_le.1 (abs_sum_cos_le θ β k hs0)).1
  have b2 := (abs_le.1 (abs_sum_cos_le (2 * θ) (2 * β) k hs2)).1
  have p1 := mul_le_mul_of_nonneg_left b1 (by positivity : (0 : ℝ) ≤ c / 2)
  have p2 := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ 1 / 8)
  rw [mul_neg] at p1 p2
  linarith

private theorem stretch_lower_nat {h : ℝ} (α : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 10) (n : ℕ) :
    1 / 8 * (h * n) - 2 ≤ stretch h α n := by
  rcases lt_or_ge (h * n) 8 with hn | hn
  · have := (stretch_nat α h0.le n).1
    linarith
  set J := ⌈1 / h⌉₊ with hJdef
  have hJ1 : 1 / h ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hhJ1 : 1 ≤ h * J := by
    have := mul_le_mul_of_nonneg_left hJ1 h0.le
    rwa [mul_one_div_cancel h0.ne'] at this
  have hhJ2 : h * J ≤ 1 + h := by
    have := mul_le_mul_of_nonneg_left hJ2.le h0.le
    rw [mul_add, mul_one_div_cancel h0.ne', mul_one] at this
    exact this
  have hJn : J ≤ n := by
    have : h * (J : ℝ) ≤ h * n := by linarith
    exact_mod_cast le_of_mul_le_mul_left this h0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJn
  have hsum : ∀ k : ℕ, h / 2 * ∑ i ∈ Finset.range k,
      (carrier h α ((J + i : ℕ) : ℤ) * carrier h α (((J + i : ℕ) : ℤ) + 1)) ^ 2 ≤
        stretch h α ((J + k : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => simpa using (stretch_nat α h0.le J).1
    | succ k ih =>
      have e : ((J + (k + 1) : ℕ) : ℤ) = ((J + k : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [e, stretch_succ, Finset.sum_range_succ, mul_add]
      have ht : 1 / 2 ≤ Real.tanh (h * ((((J + k : ℕ) : ℤ) : ℝ) + 1 / 2)) := by
        refine half_le_tanh (hhJ1.trans (mul_le_mul_of_nonneg_left ?_ h0.le))
        have : (0 : ℝ) ≤ k := by positivity
        push_cast; linarith
      have := stretchInc_ge (α := α) h0.le ht
      rw [show h * (1 / 2) = h / 2 by ring] at this
      linarith
  refine le_trans ?_ (hsum k)
  have hb := mul_le_mul_of_nonneg_left (carrier_block α h0 h1 J k) h0.le
  obtain ⟨hc, hs, _⟩ := theta_bounds h0 h1
  set θ := Real.arccos (1 - h ^ 2 / 4)
  set c := 1 - h ^ 2 / 4 with hcdef
  have hsq : h ^ 2 ≤ 1 / 100 := by nlinarith
  have hc0 : 99 / 100 ≤ c := by rw [hcdef]; linarith
  have hc1 : c ≤ 1 := by rw [hcdef]; nlinarith
  have hs0 : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hs
  have hs2 : h / 2 ≤ Real.sin (2 * θ) := by
    rw [Real.sin_two_mul, hc]
    nlinarith
  have q1 : h * (c / 2 * (1 / Real.sin θ)) ≤ 1 := by
    have : h * (1 / Real.sin θ) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hs0]; linarith
    calc h * (c / 2 * (1 / Real.sin θ)) = c / 2 * (h * (1 / Real.sin θ)) := by ring
      _ ≤ c / 2 * 2 := mul_le_mul_of_nonneg_left this (by linarith)
      _ ≤ 1 := by linarith
  have q2 : h * (1 / 8 * (1 / Real.sin (2 * θ))) ≤ 1 / 4 := by
    have : h * (1 / Real.sin (2 * θ)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hs2)]; linarith
    linarith
  have hk : h * ((J + k : ℕ) : ℝ) - 1 - h ≤ h * k := by
    push_cast; linarith
  have hw0 : 1 / 4 ≤ c ^ 2 / 4 + 1 / 8 := by nlinarith
  have hw1 : c ^ 2 / 4 + 1 / 8 ≤ 3 / 8 := by nlinarith
  have hk' : h * ((J + k : ℕ) : ℝ) / 4 - 1 / 2 ≤ h * k * (c ^ 2 / 4 + 1 / 8) := by
    have a1 := mul_le_mul_of_nonneg_right hk (by linarith : (0 : ℝ) ≤ c ^ 2 / 4 + 1 / 8)
    have a2 := mul_le_mul_of_nonneg_left hw0
      (by positivity : (0 : ℝ) ≤ h * ((J + k : ℕ) : ℝ))
    have a3 := mul_le_mul (show 1 + h ≤ 11 / 10 by linarith) hw1 (by linarith)
      (by norm_num)
    linarith
  rw [mul_sub, mul_sub, ← mul_assoc h (k : ℝ)] at hb
  linarith

private theorem stretch_lower {h : ℝ} (α : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 10) (n : ℤ) :
    1 / 8 * (h * |(n : ℝ)|) - 2 ≤ stretch h α n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using stretch_lower_nat α h0 h1 m
  · rw [stretch_neg]
    simpa using stretch_lower_nat (-α) h0 h1 m

/-- `0 ≤ g ≤ |t|` and `g ≥ c |t| - C`. -/
theorem stretch_bounds : ∃ c C h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h α : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℤ,
    0 ≤ stretch h α n ∧ stretch h α n ≤ h * |(n : ℝ)| ∧
      c * (h * |(n : ℝ)|) - C ≤ stretch h α n :=
  ⟨1 / 8, 2, 1 / 10, by norm_num, by norm_num, fun _ α h0 h1 n =>
    ⟨(stretch_range α h0.le n).1, (stretch_range α h0.le n).2, stretch_lower α h0 h1 n⟩⟩

/-! ### Powers -/

private theorem rpow_sub_rpow_le {a b S p : ℝ} (hS : 0 < S) (ha : S ≤ a) (hb : S ≤ b)
    (hp0 : 0 ≤ p) (hp : p ≤ 1) : |a ^ p - b ^ p| ≤ S ^ (p - 1) * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have hb0 : 0 < b := hS.trans_le hb
  have ha0 : 0 < a := hS.trans_le ha
  rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb0.le hab hp0)),
    abs_of_nonneg (sub_nonneg.2 hab)]
  have h1 : (a / b) ^ p ≤ a / b := by
    have := Real.rpow_le_rpow_of_exponent_le ((one_le_div hb0).2 hab) hp
    rwa [Real.rpow_one] at this
  have h2 : a ^ p - b ^ p = b ^ p * ((a / b) ^ p - 1) := by
    rw [Real.div_rpow ha0.le hb0.le, mul_sub, mul_div_cancel₀ _
      (Real.rpow_pos_of_pos hb0 p).ne', mul_one]
  have h3 : b ^ p * (a / b - 1) = b ^ (p - 1) * (a - b) := by
    rw [Real.rpow_sub_one hb0.ne']
    field_simp
  calc a ^ p - b ^ p ≤ b ^ p * (a / b - 1) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hb0.le _)
    _ = b ^ (p - 1) * (a - b) := h3
    _ ≤ S ^ (p - 1) * (a - b) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hS hb (by linarith))
          (sub_nonneg.2 hab)

private theorem rpow_one_add_taylor {t p : ℝ} (ht : |t| ≤ 1 / 2) (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) : |(1 + t) ^ p - 1 - p * t| ≤ t ^ 2 := by
  have ht1 := (abs_le.1 ht).1
  have h1t : 0 < 1 + t := by linarith
  have up : (1 + t) ^ p ≤ 1 + p * t :=
    rpow_one_add_le_one_add_mul_self (by linarith) hp0 (by linarith)
  have hlog : t - 2 * t ^ 2 ≤ Real.log (1 + t) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1t)
    have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
    rw [e, le_div_iff₀ h1t]
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 1 + 2 * t)]
  have low : 1 + p * (t - 2 * t ^ 2) ≤ (1 + t) ^ p := by
    rw [Real.rpow_def_of_pos h1t]
    have := Real.add_one_le_exp (Real.log (1 + t) * p)
    nlinarith [mul_le_mul_of_nonneg_left hlog hp0]
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg t)]
  · nlinarith [sq_nonneg t]

private theorem rpow_add_taylor {S D p : ℝ} (hS : 0 < S) (hD : |D| ≤ S / 2) (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) : |(S + D) ^ p - S ^ p - p * S ^ (p - 1) * D| ≤ S ^ (p - 2) * D ^ 2 := by
  have ht : |D / S| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]; linarith
  have h1t : 0 ≤ 1 + D / S := by linarith [(abs_le.1 ht).1]
  have e1 : (S + D) ^ p = S ^ p * (1 + D / S) ^ p := by
    rw [← Real.mul_rpow hS.le h1t]
    congr 1; field_simp
  have e2 : S ^ (p - 2) = S ^ p / S ^ 2 := by
    rw [Real.rpow_sub hS, Real.rpow_two]
  have e3 : (S + D) ^ p - S ^ p - p * S ^ (p - 1) * D =
      S ^ p * ((1 + D / S) ^ p - 1 - p * (D / S)) := by
    rw [e1, Real.rpow_sub_one hS.ne']; ring
  rw [e3, e2, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hS p)]
  calc _ ≤ S ^ p * (D / S) ^ 2 :=
        mul_le_mul_of_nonneg_left (rpow_one_add_taylor ht hp0 hp) (Real.rpow_nonneg hS.le _)
    _ = _ := by ring

private theorem half_rpow_le {A q k : ℝ} (hA : 0 < A) (hq : -q ≤ k) :
    (A / 2) ^ q ≤ 2 ^ k * A ^ q := by
  rw [Real.div_rpow hA.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq)
    (Real.rpow_nonneg hA.le _)

/-! ### The point bound -/

/-- A step of the lattice moves `A` by at most `4 h √A`. -/
private theorem profile_shift {h B₀ g g' z z' : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 10) (hB : 1 ≤ B₀)
    (hg : 0 ≤ g) (hgg : |g' - g| ≤ h) (hzz : |z' - z| ≤ h) :
    |(B₀ + g' + z' ^ 2) - (B₀ + g + z ^ 2)| ≤ 4 * h * √(B₀ + g + z ^ 2) := by
  set A := B₀ + g + z ^ 2 with hA
  have hA1 : 1 ≤ A := by nlinarith [sq_nonneg z]
  have hr1 : 1 ≤ √A := Real.one_le_sqrt.2 hA1
  have hz : |z| ≤ √A := Real.abs_le_sqrt (by nlinarith)
  have h2 : |z' ^ 2 - z ^ 2| ≤ h * (h + 2 * |z|) := by
    have e : z' ^ 2 - z ^ 2 = (z' - z) * ((z' - z) + 2 * z) := by ring
    rw [e, abs_mul]
    refine mul_le_mul hzz ((abs_add_le _ _).trans ?_) (abs_nonneg _) h0.le
    rw [abs_mul, abs_two]; linarith
  have e : (B₀ + g' + z' ^ 2) - A = (g' - g) + (z' ^ 2 - z ^ 2) := by rw [hA]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 : h * (h + 2 * |z|) ≤ h * (3 * √A) :=
    mul_le_mul_of_nonneg_left (by linarith) h0.le
  have h4 : h ≤ h * √A := le_mul_of_one_le_right h0.le hr1
  linarith

private theorem profile_pow_diff {h A S ζ : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 10) (hA : 1 ≤ A)
    (hS : |S - A| ≤ 4 * h * √A) (hz0 : 0 ≤ ζ) (hz1 : ζ ≤ 1 / 100) :
    A / 2 ≤ S ∧ |S ^ ζ - A ^ ζ| ≤ 8 * h * A ^ (ζ - 1 / 2) := by
  have hA0 : 0 < A := by linarith
  have hr : √A ≤ A := by
    rw [Real.sqrt_le_left hA0.le]; nlinarith
  have hS2 : A / 2 ≤ S := by
    have h2 : 4 * h * √A ≤ 2 / 5 * A :=
      mul_le_mul (by linarith) hr (Real.sqrt_nonneg _) (by norm_num)
    linarith [(abs_le.1 hS).1]
  refine ⟨hS2, ?_⟩
  refine (rpow_sub_rpow_le (by positivity : 0 < A / 2) hS2 (by linarith) hz0
    (by linarith)).trans ?_
  have h3 : (A / 2) ^ (ζ - 1) ≤ 2 * A ^ (ζ - 1) := by
    have := half_rpow_le hA0 (q := ζ - 1) (k := 1) (by linarith)
    rwa [Real.rpow_one] at this
  have h4 : A ^ (ζ - 1) * √A = A ^ (ζ - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA0]; ring_nf
  calc (A / 2) ^ (ζ - 1) * |S - A| ≤ 2 * A ^ (ζ - 1) * (4 * h * √A) :=
        mul_le_mul h3 hS (abs_nonneg _) (by positivity)
    _ = 8 * h * A ^ (ζ - 1 / 2) := by rw [← h4]; ring

/-- The transverse part: the first differences of the two bonds cancel. -/
private theorem profile_zpart {h A z ζ Sp Sm : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 10) (hA : 1 ≤ A)
    (hz : z ^ 2 ≤ A) (hz0 : 0 ≤ ζ) (hz1 : ζ ≤ 1 / 100) (hSp : Sp = A + h ^ 2 + 2 * h * z)
    (hSm : Sm = A + h ^ 2 - 2 * h * z) (hp : |Sp - A| ≤ 4 * h * √A)
    (hm : |Sm - A| ≤ 4 * h * √A) :
    |(Real.exp (A ^ ζ - Sp ^ ζ) - 1) + (Real.exp (A ^ ζ - Sm ^ ζ) - 1)| ≤
        140 * h ^ 2 * A ^ (2 * ζ - 1) ∧
      Real.exp (A ^ ζ - Sp ^ ζ) ≤ 3 ∧ Real.exp (A ^ ζ - Sm ^ ζ) ≤ 3 := by
  have hA0 : 0 < A := by linarith
  have hsmall : A ^ (ζ - 1 / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
  have hsq : (A ^ (ζ - 1 / 2)) ^ 2 = A ^ (2 * ζ - 1) := by
    rw [sq, ← Real.rpow_add hA0]; ring_nf
  have hmono : A ^ (ζ - 1) ≤ A ^ (2 * ζ - 1) :=
    Real.rpow_le_rpow_of_exponent_le hA (by linarith)
  have hd : ∀ S : ℝ, |S - A| ≤ 4 * h * √A →
      |A ^ ζ - S ^ ζ| ≤ 8 * h * A ^ (ζ - 1 / 2) ∧ |A ^ ζ - S ^ ζ| ≤ 1 := by
    intro S hS
    have := (profile_pow_diff h0 h1 hA hS hz0 hz1).2
    rw [abs_sub_comm] at this
    refine ⟨this, this.trans ?_⟩
    have := mul_le_mul (show 8 * h ≤ 1 by linarith) hsmall (Real.rpow_nonneg hA0.le _)
      zero_le_one
    linarith
  have he : ∀ S : ℝ, |S - A| ≤ 4 * h * √A →
      |Real.exp (A ^ ζ - S ^ ζ) - 1 - (A ^ ζ - S ^ ζ)| ≤ 64 * h ^ 2 * A ^ (2 * ζ - 1) ∧
        Real.exp (A ^ ζ - S ^ ζ) ≤ 3 := by
    intro S hS
    obtain ⟨d1, d2⟩ := hd S hS
    constructor
    · refine (Real.abs_exp_sub_one_sub_id_le d2).trans ?_
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) d1 2).trans_eq ?_
      rw [mul_pow, hsq]; ring
    · calc Real.exp (A ^ ζ - S ^ ζ) ≤ Real.exp 1 :=
            Real.exp_le_exp.2 ((le_abs_self _).trans d2)
        _ ≤ 3 := Real.exp_one_lt_three.le
  refine ⟨?_, (he Sp hp).2, (he Sm hm).2⟩
  set B := A + h ^ 2 with hBdef
  have hAB : A ≤ B := by rw [hBdef]; nlinarith
  have hB0 : 0 < B := hA0.trans_le hAB
  have hδ : |2 * h * z| ≤ B / 2 := by
    have h2 : (2 * h * z) ^ 2 ≤ (B / 2) ^ 2 := by
      have h3 : h ^ 2 ≤ 1 / 100 := by nlinarith
      have h4 : h ^ 2 * z ^ 2 ≤ 1 / 100 * A := mul_le_mul h3 hz (sq_nonneg _) (by norm_num)
      have h5 : A ≤ A ^ 2 := by nlinarith
      have h6 : A ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hA0.le hAB 2
      nlinarith
    exact abs_le_of_sq_le_sq h2 (by positivity)
  have s1 : |A ^ ζ - B ^ ζ| ≤ h ^ 2 * A ^ (ζ - 1) := by
    refine (rpow_sub_rpow_le hA0 le_rfl hAB hz0 (by linarith)).trans_eq ?_
    rw [show A - B = -h ^ 2 by rw [hBdef]; ring, abs_neg, abs_of_nonneg (sq_nonneg h), mul_comm]
  have s2 : |Sp ^ ζ + Sm ^ ζ - 2 * B ^ ζ| ≤ 8 * h ^ 2 * A ^ (ζ - 1) := by
    have t1 := rpow_add_taylor hB0 hδ hz0 (by linarith)
    have t2 := rpow_add_taylor hB0 (D := -(2 * h * z)) (by rwa [abs_neg]) hz0 (by linarith)
    rw [← hSp] at t1
    rw [← sub_eq_add_neg, ← hSm, neg_sq] at t2
    have e : Sp ^ ζ + Sm ^ ζ - 2 * B ^ ζ =
        (Sp ^ ζ - B ^ ζ - ζ * B ^ (ζ - 1) * (2 * h * z)) +
          (Sm ^ ζ - B ^ ζ - ζ * B ^ (ζ - 1) * -(2 * h * z)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    have h7 : B ^ (ζ - 2) ≤ A ^ (ζ - 2) := Real.rpow_le_rpow_of_nonpos hA0 hAB (by linarith)
    have h8 : A ^ (ζ - 2) * A = A ^ (ζ - 1) := by
      rw [← Real.rpow_add_one hA0.ne']; ring_nf
    have h9 : (2 * h * z) ^ 2 ≤ 4 * h ^ 2 * A := by
      have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 4 * h ^ 2)
      nlinarith
    have := mul_le_mul h7 h9 (sq_nonneg _) (Real.rpow_nonneg hA0.le _)
    have e2 : A ^ (ζ - 2) * (4 * h ^ 2 * A) = 4 * h ^ 2 * A ^ (ζ - 1) := by rw [← h8]; ring
    linarith
  have s3 : |(A ^ ζ - Sp ^ ζ) + (A ^ ζ - Sm ^ ζ)| ≤ 10 * h ^ 2 * A ^ (2 * ζ - 1) := by
    have e : (A ^ ζ - Sp ^ ζ) + (A ^ ζ - Sm ^ ζ) =
        2 * (A ^ ζ - B ^ ζ) - (Sp ^ ζ + Sm ^ ζ - 2 * B ^ ζ) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 10 * h ^ 2)
    linarith
  have e : (Real.exp (A ^ ζ - Sp ^ ζ) - 1) + (Real.exp (A ^ ζ - Sm ^ ζ) - 1) =
      ((A ^ ζ - Sp ^ ζ) + (A ^ ζ - Sm ^ ζ)) +
        (Real.exp (A ^ ζ - Sp ^ ζ) - 1 - (A ^ ζ - Sp ^ ζ)) +
        (Real.exp (A ^ ζ - Sm ^ ζ) - 1 - (A ^ ζ - Sm ^ ζ)) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have := (he Sp hp).1
  have := (he Sm hm).1
  have : 0 ≤ h ^ 2 * A ^ (2 * ζ - 1) := by positivity
  linarith

/-- The longitudinal part: the carrier quotients cancel against the increments of `g`. -/
private theorem profile_tpart {h A S Dp Dm rp rm ζ : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 10)
    (hA : 1 ≤ A) (hS : A / 2 ≤ S) (hz0 : 0 ≤ ζ) (hz1 : ζ ≤ 1 / 100) (hDp : |Dp| ≤ h)
    (hDm : |Dm| ≤ h) (hrp : |rp * Dp| ≤ h) (hrm : |rm * Dm| ≤ h)
    (hsum : |rp * Dp + rm * Dm| ≤ 8 * h ^ 2) :
    |(Real.exp (S ^ ζ - (S + Dp) ^ ζ) - 1) * rp + (Real.exp (S ^ ζ - (S + Dm) ^ ζ) - 1) * rm| ≤
      25 * h ^ 2 * A ^ (2 * ζ - 1) := by
  have hA0 : 0 < A := by linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hShalf : 1 / 2 ≤ S := by linarith
  have h2S : ∀ q : ℝ, -2 ≤ q → q ≤ 0 → S ^ q ≤ 2 ^ (-q) * A ^ q := fun q _ hq0 =>
    (Real.rpow_le_rpow_of_nonpos (by positivity) hS hq0).trans (half_rpow_le hA0 le_rfl)
  have f : ∀ D : ℝ, |D| ≤ h →
      |Real.exp (S ^ ζ - (S + D) ^ ζ) - 1 + ζ * S ^ (ζ - 1) * D| ≤
        12 * A ^ (2 * ζ - 1) * D ^ 2 := by
    intro D hD
    have hD2 : |D| ≤ S / 2 := by linarith
    have t := rpow_add_taylor hS0 hD2 hz0 (by linarith)
    set G := (S + D) ^ ζ - S ^ ζ with hG
    have hpow2 : S ^ (ζ - 2) = S ^ (ζ - 1) / S := by
      rw [← Real.rpow_sub_one hS0.ne']; ring_nf
    have hpow1 : S ^ (ζ - 1) ≤ 2 := by
      have a1 : S ^ (ζ - 1) ≤ (1 / 2 : ℝ) ^ (ζ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hShalf (by linarith)
      have a2 : (1 / 2 : ℝ) ^ (ζ - 1) ≤ 2 := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        have := Real.rpow_le_rpow_of_exponent_le (x := 2) (y := -(ζ - 1)) (z := 1)
          (by norm_num) (by linarith)
        rwa [Real.rpow_one] at this
      exact a1.trans a2
    have hp0 : 0 ≤ S ^ (ζ - 1) := Real.rpow_nonneg hS0.le _
    have hGle : |G| ≤ S ^ (ζ - 1) * |D| := by
      have a1 : |G| ≤ ζ * S ^ (ζ - 1) * |D| + S ^ (ζ - 2) * D ^ 2 := by
        have e : G = (G - ζ * S ^ (ζ - 1) * D) + ζ * S ^ (ζ - 1) * D := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (ζ * S ^ (ζ - 1)), abs_of_nonneg (mul_nonneg hz0 hp0)]
        linarith
      have a2 : S ^ (ζ - 2) * D ^ 2 ≤ S ^ (ζ - 1) * |D| * (1 / 2) := by
        have a3 : |D| / S ≤ 1 / 2 := by rw [div_le_iff₀ hS0]; linarith
        have e : S ^ (ζ - 2) * D ^ 2 = S ^ (ζ - 1) * |D| * (|D| / S) := by
          rw [hpow2, ← sq_abs D]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left a3 (mul_nonneg hp0 (abs_nonneg _))
      have a4 : ζ * (S ^ (ζ - 1) * |D|) ≤ 1 / 100 * (S ^ (ζ - 1) * |D|) :=
        mul_le_mul_of_nonneg_right hz1 (mul_nonneg hp0 (abs_nonneg _))
      have a5 : 0 ≤ S ^ (ζ - 1) * |D| := mul_nonneg hp0 (abs_nonneg _)
      linarith
    have hG1 : |-G| ≤ 1 := by
      rw [abs_neg]
      refine hGle.trans ?_
      have := mul_le_mul hpow1 (hD.trans h1) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have he := Real.abs_exp_sub_one_sub_id_le hG1
    have eexp : S ^ ζ - (S + D) ^ ζ = -G := by rw [hG]; ring
    rw [eexp]
    have e : Real.exp (-G) - 1 + ζ * S ^ (ζ - 1) * D =
        (Real.exp (-G) - 1 - -G) - (G - ζ * S ^ (ζ - 1) * D) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have b1 : (-G) ^ 2 ≤ S ^ (2 * ζ - 2) * D ^ 2 := by
      rw [neg_sq, ← sq_abs G, ← sq_abs D]
      have e2 : S ^ (2 * ζ - 2) = (S ^ (ζ - 1)) ^ 2 := by
        rw [sq, ← Real.rpow_add hS0]; ring_nf
      rw [e2, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hGle 2
    have b2 : S ^ (ζ - 2) ≤ 2 * S ^ (2 * ζ - 2) := by
      have e2 : S ^ (ζ - 2) = S ^ (2 * ζ - 2) * S ^ (-ζ) := by
        rw [← Real.rpow_add hS0]; ring_nf
      have a1 : S ^ (-ζ) ≤ 2 := by
        have c1 : S ^ (-ζ) ≤ (1 / 2 : ℝ) ^ (-ζ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hShalf (by linarith)
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg] at c1
        have c2 := Real.rpow_le_rpow_of_exponent_le (x := 2) (y := ζ) (z := 1)
          (by norm_num) (by linarith)
        rw [Real.rpow_one] at c2
        exact c1.trans c2
      rw [e2, mul_comm (2 : ℝ) (S ^ (2 * ζ - 2))]
      exact mul_le_mul_of_nonneg_left a1 (Real.rpow_nonneg hS0.le _)
    have b3 : S ^ (2 * ζ - 2) ≤ 4 * A ^ (2 * ζ - 1) := by
      have a1 := h2S (2 * ζ - 2) (by linarith) (by linarith)
      have a2 : (2 : ℝ) ^ (-(2 * ζ - 2)) ≤ 4 := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 2) (y := -(2 * ζ - 2)) (z := 2)
          (by norm_num) (by linarith)
        rw [Real.rpow_two] at this
        linarith
      have a3 : A ^ (2 * ζ - 2) ≤ A ^ (2 * ζ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hA (by linarith)
      exact a1.trans (mul_le_mul a2 a3 (Real.rpow_nonneg hA0.le _) (by norm_num))
    have b4 := mul_le_mul_of_nonneg_right b2 (sq_nonneg D)
    have b5 := mul_le_mul_of_nonneg_right b3 (sq_nonneg D)
    linarith
  have hAp : 0 ≤ A ^ (2 * ζ - 1) := Real.rpow_nonneg hA0.le _
  have g : ∀ D r : ℝ, |D| ≤ h → |r * D| ≤ h →
      |(Real.exp (S ^ ζ - (S + D) ^ ζ) - 1 + ζ * S ^ (ζ - 1) * D) * r| ≤
        12 * h ^ 2 * A ^ (2 * ζ - 1) := by
    intro D r hD hr
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (f D hD) (abs_nonneg r)).trans ?_
    have e : 12 * A ^ (2 * ζ - 1) * D ^ 2 * |r| = 12 * A ^ (2 * ζ - 1) * (|r * D| * |D|) := by
      rw [abs_mul, ← sq_abs D]; ring
    rw [e]
    have := mul_le_mul hr hD (abs_nonneg _) h0.le
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    ring
  have main : |ζ * S ^ (ζ - 1) * (rp * Dp + rm * Dm)| ≤ h ^ 2 * A ^ (2 * ζ - 1) := by
    have a1 : S ^ (ζ - 1) ≤ 4 * A ^ (2 * ζ - 1) := by
      have b1 := h2S (ζ - 1) (by linarith) (by linarith)
      have b2 : (2 : ℝ) ^ (-(ζ - 1)) ≤ 4 := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 2) (y := -(ζ - 1)) (z := 2)
          (by norm_num) (by linarith)
        rw [Real.rpow_two] at this
        linarith
      have b3 : A ^ (ζ - 1) ≤ A ^ (2 * ζ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hA (by linarith)
      exact b1.trans (mul_le_mul b2 b3 (Real.rpow_nonneg hA0.le _) (by norm_num))
    have hp0 : 0 ≤ S ^ (ζ - 1) := Real.rpow_nonneg hS0.le _
    rw [abs_mul, abs_of_nonneg (mul_nonneg hz0 hp0)]
    have a2 := mul_le_mul hz1 a1 hp0 (by norm_num)
    refine (mul_le_mul a2 hsum (abs_nonneg _) (by positivity)).trans ?_
    have : 0 ≤ h ^ 2 * A ^ (2 * ζ - 1) := by positivity
    linarith
  have e : (Real.exp (S ^ ζ - (S + Dp) ^ ζ) - 1) * rp +
      (Real.exp (S ^ ζ - (S + Dm) ^ ζ) - 1) * rm =
      (Real.exp (S ^ ζ - (S + Dp) ^ ζ) - 1 + ζ * S ^ (ζ - 1) * Dp) * rp +
        (Real.exp (S ^ ζ - (S + Dm) ^ ζ) - 1 + ζ * S ^ (ζ - 1) * Dm) * rm -
        ζ * S ^ (ζ - 1) * (rp * Dp + rm * Dm) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have := (abs_add_le _ _).trans (add_le_add (g Dp rp hDp hrp) (g Dm rm hDm hrm))
  linarith

private theorem profile_tanh_sub {h x y : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 10) (hxy : x - y = h) :
    |Real.tanh x - Real.tanh y| ≤ 2 * h := by
  have e1 : Real.tanh x - Real.tanh y = Real.sinh h / (Real.cosh x * Real.cosh y) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_sub_div _ _ (Real.cosh_pos _).ne' (Real.cosh_pos _).ne', ← hxy, Real.sinh_sub]
  have hsinh : Real.sinh h = (Real.exp h - Real.exp (-h)) / 2 := Real.sinh_eq h
  have a1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := h)
    (by rw [abs_of_pos h0]; linarith))).2
  have a2 := Real.add_one_le_exp (-h)
  have a3 : 0 ≤ Real.sinh h := Real.sinh_nonneg_iff.2 h0.le
  have a4 : Real.sinh h ≤ 2 * h := by
    have : h ^ 2 ≤ h := by
      rw [sq]; exact mul_le_of_le_one_left h0.le (by linarith)
    rw [hsinh]; linarith
  have a5 : 1 ≤ Real.cosh x * Real.cosh y :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh x) (Real.one_le_cosh y)
  rw [e1, abs_of_nonneg (div_nonneg a3 (le_trans zero_le_one a5))]
  exact (div_le_self a3 a5).trans a4

private theorem profile_abs_mul_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The recurrence of the carrier and the cancellation of its quotients against the increments. -/
private theorem profile_carrier {h : ℝ} (α : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 10) (n : ℤ)
    (hcar : carrier h α n ≠ 0) :
    let rp := carrier h α (n + 1) / carrier h α n
    let rm := carrier h α (n - 1) / carrier h α n
    let Dp := stretch h α (n + 1) - stretch h α n
    let Dm := stretch h α (n - 1) - stretch h α n
    rp + rm = 2 - h ^ 2 / 2 ∧ |rp * Dp| ≤ h ∧ |rm * Dm| ≤ h ∧
      |rp * Dp + rm * Dm| ≤ 8 * h ^ 2 := by
  intro rp rm Dp Dm
  obtain ⟨hc, hs, hsh⟩ := theta_bounds h0 h1
  set θ := Real.arccos (1 - h ^ 2 / 4) with hθ
  set a := carrier h α n with ha
  set ap := carrier h α (n + 1) with hap
  set am := carrier h α (n - 1) with ham
  have ab : ∀ m : ℤ, |carrier h α m| ≤ 1 := fun m => Real.abs_cos_le_one _
  have ab0 : |a| ≤ 1 := ab n
  have abp : |ap| ≤ 1 := ab (n + 1)
  have abm : |am| ≤ 1 := ab (n - 1)
  have hap' : ap = Real.cos ((n : ℝ) * θ + α + θ) := by
    rw [hap]; unfold carrier; rw [← hθ]; congr 1; push_cast; ring
  have ham' : am = Real.cos ((n : ℝ) * θ + α - θ) := by
    rw [ham]; unfold carrier; rw [← hθ]; congr 1; push_cast; ring
  have ha' : a = Real.cos ((n : ℝ) * θ + α) := rfl
  have hrec : ap + am = (2 - h ^ 2 / 2) * a := by
    rw [hap', ham', ha', Real.cos_add, Real.cos_sub, hc]; ring
  have hdiff : |ap - am| ≤ 2 * h := by
    have e : ap - am = -2 * Real.sin ((n : ℝ) * θ + α) * Real.sin θ := by
      rw [hap', ham', Real.cos_add, Real.cos_sub]; ring
    have hs0 : 0 ≤ Real.sin θ := le_trans (by positivity) hs
    rw [e, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg hs0]
    have := mul_le_mul (Real.abs_sin_le_one ((n : ℝ) * θ + α)) hsh hs0 zero_le_one
    linarith
  have hrsum : rp + rm = 2 - h ^ 2 / 2 := by
    change ap / a + am / a = _
    rw [← add_div, hrec, mul_div_cancel_right₀ _ hcar]
  set Tp := Real.tanh (h * ((n : ℝ) + 1 / 2)) with hTp
  set Tm := Real.tanh (h * ((n : ℝ) - 1 / 2)) with hTm
  have hDp' : Dp = h * Tp * a ^ 2 * ap ^ 2 := by
    change stretch h α (n + 1) - stretch h α n = _
    rw [stretch_succ, add_sub_cancel_left]; rfl
  have hDm' : Dm = -(h * Tm * am ^ 2 * a ^ 2) := by
    have e := stretch_succ h α (n - 1)
    rw [sub_add_cancel] at e
    have e2 : stretchInc h α (n - 1) = h * Tm * am ^ 2 * a ^ 2 := by
      have e3 : h * (((n - 1 : ℤ) : ℝ) + 1 / 2) = h * ((n : ℝ) - 1 / 2) := by
        push_cast; ring
      unfold stretchInc
      rw [sub_add_cancel, e3]
    change stretch h α (n - 1) - stretch h α n = _
    rw [e, e2]; ring
  have hrpD : rp * Dp = h * (Tp * a * ap ^ 3) := by
    rw [hDp']; change ap / a * _ = _; field_simp
  have hrmD : rm * Dm = -(h * (Tm * am ^ 3 * a)) := by
    rw [hDm']; change am / a * _ = _; field_simp
  have hT : ∀ x : ℝ, |Real.tanh x| ≤ 1 := fun x => (Real.abs_tanh_lt_one x).le
  have hp3 : ∀ x : ℝ, |x| ≤ 1 → |x ^ 3| ≤ 1 := fun x hx => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
  have hp2 : ∀ x : ℝ, |x| ≤ 1 → |x ^ 2| ≤ 1 := fun x hx => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
  refine ⟨hrsum, ?_, ?_, ?_⟩
  · rw [hrpD, abs_mul, abs_of_pos h0]
    exact mul_le_of_le_one_right h0.le
      (profile_abs_mul_le (profile_abs_mul_le (hT _) ab0) (hp3 _ abp))
  · rw [hrmD, abs_neg, abs_mul, abs_of_pos h0]
    exact mul_le_of_le_one_right h0.le
      (profile_abs_mul_le (profile_abs_mul_le (hT _) (hp3 _ abm)) ab0)
  have hTT : |Tp - Tm| ≤ 2 * h := profile_tanh_sub h0 h1 (by ring)
  have hcube : |ap ^ 3 - am ^ 3| ≤ 6 * h := by
    have e : ap ^ 3 - am ^ 3 = (ap - am) * (ap ^ 2 + ap * am + am ^ 2) := by ring
    have hq : |ap ^ 2 + ap * am + am ^ 2| ≤ 3 := by
      refine (abs_add_three _ _ _).trans ?_
      have q1 := hp2 _ abp
      have q2 := hp2 _ abm
      have q3 := profile_abs_mul_le abp abm
      linarith
    rw [e, abs_mul]
    exact (mul_le_mul hdiff hq (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have e : rp * Dp + rm * Dm = h * a * ((Tp - Tm) * ap ^ 3 + Tm * (ap ^ 3 - am ^ 3)) := by
    rw [hrpD, hrmD]; ring
  have hinner : |(Tp - Tm) * ap ^ 3 + Tm * (ap ^ 3 - am ^ 3)| ≤ 8 * h := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have q1 := mul_le_mul hTT (hp3 _ abp) (abs_nonneg _) (by positivity)
    have q2 := mul_le_mul (show |Tm| ≤ 1 from hT _) hcube (abs_nonneg _) zero_le_one
    linarith
  rw [e, abs_mul, abs_mul, abs_of_pos h0]
  have := mul_le_mul (mul_le_of_le_one_right h0.le ab0) hinner (abs_nonneg _) h0.le
  exact this.trans_eq (by ring)

/-- The sum over the four bonds of `(W(x)/W(y) - 1)` times the carrier quotient. -/
private theorem profile_core {h B₀ ζ : ℝ} (α : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 10) (hB : 1 ≤ B₀)
    (hz0 : 0 ≤ ζ) (hz1 : ζ ≤ 1 / 100) (n : ℤ) (z : ℝ) (hcar : carrier h α n ≠ 0) :
    let A := B₀ + stretch h α n + z ^ 2
    let E := fun (m : ℤ) (z' : ℝ) => Real.exp (A ^ ζ - (B₀ + stretch h α m + z' ^ 2) ^ ζ)
    let rp := carrier h α (n + 1) / carrier h α n
    let rm := carrier h α (n - 1) / carrier h α n
    |((E (n + 1) (z + h) - 1) * rp + (E (n - 1) (z + h) - 1) * rm) +
        ((E (n + 1) (z - h) - 1) * rp + (E (n - 1) (z - h) - 1) * rm)| ≤
      500 * h ^ 2 * A ^ (2 * ζ - 1) := by
  intro A E rp rm
  obtain ⟨hrsum, hrp, hrm, hsum⟩ := profile_carrier α h0 h1 n hcar
  obtain ⟨hDp, hDm⟩ := stretch_step α h0.le n
  have hg0 : 0 ≤ stretch h α n := (stretch_range α h0.le n).1
  have split : ∀ (m : ℤ) (z' : ℝ), E m z' =
      Real.exp (A ^ ζ - (B₀ + stretch h α n + z' ^ 2) ^ ζ) *
        Real.exp ((B₀ + stretch h α n + z' ^ 2) ^ ζ -
          (B₀ + stretch h α n + z' ^ 2 + (stretch h α m - stretch h α n)) ^ ζ) := by
    intro m z'
    have e : B₀ + stretch h α n + z' ^ 2 + (stretch h α m - stretch h α n) =
        B₀ + stretch h α m + z' ^ 2 := by ring
    rw [← Real.exp_add, e, sub_add_sub_cancel]
  rw [split, split, split, split]
  change rp + rm = 2 - h ^ 2 / 2 at hrsum
  change |rp * (stretch h α (n + 1) - stretch h α n)| ≤ h at hrp
  change |rm * (stretch h α (n - 1) - stretch h α n)| ≤ h at hrm
  change |rp * (stretch h α (n + 1) - stretch h α n) +
    rm * (stretch h α (n - 1) - stretch h α n)| ≤ 8 * h ^ 2 at hsum
  have hA : A = B₀ + stretch h α n + z ^ 2 := rfl
  clear_value rp rm A E
  generalize stretch h α (n + 1) - stretch h α n = Dp at *
  generalize stretch h α (n - 1) - stretch h α n = Dm at *
  generalize stretch h α n = g at *
  have hA1 : 1 ≤ A := by
    have := sq_nonneg z
    linarith
  have hz2 : z ^ 2 ≤ A := by linarith
  have hshift : ∀ z' : ℝ, |z' - z| ≤ h → |(B₀ + g + z' ^ 2) - A| ≤ 4 * h * √A := by
    intro z' hz'
    rw [hA]
    exact profile_shift h0 h1 hB hg0 (by rw [sub_self, abs_zero]; exact h0.le) hz'
  have hSpA := hshift (z + h) (by rw [add_sub_cancel_left, abs_of_pos h0])
  have hSmA := hshift (z - h) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos h0])
  have eSp : B₀ + g + (z + h) ^ 2 = A + h ^ 2 + 2 * h * z := by rw [hA]; ring
  have eSm : B₀ + g + (z - h) ^ 2 = A + h ^ 2 - 2 * h * z := by rw [hA]; ring
  generalize B₀ + g + (z + h) ^ 2 = Sp at *
  generalize B₀ + g + (z - h) ^ 2 = Sm at *
  obtain ⟨hz, he1, he2⟩ := profile_zpart h0 h1 hA1 hz2 hz0 hz1 eSp eSm hSpA hSmA
  have hSpH : A / 2 ≤ Sp := (profile_pow_diff h0 h1 hA1 hSpA hz0 hz1).1
  have hSmH : A / 2 ≤ Sm := (profile_pow_diff h0 h1 hA1 hSmA hz0 hz1).1
  have tp := profile_tpart h0 h1 hA1 hSpH hz0 hz1 hDp hDm hrp hrm hsum
  have tm := profile_tpart h0 h1 hA1 hSmH hz0 hz1 hDp hDm hrp hrm hsum
  have hA0 : 0 < A := by linarith
  have hep : 0 < Real.exp (A ^ ζ - Sp ^ ζ) := Real.exp_pos _
  have hem : 0 < Real.exp (A ^ ζ - Sm ^ ζ) := Real.exp_pos _
  generalize Real.exp (A ^ ζ - Sp ^ ζ) = ep at *
  generalize Real.exp (A ^ ζ - Sm ^ ζ) = em at *
  generalize Real.exp (Sp ^ ζ - (Sp + Dp) ^ ζ) = fpp at *
  generalize Real.exp (Sp ^ ζ - (Sp + Dm) ^ ζ) = fmp at *
  generalize Real.exp (Sm ^ ζ - (Sm + Dp) ^ ζ) = fpm at *
  generalize Real.exp (Sm ^ ζ - (Sm + Dm) ^ ζ) = fmm at *
  have e : ((ep * fpp - 1) * rp + (ep * fmp - 1) * rm) +
      ((em * fpm - 1) * rp + (em * fmm - 1) * rm) =
      ((ep - 1) + (em - 1)) * (rp + rm) + ep * ((fpp - 1) * rp + (fmp - 1) * rm) +
        em * ((fpm - 1) * rp + (fmm - 1) * rm) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have hh2 : h ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ h0.le h1 2
  have hr : |rp + rm| ≤ 2 := by
    rw [hrsum, abs_of_nonneg (by linarith)]
    linarith [sq_nonneg h]
  have hAp : 0 ≤ h ^ 2 * A ^ (2 * ζ - 1) :=
    mul_nonneg (sq_nonneg h) (Real.rpow_nonneg hA0.le _)
  have b1 := mul_le_mul hz hr (abs_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg h)) (Real.rpow_nonneg hA0.le _))
  have b2 := mul_le_mul he1 tp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  have b3 := mul_le_mul he2 tm (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  rw [abs_mul, abs_mul ep, abs_mul em, abs_of_pos hep, abs_of_pos hem]
  linarith

private theorem profA_ge {h α B₀ : ℝ} (hh : 0 ≤ h) (x : ℤ × ℤ) : B₀ ≤ profA h α B₀ x := by
  have h1 := (stretch_range α hh (x.1 + x.2)).1
  have h2 := sq_nonneg (h * ((x.1 : ℝ) - x.2))
  unfold profA
  linarith

private theorem profile_log_bound {h α B₀ : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 10) (hB : 1 ≤ B₀)
    (x y : ℤ × ℤ) (hxy : |y.1 - x.1| + |y.2 - x.2| = 1) :
    |Real.log (profW h α B₀ y) - Real.log (profW h α B₀ x)| ≤
      8 * h * B₀ ^ (0.01 - 1 / 2 : ℝ) := by
  have hcases : (y.1 + y.2 = x.1 + x.2 + 1 ∨ y.1 + y.2 = x.1 + x.2 - 1) ∧
      (y.1 - y.2 = x.1 - x.2 + 1 ∨ y.1 - y.2 = x.1 - x.2 - 1) := by
    rcases abs_cases (y.1 - x.1) with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
      rcases abs_cases (y.2 - x.2) with ⟨a2, _⟩ | ⟨a2, _⟩ <;> lia
  obtain ⟨hn, hm⟩ := hcases
  have hg : |stretch h α (y.1 + y.2) - stretch h α (x.1 + x.2)| ≤ h := by
    rcases hn with hn | hn <;> rw [hn]
    exacts [(stretch_step α h0.le _).1, (stretch_step α h0.le _).2]
  have hz : |h * ((y.1 : ℝ) - y.2) - h * ((x.1 : ℝ) - x.2)| ≤ h := by
    have e : ((y.1 : ℝ) - y.2) = ((x.1 : ℝ) - x.2) + 1 ∨
        ((y.1 : ℝ) - y.2) = ((x.1 : ℝ) - x.2) - 1 := by
      rcases hm with hm | hm
      · left; exact_mod_cast hm
      · right; exact_mod_cast hm
    rcases e with e | e <;> rw [e]
    · rw [mul_add, add_sub_cancel_left, mul_one, abs_of_pos h0]
    · rw [mul_sub, sub_sub_cancel_left, mul_one, abs_neg, abs_of_pos h0]
  have hA : 1 ≤ profA h α B₀ x := hB.trans (profA_ge h0.le x)
  have hs := profile_shift h0 h1 hB (stretch_range α h0.le (x.1 + x.2)).1 hg hz
  have hd := (profile_pow_diff (ζ := 0.01) h0 h1 hA (S := profA h α B₀ y) hs
    (by norm_num) (by norm_num)).2
  unfold profW
  rw [Real.log_exp, Real.log_exp, sub_sub_sub_cancel_right]
  refine hd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (profA_ge h0.le x) (by norm_num)

private theorem profile_potential_bound {h α B₀ : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 10) (hB : 1 ≤ B₀)
    (hcar : ∀ n : ℤ, carrier h α n ≠ 0) (x : ℤ × ℤ) :
    |profV h α B₀ x| ≤ 500 * profA h α B₀ x ^ (2 * 0.01 - 1 : ℝ) := by
  set n := x.1 + x.2 with hn
  set z := h * ((x.1 : ℝ) - x.2) with hz
  have hA : profA h α B₀ x = B₀ + stretch h α n + z ^ 2 := rfl
  have core := profile_core (ζ := 0.01) α h0 h1 hB (by norm_num) (by norm_num) n z (hcar n)
  simp only at core
  rw [← hA] at core
  set E := fun (m : ℤ) (z' : ℝ) =>
    Real.exp (profA h α B₀ x ^ (0.01 : ℝ) - (B₀ + stretch h α m + z' ^ 2) ^ (0.01 : ℝ)) with hE
  have hsite : ∀ (y : ℤ × ℤ) (m : ℤ) (z' : ℝ), y.1 + y.2 = m → h * ((y.1 : ℝ) - y.2) = z' →
      profPhi h α B₀ y =
        profPhi h α B₀ x * (E m z' * (carrier h α m / carrier h α n)) := by
    intro y m z' hm hz'
    have hAy : profA h α B₀ y = B₀ + stretch h α m + z' ^ 2 := by
      unfold profA; rw [hm, hz']
    have hW : (profW h α B₀ y)⁻¹ = (profW h α B₀ x)⁻¹ * E m z' := by
      simp only [profW, hE, hAy, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    unfold profPhi
    rw [hm, ← hn, hW]
    have := hcar n
    field_simp
  have hphi : profPhi h α B₀ x ≠ 0 := by
    unfold profPhi profW
    exact mul_ne_zero (inv_ne_zero (Real.exp_pos _).ne') (hcar _)
  have s1 := hsite (x.1 + 1, x.2) (n + 1) (z + h) (by simp only [n]; ring)
    (by simp only [z]; push_cast; ring)
  have s2 := hsite (x.1 - 1, x.2) (n - 1) (z - h) (by simp only [n]; ring)
    (by simp only [z]; push_cast; ring)
  have s3 := hsite (x.1, x.2 + 1) (n + 1) (z - h) (by simp only [n]; ring)
    (by simp only [z]; push_cast; ring)
  have s4 := hsite (x.1, x.2 - 1) (n - 1) (z + h) (by simp only [n]; ring)
    (by simp only [z]; push_cast; ring)
  have hrec : carrier h α (n + 1) / carrier h α n + carrier h α (n - 1) / carrier h α n =
      2 - h ^ 2 / 2 := (profile_carrier α h0 h1 n (hcar n)).1
  set rp := carrier h α (n + 1) / carrier h α n
  set rm := carrier h α (n - 1) / carrier h α n
  have hV : profV h α B₀ x = (h ^ 2)⁻¹ *
      (((E (n + 1) (z + h) - 1) * rp + (E (n - 1) (z + h) - 1) * rm) +
        ((E (n + 1) (z - h) - 1) * rp + (E (n - 1) (z - h) - 1) * rm)) := by
    have hh : h ≠ 0 := h0.ne'
    unfold profV
    rw [s1, s2, s3, s4, div_eq_iff hphi]
    have erm : rm = 2 - h ^ 2 / 2 - rp := by linarith
    rw [erm]
    field_simp
    ring
  rw [hV, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (h ^ 2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left core (by positivity)).trans_eq ?_
  have hh : h ≠ 0 := h0.ne'
  field_simp

/-- The first two bounds of (45.6) [eq:P47], at every site and uniformly in the values of the
carrier. -/
theorem profile_bounds : ∃ C B₁ h₀ : ℝ, 0 < C ∧ 1 ≤ B₁ ∧ 0 < h₀ ∧ ∀ h α B₀ : ℝ, 0 < h → h ≤ h₀ →
    B₁ ≤ B₀ → (∀ n : ℤ, carrier h α n ≠ 0) → ∀ x : ℤ × ℤ,
    (∀ y : ℤ × ℤ, |y.1 - x.1| + |y.2 - x.2| = 1 →
      |Real.log (profW h α B₀ y) - Real.log (profW h α B₀ x)| ≤ C * h * B₀ ^ (0.01 - 1 / 2 : ℝ)) ∧
    |profV h α B₀ x| ≤ C * profA h α B₀ x ^ (2 * 0.01 - 1 : ℝ) := by
  refine ⟨500, 1, 1 / 10, by norm_num, le_rfl, by norm_num, fun h α B₀ h0 h1 hB hcar x => ?_⟩
  refine ⟨fun y hxy => ?_, profile_potential_bound h0 h1 hB hcar x⟩
  refine (profile_log_bound h0 h1 hB x y hxy).trans ?_
  have : 0 ≤ h * B₀ ^ (0.01 - 1 / 2 : ℝ) := mul_nonneg h0.le (Real.rpow_nonneg (by linarith) _)
  linarith

/-! ### The mass bound -/

private theorem profile_sum_nat {β h R : ℝ} (hβ : 1 < β) (h0 : 0 < h) (h1 : h ≤ 1) (hR : 1 ≤ R)
    (K : ℕ) :
    h * ∑ k ∈ Finset.range K, (R + h * k) ^ (-β) ≤ 2 ^ β / (β - 1) * R ^ (1 - β) := by
  set f := fun k : ℕ => (R + h * k) ^ (1 - β) with hf
  have hC : 0 ≤ 2 ^ β / (β - 1) := div_nonneg (by positivity) (by linarith)
  have term : ∀ k : ℕ, h * (R + h * k) ^ (-β) ≤ 2 ^ β / (β - 1) * (f k - f (k + 1)) := by
    intro k
    set a := R + h * k with ha
    have ha1 : 1 ≤ a := by
      have : 0 ≤ h * (k : ℝ) := by positivity
      linarith
    have ha0 : 0 < a := by linarith
    have hb : f (k + 1) = (a + h) ^ (1 - β) := by
      simp only [hf, ha]; push_cast; ring_nf
    set b := a + h with hbdef
    have hb0 : 0 < b := by linarith
    have s1 : a ^ (-β) ≤ 2 ^ β * b ^ (-β) := by
      have c1 : (2 * a) ^ (-β) ≤ b ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hb0 (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) ha0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at c1
      have c2 := mul_le_mul_of_nonneg_left c1 (by positivity : (0 : ℝ) ≤ 2 ^ β)
      rwa [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne',
        one_mul] at c2
    have s2 : (β - 1) * h * b ^ (-β) ≤ a ^ (1 - β) - b ^ (1 - β) := by
      have e1 : a ^ (1 - β) = b ^ (1 - β) * Real.exp (Real.log (a / b) * (1 - β)) := by
        rw [← Real.rpow_def_of_pos (div_pos ha0 hb0), ← Real.mul_rpow hb0.le
          (div_pos ha0 hb0).le, mul_div_cancel₀ _ hb0.ne']
      have e2 : b ^ (1 - β) * (h / b) = h * b ^ (-β) := by
        rw [show (1 - β) = -β + 1 by ring, Real.rpow_add_one hb0.ne']
        field_simp
      have c1 : Real.log (a / b) ≤ -(h / b) := by
        refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans_eq ?_
        rw [hbdef] at hb0 ⊢
        field_simp
        ring
      have c2 : 1 + (β - 1) * (h / b) ≤ Real.exp (Real.log (a / b) * (1 - β)) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        have := mul_le_mul_of_nonneg_left c1 (by linarith : (0 : ℝ) ≤ β - 1)
        linarith
      have c3 := mul_le_mul_of_nonneg_left c2 (Real.rpow_nonneg hb0.le (1 - β))
      rw [← e1] at c3
      have e3 : b ^ (1 - β) * (1 + (β - 1) * (h / b)) =
          b ^ (1 - β) + (β - 1) * (b ^ (1 - β) * (h / b)) := by ring
      rw [e3, e2] at c3
      linarith
    have hfk : f k = a ^ (1 - β) := rfl
    rw [hfk, hb, div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < β - 1)]
    have s3 := mul_le_mul_of_nonneg_left s1
      (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ β - 1))
    have s4 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 2 ^ β)
    linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ => term k).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' f]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h2 : f 0 = R ^ (1 - β) := by simp [hf]
  have h3 : 0 ≤ f K := Real.rpow_nonneg (by
    have : 0 ≤ h * (K : ℝ) := by positivity
    linarith) _
  linarith

private theorem profile_sum_int {β h R : ℝ} (hβ : 1 < β) (h0 : 0 < h) (h1 : h ≤ 1) (hR : 1 ≤ R)
    (F : Finset ℤ) :
    h * ∑ n ∈ F, (R + h * |(n : ℝ)|) ^ (-β) ≤ 2 * (2 ^ β / (β - 1)) * R ^ (1 - β) := by
  set u := fun k : ℕ => (R + h * k) ^ (-β) with hu
  have hu0 : ∀ k, 0 ≤ u k := fun k => Real.rpow_nonneg (by
    have : 0 ≤ h * (k : ℝ) := by positivity
    linarith) _
  have e : ∀ n : ℤ, (R + h * |(n : ℝ)|) ^ (-β) = u n.natAbs := fun n => by
    simp only [hu, Nat.cast_natAbs, Int.cast_abs]
  set K := F.sup Int.natAbs + 1
  have part : ∀ G : Finset ℤ, G ⊆ F → Set.InjOn Int.natAbs G →
      ∑ n ∈ G, u n.natAbs ≤ ∑ k ∈ Finset.range K, u k := by
    intro G hG hinj
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hu0 k
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (hG hn)))
  have p1 := part (F.filter fun n => 0 ≤ n) (Finset.filter_subset _ _) (by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    lia)
  have p2 := part (F.filter fun n => ¬0 ≤ n) (Finset.filter_subset _ _) (by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    lia)
  have hs := profile_sum_nat hβ h0 h1 hR K
  rw [Finset.sum_congr rfl fun n _ => e n,
    ← Finset.sum_filter_add_sum_filter_not F (fun n => 0 ≤ n)]
  have := mul_le_mul_of_nonneg_left (add_le_add p1 p2) h0.le
  simp only [hu] at this hs ⊢
  linarith

/-- The last bound of (45.6) [eq:P47], for every finite set of sites. -/
theorem profile_mass : ∃ C B₁ h₀ : ℝ, 0 < C ∧ 1 ≤ B₁ ∧ 0 < h₀ ∧ ∀ h α B₀ : ℝ, 0 < h → h ≤ h₀ →
    B₁ ≤ B₀ → (∀ n : ℤ, carrier h α n ≠ 0) → ∀ S : Finset (ℤ × ℤ),
    h ^ 2 * ∑ x ∈ S, profV h α B₀ x ^ 2 ≤ C * B₀ ^ (4 * 0.01 - 1 / 2 : ℝ) := by
  set K1 : ℝ := 2 * (2 ^ (1.3 : ℝ) / (1.3 - 1)) with hK1
  set K2 : ℝ := 2 * (2 ^ (1.32 : ℝ) / (1.32 - 1)) with hK2
  have hK10 : 0 < K1 := mul_pos two_pos (div_pos (by positivity) (by norm_num))
  have hK20 : 0 < K2 := mul_pos two_pos (div_pos (by positivity) (by norm_num))
  refine ⟨500 ^ 2 * 8 ^ (1.3 : ℝ) * 2 ^ (0.66 : ℝ) * 2 ^ (0.16 : ℝ) * K1 * K2, 4, 1 / 10,
    by positivity, by norm_num, by norm_num, fun h α B₀ h0 h1 hB hcar S => ?_⟩
  have hB0 : 0 < B₀ := by linarith
  set s := √(B₀ / 2) with hsdef
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by linarith)
  have hs0 : 0 < s := by linarith
  set F := fun n : ℤ => (4 * B₀ + h * |(n : ℝ)|) ^ (-(1.3 : ℝ)) with hF
  set G := fun m : ℤ => (s + h * |(m : ℝ)|) ^ (-(1.32 : ℝ)) with hG
  have hF0 : ∀ n, 0 ≤ F n := fun n => Real.rpow_nonneg (by positivity) _
  have hG0 : ∀ m, 0 ≤ G m := fun m => Real.rpow_nonneg (by positivity) _
  set c : ℝ := 500 ^ 2 * 8 ^ (1.3 : ℝ) * 2 ^ (0.66 : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have term : ∀ x : ℤ × ℤ, profV h α B₀ x ^ 2 ≤ c * (F (x.1 + x.2) * G (x.1 - x.2)) := by
    intro x
    set n := x.1 + x.2 with hn
    set m := x.1 - x.2 with hm
    set A := profA h α B₀ x with hAdef
    have hA0 : 0 < A := hB0.trans_le (profA_ge h0.le x)
    have hV := profile_potential_bound h0 h1 (by linarith : 1 ≤ B₀) hcar x
    rw [← hAdef] at hV
    have hV2 : profV h α B₀ x ^ 2 ≤ 500 ^ 2 * (A ^ (-(1.3 : ℝ)) * A ^ (-(0.66 : ℝ))) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hV 2).trans_eq ?_
      rw [mul_pow, sq (A ^ (2 * 0.01 - 1 : ℝ)), ← Real.rpow_add hA0, ← Real.rpow_add hA0]
      norm_num
    have hz : (h * (m : ℝ)) ^ 2 = (h * |(m : ℝ)|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    have hA : A = B₀ + stretch h α n + (h * |(m : ℝ)|) ^ 2 := by
      rw [← hz, hAdef, hn, hm]; unfold profA; push_cast; ring
    have hg := stretch_lower α h0 h1 n
    have hg0 := (stretch_range α h0.le n).1
    have low1 : (4 * B₀ + h * |(n : ℝ)|) / 8 ≤ A := by
      have := sq_nonneg (h * |(m : ℝ)|)
      linarith
    have low2 : (s + h * |(m : ℝ)|) ^ 2 / 2 ≤ A := by
      have hs2 : s ^ 2 = B₀ / 2 := Real.sq_sqrt (by linarith)
      nlinarith [sq_nonneg (s - h * |(m : ℝ)|)]
    have q1 : A ^ (-(1.3 : ℝ)) ≤ 8 ^ (1.3 : ℝ) * F n := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) low1 (by norm_num)).trans_eq ?_
      simp only [hF]
      rw [Real.div_rpow (by positivity) (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), div_inv_eq_mul, mul_comm]
    have q2 : A ^ (-(0.66 : ℝ)) ≤ 2 ^ (0.66 : ℝ) * G m := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) low2 (by norm_num)).trans_eq ?_
      simp only [hG]
      rw [Real.div_rpow (by positivity) (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm,
        ← Real.rpow_natCast_mul (by positivity)]
      norm_num
    refine hV2.trans ?_
    have := mul_le_mul q1 q2 (Real.rpow_nonneg hA0.le _)
      (mul_nonneg (by positivity) (hF0 n))
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [hc]; ring
  set φ := fun x : ℤ × ℤ => (x.1 + x.2, x.1 - x.2) with hφ
  have hinj : Set.InjOn φ S := by
    intro a _ b _ hab
    simp only [hφ, Prod.mk.injEq] at hab
    exact Prod.ext (by lia) (by lia)
  set N := S.image fun x : ℤ × ℤ => x.1 + x.2 with hN
  set M := S.image fun x : ℤ × ℤ => x.1 - x.2 with hM
  have hsub : S.image φ ⊆ N ×ˢ M := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  have hsum : ∑ x ∈ S, profV h α B₀ x ^ 2 ≤ c * ((∑ n ∈ N, F n) * ∑ m ∈ M, G m) := by
    refine (Finset.sum_le_sum fun x _ => term x).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have := Finset.sum_image (f := fun q : ℤ × ℤ => F q.1 * G q.2) hinj
    refine this.symm.trans_le ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg (hF0 _) (hG0 _)
  have hn := profile_sum_int (β := 1.3) (R := 4 * B₀) (by norm_num) h0 (by linarith)
    (by linarith) N
  have hm := profile_sum_int (β := 1.32) (R := s) (by norm_num) h0 (by linarith) hs1 M
  rw [← hK1] at hn
  rw [← hK2] at hm
  have hn' : h * ∑ n ∈ N, F n ≤ K1 * B₀ ^ (1 - 1.3 : ℝ) :=
    hn.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB0 (by linarith) (by norm_num)) hK10.le)
  have es : s ^ (1 - 1.32 : ℝ) = 2 ^ (0.16 : ℝ) * B₀ ^ (-(0.16 : ℝ)) := by
    rw [hsdef, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.div_rpow hB0.le (by norm_num)]
    rw [show (1 / 2 * (1 - 1.32) : ℝ) = -0.16 by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  rw [es] at hm
  have eB : B₀ ^ (1 - 1.3 : ℝ) * B₀ ^ (-(0.16 : ℝ)) = B₀ ^ (4 * 0.01 - 1 / 2 : ℝ) := by
    rw [← Real.rpow_add hB0]; norm_num
  have hFsum : 0 ≤ h * ∑ n ∈ N, F n := mul_nonneg h0.le (Finset.sum_nonneg fun n _ => hF0 n)
  have hGsum : 0 ≤ h * ∑ m ∈ M, G m := mul_nonneg h0.le (Finset.sum_nonneg fun m _ => hG0 m)
  calc h ^ 2 * ∑ x ∈ S, profV h α B₀ x ^ 2
      ≤ h ^ 2 * (c * ((∑ n ∈ N, F n) * ∑ m ∈ M, G m)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = c * ((h * ∑ n ∈ N, F n) * (h * ∑ m ∈ M, G m)) := by ring
    _ ≤ c * ((K1 * B₀ ^ (1 - 1.3 : ℝ)) * (K2 * (2 ^ (0.16 : ℝ) * B₀ ^ (-(0.16 : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hn' hm hGsum (hFsum.trans hn')) hc0
    _ = c * 2 ^ (0.16 : ℝ) * K1 * K2 * (B₀ ^ (1 - 1.3 : ℝ) * B₀ ^ (-(0.16 : ℝ))) := by ring
    _ = _ := by rw [eB]

/-! ### The weight far from the centre -/

/-- The weight outside the half rectangle: `W ≥ e^{c u^{0.005}}` at `B₀ = u^{0.4}`. -/
theorem profile_weight : ∃ c u₀ h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h α u : ℝ, 0 < h → h ≤ h₀ → u₀ ≤ u →
    ∀ x : ℤ × ℤ, (Real.sqrt u / 2 ≤ h * |(x.1 + x.2 : ℝ)| ∨
      Real.sqrt (Real.sqrt u) / 2 ≤ h * |(x.1 - x.2 : ℝ)|) →
    Real.exp (c * u ^ (0.005 : ℝ)) ≤ profW h α (u ^ (0.4 : ℝ)) x := by
  refine ⟨1 / 4, 4 ^ 1000, 1 / 10, by norm_num, by norm_num, fun h α u h0 h1 hu x hx => ?_⟩
  have hu4 : (4096 : ℝ) ≤ u :=
    calc (4096 : ℝ) = 4 ^ 6 := by norm_num
      _ ≤ 4 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ u := hu
  have h4 : 4 ≤ u ^ (0.001 : ℝ) := by
    have c1 : ((4 : ℝ) ^ (1000 : ℕ)) ^ (0.001 : ℝ) ≤ u ^ (0.001 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hu (by norm_num)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4),
      show ((1000 : ℕ) : ℝ) * 0.001 = 1 by norm_num, Real.rpow_one] at c1
    exact c1
  clear hu
  have hu0 : 0 < u := by linarith
  have hr : 64 ≤ √u := by
    have e : (64 : ℝ) = √4096 := by
      rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e]
    exact Real.sqrt_le_sqrt hu4
  have hg0 := (stretch_range α h0.le (x.1 + x.2)).1
  have hB0 : 0 ≤ u ^ (0.4 : ℝ) := Real.rpow_nonneg hu0.le _
  have hz2 := sq_nonneg (h * ((x.1 : ℝ) - x.2))
  have hA : √u / 32 ≤ profA h α (u ^ (0.4 : ℝ)) x := by
    unfold profA
    rcases hx with hx | hx
    · have hg := stretch_lower α h0 h1 (x.1 + x.2)
      rw [Int.cast_add] at hg
      linarith
    · have h2 : (√(√u) / 2) ^ 2 ≤ (h * |(x.1 : ℝ) - x.2|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx 2
      rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg u), mul_pow, sq_abs, ← mul_pow] at h2
      linarith
  have h32 : (32 : ℝ) ^ (0.01 : ℝ) ≤ 2 := by
    have c1 : (32 : ℝ) ^ (0.01 : ℝ) ≤ (2 ^ (100 : ℕ) : ℝ) ^ (0.01 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at c1
    norm_num at c1 ⊢
    exact c1
  set v := u ^ (0.005 : ℝ) with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg hu0.le _
  have e1 : (√u) ^ (0.01 : ℝ) = v := by
    rw [hv, Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]; norm_num
  have e2 : (u ^ (0.4 : ℝ)) ^ (0.01 : ℝ) * u ^ (0.001 : ℝ) = v := by
    rw [hv, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]; norm_num
  have low : v / 2 ≤ profA h α (u ^ (0.4 : ℝ)) x ^ (0.01 : ℝ) := by
    have c1 := Real.rpow_le_rpow (by positivity) hA (by norm_num : (0 : ℝ) ≤ 0.01)
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by norm_num), e1] at c1
    exact (div_le_div_of_nonneg_left hv0 (by positivity) h32).trans c1
  have up : (u ^ (0.4 : ℝ)) ^ (0.01 : ℝ) ≤ v / 4 := by
    have := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hB0 (0.01 : ℝ))
    linarith
  unfold profW
  exact Real.exp_le_exp.2 (by linarith)

end AndersonEdge.Packet
