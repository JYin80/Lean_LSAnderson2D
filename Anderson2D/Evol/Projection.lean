module

public import Anderson2D.Evol.Physical
public import Anderson2D.Evol.Local
public import Anderson2D.Evol.Root
public import Anderson2D.Grid.Tools
public import Anderson2D.Grid.Dilation
public import Anderson2D.Grid.Azuma
public import Anderson2D.Free.GapLower
public import Anderson2D.Free.Root
public import Anderson2D.Free.Moments
public import Anderson2D.Fourier.Multiplier
public import Anderson2D.Free.Conv

/-!
# The high-frequency projection in the drift estimate

The multiplier `V̂`, the projection `Π` onto its large frequencies and the masses `Z'_i` of §13.5,
with the estimates (13.22) and (13.23).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol
variable {l : ℕ} [NeZero l]

/-- The multiplier `V̂(ξ)` of `V = ηF^{∘3}` of §13.5. -/
def vHat (L : ℕ) [NeZero L] (z : ℂ) (ξ : Site L) : ℂ :=
  ∑ x : Site L, (z.im : ℂ) * freeKernel L z 0 x ^ 3 * phase L ξ x

/-- The projection `Π` onto the frequencies with `|V̂| > √Y` of §13.5. -/
def highProj (L : ℕ) [NeZero L] (z : ℂ) (Y : ℝ) : Matrix (Site L) (Site L) ℂ := by
  classical
  exact of fun x y => ((L : ℂ) ^ 2)⁻¹ *
    ∑ ξ ∈ Finset.univ.filter (fun ξ : Site L => Real.sqrt Y < ‖vHat L z ξ‖),
      phase L ξ x * star (phase L ξ y)

/-- `Z'_i = ‖Π a'_i‖²_{2,#}`, `a'_i = √β̃ G̃e_i`, of §13.5. -/
def projMass (L : ℕ) [NeZero L] (z : ℂ) (Y βt : ℝ) (Gt : Matrix (Site L) (Site L) ℂ)
    (i : Site L) : ℝ :=
  ∑ x, ‖(highProj L z Y *ᵥ fun j => ((Real.sqrt βt : ℝ) : ℂ) * Gt j i) x‖ ^ 2

/-- `V̂` is even, `V̂(−ξ) = V̂(ξ)`, so the frequency set of `Π` is symmetric (§13.5). -/
theorem vHat_neg (L : ℕ) [NeZero L] (z : ℂ) (ξ : Site L) : vHat L z (-ξ) = vHat L z ξ := by
  have hph : ∀ k x : Site L, phase L (-k) x = phase L k (-x) := fun k x => by
    simp only [phase, Prod.fst_neg, Prod.snd_neg, neg_mul, mul_neg]
  have hF : ∀ x : Site L, freeKernel L z 0 (-x) = freeKernel L z 0 x := fun x => by
    simp only [freeKernel, of_apply, zero_sub, neg_neg]
    congr 1
    rw [← Equiv.sum_comp (Equiv.neg (Site L))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.neg_apply, hph, dispersion_neg]
  unfold vHat
  rw [← Equiv.sum_comp (Equiv.neg (Site L))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.neg_apply, hph, neg_neg, hF]

/-! ### Characters and translation-invariant matrices -/

/-- The translation-invariant matrix `L⁻² ∑_k e^{ip_k·(a − b)} g(k)` with multiplier `g`. -/
def projection_conv (L : ℕ) [NeZero L] (g : Site L → ℂ) : Matrix (Site L) (Site L) ℂ :=
  of fun a b => ((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, phase L k (a - b) * g k

section Characters

variable {L : ℕ} [NeZero L]

private theorem pj_phase_comm (k x : Site L) : phase L k x = phase L x k := by
  simp only [phase, mul_comm]

private theorem pj_phase_add (k x y : Site L) :
    phase L k (x + y) = phase L k x * phase L k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem pj_conj_phase (k x : Site L) :
    (starRingEnd ℂ) (phase L k x) = phase L k (-x) := by
  simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj]

private theorem pj_phase_negk (k x : Site L) : phase L (-k) x = phase L k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, neg_mul, mul_neg]

private theorem pj_L2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L))

private theorem pj_L2r : (0 : ℝ) < (L : ℝ) ^ 2 := by
  have : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  positivity

/-- Orthogonality of the characters. -/
private theorem pj_phase_orth (k k' : Site L) :
    ∑ c : Site L, phase L k (-c) * phase L k' c = if k = k' then (L : ℂ) ^ 2 else 0 := by
  have h : ∀ c : Site L, phase L k (-c) * phase L k' c = phase L (k' - k) c := fun c => by
    rw [← pj_phase_negk, pj_phase_comm (-k), pj_phase_comm k', ← pj_phase_add, neg_add_eq_sub,
      pj_phase_comm]
  simp only [h, phase_sum]
  by_cases hk : k = k'
  · simp [hk]
  · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hk)), ite_eq_right hk]

private theorem pj_conv_apply (g : Site L → ℂ) (a b : Site L) :
    projection_conv L g a b = ((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, phase L k (a - b) * g k := rfl

/-- The multiplier `1` gives the identity. -/
private theorem pj_conv_one : projection_conv L (fun _ => 1) = 1 := by
  ext a b
  rw [pj_conv_apply]
  simp only [mul_one]
  rw [Finset.sum_congr rfl fun k _ => pj_phase_comm k (a - b), phase_sum]
  by_cases h : a = b
  · subst h
    simp
  · rw [ite_eq_right (sub_ne_zero.mpr h), mul_zero, one_apply_ne h]

/-- Products of translation-invariant matrices multiply the multipliers. -/
private theorem pj_conv_mul (g h : Site L → ℂ) :
    projection_conv L g * projection_conv L h = projection_conv L (fun k => g k * h k) := by
  ext a b
  have key : ∀ k k' : Site L, ∑ c, phase L k (a - c) * phase L k' (c - b) =
      if k = k' then (L : ℂ) ^ 2 * phase L k (a - b) else 0 := by
    intro k k'
    have e : ∀ c, phase L k (a - c) * phase L k' (c - b) =
        (phase L k a * phase L k' (-b)) * (phase L k (-c) * phase L k' c) := fun c => by
      rw [sub_eq_add_neg a, sub_eq_add_neg c, pj_phase_add, pj_phase_add]
      ring
    rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.mul_sum, pj_phase_orth]
    split_ifs with hk
    · subst hk
      rw [sub_eq_add_neg, pj_phase_add]
      ring
    · rw [mul_zero]
  rw [Matrix.mul_apply]
  simp only [pj_conv_apply]
  have e1 : ∀ c, (((L : ℂ) ^ 2)⁻¹ * ∑ k, phase L k (a - c) * g k) *
      (((L : ℂ) ^ 2)⁻¹ * ∑ k', phase L k' (c - b) * h k') =
      ((L : ℂ) ^ 2)⁻¹ * ((L : ℂ) ^ 2)⁻¹ *
        ∑ k, ∑ k', g k * h k' * (phase L k (a - c) * phase L k' (c - b)) := fun c => by
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  have e2 : ∑ c, ∑ k, ∑ k', g k * h k' * (phase L k (a - c) * phase L k' (c - b)) =
      ∑ k, g k * h k * ((L : ℂ) ^ 2 * phase L k (a - b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, key, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [Finset.sum_congr rfl fun c _ => e1 c, ← Finset.mul_sum, e2, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := pj_L2 (L := L)
  field_simp

/-- The adjoint conjugates the multiplier. -/
private theorem pj_conv_conjTranspose (g : Site L → ℂ) :
    (projection_conv L g)ᴴ = projection_conv L (fun k => (starRingEnd ℂ) (g k)) := by
  ext a b
  rw [conjTranspose_apply, pj_conv_apply, pj_conv_apply, Complex.star_def, map_mul, map_sum]
  simp only [map_inv₀, map_pow, map_natCast, map_mul, pj_conj_phase, neg_sub]

/-- An even multiplier gives a symmetric matrix. -/
private theorem pj_conv_symm (g : Site L → ℂ) (hg : ∀ k, g (-k) = g k) (a b : Site L) :
    projection_conv L g b a = projection_conv L g a b := by
  rw [pj_conv_apply, pj_conv_apply]
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Site L))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.neg_apply, hg, pj_phase_negk, neg_sub]

/-- Parseval for a column: `∑_a |M_ab|² = L⁻² ∑_k |g(k)|²`. -/
private theorem pj_conv_col (g : Site L → ℂ) (b : Site L) :
    ∑ a, ‖projection_conv L g a b‖ ^ 2 = ((L : ℝ) ^ 2)⁻¹ * ∑ k, ‖g k‖ ^ 2 := by
  rw [← sum_norm_sq_fourier g 0]
  refine Fintype.sum_equiv (Equiv.subLeft b) _ _ fun a => ?_
  rw [pj_conv_apply, Equiv.subLeft_apply, zero_sub, neg_sub]

/-- A translation-invariant matrix applied to a vector. -/
private theorem pj_conv_mulVec (g x : Site L → ℂ) (a : Site L) :
    (projection_conv L g *ᵥ x) a =
      projection_conv L (fun k => g k * ∑ b, phase L k (-b) * x b) a 0 := by
  simp only [mulVec, dotProduct, pj_conv_apply, sub_zero, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  rw [sub_eq_add_neg, pj_phase_add]
  ring

/-- The norm of a translation-invariant matrix is at most the size of its multiplier. -/
private theorem pj_conv_opNorm (g : Site L → ℂ) {t : ℝ} (hg : ∀ k, ‖g k‖ ≤ t) :
    OpNormLe (projection_conv L g) t := by
  intro x
  set xh : Site L → ℂ := fun k => ∑ b, phase L k (-b) * x b with hxh
  have h1 : ∑ a, ‖(projection_conv L g *ᵥ x) a‖ ^ 2 =
      ((L : ℝ) ^ 2)⁻¹ * ∑ k, ‖g k * xh k‖ ^ 2 := by
    simp only [pj_conv_mulVec]
    exact pj_conv_col _ 0
  have h2 : ∑ a, ‖x a‖ ^ 2 = ((L : ℝ) ^ 2)⁻¹ * ∑ k, ‖xh k‖ ^ 2 := by
    have e : ∀ a, x a = projection_conv L (fun k => 1 * xh k) a 0 := fun a => by
      rw [← pj_conv_mulVec, pj_conv_one, one_mulVec]
    simp only [e]
    rw [pj_conv_col]
    simp only [one_mul]
  rw [h1, h2, ← mul_assoc, mul_comm (t ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr pj_L2r.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hg k) 2) (sq_nonneg _)

/-- The free kernel is the translation-invariant matrix of `(e − z)⁻¹`. -/
private theorem pj_F_eq (z : ℂ) :
    freeKernel L z = projection_conv L (fun k => ((dispersion L k : ℂ) - z)⁻¹) := rfl

/-- The free kernel is symmetric. -/
private theorem pj_F_symm (z : ℂ) (a b : Site L) : freeKernel L z b a = freeKernel L z a b := by
  rw [pj_F_eq]
  exact pj_conv_symm _ (fun k => by rw [dispersion_neg]) a b

/-- `Π` is the translation-invariant matrix of the indicator of `|V̂| > √Y`. -/
private theorem pj_highProj_eq (z : ℂ) (Y : ℝ) :
    highProj L z Y =
      projection_conv L (fun ξ => if Real.sqrt Y < ‖vHat L z ξ‖ then 1 else 0) := by
  ext x y
  simp only [highProj, of_apply, pj_conv_apply]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  split_ifs <;> simp [sub_eq_add_neg, pj_phase_add, pj_conj_phase]

/-- `V = ηF^{∘3}` is the translation-invariant matrix of `V̂`. -/
private theorem pj_V_eq (z : ℂ) :
    (of fun a b => (z.im : ℂ) * freeKernel L z a b ^ 3 : Matrix (Site L) (Site L) ℂ) =
      projection_conv L (vHat L z) := by
  ext a b
  have hF : freeKernel L z 0 (b - a) = freeKernel L z a b := by
    simp only [freeKernel, of_apply, zero_sub, neg_sub]
  have hsum : ∀ x, ∑ ξ, phase L ξ (a - b) * phase L ξ x =
      if x = b - a then (L : ℂ) ^ 2 else 0 := fun x => by
    rw [Finset.sum_congr rfl fun ξ _ => (pj_phase_add ξ (a - b) x).symm,
      Finset.sum_congr rfl fun ξ _ => pj_phase_comm ξ _, phase_sum]
    have hiff : a - b + x = 0 ↔ x = b - a := by
      constructor
      · intro h
        calc x = (a - b + x) - (a - b) := by abel
          _ = b - a := by rw [h]; abel
      · intro h
        rw [h]
        abel
    simp only [hiff]
  have e : ∀ x, ∑ ξ, phase L ξ (a - b) * ((z.im : ℂ) * freeKernel L z 0 x ^ 3 * phase L ξ x) =
      (z.im : ℂ) * freeKernel L z 0 x ^ 3 * (if x = b - a then (L : ℂ) ^ 2 else 0) := fun x => by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  have e2 : ∑ k, phase L k (a - b) * vHat L z k =
      (z.im : ℂ) * freeKernel L z a b ^ 3 * (L : ℂ) ^ 2 := by
    simp only [vHat, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [e, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hF]
  rw [of_apply, pj_conv_apply, e2]
  have : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp

/-- Parseval for `V̂`: `∑_ξ |V̂(ξ)|² = L² ∑_x |ηF_{0x}³|²`. -/
private theorem pj_vHat_parseval (z : ℂ) :
    ∑ ξ, ‖vHat L z ξ‖ ^ 2 = (L : ℝ) ^ 2 * ∑ x, ‖(z.im : ℂ) * freeKernel L z 0 x ^ 3‖ ^ 2 := by
  have h := pj_conv_col (fun x => (z.im : ℂ) * freeKernel L z 0 x ^ 3) 0
  have e : ∀ a, projection_conv L (fun x => (z.im : ℂ) * freeKernel L z 0 x ^ 3) a 0 =
      ((L : ℂ) ^ 2)⁻¹ * vHat L z a := fun a => by
    rw [pj_conv_apply, sub_zero, vHat]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [pj_phase_comm]; ring
  simp only [e] at h
  have hn : ∀ w : ℂ, ‖((L : ℂ) ^ 2)⁻¹ * w‖ ^ 2 = (((L : ℝ) ^ 2)⁻¹) ^ 2 * ‖w‖ ^ 2 := fun w => by
    rw [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast]
  simp only [hn] at h
  rw [← Finset.mul_sum] at h
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  calc ∑ ξ, ‖vHat L z ξ‖ ^ 2 = ((L : ℝ) ^ 2) ^ 2 * ((((L : ℝ) ^ 2)⁻¹) ^ 2 *
        ∑ ξ, ‖vHat L z ξ‖ ^ 2) := by field_simp
    _ = ((L : ℝ) ^ 2) ^ 2 * (((L : ℝ) ^ 2)⁻¹ *
        ∑ x, ‖(z.im : ℂ) * freeKernel L z 0 x ^ 3‖ ^ 2) := by rw [h]
    _ = _ := by field_simp

end Characters

/-! ### Finite inequalities and operator bounds -/

/-- Cauchy–Schwarz for complex sums: `|∑ xy|² ≤ (∑|x|²)(∑|y|²)`. -/
private theorem pj_ccs {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖ ^ 2) * ∑ i ∈ s, ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, x i * y i‖ ≤ ∑ i ∈ s, ‖x i‖ * ‖y i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- `‖AB‖ ≤ ‖A‖‖B‖`. -/
private theorem pj_op_mul {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hA : OpNormLe A s)
    (hB : OpNormLe B t) : OpNormLe (A * B) (s * t) := by
  intro x
  rw [← mulVec_mulVec]
  calc _ ≤ s ^ 2 * ∑ a, ‖(B *ᵥ x) a‖ ^ 2 := hA _
    _ ≤ s ^ 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) := mul_le_mul_of_nonneg_left (hB x) (sq_nonneg s)
    _ = _ := by ring

/-- The unweighted Schur test: row and column sums of `|T|` at most `t`. -/
private theorem pj_schur {T : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hrow : ∀ a, ∑ b, ‖T a b‖ ≤ t) (hcol : ∀ b, ∑ a, ‖T a b‖ ≤ t) : OpNormLe T t := by
  intro x
  have h1 : ∀ a, ‖(T *ᵥ x) a‖ ^ 2 ≤ t * ∑ b, ‖T a b‖ * ‖x b‖ ^ 2 := fun a => by
    have e : ‖(T *ᵥ x) a‖ ≤ ∑ b, ‖T a b‖ * ‖x b‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => Real.sqrt ‖T a b‖)
      (fun b => Real.sqrt ‖T a b‖ * ‖x b‖)
    have e1 : ∀ b, Real.sqrt ‖T a b‖ * (Real.sqrt ‖T a b‖ * ‖x b‖) = ‖T a b‖ * ‖x b‖ :=
      fun b => by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have e2 : ∀ b, Real.sqrt ‖T a b‖ ^ 2 = ‖T a b‖ := fun b => Real.sq_sqrt (norm_nonneg _)
    have e3 : ∀ b, (Real.sqrt ‖T a b‖ * ‖x b‖) ^ 2 = ‖T a b‖ * ‖x b‖ ^ 2 := fun b => by
      rw [mul_pow, e2]
    simp only [e1, e2, e3] at hcs
    calc _ ≤ (∑ b, ‖T a b‖ * ‖x b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e 2
      _ ≤ (∑ b, ‖T a b‖) * ∑ b, ‖T a b‖ * ‖x b‖ ^ 2 := hcs
      _ ≤ t * ∑ b, ‖T a b‖ * ‖x b‖ ^ 2 := mul_le_mul_of_nonneg_right (hrow a)
          (Finset.sum_nonneg fun b _ => by positivity)
  calc ∑ a, ‖(T *ᵥ x) a‖ ^ 2 ≤ ∑ a, t * ∑ b, ‖T a b‖ * ‖x b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = t * ∑ b, (∑ a, ‖T a b‖) * ‖x b‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ t * ∑ b, t * ‖x b‖ ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hcol b) (sq_nonneg _)) ht
    _ = t ^ 2 * ∑ a, ‖x a‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- `|xᵀMx| ≤ ‖x‖ ‖Mx‖` and so `≤ t‖x‖²` for `‖M‖ ≤ t`, `t ≥ 0`. -/
private theorem pj_form_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hM : OpNormLe M t) (x : Site l → ℂ) :
    ‖x ⬝ᵥ (M *ᵥ x)‖ ≤ t * ∑ a, ‖x a‖ ^ 2 := by
  have h := pj_ccs Finset.univ x (M *ᵥ x)
  have hX : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 : ‖x ⬝ᵥ (M *ᵥ x)‖ ^ 2 ≤ (t * ∑ a, ‖x a‖ ^ 2) ^ 2 := by
    calc ‖x ⬝ᵥ (M *ᵥ x)‖ ^ 2 ≤ (∑ a, ‖x a‖ ^ 2) * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) :=
          h.trans (mul_le_mul_of_nonneg_left (hM x) hX)
      _ = (t * ∑ a, ‖x a‖ ^ 2) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg ht hX) two_ne_zero).mp h2

/-! ### The projection `Π` -/

/-- The algebra of `Π` and `V`: `Π` is a real symmetric projection commuting with `V`, `‖Π‖ ≤ 1`,
`‖I − Π‖ ≤ 1` and `‖V(I − Π)‖ ≤ √Y`. -/
private theorem pj_proj (L : ℕ) [NeZero L] (z : ℂ) (Y : ℝ) :
    highProj L z Y * highProj L z Y = highProj L z Y ∧ (highProj L z Y)ᴴ = highProj L z Y ∧
      (∀ a b, highProj L z Y b a = highProj L z Y a b) ∧
      (∀ a b, (highProj L z Y a b).im = 0) ∧
      highProj L z Y * (of fun a b => (z.im : ℂ) * freeKernel L z a b ^ 3) =
        (of fun a b => (z.im : ℂ) * freeKernel L z a b ^ 3) * highProj L z Y ∧
      OpNormLe (highProj L z Y) 1 ∧ OpNormLe (1 - highProj L z Y) 1 ∧
      OpNormLe ((of fun a b => (z.im : ℂ) * freeKernel L z a b ^ 3) * (1 - highProj L z Y))
        (Real.sqrt Y) := by
  set ind : Site L → ℂ := fun ξ => if Real.sqrt Y < ‖vHat L z ξ‖ then 1 else 0 with hind
  have hP : highProj L z Y = projection_conv L ind := pj_highProj_eq z Y
  have hV := pj_V_eq (L := L) z
  have hI : 1 - highProj L z Y = projection_conv L (fun ξ => 1 - ind ξ) := by
    rw [hP]
    ext a b
    rw [← pj_conv_one, Matrix.sub_apply, pj_conv_apply, pj_conv_apply, pj_conv_apply,
      ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [mul_sub, mul_one]
  have hind2 : ∀ ξ, ind ξ * ind ξ = ind ξ := fun ξ => by
    simp only [hind]
    split_ifs <;> simp
  have hindc : ∀ ξ, (starRingEnd ℂ) (ind ξ) = ind ξ := fun ξ => by
    simp only [hind]
    split_ifs <;> simp
  have hindn : ∀ ξ, ind (-ξ) = ind ξ := fun ξ => by
    simp only [hind, vHat_neg]
  have hsymm : ∀ a b, highProj L z Y b a = highProj L z Y a b := fun a b => by
    rw [hP]
    exact pj_conv_symm ind hindn a b
  have hH : (highProj L z Y)ᴴ = highProj L z Y := by
    rw [hP, pj_conv_conjTranspose]
    simp only [hindc]
  refine ⟨by rw [hP, pj_conv_mul]; simp only [hind2], hH, hsymm, fun a b => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : star (highProj L z Y a b) = highProj L z Y a b := by
      have := congrFun (congrFun hH b) a
      rw [conjTranspose_apply] at this
      rw [this, hsymm]
    exact Complex.conj_eq_iff_im.mp h1
  · rw [hP, hV, pj_conv_mul, pj_conv_mul]
    simp only [mul_comm]
  · rw [hP]
    refine pj_conv_opNorm ind fun ξ => ?_
    simp only [hind]
    split_ifs <;> simp
  · rw [hI]
    refine pj_conv_opNorm _ fun ξ => ?_
    simp only [hind]
    split_ifs <;> simp
  · rw [hI, hV, pj_conv_mul]
    refine pj_conv_opNorm _ fun ξ => ?_
    simp only [hind]
    split_ifs with h
    · simp
    · rw [sub_zero, mul_one]
      exact not_lt.mp h

/-- `∑_x |Π_xi|² = L⁻² #{ξ : |V̂(ξ)| > √Y} ≤ η²∑_x|F_{x0}|⁶/Y` for `Y > 0`. -/
private theorem pj_proj_col (L : ℕ) [NeZero L] (z : ℂ) {Y : ℝ} (hY : 0 < Y) (i : Site L) :
    ∑ x, ‖highProj L z Y x i‖ ^ 2 ≤ z.im ^ 2 * (∑ x, ‖freeKernel L z x 0‖ ^ 6) / Y := by
  rw [pj_highProj_eq, pj_conv_col]
  have h1 : ∀ ξ, ‖(if Real.sqrt Y < ‖vHat L z ξ‖ then (1 : ℂ) else 0)‖ ^ 2 ≤
      ‖vHat L z ξ‖ ^ 2 / Y := fun ξ => by
    split_ifs with h
    · rw [norm_one, one_pow, le_div_iff₀ hY, one_mul]
      have h0 : 0 < ‖vHat L z ξ‖ := (Real.sqrt_nonneg _).trans_lt h
      exact ((Real.sqrt_lt' h0).mp h).le
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity
  calc ((L : ℝ) ^ 2)⁻¹ * ∑ ξ, ‖(if Real.sqrt Y < ‖vHat L z ξ‖ then (1 : ℂ) else 0)‖ ^ 2
      ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ ξ, ‖vHat L z ξ‖ ^ 2 / Y :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => h1 ξ)
          (inv_nonneg.mpr pj_L2r.le)
    _ = z.im ^ 2 * (∑ x, ‖freeKernel L z x 0‖ ^ 6) / Y := by
        rw [← Finset.sum_div, pj_vHat_parseval]
        have e : ∀ x, ‖(z.im : ℂ) * freeKernel L z 0 x ^ 3‖ ^ 2 =
            z.im ^ 2 * ‖freeKernel L z x 0‖ ^ 6 := fun x => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
            pj_F_symm]
          ring
        simp only [e, ← Finset.mul_sum]
        have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
        have := hY.ne'
        field_simp

/-- `Z'_i` at `G̃ = F`, `β̃ = γ`: `γ‖ΠFe_i‖² ≤ γη⁻²∑_x|Π_xi|²`. -/
private theorem pj_projMass_free (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im) (Y γ : ℝ)
    (hγ : 0 ≤ γ) (i : Site L) :
    projMass L z Y γ (freeKernel L z) i ≤ γ * (z.im ^ 2)⁻¹ * ∑ x, ‖highProj L z Y x i‖ ^ 2 := by
  set ind : Site L → ℂ := fun ξ => if Real.sqrt Y < ‖vHat L z ξ‖ then 1 else 0 with hind
  set r : Site L → ℂ := fun k => ((dispersion L k : ℂ) - z)⁻¹ with hr
  have hrk : ∀ k, ‖r k‖ ≤ (z.im)⁻¹ := fun k => by
    simp only [hr, norm_inv]
    refine inv_anti₀ hz ?_
    have := Complex.abs_im_le_norm ((dispersion L k : ℂ) - z)
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at this
    exact this
  have happ : ∀ x, (highProj L z Y *ᵥ fun j => ((Real.sqrt γ : ℝ) : ℂ) * freeKernel L z j i) x =
      ((Real.sqrt γ : ℝ) : ℂ) * projection_conv L (fun k => ind k * r k) x i := fun x => by
    rw [← pj_conv_mul, ← pj_highProj_eq, ← pj_F_eq, Matrix.mul_apply]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold projMass
  simp only [happ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hγ]
  rw [← Finset.mul_sum, pj_conv_col, pj_highProj_eq, pj_conv_col, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr pj_L2r.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ‖r k‖ ^ 2 ≤ ((z.im)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hrk k) 2
    _ = (z.im ^ 2)⁻¹ := by rw [inv_pow]

/-- Ward at a positive root with `Im ν ∈ [Y/2, 2Y]`: `β̃ ∑_j |G̃_ji|² ≤ 4` for `β̃ ≥ 0`. -/
private theorem pj_ward_col (Z : Site l → ℝ) {E β Y : ℝ} (hβ : 0 ≤ β) (hY : 0 < Y)
    {ν : Site l → ℂ} (hν : IsPositiveRoot (respHam Z) E β ν)
    (hy : ∀ x, Y / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2 * Y) (i : Site l) :
    β * ∑ j, ‖(fieldPencil (respHam Z) E β ν)⁻¹ j i‖ ^ 2 ≤ 4 := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hG
  have hHs : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    (gen_herm Z).sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (β : ℂ) * ν z)) * G = 1 := by
    have e : fieldPencil (respHam Z) E β ν =
        respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (β : ℂ) * ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have hw := Ward.weighted_column hHs hGK i
  have hGi : G i i = ν i := (hν.2.1 i).symm
  rw [hGi] at hw
  have hsum : β * (Y / 2) * ∑ j, ‖G j i‖ ^ 2 ≤ (ν i).im := by
    rw [hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Complex.im_ofReal_mul]
    have := (hy j).1
    have h0 : 0 ≤ ‖G j i‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hβ]
  have h2 := (hy i).2
  have hS : 0 ≤ ∑ j, ‖G j i‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith

/-! ### The window of the free root -/

/-- `z.im = γY` for `z = E + γm`. -/
private theorem pj_zim (E γ : ℝ) (m : ℂ) : ((E : ℂ) + ((γ : ℝ) : ℂ) * m).im = γ * m.im := by
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]

/-- The free moments in the window, with `(1 + log 𝓡)/𝓡 ≤ 1` and `1/𝓡 ≤ 1` absorbed:
`η∑|F|² = Y`, `η∑|F|⁴ ≤ CY`, `η∑|F|⁶ ≤ CY`. -/
private theorem pj_moments (aE : ℝ) (haE : 0 < aE) : ∃ CM 𝔪₀ : ℝ, 0 < CM ∧ 1 ≤ 𝔪₀ ∧
    ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    0 < m.im ∧ ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im ∧
      0 < ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ∧
      ∀ u : Site l,
        ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im *
            ∑ x, ‖freeKernel l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) x u‖ ^ 2 = m.im ∧
        ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im *
            ∑ x, ‖freeKernel l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) x u‖ ^ 4 ≤ CM * m.im ∧
        ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im *
            ∑ x, ‖freeKernel l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) x u‖ ^ 6 ≤ CM * m.im := by
  obtain ⟨CM, 𝔪₁, hCM, hM⟩ := freeKernel_moments aE haE
  refine ⟨CM, max 𝔪₁ 1, hCM, le_max_right _ _, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have hγ : 0 < 1 / 𝔪 := by positivity
  set z : ℂ := (E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m with hz
  have hzim : z.im = 1 / 𝔪 * m.im := pj_zim E (1 / 𝔪) m
  have hη : 0 < z.im := hm.1
  have hY : 0 < m.im := by
    rw [hzim] at hη
    exact pos_of_mul_pos_right hη hγ.le
  have hR : 1 ≤ kernelRatio z := by
    rw [kernelRatio, le_div_iff₀ hη, one_mul]
    linarith [abs_nonneg z.re]
  have hR0 : 0 < kernelRatio z := lt_of_lt_of_le one_pos hR
  have hlog : (1 + Real.log (kernelRatio z)) / kernelRatio z ≤ 1 := by
    rw [div_le_one hR0]
    linarith [Real.log_le_sub_one_of_pos hR0]
  have hinv : 1 / kernelRatio z ≤ 1 := by
    rw [div_le_one hR0]
    exact hR
  have hmom := hM 𝔪 (le_trans (le_max_left _ _) h𝔪) l hl E hE m hm
  refine ⟨hY, hzim, hη, fun u => ?_⟩
  obtain ⟨h2, h4, h6, -⟩ := hmom u
  refine ⟨h2, ?_, ?_⟩
  · calc _ ≤ CM * m.im * (1 + Real.log (kernelRatio z)) / kernelRatio z := h4
      _ = CM * m.im * ((1 + Real.log (kernelRatio z)) / kernelRatio z) := by ring
      _ ≤ CM * m.im * 1 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = CM * m.im := mul_one _
  · calc _ ≤ CM * m.im / kernelRatio z := h6
      _ = CM * m.im * (1 / kernelRatio z) := by ring
      _ ≤ CM * m.im * 1 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = CM * m.im := mul_one _

/-- `η∑_x|F_xu|³ ≤ (1 + C)Y` from the second and fourth moments. -/
private theorem pj_cube {L : ℕ} [NeZero L] (z : ℂ) (u : Site L) {Y CM : ℝ} (hη : 0 < z.im)
    (h2 : z.im * ∑ x, ‖freeKernel L z x u‖ ^ 2 = Y)
    (h4 : z.im * ∑ x, ‖freeKernel L z x u‖ ^ 4 ≤ CM * Y) :
    z.im * ∑ x, ‖freeKernel L z x u‖ ^ 3 ≤ (1 + CM) * Y := by
  have hpt : ∀ x, ‖freeKernel L z x u‖ ^ 3 ≤
      ‖freeKernel L z x u‖ ^ 2 + ‖freeKernel L z x u‖ ^ 4 := fun x => by
    have h0 := norm_nonneg (freeKernel L z x u)
    nlinarith [sq_nonneg (‖freeKernel L z x u‖ - 1), sq_nonneg ‖freeKernel L z x u‖,
      mul_nonneg h0 (sq_nonneg (‖freeKernel L z x u‖ - 1))]
  have hs : ∑ x, ‖freeKernel L z x u‖ ^ 3 ≤
      (∑ x, ‖freeKernel L z x u‖ ^ 2) + ∑ x, ‖freeKernel L z x u‖ ^ 4 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => hpt x
  calc z.im * ∑ x, ‖freeKernel L z x u‖ ^ 3
      ≤ z.im * (∑ x, ‖freeKernel L z x u‖ ^ 2) + z.im * ∑ x, ‖freeKernel L z x u‖ ^ 4 := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hs hη.le
    _ ≤ Y + CM * Y := by rw [h2]; linarith
    _ = (1 + CM) * Y := by ring

/-- `‖V‖ ≤ (1 + C)Y` for `V = ηF^{∘3}` by the Schur test. -/
private theorem pj_V_norm {L : ℕ} [NeZero L] (z : ℂ) {Y CM : ℝ} (hη : 0 < z.im) (hY : 0 < Y)
    (hCM : 0 ≤ CM) (h2 : ∀ u, z.im * ∑ x, ‖freeKernel L z x u‖ ^ 2 = Y)
    (h4 : ∀ u, z.im * ∑ x, ‖freeKernel L z x u‖ ^ 4 ≤ CM * Y) :
    OpNormLe (of fun a b => (z.im : ℂ) * freeKernel L z a b ^ 3 : Matrix (Site L) (Site L) ℂ)
      ((1 + CM) * Y) := by
  have hn : ∀ a b, ‖(of fun a b => (z.im : ℂ) * freeKernel L z a b ^ 3 :
      Matrix (Site L) (Site L) ℂ) a b‖ = z.im * ‖freeKernel L z a b‖ ^ 3 := fun a b => by
    rw [of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  refine pj_schur (by positivity) (fun a => ?_) (fun b => ?_)
  · simp only [hn, ← Finset.mul_sum]
    simp only [← pj_F_symm z a]
    exact pj_cube z a hη (h2 a) (h4 a)
  · simp only [hn, ← Finset.mul_sum]
    exact pj_cube z b hη (h2 b) (h4 b)

/-- The facts before (13.22), §13.5: `Π` is a real self-adjoint projection that
commutes with `V = ηF^{∘3}`; in the window `‖V‖ ≲ Y`, `‖Πe_i‖²_{2,#} ≲ η` and `Z'_i(0) ≲ 1/Y`;
at a positive root with `ỹ ∈ [Y/2, 2Y]`, `‖a'_i‖²_{2,#} = β̃∑_j|G̃_ji|² ≤ 4`. -/
theorem highProj_facts (aE : ℝ) (haE : 0 < aE) : ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    let Hp := highProj l z m.im
    let V : Matrix (Site l) (Site l) ℂ := of fun a b => (z.im : ℂ) * freeKernel l z a b ^ 3
    Hp * Hp = Hp ∧ Hpᴴ = Hp ∧ (∀ a b, (Hp a b).im = 0) ∧ Hp * V = V * Hp ∧
      OpNormLe V (C * m.im) ∧ (∀ i, ∑ x, ‖Hp x i‖ ^ 2 ≤ C * z.im) ∧
      (∀ i, projMass l z m.im (remVar (1 / 𝔪) 0) (freeKernel l z) i ≤ C / m.im) ∧
      ∀ (Z : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ),
        IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) ν →
        (∀ x, m.im / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2 * m.im) →
        ∀ i, remVar (1 / 𝔪) s *
          ∑ j, ‖(fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν)⁻¹ j i‖ ^ 2 ≤ 4 := by
  obtain ⟨CM, 𝔪₀, hCM, h𝔪₀, hM⟩ := pj_moments aE haE
  refine ⟨1 + CM, 𝔪₀, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm z Hp V
  obtain ⟨hY, hzim, hη, hmom⟩ := hM 𝔪 h𝔪 l hl E hE m hm
  have h𝔪1 : 1 ≤ 𝔪 := h𝔪₀.trans h𝔪
  have hγ : 0 < 1 / 𝔪 := by positivity
  obtain ⟨hPP, hPH, -, hPr, hPV, -, -, -⟩ := pj_proj l z m.im
  have hcol : ∀ i, ∑ x, ‖Hp x i‖ ^ 2 ≤ CM * z.im := fun i => by
    have h := pj_proj_col l z hY i
    have h6 := (hmom 0).2.2
    calc ∑ x, ‖Hp x i‖ ^ 2 ≤ z.im ^ 2 * (∑ x, ‖freeKernel l z x 0‖ ^ 6) / m.im := h
      _ = z.im * (z.im * ∑ x, ‖freeKernel l z x 0‖ ^ 6) / m.im := by ring
      _ ≤ z.im * (CM * m.im) / m.im := by gcongr
      _ = CM * z.im := by field_simp
  refine ⟨hPP, hPH, hPr, hPV, ?_, fun i => ?_, fun i => ?_, ?_⟩
  · exact pj_V_norm z hη hY hCM.le (fun u => (hmom u).1) (fun u => (hmom u).2.1)
  · calc ∑ x, ‖Hp x i‖ ^ 2 ≤ CM * z.im := hcol i
      _ ≤ (1 + CM) * z.im := by nlinarith
  · have hr0 : remVar (1 / 𝔪) 0 = 1 / 𝔪 := by simp [remVar]
    rw [hr0]
    calc projMass l z m.im (1 / 𝔪) (freeKernel l z) i
        ≤ 1 / 𝔪 * (z.im ^ 2)⁻¹ * ∑ x, ‖highProj l z m.im x i‖ ^ 2 :=
          pj_projMass_free l z hη m.im (1 / 𝔪) hγ.le i
      _ ≤ 1 / 𝔪 * (z.im ^ 2)⁻¹ * (CM * z.im) :=
          mul_le_mul_of_nonneg_left (hcol i) (by positivity)
      _ = CM / m.im := by
          rw [hzim]
          have := hY.ne'
          have : 𝔪 ≠ 0 := by positivity
          field_simp
      _ ≤ (1 + CM) / m.im := by gcongr; linarith
  · intro Z s ν hν hy i
    exact pj_ward_col Z (mul_pos hγ (Real.exp_pos _)).le hY hν hy i

/-! ### Norms in `μ` and finite inequalities -/

/-- `‖f‖_{2,μ}² = η∑|f|²`. -/
private theorem pj_mu2 {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 ≤ η) (f : Site L → ℂ) :
    muNorm L η 2 f ^ 2 = η * ∑ x, ‖f x‖ ^ 2 := by
  rw [muNorm]
  simp only [Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `‖f‖_{4,μ}⁴ = η∑|f|⁴`. -/
private theorem pj_mu4 {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 ≤ η) (f : Site L → ℂ) :
    muNorm L η 4 f ^ 4 = η * ∑ x, ‖f x‖ ^ 4 := by
  rw [muNorm]
  have e : ∀ x, ‖f x‖ ^ (4 : ℝ) = ‖f x‖ ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private theorem pj_mu_nonneg {L : ℕ} [NeZero L] {η : ℝ} (hη : 0 ≤ η) (q : ℝ)
    (f : Site L → ℂ) : 0 ≤ muNorm L η q f :=
  Real.rpow_nonneg (mul_nonneg hη (Finset.sum_nonneg fun x _ => by positivity)) _

/-- `‖f‖_{2,μ} ≤ c` gives `η∑|f|² ≤ c²`. -/
private theorem pj_mu2_le {L : ℕ} [NeZero L] {η c : ℝ} (hη : 0 ≤ η) {f : Site L → ℂ}
    (h : muNorm L η 2 f ≤ c) : η * ∑ x, ‖f x‖ ^ 2 ≤ c ^ 2 := by
  rw [← pj_mu2 hη]
  exact pow_le_pow_left₀ (pj_mu_nonneg hη 2 f) h 2

/-- `‖f‖_{4,μ} ≤ c` gives `η∑|f|⁴ ≤ c⁴`. -/
private theorem pj_mu4_le {L : ℕ} [NeZero L] {η c : ℝ} (hη : 0 ≤ η) {f : Site L → ℂ}
    (h : muNorm L η 4 f ≤ c) : η * ∑ x, ‖f x‖ ^ 4 ≤ c ^ 4 := by
  rw [← pj_mu4 hη]
  exact pow_le_pow_left₀ (pj_mu_nonneg hη 4 f) h 4

/-- Weighted Cauchy–Schwarz: `(∑ w c)² ≤ (∑ w)(∑ w c²)` for `w ≥ 0`. -/
private theorem pj_wcs {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * c i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * c i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * c i)
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * c i) = w i * c i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * c i) ^ 2 = w i * c i ^ 2 := fun i => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3] at h
  exact h

/-- `∑_y (∑_k P_k R_ky)² ≤ (∑_k P_k)(∑_k P_k ∑_y R_ky²)` for `P ≥ 0`. -/
private theorem pj_mink (P : Site l → ℝ) (R : Site l → Site l → ℝ) (hP : ∀ k, 0 ≤ P k) :
    ∑ y, (∑ k, P k * R k y) ^ 2 ≤ (∑ k, P k) * ∑ k, P k * ∑ y, R k y ^ 2 := by
  calc ∑ y, (∑ k, P k * R k y) ^ 2 ≤ ∑ y, (∑ k, P k) * ∑ k, P k * R k y ^ 2 :=
        Finset.sum_le_sum fun y _ => pj_wcs _ _ _ hP
    _ = (∑ k, P k) * ∑ k, P k * ∑ y, R k y ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]

/-- `∑_y (∑_k P_k R_ky)² ≤ r c ∑_k P_k²` when `R ≥ 0` has column sums `≤ r` and row sums
`≤ c`. -/
private theorem pj_mink' (P : Site l → ℝ) (R : Site l → Site l → ℝ) (hR : ∀ k y, 0 ≤ R k y)
    {r c : ℝ} (hr0 : 0 ≤ r) (hr : ∀ y, ∑ k, R k y ≤ r) (hc : ∀ k, ∑ y, R k y ≤ c) :
    ∑ y, (∑ k, P k * R k y) ^ 2 ≤ r * c * ∑ k, P k ^ 2 := by
  calc ∑ y, (∑ k, P k * R k y) ^ 2 = ∑ y, (∑ k, R k y * P k) ^ 2 := by
        simp only [mul_comm (P _)]
    _ ≤ ∑ y, (∑ k, R k y) * ∑ k, R k y * P k ^ 2 :=
        Finset.sum_le_sum fun y _ => pj_wcs _ _ _ fun k => hR k y
    _ ≤ ∑ y, r * ∑ k, R k y * P k ^ 2 := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (hr y) (Finset.sum_nonneg fun k _ =>
          mul_nonneg (hR k y) (sq_nonneg _))
    _ = r * ∑ k, P k ^ 2 * ∑ y, R k y := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ r * ∑ k, P k ^ 2 * c := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hc k) (sq_nonneg _)) hr0
    _ = r * c * ∑ k, P k ^ 2 := by rw [← Finset.sum_mul]; ring

/-- `|(Q²)_xy|` under the kernel bound `|Q| ≤ 2β(A + B)`: the rows of `Q²` in `ℓ²` are bounded
by those of `A², AB, BA, B²`. -/
private theorem pj_QQ_row (Q : Matrix (Site l) (Site l) ℂ) (A B : Site l → Site l → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y)
    (hQ : ∀ x y, ‖Q x y‖ ≤ 2 * β * (A x y + B x y)) (x : Site l) :
    ∑ y, ‖(Q * Q) x y‖ ^ 2 ≤ 64 * β ^ 4 * ((∑ y, (∑ k, A x k * A k y) ^ 2) +
      (∑ y, (∑ k, A x k * B k y) ^ 2) + (∑ y, (∑ k, B x k * A k y) ^ 2) +
      ∑ y, (∑ k, B x k * B k y) ^ 2) := by
  have h1 : ∀ y, ‖(Q * Q) x y‖ ≤ 4 * β ^ 2 * ((∑ k, A x k * A k y) + (∑ k, A x k * B k y) +
      (∑ k, B x k * A k y) + ∑ k, B x k * B k y) := fun y => by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    calc ‖Q x k‖ * ‖Q k y‖ ≤ (2 * β * (A x k + B x k)) * (2 * β * (A k y + B k y)) :=
          mul_le_mul (hQ x k) (hQ k y) (norm_nonneg _)
            (mul_nonneg (by positivity) (add_nonneg (hA x k) (hB x k)))
      _ = _ := by ring
  have h2 : ∀ y, ‖(Q * Q) x y‖ ^ 2 ≤ 64 * β ^ 4 * ((∑ k, A x k * A k y) ^ 2 +
      (∑ k, A x k * B k y) ^ 2 + (∑ k, B x k * A k y) ^ 2 + (∑ k, B x k * B k y) ^ 2) := by
    intro y
    have hp : 0 ≤ (∑ k, A x k * A k y) + (∑ k, A x k * B k y) +
        (∑ k, B x k * A k y) + ∑ k, B x k * B k y := by
      have := fun (P R : Site l → Site l → ℝ) (hP : ∀ a b, 0 ≤ P a b)
        (hR : ∀ a b, 0 ≤ R a b) => Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
          mul_nonneg (hP x k) (hR k y)
      linarith [this A A hA hA, this A B hA hB, this B A hB hA, this B B hB hB]
    calc ‖(Q * Q) x y‖ ^ 2 ≤ (4 * β ^ 2 * ((∑ k, A x k * A k y) + (∑ k, A x k * B k y) +
          (∑ k, B x k * A k y) + ∑ k, B x k * B k y)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h1 y) 2
      _ ≤ _ := by
          set p := ∑ k, A x k * A k y
          set q := ∑ k, A x k * B k y
          set r := ∑ k, B x k * A k y
          set t := ∑ k, B x k * B k y
          have hb : 0 ≤ β ^ 4 := by positivity
          have : (p + q + r + t) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + t ^ 2) := by
            nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - t),
              sq_nonneg (q - r), sq_nonneg (q - t), sq_nonneg (r - t)]
          calc (4 * β ^ 2 * (p + q + r + t)) ^ 2 = 16 * β ^ 4 * (p + q + r + t) ^ 2 := by ring
            _ ≤ 16 * β ^ 4 * (4 * (p ^ 2 + q ^ 2 + r ^ 2 + t ^ 2)) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
  calc ∑ y, ‖(Q * Q) x y‖ ^ 2 ≤ ∑ y, 64 * β ^ 4 * ((∑ k, A x k * A k y) ^ 2 +
        (∑ k, A x k * B k y) ^ 2 + (∑ k, B x k * A k y) ^ 2 + (∑ k, B x k * B k y) ^ 2) :=
        Finset.sum_le_sum fun y _ => h2 y
    _ = _ := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib]

/-! ### The remainder `S² − I − 2Q` -/

/-- `S² − I − 2Q = Q²(3I − 2Q)S²` for `S = (I − Q)⁻¹`. -/
private theorem pj_SQ_identity {Q S : Matrix (Site l) (Site l) ℂ} (h1 : S * (1 - Q) = 1)
    (h2 : (1 - Q) * S = 1) :
    S * S - 1 - Q - Q = Q * Q * (1 + 1 + 1 - Q - Q) * (S * S) := by
  have hSS : S * S * ((1 - Q) * (1 - Q)) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc S S, h1, Matrix.mul_one, h1]
  have hPP : (1 - Q) * (1 - Q) * (S * S) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q) S S, h2, Matrix.one_mul, h2]
  have hL : (S * S - 1 - Q - Q) * ((1 - Q) * (1 - Q)) = Q * Q * (1 + 1 + 1 - Q - Q) := by
    have e : (S * S - 1 - Q - Q) * ((1 - Q) * (1 - Q)) =
        S * S * ((1 - Q) * (1 - Q)) - (1 + Q + Q) * ((1 - Q) * (1 - Q)) := by
      noncomm_ring
    rw [e, hSS]
    noncomm_ring
  calc S * S - 1 - Q - Q = (S * S - 1 - Q - Q) * ((1 - Q) * (1 - Q)) * (S * S) := by
        rw [Matrix.mul_assoc, hPP, Matrix.mul_one]
    _ = _ := by rw [hL]

/-! ### The data of §13 -/

/-- The resolvent of the pencil of a real symmetric `H` is symmetric, with or without inverse. -/
private theorem pj_pencil_symm (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) (a b : Site l) :
    (fieldPencil (respHam Z) E β ν)⁻¹ b a = (fieldPencil (respHam Z) E β ν)⁻¹ a b := by
  have hH : (respHam Z)ᵀ = respHam Z := root_transpose_eq (gen_herm Z) (gen_real Z)
  have hP : (fieldPencil (respHam Z) E β ν)ᵀ = fieldPencil (respHam Z) E β ν := by
    rw [fieldPencil, transpose_sub, transpose_sub, transpose_smul, transpose_smul, transpose_one,
      diagonal_transpose, hH]
  have h := congrFun (congrFun (transpose_nonsing_inv (fieldPencil (respHam Z) E β ν)) a) b
  rw [hP, transpose_apply] at h
  exact h

/-- `B₁ = diag(y^{−1/2})(G∘(S² − I))diag(y^{−1/2})` with `S = (I − βG∘G)⁻¹`, at data with `y > 0`,
`I − 𝒬` invertible and `G` symmetric ((13.21)). -/
private theorem pj_B_apply (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hdet : IsUnit (1 - d.Qd).det) (hsym : ∀ a b, d.G b a = d.G a b) (a b : Site l) :
    d.B a b * (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y b) : ℂ) =
      d.G a b * (physS d * physS d - 1) a b := by
  have hS1 : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hSQ : d.S * d.Qd = d.S - 1 := by
    rw [mul_sub, mul_one] at hS1
    rw [← hS1]
    abel
  have hu : ∀ j, d.u j = d.Zdir j - d.ξ j := fun j => by
    rw [RespData.u, RespData.ξ, hSQ, sub_mulVec, one_mulVec]
    abel
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hconj : (1 - analyticQ d.G d.β) * (diagonal (fun a => (d.y a : ℂ)) * d.S *
      diagonal (fun a => ((d.y a : ℂ))⁻¹)) = 1 := by
    have e : (1 - analyticQ d.G d.β) * diagonal (fun a => (d.y a : ℂ)) =
        diagonal (fun a => (d.y a : ℂ)) * (1 - d.Qd) := by
      ext x z
      rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.sub_apply,
        mul_diagonal, diagonal_mul]
      simp only [analyticQ, RespData.Qd, of_apply]
      by_cases hxz : x = z
      · subst hxz
        simp only [diagonal_apply_eq, div_self (hy x).ne', Complex.ofReal_one, mul_one]
        ring
      · simp only [diagonal_apply_ne _ hxz, zero_sub, neg_inj]
        push_cast
        field_simp [hyc x]
    calc (1 - analyticQ d.G d.β) * (diagonal (fun a => (d.y a : ℂ)) * d.S *
          diagonal (fun a => ((d.y a : ℂ))⁻¹))
        = diagonal (fun a => (d.y a : ℂ)) * ((1 - d.Qd) * d.S) *
            diagonal (fun a => ((d.y a : ℂ))⁻¹) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc _ (1 - d.Qd)]
      _ = 1 := by
          rw [RespData.S, mul_nonsing_inv _ hdet, Matrix.mul_one, diagonal_mul_diagonal]
          ext x z
          by_cases hxz : x = z
          · subst hxz
            simp [hyc x]
          · simp [diagonal_apply_ne _ hxz, one_apply_ne hxz]
  have hSph : physS d = diagonal (fun a => (d.y a : ℂ)) * d.S *
      diagonal (fun a => ((d.y a : ℂ))⁻¹) := inv_eq_right_inv hconj
  have hSent : ∀ x j, d.S x j = physS d x j * (d.y j : ℂ) / (d.y x : ℂ) := fun x j => by
    rw [hSph, mul_diagonal, diagonal_mul]
    field_simp [hyc x, hyc j]
  have hQsym : (1 - analyticQ d.G d.β)ᵀ = 1 - analyticQ d.G d.β := by
    ext x z
    rw [transpose_apply, Matrix.sub_apply, Matrix.sub_apply]
    simp only [analyticQ, of_apply, hsym x z]
    by_cases hxz : x = z
    · subst hxz
      rfl
    · rw [one_apply_ne hxz, one_apply_ne (Ne.symm hxz)]
  have hSsym : ∀ x z, physS d z x = physS d x z := fun x z => by
    have h := congrFun (congrFun (transpose_nonsing_inv (1 - analyticQ d.G d.β)) x) z
    rw [hQsym, transpose_apply] at h
    exact h
  set r : Site l → ℂ := fun j => ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) with hr
  have hmass : ∀ j, d.m * d.mass j = d.β * d.y j ^ 2 := fun j => by
    simp only [RespData.mass, RespData.h]
    field_simp
  have hr2 : ∀ j, (d.β : ℂ) * (d.y j : ℂ) ^ 2 * r j ^ 2 = 1 := fun j => by
    have hpos : 0 < d.m * d.mass j := by rw [hmass]; have := hy j; positivity
    have h : (1 / Real.sqrt (d.m * d.mass j)) ^ 2 = 1 / (d.β * d.y j ^ 2) := by
      rw [div_pow, Real.sq_sqrt hpos.le, hmass, one_pow]
    have hR : d.β * d.y j ^ 2 * (1 / Real.sqrt (d.m * d.mass j)) ^ 2 = 1 := by
      have := (hy j).ne'
      have := hβ.ne'
      rw [h]
      field_simp
    simp only [hr]
    exact_mod_cast hR
  have hξ : ∀ j x, d.ξ j x = d.S x j * r j := fun j x => by
    simp only [RespData.ξ, RespData.Zdir, mulVec, dotProduct, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hr]
  have hZ : ∀ j x, d.Zdir j x = (1 : Matrix (Site l) (Site l) ℂ) x j * r j := fun j x => by
    simp only [RespData.Zdir, Matrix.one_apply, hr, ite_mul, one_mul, zero_mul]
  have hB : d.B a b = d.C a b * ∑ j, (d.ξ j a * d.ξ j b - d.Zdir j a * d.Zdir j b) := by
    rw [RespData.B, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, hu j, Pi.sub_apply]
    ring
  have hj : ∀ j, (d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ) *
      (d.ξ j a * d.ξ j b - d.Zdir j a * d.Zdir j b) =
      physS d a j * physS d j b -
        (1 : Matrix (Site l) (Site l) ℂ) a j * (1 : Matrix (Site l) (Site l) ℂ) j b := fun j => by
    have h1 : (d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ) * (d.Zdir j a * d.Zdir j b) =
        (1 : Matrix (Site l) (Site l) ℂ) a j * (1 : Matrix (Site l) (Site l) ℂ) j b := by
      rw [hZ, hZ]
      by_cases haj : a = j
      · subst haj
        by_cases hba : b = a
        · subst hba
          simp only [one_apply_eq, one_mul, mul_one]
          linear_combination hr2 b
        · simp [one_apply_ne hba, one_apply_ne (Ne.symm hba)]
      · simp [one_apply_ne haj]
    have h2 : (d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ) * (d.ξ j a * d.ξ j b) =
        physS d a j * physS d j b := by
      rw [hξ, hξ, hSent a j, hSent b j, hSsym j b]
      field_simp [hyc a, hyc b]
      linear_combination physS d a j * physS d j b * hr2 j
    rw [mul_sub, h1, h2]
  have hsum : (d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ) *
      ∑ j, (d.ξ j a * d.ξ j b - d.Zdir j a * d.Zdir j b) = (physS d * physS d - 1) a b := by
    have e1 : (1 : Matrix (Site l) (Site l) ℂ) a b =
        ∑ j, (1 : Matrix (Site l) (Site l) ℂ) a j * (1 : Matrix (Site l) (Site l) ℂ) j b := by
      rw [← Matrix.mul_apply, Matrix.one_mul]
    rw [Finset.mul_sum, Matrix.sub_apply, Matrix.mul_apply, e1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hj j
  have hsq : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  rw [hB]
  simp only [RespData.C, of_apply]
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j, (d.ξ j a * d.ξ j b - d.Zdir j a * d.Zdir j b) := ⟨_, rfl⟩
  rw [← hT] at hsum ⊢
  linear_combination (d.G a b * d.β * T * (Real.sqrt (d.y b) : ℂ) * (Real.sqrt (d.y b) : ℂ)) *
    hsq a + (d.G a b * d.β * T * (d.y a : ℂ)) * hsq b + d.G a b * hsum

/-- The data of §13 at a root `ν` of (4.2) is a positive root of the pencil of `YH` at energy
`YE`: the hypotheses of (8.1)–(8.2) in the units of (11.1). -/
private theorem pj_cl_root {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) (hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) :
    ((Y : ℂ) • respHam p.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam p.1) x z).im = 0) ∧
      0 < (clData E γ Y p ν).β ∧ 0 < (clData E γ Y p ν).m ∧
      IsPositiveRoot ((Y : ℂ) • respHam p.1) (Y * E) (clData E γ Y p ν).β
        (clData E γ Y p ν).ν ∧
      (clData E γ Y p ν).G = (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E)
        (clData E γ Y p ν).β (clData E γ Y p ν).ν)⁻¹ := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  set A := fieldPencil (respHam p.1) E (remVar γ p.2) ν with hA
  have hP : fieldPencil ((Y : ℂ) • respHam p.1) (Y * E) (clData E γ Y p ν).β
      (clData E γ Y p ν).ν = (Y : ℂ) • A := by
    ext x z
    simp only [hA, fieldPencil, clData, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_apply, Matrix.one_apply]
    split_ifs
    · push_cast
      field_simp
    · push_cast
      ring
  have hmul : ((Y : ℂ) • A) * (((Y⁻¹ : ℝ) : ℂ) • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ hroot.1, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hYc, one_smul]
  have hG : (clData E γ Y p ν).G = (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E)
      (clData E γ Y p ν).β (clData E γ Y p ν).ν)⁻¹ := by
    rw [hP, inv_eq_right_inv hmul]
    rfl
  refine ⟨(gen_herm p.1).smul (show IsSelfAdjoint (Y : ℂ) from Complex.conj_ofReal Y),
    fun x z => ?_, ?_, ?_, ⟨?_, fun x => ?_, fun x => ?_⟩, hG⟩
  · rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, gen_real p.1 x z, mul_zero]
  · change 0 < Y ^ 2 * remVar γ p.2
    have : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
    positivity
  · change 0 < 1 / (γ * Y)
    positivity
  · rw [hP]
    exact Matrix.isUnit_det_of_right_inverse hmul
  · rw [← hG]
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • A⁻¹) x x
    rw [Matrix.smul_apply, smul_eq_mul, ← hroot.2.1 x]
    push_cast
    rw [div_eq_inv_mul]
  · change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 x) hY

/-- `I − Q` is invertible when `I − 𝒬` is, since `𝒬 = diag(y)⁻¹ Q diag(y)` with `y > 0`. -/
private theorem pj_unit (d : RespData l) (hy : ∀ a, 0 < d.y a) (hdet : IsUnit (1 - d.Qd).det) :
    IsUnit (1 - analyticQ d.G d.β).det := by
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  set D : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ) with hD
  set Di : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ)⁻¹ with hDi
  have hDD : Di * D = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hyc a)
  have hQ : 1 - d.Qd = Di * (1 - analyticQ d.G d.β) * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hDD]
    congr 1
    ext a b
    simp only [RespData.Qd, analyticQ, of_apply, hD, hDi, mul_diagonal, diagonal_mul]
    have := hyc a
    push_cast
    field_simp
  have he : (1 - d.Qd).det = (1 - analyticQ d.G d.β).det := by
    rw [hQ, det_mul, det_mul, mul_comm Di.det, mul_assoc, ← det_mul, hDD, det_one, mul_one]
  rwa [← he]

/-- `S = (I − Q)⁻¹` is symmetric when `G` is. -/
private theorem pj_S_symm (d : RespData l) (hsym : ∀ a b, d.G b a = d.G a b) (a b : Site l) :
    physS d b a = physS d a b := by
  have hQ : (1 - analyticQ d.G d.β)ᵀ = 1 - analyticQ d.G d.β := by
    ext x z
    simp only [transpose_apply, Matrix.sub_apply, analyticQ, of_apply, hsym]
    by_cases h : x = z
    · subst h
      rfl
    · rw [one_apply_ne h, one_apply_ne (Ne.symm h)]
  have h := Matrix.transpose_nonsing_inv (1 - analyticQ d.G d.β)
  rw [hQ] at h
  have := congrFun (congrFun h a) b
  simpa [physS] using this

/-- `|u + v|² ≤ 2|u|² + 2|v|²`. -/
private theorem pj_sq_add (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- `‖A + B‖ ≤ 2(‖A‖ + ‖B‖)`. -/
private theorem pj_op_add {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A + B) (2 * (s + t)) := by
  intro x
  rw [add_mulVec]
  have hX : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  calc ∑ a, ‖(A *ᵥ x + B *ᵥ x) a‖ ^ 2 ≤
        ∑ a, (2 * ‖(A *ᵥ x) a‖ ^ 2 + 2 * ‖(B *ᵥ x) a‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => pj_sq_add _ _
    _ = 2 * (∑ a, ‖(A *ᵥ x) a‖ ^ 2) + 2 * ∑ a, ‖(B *ᵥ x) a‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (s ^ 2 * ∑ a, ‖x a‖ ^ 2) + 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) := by
        linarith [hA x, hB x]
    _ ≤ (2 * (s + t)) ^ 2 * ∑ a, ‖x a‖ ^ 2 := by nlinarith [mul_nonneg hs ht]


/-! ### The coefficient `g` of (5.12) -/

/-- `g_a y_a = β ∑_{x,y} G_ax (G ∘ (S² − I))_xy G_ya`, from (5.12) and
`B₁ = diag(y^{−1/2}) (G ∘ (S² − I)) diag(y^{−1/2})` of (13.21). -/
private theorem pj_gd (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hdet : IsUnit (1 - d.Qd).det) (hsym : ∀ a b, d.G b a = d.G a b) (a : Site l) :
    d.gd a * (d.y a : ℂ) = (d.β : ℂ) * ∑ x, ∑ y,
      d.G a x * (d.G x y * (physS d * physS d - 1) x y) * d.G y a := by
  have hB := pj_B_apply d hm hβ hy hdet hsym
  have hsq : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  have hterm : ∀ x y, d.C a x * d.B x y * d.C y a = (d.β : ℂ) ^ 2 * (d.y a : ℂ) *
      (d.G a x * (d.G x y * (physS d * physS d - 1) x y) * d.G y a) := fun x y => by
    rw [← hB x y]
    simp only [RespData.C, of_apply]
    linear_combination ((d.β : ℂ) ^ 2 * d.G a x * d.B x y * d.G y a *
      (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y y) : ℂ)) * hsq a
  have hCBC : (d.C * d.B * d.C) a a = (d.β : ℂ) ^ 2 * (d.y a : ℂ) * ∑ x, ∑ y,
      d.G a x * (d.G x y * (physS d * physS d - 1) x y) * d.G y a := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => hterm x y
  have hmass : d.m * d.mass a = d.β * d.y a ^ 2 := by
    simp only [RespData.mass, RespData.h]
    field_simp
  rw [RespData.gd, hCBC, hmass]
  have h1 : (d.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy a).ne'
  have h2 : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  push_cast
  field_simp

/-- `|(f + w)³ − f³| ≤ 5(|f|²|w| + |w|³)`. -/
private theorem pj_cube_diff (f w : ℂ) :
    ‖(f + w) ^ 3 - f ^ 3‖ ≤ 5 * (‖f‖ ^ 2 * ‖w‖ + ‖w‖ ^ 3) := by
  have e : (f + w) ^ 3 - f ^ 3 = w * (3 * f ^ 2 + 3 * f * w + w ^ 2) := by ring
  have h1 : ‖3 * f ^ 2 + 3 * f * w + w ^ 2‖ ≤ 3 * ‖f‖ ^ 2 + 3 * ‖f‖ * ‖w‖ + ‖w‖ ^ 2 := by
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    exact le_rfl
  rw [e, norm_mul]
  have hf := norm_nonneg f
  have hw := norm_nonneg w
  calc ‖w‖ * ‖3 * f ^ 2 + 3 * f * w + w ^ 2‖
      ≤ ‖w‖ * (3 * ‖f‖ ^ 2 + 3 * ‖f‖ * ‖w‖ + ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hw
    _ ≤ 5 * (‖f‖ ^ 2 * ‖w‖ + ‖w‖ ^ 3) := by
        nlinarith [mul_nonneg hw (sq_nonneg (‖f‖ - ‖w‖)), mul_nonneg hw (sq_nonneg ‖f‖),
          pow_nonneg hw 3]

/-- `x·(Aᵀ M x) = (Ax)·(Mx)`. -/
private theorem pj_dot_T (A M : Matrix (Site l) (Site l) ℂ) (x : Site l → ℂ) :
    x ⬝ᵥ ((Aᵀ * M) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The two Fourier subspaces of `Π` have zero cross term in the form of `V`:
`|xᵀVx| ≤ ‖V‖ ‖Πx‖² + ‖V(I − Π)‖ ‖x‖²`. -/
private theorem pj_main {P V : Matrix (Site l) (Site l) ℂ} (hPs : ∀ a b, P b a = P a b)
    (hP2 : P * P = P) (hPV : P * V = V * P) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hV : OpNormLe V t) (h1 : OpNormLe (1 - P) 1) (hVr : OpNormLe (V * (1 - P)) r)
    (x : Site l → ℂ) :
    ‖x ⬝ᵥ (V *ᵥ x)‖ ≤ t * (∑ a, ‖(P *ᵥ x) a‖ ^ 2) + r * ∑ a, ‖x a‖ ^ 2 := by
  have hT : Pᵀ = P := by
    ext a b
    rw [transpose_apply, hPs]
  have hT1 : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hT]
  have e1 : Pᵀ * (V * P) = V * P := by
    rw [hT, ← Matrix.mul_assoc, hPV, Matrix.mul_assoc, hP2]
  have e2 : (1 - P)ᵀ * (V * (1 - P)) = V * (1 - P) := by
    have h0 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP2, sub_self]
    rw [hT1, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, hPV, Matrix.mul_assoc, h0,
      Matrix.mul_zero, sub_zero]
  have hsplit : V = Pᵀ * (V * P) + (1 - P)ᵀ * (V * (1 - P)) := by
    rw [e1, e2, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have hX : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hA : ‖x ⬝ᵥ ((Pᵀ * (V * P)) *ᵥ x)‖ ≤ t * ∑ a, ‖(P *ᵥ x) a‖ ^ 2 := by
    rw [pj_dot_T, ← mulVec_mulVec]
    exact pj_form_le ht hV _
  have hB : ‖x ⬝ᵥ (((1 - P)ᵀ * (V * (1 - P))) *ᵥ x)‖ ≤ r * ∑ a, ‖x a‖ ^ 2 := by
    rw [pj_dot_T]
    have h := pj_ccs Finset.univ ((1 - P) *ᵥ x) ((V * (1 - P)) *ᵥ x)
    have h2 : ‖((1 - P) *ᵥ x) ⬝ᵥ ((V * (1 - P)) *ᵥ x)‖ ^ 2 ≤ (r * ∑ a, ‖x a‖ ^ 2) ^ 2 := by
      calc _ ≤ (1 ^ 2 * ∑ a, ‖x a‖ ^ 2) * (r ^ 2 * ∑ a, ‖x a‖ ^ 2) :=
            h.trans (mul_le_mul (h1 x) (hVr x) (Finset.sum_nonneg fun a _ => sq_nonneg _)
              (by positivity))
        _ = (r * ∑ a, ‖x a‖ ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr hX) two_ne_zero).mp h2
  calc ‖x ⬝ᵥ (V *ᵥ x)‖ = ‖x ⬝ᵥ ((Pᵀ * (V * P)) *ᵥ x) +
        x ⬝ᵥ (((1 - P)ᵀ * (V * (1 - P))) *ᵥ x)‖ := by
        conv_lhs => rw [hsplit]
        rw [add_mulVec, dotProduct_add]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hA hB)

/-- The Schur test for a symmetric matrix: row sums of `|T|` at most `t`. -/
private theorem pj_schur_symm {T : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hsym : ∀ a b, T b a = T a b) (hrow : ∀ a, ∑ b, ‖T a b‖ ≤ t) : OpNormLe T t :=
  pj_schur ht hrow fun b => by simpa only [hsym] using hrow b

/-- Rows of `PM` in `ℓ²`: `∑_y |(PM)_xy|² ≤ ‖Mᵀ‖² ∑_y |P_xy|²`. -/
private theorem pj_row_mul (P M : Matrix (Site l) (Site l) ℂ) {t : ℝ} (hM : OpNormLe Mᵀ t)
    (x : Site l) : ∑ y, ‖(P * M) x y‖ ^ 2 ≤ t ^ 2 * ∑ y, ‖P x y‖ ^ 2 := by
  have e : ∀ y, (P * M) x y = (Mᵀ *ᵥ fun k => P x k) y := fun y => by
    simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, mul_comm]
  simp only [e]
  exact hM _

/-- `‖S‖ ≤ C₀` for `S = (I − Q)⁻¹` in counting coordinates, from `‖𝒮‖_{L²(c)} ≤ C₀`, since
`𝒮 = diag(y)⁻¹ S diag(y)` and `c = hy²`. -/
private theorem pj_physS_op (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    {C₀ : ℝ} (hinv : InvBound d C₀) : OpNormLe (physS d) C₀ := by
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  set D : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ) with hD
  set Di : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ)⁻¹ with hDi
  have hDD : Di * D = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hyc a)
  have hDD' : D * Di = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hyc a)
  have hQ : 1 - d.Qd = Di * (1 - analyticQ d.G d.β) * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hDD]
    congr 1
    ext a b
    simp only [RespData.Qd, analyticQ, of_apply, hD, hDi, mul_diagonal, diagonal_mul]
    have := hyc a
    push_cast
    field_simp
  have hS1 : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hinv.1
  have hleft : (D * d.S * Di) * (1 - analyticQ d.G d.β) = 1 := by
    have : (D * d.S * Di) * (1 - analyticQ d.G d.β) * (D * Di) = D * (d.S * (1 - d.Qd)) * Di := by
      rw [hQ]
      simp only [Matrix.mul_assoc]
    rw [hDD', Matrix.mul_one, hS1, Matrix.mul_one, hDD'] at this
    exact this
  have hP : physS d = D * d.S * Di := by
    rw [physS]
    exact inv_eq_left_inv hleft
  have hh : 0 < d.h := div_pos hβ hm
  intro f
  set g : Site l → ℂ := fun a => f a / (d.y a : ℂ) with hg
  have happ : ∀ a, (physS d *ᵥ f) a = (d.y a : ℂ) * (d.S *ᵥ g) a := fun a => by
    rw [hP, ← mulVec_mulVec, ← mulVec_mulVec, hD, mulVec_diagonal]
    congr 2
    ext b
    rw [hDi, mulVec_diagonal, hg]
    exact (div_eq_inv_mul _ _).symm
  have h := hinv.2 g
  simp only [RespData.mass] at h
  have e1 : ∑ a, ‖(physS d *ᵥ f) a‖ ^ 2 = d.h⁻¹ * ∑ a, d.h * d.y a ^ 2 * ‖(d.S *ᵥ g) a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [happ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp
  have e2 : ∑ a, d.h * d.y a ^ 2 * ‖g a‖ ^ 2 = d.h * ∑ a, ‖f a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hy a)]
    have := (hy a).ne'
    field_simp
  rw [e1]
  calc d.h⁻¹ * ∑ a, d.h * d.y a ^ 2 * ‖(d.S *ᵥ g) a‖ ^ 2 ≤
        d.h⁻¹ * (C₀ ^ 2 * (d.h * ∑ a, ‖f a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h.trans_eq (by rw [e2])) (inv_nonneg.mpr hh.le)
    _ = C₀ ^ 2 * ∑ a, ‖f a‖ ^ 2 := by field_simp

/-! ### The three parts of `G̃ ∘ (S² − I)` -/

/-- `G̃ ∘ (S² − I) = (2β̃/η)V + 2β̃(G̃^{∘3} − F^{∘3}) + G̃ ∘ Q²(3I − 2Q)S²` with `Q = β̃G̃ ∘ G̃`,
`V = ηF^{∘3}`, as quadratic forms. -/
private theorem pj_form_split (Gt F S : Matrix (Site l) (Site l) ℂ) {βt η : ℝ} (hη : η ≠ 0)
    (h1 : S * (1 - analyticQ Gt βt) = 1) (h2 : (1 - analyticQ Gt βt) * S = 1)
    (x : Site l → ℂ) :
    x ⬝ᵥ ((Gt ⊙ (S * S - 1)) *ᵥ x) =
      ((2 * βt / η : ℝ) : ℂ) * (x ⬝ᵥ ((of fun a b => (η : ℂ) * F a b ^ 3) *ᵥ x)) +
      ((2 * βt : ℝ) : ℂ) * (x ⬝ᵥ ((of fun a b => Gt a b ^ 3 - F a b ^ 3) *ᵥ x)) +
      x ⬝ᵥ ((Gt ⊙ (analyticQ Gt βt * analyticQ Gt βt *
        (1 + 1 + 1 - analyticQ Gt βt - analyticQ Gt βt) * (S * S))) *ᵥ x) := by
  set Q := analyticQ Gt βt with hQ
  have hid := pj_SQ_identity h1 h2
  have hX : S * S - 1 = Q + Q + Q * Q * (1 + 1 + 1 - Q - Q) * (S * S) := by
    rw [← hid]
    abel
  have hM : Gt ⊙ (S * S - 1) = ((2 * βt / η : ℝ) : ℂ) • (of fun a b => (η : ℂ) * F a b ^ 3) +
      ((2 * βt : ℝ) : ℂ) • (of fun a b => Gt a b ^ 3 - F a b ^ 3) +
      Gt ⊙ (Q * Q * (1 + 1 + 1 - Q - Q) * (S * S)) := by
    rw [hX]
    ext a b
    simp only [hadamard_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul, hQ,
      analyticQ]
    have : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
    push_cast
    field_simp
    ring
  rw [hM, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec,
    smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- The bound of the form `a'ᵀ(G̃ ∘ (S² − I))a'` behind (13.22): the main part through `Π`,
the replacement `G̃^{∘3} → F^{∘3}` and the remainder through row sums. -/
private theorem pj_form_bound {Gt F S P : Matrix (Site l) (Site l) ℂ} {βt η Y tV t₃ tR Zp : ℝ}
    (hβ : 0 < βt) (hη : 0 < η)
    (hGs : ∀ a b, Gt b a = Gt a b) (hFs : ∀ a b, F b a = F a b) (hSs : ∀ a b, S b a = S a b)
    (h1 : S * (1 - analyticQ Gt βt) = 1) (h2 : (1 - analyticQ Gt βt) * S = 1)
    (hPs : ∀ a b, P b a = P a b) (hP2 : P * P = P)
    (hPV : P * (of fun a b => (η : ℂ) * F a b ^ 3) = (of fun a b => (η : ℂ) * F a b ^ 3) * P)
    (hP1 : OpNormLe (1 - P) 1)
    (hPr : OpNormLe ((of fun a b => (η : ℂ) * F a b ^ 3) * (1 - P)) (Real.sqrt Y))
    (htV : 0 ≤ tV) (hV : OpNormLe (of fun a b => (η : ℂ) * F a b ^ 3) tV)
    (ht₃ : 0 ≤ t₃) (h3 : ∀ x, ∑ y, ‖Gt x y ^ 3 - F x y ^ 3‖ ≤ t₃)
    (htR : 0 ≤ tR)
    (hR : ∀ x, ∑ y, ‖Gt x y‖ * ‖(S * S - 1 - analyticQ Gt βt - analyticQ Gt βt) x y‖ ≤ tR)
    (x : Site l → ℂ) (hx : ∑ a, ‖x a‖ ^ 2 ≤ 4) (hZ : ∑ a, ‖(P *ᵥ x) a‖ ^ 2 ≤ Zp) :
    ‖x ⬝ᵥ ((Gt ⊙ (S * S - 1)) *ᵥ x)‖ ≤
      2 * βt / η * (tV * Zp + 4 * Real.sqrt Y) + 8 * βt * t₃ + 4 * tR := by
  set Q := analyticQ Gt βt with hQ
  have hQs : ∀ a b, Q b a = Q a b := fun a b => by
    simp only [hQ, analyticQ, of_apply, hGs]
  have hR' : Q * Q * (1 + 1 + 1 - Q - Q) * (S * S) = S * S - 1 - Q - Q :=
    (pj_SQ_identity h1 h2).symm
  have hX0 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [pj_form_split Gt F S hη.ne' h1 h2 x, hR']
  have hA := pj_main hPs hP2 hPV htV (Real.sqrt_nonneg Y) hV hP1 hPr x
  have hB : ‖x ⬝ᵥ ((of fun a b => Gt a b ^ 3 - F a b ^ 3) *ᵥ x)‖ ≤ t₃ * 4 := by
    refine (pj_form_le ht₃ (pj_schur_symm ht₃ (fun a b => ?_) fun a => ?_) x).trans
      (mul_le_mul_of_nonneg_left hx ht₃)
    · simp only [of_apply, hGs, hFs]
    · simpa only [of_apply] using h3 a
  have hC : ‖x ⬝ᵥ ((Gt ⊙ (S * S - 1 - Q - Q)) *ᵥ x)‖ ≤ tR * 4 := by
    have hXs : ∀ a b, (S * S - 1 - Q - Q) b a = (S * S - 1 - Q - Q) a b := fun a b => by
      have hSS : (S * S) b a = (S * S) a b := by
        simp only [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [hSs b k, hSs k a, mul_comm]
      have h1s : (1 : Matrix (Site l) (Site l) ℂ) b a = (1 : Matrix (Site l) (Site l) ℂ) a b := by
        simp only [Matrix.one_apply, eq_comm]
      simp only [Matrix.sub_apply, hSS, h1s, hQs]
    refine (pj_form_le htR (pj_schur_symm htR (fun a b => ?_) fun a => ?_) x).trans
      (mul_le_mul_of_nonneg_left hx htR)
    · simp only [hadamard_apply, hGs, hXs]
    · simpa only [hadamard_apply, norm_mul] using hR a
  have hc1 : ‖(((2 * βt / η : ℝ) : ℂ))‖ = 2 * βt / η := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc2 : ‖(((2 * βt : ℝ) : ℂ))‖ = 2 * βt := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ ‖((2 * βt / η : ℝ) : ℂ) * (x ⬝ᵥ ((of fun a b => (η : ℂ) * F a b ^ 3) *ᵥ x))‖ +
        ‖((2 * βt : ℝ) : ℂ) * (x ⬝ᵥ ((of fun a b => Gt a b ^ 3 - F a b ^ 3) *ᵥ x))‖ +
        ‖x ⬝ᵥ ((Gt ⊙ (S * S - 1 - Q - Q)) *ᵥ x)‖ := norm_add₃_le
    _ ≤ 2 * βt / η * (tV * Zp + Real.sqrt Y * 4) + 2 * βt * (t₃ * 4) + tR * 4 := by
        rw [norm_mul, norm_mul, hc1, hc2]
        gcongr
        · exact hA.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))) |>.trans
            (add_le_add (mul_le_mul_of_nonneg_left hZ htV) le_rfl)
    _ = _ := by ring

/-! ### Row sums -/

/-- `X² ≤ AB²` with `A, B ≥ 0` gives `X ≤ √A B`. -/
private theorem pj_le_sqrt {X A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : X ^ 2 ≤ A * B ^ 2) :
    X ≤ Real.sqrt A * B := by
  have h1 := Real.abs_le_sqrt h
  rw [Real.sqrt_mul hA, Real.sqrt_sq hB] at h1
  exact (le_abs_self X).trans h1

/-- `η∑_y |G̃_xy³ − F_xy³| ≤ 5(C_p²√A₂ H + √B₂ L²)` from `|F_xy| ≤ C_p p(y)`, `η∑p² ≤ A₂`,
`η∑p²|w|² ≤ H²`, `η∑|w|² ≤ B₂`, `η∑|w|⁴ ≤ L⁴`, `w = G̃_x· − F_x·`. -/
private theorem pj_D3_row (Gt F : Matrix (Site l) (Site l) ℂ) (x : Site l) (p : Site l → ℝ)
    {η Cp A₂ B₂ H L : ℝ} (hη : 0 < η) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) (hH : 0 ≤ H)
    (hF : ∀ y, ‖F x y‖ ≤ Cp * p y) (hp : η * ∑ y, p y ^ 2 ≤ A₂)
    (hpw : η * ∑ y, p y ^ 2 * ‖Gt x y - F x y‖ ^ 2 ≤ H ^ 2)
    (hw2 : η * ∑ y, ‖Gt x y - F x y‖ ^ 2 ≤ B₂) (hw4 : η * ∑ y, ‖Gt x y - F x y‖ ^ 4 ≤ L ^ 4) :
    η * ∑ y, ‖Gt x y ^ 3 - F x y ^ 3‖ ≤
      5 * (Cp ^ 2 * (Real.sqrt A₂ * H) + Real.sqrt B₂ * L ^ 2) := by
  set w : Site l → ℝ := fun y => ‖Gt x y - F x y‖ with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => norm_nonneg _
  have hpt : ∀ y, ‖Gt x y ^ 3 - F x y ^ 3‖ ≤ 5 * (Cp ^ 2 * (p y ^ 2 * w y) + w y ^ 3) := fun y => by
    have h := pj_cube_diff (F x y) (Gt x y - F x y)
    rw [add_sub_cancel] at h
    have hF2 : ‖F x y‖ ^ 2 ≤ Cp ^ 2 * p y ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hF y) 2
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right hF2 (hw0 y)
    simp only [hw] at this ⊢
    nlinarith
  have e1 : η * ∑ y, p y ^ 2 * w y ≤ Real.sqrt A₂ * H := by
    refine pj_le_sqrt hA₂ hH ?_
    have h := pj_wcs Finset.univ (fun y => p y ^ 2) w fun y => sq_nonneg _
    have hp0 : 0 ≤ ∑ y, p y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
    have hpw0 : 0 ≤ ∑ y, p y ^ 2 * w y ^ 2 := Finset.sum_nonneg fun y _ => by positivity
    calc (η * ∑ y, p y ^ 2 * w y) ^ 2 = η ^ 2 * (∑ y, p y ^ 2 * w y) ^ 2 := by ring
      _ ≤ η ^ 2 * ((∑ y, p y ^ 2) * ∑ y, p y ^ 2 * w y ^ 2) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (η * ∑ y, p y ^ 2) * (η * ∑ y, p y ^ 2 * w y ^ 2) := by ring
      _ ≤ A₂ * H ^ 2 := mul_le_mul hp hpw (by positivity) hA₂
  have e2 : η * ∑ y, w y ^ 3 ≤ Real.sqrt B₂ * L ^ 2 := by
    refine pj_le_sqrt hB₂ (sq_nonneg L) ?_
    have h := pj_wcs Finset.univ (fun y => w y ^ 2) w fun y => sq_nonneg _
    have e3 : ∀ y, w y ^ 2 * w y = w y ^ 3 := fun y => by ring
    have e4 : ∀ y, w y ^ 2 * w y ^ 2 = w y ^ 4 := fun y => by ring
    simp only [e3, e4] at h
    calc (η * ∑ y, w y ^ 3) ^ 2 = η ^ 2 * (∑ y, w y ^ 3) ^ 2 := by ring
      _ ≤ η ^ 2 * ((∑ y, w y ^ 2) * ∑ y, w y ^ 4) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (η * ∑ y, w y ^ 2) * (η * ∑ y, w y ^ 4) := by ring
      _ ≤ B₂ * (L ^ 2) ^ 2 := by
          rw [← pow_mul]
          exact mul_le_mul hw2 hw4 (by positivity) hB₂
  calc η * ∑ y, ‖Gt x y ^ 3 - F x y ^ 3‖ ≤ η * ∑ y, 5 * (Cp ^ 2 * (p y ^ 2 * w y) + w y ^ 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) hη.le
    _ = 5 * (Cp ^ 2 * (η * ∑ y, p y ^ 2 * w y) + η * ∑ y, w y ^ 3) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ ≤ _ := by gcongr

/-- `∑_y |(Q²)_xy|² ≤ 64β⁴(c₁ + 2ρ_A²λ + ρ_B²λ)` for `|Q| ≤ 2β(A + B)` with `A` symmetric of row
sums `ρ_A`, rows of `B` summing to `ρ_B` with squares summing to `λ`, and
`∑_y (∑_k A_xk A_ky)² ≤ c₁`. -/
private theorem pj_QQ (Q : Matrix (Site l) (Site l) ℂ) (A B : Site l → Site l → ℝ)
    {β ρA ρB lam c₁ : ℝ} (hβ : 0 ≤ β) (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y)
    (hρA : 0 ≤ ρA) (hρB : 0 ≤ ρB)
    (hQ : ∀ x y, ‖Q x y‖ ≤ 2 * β * (A x y + B x y)) (hAs : ∀ x y, A y x = A x y)
    (hArow : ∀ x, ∑ y, A x y ≤ ρA) (hBrow : ∀ x, ∑ y, B x y ≤ ρB)
    (hB2 : ∀ x, ∑ y, B x y ^ 2 ≤ lam) (x : Site l)
    (hAA : ∑ y, (∑ k, A x k * A k y) ^ 2 ≤ c₁) :
    ∑ y, ‖(Q * Q) x y‖ ^ 2 ≤ 64 * β ^ 4 * (c₁ + 2 * ρA ^ 2 * lam + ρB ^ 2 * lam) := by
  have hl : 0 ≤ lam := (Finset.sum_nonneg fun y _ => sq_nonneg (B x y)).trans (hB2 x)
  have h2 : ∑ y, (∑ k, A x k * B k y) ^ 2 ≤ ρA ^ 2 * lam := by
    refine (pj_mink (fun k => A x k) B fun k => hA x k).trans ?_
    calc (∑ k, A x k) * ∑ k, A x k * ∑ y, B k y ^ 2 ≤ ρA * ∑ k, A x k * lam :=
          mul_le_mul (hArow x) (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB2 k)
            (hA x k)) (Finset.sum_nonneg fun k _ => mul_nonneg (hA x k)
              (Finset.sum_nonneg fun y _ => sq_nonneg _)) hρA
      _ = ρA * ((∑ k, A x k) * lam) := by rw [Finset.sum_mul]
      _ ≤ ρA * (ρA * lam) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hArow x) hl) hρA
      _ = ρA ^ 2 * lam := by ring
  have h3 : ∑ y, (∑ k, B x k * A k y) ^ 2 ≤ ρA ^ 2 * lam := by
    refine (pj_mink' (fun k => B x k) A hA hρA (fun y => ?_) hArow).trans ?_
    · simpa only [hAs] using hArow y
    · calc ρA * ρA * ∑ k, B x k ^ 2 ≤ ρA * ρA * lam :=
            mul_le_mul_of_nonneg_left (hB2 x) (mul_nonneg hρA hρA)
        _ = ρA ^ 2 * lam := by ring
  have h4 : ∑ y, (∑ k, B x k * B k y) ^ 2 ≤ ρB ^ 2 * lam := by
    refine (pj_mink (fun k => B x k) B fun k => hB x k).trans ?_
    calc (∑ k, B x k) * ∑ k, B x k * ∑ y, B k y ^ 2 ≤ ρB * ∑ k, B x k * lam :=
          mul_le_mul (hBrow x) (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB2 k)
            (hB x k)) (Finset.sum_nonneg fun k _ => mul_nonneg (hB x k)
              (Finset.sum_nonneg fun y _ => sq_nonneg _)) hρB
      _ = ρB * ((∑ k, B x k) * lam) := by rw [Finset.sum_mul]
      _ ≤ ρB * (ρB * lam) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hBrow x) hl) hρB
      _ = ρB ^ 2 * lam := by ring
  refine (pj_QQ_row Q A B hβ hA hB hQ x).trans ?_
  have : 0 ≤ 64 * β ^ 4 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ this
  linarith

/-- Rows of the remainder: `∑_y |G̃_xy||(S² − I − 2Q)_xy| ≤ √(4/β̃) · 11C₀² · √q₂` for
`S² − I − 2Q = Q²(3I − 2Q)S²`, `‖S‖ ≤ C₀`, row sums of `|Q|` at most `4` and
`∑_y |(Q²)_xy|² ≤ q₂`. -/
private theorem pj_R_row (Gt S : Matrix (Site l) (Site l) ℂ) {βt C₀ q₂ : ℝ} (hβ : 0 < βt)
    (hC₀ : 0 ≤ C₀) (hSs : ∀ a b, S b a = S a b) (hGs : ∀ a b, Gt b a = Gt a b)
    (h1 : S * (1 - analyticQ Gt βt) = 1) (h2 : (1 - analyticQ Gt βt) * S = 1)
    (hS : OpNormLe S C₀) (hQrow : ∀ x, ∑ y, ‖analyticQ Gt βt x y‖ ≤ 4)
    (hG : ∀ x, ∑ y, ‖Gt x y‖ ^ 2 ≤ 4 / βt) (x : Site l)
    (hQQ : ∑ y, ‖(analyticQ Gt βt * analyticQ Gt βt) x y‖ ^ 2 ≤ q₂) :
    ∑ y, ‖Gt x y‖ * ‖(S * S - 1 - analyticQ Gt βt - analyticQ Gt βt) x y‖ ≤
      Real.sqrt (4 / βt) * (11 * C₀ ^ 2 * Real.sqrt q₂) := by
  set Q := analyticQ Gt βt with hQ
  have hQs : ∀ a b, Q b a = Q a b := fun a b => by
    simp only [hQ, analyticQ, of_apply, hGs]
  set N : Matrix (Site l) (Site l) ℂ := 1 + 1 + 1 - Q - Q with hN
  have hNs : ∀ a b, N b a = N a b := fun a b => by
    have h1s : (1 : Matrix (Site l) (Site l) ℂ) b a = (1 : Matrix (Site l) (Site l) ℂ) a b := by
      simp only [Matrix.one_apply, eq_comm]
    simp only [hN, Matrix.sub_apply, Matrix.add_apply, h1s, hQs]
  have hNrow : ∀ a, ∑ b, ‖N a b‖ ≤ 11 := fun a => by
    have hpt : ∀ b, ‖N a b‖ ≤ 3 * ‖(1 : Matrix (Site l) (Site l) ℂ) a b‖ + 2 * ‖Q a b‖ :=
      fun b => by
        have e : N a b = 3 * (1 : Matrix (Site l) (Site l) ℂ) a b - 2 * Q a b := by
          simp only [hN, Matrix.sub_apply, Matrix.add_apply]
          ring
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_ofNat]
        exact le_rfl
    have h1 : ∑ b, ‖(1 : Matrix (Site l) (Site l) ℂ) a b‖ = 1 := by
      simp only [Matrix.one_apply]
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), norm_zero])
        (fun h => absurd (Finset.mem_univ a) h), ite_eq_left rfl, norm_one]
    calc ∑ b, ‖N a b‖ ≤ ∑ b, (3 * ‖(1 : Matrix (Site l) (Site l) ℂ) a b‖ + 2 * ‖Q a b‖) :=
          Finset.sum_le_sum fun b _ => hpt b
      _ = 3 * (∑ b, ‖(1 : Matrix (Site l) (Site l) ℂ) a b‖) + 2 * ∑ b, ‖Q a b‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 3 * 1 + 2 * 4 := by rw [h1]; linarith [hQrow a]
      _ = 11 := by norm_num
  have hNop : OpNormLe N 11 := pj_schur_symm (by norm_num) hNs hNrow
  have hST : Sᵀ = S := by
    ext a b
    rw [transpose_apply, hSs]
  have hNT : Nᵀ = N := by
    ext a b
    rw [transpose_apply, hNs]
  have hMT : OpNormLe (N * (S * S))ᵀ (C₀ * C₀ * 11) := by
    rw [transpose_mul, transpose_mul, hST, hNT]
    exact pj_op_mul (pj_op_mul hS hS) hNop
  have hR : S * S - 1 - Q - Q = Q * Q * (N * (S * S)) := by
    rw [pj_SQ_identity h1 h2, hN, Matrix.mul_assoc]
  have hrow := pj_row_mul (Q * Q) (N * (S * S)) hMT x
  rw [← hR] at hrow
  have hq0 : 0 ≤ q₂ := (Finset.sum_nonneg fun y _ => sq_nonneg _).trans hQQ
  calc ∑ y, ‖Gt x y‖ * ‖(S * S - 1 - Q - Q) x y‖
      ≤ Real.sqrt (∑ y, ‖Gt x y‖ ^ 2) * Real.sqrt (∑ y, ‖(S * S - 1 - Q - Q) x y‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (4 / βt) * Real.sqrt ((C₀ * C₀ * 11) ^ 2 * q₂) := by
        gcongr
        · exact hG x
        · exact hrow.trans (mul_le_mul_of_nonneg_left hQQ (sq_nonneg _))
    _ = Real.sqrt (4 / βt) * (11 * C₀ ^ 2 * Real.sqrt q₂) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring

/-- At the data of §13: `S = (I − β̃G̃ ∘ G̃)⁻¹` and `g_a ỹ_a = a'ᵀ(G̃ ∘ (S² − I))a'` with
`a' = √β̃ G̃e_a` (§13.5). -/
private theorem pj_cl_gd {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (Z : Site l → ℝ) (s : ℝ)
    (ν : Site l → ℂ) (hν : IsPositiveRoot (respHam Z) E (remVar γ s) ν)
    (hdet : IsUnit (1 - (clData E γ Y (Z, s) ν).Qd).det) :
    physS (clData E γ Y (Z, s) ν) =
        (1 - analyticQ (fieldPencil (respHam Z) E (remVar γ s) ν)⁻¹ (remVar γ s))⁻¹ ∧
      ∀ a, (clData E γ Y (Z, s) ν).gd a * ((ν a).im : ℂ) =
        (fun j => ((Real.sqrt (remVar γ s) : ℝ) : ℂ) *
            (fieldPencil (respHam Z) E (remVar γ s) ν)⁻¹ j a)
          ⬝ᵥ (((fieldPencil (respHam Z) E (remVar γ s) ν)⁻¹ ⊙
            (physS (clData E γ Y (Z, s) ν) * physS (clData E γ Y (Z, s) ν) - 1)) *ᵥ
          fun j => ((Real.sqrt (remVar γ s) : ℝ) : ℂ) *
            (fieldPencil (respHam Z) E (remVar γ s) ν)⁻¹ j a) := by
  set d := clData E γ Y (Z, s) ν with hd
  set Gt := (fieldPencil (respHam Z) E (remVar γ s) ν)⁻¹ with hGt
  set βt := remVar γ s with hβt
  have hβt0 : 0 < βt := mul_pos hγ (Real.exp_pos _)
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  obtain ⟨hH, hHr, hβ, hm, hν', hG⟩ := pj_cl_root hγ hY (Z, s) ν hν
  have hy : ∀ a, 0 < d.y a := hν'.2.2
  have hsym : ∀ a b, d.G b a = d.G a b := fun a b => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν'.1 a b
  have hGs : ∀ a b, Gt b a = Gt a b := pj_pencil_symm Z E βt ν
  have hQ : analyticQ d.G d.β = analyticQ Gt βt := by
    ext a b
    simp only [analyticQ, of_apply, hd, clData, Matrix.smul_apply, smul_eq_mul, hGt, hβt]
    push_cast
    field_simp
  refine ⟨by rw [physS, hQ], fun a => ?_⟩
  set X := physS d * physS d - 1 with hX
  have h := pj_gd d hm hβ hy hdet hsym a
  have hyv : ((ν a).im : ℂ) = (Y : ℂ) * (d.y a : ℂ) := by
    simp only [hd, RespData.y, clData, Complex.div_ofReal_im]
    push_cast
    field_simp
  have hdG : ∀ x y, d.G x y = ((Y⁻¹ : ℝ) : ℂ) * Gt x y := fun x y => rfl
  have hdβ : d.β = Y ^ 2 * βt := rfl
  have hsq : ((Real.sqrt βt : ℝ) : ℂ) * ((Real.sqrt βt : ℝ) : ℂ) = (βt : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβt0.le]
  rw [hyv, mul_comm (Y : ℂ), ← mul_assoc, h, hdβ]
  simp only [hdG, dotProduct, mulVec, hadamard_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  push_cast
  field_simp
  rw [hGs x a]
  linear_combination (-(Gt x a * Gt x y * X x y * Gt y a)) * hsq

/-- The window of the free root with `Y ≥ 1` and `1 + log 𝔪 ≤ (C + 1)Y` (`η = Y/𝔪`). -/
private theorem pj_window (aE : ℝ) (haE : 0 < aE) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ Ca 𝔪₀ : ℝ, 0 < Ca ∧ 2 ≤ 𝔪₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
      0 < ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ∧
      |((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re| + ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ r₀ ∧
      1 ≤ ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ^ 2 * l ∧
      1 + |Real.log ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im| ≤ Ca * m.im ∧
      1 ≤ m.im ∧ 1 + Real.log 𝔪 ≤ (Ca + 1) * m.im := by
  obtain ⟨Ca, hCa, hW⟩ := freeRoot_window aE haE
  obtain ⟨𝔪₁, h𝔪₁⟩ := hW r₀ hr₀
  refine ⟨Ca, max (max 𝔪₁ 2) (Real.exp Ca), hCa, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm
  have h𝔪2 : 2 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪
  have h𝔪e : Real.exp Ca ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hη, hr, hL2, hΛ⟩ := h𝔪₁ 𝔪 ((le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)) l hl E
    hE m hm
  have hzim := pj_zim E (1 / 𝔪) m
  set η := ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im with hηdef
  have hY : 0 < m.im := by
    rw [hzim] at hη
    exact pos_of_mul_pos_right hη (by positivity)
  have hlog : Real.log η = Real.log m.im - Real.log 𝔪 := by
    rw [hzim, Real.log_mul (by positivity) hY.ne', one_div, Real.log_inv]
    ring
  have hlm : Real.log 𝔪 ≤ Real.log m.im + |Real.log η| := by
    linarith [neg_abs_le (Real.log η)]
  have hlY : Real.log m.im ≤ m.im - 1 := Real.log_le_sub_one_of_pos hY
  have hCa𝔪 : Ca ≤ Real.log 𝔪 := by
    rw [← Real.log_exp Ca]
    exact Real.log_le_log (Real.exp_pos _) h𝔪e
  have hY1 : 1 ≤ m.im := by
    by_contra h
    have h : m.im < 1 := not_le.mp h
    have hl0 : Real.log m.im < 0 := Real.log_neg hY h
    nlinarith
  refine ⟨hη, hr, hL2, hΛ, hY1, ?_⟩
  linarith

/-- `sa⁶C² + 2sa⁶L⁴s² + 100sa²L⁴s² ≤ sa²(C + 11L²)²s²` for `0 < sa ≤ 1 ≤ s`, `C ≥ 0`. -/
private theorem pj_arith_q {Cc Lb sa sY : ℝ} (hCc : 0 ≤ Cc) (hsa0 : 0 < sa) (hsa1 : sa ≤ 1)
    (hsY1 : 1 ≤ sY) :
    sa ^ 6 * Cc ^ 2 + 2 * sa ^ 6 * Lb ^ 4 * sY ^ 2 + 100 * sa ^ 2 * Lb ^ 4 * sY ^ 2 ≤
      sa ^ 2 * ((Cc + 11 * Lb ^ 2) ^ 2 * sY ^ 2) := by
  have hs4 : sa ^ 4 ≤ 1 := pow_le_one₀ hsa0.le hsa1
  have hY2 : 1 ≤ sY ^ 2 := one_le_pow₀ hsY1
  have hL : 0 ≤ Lb ^ 4 := by positivity
  have inner : sa ^ 4 * Cc ^ 2 + 2 * sa ^ 4 * Lb ^ 4 * sY ^ 2 + 100 * Lb ^ 4 * sY ^ 2 ≤
      (Cc + 11 * Lb ^ 2) ^ 2 * sY ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hs4 (sq_nonneg Cc),
      mul_le_mul_of_nonneg_left hY2 (sq_nonneg Cc),
      mul_le_mul_of_nonneg_right hs4 (mul_nonneg hL (sq_nonneg sY)),
      mul_nonneg (mul_nonneg hCc (sq_nonneg Lb)) (sq_nonneg sY),
      mul_nonneg hL (sq_nonneg sY)]
  have := mul_le_mul_of_nonneg_left inner (sq_nonneg sa)
  calc sa ^ 6 * Cc ^ 2 + 2 * sa ^ 6 * Lb ^ 4 * sY ^ 2 + 100 * sa ^ 2 * Lb ^ 4 * sY ^ 2 =
        sa ^ 2 * (sa ^ 4 * Cc ^ 2 + 2 * sa ^ 4 * Lb ^ 4 * sY ^ 2 + 100 * Lb ^ 4 * sY ^ 2) := by
        ring
    _ ≤ _ := this

/-- The arithmetic of (13.22): the three parts of the form are at most
`K₀(a_sZ_b + Y^{−1/2}(a_s(1 + H_b) + √a_s(1 + L_b²)))`. -/
private theorem pj_feedback_arith {η Y as CM Cp Ca Cc C₀ Zb Hb Lb βt t₃ q₂ tR : ℝ} (hη0 : 0 < η)
    (hY1 : 1 ≤ Y) (has0 : 0 < as) (has1 : as ≤ 1) (hCM : 0 ≤ CM) (hCp : 0 ≤ Cp) (hCa : 0 ≤ Ca)
    (hCc : 0 ≤ Cc) (hZb0 : 0 ≤ Zb) (hHb0 : 0 ≤ Hb)
    (hβt : βt = as * η / Y)
    (ht₃ : t₃ =
      5 * (Cp ^ 2 * (Real.sqrt (Cp * Ca * Y) * Hb) + Real.sqrt (10 * Y / as) * Lb ^ 2) / η)
    (hq₂ : q₂ = 64 * βt ^ 4 * (Cc ^ 2 * Y / η ^ 3 + 2 * (Y / η) ^ 2 * (Lb ^ 4 / η) +
      (10 * Y / (as * η)) ^ 2 * (Lb ^ 4 / η)))
    (htR : tR = Real.sqrt (4 / βt) * (11 * C₀ ^ 2 * Real.sqrt q₂)) :
    2 * βt / η * ((1 + CM) * Y * Zb + 4 * Real.sqrt Y) + 8 * βt * t₃ + 4 * tR ≤
      (2 * (1 + CM) + 8 + 40 * Cp ^ 2 * Real.sqrt (Cp * Ca) + 40 * Real.sqrt 10 +
        704 * C₀ ^ 2 * (Cc + 11)) *
      (as * Zb + Y ^ (-(1 / 2 : ℝ)) * (as * (1 + Hb) + Real.sqrt as * (1 + Lb ^ 2))) := by
  have hY : 0 < Y := by linarith
  have hβt0 : 0 < βt := by rw [hβt]; positivity
  set sY := Real.sqrt Y with hsYdef
  set sa := Real.sqrt as with hsadef
  have hsY : sY ^ 2 = Y := Real.sq_sqrt hY.le
  have hsa : sa ^ 2 = as := Real.sq_sqrt has0.le
  have hsY1 : 1 ≤ sY := Real.one_le_sqrt.mpr hY1
  have hsY0 : 0 < sY := by linarith
  have hsa0 : 0 < sa := Real.sqrt_pos.mpr has0
  have hsa1 : sa ≤ 1 := Real.sqrt_le_one.mpr has1
  have hrp : Y ^ (-(1 / 2 : ℝ)) = sY⁻¹ := by
    rw [Real.rpow_neg hY.le, ← Real.sqrt_eq_rpow]
  have hP1' : 2 * βt / η * ((1 + CM) * Y * Zb + 4 * sY) =
      2 * (1 + CM) * (as * Zb) + 8 * as * sY⁻¹ := by
    rw [hβt, ← hsY]
    field_simp
    ring
  have hP2' : 8 * βt * t₃ = 40 * Cp ^ 2 * Real.sqrt (Cp * Ca) * as * Hb * sY⁻¹ +
      40 * Real.sqrt 10 * sa * Lb ^ 2 * sY⁻¹ := by
    have e1 : Real.sqrt (Cp * Ca * Y) = Real.sqrt (Cp * Ca) * sY := Real.sqrt_mul (by positivity) Y
    have e2 : Real.sqrt (10 * Y / as) = Real.sqrt 10 * sY / sa := by
      rw [Real.sqrt_div' _ has0.le, Real.sqrt_mul (by norm_num) Y]
    rw [ht₃, e1, e2, hβt, ← hsY, ← hsa]
    field_simp
    ring
  have hP3' : 4 * tR ≤ 704 * C₀ ^ 2 * (Cc + 11 * Lb ^ 2) * sa * sY⁻¹ := by
    have hq : 4 / βt * q₂ ≤ (16 * (Cc + 11 * Lb ^ 2) * sa * sY⁻¹) ^ 2 := by
      have e : 4 / βt * q₂ = 256 * (sa ^ 6 * Cc ^ 2 + 2 * sa ^ 6 * Lb ^ 4 * sY ^ 2 +
          100 * sa ^ 2 * Lb ^ 4 * sY ^ 2) / sY ^ 4 := by
        rw [hq₂, hβt, ← hsY, ← hsa]
        field_simp
        ring
      have e' : (16 * (Cc + 11 * Lb ^ 2) * sa * sY⁻¹) ^ 2 =
          256 * (sa ^ 2 * ((Cc + 11 * Lb ^ 2) ^ 2 * sY ^ 2)) / sY ^ 4 := by
        field_simp
        ring
      rw [e, e']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (pj_arith_q hCc hsa0 hsa1 hsY1) (by norm_num)
    have hsq := Real.sqrt_le_sqrt hq
    rw [Real.sqrt_sq (by positivity)] at hsq
    calc 4 * tR = 44 * C₀ ^ 2 * Real.sqrt (4 / βt * q₂) := by
          rw [htR, Real.sqrt_mul (show (0 : ℝ) ≤ 4 / βt by positivity) q₂]
          ring
      _ ≤ 44 * C₀ ^ 2 * (16 * (Cc + 11 * Lb ^ 2) * sa * sY⁻¹) := by gcongr
      _ = 704 * C₀ ^ 2 * (Cc + 11 * Lb ^ 2) * sa * sY⁻¹ := by ring
  set c₂ := Real.sqrt (Cp * Ca) with hc₂
  set c₁₀ := Real.sqrt 10 with hc₁₀
  have hc₂0 : 0 ≤ c₂ := Real.sqrt_nonneg _
  have hc₁₀0 : 0 ≤ c₁₀ := Real.sqrt_nonneg _
  have hi : 0 < sY⁻¹ := inv_pos.mpr hsY0
  have X1 : 0 ≤ as * Zb := by positivity
  have X2 : 0 ≤ sY⁻¹ * (as * (1 + Hb)) := by positivity
  have X3 : 0 ≤ sY⁻¹ * (sa * (1 + Lb ^ 2)) := by positivity
  have hA2 : 8 * as * sY⁻¹ + 40 * Cp ^ 2 * c₂ * as * Hb * sY⁻¹ + 8 * sY⁻¹ * as * Hb +
      40 * Cp ^ 2 * c₂ * sY⁻¹ * as = (8 + 40 * Cp ^ 2 * c₂) * (sY⁻¹ * (as * (1 + Hb))) := by ring
  have hA2' : 0 ≤ 8 * sY⁻¹ * as * Hb + 40 * Cp ^ 2 * c₂ * sY⁻¹ * as := by positivity
  have hA3 : 40 * c₁₀ * sa * Lb ^ 2 * sY⁻¹ + 704 * C₀ ^ 2 * (Cc + 11 * Lb ^ 2) * sa * sY⁻¹ +
      (40 * c₁₀ * sa * sY⁻¹ + 704 * C₀ ^ 2 * sa * sY⁻¹ * (11 + Cc * Lb ^ 2)) =
      (40 * c₁₀ + 704 * C₀ ^ 2 * (Cc + 11)) * (sY⁻¹ * (sa * (1 + Lb ^ 2))) := by ring
  have hA3' : 0 ≤ 40 * c₁₀ * sa * sY⁻¹ + 704 * C₀ ^ 2 * sa * sY⁻¹ * (11 + Cc * Lb ^ 2) := by
    positivity
  have hK : (2 * (1 + CM) + 8 + 40 * Cp ^ 2 * c₂ + 40 * c₁₀ + 704 * C₀ ^ 2 * (Cc + 11)) *
      (as * Zb + sY⁻¹ * (as * (1 + Hb) + sa * (1 + Lb ^ 2))) =
      2 * (1 + CM) * (as * Zb) + (8 + 40 * Cp ^ 2 * c₂) * (sY⁻¹ * (as * (1 + Hb))) +
      (40 * c₁₀ + 704 * C₀ ^ 2 * (Cc + 11)) * (sY⁻¹ * (sa * (1 + Lb ^ 2))) +
      ((8 + 40 * Cp ^ 2 * c₂ + 40 * c₁₀ + 704 * C₀ ^ 2 * (Cc + 11)) * (as * Zb) +
        (2 * (1 + CM) + 40 * c₁₀ + 704 * C₀ ^ 2 * (Cc + 11)) * (sY⁻¹ * (as * (1 + Hb))) +
        (2 * (1 + CM) + 8 + 40 * Cp ^ 2 * c₂) * (sY⁻¹ * (sa * (1 + Lb ^ 2)))) := by ring
  have hK' : 0 ≤ (8 + 40 * Cp ^ 2 * c₂ + 40 * c₁₀ + 704 * C₀ ^ 2 * (Cc + 11)) * (as * Zb) +
      (2 * (1 + CM) + 40 * c₁₀ + 704 * C₀ ^ 2 * (Cc + 11)) * (sY⁻¹ * (as * (1 + Hb))) +
      (2 * (1 + CM) + 8 + 40 * Cp ^ 2 * c₂) * (sY⁻¹ * (sa * (1 + Lb ^ 2))) := by positivity
  rw [hrp, hP1', hP2', hK]
  linarith

/-- (13.22) at a positive root in the low ratio `|E|/η ≤ (log 𝔪)²`, with levels
`Z_b, L_b, H_b` of `Z' = max_iZ'_i`, `L'`, `H'`:
`‖v‖_∞ ≤ C(a_sZ_b + Y^{−1/2}(a_s(1 + H_b) + √a_s(1 + L_b²)))`, `a_s = e^{−s}`. -/
theorem cl_feedback (aE C₀ a : ℝ) (haE : 0 < aE) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (Z : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ) (Zb Lb Hb : ℝ),
    0 ≤ s → IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) ν →
    (∀ x, m.im / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2 * m.im) →
    let d := clData E (1 / 𝔪) m.im (Z, s) ν
    let Gt := (fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν)⁻¹
    InvBound d C₀ → PolySize d 𝔪 a →
    (∀ i, projMass l z m.im (remVar (1 / 𝔪) s) Gt i ≤ Zb) →
    (∀ x, muNorm l z.im 4 (wCol l z Gt x) ≤ Lb) →
    (∀ o x, muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) * wCol l z Gt x j) ≤ Hb) →
    supNorm d.v ≤ C * (Real.exp (-s) * Zb + m.im ^ (-(1 / 2 : ℝ)) *
      (Real.exp (-s) * (1 + Hb) + Real.sqrt (Real.exp (-s)) * (1 + Lb ^ 2))) := by
  obtain ⟨CM, 𝔪₁, hCM, -, hM⟩ := pj_moments aE haE
  obtain ⟨r₀, Cp, hr₀, hCp, hPf⟩ := colProfile_le
  obtain ⟨Ca, 𝔪₂, hCa, h𝔪₂2, hWin⟩ := pj_window aE haE r₀ hr₀
  obtain ⟨Cc, 𝔪₃, hCc, hConv⟩ := colProfile_conv aE haE
  obtain ⟨CW, hCW, hWI⟩ := warm_inverse C₀ a hC₀ ha
  set K₀ : ℝ := 2 * (1 + CM) + 8 + 40 * Cp ^ 2 * Real.sqrt (Cp * Ca) + 40 * Real.sqrt 10 +
    704 * C₀ ^ 2 * (Cc + 11) with hK₀
  have hK₀ : 0 < K₀ := by positivity
  refine ⟨2 * CW * (Ca + 1) * K₀, max (max 𝔪₁ 𝔪₂) 𝔪₃, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm z _ Z s ν Zb Lb Hb hs hν hy d Gt hinv hsize hZb hLb hHb
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪₂ : 𝔪₂ ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪₃ : 𝔪₃ ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪1 : 1 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  obtain ⟨hY, hzim, hη, hmom⟩ := hM 𝔪 h𝔪₁ l hl E hE m hm
  obtain ⟨-, hr, hL2, hΛ, hY1, hlog𝔪⟩ := hWin 𝔪 h𝔪₂ l hl E hE m hm
  set Y := m.im with hYdef
  set η := z.im with hηdef
  set as := Real.exp (-s) with has
  have has0 : 0 < as := Real.exp_pos _
  have has1 : as ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set βt := remVar (1 / 𝔪) s with hβtdef
  have hβt : βt = as * η / Y := by
    rw [hβtdef, remVar, hzim, ← has]
    field_simp
  have hβt0 : 0 < βt := by rw [hβt]; positivity
  set F := freeKernel l z with hFdef
  have hFs : ∀ a b, F b a = F a b := pj_F_symm z
  have hGs : ∀ a b, Gt b a = Gt a b := pj_pencil_symm Z E βt ν
  -- the data of §13
  obtain ⟨hH, hHr, hβ, hm', hν', hG⟩ := pj_cl_root hγ hY (Z, s) ν hν
  have hWard := hWI l ((Y : ℂ) • respHam Z) (Y * E) 𝔪 d hH hHr hβ hm' h𝔪1 hν' hG hinv hsize
  have hSrow := hWard.2.2.1
  obtain ⟨hphysS, hgd⟩ := pj_cl_gd hγ hY Z s ν hν hinv.1
  have hyd : ∀ x, 0 < d.y x := hν'.2.2
  have hdsym : ∀ a b, d.G b a = d.G a b := fun a b => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν'.1 a b
  have hSs : ∀ a b, physS d b a = physS d a b := pj_S_symm d hdsym
  have hSop : OpNormLe (physS d) C₀ := pj_physS_op d hm' hβ hyd hinv
  have hunit := pj_unit d hyd hinv.1
  have hQd : analyticQ d.G d.β = analyticQ Gt βt := by
    ext a b
    simp only [analyticQ, of_apply, d, clData, Matrix.smul_apply, smul_eq_mul, Gt, βt]
    have : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    push_cast
    field_simp
  have h1 : physS d * (1 - analyticQ Gt βt) = 1 := by
    rw [physS, hQd]
    rw [hQd] at hunit
    exact nonsing_inv_mul _ hunit
  have h2 : (1 - analyticQ Gt βt) * physS d = 1 := by
    rw [physS, hQd]
    rw [hQd] at hunit
    exact mul_nonsing_inv _ hunit
  -- Ward and the free moments in rows
  have hGrow : ∀ x, ∑ y, ‖Gt x y‖ ^ 2 ≤ 4 / βt := fun x => by
    rw [le_div_iff₀ hβt0, mul_comm]
    have := pj_ward_col Z hβt0.le hY hν hy x
    calc βt * ∑ y, ‖Gt x y‖ ^ 2 = βt * ∑ y, ‖Gt y x‖ ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun y _ => by rw [hGs]
      _ ≤ 4 := this
  have hFrow : ∀ x, η * ∑ y, ‖F x y‖ ^ 2 = Y := fun x => by
    rw [← (hmom x).1]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by rw [hFs]
  have hη0 : 0 < η := hη
  have hHb0 : 0 ≤ Hb := (pj_mu_nonneg hη0.le 2 _).trans (hHb 0 0)
  have hLb0 : 0 ≤ Lb := (pj_mu_nonneg hη0.le 4 _).trans (hLb 0)
  have hZb0 : 0 ≤ Zb := (Finset.sum_nonneg fun x _ => sq_nonneg _).trans (hZb 0)
  -- the profile of the rows of `F`
  have hprof : ∀ x, (∀ y, ‖F x y‖ ≤ Cp * colProfile l z x y) ∧
      η * ∑ y, colProfile l z x y ^ 2 ≤ Cp * Ca * Y := fun x => by
    obtain ⟨hFp, hp2, -⟩ := hPf l z hη0 hr hL2 x
    refine ⟨fun y => by rw [← hFs x y]; exact hFp y, ?_⟩
    have e : muNorm l z.im 2 (fun y => (colProfile l z x y : ℂ)) ^ 2 =
        η * ∑ y, colProfile l z x y ^ 2 := by
      rw [pj_mu2 hη0.le]
      congr 1
      exact Finset.sum_congr rfl fun y _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h4 : 0 ≤ muNorm l z.im 4 (fun y => (colProfile l z x y : ℂ)) ^ 4 :=
      pow_nonneg (pj_mu_nonneg hη0.le 4 _) 4
    have hΛ' : Cp * (1 + |Real.log z.im|) ≤ Cp * (Ca * Y) := mul_le_mul_of_nonneg_left hΛ hCp.le
    rw [← e]
    linarith
  -- the columns `w = G̃ − F`
  have hW2 : ∀ x, η * ∑ y, ‖Gt x y - F x y‖ ^ 2 ≤ 10 * Y / as := fun x => by
    have hpt : ∀ y, ‖Gt x y - F x y‖ ^ 2 ≤ 2 * ‖Gt x y‖ ^ 2 + 2 * ‖F x y‖ ^ 2 := fun y => by
      have := pj_sq_add (Gt x y) (-F x y)
      rwa [← sub_eq_add_neg, norm_neg] at this
    have hG4 : η * ∑ y, ‖Gt x y‖ ^ 2 ≤ 4 * Y / as := by
      calc η * ∑ y, ‖Gt x y‖ ^ 2 ≤ η * (4 / βt) := mul_le_mul_of_nonneg_left (hGrow x) hη0.le
        _ = 4 * Y / as := by rw [hβt]; field_simp
    have hYas : Y ≤ Y / as := by rw [le_div_iff₀ has0]; nlinarith
    calc η * ∑ y, ‖Gt x y - F x y‖ ^ 2 ≤ η * ∑ y, (2 * ‖Gt x y‖ ^ 2 + 2 * ‖F x y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) hη0.le
      _ = 2 * (η * ∑ y, ‖Gt x y‖ ^ 2) + 2 * (η * ∑ y, ‖F x y‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 2 * (4 * Y / as) + 2 * (Y / as) := by rw [hFrow x]; linarith
      _ = 10 * Y / as := by ring
  have hW4 : ∀ x, η * ∑ y, ‖Gt x y - F x y‖ ^ 4 ≤ Lb ^ 4 := fun x => by
    have h := pj_mu4_le hη0.le (hLb x)
    calc η * ∑ y, ‖Gt x y - F x y‖ ^ 4 = η * ∑ y, ‖wCol l z Gt x y‖ ^ 4 := by
          congr 1
          exact Finset.sum_congr rfl fun y _ => by rw [wCol, hGs, hFs]
      _ ≤ Lb ^ 4 := h
  have hWH : ∀ x, η * ∑ y, colProfile l z x y ^ 2 * ‖Gt x y - F x y‖ ^ 2 ≤ Hb ^ 2 := fun x => by
    have h := pj_mu2_le hη0.le (hHb x x)
    calc η * ∑ y, colProfile l z x y ^ 2 * ‖Gt x y - F x y‖ ^ 2 =
          η * ∑ y, ‖(colProfile l z x y : ℂ) * wCol l z Gt x y‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, wCol, hGs, hFs]
      _ ≤ Hb ^ 2 := h
  -- the replacement `G̃^{∘3} → F^{∘3}`
  set t₃ : ℝ := 5 * (Cp ^ 2 * (Real.sqrt (Cp * Ca * Y) * Hb) + Real.sqrt (10 * Y / as) * Lb ^ 2) / η
    with ht₃
  have ht₃0 : 0 ≤ t₃ := by positivity
  have hD3 : ∀ x, ∑ y, ‖Gt x y ^ 3 - F x y ^ 3‖ ≤ t₃ := fun x => by
    rw [ht₃, le_div_iff₀ hη0, mul_comm]
    exact pj_D3_row Gt F x (colProfile l z x) hη0 (by positivity) (by positivity) hHb0
      (hprof x).1 (hprof x).2 (hWH x) (hW2 x) (hW4 x)
  -- the remainder
  set Q := analyticQ Gt βt with hQ
  have hQn : ∀ x y, ‖Q x y‖ = βt * ‖Gt x y‖ ^ 2 := fun x y => by
    rw [hQ, analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hβt0.le]
  have hQrow : ∀ x, ∑ y, ‖Q x y‖ ≤ 4 := fun x => by
    simp only [hQn, ← Finset.mul_sum]
    have := hGrow x
    rw [le_div_iff₀ hβt0] at this
    linarith
  set c₁ : ℝ := Cc ^ 2 * Y / η ^ 3 with hc₁
  set q₂ : ℝ := 64 * βt ^ 4 * (c₁ + 2 * (Y / η) ^ 2 * (Lb ^ 4 / η) +
    (10 * Y / (as * η)) ^ 2 * (Lb ^ 4 / η)) with hq₂
  have hQQ : ∀ x, ∑ y, ‖(Q * Q) x y‖ ^ 2 ≤ q₂ := fun x => by
    refine pj_QQ Q (fun x y => ‖F x y‖ ^ 2) (fun x y => ‖Gt x y - F x y‖ ^ 2) hβt0.le
      (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (by positivity) (by positivity)
      (fun x y => ?_) (fun x y => by simp only [hFs]) (fun x => ?_) (fun x => ?_) (fun x => ?_) x ?_
    · rw [hQn]
      have := pj_sq_add (F x y) (Gt x y - F x y)
      rw [add_sub_cancel] at this
      nlinarith
    · rw [← hFrow x, mul_div_cancel_left₀ _ hη0.ne']
    · rw [le_div_iff₀ (by positivity)]
      have := hW2 x
      rw [le_div_iff₀ has0] at this
      calc (∑ y, ‖Gt x y - F x y‖ ^ 2) * (as * η) = (η * ∑ y, ‖Gt x y - F x y‖ ^ 2) * as := by ring
        _ ≤ 10 * Y := this
    · rw [le_div_iff₀ hη0, mul_comm]
      calc η * ∑ y, (‖Gt x y - F x y‖ ^ 2) ^ 2 = η * ∑ y, ‖Gt x y - F x y‖ ^ 4 := by
            congr 1
            exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ Lb ^ 4 := hW4 x
    · have hc := (hConv 𝔪 h𝔪₃ l hl E hE m hm x).2.2.2.1
      have hc1 : muNorm l z.im 2 (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) x y) ≤
          Cc * Real.sqrt Y := by
        have := pj_mu_nonneg hη0.le 2 (muApply l z.im (kernelSq l z)
          fun x' => ((colProfile l z x x' ^ 2 : ℝ) : ℂ))
        have := pj_mu_nonneg hη0.le 2 (muApply l z.im (muComp l z.im (kernelSq l z) (kernelSq l z))
          fun x' => ((colProfile l z x x' ^ 2 : ℝ) : ℂ))
        linarith
      have h2 := pj_mu2_le hη0.le hc1
      have e : ∀ y, ‖muComp l z.im (kernelSq l z) (kernelSq l z) x y‖ =
          η * ∑ k, ‖F x k‖ ^ 2 * ‖F k y‖ ^ 2 := fun y => by
        have e1 : muComp l z.im (kernelSq l z) (kernelSq l z) x y =
            ((η * ∑ k, ‖F x k‖ ^ 2 * ‖F k y‖ ^ 2 : ℝ) : ℂ) := by
          simp only [muComp, kernelSq, of_apply]
          push_cast
          rfl
        rw [e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [e, mul_pow] at h2
      rw [hc₁, le_div_iff₀ (by positivity)]
      rw [Real.sq_sqrt hY.le] at h2
      calc (∑ y, (∑ k, ‖F x k‖ ^ 2 * ‖F k y‖ ^ 2) ^ 2) * η ^ 3 =
            η * ∑ y, η ^ 2 * (∑ k, ‖F x k‖ ^ 2 * ‖F k y‖ ^ 2) ^ 2 := by
            rw [← Finset.mul_sum]; ring
        _ ≤ Cc ^ 2 * Y := h2
  set tR : ℝ := Real.sqrt (4 / βt) * (11 * C₀ ^ 2 * Real.sqrt q₂) with htR
  have hC₀0 : 0 ≤ C₀ := by linarith
  have htR0 : 0 ≤ tR := by positivity
  have hRrow : ∀ x, ∑ y, ‖Gt x y‖ * ‖(physS d * physS d - 1 - Q - Q) x y‖ ≤ tR := fun x =>
    pj_R_row Gt (physS d) hβt0 hC₀0 hSs hGs h1 h2 hSop hQrow hGrow x (hQQ x)
  -- the form, `g` and `v`
  obtain ⟨hPP, -, hPs, -, hPV, -, hP1, hPr⟩ := pj_proj l z Y
  have hVn := pj_V_norm z hη0 hY hCM.le (fun u => (hmom u).1) (fun u => (hmom u).2.1)
  set Fb : ℝ := 2 * βt / η * ((1 + CM) * Y * Zb + 4 * Real.sqrt Y) + 8 * βt * t₃ + 4 * tR
    with hFb
  have hFb0 : 0 ≤ Fb := by positivity
  have hgd' : ∀ i, ‖d.gd i‖ ≤ 2 * Fb / Y := fun i => by
    have hx : ∑ j, ‖((Real.sqrt βt : ℝ) : ℂ) * Gt j i‖ ^ 2 ≤ 4 := by
      simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hβt0.le, ← Finset.mul_sum]
      exact pj_ward_col Z hβt0.le hY hν hy i
    have hZi : ∑ a, ‖(highProj l z Y *ᵥ fun j => ((Real.sqrt βt : ℝ) : ℂ) * Gt j i) a‖ ^ 2 ≤ Zb :=
      hZb i
    have htV : 0 ≤ (1 + CM) * Y := by positivity
    have hb := pj_form_bound (Gt := Gt) (F := F) (S := physS d) (P := highProj l z Y) (βt := βt)
      (η := η) (Y := Y) (tV := (1 + CM) * Y) (t₃ := t₃) (tR := tR) (Zp := Zb)
      hβt0 hη0 hGs hFs hSs h1 h2 hPs hPP hPV hP1 hPr htV hVn ht₃0 hD3 htR0 hRrow _ hx hZi
    have hgi : d.gd i * ((ν i).im : ℂ) = (fun j => ((Real.sqrt βt : ℝ) : ℂ) * Gt j i) ⬝ᵥ
        ((Gt ⊙ (physS d * physS d - 1)) *ᵥ fun j => ((Real.sqrt βt : ℝ) : ℂ) * Gt j i) := hgd i
    have hyi : 0 ≤ (ν i).im := by linarith [(hy i).1]
    rw [← hgi, norm_mul, Complex.norm_real, Real.norm_of_nonneg hyi] at hb
    rw [le_div_iff₀ hY]
    calc ‖d.gd i‖ * Y = 2 * (‖d.gd i‖ * (Y / 2)) := by ring
      _ ≤ 2 * (‖d.gd i‖ * (ν i).im) := by gcongr; exact (hy i).1
      _ ≤ 2 * Fb := by linarith
  have hlog0 : 0 ≤ 1 + Real.log 𝔪 := by linarith [Real.log_nonneg h𝔪1.le]
  have hv : ∀ x, ‖d.v x‖ ≤ 2 * CW * (Ca + 1) * Fb := fun x => by
    have e : d.v x = ∑ k, d.S x k * d.gd k := rfl
    have hS := hSrow x
    calc ‖d.v x‖ ≤ ∑ k, ‖d.S x k‖ * ‖d.gd k‖ := by
          rw [e]
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
      _ ≤ ∑ k, ‖d.S x k‖ * (2 * Fb / Y) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hgd' k) (norm_nonneg _)
      _ = (∑ k, ‖d.S x k‖) * (2 * Fb / Y) := by rw [Finset.sum_mul]
      _ ≤ CW * (1 + Real.log 𝔪) * (2 * Fb / Y) :=
          mul_le_mul_of_nonneg_right hS (by positivity)
      _ ≤ CW * ((Ca + 1) * Y) * (2 * Fb / Y) := by gcongr
      _ = 2 * CW * (Ca + 1) * Fb := by field_simp
  have hFbK := pj_feedback_arith hη0 hY1 has0 has1 hCM.le hCp.le hCa.le hCc.le hZb0 hHb0
    hβt ht₃ hq₂ htR
  refine ciSup_le fun x => (hv x).trans ?_
  calc 2 * CW * (Ca + 1) * Fb ≤ 2 * CW * (Ca + 1) *
        (K₀ * (as * Zb + Y ^ (-(1 / 2 : ℝ)) * (as * (1 + Hb) + Real.sqrt as * (1 + Lb ^ 2)))) :=
        mul_le_mul_of_nonneg_left hFbK (by positivity)
    _ = _ := by ring

/-! ### Noise and generator calculus -/

open Filter Topology

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem pj_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem pj_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

omit [NeZero l] in
/-- The noise of a constant vanishes. -/
private theorem pj_nz_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) (j : Site l) :
    noiseCoef γ (fun _ => c) p j = 0 := by
  simp [noiseCoef]

/-- The generator of a constant vanishes. -/
private theorem pj_gen_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun _ => c) p = 0 := by
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise is additive. -/
private theorem pj_nz_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (j : Site l) :
    noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j := by
  simp only [noiseCoef]
  rw [fderiv_fun_add ((pj_sZ hF).differentiableAt (by norm_num))
    ((pj_sZ hG).differentiableAt (by norm_num))]
  simp [mul_add]

/-- The generator is additive. -/
private theorem pj_gen_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  simp only [gen]
  rw [deriv_fun_add (pj_sS hF) (pj_sS hG),
    show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
      from rfl, iteratedFDeriv_add_apply (pj_sZ hF) (pj_sZ hG)]
  simp only [add_apply, Finset.sum_add_distrib]
  ring

/-- The noise of a finite sum. -/
private theorem pj_nz_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) (j : Site l) :
    noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pj_nz_const γ 0 p j
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [pj_nz_add γ (hF i) (ContDiffAt.sum fun k _ => hF k) j, ih]

/-- The generator of a finite sum. -/
private theorem pj_gen_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pj_gen_const γ 0 p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [pj_gen_add γ (hF i) (ContDiffAt.sum fun k _ => hF k), ih]

/-- The noise commutes with a real-linear map. -/
private theorem pj_nz_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  simp only [noiseCoef]
  have hd := (pj_sZ hF).differentiableAt (by norm_num)
  have h := (L.hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]

/-- The generator commutes with a real-linear map. -/
private theorem pj_gen_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  simp only [gen]
  have h1 := (L.hasFDerivAt.comp_hasDerivAt p.2 (pj_sS hF).hasDerivAt).deriv
  simp only [Function.comp_def] at h1
  have h2 := L.iteratedFDeriv_comp_left (pj_sZ hF) (i := 2) le_rfl
  simp only [Function.comp_def] at h2
  rw [h1, h2]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [map_add, ← Complex.real_smul, ← Complex.real_smul, L.map_smul, map_sum]

/-- The product rule for `F·σ(F)` with `σ` real-linear. -/
private theorem pj_prod_clm {γ : ℝ} (hγ : 0 < γ) (σ : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => F p' * σ (F p')) p j =
      noiseCoef γ F p j * σ (F p) + F p * σ (noiseCoef γ F p j)) ∧
    gen γ (fun p' => F p' * σ (F p')) p =
      gen γ F p * σ (F p) + F p * σ (gen γ F p) +
        ∑ j, noiseCoef γ F p j * σ (noiseCoef γ F p j) := by
  have hσ : ContDiffAt ℝ 2 (fun p' => σ (F p')) p := σ.contDiff.contDiffAt.comp p hF
  have P := gen_prod_rule hγ hF hσ
  refine ⟨fun j => ?_, ?_⟩
  · rw [P.1 j, pj_nz_clm γ σ hF j]
  · rw [P.2, pj_gen_clm γ σ hF]
    simp only [pj_nz_clm γ σ hF]

/-- `remVar γ s` as a complex function of the state is `C²`. -/
private theorem pj_rv_smooth (γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
  (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt

/-- The data of §13 and of the branch at a state agree in `C`, `𝒬` and `𝔪c`; `y` and `c`
scale by `Y`. -/
private theorem pj_units0 {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (branchCl E γ Y ν p').C = (branchData (1 / γ) E γ ν p').C ∧
      (branchCl E γ Y ν p').Qd = (branchData (1 / γ) E γ ν p').Qd ∧
      (∀ a, (branchCl E γ Y ν p').m * (branchCl E γ Y ν p').mass a =
        (branchData (1 / γ) E γ ν p').m * (branchData (1 / γ) E γ ν p').mass a) ∧
      (∀ a, (branchCl E γ Y ν p').y a = (branchData (1 / γ) E γ ν p').y a / Y) ∧
      (∀ a, (branchCl E γ Y ν p').mass a = Y * (branchData (1 / γ) E γ ν p').mass a) := by
  have hY0 : Y ≠ 0 := hY.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hy : ∀ a, (branchCl E γ Y ν p').y a = (branchData (1 / γ) E γ ν p').y a / Y := fun a => by
    simp only [RespData.y, branchCl, clData, branchData, Complex.div_ofReal_im]
  have hs : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY.le
  have hs0 : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.2 hY).ne'
  refine ⟨?_, ?_, fun a => ?_, hy, fun a => ?_⟩
  · ext a b
    simp only [RespData.C, of_apply, hy, Real.sqrt_div' _ hY.le]
    simp only [branchCl, clData, branchData, Matrix.smul_apply, smul_eq_mul, RespData.y]
    push_cast
    have hs' : (Real.sqrt Y : ℂ) ^ 2 = (Y : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, hs]
    have hs0' : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    field_simp
    rw [hs']
    ring
  · ext a b
    simp only [RespData.Qd, of_apply, hy]
    simp only [branchCl, clData, branchData, Matrix.smul_apply, smul_eq_mul, RespData.y]
    rw [div_div_div_cancel_right₀ hY0]
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    push_cast
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [branchCl, clData, branchData, RespData.y]
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [branchCl, clData, branchData, RespData.y]
    field_simp

/-- The noise, drift and coefficient data of (5.12) are unit free. -/
private theorem pj_units {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (branchCl E γ Y ν p').Zdir = (branchData (1 / γ) E γ ν p').Zdir ∧
      (branchCl E γ Y ν p').S = (branchData (1 / γ) E γ ν p').S ∧
      (branchCl E γ Y ν p').u = (branchData (1 / γ) E γ ν p').u ∧
      (branchCl E γ Y ν p').ξ = (branchData (1 / γ) E γ ν p').ξ ∧
      (branchCl E γ Y ν p').Nxi = (branchData (1 / γ) E γ ν p').Nxi ∧
      (branchCl E γ Y ν p').B = (branchData (1 / γ) E γ ν p').B ∧
      (branchCl E γ Y ν p').v = (branchData (1 / γ) E γ ν p').v ∧
      (branchCl E γ Y ν p').Vc = (branchData (1 / γ) E γ ν p').Vc := by
  obtain ⟨hC, hQ, hM, -, -⟩ := pj_units0 (E := E) hγ hY ν p'
  have hZ : (branchCl E γ Y ν p').Zdir = (branchData (1 / γ) E γ ν p').Zdir := by
    funext j a
    simp only [RespData.Zdir, hM]
  have hS : (branchCl E γ Y ν p').S = (branchData (1 / γ) E γ ν p').S := by
    simp only [RespData.S, hQ]
  have hu : (branchCl E γ Y ν p').u = (branchData (1 / γ) E γ ν p').u := by
    funext j
    simp only [RespData.u, hS, hQ, hZ]
  have hξ : (branchCl E γ Y ν p').ξ = (branchData (1 / γ) E γ ν p').ξ := by
    funext j
    simp only [RespData.ξ, hS, hZ]
  have hN : (branchCl E γ Y ν p').Nxi = (branchData (1 / γ) E γ ν p').Nxi := by
    funext j
    simp only [RespData.Nxi, hC, hξ]
  have hB : (branchCl E γ Y ν p').B = (branchData (1 / γ) E γ ν p').B := by
    simp only [RespData.B, hu, hC, hZ]
  have hv : (branchCl E γ Y ν p').v = (branchData (1 / γ) E γ ν p').v := by
    have hg : (branchCl E γ Y ν p').gd = (branchData (1 / γ) E γ ν p').gd := by
      funext a
      simp only [RespData.gd, hC, hB, hM]
    simp only [RespData.v, hS, hg]
  have hV : (branchCl E γ Y ν p').Vc = (branchData (1 / γ) E γ ν p').Vc := by
    simp only [RespData.Vc, hv, hB]
  exact ⟨hZ, hS, hu, hξ, hN, hB, hv, hV⟩

section Smooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The pencil of a state is the hopping part plus a diagonal. -/
private theorem pj_pencil0 (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The entries of the resolvent of a branch are `C²` at a state of `U`. -/
private theorem pj_G_smooth {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (branchData (1 / γ) E γ ν p').G a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * ν p' x with hw
  have hν' : ContDiffAt ℝ 2 ν p := (hν.2.1.contDiffAt (hν.1.mem_nhds hp)).of_le (by norm_num)
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (contDiffAt_pi.1 hν' x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) := by
    have := (hν.2.2 p hp).1
    rw [pj_pencil0] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (branchData (1 / γ) E γ ν p').G a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    rw [Function.comp_apply, Function.comp_apply]
    change (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ a b = _
    rw [pj_pencil0]
    simp [D, w, A, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end Smooth

/-- The matrix `S` of (13.21) is the same for the data of §13 and for the branch data
(`βG∘G` is invariant under (11.1)). -/
private theorem pj_physS_eq (N E γ Y : ℝ) (hY : 0 < Y) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (p : (Site l → ℝ) × ℝ) : physS (branchCl E γ Y ν p) = physS (branchData N E γ ν p) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hQ : analyticQ (branchCl E γ Y ν p).G (branchCl E γ Y ν p).β =
      analyticQ (branchData N E γ ν p).G (branchData N E γ ν p).β := by
    ext a b
    simp only [analyticQ, branchCl, clData, branchData, of_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [physS, physS, hQ]

/-! ### Bounds behind (13.23) -/

/-- Ward at a positive root with `Im ν ≥ Y/2`: `‖G̃‖ ≤ 2/(β̃Y)`. -/
private theorem pj_G_op (Z : Site l → ℝ) {E β Y : ℝ} (hβ : 0 < β) (hY : 0 < Y)
    {ν : Site l → ℂ} (hν : IsPositiveRoot (respHam Z) E β ν) (hy : ∀ x, Y / 2 ≤ (ν x).im) :
    OpNormLe (fieldPencil (respHam Z) E β ν)⁻¹ (2 / (β * Y)) := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hG
  set A := respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hAdef
  have hA : A.IsHermitian :=
    (gen_herm Z).sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  set D : Matrix (Site l) (Site l) ℂ := diagonal (fun z => (β : ℂ) * ν z) with hD
  have hK : fieldPencil (respHam Z) E β ν = A - D := by
    rw [fieldPencil, ← diagonal_smul]
    rfl
  have hKG : (A - D) * G = 1 := by
    rw [← hK, hG]
    exact mul_nonsing_inv _ hν.1
  intro x
  set y := G *ᵥ x with hydef
  have hx : x = (A - D) *ᵥ y := by rw [hydef, mulVec_mulVec, hKG, one_mulVec]
  set Sy := ∑ a, ‖y a‖ ^ 2 with hSy
  set Sx := ∑ a, ‖x a‖ ^ 2 with hSx
  have hSy0 : 0 ≤ Sy := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hAim : (star y ⬝ᵥ (A *ᵥ y)).im = 0 :=
    Complex.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm y y)
  have hDv : star y ⬝ᵥ (D *ᵥ y) = ∑ a, (β : ℂ) * ν a * ((‖y a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hD, mulVec_diagonal, dotProduct, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have hDim : (star y ⬝ᵥ (D *ᵥ y)).im = ∑ a, β * (ν a).im * ‖y a‖ ^ 2 := by
    rw [hDv, Complex.im_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hw : (star y ⬝ᵥ x).im = -∑ a, β * (ν a).im * ‖y a‖ ^ 2 := by
    rw [hx, sub_mulVec, dotProduct_sub, Complex.sub_im, hAim, hDim, zero_sub]
  have hlow : β * (Y / 2) * Sy ≤ ∑ a, β * (ν a).im * ‖y a‖ ^ 2 := by
    rw [hSy, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hy a) hβ.le) (sq_nonneg _)
  have hup : ∑ a, β * (ν a).im * ‖y a‖ ^ 2 ≤ ∑ a, ‖y a‖ * ‖x a‖ := by
    have h1 : -(star y ⬝ᵥ x).im ≤ ‖star y ⬝ᵥ x‖ := by
      have := Complex.abs_im_le_norm (star y ⬝ᵥ x)
      linarith [neg_abs_le (star y ⬝ᵥ x).im]
    have h2 : ‖star y ⬝ᵥ x‖ ≤ ∑ a, ‖y a‖ * ‖x a‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => by
        rw [norm_mul, Pi.star_apply, norm_star])
    linarith
  have hCS : (∑ a, ‖y a‖ * ‖x a‖) ^ 2 ≤ Sy * Sx := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hc : 0 < β * (Y / 2) := by positivity
  have h3 : (β * (Y / 2) * Sy) ^ 2 ≤ Sy * Sx :=
    (pow_le_pow_left₀ (by positivity) (hlow.trans hup) 2).trans hCS
  rcases hSy0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h4 : (β * (Y / 2)) ^ 2 * Sy ≤ Sx := by
      have : (β * (Y / 2)) ^ 2 * Sy * Sy ≤ Sx * Sy := by nlinarith
      exact le_of_mul_le_mul_right this h0
    have e : (2 / (β * Y)) ^ 2 * Sx = Sx / (β * (Y / 2)) ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith

/-- The noise of `Z'_i` with `S` split as `I + (S − I)`, `S − I = QS`:
`β²∑_k‖ΠG̃[Se_k]G̃e_i‖² ≤ M + 2√M√R + R` with `M = (𝒫^♮Z')_i` and `R = 4β²‖G̃‖²C₀²ε` for
`β∑_k|G̃_yk|⁴ ≤ ε`. -/
private theorem pj_noise_sq (P G S : Matrix (Site l) (Site l) ℂ) {β g C₀ ε : ℝ} (hβ : 0 < β)
    (hP : OpNormLe P 1) (hG : OpNormLe G g)
    (hGs : ∀ a b, G b a = G a b) (hS1 : S - 1 = analyticQ G β * S) (hST : OpNormLe Sᵀ C₀)
    (i : Site l) (hcol : ∑ y, ‖G y i‖ ^ 2 ≤ 4 / β) (h4 : ∀ y, β * ∑ k, ‖G y k‖ ^ 4 ≤ ε) :
    β ^ 2 * ∑ k, ∑ x, ‖(P * (G * diagonal (fun a => S a k) * G)) x i‖ ^ 2 ≤
      (∑ k, β * ‖G i k‖ ^ 2 * (β * ∑ x, ‖(P * G) x k‖ ^ 2)) +
        2 * Real.sqrt (∑ k, β * ‖G i k‖ ^ 2 * (β * ∑ x, ‖(P * G) x k‖ ^ 2)) *
          Real.sqrt (4 * β ^ 2 * g ^ 2 * C₀ ^ 2 * ε) + 4 * β ^ 2 * g ^ 2 * C₀ ^ 2 * ε := by
  set w : Site l → Site l → ℂ := fun k y => (S - 1) y k * G y i with hw
  set U : Site l → Site l → ℂ := fun k x => (P * G) x k * G k i with hU
  set W : Site l → Site l → ℂ := fun k x => ((P * G) *ᵥ w k) x with hW
  have e1 : ∀ k x, (P * (G * diagonal (fun a => S a k) * G)) x i = U k x + W k x := fun k x => by
    have hS : ∀ y, S y k = (1 : Matrix (Site l) (Site l) ℂ) y k + (S - 1) y k := fun y => by
      rw [Matrix.sub_apply]; ring
    have hm : P * (G * diagonal (fun a => S a k) * G) =
        (P * G) * (diagonal (fun a => S a k) * G) := by
      simp only [Matrix.mul_assoc]
    rw [hm, Matrix.mul_apply]
    simp only [diagonal_mul, hU, hW, hw, mulVec, dotProduct]
    have e2 : ∑ y, (P * G) x y * (S y k * G y i) =
        (∑ y, (P * G) x y * ((1 : Matrix (Site l) (Site l) ℂ) y k * G y i)) +
          ∑ y, (P * G) x y * ((S - 1) y k * G y i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by rw [hS y]; ring
    rw [e2]
    congr 1
    rw [Finset.sum_eq_single k (fun y _ hy => by rw [one_apply_ne hy]; ring)
      (fun h => absurd (Finset.mem_univ k) h), one_apply_eq, one_mul]
  set A : Site l → ℝ := fun k => ∑ x, ‖U k x‖ ^ 2 with hA
  set B : Site l → ℝ := fun k => ∑ x, ‖W k x‖ ^ 2 with hB
  have hA0 : ∀ k, 0 ≤ A k := fun k => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hB0 : ∀ k, 0 ≤ B k := fun k => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hpt : ∀ k, ∑ x, ‖U k x + W k x‖ ^ 2 ≤ A k + 2 * (Real.sqrt (A k) * Real.sqrt (B k)) + B k :=
    fun k => by
      have h1 : ∀ x, ‖U k x + W k x‖ ^ 2 ≤ ‖U k x‖ ^ 2 + 2 * (‖U k x‖ * ‖W k x‖) + ‖W k x‖ ^ 2 :=
        fun x => by
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (U k x) (W k x)) 2
          nlinarith
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖U k x‖) (fun x => ‖W k x‖)
      calc ∑ x, ‖U k x + W k x‖ ^ 2 ≤
            ∑ x, (‖U k x‖ ^ 2 + 2 * (‖U k x‖ * ‖W k x‖) + ‖W k x‖ ^ 2) :=
            Finset.sum_le_sum fun x _ => h1 x
        _ = A k + 2 * (∑ x, ‖U k x‖ * ‖W k x‖) + B k := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ A k + 2 * (Real.sqrt (A k) * Real.sqrt (B k)) + B k := by linarith
  have hMn : β ^ 2 * ∑ k, A k = ∑ k, β * ‖G i k‖ ^ 2 * (β * ∑ x, ‖(P * G) x k‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hA, hU, norm_mul, mul_pow, ← Finset.sum_mul, hGs k i]
    ring
  have hPG : OpNormLe (P * G) (1 * g) := pj_op_mul hP hG
  have hQ : ∀ y, ∑ k, ‖(S - 1) y k‖ ^ 2 ≤ C₀ ^ 2 * (β * ε) := fun y => by
    rw [hS1]
    refine (pj_row_mul _ S hST y).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have e : ∀ k, ‖analyticQ G β y k‖ ^ 2 = β * (β * ‖G y k‖ ^ 4) := fun k => by
      rw [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      ring
    simp only [e, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h4 y) hβ.le
  have hε : 0 ≤ ε := (mul_nonneg hβ.le (Finset.sum_nonneg fun k _ => by positivity)).trans (h4 i)
  have hBsum : β ^ 2 * ∑ k, B k ≤ 4 * β ^ 2 * g ^ 2 * C₀ ^ 2 * ε := by
    have hBk : ∀ k, B k ≤ g ^ 2 * ∑ y, ‖w k y‖ ^ 2 := fun k => by
      have := hPG (w k)
      rw [one_mul] at this
      exact this
    have hw2 : ∑ k, ∑ y, ‖w k y‖ ^ 2 ≤ 4 * C₀ ^ 2 * ε := by
      calc ∑ k, ∑ y, ‖w k y‖ ^ 2 = ∑ y, ‖G y i‖ ^ 2 * ∑ k, ‖(S - 1) y k‖ ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by simp only [hw, norm_mul, mul_pow]; ring
        _ ≤ ∑ y, ‖G y i‖ ^ 2 * (C₀ ^ 2 * (β * ε)) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hQ y) (sq_nonneg _)
        _ = (∑ y, ‖G y i‖ ^ 2) * (C₀ ^ 2 * (β * ε)) := by rw [Finset.sum_mul]
        _ ≤ 4 / β * (C₀ ^ 2 * (β * ε)) := mul_le_mul_of_nonneg_right hcol (by positivity)
        _ = 4 * C₀ ^ 2 * ε := by field_simp
    calc β ^ 2 * ∑ k, B k ≤ β ^ 2 * ∑ k, g ^ 2 * ∑ y, ‖w k y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hBk k) (sq_nonneg _)
      _ = β ^ 2 * g ^ 2 * ∑ k, ∑ y, ‖w k y‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
      _ ≤ β ^ 2 * g ^ 2 * (4 * C₀ ^ 2 * ε) := mul_le_mul_of_nonneg_left hw2 (by positivity)
      _ = 4 * β ^ 2 * g ^ 2 * C₀ ^ 2 * ε := by ring
  have hcross : β ^ 2 * ∑ k, Real.sqrt (A k) * Real.sqrt (B k) ≤
      Real.sqrt (β ^ 2 * ∑ k, A k) * Real.sqrt (β ^ 2 * ∑ k, B k) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => Real.sqrt (A k))
      (fun k => Real.sqrt (B k))
    simp only [Real.sq_sqrt (hA0 _), Real.sq_sqrt (hB0 _)] at h
    rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
    calc β ^ 2 * ∑ k, Real.sqrt (A k) * Real.sqrt (B k) ≤
          β ^ 2 * (Real.sqrt (∑ k, A k) * Real.sqrt (∑ k, B k)) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
  have hsum : β ^ 2 * ∑ k, ∑ x, ‖(P * (G * diagonal (fun a => S a k) * G)) x i‖ ^ 2 ≤
      β ^ 2 * (∑ k, A k) + 2 * (β ^ 2 * ∑ k, Real.sqrt (A k) * Real.sqrt (B k)) +
        β ^ 2 * ∑ k, B k := by
    simp only [e1]
    calc β ^ 2 * ∑ k, ∑ x, ‖U k x + W k x‖ ^ 2 ≤
          β ^ 2 * ∑ k, (A k + 2 * (Real.sqrt (A k) * Real.sqrt (B k)) + B k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hpt k) (sq_nonneg _)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  rw [hMn] at hsum hcross
  have hs2 : Real.sqrt (β ^ 2 * ∑ k, B k) ≤ Real.sqrt (4 * β ^ 2 * g ^ 2 * C₀ ^ 2 * ε) :=
    Real.sqrt_le_sqrt hBsum
  have hs1 := Real.sqrt_nonneg (∑ k, β * ‖G i k‖ ^ 2 * (β * ∑ x, ‖(P * G) x k‖ ^ 2))
  nlinarith [mul_le_mul_of_nonneg_left hs2 hs1]

/-- The drift part of `Z'_i`: `β∑_x 2Re(c(ΠG̃𝒵G̃)_xi conj(ΠG̃)_xi) ≤ 4c‖G̃‖‖𝒵‖√Z'_i`. -/
private theorem pj_drift (P G Zm : Matrix (Site l) (Site l) ℂ) {β g zt c : ℝ} (hβ : 0 < β)
    (hg : 0 ≤ g) (hzt : 0 ≤ zt) (hc : 0 ≤ c) (hP : OpNormLe P 1) (hG : OpNormLe G g)
    (hZ : OpNormLe Zm zt) (i : Site l) (hcol : ∑ y, ‖G y i‖ ^ 2 ≤ 4 / β) :
    β * ∑ x, ((c : ℂ) * (P * (G * Zm * G)) x i * starRingEnd ℂ ((P * G) x i) +
      (P * G) x i * starRingEnd ℂ ((c : ℂ) * (P * (G * Zm * G)) x i)).re ≤
      4 * c * g * zt * Real.sqrt (β * ∑ x, ‖(P * G) x i‖ ^ 2) := by
  have hpt : ∀ x, ((c : ℂ) * (P * (G * Zm * G)) x i * starRingEnd ℂ ((P * G) x i) +
      (P * G) x i * starRingEnd ℂ ((c : ℂ) * (P * (G * Zm * G)) x i)).re ≤
      2 * c * (‖(P * (G * Zm * G)) x i‖ * ‖(P * G) x i‖) := fun x => by
    set u := (c : ℂ) * (P * (G * Zm * G)) x i
    set v := (P * G) x i
    have e : (u * starRingEnd ℂ v + v * starRingEnd ℂ u).re = 2 * (u * starRingEnd ℂ v).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [e]
    have h1 := Complex.re_le_norm (u * starRingEnd ℂ v)
    rw [norm_mul, Complex.norm_conj] at h1
    have h2 : ‖u‖ = c * ‖(P * (G * Zm * G)) x i‖ := by
      simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    rw [h2] at h1
    linarith
  have hcolM : ∑ x, ‖(P * (G * Zm * G)) x i‖ ^ 2 ≤ (g * zt) ^ 2 * (4 / β) := by
    have hM : OpNormLe (P * G * Zm) (1 * g * zt) := pj_op_mul (pj_op_mul hP hG) hZ
    have e : ∀ x, (P * (G * Zm * G)) x i = ((P * G * Zm) *ᵥ fun y => G y i) x := fun x => by
      have : P * (G * Zm * G) = P * G * Zm * G := by simp only [Matrix.mul_assoc]
      rw [this]
      simp only [Matrix.mul_apply (M := P * G * Zm), mulVec, dotProduct]
    simp only [e]
    refine (hM _).trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left hcol (sq_nonneg _)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖(P * (G * Zm * G)) x i‖)
    (fun x => ‖(P * G) x i‖)
  have hs1 : Real.sqrt (∑ x, ‖(P * (G * Zm * G)) x i‖ ^ 2) ≤ g * zt * (2 / Real.sqrt β) := by
    calc Real.sqrt (∑ x, ‖(P * (G * Zm * G)) x i‖ ^ 2) ≤ Real.sqrt ((g * zt) ^ 2 * (4 / β)) :=
          Real.sqrt_le_sqrt hcolM
      _ = g * zt * (2 / Real.sqrt β) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div' _ hβ.le,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsβ0 : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hT : 0 ≤ Real.sqrt (∑ x, ‖(P * G) x i‖ ^ 2) := Real.sqrt_nonneg _
  calc β * ∑ x, ((c : ℂ) * (P * (G * Zm * G)) x i * starRingEnd ℂ ((P * G) x i) +
        (P * G) x i * starRingEnd ℂ ((c : ℂ) * (P * (G * Zm * G)) x i)).re
      ≤ β * ∑ x, 2 * c * (‖(P * (G * Zm * G)) x i‖ * ‖(P * G) x i‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) hβ.le
    _ = β * (2 * c) * ∑ x, ‖(P * (G * Zm * G)) x i‖ * ‖(P * G) x i‖ := by
        rw [← Finset.mul_sum]; ring
    _ ≤ β * (2 * c) * (Real.sqrt (∑ x, ‖(P * (G * Zm * G)) x i‖ ^ 2) *
          Real.sqrt (∑ x, ‖(P * G) x i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ β * (2 * c) * (g * zt * (2 / Real.sqrt β) * Real.sqrt (∑ x, ‖(P * G) x i‖ ^ 2)) := by
        gcongr
    _ = 4 * c * g * zt * Real.sqrt (β * ∑ x, ‖(P * G) x i‖ ^ 2) := by
        rw [Real.sqrt_mul hβ.le]
        field_simp
        rw [Real.sq_sqrt hβ.le]
        ring

/-- `‖𝖠‖_{2→4} ≤ A` in `μ` gives `∑|G̃f|⁴ ≤ A⁴η⁻³(∑|f|²)²` in counting norms. -/
private theorem pj_mu24 {G : Matrix (Site l) (Site l) ℂ} {η A : ℝ} (hη : 0 < η)
    (hMu : MuBounded l η 2 4 A G) (f : Site l → ℂ) :
    ∑ y, ‖(G *ᵥ f) y‖ ^ 4 ≤ A ^ 4 / η ^ 3 * (∑ y, ‖f y‖ ^ 2) ^ 2 := by
  have h := hMu f
  have h4 := pow_le_pow_left₀ (pj_mu_nonneg hη.le 4 _) h 4
  rw [mul_pow, pj_mu4 hη.le] at h4
  have h2 : muNorm l η 2 f ^ 4 = (η * ∑ y, ‖f y‖ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pj_mu2 hη.le]
  rw [h2] at h4
  have e : ∀ x, ‖muApply l η G f x‖ ^ 4 = η ^ 4 * ‖(G *ᵥ f) x‖ ^ 4 := fun x => by
    simp only [muApply, mulVec, dotProduct, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le,
      mul_pow]
  simp only [e, ← Finset.mul_sum] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hη 2]

/-- The bracket of `Z'_i`: with `g = ΠG̃e_i`, `Π` a Hermitian projection, `G̃` symmetric and
`‖Sᵀ‖ ≤ C₀`, `∑_k|∑_x (ΠG̃[Se_k]G̃)_xi ḡ_x|² ≤ C₀²√(∑|G̃ḡ|⁴)√(∑_y|G̃_yi|⁴)`. -/
private theorem pj_bracket (P G S : Matrix (Site l) (Site l) ℂ) {C₀ : ℝ} (hPH : Pᴴ = P)
    (hPP : P * P = P) (hGs : ∀ a b, G b a = G a b) (hST : OpNormLe Sᵀ C₀) (i : Site l) :
    ∑ k, ‖∑ x, (P * (G * diagonal (fun a => S a k) * G)) x i * starRingEnd ℂ ((P * G) x i)‖ ^ 2 ≤
      C₀ ^ 2 * (Real.sqrt (∑ y, ‖(G *ᵥ fun m => starRingEnd ℂ ((P * G) m i)) y‖ ^ 4) *
        Real.sqrt (∑ y, ‖G y i‖ ^ 4)) := by
  set g : Site l → ℂ := fun x => (P * G) x i with hg
  set r : Site l → ℂ := G *ᵥ fun m => starRingEnd ℂ (g m) with hr
  have hPg : ∀ m, ∑ x, P x m * starRingEnd ℂ (g x) = starRingEnd ℂ (g m) := fun m => by
    have h1 : (P * (P * G)) m i = g m := by rw [← Matrix.mul_assoc, hPP]
    have h2 : ∀ x, P x m = starRingEnd ℂ (P m x) := fun x => by
      have := congrFun (congrFun hPH m) x
      rw [conjTranspose_apply] at this
      rw [← this, Complex.star_def, Complex.conj_conj]
    rw [← h1, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [h2, map_mul]
  have hrow : ∀ y, ∑ x, starRingEnd ℂ (g x) * (P * G) x y = r y := fun y => by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hr, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hPg m, Finset.mul_sum, hGs m y]
    exact Finset.sum_congr rfl fun x _ => by ring
  set q : Site l → ℂ := fun y => r y * G y i with hq
  have e : ∀ k, ∑ x, (P * (G * diagonal (fun a => S a k) * G)) x i * starRingEnd ℂ (g x) =
      (Sᵀ *ᵥ q) k := fun k => by
    have hm : P * (G * diagonal (fun a => S a k) * G) =
        (P * G) * (diagonal (fun a => S a k) * G) := by simp only [Matrix.mul_assoc]
    have e2 : ∀ x, (P * (G * diagonal (fun a => S a k) * G)) x i =
        ∑ y, (P * G) x y * (S y k * G y i) := fun x => by
      rw [hm, Matrix.mul_apply (M := P * G) (N := diagonal (fun a => S a k) * G)]
      simp only [diagonal_mul]
    simp only [e2, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mulVec, dotProduct, transpose_apply, hq]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hrow y, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e' : ∑ k, ‖∑ x, (P * (G * diagonal (fun a => S a k) * G)) x i *
      starRingEnd ℂ ((P * G) x i)‖ ^ 2 = ∑ k, ‖(Sᵀ *ᵥ q) k‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [← e k]
  rw [e']
  refine (hST q).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun y => ‖r y‖ ^ 2) (fun y => ‖G y i‖ ^ 2)
  simp only [← pow_mul] at this
  calc ∑ y, ‖q y‖ ^ 2 = ∑ y, ‖r y‖ ^ 2 * ‖G y i‖ ^ 2 := by
        simp only [hq, norm_mul, mul_pow]
    _ ≤ _ := this

/-! ### The generator of `Z'_i` -/

/-- The generator of a complex multiple. -/
private theorem pj_gen_cmul (γ : ℝ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : gen γ (fun p' => c * F p') p = c * gen γ F p := by
  have h := pj_gen_clm γ (c • ContinuousLinearMap.id ℝ ℂ) hF
  simpa [smul_eq_mul] using h

/-- The noise of a complex multiple. -/
private theorem pj_nz_cmul (γ : ℝ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j := by
  have h := pj_nz_clm γ (c • ContinuousLinearMap.id ℝ ℂ) hF j
  simpa [smul_eq_mul] using h

/-- `β̃ = γe^{−s}` has no noise and generator `−β̃`. -/
private theorem pj_rv_gen (γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p j = 0) ∧
      gen γ (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p =
        -((remVar γ p.2 : ℝ) : ℂ) := by
  refine ⟨fun j => by simp [noiseCoef], ?_⟩
  have hr : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
    have := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
    convert this using 1
    · simp only [remVar, Function.comp_def]
    · simp only [remVar]
      ring
  simp only [gen, hr.ofReal_comp.deriv, iteratedFDeriv_const_of_ne two_ne_zero]
  simp

/-- The noise and the generator of `Z'_i = β̃∑_x|(ΠG̃)_xi|²` along a branch, from (13.21):
with `g = ΠG̃e_i`, `n_k(ΠG̃e_i) = −√β̃ ΠG̃[Se_k]G̃e_i` and
`𝓛(ΠG̃e_i) = a_sγY ΠG̃𝒵G̃e_i`. -/
private theorem pj_gen_Zp {E γ : ℝ} (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det) (P : Matrix (Site l) (Site l) ℂ)
    (i : Site l) {Y : ℝ} (hY : 0 < Y) :
    let d := branchData (1 / γ) E γ ν p
    let g : Site l → ℂ := fun x => (P * d.G) x i
    let F : (Site l → ℝ) × ℝ → ℂ := fun p' => ((remVar γ p'.2 : ℝ) : ℂ) *
      ∑ x, (∑ j, P x j * (branchData (1 / γ) E γ ν p').G j i) *
        starRingEnd ℂ (∑ j, P x j * (branchData (1 / γ) E γ ν p').G j i)
    let n : Site l → Site l → ℂ := fun k x =>
      -((Real.sqrt d.β : ℝ) : ℂ) * (P * (d.G * diagonal (fun a => physS d a k) * d.G)) x i
    let r : Site l → ℂ := fun x =>
      ((Real.exp (-p.2) * (γ * Y) : ℝ) : ℂ) * (P * (d.G * physZ d Y * d.G)) x i
    (∀ k, noiseCoef γ F p k =
        (d.β : ℂ) * ∑ x, (n k x * starRingEnd ℂ (g x) + g x * starRingEnd ℂ (n k x))) ∧
      gen γ F p = -(d.β : ℂ) * (∑ x, g x * starRingEnd ℂ (g x)) +
        (d.β : ℂ) * ∑ x, (r x * starRingEnd ℂ (g x) + g x * starRingEnd ℂ (r x) +
          ∑ k, n k x * starRingEnd ℂ (n k x)) := by
  intro d g F n r
  obtain ⟨hN, -, hM⟩ := cl_physical hγ hν hp hinv
  have hGsm : ∀ a b, ContDiffAt ℝ 2 (fun p' => (branchData (1 / γ) E γ ν p').G a b) p :=
    pj_G_smooth hν hp
  set gf : Site l → (Site l → ℝ) × ℝ → ℂ := fun x p' =>
    ∑ j, P x j * (branchData (1 / γ) E γ ν p').G j i with hgf
  have hg : ∀ x, ContDiffAt ℝ 2 (gf x) p := fun x =>
    ContDiffAt.sum fun j _ => contDiffAt_const.mul (hGsm j i)
  have hgen1 : ∀ j, gen γ (fun p' => (branchData (1 / γ) E γ ν p').G j i) p =
      (((Real.exp (-p.2) * (γ * Y) : ℝ) : ℂ) • (d.G * physZ d Y * d.G)) j i := fun j => by
    rw [← hM Y hY]
    rfl
  have hnz1 : ∀ k j, noiseCoef γ (fun p' => (branchData (1 / γ) E γ ν p').G j i) p k =
      (-(((Real.sqrt d.β : ℝ) : ℂ) • (d.G * diagonal (fun a => physS d a k) * d.G))) j i :=
    fun k j => by
      rw [← hN k]
      rfl
  have hgen : ∀ x, gen γ (gf x) p = r x := fun x => by
    simp only [hgf]
    rw [pj_gen_sum γ _ (fun j => contDiffAt_const.mul (hGsm j i))]
    simp only [fun j => pj_gen_cmul γ (P x j) (hGsm j i), hgen1, r, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have hnz : ∀ x k, noiseCoef γ (gf x) p k = n k x := fun x k => by
    simp only [hgf]
    rw [pj_nz_sum γ _ (fun j => contDiffAt_const.mul (hGsm j i))]
    simp only [fun j => pj_nz_cmul γ (P x j) (hGsm j i), hnz1, n, Matrix.mul_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hgx : ∀ x, gf x p = g x := fun x => by
    simp only [hgf, g, Matrix.mul_apply]
    rfl
  set σ : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hσ
  have hσa : ∀ w, σ w = starRingEnd ℂ w := fun w => rfl
  have hprod := fun x => pj_prod_clm hγ σ (hg x)
  have hT : ∀ x, ContDiffAt ℝ 2 (fun p' => gf x p' * σ (gf x p')) p := fun x =>
    (hg x).mul (σ.contDiff.contDiffAt.comp p (hg x))
  have hS : ContDiffAt ℝ 2 (fun p' => ∑ x, gf x p' * σ (gf x p')) p :=
    ContDiffAt.sum fun x _ => hT x
  have hB := pj_rv_smooth γ p
  have P2 := gen_prod_rule hγ hB hS
  have hFeq : F = fun p' => ((remVar γ p'.2 : ℝ) : ℂ) * ∑ x, gf x p' * σ (gf x p') := rfl
  obtain ⟨hBn, hBg⟩ := pj_rv_gen γ p
  have hβ : d.β = remVar γ p.2 := rfl
  refine ⟨fun k => ?_, ?_⟩
  · rw [hFeq, P2.1 k, hBn k, zero_mul, zero_add, pj_nz_sum γ _ hT k, hβ]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(hprod x).1 k, hnz x k, hgx x, hσa, hσa]
  · rw [hFeq, P2.2, hBg, pj_gen_sum γ _ hT]
    have hx : ∀ x, gen γ (fun p' => gf x p' * starRingEnd ℂ (gf x p')) p =
        r x * starRingEnd ℂ (g x) + g x * starRingEnd ℂ (r x) +
          ∑ k, n k x * starRingEnd ℂ (n k x) := fun x => by
      have h := (hprod x).2
      simp only [hσa] at h
      rw [h, hgen x, hgx x]
      simp only [hnz x]
    simp only [hBn, zero_mul, Finset.sum_const_zero, add_zero, hβ, hgx, hσa]
    simp only [hx]

/-- `Z'_i = β̃∑_x|(ΠG̃)_xi|²` for `β̃ ≥ 0`. -/
private theorem pj_projMass_eq (L : ℕ) [NeZero L] (z : ℂ) (Y : ℝ) {βt : ℝ} (hβ : 0 ≤ βt)
    (Gt : Matrix (Site L) (Site L) ℂ) (i : Site L) :
    projMass L z Y βt Gt i = βt * ∑ x, ‖(highProj L z Y * Gt) x i‖ ^ 2 := by
  unfold projMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (highProj L z Y *ᵥ fun j => ((Real.sqrt βt : ℝ) : ℂ) * Gt j i) x =
      ((Real.sqrt βt : ℝ) : ℂ) * (highProj L z Y * Gt) x i := by
    simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hβ]

/-- The arithmetic of (13.23). -/
private theorem pj_proj_arith {Zp Mn Zb dr R zt CZ C₀ Csf as Y sv : ℝ} (hY : 0 < Y) (has : 0 ≤ as)
    (hCZ : 0 ≤ CZ) (hC₀ : 0 ≤ C₀) (hCsf : 0 ≤ Csf) (hsv : 0 ≤ sv)
    (hMn : Mn ≤ 4 * Zb) (hdr : dr ≤ 8 * zt * Real.sqrt Zb)
    (hzt : zt = 2 * (CZ * Real.sqrt as / Y + 2 * sv)) (hR : R = 64 * C₀ ^ 2 * Csf * as / Y ^ 2) :
    -Zp + dr + (Mn + 2 * Real.sqrt Mn * Real.sqrt R + R) ≤ -Zp + Mn +
      (32 + 16 * CZ + 32 * C₀ * Real.sqrt Csf + 64 * C₀ ^ 2 * Csf) * Real.sqrt Zb *
        (sv + Real.sqrt as / Y) +
      (32 + 16 * CZ + 32 * C₀ * Real.sqrt Csf + 64 * C₀ ^ 2 * Csf) * as / Y ^ 2 := by
  have hsum : -Zp + dr + (Mn + 2 * Real.sqrt Mn * Real.sqrt R + R) = -Zp + Mn + dr +
      (2 * Real.sqrt Mn * Real.sqrt R + R) := by ring
  rw [hsum]
  have hsR : Real.sqrt R = 8 * C₀ * Real.sqrt Csf * Real.sqrt as / Y := by
    rw [hR, show 64 * C₀ ^ 2 * Csf * as / Y ^ 2 = (8 * C₀ / Y) ^ 2 * (Csf * as) by
      field_simp; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul hCsf]
    ring
  have hsMn : Real.sqrt Mn ≤ 2 * Real.sqrt Zb := by
    calc Real.sqrt Mn ≤ Real.sqrt (4 * Zb) := Real.sqrt_le_sqrt hMn
      _ = 2 * Real.sqrt Zb := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hsZ := Real.sqrt_nonneg Zb
  have hsa := Real.sqrt_nonneg as
  have hsC := Real.sqrt_nonneg Csf
  have hcross : 2 * Real.sqrt Mn * Real.sqrt R ≤
      32 * C₀ * Real.sqrt Csf * Real.sqrt Zb * (Real.sqrt as / Y) := by
    rw [hsR]
    have h0 : 0 ≤ 8 * C₀ * Real.sqrt Csf * Real.sqrt as / Y := by positivity
    calc 2 * Real.sqrt Mn * (8 * C₀ * Real.sqrt Csf * Real.sqrt as / Y) ≤
          2 * (2 * Real.sqrt Zb) * (8 * C₀ * Real.sqrt Csf * Real.sqrt as / Y) := by gcongr
      _ = _ := by ring
  have hdr' : dr ≤ (32 + 16 * CZ) * Real.sqrt Zb * (sv + Real.sqrt as / Y) := by
    rw [hzt] at hdr
    have : 8 * (2 * (CZ * Real.sqrt as / Y + 2 * sv)) * Real.sqrt Zb ≤
        (32 + 16 * CZ) * Real.sqrt Zb * (sv + Real.sqrt as / Y) := by
      have e : (32 + 16 * CZ) * Real.sqrt Zb * (sv + Real.sqrt as / Y) -
          8 * (2 * (CZ * Real.sqrt as / Y + 2 * sv)) * Real.sqrt Zb =
          Real.sqrt Zb * (32 * (Real.sqrt as / Y) + 16 * CZ * sv) := by ring
      have : 0 ≤ Real.sqrt Zb * (32 * (Real.sqrt as / Y) + 16 * CZ * sv) := by positivity
      linarith
    linarith
  have hRb : R ≤ (32 + 16 * CZ + 32 * C₀ * Real.sqrt Csf + 64 * C₀ ^ 2 * Csf) * as / Y ^ 2 := by
    rw [hR]
    have : 0 ≤ (32 + 16 * CZ + 32 * C₀ * Real.sqrt Csf) * as / Y ^ 2 := by positivity
    have e : (32 + 16 * CZ + 32 * C₀ * Real.sqrt Csf + 64 * C₀ ^ 2 * Csf) * as / Y ^ 2 =
        (32 + 16 * CZ + 32 * C₀ * Real.sqrt Csf) * as / Y ^ 2 + 64 * C₀ ^ 2 * Csf * as / Y ^ 2 := by
      ring
    linarith
  have hK : (32 + 16 * CZ) * Real.sqrt Zb * (sv + Real.sqrt as / Y) +
      32 * C₀ * Real.sqrt Csf * Real.sqrt Zb * (Real.sqrt as / Y) ≤
      (32 + 16 * CZ + 32 * C₀ * Real.sqrt Csf + 64 * C₀ ^ 2 * Csf) * Real.sqrt Zb *
        (sv + Real.sqrt as / Y) := by
    have e : (32 + 16 * CZ + 32 * C₀ * Real.sqrt Csf + 64 * C₀ ^ 2 * Csf) * Real.sqrt Zb *
        (sv + Real.sqrt as / Y) - ((32 + 16 * CZ) * Real.sqrt Zb * (sv + Real.sqrt as / Y) +
        32 * C₀ * Real.sqrt Csf * Real.sqrt Zb * (Real.sqrt as / Y)) =
        32 * C₀ * Real.sqrt Csf * Real.sqrt Zb * sv +
          64 * C₀ ^ 2 * Csf * Real.sqrt Zb * (sv + Real.sqrt as / Y) := by ring
    have : 0 ≤ 32 * C₀ * Real.sqrt Csf * Real.sqrt Zb * sv +
        64 * C₀ ^ 2 * Csf * Real.sqrt Zb * (sv + Real.sqrt as / Y) := by positivity
    linarith
  linarith

/-- A diagonal matrix with entries of modulus at most `t` has norm at most `t`. -/
private theorem pj_op_diag_le (w : Site l → ℂ) {t : ℝ} (hw : ∀ a, ‖w a‖ ≤ t) :
    OpNormLe (diagonal w) t := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw a) 2) (sq_nonneg _)

/-- The real part of the generator of `Z'_i` in the form of `pj_gen_Zp`. -/
private theorem pj_gen_re (β : ℝ) (g r : Site l → ℂ) (n : Site l → Site l → ℂ) :
    (-(β : ℂ) * (∑ x, g x * starRingEnd ℂ (g x)) + (β : ℂ) * ∑ x, (r x * starRingEnd ℂ (g x) +
      g x * starRingEnd ℂ (r x) + ∑ k, n k x * starRingEnd ℂ (n k x))).re =
      -(β * ∑ x, ‖g x‖ ^ 2) +
        β * (∑ x, (r x * starRingEnd ℂ (g x) + g x * starRingEnd ℂ (r x)).re) +
        β * ∑ k, ∑ x, ‖n k x‖ ^ 2 := by
  have e : ∀ w : ℂ, w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [Complex.mul_conj']
    push_cast
    rfl
  simp only [e, Complex.add_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.re_sum,
    Complex.ofReal_re]
  rw [Finset.sum_comm (f := fun k x => ‖n k x‖ ^ 2), Finset.sum_add_distrib, mul_add]
  ring

/-- The bracket of `Z'_i` from (13.21) in matrix form: with `g = ΠG̃e_i` and
`n_k = −√β̃ ΠG̃[Se_k]G̃e_i`, `∑_k|β̃∑_x(n_kḡ + g n̄_k)|² ≤ 4β̃³C₀²(A²∑|g|²/η^{3/2})√(ε/β̃)`. -/
private theorem pj_noise_bracket (P G S : Matrix (Site l) (Site l) ℂ) {β η A C₀ ε : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hPH : Pᴴ = P) (hPP : P * P = P) (hGs : ∀ a b, G b a = G a b)
    (hST : OpNormLe Sᵀ C₀) (hMu : MuBounded l η 2 4 A G) (i : Site l)
    (h4 : β * ∑ y, ‖G y i‖ ^ 4 ≤ ε) :
    ∑ k, ‖(β : ℂ) * ∑ x, (-((Real.sqrt β : ℝ) : ℂ) *
        (P * (G * diagonal (fun a => S a k) * G)) x i * starRingEnd ℂ ((P * G) x i) +
        (P * G) x i * starRingEnd ℂ (-((Real.sqrt β : ℝ) : ℂ) *
          (P * (G * diagonal (fun a => S a k) * G)) x i))‖ ^ 2 ≤
      4 * β ^ 3 * C₀ ^ 2 * (A ^ 2 * (∑ x, ‖(P * G) x i‖ ^ 2) / (η * Real.sqrt η)) *
        Real.sqrt (ε / β) := by
  set V : Site l → ℂ := fun k => ∑ x, (P * (G * diagonal (fun a => S a k) * G)) x i *
    starRingEnd ℂ ((P * G) x i) with hV
  have hk : ∀ k, ‖(β : ℂ) * ∑ x, (-((Real.sqrt β : ℝ) : ℂ) *
      (P * (G * diagonal (fun a => S a k) * G)) x i * starRingEnd ℂ ((P * G) x i) +
      (P * G) x i * starRingEnd ℂ (-((Real.sqrt β : ℝ) : ℂ) *
        (P * (G * diagonal (fun a => S a k) * G)) x i))‖ ^ 2 ≤
      4 * β ^ 3 * ‖V k‖ ^ 2 := fun k => by
    have e : ∑ x, (-((Real.sqrt β : ℝ) : ℂ) * (P * (G * diagonal (fun a => S a k) * G)) x i *
        starRingEnd ℂ ((P * G) x i) + (P * G) x i *
        starRingEnd ℂ (-((Real.sqrt β : ℝ) : ℂ) * (P * (G * diagonal (fun a => S a k) * G)) x i)) =
        -((Real.sqrt β : ℝ) : ℂ) * (V k + starRingEnd ℂ (V k)) := by
      simp only [hV, map_sum, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj,
        Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by ring
      · exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : ‖V k + starRingEnd ℂ (V k)‖ ≤ 2 * ‖V k‖ := by
      calc ‖V k + starRingEnd ℂ (V k)‖ ≤ ‖V k‖ + ‖starRingEnd ℂ (V k)‖ := norm_add_le _ _
        _ = 2 * ‖V k‖ := by rw [Complex.norm_conj]; ring
    have h0 : 0 ≤ β * Real.sqrt β := by positivity
    calc (β * (Real.sqrt β * ‖V k + starRingEnd ℂ (V k)‖)) ^ 2 =
          (β * Real.sqrt β) ^ 2 * ‖V k + starRingEnd ℂ (V k)‖ ^ 2 := by ring
      _ ≤ (β * Real.sqrt β) ^ 2 * (2 * ‖V k‖) ^ 2 := by gcongr
      _ = 4 * β ^ 3 * ‖V k‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hβ.le]
          ring
  have hB := pj_bracket P G S hPH hPP hGs hST i
  set X := ∑ x, ‖(P * G) x i‖ ^ 2 with hX
  have hr := pj_mu24 hη hMu (fun m => starRingEnd ℂ ((P * G) m i))
  simp only [Complex.norm_conj] at hr
  rw [← hX] at hr
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hsη : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hr' : Real.sqrt (∑ y, ‖(G *ᵥ fun m => starRingEnd ℂ ((P * G) m i)) y‖ ^ 4) ≤
      A ^ 2 * X / (η * Real.sqrt η) := by
    have e : A ^ 4 / η ^ 3 * X ^ 2 = (A ^ 2 * X / (η * Real.sqrt η)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hη.le]
      ring
    rw [e] at hr
    calc _ ≤ Real.sqrt ((A ^ 2 * X / (η * Real.sqrt η)) ^ 2) := Real.sqrt_le_sqrt hr
      _ = _ := Real.sqrt_sq (by positivity)
  have hG4 : Real.sqrt (∑ y, ‖G y i‖ ^ 4) ≤ Real.sqrt (ε / β) := by
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hβ, mul_comm]
    exact h4
  have hC : 0 ≤ C₀ ^ 2 := sq_nonneg _
  calc _ ≤ ∑ k, 4 * β ^ 3 * ‖V k‖ ^ 2 := Finset.sum_le_sum fun k _ => hk k
    _ = 4 * β ^ 3 * ∑ k, ‖V k‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4 * β ^ 3 * (C₀ ^ 2 * (Real.sqrt (∑ y, ‖(G *ᵥ fun m =>
          starRingEnd ℂ ((P * G) m i)) y‖ ^ 4) * Real.sqrt (∑ y, ‖G y i‖ ^ 4))) := by
        gcongr
    _ ≤ 4 * β ^ 3 * (C₀ ^ 2 * (A ^ 2 * X / (η * Real.sqrt η) * Real.sqrt (ε / β))) := by
        gcongr
    _ = _ := by ring

/-- The arithmetic of the bracket in (13.23), with `β̃ = a_sη/Y` and `ε = 4C a_s`. -/
private theorem pj_bracket_arith {β η Y as Csf C₀ A X : ℝ} (hη : 0 < η) (hY : 0 < Y)
    (has : 0 < as) (hβη : β = as * η / Y) :
    4 * β ^ 3 * C₀ ^ 2 * (A ^ 2 * X / (η * Real.sqrt η)) * Real.sqrt (4 * (Csf * as) / β) =
      8 * C₀ ^ 2 * Real.sqrt Csf * (β * X) * Y ^ (-(3 / 2 : ℝ)) * (as * A) ^ 2 := by
  have hβ : 0 < β := by rw [hβη]; positivity
  have hsY := Real.sqrt_pos.2 hY
  have hsη := Real.sqrt_pos.2 hη
  have hrp : Y ^ (-(3 / 2 : ℝ)) = (Y * Real.sqrt Y)⁻¹ := by
    rw [Real.rpow_neg hY.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hY,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hq : 4 * (Csf * as) / β = (2 * Real.sqrt Y / Real.sqrt η) ^ 2 * Csf := by
    rw [hβη, div_pow, mul_pow, Real.sq_sqrt hY.le, Real.sq_sqrt hη.le]
    field_simp
    ring
  rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hrp]
  have hYe : Y = Real.sqrt Y ^ 2 := (Real.sq_sqrt hY.le).symm
  have hηe : η = Real.sqrt η ^ 2 := (Real.sq_sqrt hη.le).symm
  rw [hβη]
  rw [hYe, hηe]
  simp only [Real.sqrt_sq hsY.le, Real.sqrt_sq hsη.le]
  field_simp
  ring

/-- `β̃∑_k|G̃_yk|⁴ ≤ 4K` from `(β̃/ỹ²)∑_k|G̃_yk|⁴ ≤ K/Y²` and `0 < ỹ ≤ 2Y`. -/
private theorem pj_four_arith {β t T Y K : ℝ} (ht : 0 < t) (htY : t ≤ 2 * Y) (hY : 0 < Y)
    (hK : 0 ≤ K) (h : β / t ^ 2 * T ≤ K / Y ^ 2) : β * T ≤ 4 * K := by
  have e : β * T = t ^ 2 * (β / t ^ 2 * T) := by field_simp
  rw [e]
  calc t ^ 2 * (β / t ^ 2 * T) ≤ t ^ 2 * (K / Y ^ 2) := by gcongr
    _ ≤ (2 * Y) ^ 2 * (K / Y ^ 2) := by gcongr
    _ = 4 * K := by field_simp; ring

/-- `Z'_i ≥ 0` for `β̃ ≥ 0`. -/
private theorem pj_projMass_nonneg (L : ℕ) [NeZero L] (z : ℂ) (Y : ℝ) {βt : ℝ} (hβ : 0 ≤ βt)
    (Gt : Matrix (Site L) (Site L) ℂ) (i : Site L) : 0 ≤ projMass L z Y βt Gt i := by
  rw [pj_projMass_eq L z Y hβ]
  exact mul_nonneg hβ (Finset.sum_nonneg fun x _ => sq_nonneg _)

/-- (13.23) at a state of a branch without gap, with `ỹ ∈ [Y/2, 2Y]`, the test
`L' ≤ L_b` with `L_b⁴ ≤ Y`, a level `Z_b` of `Z'` and a level `A₂₄` of `‖𝖠‖_{2→4}`: the drift
of `Z'_i` is at most `−Z'_i + (𝒫^♮Z')_i + C√Z_b(‖v‖_∞ + √a_s/Y) + Ca_s/Y²`, and its bracket is
at most `CZ'_iY^{−3/2}(a_sA₂₄)²`. -/
theorem cl_projection (aE C₀ a : ℝ) (haE : 0 < aE) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    ∀ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (Z : Site l → ℝ) (s Zb Lb A₂₄ : ℝ),
    BranchState E (1 / 𝔪) m.im a C₀ 𝔪 ν U (Z, s) → 0 ≤ s →
    (∀ x, m.im / 2 ≤ (ν (Z, s) x).im ∧ (ν (Z, s) x).im ≤ 2 * m.im) → Lb ^ 4 ≤ m.im →
    let Gt : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p =>
      (branchData 𝔪 E (1 / 𝔪) ν p).G
    let Zp : (Site l → ℝ) × ℝ → Site l → ℝ := fun p i =>
      projMass l z m.im (remVar (1 / 𝔪) p.2) (Gt p) i
    (∀ x, muNorm l z.im 4 (wCol l z (Gt (Z, s)) x) ≤ Lb) →
    MuBounded l z.im 2 4 A₂₄ (Gt (Z, s)) → (∀ i, Zp (Z, s) i ≤ Zb) →
    ∀ i, (gen (1 / 𝔪) (fun p => (Zp p i : ℂ)) (Z, s)).re ≤
        -Zp (Z, s) i +
          ((pNat (branchData 𝔪 E (1 / 𝔪) ν (Z, s)) *ᵥ fun j => (Zp (Z, s) j : ℂ)) i).re +
          C * Real.sqrt Zb * (supNorm (branchCl E (1 / 𝔪) m.im ν (Z, s)).v +
            Real.sqrt (Real.exp (-s)) / m.im) + C * Real.exp (-s) / m.im ^ 2 ∧
      ∑ j, ‖noiseCoef (1 / 𝔪) (fun p => (Zp p i : ℂ)) (Z, s) j‖ ^ 2 ≤
        C * Zp (Z, s) i * m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-s) * A₂₄) ^ 2 := by
  obtain ⟨CM, 𝔪₁, hCM, -, hM⟩ := pj_moments aE haE
  obtain ⟨CZ, 𝔪₂, hCZ, hZbd⟩ := cl_physical_bound aE C₀ a haE hC₀ ha
  obtain ⟨Csf, 𝔪₃, hCsf, hSF⟩ := cl_smallFourth aE haE
  set K₁ : ℝ := 32 + 16 * CZ + 32 * C₀ * Real.sqrt Csf + 64 * C₀ ^ 2 * Csf with hK₁
  set K₂ : ℝ := 8 * C₀ ^ 2 * Real.sqrt Csf with hK₂
  refine ⟨K₁ + K₂, max (max 𝔪₁ 𝔪₂) 𝔪₃, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm z ν U Z s Zb Lb A₂₄ hst hs hy hLb4 Gt Zp hL hMu hZb i
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪₂ : 𝔪₂ ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪₃ : 𝔪₃ ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  obtain ⟨hY, hzim, hη, hmom⟩ := hM 𝔪 h𝔪₁ l hl E hE m hm
  have hst' := hst
  obtain ⟨hγ, -, -, hbr, hp, hinv, -⟩ := hst'
  set Y := m.im with hYdef
  set η := z.im with hηdef
  set γ : ℝ := 1 / 𝔪 with hγdef
  set p : (Site l → ℝ) × ℝ := (Z, s) with hpdef
  set as := Real.exp (-s) with has
  have has0 : 0 < as := Real.exp_pos _
  set d := branchData (1 / γ) E γ ν p with hd
  have hβd : d.β = remVar γ s := rfl
  set β := remVar γ s with hβdef
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hβη : β = as * η / Y := by
    rw [hβdef, remVar, hzim, ← has]
    field_simp
  have hroot : IsPositiveRoot (respHam Z) E β (ν p) := hbr.2.2 p hp
  have hdG : d.G = (fieldPencil (respHam Z) E β (ν p))⁻¹ := rfl
  have hGt : ∀ p', Gt p' = (branchData (1 / γ) E γ ν p').G := fun p' => rfl
  obtain ⟨-, hQ, -, -, -⟩ := pj_units0 (E := E) hγ hY ν p
  have hinv' : IsUnit (1 - d.Qd).det := by
    rw [← hQ]
    exact hinv.1
  have hGs : ∀ a b, d.G b a = d.G a b := pj_pencil_symm Z E β (ν p)
  set P := highProj l z Y with hP
  obtain ⟨hPP, hPH, -, -, -, hP1, -, -⟩ := pj_proj l z Y
  -- the function `Z'_i`
  have hZpF : (fun p' => ((Zp p' i : ℝ) : ℂ)) = fun p' => ((remVar γ p'.2 : ℝ) : ℂ) *
      ∑ x, (∑ j, P x j * (branchData (1 / γ) E γ ν p').G j i) *
        starRingEnd ℂ (∑ j, P x j * (branchData (1 / γ) E γ ν p').G j i) := by
    funext p'
    have hb : 0 ≤ remVar γ p'.2 := (mul_pos hγ (Real.exp_pos _)).le
    change ((projMass l z Y (remVar γ p'.2) (branchData (1 / γ) E γ ν p').G i : ℝ) : ℂ) = _
    rw [pj_projMass_eq l z Y hb]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.mul_conj', Matrix.mul_apply]
  have hZpk : ∀ k, Zp p k = β * ∑ x, ‖(P * d.G) x k‖ ^ 2 := fun k =>
    pj_projMass_eq l z Y hβ0.le _ k
  obtain ⟨hnoise, hgen⟩ := pj_gen_Zp hγ hbr hp hinv' P i hY
  -- the inverse, the resolvent and the fourth moments
  have hyd : ∀ a, 0 < d.y a := fun a => by
    have : d.y a = (ν p a).im := rfl
    rw [this]
    linarith [(hy a).1]
  have hunit := pj_unit d hyd hinv'
  set S := physS d with hSdef
  have hS1 : S - 1 = analyticQ d.G d.β * S := by
    have h2 : (1 - analyticQ d.G d.β) * S = 1 := mul_nonsing_inv _ hunit
    rw [sub_mul, one_mul] at h2
    rw [← h2]
    abel
  obtain ⟨-, -, hβc, hmc, hνc, -⟩ := pj_cl_root hγ hY p (ν p) hroot
  have hSop : OpNormLe S C₀ := by
    have := pj_physS_op (branchCl E γ Y ν p) hmc hβc hνc.2.2 hinv
    rwa [pj_physS_eq (1 / γ) E γ Y hY ν p] at this
  have hSs : ∀ a b, S b a = S a b := pj_S_symm d hGs
  have hST : OpNormLe Sᵀ C₀ := by
    have e : Sᵀ = S := by
      ext a b
      rw [transpose_apply]
      exact hSs a b
    rw [e]
    exact hSop
  have hG : OpNormLe d.G (2 / (β * Y)) := pj_G_op Z hβ0 hY hroot (fun x => (hy x).1)
  have hcol : ∀ x, ∑ y, ‖d.G y x‖ ^ 2 ≤ 4 / β := fun x => by
    rw [le_div_iff₀ hβ0, mul_comm]
    exact pj_ward_col Z hβ0.le hY hroot hy x
  have hsf := (hSF 𝔪 h𝔪₃ l hl E hE m hm Z s (ν p) Lb (fun x => (hy x).1) hLb4 hL).1
  have h4 : ∀ y, β * ∑ k, ‖d.G y k‖ ^ 4 ≤ 4 * (Csf * as) := fun y => by
    have e : ∑ k, ‖d.G y k‖ ^ 4 = ∑ k, ‖d.G k y‖ ^ 4 :=
      Finset.sum_congr rfl fun k _ => by rw [hGs]
    rw [e]
    exact pj_four_arith (by linarith [(hy y).1]) (hy y).2 hY (by positivity) (hsf y)
  -- the norm of `𝒵`
  have hZ0 : OpNormLe (physZ0 d Y) (CZ * Real.sqrt as / Y) :=
    hZbd 𝔪 h𝔪₂ l hl E hE m hm 𝔪 ν U Z s Lb hst hy hLb4 hL
  set sv := supNorm (branchCl E γ Y ν p).v with hsvdef
  have hsv : sv = supNorm d.v := by
    rw [hsvdef, (pj_units hγ hY ν p).2.2.2.2.2.2.1]
  have hsv0 : 0 ≤ sv := Real.iSup_nonneg fun x => norm_nonneg _
  have hdiag : OpNormLe (diagonal fun a => ((d.y a / Y : ℝ) : ℂ) * d.v a) (2 * sv) :=
    pj_op_diag_le _ fun a => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hyd a).le hY.le)]
      have h1 : d.y a / Y ≤ 2 := by
        rw [div_le_iff₀ hY]
        exact (hy a).2
      have h2 : ‖d.v a‖ ≤ sv := by
        rw [hsv]
        exact le_ciSup (f := fun x => ‖d.v x‖) (Finite.bddAbove_range _) a
      exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hZm : OpNormLe (physZ d Y) (2 * (CZ * Real.sqrt as / Y + 2 * sv)) :=
    pj_op_add (by positivity) (by positivity) hZ0 hdiag
  rw [hZpF]
  refine ⟨?_, ?_⟩
  · rw [hgen, pj_gen_re, ← hd, hβd]
    have hc0 : 0 ≤ Real.exp (-p.2) * (γ * Y) := by positivity
    have hzt0 : 0 ≤ 2 * (CZ * Real.sqrt as / Y + 2 * sv) := by positivity
    have hdr := pj_drift P d.G (physZ d Y) hβ0 (g := 2 / (β * Y)) (by positivity) hzt0 hc0 hP1
      hG hZm i (hcol i)
    have hcg : 4 * (Real.exp (-p.2) * (γ * Y)) * (2 / (β * Y)) = 8 := by
      have e : Real.exp (-p.2) = as := rfl
      rw [e, hβdef, remVar, ← has]
      field_simp
      ring
    rw [hcg, ← hZpk i] at hdr
    have hns := pj_noise_sq P d.G S hβ0 hP1 hG hGs hS1 hST i (hcol i) h4
    have hR : 4 * β ^ 2 * (2 / (β * Y)) ^ 2 * C₀ ^ 2 * (4 * (Csf * as)) =
        64 * C₀ ^ 2 * Csf * as / Y ^ 2 := by
      field_simp
      ring
    rw [hR] at hns
    have hn : β * ∑ k, ∑ x, ‖-((Real.sqrt β : ℝ) : ℂ) *
        (P * (d.G * diagonal (fun a => S a k) * d.G)) x i‖ ^ 2 =
        β ^ 2 * ∑ k, ∑ x, ‖(P * (d.G * diagonal (fun a => S a k) * d.G)) x i‖ ^ 2 := by
      simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hβ0.le, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
    set Mn := ∑ k, β * ‖d.G i k‖ ^ 2 * (β * ∑ x, ‖(P * d.G) x k‖ ^ 2) with hMn
    have hPN : ((pNat (branchData 𝔪 E γ ν p) *ᵥ fun j => ((Zp p j : ℝ) : ℂ)) i).re = Mn := by
      simp only [pNat, mulVec, dotProduct, of_apply, Complex.re_sum, ← Complex.ofReal_mul,
        Complex.ofReal_re, hMn]
      exact Finset.sum_congr rfl fun k _ => by rw [hZpk k]; rfl
    have hMn4 : Mn ≤ 4 * Zb := by
      have hrow : β * ∑ k, ‖d.G i k‖ ^ 2 ≤ 4 := by
        have := hcol i
        rw [le_div_iff₀ hβ0, mul_comm] at this
        calc β * ∑ k, ‖d.G i k‖ ^ 2 = β * ∑ k, ‖d.G k i‖ ^ 2 := by
              congr 1
              exact Finset.sum_congr rfl fun k _ => by rw [hGs]
          _ ≤ 4 := this
      calc Mn ≤ ∑ k, β * ‖d.G i k‖ ^ 2 * Zb := Finset.sum_le_sum fun k _ => by
            rw [← hZpk k]
            exact mul_le_mul_of_nonneg_left (hZb k) (by positivity)
        _ = (β * ∑ k, ‖d.G i k‖ ^ 2) * Zb := by rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ 4 * Zb := by
            have : 0 ≤ Zb := (pj_projMass_nonneg l z Y hβ0.le _ i).trans (hZb i)
            exact mul_le_mul_of_nonneg_right hrow this
    have hsZ : Real.sqrt (Zp p i) ≤ Real.sqrt Zb := Real.sqrt_le_sqrt (hZb i)
    have hdr' : β * ∑ x, (((Real.exp (-p.2) * (γ * Y) : ℝ) : ℂ) *
        (P * (d.G * physZ d Y * d.G)) x i * starRingEnd ℂ ((P * d.G) x i) +
        (P * d.G) x i * starRingEnd ℂ (((Real.exp (-p.2) * (γ * Y) : ℝ) : ℂ) *
          (P * (d.G * physZ d Y * d.G)) x i)).re ≤
        8 * (2 * (CZ * Real.sqrt as / Y + 2 * sv)) * Real.sqrt Zb := by
      refine hdr.trans ?_
      have : 8 * (2 * (CZ * Real.sqrt as / Y + 2 * sv)) * Real.sqrt (Zp p i) ≤
          8 * (2 * (CZ * Real.sqrt as / Y + 2 * sv)) * Real.sqrt Zb := by gcongr
      linarith
    have hA := pj_proj_arith (Zp := Zp p i) (Mn := Mn) (Zb := Zb) hY has0.le hCZ.le
      (by positivity : (0 : ℝ) ≤ C₀) hCsf.le hsv0 hMn4 hdr' rfl rfl
    have hK₂0 : 0 ≤ K₂ * Real.sqrt Zb * (sv + Real.sqrt as / Y) := by positivity
    have hK₂1 : 0 ≤ K₂ * as / Y ^ 2 := by positivity
    have e1 : (K₁ + K₂) * Real.sqrt Zb * (sv + Real.sqrt as / Y) =
        K₁ * Real.sqrt Zb * (sv + Real.sqrt as / Y) +
          K₂ * Real.sqrt Zb * (sv + Real.sqrt as / Y) := by
      ring
    have e2 : (K₁ + K₂) * as / Y ^ 2 = K₁ * as / Y ^ 2 + K₂ * as / Y ^ 2 := by ring
    rw [hn, ← hZpk i, hPN, e1, e2]
    linarith only [hA, hns, hK₂0, hK₂1]
  · simp only [hnoise]
    have h4' : β * ∑ y, ‖d.G y i‖ ^ 4 ≤ 4 * (Csf * as) := by
      have e : ∑ y, ‖d.G y i‖ ^ 4 = ∑ y, ‖d.G i y‖ ^ 4 :=
        Finset.sum_congr rfl fun y _ => by rw [hGs]
      rw [e]
      exact h4 i
    have hB := pj_noise_bracket P d.G S hβ0 hη hPH hPP hGs hST hMu i h4'
    rw [pj_bracket_arith hη hY has0 hβη, ← hZpk i] at hB
    refine le_trans hB ?_
    have hZ0 : 0 ≤ Zp p i := pj_projMass_nonneg l z Y hβ0.le _ i
    have hYr : 0 ≤ Y ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hY.le _
    have : 0 ≤ K₁ * Zp p i * Y ^ (-(3 / 2 : ℝ)) * (as * A₂₄) ^ 2 := by positivity
    have e : (K₁ + K₂) * Zp p i * Y ^ (-(3 / 2 : ℝ)) * (as * A₂₄) ^ 2 =
        K₁ * Zp p i * Y ^ (-(3 / 2 : ℝ)) * (as * A₂₄) ^ 2 +
          8 * C₀ ^ 2 * Real.sqrt Csf * Zp p i * Y ^ (-(3 / 2 : ℝ)) * (as * A₂₄) ^ 2 := by
      rw [hK₂]
      ring
    rw [e]
    linarith

end Anderson2D.Evol
