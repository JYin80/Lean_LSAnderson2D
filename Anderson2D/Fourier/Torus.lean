module

public import Anderson2D.MainDefs
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fourier analysis on the periodic square

The grid `(2π/L)(ℤ/L)²` of §5.1.1 [sc-A3-1], the symbol `e(p) = 2 cos p₁ + 2 cos p₂` of the
adjacency, the characters of `(ℤ/L)²`, the grid and torus averages of §5.1.2 [sc-A3-2] and
§5.1.3 [sc-A3-3], and the kernel of `(A − z)⁻¹` as a Fourier sum, with orthogonality, Parseval
and the Ward identity of (12.4) [fr:mom].
-/

@[expose] public section

open scoped Real
open Filter Topology

noncomputable section

namespace Anderson2D.Fourier

/-- The grid frequency `2π j / L` of a residue `j` modulo `L`: one coordinate of a point of
`𝒫_L = (2π/L)(ℤ/L)²` in §5.1.1 [sc-A3-1]. -/
def freq (L : ℕ) (j : ZMod L) : ℝ := 2 * π * (j.val : ℝ) / L

/-- The symbol `e(p) = 2 cos p₁ + 2 cos p₂` of the adjacency in §5.1.1 [sc-A3-1]. -/
def symbol (p : ℝ × ℝ) : ℝ := 2 * Real.cos p.1 + 2 * Real.cos p.2

/-- The symbol at the grid frequency of `k ∈ (ℤ/L)²`. -/
def dispersion (L : ℕ) (k : Site L) : ℝ := symbol (freq L k.1, freq L k.2)

/-- The character `x ↦ exp(i p_k · x)` of `(ℤ/L)²` at the grid frequency of `k`. -/
def phase (L : ℕ) [NeZero L] (k x : Site L) : ℂ :=
  ZMod.stdAddChar (k.1 * x.1) * ZMod.stdAddChar (k.2 * x.2)

/-- The normalized grid average `⟨f⟩_L` over `𝒫_L` of §5.1.3 [sc-A3-3]. -/
def gridAvg (L : ℕ) [NeZero L] (f : ℝ × ℝ → ℂ) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, f (freq L k.1, freq L k.2)

/-- The normalized integral `∫_p f = (2π)⁻² ∫∫_{[0,2π]²} f` of §5.1.2 [sc-A3-2]. -/
def torusAvg (f : ℝ × ℝ → ℂ) : ℂ :=
  ((2 * π : ℂ) ^ 2)⁻¹ * ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, f (p₁, p₂)

/-- The grid average `F_L(z) = ⟨(e − z)⁻¹⟩_L` of the free equation. -/
def freeGreenAvg (L : ℕ) [NeZero L] (z : ℂ) : ℂ :=
  gridAvg L fun p => ((symbol p : ℂ) - z)⁻¹

/-- The torus integral `F(z) = ∫_p (e − z)⁻¹` of §5.1.2 [sc-A3-2]. -/
def freeTorusAvg (z : ℂ) : ℂ :=
  torusAvg fun p => ((symbol p : ℂ) - z)⁻¹

/-- The kernel `r_ab = V⁻¹ Σ_p e^{ip·(a−b)} (e(p) − z)⁻¹` of `(A − z)⁻¹`, §5.1.1 [sc-A3-1]. -/
def freeKernel (L : ℕ) [NeZero L] (z : ℂ) : Matrix (Site L) (Site L) ℂ :=
  Matrix.of fun a b =>
    ((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, phase L k (a - b) * ((dispersion L k : ℂ) - z)⁻¹

variable {L : ℕ} [NeZero L]

/-- The character is symmetric in the frequency and the site. -/
private lemma phase_comm (k x : Site L) : phase L k x = phase L x k := by
  simp only [phase, mul_comm]

/-- The character is multiplicative in the site. -/
private lemma phase_add (k x y : Site L) : phase L k (x + y) = phase L k x * phase L k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- The character at the origin is one. -/
private lemma phase_zero (k : Site L) : phase L k 0 = 1 := by
  simp [phase]

/-- Conjugation of a character reflects the site. -/
private lemma conj_phase (k x : Site L) : (starRingEnd ℂ) (phase L k x) = phase L k (-x) := by
  simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj]

/-- Orthogonality of the characters: `Σ_x e^{ip_k·x} = L² [k = 0]`. -/
theorem phase_sum (k : Site L) :
    ∑ x : Site L, phase L k x = if k = 0 then (L : ℂ) ^ 2 else 0 := by
  have h1 : ∀ a : ZMod L,
      ∑ y : ZMod L, ZMod.stdAddChar (a * y) = if a = 0 then (L : ℂ) else 0 := by
    intro a
    have h := AddChar.sum_mulShift (R' := ℂ) a (ZMod.isPrimitive_stdAddChar L)
    simp only [ZMod.card, Nat.cast_ite, Nat.cast_zero] at h
    simpa only [mul_comm] using h
  simp only [phase, Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum, h1, h1]
  by_cases hk1 : k.1 = 0 <;> by_cases hk2 : k.2 = 0 <;>
    simp [Prod.ext_iff, hk1, hk2, sq]

/-- The real part of the character of `ℤ/L` is the cosine of the grid frequency. -/
private lemma stdAddChar_add_neg (j : ZMod L) :
    (ZMod.stdAddChar j : ℂ) + ZMod.stdAddChar (-j) = ((2 * Real.cos (freq L j) : ℝ) : ℂ) := by
  have h : (ZMod.stdAddChar j : ℂ) = Complex.exp ((freq L j : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    simp only [freq]
    push_cast
    ring
  rw [AddChar.map_neg_eq_conj, Complex.add_conj, h, Complex.exp_ofReal_mul_I_re]

/-- The sum of a character over the four unit shifts is the symbol. -/
private lemma phase_shifts (k : Site L) :
    phase L k (1, 0) + phase L k (-(1, 0)) + phase L k (0, 1) + phase L k (-(0, 1)) =
      (dispersion L k : ℂ) := by
  have h1 := stdAddChar_add_neg k.1
  have h2 := stdAddChar_add_neg k.2
  simp only [phase, Prod.fst_neg, Prod.snd_neg, neg_zero, mul_zero, mul_one, mul_neg,
    AddChar.map_zero_eq_one, one_mul]
  rw [add_assoc, h1, h2]
  simp only [dispersion, symbol]
  push_cast
  ring

/-- The adjacency applied to a matrix sums the four shifted rows. -/
private lemma hopping_mul_apply (M : Matrix (Site L) (Site L) ℂ) (a b : Site L) :
    (hopping L * M) a b =
      M (a + (1, 0)) b + M (a - (1, 0)) b + M (a + (0, 1)) b + M (a - (0, 1)) b := by
  simp only [Matrix.mul_apply, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `freeKernel L z` inverts `A − z` off the real axis. -/
theorem hopping_sub_smul_mul_freeKernel (z : ℂ) (hz : z.im ≠ 0) :
    (hopping L - z • (1 : Matrix (Site L) (Site L) ℂ)) * freeKernel L z = 1 := by
  ext a b
  have hne : ∀ k : Site L, (dispersion L k : ℂ) - z ≠ 0 := by
    intro k h
    apply hz
    have := congrArg Complex.im h
    simpa using this
  have hshift : ∀ k s : Site L,
      phase L k (a + s - b) = phase L k (a - b) * phase L k s := by
    intro k s
    rw [← phase_add, sub_add_eq_add_sub]
  have hterm : ∀ k : Site L,
      (phase L k (a + (1, 0) - b) * ((dispersion L k : ℂ) - z)⁻¹ +
        phase L k (a - (1, 0) - b) * ((dispersion L k : ℂ) - z)⁻¹ +
        phase L k (a + (0, 1) - b) * ((dispersion L k : ℂ) - z)⁻¹ +
        phase L k (a - (0, 1) - b) * ((dispersion L k : ℂ) - z)⁻¹) -
        z * (phase L k (a - b) * ((dispersion L k : ℂ) - z)⁻¹) = phase L (a - b) k := by
    intro k
    rw [sub_eq_add_neg a (1, 0), sub_eq_add_neg a (0, 1), hshift, hshift, hshift, hshift,
      phase_comm (a - b) k]
    have hs := phase_shifts k
    calc _ = phase L k (a - b) * (((dispersion L k : ℂ) - z) *
          ((dispersion L k : ℂ) - z)⁻¹) := by
          rw [← hs]
          ring
      _ = phase L k (a - b) := by rw [mul_inv_cancel₀ (hne k), mul_one]
  rw [sub_mul, Matrix.sub_apply, Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul,
    hopping_mul_apply]
  simp only [freeKernel, Matrix.of_apply]
  rw [mul_left_comm z, ← mul_add, ← mul_add, ← mul_add, ← mul_sub, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  simp only [hterm]
  rw [phase_sum]
  have hL : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  by_cases hab : a = b
  · subst hab
    simp [hL]
  · rw [ite_eq_right (sub_ne_zero.mpr hab), mul_zero, Matrix.one_apply_ne hab]

/-- The diagonal of the kernel is the grid average: `r_aa = F_L(z)`. -/
theorem freeKernel_diag (z : ℂ) (a : Site L) : freeKernel L z a a = freeGreenAvg L z := by
  simp only [freeKernel, Matrix.of_apply, sub_self, phase_zero, one_mul, freeGreenAvg, gridAvg,
    dispersion]

/-- Parseval on `(ℤ/L)²`: `Σ_b |V⁻¹ Σ_k e^{ip_k·(a−b)} g_k|² = V⁻¹ Σ_k |g_k|²`. -/
theorem sum_norm_sq_fourier (g : Site L → ℂ) (a : Site L) :
    ∑ b : Site L, ‖((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, phase L k (a - b) * g k‖ ^ 2 =
      ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, ‖g k‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  have hL : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hpair : ∀ k k' x : Site L,
      phase L k x * (starRingEnd ℂ) (phase L k' x) = phase L x (k - k') := by
    intro k k' x
    rw [conj_phase, phase_comm x, sub_eq_add_neg]
    have h : phase L k' (-x) = phase L (-k') x := by
      simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]
    rw [h, phase_comm k, phase_comm (-k'), ← phase_add, phase_comm]
  have horth : ∀ k k' : Site L,
      ∑ b : Site L, phase L k (a - b) * (starRingEnd ℂ) (phase L k' (a - b)) =
        if k = k' then (L : ℂ) ^ 2 else 0 := by
    intro k k'
    simp only [hpair]
    rw [Fintype.sum_equiv (Equiv.subLeft a) (fun b => phase L (a - b) (k - k'))
      (fun x => phase L (k - k') x) (fun b => phase_comm _ _), phase_sum]
    simp only [sub_eq_zero]
  have hexp : ∀ b : Site L,
      (((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, phase L k (a - b) * g k) *
        (starRingEnd ℂ) (((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, phase L k (a - b) * g k) =
      (((L : ℂ) ^ 2)⁻¹) ^ 2 * ∑ k : Site L, ∑ k' : Site L,
        (g k * (starRingEnd ℂ) (g k')) *
          (phase L k (a - b) * (starRingEnd ℂ) (phase L k' (a - b))) := by
    intro b
    have hc : (starRingEnd ℂ) (((L : ℂ) ^ 2)⁻¹) = ((L : ℂ) ^ 2)⁻¹ := by
      simp only [map_inv₀, map_pow, map_natCast]
    rw [map_mul, hc, map_sum, mul_mul_mul_comm, ← sq, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [map_mul]
    ring
  simp only [hexp]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ k : Site L,
      ∑ b : Site L, ∑ k' : Site L, (g k * (starRingEnd ℂ) (g k')) *
          (phase L k (a - b) * (starRingEnd ℂ) (phase L k' (a - b))) =
        (g k * (starRingEnd ℂ) (g k)) * (L : ℂ) ^ 2 := by
    intro k
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  simp only [hinner]
  rw [← Finset.sum_mul]
  field_simp

/-- Ward identity `η Σ_x |F_xu|² = Im F_uu`, the first identity of (12.4) [fr:mom]. -/
theorem freeKernel_ward (z : ℂ) (u : Site L) :
    z.im * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 2 = (freeKernel L z u u).im := by
  have hsum : ∑ x : Site L, ‖freeKernel L z x u‖ ^ 2 =
      ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, ‖((dispersion L k : ℂ) - z)⁻¹‖ ^ 2 := by
    rw [← sum_norm_sq_fourier (fun k => ((dispersion L k : ℂ) - z)⁻¹) 0]
    refine (Fintype.sum_equiv (Equiv.subLeft u) _ _ fun b => ?_).symm
    simp only [freeKernel, Matrix.of_apply, Equiv.subLeft_apply, zero_sub, sub_sub_cancel_left]
  have him : ∀ k : Site L, (((dispersion L k : ℂ) - z)⁻¹).im =
      z.im * ‖((dispersion L k : ℂ) - z)⁻¹‖ ^ 2 := by
    intro k
    rw [Complex.sq_norm, Complex.normSq_inv, Complex.inv_im, Complex.sub_im,
      Complex.ofReal_im, zero_sub, neg_neg, div_eq_mul_inv]
  have hc : ((L : ℂ) ^ 2)⁻¹ = ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsum, freeKernel_diag]
  simp only [freeGreenAvg, gridAvg]
  rw [hc, Complex.im_ofReal_mul, Complex.im_sum, mul_left_comm, Finset.mul_sum Finset.univ _ z.im]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => (him k).symm)

end Anderson2D.Fourier
