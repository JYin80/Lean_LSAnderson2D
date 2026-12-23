module

public import Anderson2D.MainDefs
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The resolvent column on the plane

At nonreal `z`, the column `g = G(z)δ_x` of the plane operator is unique in `ℓ²`, satisfies
`Im z · ‖g‖² = Im g(x)` and `‖g‖ ≤ 1/|Im z|`, and pairs with an eigenvector `ψ` at `e` as
`⟨ψ, g⟩ = conj ψ(x)/(e − z)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction

noncomputable section

namespace Anderson2D

/-- A function in `ℓ²` has summable squared norms. -/
private theorem summable_sq_of_memℓp {f : Plane → ℂ} (hf : Memℓp f 2) :
    Summable fun y => ‖f y‖ ^ 2 := by
  simpa using (memℓp_gen_iff (p := 2) (by norm_num)).mp hf

/-- Summable squared norms give membership in `ℓ²`. -/
private theorem memℓp_of_summable_sq {f : Plane → ℂ} (hf : Summable fun y => ‖f y‖ ^ 2) :
    Memℓp f 2 :=
  memℓp_gen (by simpa using hf)

/-- The pairing of two `ℓ²` functions converges absolutely. -/
private theorem summable_conj_mul {f g : Plane → ℂ} (hf : Summable fun y => ‖f y‖ ^ 2)
    (hg : Summable fun y => ‖g y‖ ^ 2) : Summable fun y => conj (f y) * g y := by
  refine Summable.of_norm_bounded (hf.add hg) fun y => ?_
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖f y‖ - ‖g y‖), norm_nonneg (f y), norm_nonneg (g y)]

/-- A shift of a function with summable squared norms has summable squared norms. -/
private theorem summable_sq_shift {f : Plane → ℂ} (hf : Summable fun y => ‖f y‖ ^ 2)
    (a : Plane) : Summable fun y => ‖f (y + a)‖ ^ 2 :=
  hf.comp_injective (add_left_injective a)

/-- Each shift is moved to the other entry of the pairing by reindexing the plane. -/
private theorem hasSum_shift_sub {f g : Plane → ℂ} (hf : Summable fun y => ‖f y‖ ^ 2)
    (hg : Summable fun y => ‖g y‖ ^ 2) (a : Plane) :
    HasSum (fun y => conj (f y) * g (y + a) - conj (f (y - a)) * g y) 0 := by
  have h1 := summable_conj_mul hf (summable_sq_shift hg a)
  have h2 : Summable fun y => conj (f (y - a)) * g y := by
    refine summable_conj_mul ?_ hg
    simpa only [sub_eq_add_neg] using summable_sq_shift hf (-a)
  have h3 : ∑' y, conj (f y) * g (y + a) = ∑' y, conj (f (y - a)) * g y := by
    rw [← (Equiv.addRight a).tsum_eq fun y => conj (f (y - a)) * g y]
    simp
  simpa [h3] using h1.hasSum.sub h2.hasSum

/-- Symmetry of the operator of (2.1) [eq:model] on its domain, for any real potential. -/
private theorem tsum_conj_mul_planeApply {M : ℝ} {ω : Plane → ℝ} {f g : Plane → ℂ}
    (hf : Summable fun y => ‖f y‖ ^ 2) (hg : Summable fun y => ‖g y‖ ^ 2)
    (hHf : Summable fun y => ‖planeApply M ω f y‖ ^ 2)
    (hHg : Summable fun y => ‖planeApply M ω g y‖ ^ 2) :
    ∑' y, conj (f y) * planeApply M ω g y = ∑' y, conj (planeApply M ω f y) * g y := by
  have h1 := (summable_conj_mul hf hHg).hasSum.sub (summable_conj_mul hHf hg).hasSum
  have h2 := (((hasSum_shift_sub hf hg (1, 0)).add (hasSum_shift_sub hf hg (-(1, 0)))).add
    (hasSum_shift_sub hf hg (0, 1))).add (hasSum_shift_sub hf hg (-(0, 1)))
  simp only [add_zero, sub_neg_eq_add, ← sub_eq_add_neg] at h2
  refine sub_eq_zero.mp (h1.unique (h2.congr_fun fun y => ?_))
  simp only [planeApply, map_add, map_mul, Complex.conj_ofReal]
  ring

/-- The pairing of a function with itself is its squared `ℓ²` norm. -/
private theorem tsum_conj_mul_self (f : Plane → ℂ) :
    ∑' y, conj (f y) * f y = ((∑' y, ‖f y‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun y => by rw [Complex.conj_mul', Complex.ofReal_pow]

/-- The column equation, solved for the image of the column. -/
private theorem planeApply_column {M : ℝ} {ω : Plane → ℝ} {z : ℂ} {x : Plane}
    {g : Plane → ℂ} (hg : IsResolventColumn M ω z x g) (y : Plane) :
    planeApply M ω g y = z * g y + if y = x then 1 else 0 := by
  linear_combination hg.2 y

/-- The image of a resolvent column is square-summable, although the potential is unbounded. -/
private theorem summable_sq_planeApply_column {M : ℝ} {ω : Plane → ℝ} {z : ℂ} {x : Plane}
    {g : Plane → ℂ} (hg : IsResolventColumn M ω z x g) :
    Summable fun y => ‖planeApply M ω g y‖ ^ 2 := by
  have hδ : Memℓp (fun y : Plane => if y = x then (1 : ℂ) else 0) 2 := by
    refine memℓp_of_summable_sq (summable_of_ne_finset_zero (s := {x}) fun y hy => ?_)
    rw [Finset.mem_singleton] at hy
    simp [hy]
  have h : planeApply M ω g = z • g + fun y => if y = x then (1 : ℂ) else 0 :=
    funext fun y => planeApply_column hg y
  rw [h]
  exact summable_sq_of_memℓp ((hg.1.const_smul z).add hδ)

/-- Pairing of `f` with the image of a resolvent column. -/
private theorem tsum_conj_mul_planeApply_column {M : ℝ} {ω : Plane → ℝ} {z : ℂ} {x : Plane}
    {f g : Plane → ℂ} (hf : Summable fun y => ‖f y‖ ^ 2)
    (hg : IsResolventColumn M ω z x g) :
    ∑' y, conj (f y) * planeApply M ω g y = z * (∑' y, conj (f y) * g y) + conj (f x) := by
  have h1 := (summable_conj_mul hf (summable_sq_of_memℓp hg.1)).hasSum.mul_left z
  refine ((h1.add (hasSum_ite_eq x (conj (f x)))).congr_fun fun y => ?_).tsum_eq
  rw [planeApply_column hg y]
  split_ifs with h
  · subst h; ring
  · ring

/-- Two resolvent columns at the same nonreal `z` and site `x` agree. -/
theorem IsResolventColumn.unique {M : ℝ} {ω : Plane → ℝ} {z : ℂ} (hz : z.im ≠ 0) {x : Plane}
    {g g' : Plane → ℂ} (hg : IsResolventColumn M ω z x g) (hg' : IsResolventColumn M ω z x g') :
    g = g' := by
  set d : Plane → ℂ := g - g' with hd
  have hds : Summable fun y => ‖d y‖ ^ 2 := summable_sq_of_memℓp (hg.1.sub hg'.1)
  have hHd : ∀ y, planeApply M ω d y = z * d y := fun y => by
    have h : planeApply M ω d y = planeApply M ω g y - planeApply M ω g' y := by
      simp only [planeApply, hd, Pi.sub_apply]
      ring
    rw [h, planeApply_column hg, planeApply_column hg', hd, Pi.sub_apply]
    ring
  have hHds : Summable fun y => ‖planeApply M ω d y‖ ^ 2 := by
    simp only [hHd, norm_mul, mul_pow]
    exact hds.mul_left _
  have key := tsum_conj_mul_planeApply hds hds hHds hHds
  have h1 : ∑' y, conj (d y) * planeApply M ω d y = z * ∑' y, conj (d y) * d y := by
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by rw [hHd]; ring
  have h2 : ∑' y, conj (planeApply M ω d y) * d y = conj z * ∑' y, conj (d y) * d y := by
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by rw [hHd, map_mul]; ring
  rw [h1, h2, tsum_conj_mul_self] at key
  have h3 : z.im * ∑' y, ‖d y‖ ^ 2 = 0 := by
    have h := congrArg Complex.im key
    simp only [Complex.im_mul_ofReal, Complex.conj_im] at h
    linarith
  have h4 : ∑' y, ‖d y‖ ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left hz
  have h5 : ∀ y, d y = 0 := fun y => by
    have h := hds.le_tsum y fun _ _ => sq_nonneg _
    rw [h4] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _)))
  exact funext fun y => sub_eq_zero.mp (h5 y)

/-- `Im z · ‖g‖² = Im g(x)` for a resolvent column `g`. -/
theorem IsResolventColumn.im_mul_tsum {M : ℝ} {ω : Plane → ℝ} {z : ℂ} {x : Plane}
    {g : Plane → ℂ} (hg : IsResolventColumn M ω z x g) :
    z.im * ∑' y, ‖g y‖ ^ 2 = (g x).im := by
  have hgs := summable_sq_of_memℓp hg.1
  have hHg := summable_sq_planeApply_column hg
  have key := tsum_conj_mul_planeApply hgs hgs hHg hHg
  have h2 : ∑' y, conj (planeApply M ω g y) * g y =
      conj (∑' y, conj (g y) * planeApply M ω g y) := by
    rw [Complex.conj_tsum]
    exact tsum_congr fun y => by rw [map_mul, Complex.conj_conj, mul_comm]
  rw [h2, tsum_conj_mul_planeApply_column hgs hg, tsum_conj_mul_self] at key
  have h := congrArg Complex.im key
  simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.add_im,
    Complex.im_mul_ofReal, Complex.conj_im] at h
  linarith

/-- `‖g‖² ≤ 1/(Im z)²` for a resolvent column at nonreal `z`. -/
theorem IsResolventColumn.tsum_le {M : ℝ} {ω : Plane → ℝ} {z : ℂ} (hz : z.im ≠ 0) {x : Plane}
    {g : Plane → ℂ} (hg : IsResolventColumn M ω z x g) :
    ∑' y, ‖g y‖ ^ 2 ≤ 1 / z.im ^ 2 := by
  set N := ∑' y, ‖g y‖ ^ 2 with hN
  have hx : ‖g x‖ ^ 2 ≤ N :=
    (summable_sq_of_memℓp hg.1).le_tsum x fun _ _ => sq_nonneg _
  have h1 : (z.im * N) ^ 2 ≤ N := by
    rw [hg.im_mul_tsum]
    refine le_trans ?_ hx
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hz2 : 0 < z.im ^ 2 := by positivity
  rcases (show 0 ≤ N from tsum_nonneg fun _ => sq_nonneg _).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hz2]
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith

/-- `⟨ψ, G(z)δ_x⟩ = conj ψ(x)/(e − z)` for an eigenvector `ψ` at `e`. -/
theorem IsResolventColumn.tsum_conj_mul {M : ℝ} {ω : Plane → ℝ} {z : ℂ} (hz : z.im ≠ 0)
    {x : Plane} {g : Plane → ℂ} (hg : IsResolventColumn M ω z x g) {e : ℝ} {ψ : Plane → ℂ}
    (hψ : IsPlaneEigen M ω e ψ) :
    ∑' y, conj (ψ y) * g y = conj (ψ x) / ((e : ℂ) - z) := by
  have hψs := summable_sq_of_memℓp hψ.1
  have hHψ : Summable fun y => ‖planeApply M ω ψ y‖ ^ 2 := by
    simp only [hψ.2.2, norm_mul, mul_pow]
    exact hψs.mul_left _
  have key := tsum_conj_mul_planeApply hψs (summable_sq_of_memℓp hg.1) hHψ
    (summable_sq_planeApply_column hg)
  have h2 : ∑' y, conj (planeApply M ω ψ y) * g y = (e : ℂ) * ∑' y, conj (ψ y) * g y := by
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by rw [hψ.2.2, map_mul, Complex.conj_ofReal, mul_assoc]
  rw [h2, tsum_conj_mul_planeApply_column hψs hg] at key
  have hez : (e : ℂ) - z ≠ 0 := fun h => hz <| by
    have h' := congrArg Complex.im h
    simpa using h'
  rw [eq_div_iff hez]
  linear_combination -key

end Anderson2D
