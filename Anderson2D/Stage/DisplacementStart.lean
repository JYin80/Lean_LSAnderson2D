module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.BaseLocal
public import Anderson2D.Evol.LateSteps
public import Anderson2D.Native.CombesThomas
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# The displacement moments at the start of the first stage and across a join

§14.4 of Proposition 8 [wa:prop]: the moments before the first correction, from the
Combes–Thomas bound for the hopping matrix at the beginning of §14.5, and their change under the
weighted column change (15.5) [co:weighted].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm

noncomputable section

namespace Anderson2D.Stage

/-! ### The torus distance and the scaled distance -/

/-- The torus distance is symmetric. -/
private theorem displacementStart_distComm {l : ℕ} [NeZero l] (x z : Site l) :
    torusDist x z = torusDist z x := by
  unfold torusDist
  rw [Anderson2D.Native.combesThomas_cyc_comm x.1, Anderson2D.Native.combesThomas_cyc_comm x.2]

/-- The triangle inequality for the torus distance. -/
private theorem displacementStart_distTri {l : ℕ} [NeZero l] (x u z : Site l) :
    torusDist x z ≤ torusDist x u + torusDist u z := by
  unfold torusDist
  exact max_le
    ((Anderson2D.Native.combesThomas_cyc_triangle x.1 u.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((Anderson2D.Native.combesThomas_cyc_triangle x.2 u.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- The torus distance is at most the side. -/
private theorem displacementStart_distLe {l : ℕ} [NeZero l] (x z : Site l) :
    torusDist x z ≤ l := by
  unfold torusDist cyclicDist
  exact max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
    ((min_le_left _ _).trans (ZMod.val_lt _).le)

/-- The scaled distance from a site to itself vanishes. -/
private theorem displacementStart_rSelf {l : ℕ} [NeZero l] (d : RespData l) (R : ℝ) (x : Site l) :
    rDist d R x x = 0 := by
  simp [rDist, RespData.rho, torusDist, cyclicDist]

/-- The scaled distance is symmetric. -/
private theorem displacementStart_rComm {l : ℕ} [NeZero l] (d : RespData l) (R : ℝ)
    (x z : Site l) : rDist d R x z = rDist d R z x := by
  rw [rDist, rDist, RespData.rho, RespData.rho, displacementStart_distComm]

/-- The scaled distance is nonnegative. -/
private theorem displacementStart_rNonneg {l : ℕ} [NeZero l] (d : RespData l) {R : ℝ}
    (hR : 0 ≤ R) (x z : Site l) : 0 ≤ rDist d R x z :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hR

/-- The triangle inequality for the scaled distance. -/
private theorem displacementStart_rTri {l : ℕ} [NeZero l] (d : RespData l) {R : ℝ}
    (hR : 0 ≤ R) (x u z : Site l) : rDist d R x z ≤ rDist d R x u + rDist d R u z := by
  have h : (torusDist x z : ℝ) ≤ torusDist x u + torusDist u z := by
    exact_mod_cast displacementStart_distTri x u z
  unfold rDist RespData.rho
  rw [← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) hR

/-! ### Moments of the powers of a stochastic matrix -/

/-- Convexity of `x ↦ x^{n+1}` for the split of a sum with weights `t` and `1 − t`. -/
private theorem displacementStart_addPow (n : ℕ) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    (a + b) ^ (n + 1) ≤ (1 / t) ^ n * a ^ (n + 1) + (1 / (1 - t)) ^ n * b ^ (n + 1) := by
  have h1t : 0 < 1 - t := by linarith
  have key := (convexOn_pow (𝕜 := ℝ) (n + 1)).2 (x := a / t) (y := b / (1 - t))
    (Set.mem_Ici.2 (div_nonneg ha ht0.le)) (Set.mem_Ici.2 (div_nonneg hb h1t.le))
    ht0.le h1t.le (by ring)
  simp only [smul_eq_mul] at key
  have e1 : t * (a / t) = a := mul_div_cancel₀ a ht0.ne'
  have e2 : (1 - t) * (b / (1 - t)) = b := mul_div_cancel₀ b h1t.ne'
  have e3 : t * (a / t) ^ (n + 1) = (1 / t) ^ n * a ^ (n + 1) := by
    rw [pow_succ (a / t), mul_left_comm, e1, div_pow, one_div, inv_pow, pow_succ a]
    ring
  have e4 : (1 - t) * (b / (1 - t)) ^ (n + 1) = (1 / (1 - t)) ^ n * b ^ (n + 1) := by
    rw [pow_succ (b / (1 - t)), mul_left_comm, e2, div_pow, one_div, inv_pow, pow_succ b]
    ring
  rwa [e1, e2, e3, e4] at key

/-- For a stochastic `M` and a distance `r`, a bound `S` on the first moment of order `n + 1`
gives `j^{n+1} S` for the `j`-th power. -/
private theorem displacementStart_powMoment {l : ℕ} [NeZero l]
    (M : Matrix (Site l) (Site l) ℝ) (r : Site l → Site l → ℝ) (hr0 : ∀ x z, 0 ≤ r x z)
    (htri : ∀ x u z, r x z ≤ r x u + r u z) (hM : M ∈ rowStochastic ℝ (Site l)) (n : ℕ) (S : ℝ)
    (h1 : ∀ x, ∑ z, M x z * r x z ^ (n + 1) ≤ S) :
    ∀ j : ℕ, 1 ≤ j → ∀ x, ∑ z, (M ^ j) x z * r x z ^ (n + 1) ≤ (j : ℝ) ^ (n + 1) * S := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro x
    rw [pow_one]
    simpa using h1 x
  | succ j hj ih =>
    intro x
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ) < j := by linarith
    have hMj : M ^ j ∈ rowStochastic ℝ (Site l) := pow_mem hM j
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((j : ℝ) + 1) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; positivity
    have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
    have e1 : 1 / t = (j : ℝ) + 1 := by rw [ht, one_div_one_div]
    have e2 : 1 / (1 - t) = ((j : ℝ) + 1) / j := by
      have h : 1 - t = j / ((j : ℝ) + 1) := by rw [ht]; field_simp; ring
      rw [h, one_div_div]
    -- the moment of `M^j` from `u`, seen from `x`
    have hu : ∀ u, ∑ z, (M ^ j) u z * r x z ^ (n + 1) ≤
        ((j : ℝ) + 1) ^ n * r x u ^ (n + 1) + ((j : ℝ) + 1) ^ n * j * S := by
      intro u
      have hz : ∀ z, (M ^ j) u z * r x z ^ (n + 1) ≤
          (((j : ℝ) + 1) ^ n * r x u ^ (n + 1)) * (M ^ j) u z
            + (((j : ℝ) + 1) / j) ^ n * ((M ^ j) u z * r u z ^ (n + 1)) := by
        intro z
        have hp : r x z ^ (n + 1) ≤
            ((j : ℝ) + 1) ^ n * r x u ^ (n + 1) + (((j : ℝ) + 1) / j) ^ n * r u z ^ (n + 1) := by
          have h := displacementStart_addPow n (hr0 x u) (hr0 u z) ht0 ht1
          rw [e1, e2] at h
          exact (pow_le_pow_left₀ (hr0 x z) (htri x u z) _).trans h
        have h := mul_le_mul_of_nonneg_left hp (nonneg_of_mem_rowStochastic hMj (i := u) (j := z))
        refine h.trans_eq ?_
        ring
      refine (Finset.sum_le_sum fun z _ => hz z).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_row_of_mem_rowStochastic hMj, mul_one]
      refine add_le_add le_rfl ?_
      refine (mul_le_mul_of_nonneg_left (ih u) (by positivity)).trans_eq ?_
      rw [div_pow, pow_succ (j : ℝ) n]
      field_simp
    have hsplit : ∑ z, (M ^ (j + 1)) x z * r x z ^ (n + 1)
        = ∑ u, M x u * ∑ z, (M ^ j) u z * r x z ^ (n + 1) := by
      simp only [pow_succ' M j, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hsplit]
    refine (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hu u)
      (nonneg_of_mem_rowStochastic hM)).trans ?_
    have hsum : ∑ u, M x u * (((j : ℝ) + 1) ^ n * r x u ^ (n + 1) + ((j : ℝ) + 1) ^ n * j * S)
        = ((j : ℝ) + 1) ^ n * (∑ u, M x u * r x u ^ (n + 1)) + ((j : ℝ) + 1) ^ n * j * S := by
      have h : ∀ u, M x u * (((j : ℝ) + 1) ^ n * r x u ^ (n + 1) + ((j : ℝ) + 1) ^ n * j * S)
          = ((j : ℝ) + 1) ^ n * (M x u * r x u ^ (n + 1))
            + M x u * (((j : ℝ) + 1) ^ n * j * S) := fun u => by ring
      rw [Finset.sum_congr rfl fun u _ => h u, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, sum_row_of_mem_rowStochastic hM, one_mul]
    rw [hsum]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h1 x) (by positivity)) le_rfl).trans_eq ?_
    push_cast
    ring

/-! ### The Combes–Thomas bound for the hopping matrix -/

/-- The entries of the hopping matrix with a potential are those of the real torus Hamiltonian. -/
private theorem displacementStart_hamEq {l : ℕ} [NeZero l] (Z : Site l → ℝ) (y w : Site l) :
    respHam Z y w = ((Anderson2D.Sampling.torusHam l Z y w : ℝ) : ℂ) := by
  have h1 : (((hopping l y w).re : ℝ) : ℂ) = hopping l y w :=
    Complex.ext (by simp) (by simp [(Anderson2D.Probe.realSym_hopping (l := l)).2 y w])
  have h2 : diagonal (fun x => ((Z x : ℝ) : ℂ)) y w = ((diagonal Z y w : ℝ) : ℂ) := by
    by_cases h : y = w
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  simp only [respHam, Anderson2D.Sampling.torusHam, Matrix.add_apply, Matrix.map_apply,
    Complex.ofReal_add, h1, h2]

/-- The pencil of the hopping matrix with a potential is the operator of the scattering matrix
with potential `Z − β Re ν` and shift `β Im ν − a`. -/
private theorem displacementStart_pencilOp {l : ℕ} [NeZero l] (Z : Site l → ℝ) (E β a : ℝ)
    (ν u : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν *ᵥ u = Anderson2D.Native.combesThomas_op
      (fun y => Z y - β * (ν y).re) (fun y => β * (ν y).im - a) E a u := by
  funext y
  have h1 : (respHam Z *ᵥ u) y = Anderson2D.Native.combesThomas_nbr u y + (Z y : ℂ) * u y := by
    rw [← Anderson2D.Native.combesThomas_ham_mulVec]
    simp only [mulVec, dotProduct, displacementStart_hamEq]
  have h2 : (fieldPencil (respHam Z) E β ν *ᵥ u) y
      = (respHam Z *ᵥ u) y - (E : ℂ) * u y - (β : ℂ) * ν y * u y := by
    simp only [fieldPencil, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, mulVec_diagonal, mul_assoc]
  have h3 : ν y = ((ν y).re : ℂ) + ((ν y).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  rw [h2, h1]
  simp only [Anderson2D.Native.combesThomas_op]
  push_cast
  linear_combination (-(β : ℂ) * u y) * h3

/-- The columns of the resolvent of the hopping matrix with a potential decay at rate `a/16` when
`β Im ν ≥ a` and `a ≤ 1` (§14.5, Combes–Thomas). -/
private theorem displacementStart_resolvent {l : ℕ} [NeZero l] (Z : Site l → ℝ) (E β a : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (ν : Site l → ℂ) (hν : ∀ u, a ≤ β * (ν u).im)
    (hdet : IsUnit (fieldPencil (respHam Z) E β ν).det) (x z : Site l) :
    ‖(fieldPencil (respHam Z) E β ν)⁻¹ z x‖ ≤
      2 / a * Real.exp (-(a / 16 * (torusDist z x : ℝ))) := by
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℂ, g = fun y => (fieldPencil (respHam Z) E β ν)⁻¹ y x :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℝ, v = fun y => Z y - β * (ν y).re := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Site l → ℝ, s = fun y => β * (ν y).im - a := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Site l → ℝ, φ = fun y => a / 16 * (torusDist y x : ℝ) := ⟨_, rfl⟩
  have hs0 : ∀ y, 0 ≤ s y := fun y => by
    have := hν y
    simp only [hs]
    linarith
  have hcol : Anderson2D.Native.combesThomas_op v s E a g = fun y => if y = x then 1 else 0 := by
    rw [hv, hs, ← displacementStart_pencilOp]
    funext y
    have h := congrFun (congrFun (mul_nonsing_inv _ hdet) y) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hg]
    exact h
  have hstep : ∀ m n : ℕ, m ≤ n + 1 → n ≤ m + 1 → |a / 16 * (m : ℝ) - a / 16 * n| ≤ a / 16 := by
    intro m n h1 h2
    have h1' : (m : ℝ) ≤ n + 1 := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ m + 1 := by exact_mod_cast h2
    have h3 : |(m : ℝ) - n| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have ha16 : 0 ≤ a / 16 := by positivity
    rw [← mul_sub, abs_mul, abs_of_nonneg ha16]
    exact mul_le_of_le_one_right ha16 h3
  have hφ₁ : ∀ y, |φ y - φ (y + (1, 0))| ≤ a / 16 := fun y => by
    have h := (Anderson2D.Native.combesThomas_dist_step (y + (1, 0)) x).2.1
    rw [add_sub_cancel_right] at h
    simp only [hφ]
    exact hstep _ _ h (Anderson2D.Native.combesThomas_dist_step y x).1
  have hφ₂ : ∀ y, |φ y - φ (y - (1, 0))| ≤ a / 16 := fun y => by
    have h := (Anderson2D.Native.combesThomas_dist_step (y - (1, 0)) x).1
    rw [sub_add_cancel] at h
    simp only [hφ]
    exact hstep _ _ h (Anderson2D.Native.combesThomas_dist_step y x).2.1
  have hφ₃ : ∀ y, |φ y - φ (y + (0, 1))| ≤ a / 16 := fun y => by
    have h := (Anderson2D.Native.combesThomas_dist_step (y + (0, 1)) x).2.2.2
    rw [add_sub_cancel_right] at h
    simp only [hφ]
    exact hstep _ _ h (Anderson2D.Native.combesThomas_dist_step y x).2.2.1
  have hφ₄ : ∀ y, |φ y - φ (y - (0, 1))| ≤ a / 16 := fun y => by
    have h := (Anderson2D.Native.combesThomas_dist_step (y - (0, 1)) x).2.2.1
    rw [sub_add_cancel] at h
    simp only [hφ]
    exact hstep _ _ h (Anderson2D.Native.combesThomas_dist_step y x).2.2.2
  have hw := Anderson2D.Native.combesThomas_weighted v s hs0 E a ha1 φ hφ₁ hφ₂ hφ₃ hφ₄ g
  rw [hcol] at hw
  have hφx : φ x = 0 := by
    simp [hφ, torusDist, cyclicDist]
  have hrhs : Anderson2D.Native.combesThomas_nrm
      (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * (if y = x then 1 else 0)) = 1 := by
    have h := Anderson2D.Native.combesThomas_nrm_sq
      (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * (if y = x then 1 else 0))
    have h' : ∑ i, ‖((Real.exp (φ i) : ℝ) : ℂ) * (if i = x then 1 else 0)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single x (fun i _ hi => by simp [hi])
          (fun h => absurd (Finset.mem_univ x) h),
        ite_eq_left rfl, mul_one, hφx, Real.exp_zero]
      simp
    rw [h'] at h
    exact (sq_eq_one_iff.1 h).resolve_right fun hc => by
      have := Anderson2D.Native.combesThomas_nrm_nonneg
        (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * (if y = x then 1 else 0))
      linarith
  rw [hrhs] at hw
  have hentry : ‖((Real.exp (φ z) : ℝ) : ℂ) * g z‖ ≤
      Anderson2D.Native.combesThomas_nrm (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * g y) := by
    refine le_of_sq_le_sq ?_ (Anderson2D.Native.combesThomas_nrm_nonneg _)
    rw [Anderson2D.Native.combesThomas_nrm_sq]
    exact Finset.single_le_sum
      (f := fun y => ‖((Real.exp (φ y) : ℝ) : ℂ) * g y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ z)
  have hn : Anderson2D.Native.combesThomas_nrm (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * g y)
      ≤ 2 / a := by
    rw [le_div_iff₀ ha]
    nlinarith
  have h1 : Real.exp (φ z) * ‖g z‖ ≤ 2 / a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] at hentry
    exact hentry.trans hn
  have h2 : ‖g z‖ ≤ 2 / a * Real.exp (-(φ z)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h1
  simpa only [hg, hφ] using h2

/-! ### The state of (11.1) over the hopping matrix -/

/-- The data of (11.1) over a positive root of the hopping matrix with a potential is a positive
solution. -/
private theorem displacementStart_root {l : ℕ} [NeZero l] (E γ Y s₀ : ℝ) (hγ : 0 < γ)
    (hY : 0 < Y) (Z : Site l → ℝ) (ν : Site l → ℂ)
    (hν : IsPositiveRoot (respHam Z) E (remVar γ s₀) ν) :
    RootState (clData E γ Y (Z, s₀) ν) := by
  obtain ⟨hdet, hdiag, him⟩ := hν
  have hβ : 0 < remVar γ s₀ := mul_pos hγ (Real.exp_pos _)
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hHherm : ((Y : ℂ) • respHam Z).IsHermitian :=
    (gen_herm Z).smul (show IsSelfAdjoint (Y : ℂ) from Complex.conj_ofReal Y)
  have hHreal : ∀ a b, (((Y : ℂ) • respHam Z) a b).im = 0 := fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul, Complex.mul_im, gen_real Z a b, Complex.ofReal_im]
    ring
  have hpen : fieldPencil ((Y : ℂ) • respHam Z) (Y * E) (Y ^ 2 * remVar γ s₀)
      (fun x => ν x / (Y : ℂ)) = (Y : ℂ) • fieldPencil (respHam Z) E (remVar γ s₀) ν := by
    ext a b
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · push_cast
      field_simp
    · push_cast
      ring
  have hinv : ((Y : ℂ) • fieldPencil (respHam Z) E (remVar γ s₀) ν) *
      (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam Z) E (remVar γ s₀) ν)⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ hdet, smul_smul,
      Complex.ofReal_inv, mul_inv_cancel₀ hYc, one_smul]
  refine ⟨mul_pos (pow_pos hY 2) hβ, div_pos one_pos (mul_pos hγ hY), (Y : ℂ) • respHam Z,
    Y * E, ⟨hHherm, hHreal⟩, ?_, ?_⟩
  · change IsPositiveRoot ((Y : ℂ) • respHam Z) (Y * E) (Y ^ 2 * remVar γ s₀)
      (fun x => ν x / (Y : ℂ))
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · rw [hpen]
      exact isUnit_det_of_right_inverse hinv
    · change ν x / (Y : ℂ) = _
      rw [hpen, inv_eq_right_inv hinv, Matrix.smul_apply, smul_eq_mul, ← hdiag x,
        Complex.ofReal_inv, div_eq_inv_mul]
    · rw [Complex.div_ofReal_im]
      exact div_pos (him x) hY
  · change ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam Z) E (remVar γ s₀) ν)⁻¹
      = (fieldPencil ((Y : ℂ) • respHam Z) (Y * E) (Y ^ 2 * remVar γ s₀)
        (fun x => ν x / (Y : ℂ)))⁻¹
    rw [hpen, inv_eq_right_inv hinv]

/-- `𝒫_xz = β_p (y_z / y_x) |G_xz|²` for the data of (11.1), `β_p` the variance. -/
private theorem displacementStart_entry {l : ℕ} [NeZero l] (E γ Y s₀ : ℝ) (hγ : 0 < γ)
    (hY : 0 < Y) (Z : Site l → ℝ) (ν : Site l → ℂ)
    (hν : IsPositiveRoot (respHam Z) E (remVar γ s₀) ν) (x z : Site l) :
    (clData E γ Y (Z, s₀) ν).P x z = remVar γ s₀ *
      ‖(fieldPencil (respHam Z) E (remVar γ s₀) ν)⁻¹ x z‖ ^ 2 *
        ((clData E γ Y (Z, s₀) ν).y z / (clData E γ Y (Z, s₀) ν).y x) := by
  have hroot := displacementStart_root E γ Y s₀ hγ hY Z ν hν
  have hβ : 0 < remVar γ s₀ := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ w, 0 < (clData E γ Y (Z, s₀) ν).y w := fun w => by
    change 0 < (ν w / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hν.2.2 w) hY
  rw [← (field_markov _ hroot).2.2.2.1 x z]
  have hQ : (clData E γ Y (Z, s₀) ν).Qd x z = ((Y ^ 2 * remVar γ s₀ : ℝ) : ℂ) *
      (((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam Z) E (remVar γ s₀) ν)⁻¹ x z) ^ 2 *
      (((clData E γ Y (Z, s₀) ν).y z / (clData E γ Y (Z, s₀) ν).y x : ℝ) : ℂ) := rfl
  have h1 : ‖((Y ^ 2 * remVar γ s₀ : ℝ) : ℂ)‖ = Y ^ 2 * remVar γ s₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_pos (pow_pos hY 2) hβ).le]
  have h2 : ‖((Y⁻¹ : ℝ) : ℂ)‖ = Y⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hY.le)]
  have h3 : ‖(((clData E γ Y (Z, s₀) ν).y z / (clData E γ Y (Z, s₀) ν).y x : ℝ) : ℂ)‖
      = (clData E γ Y (Z, s₀) ν).y z / (clData E γ Y (Z, s₀) ν).y x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_pos (hy z) (hy x)).le]
  rw [hQ, norm_mul, norm_mul, norm_pow, norm_mul, h1, h2, h3]
  have hY0 := hY.ne'
  field_simp

/-! ### The start -/

/-- The estimates in `𝔪` that the start reads hold for all large `𝔪`. -/
private theorem displacementStart_large (c₀ C₀ Ab B κ : ℝ) (N : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hB : 0 ≤ B) (hκ : 0 < κ) (hN : 1 ≤ N) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → 1 ≤ 𝔪 ∧ 1 ≤ Real.log 𝔪 ∧
      C₀ * (2 + Real.log 𝔪) ≤ 𝔪 ^ (1 / 2 : ℝ) ∧
      𝔪 ^ (-(100 * (dExp / Ab))) ≤ κ / (2 * N ^ 400) ∧
      96 / c₀ ^ 2 * 𝔪 ^ (402 * B + 2) *
          Real.exp (-(𝔪 ^ (dExp / (4 * Ab)) / (16 * Real.sqrt (C₀ * (2 + Real.log 𝔪)))))
        ≤ κ / (2 * N ^ 400) := by
  have hAb0 : 0 < Ab := by linarith
  have hd : 0 < dExp := by norm_num [dExp]
  have hK : 0 ≤ 402 * B + 2 := by linarith
  have hN0 : 0 < N := by linarith
  have htarget : 0 < κ / (2 * N ^ 400) := div_pos hκ (mul_pos two_pos (pow_pos hN0 _))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log (96 / c₀ ^ 2) - Real.log (κ / (2 * N ^ 400)) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 48 * Real.sqrt C₀ * (402 * B + 2 + |M|) + 1 := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    have h1 : 0 ≤ 48 * Real.sqrt C₀ * (402 * B + 2 + |M|) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (add_nonneg hK (abs_nonneg _))
    rw [hQ]
    linarith
  have hE1 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have hE2 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ 1 / (3 * C₀) * ‖x ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num)).bound (by positivity)
  have hE3 : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-(100 * (dExp / Ab))) ≤ κ / (2 * N ^ 400) :=
    (tendsto_rpow_neg_atTop (by positivity)).eventually_le_const htarget
  have hδ : 0 < dExp / (4 * Ab) := by positivity
  have hE4 : ∀ᶠ x : ℝ in Filter.atTop,
      ‖Real.log x‖ ≤ 1 / Real.sqrt Q * ‖x ^ (dExp / (4 * Ab) / 2)‖ :=
    (isLittleO_log_rpow_atTop (by positivity)).bound
      (div_pos one_pos (Real.sqrt_pos.2 hQ0))
  obtain ⟨𝔪₀, h⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_ge_atTop (1 : ℝ)).and (hE1.and (hE2.and (hE3.and hE4))))
  refine ⟨𝔪₀, fun 𝔪 h𝔪 => ?_⟩
  obtain ⟨h1, hL, h2, h3, h4⟩ := h 𝔪 h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have hL0 : 0 ≤ Real.log 𝔪 := by linarith
  refine ⟨h1, hL, ?_, h3, ?_⟩
  · rw [Real.norm_of_nonneg hL0, Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)] at h2
    have h5 : C₀ * (2 + Real.log 𝔪) ≤ C₀ * (3 * Real.log 𝔪) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    have h6 : C₀ * (3 * Real.log 𝔪) ≤ C₀ * (3 * (1 / (3 * C₀) * 𝔪 ^ (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) hC₀.le
    refine h5.trans (h6.trans_eq ?_)
    have := hC₀.ne'
    field_simp
  · rw [Real.norm_of_nonneg hL0, Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)] at h4
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 𝔪 ^ (dExp / (4 * Ab)) /
        (16 * Real.sqrt (C₀ * (2 + Real.log 𝔪))) := ⟨_, rfl⟩
    have hrt : 0 < Real.sqrt (C₀ * (2 + Real.log 𝔪)) :=
      Real.sqrt_pos.2 (mul_pos hC₀ (by linarith))
    have hQL : Q * Real.log 𝔪 ^ 2 ≤ 𝔪 ^ (dExp / (4 * Ab)) := by
      have h5 : Real.log 𝔪 ^ 2 ≤ (1 / Real.sqrt Q * 𝔪 ^ (dExp / (4 * Ab) / 2)) ^ 2 :=
        pow_le_pow_left₀ hL0 h4 2
      have h6 : (𝔪 ^ (dExp / (4 * Ab) / 2)) ^ 2 = 𝔪 ^ (dExp / (4 * Ab)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        congr 1
        push_cast
        ring
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hQ0.le, h6] at h5
      have h7 := mul_le_mul_of_nonneg_left h5 hQ0.le
      refine h7.trans_eq ?_
      have := hQ0.ne'
      field_simp
    have hsq : Real.sqrt (C₀ * (2 + Real.log 𝔪)) ≤ Real.sqrt C₀ * (3 * Real.log 𝔪) := by
      rw [Real.sqrt_mul hC₀.le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h5 : Real.sqrt (2 + Real.log 𝔪) ≤ 2 + Real.log 𝔪 := by
        refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
        nlinarith
      linarith
    have hKM : (402 * B + 2) * Real.log 𝔪 + M ≤ T := by
      rw [hT, le_div_iff₀ (by positivity)]
      have h5 : (402 * B + 2) * Real.log 𝔪 + M ≤ (402 * B + 2 + |M|) * Real.log 𝔪 := by
        have h6 : |M| * 1 ≤ |M| * Real.log 𝔪 := mul_le_mul_of_nonneg_left hL (abs_nonneg _)
        have h7 : M ≤ |M| := le_abs_self _
        nlinarith
      have hKM0 : 0 ≤ 402 * B + 2 + |M| := add_nonneg hK (abs_nonneg _)
      have h8 := mul_le_mul h5 (mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 16 by norm_num))
        (mul_nonneg (by norm_num) hrt.le) (mul_nonneg hKM0 hL0)
      refine h8.trans (le_trans ?_ hQL)
      have h9 : (402 * B + 2 + |M|) * Real.log 𝔪 * (16 * (Real.sqrt C₀ * (3 * Real.log 𝔪)))
          = (48 * Real.sqrt C₀ * (402 * B + 2 + |M|)) * Real.log 𝔪 ^ 2 := by ring
      rw [h9]
      exact mul_le_mul_of_nonneg_right (by rw [hQ]; linarith) (sq_nonneg _)
    have hc : 0 < 96 / c₀ ^ 2 := div_pos (by norm_num) (pow_pos hc₀ 2)
    have e : 96 / c₀ ^ 2 * 𝔪 ^ (402 * B + 2) * Real.exp (-T)
        = Real.exp (Real.log (96 / c₀ ^ 2) + (402 * B + 2) * Real.log 𝔪 - T) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hc,
        Real.rpow_def_of_pos h0, mul_comm (402 * B + 2)]
    rw [← hT, e, ← Real.exp_log htarget]
    refine Real.exp_le_exp.2 ?_
    rw [hM] at hKM
    linarith

/-- §14.4 and the beginning of §14.5 of Proposition 8 [wa:prop], before the first correction: at
`s₀ = d log 𝔟`, for every real potential `Z` and every positive root of the hopping matrix with
`1/2 ≤ y ≤ 3/2`, the moments `V_j(x) = ∑_z (𝒫^j)_xz r_xz^{400}`, `1 ≤ j ≤ n₀`, are at most `κ` for
`𝔪` large depending on `κ, n₀, A_b, B₀` and the bounds of `Y`. -/
theorem displacementStart_start (c₀ C₀ Ab B₀ κ : ℝ) (n₀ : ℕ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hκ : 0 < κ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E Y : ℝ, c₀ ≤ Y → Y ≤ C₀ * (2 + Real.log 𝔪) →
    let s₀ := dExp * Real.log 𝔟
    ∀ (Z : Site l → ℝ) (ν : Site l → ℂ),
      IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s₀) ν →
      let d := clData E (1 / 𝔪) Y (Z, s₀) ν
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) →
    ∀ j : ℕ, 1 ≤ j → j ≤ n₀ → ∀ x,
      ∑ z, (pKer d ^ j) x z * rDist d (capLen 𝔟 s₀ s₀) x z ^ (400 : ℕ) ≤ κ := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = max (n₀ : ℝ) 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max (B₀ + 1) 0 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := hN ▸ le_max_right _ _
  have hB0 : 0 ≤ B := hB ▸ le_max_right _ _
  obtain ⟨𝔪₀, hlarge⟩ := displacementStart_large c₀ C₀ Ab B κ N hc₀ hC₀ hAb hB0 hκ hN1
  refine ⟨𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl E Y hcY hYC s₀ Z ν hν d hy j hj1 hjn x
  obtain ⟨h1𝔪, hL, hC𝔪, htail, hout⟩ := hlarge 𝔪 h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have hAb0 : 0 < Ab := by linarith
  have hd : 0 < dExp := by norm_num [dExp]
  have hY0 : 0 < Y := hc₀.trans_le hcY
  -- the size `D = 𝔟^d` of the length factor
  have h1𝔟 : 1 ≤ 𝔟 := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : 𝔟 ^ Ab ≤ 1 := Real.rpow_le_one h𝔟0.le hcon.le hAb0.le
    have h2 : 𝔪 ≤ 1 := h𝔪𝔟.trans h1
    have h3 : 𝔪 = 1 := le_antisymm h2 h1𝔪
    rw [h3, Real.log_one] at hL
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 𝔟 ^ dExp := ⟨_, rfl⟩
  have h1D : 1 ≤ D := hD ▸ Real.one_le_rpow h1𝔟 hd.le
  have hD0 : 0 < D := by linarith
  have hD2 : D ≤ 2 * 𝔪 := by
    have h2 : (1 : ℝ) ≤ 2 * 𝔪 := by linarith
    calc D ≤ (2 * 𝔪) ^ dExp := hD ▸ Real.rpow_le_rpow h𝔟0.le h𝔟2 hd.le
      _ ≤ (2 * 𝔪) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 (by norm_num [dExp])
      _ = 2 * 𝔪 := Real.rpow_one _
  have hDlow : 𝔪 ^ (dExp / Ab) ≤ D := by
    have h1 : 𝔪 ^ Ab⁻¹ ≤ 𝔟 := by
      have h := Real.rpow_le_rpow h0.le h𝔪𝔟 (inv_nonneg.2 hAb0.le)
      rwa [Real.rpow_rpow_inv h𝔟0.le hAb0.ne'] at h
    rw [hD, div_eq_inv_mul, Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg h0.le _) h1 hd.le
  obtain ⟨βp, hβp⟩ : ∃ βp : ℝ, βp = remVar (1 / 𝔪) s₀ := ⟨_, rfl⟩
  have hβpD : βp = D⁻¹ / 𝔪 := by
    have e : Real.exp (-s₀) = D⁻¹ := by
      rw [Real.exp_neg, hD, Real.rpow_def_of_pos h𝔟0]
      change (Real.exp (dExp * Real.log 𝔟))⁻¹ = (Real.exp (Real.log 𝔟 * dExp))⁻¹
      rw [mul_comm]
    rw [hβp, remVar, e]
    ring
  have hβp0 : 0 < βp := by rw [hβpD]; positivity
  have hR : capLen 𝔟 s₀ s₀ = D := by
    unfold capLen
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, ← hD, max_eq_right h1D]
  have hYhalf : Y ≤ 𝔪 ^ (1 / 2 : ℝ) := hYC.trans hC𝔪
  have hYsq : Y ^ 2 ≤ 𝔪 := by
    have e : (𝔪 ^ (1 / 2 : ℝ)) ^ 2 = 𝔪 := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h0.le]
    exact (pow_le_pow_left₀ hY0.le hYhalf 2).trans_eq e
  have hYm : Y ≤ 𝔪 := by
    refine hYhalf.trans ?_
    calc 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1𝔪 (by norm_num)
      _ = 𝔪 := Real.rpow_one _
  have hroot : RootState d :=
    displacementStart_root E (1 / 𝔪) Y s₀ (one_div_pos.2 h0) hY0 Z ν hν
  obtain ⟨hPnn, hProw, -, -, -, -, -⟩ := field_markov d hroot
  have hMst : pKer d ∈ rowStochastic ℝ (Site l) :=
    mem_rowStochastic_iff_sum.2 ⟨fun i k => hPnn i k, fun i => hProw i⟩
  have hdh : d.h = Y ^ 3 * D⁻¹ / 𝔪 ^ 2 := by
    change Y ^ 2 * remVar (1 / 𝔪) s₀ / (1 / (1 / 𝔪 * Y)) = _
    rw [← hβp, hβpD]
    have := h0.ne'
    have := hD0.ne'
    have := hY0.ne'
    field_simp
  have hh1 : d.h ≤ 1 := by
    rw [hdh, div_le_one (by positivity)]
    have h1 : Y ^ 3 ≤ 𝔪 ^ 2 := by
      rw [pow_succ, sq 𝔪]
      exact mul_le_mul hYsq hYm hY0.le h0.le
    calc Y ^ 3 * D⁻¹ ≤ Y ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ h1D) (by positivity)
      _ = Y ^ 3 := mul_one _
      _ ≤ 𝔪 ^ 2 := h1
  -- the threshold `τ = D^{-1/4}` for the scaled distance
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = D⁻¹ ^ (((4 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ Real.rpow_pos_of_pos (inv_pos.2 hD0) _
  have hτ4 : τ ^ 4 = D⁻¹ := hτ ▸ Real.rpow_inv_natCast_pow (inv_nonneg.2 hD0.le) (by norm_num)
  have hsqrth : Real.sqrt d.h = Y * Real.sqrt Y * τ ^ 2 / 𝔪 := by
    have e : d.h = (Y * Real.sqrt Y * τ ^ 2 / 𝔪) ^ 2 := by
      rw [hdh, ← hτ4, div_pow, mul_pow, mul_pow, Real.sq_sqrt hY0.le]
      ring
    rw [e, Real.sqrt_sq (by positivity)]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 𝔪 ^ (dExp / (4 * Ab)) /
      (16 * Real.sqrt (C₀ * (2 + Real.log 𝔪))) := ⟨_, rfl⟩
  have hTτ : T ≤ 1 / (16 * Real.sqrt Y * τ) := by
    have h1 : τ ≤ (𝔪 ^ (dExp / (4 * Ab)))⁻¹ := by
      refine (pow_le_pow_iff_left₀ hτ0.le (by positivity) (show (4 : ℕ) ≠ 0 by norm_num)).1 ?_
      rw [hτ4, inv_pow]
      refine inv_anti₀ (pow_pos (Real.rpow_pos_of_pos h0 _) 4) ?_
      have e : (𝔪 ^ (dExp / (4 * Ab))) ^ 4 = 𝔪 ^ (dExp / Ab) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        congr 1
        push_cast
        ring
      rw [e]
      exact hDlow
    have h2 : Real.sqrt Y ≤ Real.sqrt (C₀ * (2 + Real.log 𝔪)) := Real.sqrt_le_sqrt hYC
    have hm' : 0 < 𝔪 ^ (dExp / (4 * Ab)) := Real.rpow_pos_of_pos h0 _
    have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
    have h3 : 𝔪 ^ (dExp / (4 * Ab)) ≤ τ⁻¹ := by
      rw [← inv_inv (𝔪 ^ (dExp / (4 * Ab)))]
      exact inv_anti₀ hτ0 h1
    have e : 1 / (16 * Real.sqrt Y * τ) = τ⁻¹ / (16 * Real.sqrt Y) := by
      have := hτ0.ne'
      have := hsY.ne'
      field_simp
    rw [hT, e]
    exact div_le_div₀ (inv_nonneg.2 hτ0.le) h3 (mul_pos (by norm_num) hsY)
      (mul_le_mul_of_nonneg_left h2 (by norm_num))
  -- the Combes–Thomas height
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = βp * Y / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by
    have h1 : βp ≤ 1 / 𝔪 := by
      rw [hβpD]
      exact div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ h1D) h0.le
    have h2 : βp * Y ≤ 1 / 𝔪 * 𝔪 := mul_le_mul h1 hYm hY0.le (by positivity)
    rw [one_div_mul_cancel h0.ne'] at h2
    rw [ha]
    linarith
  have hνim : ∀ u, a ≤ βp * (ν u).im := by
    intro u
    have h1 : 1 / 2 ≤ (ν u).im / Y := by
      have h := (hy u).1
      change 1 / 2 ≤ (ν u / (Y : ℂ)).im at h
      rwa [Complex.div_ofReal_im] at h
    rw [le_div_iff₀ hY0] at h1
    rw [ha, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hβp0.le
  have hdet : IsUnit (fieldPencil (respHam Z) E βp ν).det := hβp ▸ hν.1
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 48 * 𝔪 * D / Y ^ 2 * Real.exp (-T) * (l : ℝ) ^ 400 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  -- each entry of the first moment
  have hterm : ∀ x z, d.P x z * rDist d D x z ^ 400 ≤ d.P x z * D⁻¹ ^ 100 + W := by
    intro x z
    have hr0 : 0 ≤ rDist d D x z := displacementStart_rNonneg d hD0.le x z
    by_cases hcase : rDist d D x z ≤ τ
    · have h1 : rDist d D x z ^ 400 ≤ D⁻¹ ^ 100 := by
        rw [← hτ4, ← pow_mul]
        exact pow_le_pow_left₀ hr0 hcase 400
      exact (mul_le_mul_of_nonneg_left h1 (hPnn x z)).trans (le_add_of_nonneg_right hW0)
    · rw [not_le] at hcase
      have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
      have hdist : (0 : ℝ) ≤ torusDist x z := Nat.cast_nonneg _
      have hreq : rDist d D x z = (torusDist x z : ℝ) * Real.sqrt d.h / D := rfl
      have hfar : 1 / (16 * Real.sqrt Y * τ) ≤ a / 8 * (torusDist z x : ℝ) := by
        have hc : τ * D < (torusDist x z : ℝ) * (Y * Real.sqrt Y * τ ^ 2 / 𝔪) := by
          rwa [hreq, lt_div_iff₀ hD0, hsqrth] at hcase
        rw [displacementStart_distComm z x, ha, hβpD, div_le_iff₀ (by positivity)]
        have h2 : τ * D * 𝔪 < (torusDist x z : ℝ) * (Y * Real.sqrt Y * τ ^ 2) := by
          have h := mul_lt_mul_of_pos_right hc h0
          have e : (torusDist x z : ℝ) * (Y * Real.sqrt Y * τ ^ 2 / 𝔪) * 𝔪
              = (torusDist x z : ℝ) * (Y * Real.sqrt Y * τ ^ 2) := by
            have := h0.ne'
            field_simp
          rwa [e] at h
        have e : D⁻¹ / 𝔪 * Y / 2 / 8 * (torusDist x z : ℝ) * (16 * Real.sqrt Y * τ)
            = ((torusDist x z : ℝ) * (Y * Real.sqrt Y * τ ^ 2)) / (τ * D * 𝔪) := by
          have := h0.ne'
          have := hD0.ne'
          have := hτ0.ne'
          field_simp
          ring
        rw [e, le_div_iff₀ (by positivity), one_mul]
        exact h2.le
      have hres : ‖(fieldPencil (respHam Z) E βp ν)⁻¹ x z‖ ≤
          2 / a * Real.exp (-(a / 16 * (torusDist z x : ℝ))) := by
        rw [root_resolvent_symm (gen_herm Z) (gen_real Z) hdet]
        exact displacementStart_resolvent Z E βp a ha0 ha1 ν hνim hdet x z
      have hsq : ‖(fieldPencil (respHam Z) E βp ν)⁻¹ x z‖ ^ 2 ≤
          4 / a ^ 2 * Real.exp (-T) := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hres 2
        rw [mul_pow, div_pow, ← Real.exp_natCast_mul] at h
        refine h.trans ?_
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h2 := hTτ.trans hfar
        push_cast
        linarith
      have hyr : d.y z / d.y x ≤ 3 := by
        rw [div_le_iff₀ (by linarith [(hy x).1])]
        linarith [(hy z).2, (hy x).1]
      have hyr0 : 0 ≤ d.y z / d.y x :=
        div_nonneg (by linarith [(hy z).1]) (by linarith [(hy x).1])
      have hP : d.P x z ≤ 48 * 𝔪 * D / Y ^ 2 * Real.exp (-T) := by
        have e : d.P x z = βp * ‖(fieldPencil (respHam Z) E βp ν)⁻¹ x z‖ ^ 2 *
            (d.y z / d.y x) := by
          rw [hβp]
          exact displacementStart_entry E (1 / 𝔪) Y s₀ (one_div_pos.2 h0) hY0 Z ν hν x z
        rw [e]
        have h := mul_le_mul (mul_le_mul_of_nonneg_left hsq hβp0.le) hyr hyr0 (by positivity)
        refine h.trans_eq ?_
        rw [ha, hβpD]
        have := h0.ne'
        have := hD0.ne'
        have := hY0.ne'
        field_simp
        ring
      have hrl : rDist d D x z ^ 400 ≤ (l : ℝ) ^ 400 := by
        refine pow_le_pow_left₀ hr0 ?_ 400
        rw [hreq, div_le_iff₀ hD0]
        have h1 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.2 hh1
        have h2 : (torusDist x z : ℝ) ≤ l := by exact_mod_cast displacementStart_distLe x z
        calc (torusDist x z : ℝ) * Real.sqrt d.h ≤ (l : ℝ) * 1 :=
              mul_le_mul h2 h1 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
          _ ≤ (l : ℝ) * D := mul_le_mul_of_nonneg_left h1D (Nat.cast_nonneg _)
      have h := mul_le_mul hP hrl (pow_nonneg hr0 _) (by positivity)
      rw [← hW] at h
      exact h.trans (le_add_of_nonneg_left (mul_nonneg (hPnn x z) (by positivity)))
  -- the first moment
  have htau : D⁻¹ ^ 100 ≤ κ / (2 * N ^ 400) := by
    have h1 : D⁻¹ ≤ (𝔪 ^ (dExp / Ab))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos h0 _) hDlow
    refine (pow_le_pow_left₀ (inv_nonneg.2 hD0.le) h1 100).trans ?_
    have e : ((𝔪 ^ (dExp / Ab))⁻¹) ^ 100 = 𝔪 ^ (-(100 * (dExp / Ab))) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, Real.rpow_neg h0.le]
      congr 2
      push_cast
      ring
    rw [e]
    exact htail
  have hsumW : (Fintype.card (Site l) : ℝ) * W ≤ κ / (2 * N ^ 400) := by
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    have hlB : (l : ℝ) ≤ 𝔪 ^ B :=
      hl.trans (Real.rpow_le_rpow_of_exponent_le h1𝔪 (hB ▸ le_max_left _ _))
    have hl402 : (l : ℝ) ^ 402 ≤ 𝔪 ^ (402 * B) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hlB 402).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, mul_comm B]
      norm_num only
    have hpre : 48 * 𝔪 * D / Y ^ 2 ≤ 96 * 𝔪 ^ 2 / c₀ ^ 2 := by
      have h1 : 48 * 𝔪 * D ≤ 96 * 𝔪 ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ 48 * 𝔪 by positivity)
        exact h.trans_eq (by ring)
      exact div_le_div₀ (by positivity) h1 (pow_pos hc₀ 2) (pow_le_pow_left₀ hc₀.le hcY 2)
    have e : (Fintype.card (Site l) : ℝ) * W
        = 48 * 𝔪 * D / Y ^ 2 * (l : ℝ) ^ 402 * Real.exp (-T) := by
      rw [hcard, hW, show (402 : ℕ) = 2 + 400 from rfl, pow_add (l : ℝ) 2 400]
      ring
    have h2 : 𝔪 ^ (402 * B + 2) = 𝔪 ^ 2 * 𝔪 ^ (402 * B) := by
      rw [Real.rpow_add h0, mul_comm, Real.rpow_two]
    rw [e]
    have h3 : 48 * 𝔪 * D / Y ^ 2 * (l : ℝ) ^ 402 * Real.exp (-T)
        ≤ 96 * 𝔪 ^ 2 / c₀ ^ 2 * 𝔪 ^ (402 * B) * Real.exp (-T) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hpre hl402 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity))
        (Real.exp_pos _).le
    refine h3.trans (le_trans (le_of_eq ?_) (hT ▸ hout))
    rw [h2]
    ring
  have hV1 : ∀ x, ∑ z, pKer d x z * rDist d D x z ^ (399 + 1) ≤ κ / N ^ 400 := by
    intro x
    have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hterm x z
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hProw x, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h
    have e : κ / N ^ 400 = κ / (2 * N ^ 400) + κ / (2 * N ^ 400) := by
      field_simp
      ring
    rw [e]
    exact h.trans (add_le_add htau hsumW)
  have hmom := displacementStart_powMoment (pKer d) (rDist d D)
    (displacementStart_rNonneg d hD0.le) (displacementStart_rTri d hD0.le) hMst 399
    (κ / N ^ 400) hV1 j hj1 x
  rw [hR]
  refine hmom.trans ?_
  have hjN : (j : ℝ) ≤ N := by
    rw [hN]
    exact le_max_of_le_left (by exact_mod_cast hjn)
  have hN400 : 0 < N ^ 400 := pow_pos (by linarith) _
  calc (j : ℝ) ^ (399 + 1) * (κ / N ^ 400) ≤ N ^ 400 * (κ / N ^ 400) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hjN _)
          (div_nonneg hκ.le hN400.le)
    _ = κ := mul_div_cancel₀ κ hN400.ne'

/-! ### The joins -/

/-- `(1 + r)^n` is bounded by a multiple of the stretched exponential `exp(q r^b)`. -/
private theorem displacementStart_expBound (n : ℕ) {q b : ℝ} (hq : 0 < q) (hb : 0 < b) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ n ≤ A * Real.exp (q * r ^ b) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (n : ℝ) ≤ k * b := by
    refine ⟨⌈(n : ℝ) / b⌉₊, ?_⟩
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil ((n : ℝ) / b)) hb.le
    rwa [div_mul_cancel₀ _ hb.ne'] at h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (k.factorial : ℝ) / q ^ k := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨2 ^ n * (1 + c), one_le_mul_of_one_le_of_one_le h2n (by linarith), fun r hr => ?_⟩
  have hexp : (1 : ℝ) ≤ Real.exp (q * r ^ b) :=
    Real.one_le_exp (mul_nonneg hq.le (Real.rpow_nonneg hr _))
  by_cases h1 : r ≤ 1
  · calc (1 + r) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ 2 ^ n * (1 + c) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ 2 ^ n * (1 + c) * Real.exp (q * r ^ b) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) (by linarith)) hexp
  · rw [not_le] at h1
    have h2 : r ^ n ≤ c * Real.exp (q * r ^ b) := by
      have h3 : r ^ n ≤ (r ^ b) ^ k := by
        rw [← Real.rpow_natCast r n, ← Real.rpow_natCast (r ^ b) k, ← Real.rpow_mul hr,
          mul_comm b]
        exact Real.rpow_le_rpow_of_exponent_le h1.le hk
      have h4 := Real.pow_div_factorial_le_exp (q * r ^ b)
        (mul_nonneg hq.le (Real.rpow_nonneg hr _)) k
      have h5 : (r ^ b) ^ k ≤ c * Real.exp (q * r ^ b) := by
        rw [div_le_iff₀ (by positivity), mul_pow] at h4
        rw [hc, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hq _), mul_comm ((r ^ b) ^ k),
          mul_comm (k.factorial : ℝ)]
        exact h4
      exact h3.trans h5
    calc (1 + r) ^ n ≤ (2 * r) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * r ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (c * Real.exp (q * r ^ b)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 ^ n * ((1 + c) * Real.exp (q * r ^ b)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (by positivity)
      _ = 2 ^ n * (1 + c) * Real.exp (q * r ^ b) := (mul_assoc _ _ _).symm

/-- The weighted row norm `sup_x ∑_z (1 + r_xz)^n |T_xz|` is submultiplicative for a distance
`r`. -/
private theorem displacementStart_rowMul {l : ℕ} [NeZero l] (n : ℕ) (r : Site l → Site l → ℝ)
    (hr0 : ∀ x z, 0 ≤ r x z) (htri : ∀ x u z, r x z ≤ r x u + r u z)
    (S T : Matrix (Site l) (Site l) ℝ) (a t : ℝ) (ht : 0 ≤ t)
    (hS : ∀ x, ∑ z, (1 + r x z) ^ n * |S x z| ≤ a)
    (hT : ∀ x, ∑ z, (1 + r x z) ^ n * |T x z| ≤ t) (x : Site l) :
    ∑ z, (1 + r x z) ^ n * |(S * T) x z| ≤ a * t := by
  have h1 : ∀ u z, (1 + r x z) ^ n ≤ (1 + r x u) ^ n * (1 + r u z) ^ n := by
    intro u z
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by linarith [hr0 x z]) ?_ n
    nlinarith [htri x u z, mul_nonneg (hr0 x u) (hr0 u z)]
  have h2 : ∀ z, (1 + r x z) ^ n * |(S * T) x z| ≤
      ∑ u, ((1 + r x u) ^ n * |S x u|) * ((1 + r u z) ^ n * |T u z|) := by
    intro z
    have h3 : |(S * T) x z| ≤ ∑ u, |S x u| * |T u z| := by
      rw [Matrix.mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun u _ => abs_mul _ _)
    refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg (by linarith [hr0 x z]) _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    refine (mul_le_mul_of_nonneg_right (h1 u z)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun z _ => h2 z).trans ?_
  rw [Finset.sum_comm]
  have h4 : ∀ u, ∑ z, ((1 + r x u) ^ n * |S x u|) * ((1 + r u z) ^ n * |T u z|)
      ≤ ((1 + r x u) ^ n * |S x u|) * t := by
    intro u
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hT u)
      (mul_nonneg (pow_nonneg (by linarith [hr0 x u]) _) (abs_nonneg _))
  refine (Finset.sum_le_sum fun u _ => h4 u).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hS x) ht

/-- The weighted row norm of the difference of the `j`-th powers, by telescoping one factor at a
time. -/
private theorem displacementStart_powDiff {l : ℕ} [NeZero l] (n : ℕ) (r : Site l → Site l → ℝ)
    (hr0 : ∀ x z, 0 ≤ r x z) (hrr : ∀ x, r x x = 0) (htri : ∀ x u z, r x z ≤ r x u + r u z)
    (K K' : Matrix (Site l) (Site l) ℝ) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hK : ∀ x, ∑ z, (1 + r x z) ^ n * |K x z| ≤ M)
    (hK' : ∀ x, ∑ z, (1 + r x z) ^ n * |K' x z| ≤ M)
    (hdiff : ∀ x, ∑ z, (1 + r x z) ^ n * |(K' - K) x z| ≤ δ) (j : ℕ) :
    (∀ x, ∑ z, (1 + r x z) ^ n * |(K' ^ j) x z| ≤ M ^ j) ∧
      ∀ x, ∑ z, (1 + r x z) ^ n * |(K' ^ j - K ^ j) x z| ≤ (j : ℝ) * M ^ (j - 1) * δ := by
  induction j with
  | zero =>
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h : ∀ z, (1 + r x z) ^ n * |(1 : Matrix (Site l) (Site l) ℝ) x z|
          = if x = z then 1 else 0 := by
        intro z
        rw [Matrix.one_apply]
        split_ifs with h
        · subst h
          rw [hrr, add_zero, one_pow, abs_one, one_mul]
        · rw [abs_zero, mul_zero]
      simp only [pow_zero]
      rw [Finset.sum_congr rfl fun z _ => h z]
      simp
    · simp
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [pow_succ' K' j, pow_succ' M j]
      exact displacementStart_rowMul n r hr0 htri K' (K' ^ j) M (M ^ j) (pow_nonneg hM _) hK' ih1 x
    · have e : K' ^ (j + 1) - K ^ (j + 1) = (K' - K) * K' ^ j + K * (K' ^ j - K ^ j) := by
        rw [pow_succ' K' j, pow_succ' K j, sub_mul, mul_sub]
        abel
      have h1 := displacementStart_rowMul n r hr0 htri (K' - K) (K' ^ j) δ (M ^ j)
        (pow_nonneg hM _) hdiff ih1 x
      have h2 := displacementStart_rowMul n r hr0 htri K (K' ^ j - K ^ j) M
        ((j : ℝ) * M ^ (j - 1) * δ)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM _)) hδ) hK ih2 x
      have hz : ∀ z, (1 + r x z) ^ n * |(K' ^ (j + 1) - K ^ (j + 1)) x z| ≤
          (1 + r x z) ^ n * |((K' - K) * K' ^ j) x z|
            + (1 + r x z) ^ n * |(K * (K' ^ j - K ^ j)) x z| := by
        intro z
        rw [← mul_add, e, Matrix.add_apply]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _)
          (pow_nonneg (by linarith [hr0 x z]) _)
      refine (Finset.sum_le_sum fun z _ => hz z).trans ?_
      rw [Finset.sum_add_distrib]
      refine (add_le_add h1 h2).trans_eq ?_
      have e2 : M * ((j : ℝ) * M ^ (j - 1) * δ) = (j : ℝ) * M ^ j * δ := by
        cases j with
        | zero => simp
        | succ i =>
          rw [Nat.add_sub_cancel, pow_succ' M i]
          ring
      rw [e2, Nat.add_sub_cancel]
      push_cast
      ring

/-- `‖x‖_{2,c} = (∑ |x|²)^{1/2}`. -/
private theorem displacementStart_w2 {l : ℕ} [NeZero l] (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]

/-- `𝒫_xz = |Y_x(z)|²` for a symmetric `C` and positive masses. -/
private theorem displacementStart_colSq {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m)
    (hmass : ∀ x, 0 < d.mass x) (hC : ∀ x z, d.C z x = d.C x z) (x z : Site l) :
    ‖colY d x z‖ ^ 2 = d.P x z := by
  have h1 : 0 ≤ d.m * d.mass x := (mul_pos hm (hmass x)).le
  have hz : d.mass z ≠ 0 := (hmass z).ne'
  unfold colY RespData.P RespData.D
  rw [norm_div, div_pow, hC x z, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h1]
  field_simp

/-- The set weight acts on a column by the factor `exp(q r_zx^b)`. -/
private theorem displacementStart_weight {l : ℕ} [NeZero l] (d : RespData l) (q b R : ℝ)
    (x z : Site l) (v : Site l → ℂ) :
    (setWeight d q b R {x} *ᵥ v) z = ((Real.exp (q * rDist d R z x ^ b) : ℝ) : ℂ) * v z := by
  have h : Stage.rhoSet d z {x} / R = rDist d R z x := by simp [Stage.rhoSet, rDist]
  rw [setWeight, mulVec_diagonal, h]

/-- The join bound for the moment of order `p`, `p` a variable. -/
private theorem displacementStart_joinPow (p n₀ : ℕ) (KW q b : ℝ) (hq : 0 < q) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (ξ R : ℝ),
    0 < d.m → 0 < d.h → d'.m = d.m → d'.β = d.β → 1 ≤ R → ξ ≤ 1 →
    (∀ x, 0 < d.mass x) → (∀ x, 0 < d'.mass x) →
    (∀ x z, d.C z x = d.C x z) → (∀ x z, d'.C z x = d'.C x z) →
    (∀ x, ∑ z, d.P x z = 1) → (∀ x, ∑ z, d'.P x z = 1) →
    (∀ x, ∑ z, (1 + rDist d R x z) ^ p * d.P x z ≤ KW) →
    (∀ x, wNorm 2 d.mass (setWeight d q b R {x} *ᵥ (colY d' x - colY d x)) ≤ ξ) →
    ∀ j ≤ n₀, ∀ x, ∑ z, (pKer d' ^ j) x z * rDist d' R x z ^ p ≤
      (∑ z, (pKer d ^ j) x z * rDist d R x z ^ p) + C * ξ := by
  obtain ⟨A, hA1, hA⟩ := displacementStart_expBound p hq hb
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |KW| + 3 * A := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    have := abs_nonneg KW
    rw [hM]
    linarith
  have hM0 : 0 ≤ M := by linarith
  refine ⟨3 * A * ((n₀ : ℝ) + 1) * M ^ n₀,
    mul_pos (mul_pos (by linarith) (by positivity)) (pow_pos (by linarith) _), ?_⟩
  intro l _ d d' ξ R hm hh hm' hβ' hR hξ1 hmass hmass' hC hC' hP hP' hKW hcol j hj x
  have hR0 : 0 ≤ R := by linarith
  have hhh : d'.h = d.h := by
    unfold RespData.h
    rw [hm', hβ']
  have hr : ∀ x z, rDist d' R x z = rDist d R x z := fun x z => by
    unfold rDist RespData.rho
    rw [hhh]
  have hr0 : ∀ x z, 0 ≤ rDist d R x z := displacementStart_rNonneg d hR0
  have hsq : ∀ x z, ‖colY d x z‖ ^ 2 = d.P x z := displacementStart_colSq d hm hmass hC
  have hsq' : ∀ x z, ‖colY d' x z‖ ^ 2 = d'.P x z :=
    displacementStart_colSq d' (hm'.symm ▸ hm) hmass' hC'
  have hPnn : ∀ x z, 0 ≤ d.P x z := fun x z => hsq x z ▸ sq_nonneg _
  have hPnn' : ∀ x z, 0 ≤ d'.P x z := fun x z => hsq' x z ▸ sq_nonneg _
  have hξ0 : 0 ≤ ξ := by
    refine le_trans ?_ (hcol x)
    rw [displacementStart_w2]
    exact Real.sqrt_nonneg _
  -- the weighted change of the rows of `𝒫`
  have hrow : ∀ x, ∑ z, (1 + rDist d R x z) ^ p * |d'.P x z - d.P x z| ≤ 3 * A * ξ := by
    intro x
    obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ, w = fun z => Real.exp (q * rDist d R x z ^ b) := ⟨_, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : Site l → ℝ, δ = fun z => ‖colY d' x z - colY d x z‖ := ⟨_, rfl⟩
    have hw1 : ∀ z, 1 ≤ w z := fun z => by
      rw [hw]
      exact Real.one_le_exp (mul_nonneg hq.le (Real.rpow_nonneg (hr0 x z) _))
    have hw0 : ∀ z, 0 ≤ w z := fun z => zero_le_one.trans (hw1 z)
    have hδ0 : ∀ z, 0 ≤ δ z := fun z => by rw [hδ]; exact norm_nonneg _
    have hwδ : ∑ z, (w z * δ z) ^ 2 ≤ ξ ^ 2 := by
      have h := hcol x
      rw [displacementStart_w2] at h
      have hz : ∀ z, ‖(setWeight d q b R {x} *ᵥ (colY d' x - colY d x)) z‖ = w z * δ z := by
        intro z
        rw [displacementStart_weight, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Pi.sub_apply, hw, hδ,
          displacementStart_rComm d R z x]
      simp only [hz] at h
      exact (Real.sqrt_le_left hξ0).1 h
    have hY2 : ∑ z, ‖colY d x z‖ ^ 2 = 1 := by
      simp only [hsq]
      exact hP x
    have hterm : ∀ z, (1 + rDist d R x z) ^ p * |d'.P x z - d.P x z|
        ≤ 2 * A * ((w z * δ z) * ‖colY d x z‖) + A * (w z * δ z) ^ 2 := by
      intro z
      have h1 : |‖colY d' x z‖ - ‖colY d x z‖| ≤ δ z := by
        rw [hδ]
        exact abs_norm_sub_norm_le _ _
      have h2 : ‖colY d' x z‖ ≤ ‖colY d x z‖ + δ z := by linarith [(abs_le.1 h1).2]
      have h3 : |d'.P x z - d.P x z| ≤ δ z * (2 * ‖colY d x z‖ + δ z) := by
        rw [← hsq, ← hsq', sq_sub_sq, abs_mul, mul_comm,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul h1 (by linarith)
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hδ0 z)
      have h4 : (1 + rDist d R x z) ^ p ≤ A * w z := by
        rw [hw]
        exact hA _ (hr0 x z)
      have h5 : (1 + rDist d R x z) ^ p * |d'.P x z - d.P x z|
          ≤ A * w z * (δ z * (2 * ‖colY d x z‖ + δ z)) :=
        mul_le_mul h4 h3 (abs_nonneg _) (mul_nonneg (by linarith) (hw0 z))
      have h6 : w z * δ z ^ 2 ≤ (w z * δ z) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [sq]
        exact le_mul_of_one_le_left (hw0 z) (hw1 z)
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ A by linarith)
      refine h5.trans ?_
      have h8 : A * w z * (δ z * (2 * ‖colY d x z‖ + δ z))
          = 2 * A * ((w z * δ z) * ‖colY d x z‖) + A * (w z * δ z ^ 2) := by ring
      rw [h8]
      exact add_le_add le_rfl h7
    have hcs : ∑ z, (w z * δ z) * ‖colY d x z‖ ≤ ξ := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      rw [hY2, Real.sqrt_one, mul_one]
      exact (Real.sqrt_le_left hξ0).2 hwδ
    refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * A by linarith)
    have h2 := mul_le_mul_of_nonneg_left hwδ (show 0 ≤ A by linarith)
    have h3 : ξ ^ 2 ≤ ξ := by
      rw [sq]
      exact mul_le_of_le_one_left hξ0 hξ1
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ A by linarith)
    linarith
  have habs : ∀ x z, |pKer d x z| = d.P x z := fun x z => abs_of_nonneg (hPnn x z)
  have habs' : ∀ x z, |pKer d' x z| = d'.P x z := fun x z => abs_of_nonneg (hPnn' x z)
  have hK : ∀ x, ∑ z, (1 + rDist d R x z) ^ p * |pKer d x z| ≤ M := by
    intro x
    simp only [habs]
    have := le_abs_self KW
    exact (hKW x).trans (by rw [hM]; linarith)
  have hK' : ∀ x, ∑ z, (1 + rDist d R x z) ^ p * |pKer d' x z| ≤ M := by
    intro x
    simp only [habs']
    have hz : ∀ z, (1 + rDist d R x z) ^ p * d'.P x z ≤
        (1 + rDist d R x z) ^ p * d.P x z
          + (1 + rDist d R x z) ^ p * |d'.P x z - d.P x z| := by
      intro z
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith [hr0 x z]) _)
      linarith [le_abs_self (d'.P x z - d.P x z)]
    refine (Finset.sum_le_sum fun z _ => hz z).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add (hKW x) (hrow x)).trans ?_
    have h1 := le_abs_self KW
    have h2 : 3 * A * ξ ≤ 3 * A * 1 := mul_le_mul_of_nonneg_left hξ1 (by linarith)
    rw [hM]
    linarith
  have hdiff : ∀ x, ∑ z, (1 + rDist d R x z) ^ p * |(pKer d' - pKer d) x z|
      ≤ 3 * A * ξ := fun x => hrow x
  have hpow := (displacementStart_powDiff p (rDist d R) hr0 (displacementStart_rSelf d R)
    (displacementStart_rTri d hR0) (pKer d) (pKer d') M (3 * A * ξ) hM0
    (mul_nonneg (by linarith) hξ0) hK hK' hdiff j).2 x
  have hz : ∀ z, (pKer d' ^ j) x z * rDist d' R x z ^ p ≤
      (pKer d ^ j) x z * rDist d R x z ^ p
        + (1 + rDist d R x z) ^ p * |(pKer d' ^ j - pKer d ^ j) x z| := by
    intro z
    have h1 : ((pKer d' ^ j) x z - (pKer d ^ j) x z) * rDist d R x z ^ p
        ≤ (1 + rDist d R x z) ^ p * |(pKer d' ^ j - pKer d ^ j) x z| := by
      rw [mul_comm ((1 + rDist d R x z) ^ p), Matrix.sub_apply]
      exact mul_le_mul (le_abs_self _)
        (pow_le_pow_left₀ (hr0 x z) (by linarith) p) (pow_nonneg (hr0 x z) _) (abs_nonneg _)
    rw [sub_mul] at h1
    rw [hr]
    linarith
  refine (Finset.sum_le_sum fun z _ => hz z).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl (hpow.trans ?_)
  have h1 : (j : ℝ) ≤ (n₀ : ℝ) + 1 := by
    have : (j : ℝ) ≤ n₀ := by exact_mod_cast hj
    linarith
  have h2 : M ^ (j - 1) ≤ M ^ n₀ := pow_le_pow_right₀ hM1 (by omega)
  have h3 := mul_le_mul h1 h2 (pow_nonneg hM0 _) (by positivity)
  have h4 : 0 ≤ 3 * A * ξ := mul_nonneg (by linarith) hξ0
  refine (mul_le_mul_of_nonneg_right h3 h4).trans_eq ?_
  ring

/-- §14.4 of Proposition 8 [wa:prop], the joins: if the columns `Y_x` change by at most `ξ ≤ 1` in
the weighted Euclidean norm of (15.5) [co:weighted] at a rate `q > 0`, with unchanged `𝔪` and
`β`, then every `V_j`, `j ≤ n₀`, grows by at most `Cξ`; `C` depends on `n₀, q, b` and the bound
`K_W` of `sup_x ∑_z (1 + r_xz)^{400}𝒫_xz`. -/
theorem displacementStart_join (n₀ : ℕ) (KW q b : ℝ) (hq : 0 < q) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (ξ R : ℝ),
    0 < d.m → 0 < d.h → d'.m = d.m → d'.β = d.β → 1 ≤ R → ξ ≤ 1 →
    (∀ x, 0 < d.mass x) → (∀ x, 0 < d'.mass x) →
    (∀ x z, d.C z x = d.C x z) → (∀ x z, d'.C z x = d'.C x z) →
    (∀ x, ∑ z, d.P x z = 1) → (∀ x, ∑ z, d'.P x z = 1) →
    (∀ x, ∑ z, (1 + rDist d R x z) ^ (400 : ℕ) * d.P x z ≤ KW) →
    (∀ x, wNorm 2 d.mass (setWeight d q b R {x} *ᵥ (colY d' x - colY d x)) ≤ ξ) →
    ∀ j ≤ n₀, ∀ x, ∑ z, (pKer d' ^ j) x z * rDist d' R x z ^ (400 : ℕ) ≤
      (∑ z, (pKer d ^ j) x z * rDist d R x z ^ (400 : ℕ)) + C * ξ := by
  exact displacementStart_joinPow 400 n₀ KW q b hq hb

end Anderson2D.Stage
