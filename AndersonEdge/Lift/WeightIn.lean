module

public import AndersonEdge.Lift.Exact

/-!
# The weighted maximum of the primed kernel

§23.4 [sub:warm-lift-4]: the weighted norms, their product rule, the weighted columns of a kernel
from the incoming moments, and (23.18) [eq:G57] with an exponent independent of the order.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- `|A|_{j,max} ≤ t` of §23.4 [sub:warm-lift-4], with the weight `(1 + ρ)^j` of the state `d`. -/
def WMaxLe (d : RespData l) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ) (t : ℝ) : Prop :=
  ∀ x y, (1 + d.rho x y) ^ j * ‖A x y‖ ≤ t

/-- `|A|_{j,1} ≤ t` of §23.4 [sub:warm-lift-4], the weighted absolute column sums. -/
def WColLe (d : RespData l) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ) (t : ℝ) : Prop :=
  ∀ y, ∑ x, (1 + d.rho x y) ^ j * ‖A x y‖ ≤ t

/-- `MomIn` together with the scaled diameter of the cells of the signed blocks: at most
`u^{31}(1 + log u)`, the range `O(ℓ')` of §23.1 [sub:warm-lift-1] and §23.4 [sub:warm-lift-4]. The
bound `u^κ` of `SignedLayers` is not enough for a weight of high order. -/
def LiftData.MomIn' {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l') (c : LiftPar) (k : ℕ) :
    Prop :=
  P.MomIn c k ∧ ∀ (i : Fin P.nl) (x y : Site l'), (P.cg i).cell x = (P.cg i).cell y →
    P.h' * torusDist x y ≤ P.u ^ 31 * (1 + Real.log P.u)

/-! ### The distance and the weights -/

/-- The cyclic distance is the absolute value of the least residue of the difference. -/
private lemma weightIn_cyc_eq {l : ℕ} [NeZero l] (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  unfold cyclicDist
  rw [← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · rw [h, ZMod.val_zero]
    simp
  · rfl

/-- The torus distance satisfies the triangle inequality. -/
private lemma weightIn_dist_triangle {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
    rw [weightIn_cyc_eq, weightIn_cyc_eq, weightIn_cyc_eq]
    have h1 := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h1
    exact h1.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  unfold torusDist
  omega

/-- The torus distance is symmetric. -/
private lemma weightIn_dist_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- The scaled distance `ρ` of a state in the torus distance. -/
private lemma weightIn_rho_def (d : RespData l) (x y : Site l) :
    d.rho x y = (torusDist x y : ℝ) * Real.sqrt d.h := by
  have e : Anderson2D.torusDist x y = torusDist x y := rfl
  unfold RespData.rho
  rw [e]

/-- `ρ ≥ 0`. -/
private lemma weightIn_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y := by
  rw [weightIn_rho_def]
  positivity

/-- `ρ` is symmetric. -/
private lemma weightIn_rho_comm (d : RespData l) (x y : Site l) : d.rho x y = d.rho y x := by
  rw [weightIn_rho_def, weightIn_rho_def, weightIn_dist_comm]

/-- The weights `(1 + ρ)^j` are submultiplicative, §23.4 [sub:warm-lift-4]. -/
private lemma weightIn_weight_le (d : RespData l) (j : ℕ) (x y z : Site l) :
    (1 + d.rho x z) ^ j ≤ (1 + d.rho x y) ^ j * (1 + d.rho y z) ^ j := by
  have h1 := weightIn_rho_nonneg d x y
  have h2 := weightIn_rho_nonneg d y z
  have h3 := weightIn_rho_nonneg d x z
  have h4 : d.rho x z ≤ d.rho x y + d.rho y z := by
    simp only [weightIn_rho_def]
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact_mod_cast weightIn_dist_triangle x y z
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by linarith) ?_ j
  nlinarith

/-- The product rule `|MN|_{j,max} ≤ |M|_{j,max}|N|_{j,1}` of §23.4 [sub:warm-lift-4], by the
triangle inequality for the weights. -/
theorem weight_mul {l : ℕ} [NeZero l] (d : RespData l) (j : ℕ) {M N : Matrix (Site l) (Site l) ℂ}
    {s t : ℝ} (hs : 0 ≤ s) (hM : WMaxLe d j M s) (hN : WColLe d j N t) :
    WMaxLe d j (M * N) (s * t) := by
  intro x z
  have hw : ∀ a b : Site l, 0 ≤ (1 + d.rho a b) ^ j := fun a b =>
    pow_nonneg (by linarith [weightIn_rho_nonneg d a b]) _
  have h1 : ∀ y, (1 + d.rho x z) ^ j * ‖M x y * N y z‖ ≤
      s * ((1 + d.rho y z) ^ j * ‖N y z‖) := fun y => by
    rw [norm_mul]
    calc _ ≤ ((1 + d.rho x y) ^ j * (1 + d.rho y z) ^ j) * (‖M x y‖ * ‖N y z‖) :=
          mul_le_mul_of_nonneg_right (weightIn_weight_le d j x y z) (by positivity)
      _ = ((1 + d.rho x y) ^ j * ‖M x y‖) * ((1 + d.rho y z) ^ j * ‖N y z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM x y) (mul_nonneg (hw y z) (norm_nonneg _))
  rw [Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw x z)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hN z) hs

/-! ### Lattice sums -/

/-- `∑_{n < N} (1 + n/ℓ)^{−2} ≤ 1 + ℓ`, with nonzero denominators. -/
private lemma weightIn_line {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (N : ℕ) :
    (∀ n : ℕ, 1 + (n : ℝ) / ℓ ≠ 0) ∧
      ∑ n ∈ Finset.range N, ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ ≤ 1 + ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun n => by positivity, ?_⟩
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ ≤
      1 + ℓ - ℓ ^ 2 / (ℓ + N) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_one]
      have : ℓ ^ 2 / (ℓ + ((0 : ℕ) : ℝ)) = ℓ := by
        rw [Nat.cast_zero, add_zero]
        field_simp
      rw [this]
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have a0 : 0 < ℓ + n := by positivity
      have e : ((1 + ((n + 1 : ℕ) : ℝ) / ℓ) ^ 2)⁻¹ = ℓ ^ 2 / (ℓ + n + 1) ^ 2 := by
        push_cast
        field_simp
        ring
      have s : ℓ ^ 2 / (ℓ + n + 1) ^ 2 + ℓ ^ 2 / (ℓ + n + 1) ≤ ℓ ^ 2 / (ℓ + n) := by
        have e2 : ℓ ^ 2 / (ℓ + n + 1) ^ 2 + ℓ ^ 2 / (ℓ + n + 1) =
            ℓ ^ 2 * (ℓ + n + 2) / (ℓ + n + 1) ^ 2 := by
          field_simp
          ring
        rw [e2, div_le_div_iff₀ (by positivity) a0]
        nlinarith [sq_nonneg ℓ]
      have e3 : ℓ + ((n + 1 : ℕ) : ℝ) = ℓ + n + 1 := by
        push_cast
        ring
      rw [e, e3]
      linarith
  cases N with
  | zero =>
    rw [Finset.sum_range_zero]
    linarith
  | succ n =>
    refine (key n).trans (sub_le_self _ ?_)
    positivity

/-- The sum of `(1 + dist/ℓ)^{−2}` over a circle is at most `4ℓ`, with nonzero denominators. -/
private lemma weightIn_cycle {l : ℕ} [NeZero l] {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : ZMod l) :
    (∀ t : ZMod l, 1 + (cyclicDist x t : ℝ) / ℓ ≠ 0) ∧
      ∑ t : ZMod l, ((1 + (cyclicDist x t : ℝ) / ℓ) ^ 2)⁻¹ ≤ 4 * ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun t => by positivity, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ => ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have f0 : ∀ n, 0 ≤ f n := fun n => by
    rw [hf]
    exact inv_nonneg.2 (sq_nonneg _)
  have line : ∑ t : ZMod l, f t.val ≤ 1 + ℓ := by
    have h1 : ∑ t : ZMod l, f t.val = ∑ n ∈ Finset.univ.image (ZMod.val : ZMod l → ℕ), f n := by
      rw [Finset.sum_image fun a _ b _ h => ZMod.val_injective l h]
    have h2 : Finset.univ.image (ZMod.val : ZMod l → ℕ) ⊆ Finset.range l := fun n hn => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_range.2 (ZMod.val_lt t)
    rw [h1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun n _ _ => f0 n).trans ?_
    rw [hf]
    exact (weightIn_line hℓ l).2
  have split : ∀ t : ZMod l, f (cyclicDist x t) ≤ f (x - t).val + f (t - x).val := fun t => by
    unfold cyclicDist
    rcases min_choice (x - t).val (t - x).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (f0 _)
    · exact le_add_of_nonneg_left (f0 _)
  have h2 := (Equiv.subLeft x).sum_comp fun t : ZMod l => f t.val
  have h3 := (Equiv.subRight x).sum_comp fun t : ZMod l => f t.val
  simp only [Equiv.subLeft_apply, Equiv.subRight_apply] at h2 h3
  have h4 := Finset.sum_le_sum (s := Finset.univ) fun t _ => split t
  rw [Finset.sum_add_distrib, h2, h3] at h4
  have e : ∑ t : ZMod l, ((1 + (cyclicDist x t : ℝ) / ℓ) ^ 2)⁻¹ = ∑ t, f (cyclicDist x t) := by
    rw [hf]
  rw [e]
  linarith

/-- The sum of `(1 + dist/ℓ)^{−4}` over the torus is at most `16ℓ²`, with nonzero
denominators. -/
private lemma weightIn_torus {l : ℕ} [NeZero l] {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : Site l) :
    (∀ z : Site l, 1 + (torusDist x z : ℝ) / ℓ ≠ 0) ∧
      ∑ z : Site l, ((1 + (torusDist x z : ℝ) / ℓ) ^ 4)⁻¹ ≤ 16 * ℓ ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun z => by positivity, ?_⟩
  have h1 : ∀ z : Site l, ((1 + (torusDist x z : ℝ) / ℓ) ^ 4)⁻¹ ≤
      ((1 + (cyclicDist x.1 z.1 : ℝ) / ℓ) ^ 2)⁻¹ *
        ((1 + (cyclicDist x.2 z.2 : ℝ) / ℓ) ^ 2)⁻¹ := fun z => by
    have a1 : (cyclicDist x.1 z.1 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_left _ _)
    have a2 : (cyclicDist x.2 z.2 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_right _ _)
    have e : (1 + (torusDist x z : ℝ) / ℓ) ^ 4 =
        (1 + (torusDist x z : ℝ) / ℓ) ^ 2 * (1 + (torusDist x z : ℝ) / ℓ) ^ 2 := by ring
    rw [← mul_inv, e]
    refine inv_anti₀ (by positivity) (mul_le_mul
      (pow_le_pow_left₀ (by positivity) ?_ 2) (pow_le_pow_left₀ (by positivity) ?_ 2)
      (by positivity) (by positivity))
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right a1 hℓ0.le)
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right a2 hℓ0.le)
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  refine (mul_le_mul (weightIn_cycle hℓ x.1).2 (weightIn_cycle hℓ x.2).2
    (Finset.sum_nonneg fun _ _ => inv_nonneg.2 (sq_nonneg _)) (by linarith)).trans_eq (by ring)

/-! ### The primed state -/

/-- A state of size `u` with the width `β_w` of §23 [sec:warm-lift] has `ℓ = u^{31}/h`. -/
private lemma weightIn_state {u h : ℝ} (hu : 0 < u) (hh : 0 < h) {d : RespData l} (hm : d.m = u)
    (hβ : d.β = warmBeta u h) :
    d.h = (h / u ^ 31) ^ 2 ∧ ∀ x y, d.rho x y = h * (torusDist x y : ℝ) / u ^ 31 := by
  have hexp : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log hu]
  have h1 : d.h = (h / u ^ 31) ^ 2 := by
    unfold RespData.h
    rw [hβ, hm]
    unfold warmBeta
    rw [hexp]
    field_simp
  refine ⟨h1, fun x y => ?_⟩
  rw [weightIn_rho_def, h1, Real.sqrt_sq (by positivity)]
  ring

/-- The fourth moment (5.10) of one row from `J_k ≤ M`. -/
private lemma weightIn_J {d : RespData l} (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    {k : ℕ} {M : ℝ} (hJ : d.J k ≤ M) (o : Site l) :
    ∑ a, d.rho o a ^ (2 * k) * ‖d.G o a‖ ^ 4 ≤ M * d.y o ^ 2 / (d.h * d.m ^ 2) := by
  have hh : 0 < d.h := div_pos hβ hm
  have term : ∀ a, d.mass a * d.rho o a ^ (2 * k) * d.D o a ^ 2 =
      d.h * d.m ^ 2 / d.y o ^ 2 * (d.rho o a ^ (2 * k) * ‖d.G o a‖ ^ 4) := fun a => by
    have hyo := hy o
    have hya := hy a
    have hC : ‖d.C o a‖ = d.β * Real.sqrt (d.y o) * ‖d.G o a‖ * Real.sqrt (d.y a) := by
      have e : d.C o a =
          (d.β : ℂ) * (Real.sqrt (d.y o) : ℂ) * d.G o a * (Real.sqrt (d.y a) : ℂ) := rfl
      rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hβm : d.β = d.h * d.m := by
      unfold RespData.h
      field_simp
    have hD : d.D o a = d.m * ‖d.G o a‖ ^ 2 / (d.y o * d.y a) := by
      unfold RespData.D RespData.mass
      rw [hC, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hyo.le, Real.sq_sqrt hya.le, hβm]
      field_simp
    have hma : d.mass a = d.h * d.y a ^ 2 := rfl
    rw [hma, hD]
    field_simp
  have h1 : ∑ a, d.mass a * d.rho o a ^ (2 * k) * d.D o a ^ 2 ≤ d.J k :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
      (Finite.bddAbove_range _) o
  have h2 := h1.trans hJ
  simp only [term] at h2
  rw [← Finset.mul_sum] at h2
  have hyo := hy o
  have hm2 : 0 < d.h * d.m ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
  rw [le_div_iff₀ hm2]
  linarith

/-- The column bound before (23.18) [eq:G57] at one point, from the grids, the primed inputs and the
moments `J_0, J_{2(j+5)}`. -/
private lemma weightIn_column {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) {b B : ℝ} (hg : P.Grid c b B) (hH : P.Host c) {j : ℕ}
    (hmom : P.MomIn c (j + 5)) (hu1 : 1 ≤ P.u) (hY : 2 ^ (2 * j + 5) * (2 * c.Yp) ≤ P.u)
    (o : Site l') :
    P.h' ^ 2 * ∑ a, ((1 + P.dat'.rho a o) ^ j * ‖P.dat'.G a o‖) ^ 2 ≤
      P.u ^ (62 + c.κ / 2) := by
  obtain ⟨hreal, -, hν, hG, hm, hβ⟩ := point_host hc hu1 hg hH
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hh0, hh1⟩ := hg.scale'.mesh
  have hm0 : 0 < P.dat'.m := by
    rw [hm]
    exact hu0
  have hβ0 : 0 < P.dat'.β := by
    rw [hβ]
    unfold warmBeta
    positivity
  obtain ⟨hdh, hrho⟩ := weightIn_state hu0 hh0 hm hβ
  -- the kernel is symmetric
  have hbase : P.base'ᵀ = P.base' := by
    ext x y
    rw [Matrix.transpose_apply, ← hreal.1.apply x y]
    exact (Complex.conj_eq_iff_im.2 (hreal.2 y x)).symm
  have hpen : P.pen'ᵀ = P.pen' := by
    unfold LiftData.pen' fieldPencil respHam'
    rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.diagonal_transpose,
      Matrix.diagonal_transpose, hbase]
  have hsym : ∀ a, P.dat'.G a o = P.dat'.G o a := fun a => by
    have e : (P.pen'⁻¹)ᵀ = P.pen'⁻¹ := by rw [Matrix.transpose_nonsing_inv, hpen]
    have e' := congrFun (congrFun e o) a
    rw [Matrix.transpose_apply] at e'
    rw [hG]
    exact e'
  -- the imaginary part of the root
  have hyv : ∀ a, c.ym / 2 ≤ P.dat'.y a ∧ P.dat'.y a ≤ 2 * c.Yp := fun a => by
    have e : P.dat'.y a = (P.ν a).im := by
      unfold RespData.y
      rw [hν]
    have h1 := (Complex.abs_im_le_norm (P.ν a - P.m)).trans (hH.near.2.2 a)
    rw [Complex.sub_im, abs_le] at h1
    have h2 := hH.near.2.1
    have h3 := hH.center
    have h4 := hc.center
    rw [e]
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2.1, h4.2]
  have hypos : ∀ a, 0 < P.dat'.y a := fun a =>
    lt_of_lt_of_le (by have := hc.center.1; linarith) (hyv a).1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P.u ^ c.κ * P.dat'.y o ^ 2 / (P.dat'.h * P.dat'.m ^ 2) := ⟨_, rfl⟩
  have hQ0 := weightIn_J hm0 hβ0 hypos hmom.1 o
  have hQ1 := weightIn_J hm0 hβ0 hypos hmom.2 o
  rw [← hQ] at hQ0 hQ1
  have e1 : ∀ a, ((1 + P.dat'.rho a o) ^ j * ‖P.dat'.G a o‖) ^ 2 =
      ((1 + P.dat'.rho o a) ^ (2 * j + 2) * ‖P.dat'.G o a‖ ^ 2) *
        ((1 + P.dat'.rho o a) ^ 2)⁻¹ := fun a => by
    have h0 := weightIn_rho_nonneg P.dat' o a
    rw [weightIn_rho_comm P.dat' a o, hsym]
    have : (1 + P.dat'.rho o a) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hsq : ∑ a, ((1 + P.dat'.rho o a) ^ (2 * j + 2) * ‖P.dat'.G o a‖ ^ 2) ^ 2 ≤
      2 ^ (4 * j + 3) * (3 * Q) := by
    have term : ∀ a, ((1 + P.dat'.rho o a) ^ (2 * j + 2) * ‖P.dat'.G o a‖ ^ 2) ^ 2 ≤
        2 ^ (4 * j + 3) * (2 * (P.dat'.rho o a ^ (2 * 0) * ‖P.dat'.G o a‖ ^ 4) +
          P.dat'.rho o a ^ (2 * (2 * (j + 5))) * ‖P.dat'.G o a‖ ^ 4) := fun a => by
      have h0 := weightIn_rho_nonneg P.dat' o a
      obtain ⟨r, hr⟩ : ∃ r, r = P.dat'.rho o a := ⟨_, rfl⟩
      rw [← hr] at h0 ⊢
      have h1 : (1 + r) ^ (4 * j + 4) ≤ 2 ^ (4 * j + 3) * (1 + r ^ (4 * j + 4)) := by
        have h := add_pow_le zero_le_one h0 (4 * j + 4)
        rwa [one_pow, show 4 * j + 4 - 1 = 4 * j + 3 by omega] at h
      have h2 : r ^ (4 * j + 4) ≤ 1 + r ^ (2 * (2 * (j + 5))) := by
        rcases le_total r 1 with h | h
        · exact (pow_le_one₀ h0 h).trans (le_add_of_nonneg_right (pow_nonneg h0 _))
        · exact (pow_le_pow_right₀ h (by omega)).trans (le_add_of_nonneg_left zero_le_one)
      have h3 : (1 + r) ^ (4 * j + 4) ≤ 2 ^ (4 * j + 3) * (2 + r ^ (2 * (2 * (j + 5)))) :=
        h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have e : ((1 + r) ^ (2 * j + 2) * ‖P.dat'.G o a‖ ^ 2) ^ 2 =
          (1 + r) ^ (4 * j + 4) * ‖P.dat'.G o a‖ ^ 4 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        congr 2
        ring
      rw [e]
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
      rw [mul_zero, pow_zero, one_mul]
      ring
    refine (Finset.sum_le_sum fun a _ => term a).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hℓ : 1 ≤ P.u ^ 31 / P.h' := by
    rw [le_div_iff₀ hh0, one_mul]
    exact hh1.trans (one_le_pow₀ hu1)
  have hs : ∑ a, (((1 + P.dat'.rho o a) ^ 2)⁻¹) ^ 2 ≤ 16 * (P.u ^ 31 / P.h') ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) (weightIn_torus hℓ o).2
    have e : (torusDist o a : ℝ) / (P.u ^ 31 / P.h') = P.dat'.rho o a := by
      rw [hrho, div_div_eq_mul_div, mul_comm]
    rw [e, inv_pow, ← pow_mul]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => (1 + P.dat'.rho o a) ^ (2 * j + 2) * ‖P.dat'.G o a‖ ^ 2)
    (fun a => ((1 + P.dat'.rho o a) ^ 2)⁻¹)
  rw [Finset.sum_congr rfl fun a _ => e1 a]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ a, ((1 + P.dat'.rho o a) ^ (2 * j + 2) * ‖P.dat'.G o a‖ ^ 2) *
      ((1 + P.dat'.rho o a) ^ 2)⁻¹ := ⟨_, rfl⟩
  rw [← hS] at hCS ⊢
  have hQn : 0 ≤ Q := hQ ▸ div_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (sq_nonneg _))
    (mul_nonneg (by rw [hdh]; positivity) (sq_nonneg _))
  have h1 : S ^ 2 ≤ 2 ^ (4 * j + 3) * (3 * Q) * (16 * (P.u ^ 31 / P.h') ^ 2) :=
    hCS.trans (mul_le_mul hsq hs (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hQn)))
  have hU : (P.u ^ (c.κ / 2)) ^ 2 = P.u ^ c.κ := by
    rw [← Real.rpow_mul_natCast hu0.le]
    congr 1
    push_cast
    ring
  have hy2 : 2 ^ (2 * j + 5) * P.dat'.y o ≤ P.u :=
    (mul_le_mul_of_nonneg_left (hyv o).2 (by positivity)).trans hY
  have hy3 : 2 ^ (4 * j + 9) * P.dat'.y o ^ 2 ≤ P.u ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀
      (mul_nonneg (by positivity) (hypos o).le) hy2 2)
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (sq_nonneg _)
  have h2 : (P.h' ^ 2 * S) ^ 2 ≤ (P.u ^ 62 * P.u ^ (c.κ / 2)) ^ 2 := by
    have e : P.h' ^ 4 * (2 ^ (4 * j + 3) * (3 * Q) * (16 * (P.u ^ 31 / P.h') ^ 2)) =
        48 * 2 ^ (4 * j + 3) * P.dat'.y o ^ 2 * (P.u ^ c.κ * P.u ^ 122) := by
      rw [hQ, hdh, hm]
      field_simp
      ring
    have h3 : (48 : ℝ) * 2 ^ (4 * j + 3) ≤ 2 ^ (4 * j + 9) := by
      rw [show 4 * j + 9 = (4 * j + 3) + 6 by omega, pow_add _ (4 * j + 3) 6, mul_comm]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    calc (P.h' ^ 2 * S) ^ 2 = P.h' ^ 4 * S ^ 2 := by ring
      _ ≤ P.h' ^ 4 * (2 ^ (4 * j + 3) * (3 * Q) * (16 * (P.u ^ 31 / P.h') ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 48 * 2 ^ (4 * j + 3) * P.dat'.y o ^ 2 * (P.u ^ c.κ * P.u ^ 122) := e
      _ ≤ P.u ^ 2 * (P.u ^ c.κ * P.u ^ 122) :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans hy3)
            (mul_nonneg (Real.rpow_nonneg hu0.le _) (pow_nonneg hu0.le _))
      _ = (P.u ^ 62 * P.u ^ (c.κ / 2)) ^ 2 := by
          rw [← hU]
          ring
  have h4 : P.u ^ (62 + c.κ / 2) = P.u ^ 62 * P.u ^ (c.κ / 2) := by
    rw [Real.rpow_add hu0, show (62 : ℝ) = ((62 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (pow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _)) h2

/-! ### The squares of the column sums of the change `V'` -/

/-- The squares of the absolute values of the entries of a Hermitian matrix of operator norm at most
`t` have sum at most `rank · t²`. -/
private lemma weightIn_sq_entries {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {t : ℝ}
    (hn : ∀ v : n → ℂ, ∑ a, ‖(A *ᵥ v) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖v a‖ ^ 2) :
    ∑ x, ∑ y, ‖A x y‖ ^ 2 ≤ A.rank * t ^ 2 := by
  classical
  have htr : ((∑ x, ∑ y, ‖A x y‖ ^ 2 : ℝ) : ℂ) = (A * A).trace := by
    unfold Matrix.trace
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hA.apply y x]
    exact (Complex.mul_conj' _).symm
  have hsq : (A * A).trace = ∑ i, (hA.eigenvalues i : ℂ) ^ 2 := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have hsum : ∑ x, ∑ y, ‖A x y‖ ^ 2 = ∑ i, hA.eigenvalues i ^ 2 := by
    exact_mod_cast htr.trans hsq
  have hev : ∀ i, hA.eigenvalues i ^ 2 ≤ t ^ 2 := by
    intro i
    have h1 := hn (hA.eigenvectorBasis i).ofLp
    rw [hA.mulVec_eigenvectorBasis i] at h1
    have h2 : ∑ a, ‖(hA.eigenvectorBasis i).ofLp a‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h3 : ∑ a, ‖(hA.eigenvalues i • (hA.eigenvectorBasis i).ofLp) a‖ ^ 2 =
        hA.eigenvalues i ^ 2 := by
      simp_rw [Pi.smul_apply, norm_smul, mul_pow]
      rw [← Finset.mul_sum, h2, mul_one, Real.norm_eq_abs, sq_abs]
    rwa [h3, h2, mul_one] at h1
  rw [hsum, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  calc ∑ i, hA.eigenvalues i ^ 2
      = ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), hA.eigenvalues i ^ 2 := by
        rw [Finset.sum_filter_of_ne]
        intro i _ h h0
        exact h (by rw [h0, zero_pow two_ne_zero])
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), t ^ 2 :=
        Finset.sum_le_sum fun i _ => hev i
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- One layer of signed blocks of §23.1 [sub:warm-lift-1]: the column sums over a square of scaled
side at most one have squares with total at most `K⁴h²`. -/
private lemma weightIn_layer {h K : ℝ} {nl : ℕ} {cg : Fin nl → Spatial.CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hh : 0 < h) (hD : SignedLayers h K cg D)
    (i : Fin nl) (v : Site l) {m : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) (hhm : h * m ≤ 1) :
    ∑ w, (∑ z ∈ Packet.latBox v m m, ‖D i z w‖) ^ 2 ≤ K ^ 4 * h ^ 2 := by
  have hK := hD.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hbox : ((Packet.latBox v m m).card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h1 : (Packet.latBox v m m).card ≤ m ^ 2 := by
      unfold Packet.latBox
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range, pow_two]
    exact_mod_cast h1
  have fib : ∀ J, ∑ w with (cg i).cell w = J, (∑ z ∈ Packet.latBox v m m, ‖D i z w‖) ^ 2 ≤
      K ^ 3 * h ^ 2 := by
    intro J
    obtain ⟨A, hA⟩ : ∃ A : Matrix (Site l) (Site l) ℂ,
        A = Matrix.of fun x y => if (cg i).cell x = J then D i x y else 0 := ⟨_, rfl⟩
    have hsub := layers_sub hD
      (Function.update (fun j' => (∅ : Finset (Fin (cg j').k₁ × Fin (cg j').k₂))) i {J})
    have e : (Matrix.of fun x y => if (cg i).cell x ∈
        Function.update (fun j' => (∅ : Finset (Fin (cg j').k₁ × Fin (cg j').k₂))) i {J} i then
          D i x y else 0) = A := by
      rw [hA]
      simp only [Function.update_self, Finset.mem_singleton]
    have hherm : A.IsHermitian := e ▸ (hsub.real i).1
    have hnorm : OpNormLe A (K * h ^ 2) := e ▸ hsub.norm i
    have hrank : (A.rank : ℝ) ≤ K := hA ▸ hD.rank i J
    have hHS : ∑ x, ∑ y, ‖A x y‖ ^ 2 ≤ K ^ 3 * h ^ 4 :=
      (weightIn_sq_entries hherm hnorm).trans
        ((mul_le_mul_of_nonneg_right hrank (sq_nonneg _)).trans (le_of_eq (by ring)))
    obtain ⟨T, hT⟩ : ∃ T, T = (Packet.latBox v m m).filter fun z => (cg i).cell z = J := ⟨_, rfl⟩
    have step : ∀ w, (cg i).cell w = J → (∑ z ∈ Packet.latBox v m m, ‖D i z w‖) ^ 2 ≤
        (T.card : ℝ) * ∑ z ∈ T, ‖A z w‖ ^ 2 := by
      intro w hw
      have e1 : ∑ z ∈ Packet.latBox v m m, ‖D i z w‖ = ∑ z ∈ T, ‖A z w‖ := by
        rw [hT, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : (cg i).cell z = J
        · rw [ite_eq_left hz, hA, Matrix.of_apply, ite_eq_left hz]
        · rw [ite_eq_right hz, hD.block i z w (by rw [hw]; exact hz), norm_zero]
      rw [e1]
      exact sq_sum_le_card_mul_sum_sq
    calc ∑ w with (cg i).cell w = J, (∑ z ∈ Packet.latBox v m m, ‖D i z w‖) ^ 2
        ≤ ∑ w with (cg i).cell w = J, (T.card : ℝ) * ∑ z ∈ T, ‖A z w‖ ^ 2 :=
          Finset.sum_le_sum fun w hw => step w (Finset.mem_filter.1 hw).2
      _ ≤ ∑ w, (T.card : ℝ) * ∑ z ∈ T, ‖A z w‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun w =>
            mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (T.card : ℝ) * ∑ z ∈ T, ∑ w, ‖A z w‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (m : ℝ) ^ 2 * (K ^ 3 * h ^ 4) := by
          refine mul_le_mul ((Nat.cast_le.2 (hT ▸ Finset.card_filter_le _ _)).trans hbox)
            ((Finset.sum_le_univ_sum_of_nonneg fun z =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hHS)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = (h * m) ^ 2 * (K ^ 3 * h ^ 2) := by ring
      _ ≤ 1 * (K ^ 3 * h ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hhm) (by positivity)
      _ = K ^ 3 * h ^ 2 := one_mul _
  rw [← Finset.sum_fiberwise Finset.univ (cg i).cell,
    ← Finset.sum_subset (Finset.subset_univ ((Packet.latBox v m m).image (cg i).cell))]
  · refine (Finset.sum_le_sum fun J _ => fib J).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hD.meet i v m hm hml hhm) (by positivity)).trans
      (le_of_eq (by ring))
  · intro J _ hJ
    refine Finset.sum_eq_zero fun w hw => ?_
    have : ∑ z ∈ Packet.latBox v m m, ‖D i z w‖ = 0 := Finset.sum_eq_zero fun z hz => by
      rw [hD.block i z w fun hc => hJ (Finset.mem_image.2
        ⟨z, hz, hc.trans (Finset.mem_filter.1 hw).2⟩), norm_zero]
    rw [this, zero_pow two_ne_zero]

/-- The column sums of `−T' + diag f` over a square of scaled side at most one, for the residual of
§23.1 [sub:warm-lift-1] with (23.1) [eq:localdiag] and a diagonal of size `h²S`. -/
private lemma weightIn_mass_sq {h K Cq S : ℝ} {nl : ℕ} {cg : Fin nl → Spatial.CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} {q : Site l → ℝ} (hh : 0 < h)
    (hD : SignedLayers h K cg D) (hq : LocalDiag h Cq q) {f : Site l → ℂ}
    (hf : ∀ y, ‖f y‖ ≤ h ^ 2 * S) (v : Site l) {m : ℕ} (hm : 1 ≤ m) (hml : m ≤ l)
    (hhm : h * m ≤ 1) :
    ∑ w, (∑ z ∈ Packet.latBox v m m, ‖(-residSum D q + diagonal f) z w‖) ^ 2 ≤
      (K + 1) * (K ^ 5 + 2 * Cq + 2 * S ^ 2) * h ^ 2 := by
  have hK := hD.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨I, hI⟩ : ∃ I, I = Packet.latBox v m m := ⟨_, rfl⟩
  rw [← hI]
  obtain ⟨a, ha⟩ : ∃ a : Fin nl → Site l → ℝ, a = fun i w => ∑ z ∈ I, ‖D i z w‖ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Site l → ℝ, e = fun w => if w ∈ I then |q w| + h ^ 2 * S else 0 :=
    ⟨_, rfl⟩
  have hbox : (I.card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h1 : I.card ≤ m ^ 2 := by
      rw [hI]
      unfold Packet.latBox
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range, pow_two]
    exact_mod_cast h1
  have entry : ∀ z w, ‖(-residSum D q + diagonal f) z w‖ ≤
      (∑ i, ‖D i z w‖) + if z = w then |q w| + h ^ 2 * S else 0 := by
    intro z w
    have e0 : (-residSum D q + diagonal f) z w =
        -((∑ i, D i z w) + diagonal (fun x => ((q x : ℝ) : ℂ)) z w) + diagonal f z w := by
      unfold residSum
      rw [Matrix.add_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.sum_apply]
    rw [e0]
    by_cases hzw : z = w
    · subst hzw
      rw [diagonal_apply_eq, diagonal_apply_eq, ite_eq_left rfl]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      refine (add_le_add (norm_add_le _ _) (hf z)).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, add_assoc]
      exact add_le_add (norm_sum_le _ _) le_rfl
    · rw [diagonal_apply_ne _ hzw, diagonal_apply_ne _ hzw, ite_eq_right hzw, add_zero, add_zero,
        add_zero, norm_neg]
      exact norm_sum_le _ _
  have col : ∀ w, ∑ z ∈ I, ‖(-residSum D q + diagonal f) z w‖ ≤ (∑ i, a i w) + e w := by
    intro w
    refine (Finset.sum_le_sum fun z _ => entry z w).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_ite_eq', ha, he]
  have sq : ∀ w, (∑ z ∈ I, ‖(-residSum D q + diagonal f) z w‖) ^ 2 ≤
      ((nl : ℝ) + 1) * ((∑ i, a i w ^ 2) + e w ^ 2) := by
    intro w
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (col w) 2).trans ?_
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun o : Option (Fin nl) => o.elim (e w) fun i => a i w)
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.card_univ,
      Fintype.card_option, Fintype.card_fin] at h1
    rw [add_comm (∑ i, a i w), add_comm (∑ i, a i w ^ 2)]
    exact_mod_cast h1
  have hq2 : ∑ w ∈ I, q w ^ 2 ≤ Cq * h ^ 2 := hI ▸ hq v m hm hml hhm
  have he2 : ∑ w, e w ^ 2 ≤ 2 * (Cq * h ^ 2) + 2 * (S ^ 2 * h ^ 2) := by
    have h1 : ∑ w, e w ^ 2 = ∑ w ∈ I, (|q w| + h ^ 2 * S) ^ 2 := by
      have h2 : ∀ w, e w ^ 2 = if w ∈ I then (|q w| + h ^ 2 * S) ^ 2 else 0 := fun w => by
        rw [he]
        dsimp only
        split_ifs
        · rfl
        · exact zero_pow two_ne_zero
      simp only [h2]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h3 : ∀ w, (|q w| + h ^ 2 * S) ^ 2 ≤ 2 * q w ^ 2 + 2 * (h ^ 2 * S) ^ 2 := fun w => by
      have h4 := add_sq_le (a := |q w|) (b := h ^ 2 * S)
      rw [sq_abs] at h4
      linarith
    have h5 : (I.card : ℝ) * (h ^ 2 * S) ^ 2 ≤ S ^ 2 * h ^ 2 := by
      refine (mul_le_mul_of_nonneg_right hbox (sq_nonneg _)).trans ?_
      calc (m : ℝ) ^ 2 * (h ^ 2 * S) ^ 2 = (h * m) ^ 2 * (S ^ 2 * h ^ 2) := by ring
        _ ≤ 1 * (S ^ 2 * h ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hhm) (by positivity)
        _ = _ := one_mul _
    rw [h1]
    refine (Finset.sum_le_sum fun w _ => h3 w).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    linarith
  have ha2 : ∑ i, ∑ w, a i w ^ 2 ≤ K ^ 5 * h ^ 2 := by
    have h1 : ∀ i, ∑ w, a i w ^ 2 ≤ K ^ 4 * h ^ 2 := fun i => by
      rw [ha, hI]
      exact weightIn_layer hh hD i v hm hml hhm
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hD.layers (by positivity)).trans (le_of_eq (by ring))
  have hb0 : 0 ≤ (K ^ 5 + 2 * Cq + 2 * S ^ 2) * h ^ 2 := by
    have h1 : 0 ≤ Cq * h ^ 2 := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hq2
    have h2 : 0 ≤ K ^ 5 * h ^ 2 := by positivity
    have h3 : 0 ≤ S ^ 2 * h ^ 2 := by positivity
    linear_combination 2 * h1 + h2 + 2 * h3
  have htot : (∑ i, ∑ w, a i w ^ 2) + ∑ w, e w ^ 2 ≤ (K ^ 5 + 2 * Cq + 2 * S ^ 2) * h ^ 2 := by
    linear_combination ha2 + he2
  refine (Finset.sum_le_sum fun w _ => sq w).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm, mul_assoc]
  exact mul_le_mul (add_le_add hD.layers le_rfl) htot
    (add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by linarith)

/-! ### The sum against the decay of the kernel at the height `u⁷` -/

/-- The sum of the exponential decay over a circle. -/
private lemma weightIn_exp_cycle {l : ℕ} [NeZero l] {a : ℝ} (ha : 0 < a) (x : ZMod l) :
    ∑ t : ZMod l, Real.exp (-(a * cyclicDist x t)) ≤ 2 * (1 + 1 / a) := by
  have hq : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo : ∑ t : ZMod l, Real.exp (-(a * t.val)) ≤ 1 + 1 / a := by
    have h1 := hasSum_geometric_of_lt_one (Real.exp_pos (-a)).le hq
    have h2 : ∑ t : ZMod l, Real.exp (-(a * t.val)) =
        ∑ k ∈ Finset.univ.image (ZMod.val : ZMod l → ℕ), Real.exp (-a) ^ k := by
      rw [Finset.sum_image fun u _ v _ h => ZMod.val_injective l h]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Real.exp_natCast_mul, mul_neg, mul_comm]
    rw [h2]
    refine (sum_le_hasSum _ (fun k _ => pow_nonneg (Real.exp_pos _).le k) h1).trans ?_
    have h3 : Real.exp (-a) ≤ 1 / (1 + a) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp a])
    have h4 : a / (1 + a) ≤ 1 - Real.exp (-a) := by
      have : a / (1 + a) = 1 - 1 / (1 + a) := by
        field_simp
        ring
      linarith
    refine (inv_anti₀ (by positivity) h4).trans_eq ?_
    field_simp
    ring
  have hsplit : ∀ t : ZMod l, Real.exp (-(a * cyclicDist x t)) ≤
      Real.exp (-(a * (x - t).val)) + Real.exp (-(a * (t - x).val)) := fun t => by
    unfold cyclicDist
    rcases min_choice (x - t).val (t - x).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  have h2 := (Equiv.subRight x).sum_comp fun t : ZMod l => Real.exp (-(a * t.val))
  have h3 := (Equiv.subLeft x).sum_comp fun t : ZMod l => Real.exp (-(a * t.val))
  simp only [Equiv.subRight_apply, Equiv.subLeft_apply] at h2 h3
  refine (Finset.sum_le_sum fun t _ => hsplit t).trans ?_
  rw [Finset.sum_add_distrib, h2, h3]
  linarith

/-- The sum of the exponential decay over the torus. -/
private lemma weightIn_exp_torus {l : ℕ} [NeZero l] {b : ℝ} (hb : 0 < b) (x : Site l) :
    ∑ z : Site l, Real.exp (-(b * torusDist x z)) ≤ (2 * (1 + 2 / b)) ^ 2 := by
  have h1 : ∀ z : Site l, Real.exp (-(b * torusDist x z)) ≤
      Real.exp (-(b / 2 * cyclicDist x.1 z.1)) * Real.exp (-(b / 2 * cyclicDist x.2 z.2)) :=
    fun z => by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h2 : (cyclicDist x.1 z.1 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_left _ _)
      have h3 : (cyclicDist x.2 z.2 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_right _ _)
      nlinarith
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h4 : 1 + 1 / (b / 2) = 1 + 2 / b := by rw [one_div_div]
  have h5 := weightIn_exp_cycle (half_pos hb) x.1
  have h6 := weightIn_exp_cycle (half_pos hb) x.2
  rw [h4] at h5 h6
  rw [sq]
  exact mul_le_mul h5 h6 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)

/-- A density with mass at most `M` in every square of side `m`, summed against an exponential
decay: averaging over the squares reduces it to the sum of the decay over the torus. -/
private lemma weightIn_exp_avg {f : Site l → ℝ} (hf : ∀ z, 0 ≤ f z) {m : ℕ} (hm : m ≤ l)
    {M θ : ℝ} (hθ : 0 < θ) (hM : ∀ v, ∑ z ∈ Packet.latBox v m m, f z ≤ M) (x : Site l) :
    (m : ℝ) ^ 2 * ∑ z, f z * Real.exp (-(θ * torusDist x z)) ≤
      Real.exp (θ * m) * M * (2 * (1 + 2 / θ)) ^ 2 := by
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun z _ => hf z).trans (hM 0)
  have hbox : ∀ (a : Site l) (F : Site l → ℝ), ∑ y ∈ Packet.latBox a m m, F y =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F (a + ((i : ZMod l), (j : ZMod l))) := by
    intro a F
    unfold Packet.latBox
    rw [Finset.sum_image, Finset.sum_product]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Prod.add_def]
    · intro p hp p' hp' hpp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hp'
      have cast : ∀ i j : ℕ, i < m → j < m → (i : ZMod l) = j → i = j := fun i j hi hj e => by
        have := congrArg ZMod.val e
        rwa [ZMod.val_natCast_of_lt (hi.trans_le hm), ZMod.val_natCast_of_lt (hj.trans_le hm)]
          at this
      exact Prod.ext (cast _ _ hp.1 hp'.1 (add_left_cancel (congrArg Prod.fst hpp)))
        (cast _ _ hp.2 hp'.2 (add_left_cancel (congrArg Prod.snd hpp)))
  have near : ∀ (a : Site l) (i j : ℕ), i < m → j < m →
      torusDist x a ≤ torusDist x (a + ((i : ZMod l), (j : ZMod l))) + m := by
    intro a i j hi hj
    have hc : ∀ (s : ZMod l) (k : ℕ), k < m → cyclicDist (s + (k : ZMod l)) s ≤ m := by
      intro s k hk
      unfold cyclicDist
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (hk.trans_le hm)]
      exact (min_le_left _ _).trans hk.le
    have h1 : torusDist (a + ((i : ZMod l), (j : ZMod l))) a ≤ m :=
      max_le (hc a.1 i hi) (hc a.2 j hj)
    have h2 := weightIn_dist_triangle x (a + ((i : ZMod l), (j : ZMod l))) a
    omega
  have shift : ∀ (e : Site l) (F : Site l → ℝ), ∑ a, F (a + e) = ∑ a, F a := fun e F =>
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ => rfl
  have avg : ∑ a : Site l, ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      f (a + ((i : ZMod l), (j : ZMod l))) *
        Real.exp (-(θ * torusDist x (a + ((i : ZMod l), (j : ZMod l))))) =
      (m : ℝ) ^ 2 * ∑ z, f z * Real.exp (-(θ * torusDist x z)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Site l)))]
    simp only [shift _ fun a => f a * Real.exp (-(θ * torusDist x a)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  rw [← avg]
  have loc : ∀ a : Site l, ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      f (a + ((i : ZMod l), (j : ZMod l))) *
        Real.exp (-(θ * torusDist x (a + ((i : ZMod l), (j : ZMod l))))) ≤
      Real.exp (θ * m) * M * Real.exp (-(θ * torusDist x a)) := fun a => by
    have h1 := hM a
    rw [hbox] at h1
    calc _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f (a + ((i : ZMod l), (j : ZMod l))) *
          (Real.exp (θ * m) * Real.exp (-(θ * torusDist x a))) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left ?_ (hf _)
          rw [← Real.exp_add, Real.exp_le_exp]
          have h2 : (torusDist x a : ℝ) ≤
              torusDist x (a + ((i : ZMod l), (j : ZMod l))) + m := by
            exact_mod_cast near a i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
          have h3 := mul_le_mul_of_nonneg_left h2 hθ.le
          linarith
      _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f (a + ((i : ZMod l), (j : ZMod l)))) *
          (Real.exp (θ * m) * Real.exp (-(θ * torusDist x a))) := by
          simp only [Finset.sum_mul]
      _ ≤ M * (Real.exp (θ * m) * Real.exp (-(θ * torusDist x a))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun a _ => loc a).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (weightIn_exp_torus hθ x) (mul_nonneg (Real.exp_pos _).le hM0)

/-- With mass at most `R` in every square of scaled side at most one, the sum against the decay at
the scaled rate `ϑ` is at most a constant of `ϑ` times `R`. -/
private lemma weightIn_exp_sum {f : Site l → ℝ} (hf : ∀ z, 0 ≤ f z) {h R ϑ : ℝ} (hh : 0 < h)
    (h1 : h ≤ 1) (hl : 1 ≤ h * l) (hϑ : 0 < ϑ)
    (hM : ∀ (v : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ z ∈ Packet.latBox v m m, f z ≤ R) (x : Site l) :
    ∑ z, f z * Real.exp (-(ϑ * (h * torusDist x z))) ≤
      Real.exp ϑ * (4 + 8 / ϑ) ^ 2 * R := by
  obtain ⟨m, hmd⟩ : ∃ m, m = ⌊1 / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m :=
    hmd ▸ Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hh, one_mul]; exact h1)
  have hmh : (m : ℝ) ≤ 1 / h := hmd ▸ Nat.floor_le (by positivity)
  have hhm : h * m ≤ 1 := by rwa [le_div_iff₀ hh, mul_comm] at hmh
  have hml : m ≤ l := by
    have : (m : ℝ) ≤ l := hmh.trans (by rw [div_le_iff₀ hh, mul_comm]; exact hl)
    exact_mod_cast this
  have hhalf : 1 / h ≤ 2 * m := by
    have h2 : 1 / h < m + 1 := hmd ▸ Nat.lt_floor_add_one _
    have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have R0 : 0 ≤ R := (Finset.sum_nonneg fun z _ => hf z).trans (hM 0 m hm1 hml hhm)
  have hθ : 0 < ϑ * h := mul_pos hϑ hh
  have key := weightIn_exp_avg hf hml hθ (M := R) (fun v => hM v m hm1 hml hhm) x
  have hexp : Real.exp (ϑ * h * m) ≤ Real.exp ϑ := by
    rw [Real.exp_le_exp, mul_assoc]
    exact mul_le_of_le_one_right hϑ.le hhm
  have hfac : 2 * (1 + 2 / (ϑ * h)) ≤ (4 + 8 / ϑ) * m := by
    have h2 : 2 * (1 + 2 / (ϑ * h)) ≤ (2 + 4 / ϑ) * (1 / h) := by
      have h3 : 2 ≤ 2 * (1 / h) := by
        have : 1 ≤ 1 / h := by rwa [le_div_iff₀ hh, one_mul]
        linarith
      have e : 2 * (1 + 2 / (ϑ * h)) = 2 + 4 / ϑ * (1 / h) := by
        field_simp
        ring
      rw [e, add_mul]
      linarith
    refine h2.trans ((mul_le_mul_of_nonneg_left hhalf (by positivity)).trans_eq ?_)
    ring
  have hfin : (m : ℝ) ^ 2 * ∑ z, f z * Real.exp (-(ϑ * h * torusDist x z)) ≤
      (m : ℝ) ^ 2 * (Real.exp ϑ * (4 + 8 / ϑ) ^ 2 * R) := by
    refine key.trans ?_
    calc _ ≤ Real.exp ϑ * R * ((4 + 8 / ϑ) * m) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hexp R0)
            (pow_le_pow_left₀ (by positivity) hfac 2) (by positivity)
            (mul_nonneg (Real.exp_pos _).le R0)
      _ = _ := by ring
  have := le_of_mul_le_mul_left hfin (by positivity)
  simpa only [mul_assoc] using this

/-- `(2 + log u)^j ≤ u` for `u ≥ (2j+4)^{2j}`: the weight of order `j` across the range `O(ℓ')`
of §23.4 [sub:warm-lift-4]. -/
private lemma weightIn_log {u : ℝ} {j : ℕ} (hu1 : 1 ≤ u)
    (hu : (2 * (j : ℝ) + 4) ^ (2 * j) ≤ u) : (2 + Real.log u) ^ j ≤ u := by
  have hu0 : 0 < u := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (j : ℝ) + 2) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by
    rw [hε]
    positivity
  obtain ⟨a, ha⟩ : ∃ a, a = u ^ ε := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Real.one_le_rpow hu1 ε0.le
  have a2 : a ^ (2 * j + 2) = u := by
    rw [ha, ← Real.rpow_mul_natCast hu0.le]
    have : ε * ((2 * j + 2 : ℕ) : ℝ) = 1 := by
      rw [hε]
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have h1 : Real.log u ≤ a / ε := ha ▸ Real.log_le_rpow_div hu0.le ε0
  have h2 : 2 + Real.log u ≤ (2 * (j : ℝ) + 4) * a := by
    have : a / ε = (2 * (j : ℝ) + 2) * a := by
      rw [hε]
      field_simp
    linarith
  have h3 : 0 ≤ 2 + Real.log u := by
    have := Real.log_nonneg hu1
    linarith
  refine (pow_le_pow_left₀ h3 h2 j).trans ?_
  rw [mul_pow]
  have h4 : (a ^ j) ^ 2 ≤ u := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ a1 (by omega : j * 2 ≤ 2 * j + 2)).trans a2.le
  refine le_of_pow_le_pow_left₀ two_ne_zero hu0.le ?_
  rw [mul_pow, ← pow_mul (2 * (j : ℝ) + 4), mul_comm j 2, sq u]
  exact mul_le_mul hu h4 (sq_nonneg _) hu0.le

/-! ### The primed kernel and its lift -/

/-- The scalar part `h²(iu⁷ − b_wν)` of `V'` before (23.11) [eq:G50] has modulus at most
`h²(u⁷ + 2)` if `|ν| ≤ 2u`. -/
private lemma weightIn_scalar {u h : ℝ} {ν : ℂ} (hu : 1 ≤ u) (hν : ‖ν‖ ≤ 2 * u) :
    ‖((h ^ 2 : ℝ) : ℂ) * (((u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw u : ℂ) * ν)‖ ≤
      h ^ 2 * (u ^ 7 + 2) := by
  have hu0 : 0 < u := by linarith
  have hb0 : 0 ≤ liftBw u := div_nonneg (Real.exp_pos _).le hu0.le
  have hb1 : liftBw u ≤ 1 / u := by
    refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 ?_) hu0.le
    linarith [Real.log_nonneg hu]
  have hbν : liftBw u * ‖ν‖ ≤ 2 := by
    refine (mul_le_mul hb1 hν (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (sq_nonneg _)
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hu0.le _)]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0]
    exact hbν

/-- (23.18) [eq:G57] for the primed kernel at one point: `G' = F' − F'V'G'`, the squares of the
column sums of `V'` against the weighted column of `G'`, and the decay of `F'`. -/
private lemma weightIn_primed {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) {b B : ℝ} (hg : P.Grid c b B) (hH : P.Host c) {j : ℕ}
    (hmom : P.MomIn' c (j + 5)) {C₀ ϑ : ℝ} (hϑ : 0 < ϑ)
    (hdec : ∀ x y, ‖P.F' x y‖ ≤ P.u ^ C₀ * Real.exp (-(ϑ * (P.h' * torusDist x y))))
    (hu : 20 + 2 * c.Cq + Real.exp (ϑ / 2) * (4 + 16 / ϑ) ^ 2 + 2 ^ (2 * j + 5) * (2 * c.Yp) +
      (2 * (j : ℝ) + 4) ^ (2 * j) + 2 * j / ϑ + c.ym ≤ P.u) (a o : Site l') :
    (1 + P.dat'.rho a o) ^ j * ‖P.dat'.G a o‖ ≤ P.u ^ (C₀ + 13 * c.κ / 4 + 42) := by
  have hCq := hc.diag
  have hym := hc.center.1
  have hYp : 0 < c.Yp := hym.trans_le hc.center.2
  have n1 : 0 ≤ Real.exp (ϑ / 2) * (4 + 16 / ϑ) ^ 2 := by positivity
  have n2 : (0 : ℝ) ≤ 2 ^ (2 * j + 5) * (2 * c.Yp) := by positivity
  have n3 : (0 : ℝ) ≤ (2 * (j : ℝ) + 4) ^ (2 * j) := by positivity
  have n4 : (0 : ℝ) ≤ 2 * j / ϑ := by positivity
  have hu20 : 20 ≤ P.u := by linarith
  have huCq : 2 * c.Cq ≤ P.u := by linarith
  have huC : Real.exp (ϑ / 2) * (4 + 16 / ϑ) ^ 2 ≤ P.u := by linarith
  have huY : 2 ^ (2 * j + 5) * (2 * c.Yp) ≤ P.u := by linarith
  have hulog : (2 * (j : ℝ) + 4) ^ (2 * j) ≤ P.u := by linarith
  have huϑ : 2 * j / ϑ ≤ P.u := by linarith
  have huym : c.ym ≤ P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hh0, hh1⟩ := hg.scale'.mesh
  have hh0' := hg.scale.mesh.1
  obtain ⟨-, -, -, hG, hm, hβ⟩ := point_host hc hu1 hg hH
  have hrho := (weightIn_state hu0 hh0 hm hβ).2
  have hlog : 0 ≤ Real.log P.u := Real.log_nonneg hu1
  -- the resolvent identity
  have hres : P.dat'.G = P.F' - P.F' * P.V' * P.dat'.G := by
    obtain ⟨M, hMd⟩ : ∃ M, M = fieldPencil (respHam P.X') 4 1
        (stdHt P.h' (P.u ^ 7) (P.d' / P.h' ^ 2)) := ⟨_, rfl⟩
    have hF : P.F' = M⁻¹ := by
      rw [hMd]
      rfl
    have hherm : (respHam P.X').IsHermitian :=
      hopping_isHermitian.add
        (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (P.X' x)))
    have hMu : IsUnit M.det := by
      rw [hMd, isUnit_iff_ne_zero]
      refine root_det_ne_zero hherm one_pos fun x => ?_
      have e : (stdHt P.h' (P.u ^ 7) (P.d' / P.h' ^ 2) x).im = P.h' ^ 2 * P.u ^ 7 := by
        simp only [stdHt, Complex.im_ofReal_mul, Complex.sub_im, Complex.mul_I_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      rw [e]
      positivity
    have hN : IsUnit P.pen'.det := by
      unfold LiftData.pen'
      exact hH.root.1
    have hpen : P.pen' = M + P.V' := by
      rw [hMd]
      exact (point_pencil P hu0 hh0' hh0).2
    have h1 : M⁻¹ * (P.pen' * P.pen'⁻¹) = M⁻¹ := by rw [mul_nonsing_inv _ hN, Matrix.mul_one]
    have h2 : P.pen' * P.pen'⁻¹ = (M + P.V') * P.pen'⁻¹ := by rw [← hpen]
    rw [h2, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, nonsing_inv_mul _ hMu,
      Matrix.one_mul, ← Matrix.mul_assoc] at h1
    rw [hG, hF]
    exact eq_sub_of_add_eq h1
  have hbound : ‖P.dat'.G a o‖ ≤
      ‖P.F' a o‖ + ∑ z, ‖P.F' a z‖ * ∑ w, ‖P.V' z w‖ * ‖P.dat'.G w o‖ := by
    conv_lhs => rw [hres]
    rw [Matrix.sub_apply]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul, Matrix.mul_apply]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_mul _ _).le)) (norm_nonneg _)
  -- the weight across `V'`
  have hρ := weightIn_rho_nonneg P.dat'
  have hwpos : ∀ x y, 0 ≤ (1 + P.dat'.rho x y) ^ j := fun x y =>
    pow_nonneg (by linarith [hρ x y]) _
  have hwV : ∀ z w, (1 + P.dat'.rho z w) ^ j * ‖P.V' z w‖ ≤ P.u * ‖P.V' z w‖ := by
    intro z w
    by_cases h0 : P.V' z w = 0
    · rw [h0, norm_zero, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hnear : P.h' * (torusDist z w : ℝ) ≤ P.u ^ 31 * (1 + Real.log P.u) := by
      by_cases hzw : z = w
      · have e : torusDist z w = 0 := by
          rw [hzw]
          simp [torusDist, cyclicDist]
        rw [e, Nat.cast_zero, mul_zero]
        exact mul_nonneg (pow_nonneg hu0.le _) (by linarith)
      by_cases hcell : ∃ i, (P.cg i).cell z = (P.cg i).cell w
      · obtain ⟨i, hi⟩ := hcell
        exact hmom.2 i z w hi
      refine absurd ?_ h0
      have h1 : ∀ i, P.Bl i z w = 0 := fun i => hH.layers.block i z w fun h => hcell ⟨i, h⟩
      unfold LiftData.V' residSum
      rw [Matrix.add_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.sum_apply,
        diagonal_apply_ne _ hzw, diagonal_apply_ne _ hzw, Finset.sum_eq_zero fun i _ => h1 i,
        add_zero, add_zero, neg_zero]
    have h1 : P.dat'.rho z w ≤ 1 + Real.log P.u := by
      rw [hrho, div_le_iff₀ (pow_pos hu0 31), mul_comm (1 + Real.log P.u)]
      exact hnear
    refine le_trans (pow_le_pow_left₀ (by linarith [hρ z w]) ?_ j) (weightIn_log hu1 hulog)
    linarith
  -- the weight on `F'`
  have hwF : ∀ z, (1 + P.dat'.rho a z) ^ j * ‖P.F' a z‖ ≤
      P.u ^ C₀ * Real.exp (-(ϑ / 2 * (P.h' * torusDist a z))) := by
    intro z
    have h1 : (1 + P.dat'.rho a z) ^ j ≤ Real.exp (ϑ / 2 * (P.h' * torusDist a z)) := by
      refine (pow_le_pow_left₀ (by linarith [hρ a z])
        (by linarith [Real.add_one_le_exp (P.dat'.rho a z)] :
          1 + P.dat'.rho a z ≤ Real.exp (P.dat'.rho a z)) j).trans ?_
      rw [← Real.exp_natCast_mul, Real.exp_le_exp, hrho]
      have h2 : 2 * (j : ℝ) ≤ ϑ * P.u ^ 31 := by
        have h5 := mul_le_mul_of_nonneg_left (le_self_pow₀ hu1 (by norm_num : 31 ≠ 0)) hϑ.le
        rw [div_le_iff₀ hϑ] at huϑ
        linarith
      have h3 : 0 ≤ P.h' * (torusDist a z : ℝ) := mul_nonneg hh0.le (Nat.cast_nonneg _)
      rw [mul_div_assoc', div_le_iff₀ (pow_pos hu0 31)]
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      linear_combination h4 / 2
    refine (mul_le_mul h1 (hdec a z) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  -- the sum over a unit square against the column of `G'`
  obtain ⟨g, hg'⟩ : ∃ g : Site l' → ℝ,
      g = fun w => (1 + P.dat'.rho w o) ^ j * ‖P.dat'.G w o‖ := ⟨_, rfl⟩
  have g0 : ∀ w, 0 ≤ g w := fun w => by
    rw [hg']
    exact mul_nonneg (hwpos w o) (norm_nonneg _)
  obtain ⟨f, hf⟩ : ∃ f : Site l' → ℝ, f = fun z => ∑ w, ‖P.V' z w‖ * g w := ⟨_, rfl⟩
  have f0 : ∀ z, 0 ≤ f z := fun z => by
    rw [hf]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (norm_nonneg _) (g0 w)
  obtain ⟨R, hR⟩ : ∃ R, R = P.u ^ (13 * c.κ / 4 + 77 / 2) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ Real.one_le_rpow hu1 (by linarith [hc.power])
  have hboxes : ∀ (v : Site l') (m : ℕ), 1 ≤ m → m ≤ l' → P.h' * m ≤ 1 →
      ∑ z ∈ Packet.latBox v m m, f z ≤ R := by
    intro v m hm1 hml hhm
    have hcol : ∑ w, g w ^ 2 ≤ P.u ^ (62 + c.κ / 2) / P.h' ^ 2 := by
      rw [le_div_iff₀ (pow_pos hh0 2), mul_comm, hg']
      exact weightIn_column hc hg hH hmom.1 hu1 huY o
    have hν : ∀ x : Site l', ‖P.ν x‖ ≤ 2 * P.u := fun x => by
      have h1 := hH.near.2.2 x
      have h2 := hH.near.2.1
      have h3 := hH.center.2.2
      have h4 : ‖P.ν x‖ ≤ ‖P.m‖ + ‖P.ν x - P.m‖ := by
        have h := norm_add_le P.m (P.ν x - P.m)
        rwa [add_sub_cancel] at h
      linarith
    have hmass : ∑ w, (∑ z ∈ Packet.latBox v m m, ‖P.V' z w‖) ^ 2 ≤
        (P.u ^ c.κ + 1) * ((P.u ^ c.κ) ^ 5 + 2 * c.Cq + 2 * (P.u ^ 7 + 2) ^ 2) * P.h' ^ 2 :=
      weightIn_mass_sq hh0 hH.layers hH.diag
        (fun x => weightIn_scalar hu1 (hν x)) v hm1 hml hhm
    have hpow : (P.u ^ c.κ + 1) * ((P.u ^ c.κ) ^ 5 + 2 * c.Cq + 2 * (P.u ^ 7 + 2) ^ 2) ≤
        P.u ^ (6 * c.κ + 15) := by
      obtain ⟨K, hK⟩ : ∃ K, K = P.u ^ c.κ := ⟨_, rfl⟩
      have K1 : 1 ≤ K := hK ▸ Real.one_le_rpow hu1 (by linarith [hc.power])
      have e : P.u ^ (6 * c.κ + 15) = K ^ 6 * P.u ^ 15 := by
        rw [Real.rpow_add hu0, hK, ← Real.rpow_mul_natCast hu0.le,
          show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        congr 2
        push_cast
        ring
      rw [e, ← hK]
      have h7 : 2 ≤ P.u ^ 7 := (le_trans (by linarith) (le_self_pow₀ hu1 (by norm_num : 7 ≠ 0)))
      have h14 : P.u ≤ P.u ^ 14 := le_self_pow₀ hu1 (by norm_num)
      have h1 : (P.u ^ 7 + 2) ^ 2 ≤ 4 * P.u ^ 14 := by
        have h2 := pow_le_pow_left₀ (by positivity)
          (by linarith : P.u ^ 7 + 2 ≤ 2 * P.u ^ 7) 2
        refine h2.trans_eq ?_
        ring
      have K5 : 1 ≤ K ^ 5 := one_le_pow₀ K1
      have u14 : 0 ≤ P.u ^ 14 := by positivity
      have h3 : K ^ 5 + 2 * c.Cq + 2 * (P.u ^ 7 + 2) ^ 2 ≤ 10 * (K ^ 5 * P.u ^ 14) := by
        have h4 : K ^ 5 ≤ K ^ 5 * P.u ^ 14 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu1)
        have h5 : P.u ^ 14 ≤ K ^ 5 * P.u ^ 14 := le_mul_of_one_le_left u14 K5
        linarith
      have h6 : 0 ≤ K ^ 5 + 2 * c.Cq + 2 * (P.u ^ 7 + 2) ^ 2 := by positivity
      calc (K + 1) * (K ^ 5 + 2 * c.Cq + 2 * (P.u ^ 7 + 2) ^ 2)
          ≤ (2 * K) * (10 * (K ^ 5 * P.u ^ 14)) :=
            mul_le_mul (by linarith) h3 h6 (by positivity)
        _ = 20 * (K ^ 6 * P.u ^ 14) := by ring
        _ ≤ P.u * (K ^ 6 * P.u ^ 14) := mul_le_mul_of_nonneg_right hu20 (by positivity)
        _ = K ^ 6 * P.u ^ 15 := by ring
    have e : ∑ z ∈ Packet.latBox v m m, f z =
        ∑ w, (∑ z ∈ Packet.latBox v m m, ‖P.V' z w‖) * g w := by
      rw [hf]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun w => ∑ z ∈ Packet.latBox v m m, ‖P.V' z w‖) g
    have hR2 : R ^ 2 = P.u ^ (6 * c.κ + 15) * P.u ^ (62 + c.κ / 2) := by
      rw [hR, ← Real.rpow_mul_natCast hu0.le, ← Real.rpow_add hu0]
      congr 1
      push_cast
      ring
    have h5 : (∑ z ∈ Packet.latBox v m m, f z) ^ 2 ≤ R ^ 2 := by
      rw [e, hR2]
      refine hCS.trans ?_
      have h6 := mul_le_mul (hmass.trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))) hcol
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hu0.le _) (sq_nonneg _))
      refine h6.trans_eq ?_
      field_simp
    exact le_of_pow_le_pow_left₀ two_ne_zero (zero_le_one.trans hR1) h5
  have hsum := weightIn_exp_sum f0 hh0 hh1 (by linarith [hg.scale'.side]) (half_pos hϑ) hboxes a
  have hconst : Real.exp (ϑ / 2) * (4 + 8 / (ϑ / 2)) ^ 2 =
      Real.exp (ϑ / 2) * (4 + 16 / ϑ) ^ 2 := by
    rw [div_div_eq_mul_div]
    norm_num
  rw [hconst] at hsum
  -- the two terms
  have huC0 : 0 ≤ P.u ^ C₀ := Real.rpow_nonneg hu0.le _
  have first : (1 + P.dat'.rho a o) ^ j * ‖P.F' a o‖ ≤ P.u ^ C₀ := by
    refine (mul_le_mul_of_nonneg_left (hdec a o) (hwpos a o)).trans ?_
    refine le_trans ?_ (le_of_eq (mul_one (P.u ^ C₀)))
    have h1 := hwF o
    have h2 : (1 + P.dat'.rho a o) ^ j ≤ Real.exp (ϑ * (P.h' * torusDist a o)) := by
      refine (pow_le_pow_left₀ (by linarith [hρ a o])
        (by linarith [Real.add_one_le_exp (P.dat'.rho a o)] :
          1 + P.dat'.rho a o ≤ Real.exp (P.dat'.rho a o)) j).trans ?_
      rw [← Real.exp_natCast_mul, Real.exp_le_exp, hrho]
      have h3 : (j : ℝ) ≤ ϑ * P.u ^ 31 := by
        have h5 := mul_le_mul_of_nonneg_left (le_self_pow₀ hu1 (by norm_num : 31 ≠ 0)) hϑ.le
        rw [div_le_iff₀ hϑ] at huϑ
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have h4 : 0 ≤ P.h' * (torusDist a o : ℝ) := mul_nonneg hh0.le (Nat.cast_nonneg _)
      rw [mul_div_assoc', div_le_iff₀ (pow_pos hu0 31)]
      have h5 := mul_le_mul_of_nonneg_right h3 h4
      linear_combination h5
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ huC0
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have term : ∀ z w, (1 + P.dat'.rho a o) ^ j *
      (‖P.F' a z‖ * (‖P.V' z w‖ * ‖P.dat'.G w o‖)) ≤
      (P.u ^ C₀ * P.u) * (‖P.V' z w‖ * g w *
        Real.exp (-(ϑ / 2 * (P.h' * torusDist a z)))) := by
    intro z w
    have h1 : (1 + P.dat'.rho a o) ^ j ≤ (1 + P.dat'.rho a z) ^ j *
        (1 + P.dat'.rho z w) ^ j * (1 + P.dat'.rho w o) ^ j := by
      refine (weightIn_weight_le P.dat' j a w o).trans ?_
      exact mul_le_mul_of_nonneg_right (weightIn_weight_le P.dat' j a z w) (hwpos w o)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    have e1 : (1 + P.dat'.rho a z) ^ j * (1 + P.dat'.rho z w) ^ j * (1 + P.dat'.rho w o) ^ j *
        (‖P.F' a z‖ * (‖P.V' z w‖ * ‖P.dat'.G w o‖)) =
        ((1 + P.dat'.rho a z) ^ j * ‖P.F' a z‖) *
          ((1 + P.dat'.rho z w) ^ j * ‖P.V' z w‖) * g w := by
      rw [hg']
      ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (hwF z) (hwV z w)
      (mul_nonneg (hwpos z w) (norm_nonneg _))
      (mul_nonneg huC0 (Real.exp_pos _).le)) (g0 w)).trans_eq ?_
    ring
  have second : (1 + P.dat'.rho a o) ^ j *
      (∑ z, ‖P.F' a z‖ * ∑ w, ‖P.V' z w‖ * ‖P.dat'.G w o‖) ≤
      (P.u ^ C₀ * P.u) * ∑ z, f z * Real.exp (-(ϑ / 2 * (P.h' * torusDist a z))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, hf]
    dsimp only
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => term z w
  have total : (1 + P.dat'.rho a o) ^ j * ‖P.dat'.G a o‖ ≤
      P.u ^ C₀ + (P.u ^ C₀ * P.u) * (P.u * R) := by
    refine (mul_le_mul_of_nonneg_left hbound (hwpos a o)).trans ?_
    rw [mul_add]
    refine add_le_add first (second.trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg huC0 hu0.le)))
    exact hsum.trans (mul_le_mul_of_nonneg_right huC (zero_le_one.trans hR1))
  have hfin : P.u ^ C₀ + (P.u ^ C₀ * P.u) * (P.u * R) ≤ P.u ^ C₀ * (P.u ^ 3 * R) := by
    have h1 : 1 ≤ P.u ^ 2 * R :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hR1
    have h2 : 2 * (P.u ^ 2 * R) ≤ P.u * (P.u ^ 2 * R) :=
      mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans h1)
    have h3 : 1 + P.u ^ 2 * R ≤ P.u ^ 3 * R := by
      have e : P.u * (P.u ^ 2 * R) = P.u ^ 3 * R := by ring
      linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 huC0)
    ring
  refine (total.trans hfin).trans ?_
  have e : P.u ^ C₀ * (P.u ^ 3 * R) = P.u ^ (C₀ + (3 + (13 * c.κ / 4 + 77 / 2))) := by
    rw [Real.rpow_add hu0, Real.rpow_add hu0, hR, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)

/-- (23.18) [eq:G57]: `|PG'Pᵗ|_{j,max} ≤ C_ju^{C₂}` with `C₂` independent of `j`, `b` and `B`. -/
theorem weight_lift (c : LiftPar) (hc : c.Ok) : ∃ C₂ : ℝ, 0 < C₂ ∧
    LiftFor c fun j _ _ _ _ P => P.MomIn' c (j + 5) →
      WMaxLe P.dat j (liftP P.a₀ * P.dat'.G * (liftP P.a₀)ᵀ) (P.u ^ C₂) := by
  obtain ⟨C₀, ϑ, hC₀, hϑ, hdec⟩ := decay_high
  have hκ := hc.power
  refine ⟨C₀ + 13 * c.κ / 4 + 43, by linarith, 0, 0, fun _ _ => ⟨0, fun B hB j =>
    ⟨20 + 2 * c.Cq + Real.exp (ϑ / 2) * (4 + 16 / ϑ) ^ 2 + 2 ^ (2 * j + 5) * (2 * c.Yp) +
      (2 * (j : ℝ) + 4) ^ (2 * j) + 2 * j / ϑ + c.ym + 2 ^ j,
      fun l l' _ _ P hu hP hmom x y => ?_⟩⟩⟩
  have hCq := hc.diag
  have hym := hc.center.1
  have hYp : 0 < c.Yp := hym.trans_le hc.center.2
  have n1 : 0 ≤ Real.exp (ϑ / 2) * (4 + 16 / ϑ) ^ 2 := by positivity
  have n2 : (0 : ℝ) ≤ 2 ^ (2 * j + 5) * (2 * c.Yp) := by positivity
  have n3 : (0 : ℝ) ≤ (2 * (j : ℝ) + 4) ^ (2 * j) := by positivity
  have n4 : (0 : ℝ) ≤ 2 * j / ϑ := by positivity
  have n5 : (0 : ℝ) ≤ 2 ^ j := by positivity
  have hu20 : 20 ≤ P.u := by linarith
  have hu2j : (2 : ℝ) ^ j ≤ P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have hg := hP.grid
  obtain ⟨hh0, -⟩ := hg.scale.mesh
  obtain ⟨hh0', -⟩ := hg.scale'.mesh
  have hd := hg.energy
  have hF : ∀ a b, ‖P.F' a b‖ ≤ P.u ^ C₀ * Real.exp (-(ϑ * (P.h' * torusDist a b))) :=
    hdec l' P.u P.h' (P.d' / P.h' ^ 2) P.X' (by linarith) hg.scale' hP.close.form'
      (div_nonneg hd.2.2.1 (sq_nonneg _)) ((div_le_one (pow_pos hh0' 2)).2 hd.2.2.2)
  have key := weightIn_primed hc hg hP.host hmom hϑ hF (by linarith)
    (fibreSite P.a₀ x) (fibreSite P.a₀ y)
  have hentry : (liftP P.a₀ * P.dat'.G * (liftP P.a₀)ᵀ) x y =
      P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ y) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, liftP, Matrix.transpose_apply, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [hentry]
  -- the two distances
  have hm : P.dat.m = P.u := by
    unfold LiftData.dat stateData'
    exact one_div_one_div _
  have hβ : P.dat.β = warmBeta P.u P.h := by
    unfold LiftData.dat stateData'
    exact (point_scale (l := l) hu1 hh0).2.1.symm
  obtain ⟨-, -, -, -, hm', hβ'⟩ := point_host hc hu1 hg hP.host
  have hrho := (weightIn_state hu0 hh0 hm hβ).2 x y
  have hrho' := (weightIn_state hu0 hh0' hm' hβ').2 (fibreSite P.a₀ x) (fibreSite P.a₀ y)
  have hη : P.η ≤ 8 := by
    have h1 : P.u ^ (-B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
    linarith [hg.tol]
  have hdist : P.dat.rho x y ≤ P.dat'.rho (fibreSite P.a₀ x) (fibreSite P.a₀ y) + 1 := by
    have h1 := (abs_le.1 (hg.map.dist x y)).1
    have h2 : 8 ≤ P.u ^ 31 :=
      le_trans (by linarith) (le_self_pow₀ hu1 (by norm_num : 31 ≠ 0))
    rw [hrho, hrho', div_le_iff₀ (pow_pos hu0 31), add_mul, one_mul,
      div_mul_cancel₀ _ (pow_pos hu0 31).ne']
    linarith
  have hρ := weightIn_rho_nonneg P.dat x y
  have hρ' := weightIn_rho_nonneg P.dat' (fibreSite P.a₀ x) (fibreSite P.a₀ y)
  have h1 : (1 + P.dat.rho x y) ^ j ≤
      2 ^ j * (1 + P.dat'.rho (fibreSite P.a₀ x) (fibreSite P.a₀ y)) ^ j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) j
  refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul hu2j key
    (mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)) hu0.le).trans_eq ?_
  rw [show C₀ + 13 * c.κ / 4 + 43 = (C₀ + 13 * c.κ / 4 + 42) + 1 by ring,
    Real.rpow_add hu0 (C₀ + 13 * c.κ / 4 + 42), Real.rpow_one, mul_comm]

end AndersonEdge
