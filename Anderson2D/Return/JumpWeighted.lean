module

public import Anderson2D.Return.JumpBlock
public import Anderson2D.Return.JumpUnweighted
public import Anderson2D.Stage.Interp

/-!
# The weighted lines of a jump

(15.5) [co:weighted] after Hölder interpolation at a fraction `θ`, in the weights `c` and
`c⁺`, from (15.13) [co:unweighted], (15.15) [co:block] and (15.16) [co:conj].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The torus distance -/

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private theorem jumpWeighted_cyc_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private theorem jumpWeighted_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The cyclic distance is symmetric. -/
private theorem jumpWeighted_cyc_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  rw [jumpWeighted_cyc_eq, jumpWeighted_cyc_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The triangle inequality for the cyclic distance. -/
private theorem jumpWeighted_cyc_tri (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [jumpWeighted_cyc_eq, jumpWeighted_cyc_eq, jumpWeighted_cyc_eq]
  have h := jumpWeighted_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The torus distance is symmetric. -/
private theorem jumpWeighted_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, jumpWeighted_cyc_comm x.1, jumpWeighted_cyc_comm x.2]

/-- The triangle inequality for the torus distance. -/
private theorem jumpWeighted_dist_tri (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := jumpWeighted_cyc_tri x.1 y.1 z.1
  have h2 := jumpWeighted_cyc_tri x.2 y.2 z.2
  simp only [torusDist]
  omega

/-! ### The distance to a set and its weights -/

/-- The distance `min_{y ∈ I} dist(·, y)` to a nonempty set is nonnegative and `1`-Lipschitz. -/
private theorem jumpWeighted_lip (I : Finset (Site l)) (hI : I.Nonempty) :
    LipOne (fun z => I.inf' hI (fun y => (torusDist z y : ℝ))) := by
  have key : ∀ a b : Site l, I.inf' hI (fun y => (torusDist a y : ℝ)) ≤
      I.inf' hI (fun y => (torusDist b y : ℝ)) + torusDist a b := by
    intro a b
    obtain ⟨y, hy, hyb⟩ := Finset.exists_mem_eq_inf' hI (fun y => (torusDist b y : ℝ))
    rw [hyb]
    have h1 : I.inf' hI (fun y => (torusDist a y : ℝ)) ≤ torusDist a y := Finset.inf'_le _ hy
    have h2 : torusDist a y ≤ torusDist b y + torusDist a b := by
      have := jumpWeighted_dist_tri a b y
      omega
    have h2' : (torusDist a y : ℝ) ≤ torusDist b y + torusDist a b := by exact_mod_cast h2
    linarith
  refine ⟨fun z => Finset.le_inf' hI _ fun y _ => Nat.cast_nonneg _, fun a b => ?_⟩
  have h1 := key a b
  have h2 := key b a
  rw [jumpWeighted_dist_comm b a] at h2
  rw [abs_le]
  constructor <;> linarith

omit [NeZero l] in
/-- The distance to a set vanishes on the set. -/
private theorem jumpWeighted_dist_zero (I : Finset (Site l)) (hI : I.Nonempty) (z : Site l)
    (hz : z ∈ I) : I.inf' hI (fun y => (torusDist z y : ℝ)) = 0 := by
  apply le_antisymm
  · have := Finset.inf'_le (fun y => (torusDist z y : ℝ)) hz
    have h0 : torusDist z z = 0 := by simp [torusDist, cyclicDist]
    rw [h0, Nat.cast_zero] at this
    exact this
  · exact Finset.le_inf' hI _ fun y _ => Nat.cast_nonneg _

/-- The weight `w_I` of (15.5) [co:weighted] is the conjugation `W` of (14.3) at the positive
sign for the distance to `I`. -/
private theorem jumpWeighted_setWeight_eq (d : RespData l) (q bS R : ℝ) (I : Finset (Site l))
    (hI : I.Nonempty) :
    setWeight d q bS R I =
      expWeight d q bS R 1 (fun z => I.inf' hI (fun y => (torusDist z y : ℝ))) := by
  unfold setWeight expWeight
  congr 1
  funext z
  rw [one_mul]
  have e : rhoSet d z I = I.inf' hI (fun y => (torusDist z y : ℝ)) * Real.sqrt d.h := by
    rw [rhoSet, ← Finset.inf'_eq_csInf_image I hI]
    obtain ⟨y₀, hy₀, e₀⟩ := Finset.exists_mem_eq_inf' hI (fun y => (torusDist z y : ℝ))
    obtain ⟨y₁, hy₁, e₁⟩ := Finset.exists_mem_eq_inf' hI (fun y => d.rho z y)
    rw [e₀, e₁]
    apply le_antisymm
    · have := Finset.inf'_le (fun y => d.rho z y) hy₀
      rw [e₁] at this
      exact this
    · have := Finset.inf'_le (fun y => (torusDist z y : ℝ)) hy₁
      rw [e₀] at this
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  rw [e]

/-- The singleton distance is the distance to the site. -/
private theorem jumpWeighted_dist_single (x : Site l) :
    (fun z => ({x} : Finset (Site l)).inf' (Finset.singleton_nonempty x)
      (fun y => (torusDist z y : ℝ))) = fun z => (torusDist x z : ℝ) := by
  funext z
  rw [Finset.inf'_singleton, jumpWeighted_dist_comm]

/-- `W⁻¹` fixes the vectors supported where `F` vanishes. -/
private theorem jumpWeighted_expWeight_restr (d : RespData l) (q bS R : ℝ) (F : Site l → ℝ)
    (hb : 0 < bS) (I : Finset (Site l)) (hF : ∀ z ∈ I, F z = 0) (v : Site l → ℂ) :
    expWeight d q bS R (-1) F *ᵥ (restr I *ᵥ v) = restr I *ᵥ v := by
  funext z
  simp only [expWeight, restr, mulVec_diagonal]
  by_cases hz : z ∈ I
  · simp [hz, hF z hz, Real.zero_rpow hb.ne']
  · simp [hz]

/-- A conjugated bound `‖WMW⁻¹‖ ≤ s` gives `‖WM1_Iv‖₂ ≤ s‖1_Iv‖₂` when `F` vanishes on `I`. -/
private theorem jumpWeighted_conj_apply (d : RespData l) (q bS R : ℝ) (F : Site l → ℝ)
    (M : Matrix (Site l) (Site l) ℂ) (s : ℝ) (hb : 0 < bS) (I : Finset (Site l))
    (hF : ∀ z ∈ I, F z = 0)
    (hM : OpNormLe (expWeight d q bS R 1 F * M * expWeight d q bS R (-1) F) s)
    (v : Site l → ℂ) :
    ∑ a, ‖(expWeight d q bS R 1 F *ᵥ (M *ᵥ (restr I *ᵥ v))) a‖ ^ 2 ≤
      s ^ 2 * ∑ a, ‖(restr I *ᵥ v) a‖ ^ 2 := by
  have h := hM (restr I *ᵥ v)
  rwa [← mulVec_mulVec, ← mulVec_mulVec, jumpWeighted_expWeight_restr d q bS R F hb I hF] at h

/-- The weight `W` at the positive sign grows with the rate. -/
private theorem jumpWeighted_expWeight_mono (d : RespData l) {q q' bS R : ℝ} (F : Site l → ℝ)
    (hF : ∀ z, 0 ≤ F z) (hR : 0 < R) (hqq : q ≤ q') (v : Site l → ℂ) (a : Site l) :
    ‖(expWeight d q bS R 1 F *ᵥ v) a‖ ≤ ‖(expWeight d q' bS R 1 F *ᵥ v) a‖ := by
  simp only [expWeight, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), one_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right hqq
    (Real.rpow_nonneg (div_nonneg (mul_nonneg (hF a) (Real.sqrt_nonneg _)) hR.le) _)

/-- The column `M1_{{x}}𝟙 = Me_x`. -/
private theorem jumpWeighted_single (x : Site l) :
    (restr {x} *ᵥ fun _ => (1 : ℂ)) = Pi.single x 1 := by
  funext z
  simp [restr, mulVec_diagonal, Pi.single_apply]

/-- The column `M1_{{x}}𝟙 = Me_x`. -/
private theorem jumpWeighted_col (M : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    M *ᵥ (restr {x} *ᵥ fun _ => 1) = fun z => M z x := by
  rw [jumpWeighted_single, mulVec_single_one]
  rfl

/-- `‖1_{{x}}𝟙‖₂² = 1`. -/
private theorem jumpWeighted_col_norm (x : Site l) :
    ∑ a, ‖(restr {x} *ᵥ fun _ => (1 : ℂ)) a‖ ^ 2 = 1 := by
  rw [jumpWeighted_single]
  simp [Pi.single_apply, apply_ite]

/-! ### Counting-vector norms -/

/-- `‖v‖_{2,c} = ‖v‖₂` for every `c`. -/
private theorem jumpWeighted_wNorm2 (c : Site l → ℝ) (v : Site l → ℂ) :
    wNorm 2 c v = Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_two]

/-- Minkowski's inequality in `ℓ²`. -/
private theorem jumpWeighted_l2_add (u v : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(u + v) a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖u a‖ ^ 2) + Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
  have := norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 v)
  simpa [EuclideanSpace.norm_eq] using this

/-- `‖av‖₂ = |a|‖v‖₂`. -/
private theorem jumpWeighted_l2_smul (b : ℂ) (v : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(b • v) a‖ ^ 2) = ‖b‖ * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
  have := norm_smul b (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))
  simpa [EuclideanSpace.norm_eq] using this

/-- From squares to norms: `Σ|u|² ≤ s²Σ|v|²` gives `‖u‖₂ ≤ s‖v‖₂` for `s ≥ 0`. -/
private theorem jumpWeighted_l2_of_sq {u v : Site l → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∑ a, ‖u a‖ ^ 2 ≤ s ^ 2 * ∑ a, ‖v a‖ ^ 2) :
    Real.sqrt (∑ a, ‖u a‖ ^ 2) ≤ s * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
  calc Real.sqrt (∑ a, ‖u a‖ ^ 2) ≤ Real.sqrt (s ^ 2 * ∑ a, ‖v a‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = s * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

/-- `‖·‖₂` is monotone in the moduli of the entries. -/
private theorem jumpWeighted_l2_mono {u v : Site l → ℂ} (h : ∀ a, ‖u a‖ ≤ ‖v a‖) :
    Real.sqrt (∑ a, ‖u a‖ ^ 2) ≤ Real.sqrt (∑ a, ‖v a‖ ^ 2) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2)

/-- `‖·‖_{p,c} ≥ 0`. -/
private theorem jumpWeighted_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (v : Site l → ℂ) : 0 ≤ wNorm p c v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖·‖_{p,c}` is monotone in the moduli of the entries, `p > 0`. -/
private theorem jumpWeighted_wNorm_mono {p : ℝ} (hp : 0 < p) {c : Site l → ℝ}
    (hc : ∀ a, 0 < c a) {u v : Site l → ℂ} (h : ∀ a, ‖u a‖ ≤ ‖v a‖) :
    wNorm p c u ≤ wNorm p c v := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (h a) hp.le) (Real.rpow_nonneg (hc a).le _))
    (by positivity)

/-- The fourth power of `‖u‖_{4,c}` is `Σ c⁻¹|u|⁴`. -/
private theorem jumpWeighted_wNorm4_pow (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
    wNorm 4 c u ^ 4 = ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 := by
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖u a‖ ^ (4 : ℝ) = (c a)⁻¹ * ‖u a‖ ^ 4 := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hS : 0 ≤ ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a).le) (by positivity)
  unfold wNorm
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖v‖_{4,c} ≤ κ‖v‖₂` when `κ⁴c ≥ 1`. -/
private theorem jumpWeighted_l4_le (c : Site l → ℝ) (hc : ∀ a, 0 < c a) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκc : ∀ a, 1 ≤ κ ^ 4 * c a) (v : Site l → ℂ) :
    wNorm 4 c v ≤ κ * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
  set S := ∑ a, ‖v a‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hci : ∀ a, (c a)⁻¹ ≤ κ ^ 4 := fun a => by
    rw [inv_le_iff_one_le_mul₀ (hc a)]
    linarith [hκc a, mul_comm (κ ^ 4) (c a)]
  have h4 : ∑ a, ‖v a‖ ^ 4 ≤ S ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have : ‖v a‖ ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)
    calc ‖v a‖ ^ 4 = ‖v a‖ ^ 2 * ‖v a‖ ^ 2 := by ring
      _ ≤ ‖v a‖ ^ 2 * S := mul_le_mul_of_nonneg_left this (sq_nonneg _)
  have hpow : wNorm 4 c v ^ 4 ≤ (κ * Real.sqrt S) ^ 4 := by
    rw [jumpWeighted_wNorm4_pow c hc]
    have e : (κ * Real.sqrt S) ^ 4 = κ ^ 4 * S ^ 2 := by
      rw [mul_pow, show Real.sqrt S ^ 4 = (Real.sqrt S ^ 2) ^ 2 by ring, Real.sq_sqrt hS0]
    rw [e]
    calc ∑ a, (c a)⁻¹ * ‖v a‖ ^ 4 ≤ ∑ a, κ ^ 4 * ‖v a‖ ^ 4 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hci a) (by positivity)
      _ = κ ^ 4 * ∑ a, ‖v a‖ ^ 4 := by rw [Finset.mul_sum]
      _ ≤ κ ^ 4 * S ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  exact (pow_le_pow_iff_left₀ (jumpWeighted_wNorm_nonneg 4 hc v)
    (mul_nonneg hκ (Real.sqrt_nonneg _)) (by norm_num)).1 hpow

/-- Weighted Hölder: `Σ|x_a||y_a| ≤ ‖x‖_{4/3,c}‖y‖_{4,c}` for positive weights `c`. -/
private theorem jumpWeighted_holder (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (x y : Site l → ℂ) :
    ∑ a, ‖x a‖ * ‖y a‖ ≤ wNorm (4 / 3) c x * wNorm 4 c y := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 :=
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ : (4 : ℝ).HolderConjugate (4 / 3)).symm
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => c a ^ (1 / 4 : ℝ) * ‖x a‖) (g := fun a => c a ^ (-(1 / 4) : ℝ) * ‖y a‖)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have h1 : ∀ a, (c a ^ (1 / 4 : ℝ) * ‖x a‖) ^ (4 / 3 : ℝ) =
      c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
      ← Real.rpow_mul (hc a).le]
    norm_num
  have h2 : ∀ a, (c a ^ (-(1 / 4) : ℝ) * ‖y a‖) ^ (4 : ℝ) =
      c a ^ (1 - (4 : ℝ) / 2) * ‖y a‖ ^ (4 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
      ← Real.rpow_mul (hc a).le]
    norm_num
  have h3 : ∀ a, (c a ^ (1 / 4 : ℝ) * ‖x a‖) * (c a ^ (-(1 / 4) : ℝ) * ‖y a‖) =
      ‖x a‖ * ‖y a‖ := fun a => by
    have : c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ) = 1 := by
      rw [← Real.rpow_add (hc a)]
      simp
    calc _ = (c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ)) * (‖x a‖ * ‖y a‖) := by ring
      _ = _ := by rw [this, one_mul]
  simp only [h1, h2, h3] at hH
  exact hH

/-- `‖v‖₂ ≤ κ‖v‖_{4/3,c}` when `κ⁴c ≥ 1`. -/
private theorem jumpWeighted_l2_le_l43 (c : Site l → ℝ) (hc : ∀ a, 0 < c a) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκc : ∀ a, 1 ≤ κ ^ 4 * c a) (v : Site l → ℂ) :
    Real.sqrt (∑ a, ‖v a‖ ^ 2) ≤ κ * wNorm (4 / 3) c v := by
  set S := ∑ a, ‖v a‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 : Real.sqrt S * Real.sqrt S ≤ (κ * wNorm (4 / 3) c v) * Real.sqrt S := by
    rw [Real.mul_self_sqrt hS0]
    calc S = ∑ a, ‖v a‖ * ‖v a‖ := Finset.sum_congr rfl fun a _ => sq _
      _ ≤ wNorm (4 / 3) c v * wNorm 4 c v := jumpWeighted_holder c hc v v
      _ ≤ wNorm (4 / 3) c v * (κ * Real.sqrt S) :=
          mul_le_mul_of_nonneg_left (jumpWeighted_l4_le c hc hκ hκc v)
            (jumpWeighted_wNorm_nonneg _ hc v)
      _ = (κ * wNorm (4 / 3) c v) * Real.sqrt S := by ring
  rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hκ (jumpWeighted_wNorm_nonneg _ hc v)
  · exact le_of_mul_le_mul_right h1 h0

/-! ### Hölder in the weight -/

/-- Hölder in the weight at the fraction `q/q₁ ≤ θ`: from `‖v‖_{p,c} ≤ B` and
`‖w_I^{(q₁)}v‖_{p,c} ≤ BK` with `K ≥ 1`, `‖w_I^{(q)}v‖_{p,c} ≤ BK^θ`. -/
private theorem jumpWeighted_interp (d : RespData l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    {p : ℝ} (hp : 1 ≤ p) {q q₁ θ bS R : ℝ} (hq₁ : 0 < q₁) (hq : 0 ≤ q) (hqθ : q ≤ θ * q₁)
    (hθ1 : θ ≤ 1) (I : Finset (Site l)) (v : Site l → ℂ) {B K : ℝ} (hB : 0 ≤ B) (hK : 1 ≤ K)
    (h0 : wNorm p c v ≤ B) (h1 : wNorm p c (setWeight d q₁ bS R I *ᵥ v) ≤ B * K) :
    wNorm p c (setWeight d q bS R I *ᵥ v) ≤ B * K ^ θ := by
  set w : Site l → ℝ := fun z => Real.exp (q₁ * (rhoSet d z I / R) ^ bS) with hw
  set θ' := q / q₁ with hθ'
  have hθ'0 : 0 ≤ θ' := div_nonneg hq hq₁.le
  have hθ'θ : θ' ≤ θ := (div_le_iff₀ hq₁).2 hqθ
  have hθ'1 : θ' ≤ 1 := hθ'θ.trans hθ1
  have e1 : setWeight d q bS R I = wPow w θ' := by
    unfold setWeight wPow
    congr 1
    funext z
    rw [hw, ← Real.exp_mul,
      show q₁ * (rhoSet d z I / R) ^ bS * θ' = q * (rhoSet d z I / R) ^ bS by
        rw [hθ']; field_simp]
  have e2 : setWeight d q₁ bS R I = wPow w 1 := by
    unfold setWeight wPow
    simp [hw, Real.rpow_one]
  rw [e1]
  rw [e2] at h1
  have H := pcNorm_weight c w hc (fun z => Real.exp_pos _) p θ' hp ⟨hθ'0, hθ'1⟩ v
  have n0 : 0 ≤ pcNorm p c v := jumpWeighted_wNorm_nonneg p hc v
  have n1 : 0 ≤ pcNorm p c (wPow w 1 *ᵥ v) := jumpWeighted_wNorm_nonneg p hc _
  change pcNorm p c v ≤ B at h0
  change pcNorm p c (wPow w 1 *ᵥ v) ≤ B * K at h1
  change pcNorm p c (wPow w θ' *ᵥ v) ≤ B * K ^ θ
  have hK0 : 0 ≤ K := by linarith
  calc pcNorm p c (wPow w θ' *ᵥ v)
      ≤ pcNorm p c v ^ (1 - θ') * pcNorm p c (wPow w 1 *ᵥ v) ^ θ' := H
    _ ≤ B ^ (1 - θ') * (B * K) ^ θ' :=
        mul_le_mul (Real.rpow_le_rpow n0 h0 (by linarith)) (Real.rpow_le_rpow n1 h1 hθ'0)
          (Real.rpow_nonneg n1 _) (Real.rpow_nonneg hB _)
    _ = B * K ^ θ' := by
        rw [Real.mul_rpow hB hK0, ← mul_assoc,
          ← Real.rpow_add' hB (by rw [sub_add_cancel]; exact one_ne_zero), sub_add_cancel,
          Real.rpow_one]
    _ ≤ B * K ^ θ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK hθ'θ) hB

/-! ### The continued state -/

/-- The pencil of (15.10) [co:wood] depends on `(J, Φ)` only through `JΦJᵀ`. -/
private theorem jumpWeighted_pencil_eq (L J Φ : Matrix (Site l) (Site l) ℝ) (v : Site l → ℂ) :
    CommonJump.pencil L J Φ v = CommonJump.pencil L 1 (J * Φ * Jᵀ) v := by
  simp [CommonJump.pencil]

/-- The diagonal map depends on `(J, Φ)` only through `JΦJᵀ`. -/
private theorem jumpWeighted_fieldMap_eq (L J Φ : Matrix (Site l) (Site l) ℝ) (w : Site l → ℝ)
    (v : Site l → ℂ) : fieldMap L J Φ w v = fieldMap L 1 (J * Φ * Jᵀ) w v := by
  unfold CommonJump.fieldMap
  rw [jumpWeighted_pencil_eq L J Φ v]

/-- The continued state at a unique fixed point `u` in the `t`-ball with an invertible pencil:
`𝔪⁺ = 𝔪`, `β⁺ = β`, `y⁺ = y(1 + Im u)`, and `C⁺ = rP⁻¹r` is invertible. -/
private theorem jumpWeighted_state {d : RespData l} {ℰ : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x) {u : Site l → ℂ} (hu : ∀ x, ‖u x‖ ≤ t)
    (hpos : ∀ x, 0 < 1 + (u x).im)
    (hfix : fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u)
    (huniq : ∀ v : Site l → ℂ, (∀ x, ‖v x‖ ≤ t) →
      fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) v = v → v = u)
    (hP : IsUnit (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u).det) :
    (jumpState d ℰ t).m = d.m ∧ (jumpState d ℰ t).β = d.β ∧
      (∀ a, (jumpState d ℰ t).y a = d.y a * (1 + (u a).im)) ∧
      IsUnit (jumpState d ℰ t).C.det := by
  classical
  have hok : JumpOk d ℰ t := ⟨u, ⟨hu, hfix⟩, fun v hv => huniq v hv.1 hv.2⟩
  have hch : hok.exists.choose = u := hok.unique hok.exists.choose_spec ⟨hu, hfix⟩
  have hjs : jumpState d ℰ t =
      ⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal *
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
        (diagonal (jumpRinv d)).map Complex.ofReal,
        fun x => d.ν x + (d.y x : ℂ) * u x⟩ := by
    rw [jumpState, dite_eq_left_of_eq_true (eq_true hok)]
    simp only [hch]
  have hy' : ∀ (G' : Matrix (Site l) (Site l) ℂ) (a : Site l),
      ({ m := d.m, β := d.β, G := G', ν := fun x => d.ν x + (d.y x : ℂ) * u x } :
        RespData l).y a = d.y a * (1 + (u a).im) := fun G' a => by
    change (d.ν a + (d.y a : ℂ) * u a).im = _
    simp [RespData.y]
    ring
  set r := diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) with hr
  have hC : (jumpState d ℰ t).C =
      r * (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ * r := by
    rw [hjs, Matrix.diagonal_map (by simp)]
    ext a b
    simp only [RespData.C, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hr]
    rw [hy', hy']
    have hβs := Real.sqrt_pos.2 hβ
    have ha := Real.sqrt_pos.2 (hy a)
    have hb := Real.sqrt_pos.2 (hy b)
    have hβ' : ((d.β : ℝ) : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    simp only [jumpRinv, Real.sqrt_mul hβ.le, Real.sqrt_mul (hy a).le, Real.sqrt_mul (hy b).le,
      hβ']
    have h1 : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβs.ne'
    have h2 : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have h3 : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    push_cast
    field_simp
  refine ⟨by rw [hjs], by rw [hjs], fun a => by rw [hjs]; exact hy' _ a, ?_⟩
  rw [hC]
  have hr1 : IsUnit r.det := by
    rw [hr, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun x _ =>
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hpos x)).ne'
  rw [det_mul, det_mul]
  exact (hr1.mul (isUnit_nonsing_inv_det _ hP)).mul hr1

/-- `C_1 = C` for an invertible `C`. -/
private theorem jumpWeighted_passiveC_one {X : Matrix (Site l) (Site l) ℂ} (h : IsUnit X.det) :
    passiveC X 1 = X := by
  simp [passiveC, Matrix.nonsing_inv_nonsing_inv X h]

/-- `ContHyp` is monotone in its constant. -/
private theorem jumpWeighted_contHyp_mono {C₇ C₀ C₁ : ℝ} {d : RespData l}
    {ℰ J Φ : Matrix (Site l) (Site l) ℝ} {ρ δ t KQ : ℝ}
    (h : ContHyp C₇ C₁ d ℰ J Φ ρ δ t KQ) (hle : C₀ ≤ C₁) : ContHyp C₇ C₀ d ℰ J Φ ρ δ t KQ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hρ, hδ, ht, hKQ, h12, h13, h14, h15, hc1, hc2⟩ := h
  have hp : 0 ≤ KQ * ρ := by nlinarith
  refine ⟨h1, h2, h3, h4, h5, h6, h7, hρ, hδ, ht, hKQ, h12, h13, h14, h15, ?_, ?_⟩
  · calc C₀ * KQ * ρ * (δ + t) = C₀ * (KQ * ρ * (δ + t)) := by ring
      _ ≤ C₁ * (KQ * ρ * (δ + t)) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = C₁ * KQ * ρ * (δ + t) := by ring
      _ ≤ 1 := hc1
  · calc C₀ * KQ * ρ * δ = C₀ * (KQ * ρ * δ) := by ring
      _ ≤ C₁ * (KQ * ρ * δ) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = C₁ * KQ * ρ * δ := by ring
      _ ≤ t := hc2

/-! ### Scalar bounds -/

/-- The two scalars of the column change: with `s = √β·y`, `s⁺ = s(1 + v)`, `|v| ≤ t ≤ 1/2`,
`y ≥ C⁻¹` and `β^{−1/2} ≤ P`: `1/s⁺ ≤ 2CP` and `|1/s⁺ − 1/s| ≤ 2CtP`. -/
private theorem jumpWeighted_col_scalars {β y v t C P : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hy : C⁻¹ ≤ y) (hv : |v| ≤ t) (ht : t ≤ 1 / 2) (hP : 1 / Real.sqrt β ≤ P) :
    1 / (Real.sqrt β * (y * (1 + v))) ≤ 2 * C * P ∧
      |1 / (Real.sqrt β * (y * (1 + v))) - 1 / (Real.sqrt β * y)| ≤ 2 * C * t * P := by
  have hb := Real.sqrt_pos.2 hβ
  have hy0 : 0 < y := lt_of_lt_of_le (inv_pos.2 hC) hy
  have hyC : 1 / y ≤ C := by
    rw [one_div]
    exact inv_le_of_inv_le₀ hC hy
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have h1v : 1 / 2 ≤ 1 + v := by linarith
  have h1v0 : 0 < 1 + v := by linarith
  have hinv : 1 / (1 + v) ≤ 2 := by
    rw [div_le_iff₀ h1v0]
    linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  have e1 : 1 / (Real.sqrt β * (y * (1 + v))) = (1 / Real.sqrt β) * (1 / y) * (1 / (1 + v)) := by
    field_simp
  have e2 : 1 / (Real.sqrt β * (y * (1 + v))) - 1 / (Real.sqrt β * y) =
      (1 / Real.sqrt β) * (1 / y) * (-v / (1 + v)) := by
    field_simp
    ring
  have hby : (1 / Real.sqrt β) * (1 / y) ≤ P * C :=
    mul_le_mul hP hyC (by positivity) hP0
  refine ⟨?_, ?_⟩
  · rw [e1]
    calc (1 / Real.sqrt β) * (1 / y) * (1 / (1 + v)) ≤ (P * C) * 2 :=
          mul_le_mul hby hinv (by positivity) (by positivity)
      _ = 2 * C * P := by ring
  · rw [e2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / Real.sqrt β) * (1 / y)),
      abs_div, abs_neg, abs_of_pos h1v0]
    have hq : |v| / (1 + v) ≤ 2 * t := by
      rw [div_le_iff₀ h1v0]
      nlinarith [abs_nonneg v]
    calc (1 / Real.sqrt β) * (1 / y) * (|v| / (1 + v)) ≤ (P * C) * (2 * t) :=
          mul_le_mul hby hq (by positivity) (by positivity)
      _ = 2 * C * t * P := by ring

/-- `κ⁴c ≥ 1` for `c = hY²`, `κ = (1 + 2C)𝔪^{16}`, `𝔪^{64}h ≥ 1` and `Y ≥ 1/(2C)`. -/
private theorem jumpWeighted_kappa {C 𝔪 h Y : ℝ} (hC : 0 < C) (hscale : 1 ≤ 𝔪 ^ 64 * h)
    (hY : 1 / (2 * C) ≤ Y) :
    1 ≤ ((1 + 2 * C) * 𝔪 ^ 16) ^ 4 * (h * Y ^ 2) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have h2CY : 1 ≤ 2 * C * Y := by
    rw [div_le_iff₀ (by positivity)] at hY
    linarith
  have hc4 : (2 * C) ^ 2 ≤ (1 + 2 * C) ^ 4 := by
    have h1 : 1 ≤ 1 + 2 * C := by linarith
    calc (2 * C) ^ 2 ≤ (1 + 2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ (1 + 2 * C) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have hA : 1 ≤ (1 + 2 * C) ^ 4 * Y ^ 2 := by
    calc (1 : ℝ) ≤ (2 * C * Y) ^ 2 := by nlinarith
      _ = (2 * C) ^ 2 * Y ^ 2 := by ring
      _ ≤ (1 + 2 * C) ^ 4 * Y ^ 2 := mul_le_mul_of_nonneg_right hc4 (sq_nonneg Y)
  calc (1 : ℝ) ≤ ((1 + 2 * C) ^ 4 * Y ^ 2) * (𝔪 ^ 64 * h) := by nlinarith
    _ = ((1 + 2 * C) * 𝔪 ^ 16) ^ 4 * (h * Y ^ 2) := by ring

/-! ### The column change -/

/-- The weighted column change at one site: `Y⁺_x − Y_x = (C⁺ − C)e_x/s⁺ + Ce_x(1/s⁺ − 1/s)`
with `s = √(Kc_x)`, so `‖W(Y⁺_x − Y_x)‖₂ ≤ 2C(ε + Ct)P` from `‖W(C⁺ − C)e_x‖₂ ≤ ε`,
`‖WCe_x‖₂ ≤ C`, `y⁺_x = y_x(1 + v)`, `|v| ≤ t ≤ 1/2` and `β^{−1/2} ≤ P`. -/
private theorem jumpWeighted_column {d d' : RespData l} (x : Site l)
    (W : Matrix (Site l) (Site l) ℂ) {v t C ε P : ℝ} (hβ : 0 < d.β) (hm : 0 < d.m)
    (hC : 0 < C) (hyb : C⁻¹ ≤ d.y x) (hm' : d'.m = d.m) (hh' : d'.h = d.h)
    (hy' : d'.y x = d.y x * (1 + v)) (hv : |v| ≤ t) (ht : t ≤ 1 / 2)
    (hP : 1 / Real.sqrt d.β ≤ P)
    (hE : Real.sqrt (∑ a, ‖(W *ᵥ fun z => (d'.C - d.C) z x) a‖ ^ 2) ≤ ε)
    (hS : Real.sqrt (∑ a, ‖(W *ᵥ fun z => d.C z x) a‖ ^ 2) ≤ C) :
    Real.sqrt (∑ a, ‖(W *ᵥ (colY d' x - colY d x)) a‖ ^ 2) ≤ 2 * C * (ε + C * t) * P := by
  have hy0 : 0 < d.y x := lt_of_lt_of_le (inv_pos.2 hC) hyb
  have h1v : 0 < 1 + v := by linarith [(abs_le.1 hv).1]
  set s := Real.sqrt (d.m * d.mass x) with hs
  set s' := Real.sqrt (d'.m * d'.mass x) with hs'
  have hsplit : colY d' x - colY d x = ((1 / s' : ℝ) : ℂ) • (fun z => (d'.C - d.C) z x) +
      ((1 / s' - 1 / s : ℝ) : ℂ) • (fun z => d.C z x) := by
    funext z
    simp only [colY, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply]
    push_cast
    ring
  have hsx : s = Real.sqrt d.β * d.y x := by
    have e : d.m * d.mass x = d.β * d.y x ^ 2 := by
      simp only [RespData.mass, RespData.h]
      field_simp
    rw [hs, e, Real.sqrt_mul hβ.le, Real.sqrt_sq hy0.le]
  have hsx' : s' = Real.sqrt d.β * (d.y x * (1 + v)) := by
    have e : d'.m * d'.mass x = d.β * (d.y x * (1 + v)) ^ 2 := by
      simp only [RespData.mass]
      rw [hm', hh', hy']
      simp only [RespData.h]
      field_simp
    rw [hs', e, Real.sqrt_mul hβ.le, Real.sqrt_sq (by positivity)]
  obtain ⟨hs1, hs2⟩ := jumpWeighted_col_scalars hβ hC hyb hv ht hP
  rw [← hsx, ← hsx'] at hs2
  rw [← hsx'] at hs1
  have hs'0 : 0 ≤ 1 / s' := by rw [hs']; positivity
  rw [hsplit, mulVec_add, mulVec_smul, mulVec_smul]
  refine (jumpWeighted_l2_add _ _).trans ?_
  rw [jumpWeighted_l2_smul, jumpWeighted_l2_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs'0]
  calc 1 / s' * Real.sqrt (∑ a, ‖(W *ᵥ fun z => (d'.C - d.C) z x) a‖ ^ 2) +
        |1 / s' - 1 / s| * Real.sqrt (∑ a, ‖(W *ᵥ fun z => d.C z x) a‖ ^ 2)
      ≤ (2 * C * P) * ε + (2 * C * t * P) * C :=
        add_le_add (mul_le_mul hs1 hE (Real.sqrt_nonneg _) (le_trans hs'0 hs1))
          (mul_le_mul hs2 hS (Real.sqrt_nonneg _) (le_trans (abs_nonneg _) hs2))
    _ = 2 * C * (ε + C * t) * P := by ring

/-! ### The interpolated lines -/

/-- (15.5) [co:weighted] in one weight `c` from its two endpoints: the operator line at the
rate `q`, the unweighted lines (`q = 0`) at error `η`, and at the rate `q₁` the column bound `Y₁`
and the conjugated bound `ε` of `w_I(C⁺ − C)1_I`; with `κ⁴c ≥ 1` and
`ε, η ≤ E`, `Y₁ ≤ EK`, `κY₁ ≤ EAK`, `κ²ε ≤ EA²K`, `2EK^θ ≤ ξ`. -/
private theorem jumpWeighted_lines {d d' : RespData l} {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {kap : ℝ} (hkap0 : 0 ≤ kap) (hkc : ∀ a, 1 ≤ kap ^ 4 * c a)
    {q q₁ θ bS R A ε η Y₁ E K ξ : ℝ} (hq₁ : 0 < q₁) (hq0 : 0 ≤ q) (hqθ : q ≤ θ * q₁)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hA : 0 < A) (hε0 : 0 ≤ ε) (hE0 : 0 ≤ E) (hK : 1 ≤ K)
    (hop : ∀ w : ℝ, 1 ≤ w → ∀ F : Site l → ℝ, LipOne F → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      OpNormLe (expWeight d q bS R σ F * ((w : ℂ) • (passiveC d'.C w - passiveC d.C w)) *
        expWeight d q bS R (-σ) F) ε)
    (hend : ∀ (I : Finset (Site l)), I.Nonempty → ∀ v : Site l → ℂ,
      ∑ a, ‖(setWeight d q₁ bS R I *ᵥ ((d'.C - d.C) *ᵥ (restr I *ᵥ v))) a‖ ^ 2 ≤
        ε ^ 2 * ∑ a, ‖(restr I *ᵥ v) a‖ ^ 2)
    (hcolq₁ : ∀ x, Real.sqrt (∑ a, ‖(setWeight d q₁ bS R {x} *ᵥ
      (colY d' x - colY d x)) a‖ ^ 2) ≤ Y₁)
    (hcol : ∀ x, wNorm 2 c (colY d' x - colY d x) ≤ η ∧
      wNorm 4 c (colY d' x - colY d x) ≤ η * A)
    (hmix : MixLe c (d'.C - d.C) (η * A ^ 2))
    (hεE : ε ≤ E) (hηE : η ≤ E) (hY₁ : Y₁ ≤ E * K) (hkY₁ : kap * Y₁ ≤ E * A * K)
    (hkε : kap ^ 2 * ε ≤ E * A ^ 2 * K) (hξ : 2 * (E * K ^ θ) ≤ ξ) :
    JumpWeighted' c d d' ξ A q bS R := by
  have hKθ : 1 ≤ K ^ θ := Real.one_le_rpow hK hθ0
  have hEK : E ≤ E * K ^ θ := le_mul_of_one_le_right hE0 hKθ
  have hEK0 : 0 ≤ E * K ^ θ := hE0.trans hEK
  refine ⟨⟨ε, E * K ^ θ, by linarith, hε0, hop, ?_⟩, ?_, η * A ^ 2, E * A ^ 2 * K ^ θ, ?_, hmix, ?_⟩
  · intro x
    refine jumpWeighted_interp d c hc (by norm_num) hq₁ hq0 hqθ hθ1 {x} _ hE0 hK
      ((hcol x).1.trans hηE) ?_
    rw [jumpWeighted_wNorm2]
    exact (hcolq₁ x).trans hY₁
  · intro x
    have h := jumpWeighted_interp d c hc (p := 4) (by norm_num) hq₁ hq0 hqθ hθ1 {x}
      (colY d' x - colY d x) (B := E * A) (by positivity) hK
      ((hcol x).2.trans (mul_le_mul_of_nonneg_right hηE hA.le))
      ((jumpWeighted_l4_le c hc hkap0 hkc _).trans
        ((mul_le_mul_of_nonneg_left (hcolq₁ x) hkap0).trans hkY₁))
    calc _ ≤ E * A * K ^ θ := h
      _ = (E * K ^ θ) * A := by ring
      _ ≤ ξ * A := mul_le_mul_of_nonneg_right (by linarith) hA.le
  · have h1 : η * A ^ 2 ≤ E * A ^ 2 * K ^ θ := by
      have := mul_le_mul_of_nonneg_right (hηE.trans hEK) (sq_nonneg A)
      linarith [this, show E * K ^ θ * A ^ 2 = E * A ^ 2 * K ^ θ by ring]
    have h2 : 2 * (E * K ^ θ) * A ^ 2 ≤ ξ * A ^ 2 := mul_le_mul_of_nonneg_right hξ (sq_nonneg A)
    nlinarith [h1, h2]
  · intro I hI v
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have hrv : ∀ a, ‖(restr I *ᵥ v) a‖ ≤ ‖v a‖ := fun a => by
      simp only [restr, mulVec_diagonal]
      split_ifs <;> simp
    have hv43 := jumpWeighted_wNorm_nonneg (4 / 3) hc v
    have h0 : wNorm 4 c ((d'.C - d.C) *ᵥ (restr I *ᵥ v)) ≤ E * A ^ 2 * wNorm (4 / 3) c v :=
      (hmix _).trans (mul_le_mul (mul_le_mul_of_nonneg_right hηE (sq_nonneg A))
        (jumpWeighted_wNorm_mono (by norm_num) hc hrv) (jumpWeighted_wNorm_nonneg _ hc _)
        (by positivity))
    have h1 : wNorm 4 c (setWeight d q₁ bS R I *ᵥ ((d'.C - d.C) *ᵥ (restr I *ᵥ v))) ≤
        E * A ^ 2 * wNorm (4 / 3) c v * K := by
      refine (jumpWeighted_l4_le c hc hkap0 hkc _).trans ?_
      have g1 := jumpWeighted_l2_of_sq hε0 (hend I hI v)
      have g2 : Real.sqrt (∑ a, ‖(restr I *ᵥ v) a‖ ^ 2) ≤ Real.sqrt (∑ a, ‖v a‖ ^ 2) :=
        jumpWeighted_l2_mono hrv
      have g3 := jumpWeighted_l2_le_l43 c hc hkap0 hkc v
      calc kap * Real.sqrt (∑ a, ‖(setWeight d q₁ bS R I *ᵥ
            ((d'.C - d.C) *ᵥ (restr I *ᵥ v))) a‖ ^ 2)
          ≤ kap * (ε * (kap * wNorm (4 / 3) c v)) :=
            mul_le_mul_of_nonneg_left (g1.trans (mul_le_mul_of_nonneg_left (g2.trans g3) hε0))
              hkap0
        _ = (kap ^ 2 * ε) * wNorm (4 / 3) c v := by ring
        _ ≤ (E * A ^ 2 * K) * wNorm (4 / 3) c v := mul_le_mul_of_nonneg_right hkε hv43
        _ = E * A ^ 2 * wNorm (4 / 3) c v * K := by ring
    have h := jumpWeighted_interp d c hc (p := 4) (by norm_num) hq₁ hq0 hqθ hθ1 I
      ((d'.C - d.C) *ᵥ (restr I *ᵥ v)) (by positivity) hK h0 h1
    calc _ ≤ E * A ^ 2 * wNorm (4 / 3) c v * K ^ θ := h
      _ = E * A ^ 2 * K ^ θ * wNorm (4 / 3) c v := by ring

/-! ### Scales -/

/-- The scale bounds `ℓ ≤ 𝔪^{31+d}` and `β⁻¹ ≤ 𝔪^{61+d}` give `β^{−1/2} ≤ 𝔪^{31}` and
`𝔪^{64}h ≥ 1`. -/
private theorem jumpWeighted_scales {𝔪 β h : ℝ} (h𝔪 : 1 ≤ 𝔪) (hh : 0 < h)
    (hsc1 : 1 / Real.sqrt h ≤ 𝔪 ^ (31 + dExp)) (hsc2 : 1 / β ≤ 𝔪 ^ (61 + dExp)) :
    1 / Real.sqrt β ≤ 𝔪 ^ 31 ∧ 1 ≤ 𝔪 ^ 64 * h := by
  have h𝔪0 : 0 ≤ 𝔪 := by linarith
  constructor
  · have h62 : 1 / β ≤ 𝔪 ^ 62 := by
      refine hsc2.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num [dExp])
    rw [one_div, ← Real.sqrt_inv]
    calc Real.sqrt β⁻¹ ≤ Real.sqrt (𝔪 ^ 62) := Real.sqrt_le_sqrt (by rwa [one_div] at h62)
      _ = 𝔪 ^ 31 := by
        rw [show 𝔪 ^ 62 = (𝔪 ^ 31) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  · have h32 : 1 / Real.sqrt h ≤ 𝔪 ^ 32 := by
      refine hsc1.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num [dExp])
    have h64 : 1 / h ≤ 𝔪 ^ 64 := by
      have e : 1 / h = (1 / Real.sqrt h) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hh.le]
      rw [e, show 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) h32 2
    rw [div_le_iff₀ hh] at h64
    linarith

/-- The crude factors close against `𝔪^{80}`: with `A𝔪^{16} ≥ 1`,
`𝔪^{16}𝔪^{31} ≤ A𝔪^{80}` and `𝔪^{16}𝔪^{16} ≤ A²𝔪^{80}`. -/
private theorem jumpWeighted_crude {𝔪 A : ℝ} (h𝔪 : 1 ≤ 𝔪) (hA : 0 < A) (hA16 : 1 ≤ A * 𝔪 ^ 16) :
    𝔪 ^ 16 * 𝔪 ^ 31 ≤ A * 𝔪 ^ 80 ∧ 𝔪 ^ 16 * 𝔪 ^ 16 ≤ A ^ 2 * 𝔪 ^ 80 := by
  have h𝔪0 : 0 ≤ 𝔪 := by linarith
  constructor
  · calc 𝔪 ^ 16 * 𝔪 ^ 31 = 1 * 𝔪 ^ 47 := by ring
      _ ≤ (A * 𝔪 ^ 16) * 𝔪 ^ 47 := mul_le_mul_of_nonneg_right hA16 (by positivity)
      _ = A * 𝔪 ^ 63 := by ring
      _ ≤ A * 𝔪 ^ 80 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h𝔪 (by norm_num)) hA.le
  · calc 𝔪 ^ 16 * 𝔪 ^ 16 = 1 * 𝔪 ^ 32 := by ring
      _ ≤ (A * 𝔪 ^ 16) ^ 2 * 𝔪 ^ 32 :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ hA16) (by positivity)
      _ = A ^ 2 * 𝔪 ^ 64 := by ring
      _ ≤ A ^ 2 * 𝔪 ^ 80 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h𝔪 (by norm_num)) (sq_nonneg A)

/-! ### The weighted lines -/

/-- (15.5) [co:weighted] after Hölder at fraction `θ`: for `0 ≤ q ≤ θa_*/16`, in the
weights `c` and `c⁺`, at error `C_eK_Qρ¹⁶R⁴M₁(δ + t)𝔪^{80θ}`, with the scale bounds of `JumpHyp`
(`ℓ ≤ 𝔪^{31+d}`, `β⁻¹ ≤ 𝔪^{61+d}`) and `A ≥ 𝔪^{−16}` (the crude factor `𝔪^{48}` and `A^{−2θ}`). -/
theorem jump_weighted (C₇ C aS bS Cc : ℝ) (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS)
    (hb1 : bS < 1) (hCc : 0 < Cc) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ (𝔪 θ : ℝ), 1 ≤ 𝔪 → 0 < θ → θ ≤ 1 →
      ∀ (l : ℕ) [NeZero l] (d : RespData l) (R : ℝ) (κ : Type)
      (cell : Site l → κ) (V Φ : κ → Matrix (Site l) (Site l) ℝ) (ρ δ t KQ A M₁ : ℝ),
      1 ≤ R → ContHyp C₇ Ce d (cellEtot cell V Φ) (cellLegs d cell V)
        (by classical exact ∑ i ∈ Finset.univ.image cell, Φ i) ρ δ t KQ →
      (∀ x, d.ν x = d.G x x) → (∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) → 0 < d.m →
      SpatialFirst d distFam aS bS R C → CellGeom d cell Cc → Ce * ρ * R ^ 2 * (δ + t) ≤ 1 →
      (∀ i, SymOpLe (Φ i) δ ∧ cellBlock cell i (Φ i) = Φ i ∧
        OwnCopyLe (cellBlock cell i (V i)) (cellZ d cell i) (fun x => Real.sqrt (d.β * d.y x))) →
      0 < A → 𝔪 ^ (-16 : ℝ) ≤ A → 1 ≤ M₁ → d.J 0 ≤ C * A ^ 4 → MixLe d.mass d.C (C * A ^ 2) →
      (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (M₁ * A ^ 2)) →
      1 / Real.sqrt d.h ≤ 𝔪 ^ (31 + dExp) → 1 / d.β ≤ 𝔪 ^ (61 + dExp) →
      let d' := jumpState d (cellEtot cell V Φ) t
      ∀ q : ℝ, 0 ≤ q → q ≤ θ * aS / 16 →
        JumpWeighted' d.mass d d' (Ce * KQ * ρ ^ 16 * R ^ 4 * M₁ * (δ + t) * 𝔪 ^ (80 * θ))
            A q bS R ∧
        JumpWeighted' d'.mass d d' (Ce * KQ * ρ ^ 16 * R ^ 4 * M₁ * (δ + t) * 𝔪 ^ (80 * θ))
            A q bS R := by
  obtain ⟨C₀, hC₀, Hc⟩ := CommonJump.continuation C₇
  obtain ⟨Cj, hCj, HJ⟩ := jump_conj C₇ C aS bS Cc hC haS hbS hb1 hCc
  obtain ⟨Cu, hCu, HU⟩ := jump_unweighted C₇ C hC
  set P := 1 + 2 * C with hPdef
  set X := 2 * C * (Cj + C) with hXdef
  set CE := Cu + P ^ 2 * (Cj + X) with hCE
  have hP1 : 1 ≤ P := by rw [hPdef]; linarith
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hPP : P ≤ P ^ 2 := by nlinarith
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  have hCEu : Cu ≤ CE := by rw [hCE]; nlinarith
  have hCEj : Cj ≤ CE := by rw [hCE]; nlinarith
  have hCEX : X ≤ CE := by rw [hCE]; nlinarith
  have hCEPX : P * X ≤ CE := by rw [hCE]; nlinarith
  have hCEPj : P ^ 2 * Cj ≤ CE := by rw [hCE]; nlinarith
  refine ⟨C₀ + Cj + Cu + 2 * CE + 2, by positivity, ?_⟩
  intro 𝔪 θ h𝔪 hθ0 hθ1 l _ d R κt cell V Φ ρ δ t KQ A M₁ hR hcont hν hyb hm hSF hG hsmall
    hcell hA hA𝔪 hM₁ hJ0 hmixC hmixN hsc1 hsc2 d' q hq0 hq
  classical
  set Ce := C₀ + Cj + Cu + 2 * CE + 2 with hCe
  have hCeC0 : C₀ ≤ Ce := by rw [hCe]; linarith
  have hCeCj : Cj ≤ Ce := by rw [hCe]; linarith
  have hCeCu : Cu ≤ Ce := by rw [hCe]; linarith
  have hCe2 : 2 ≤ Ce := by rw [hCe]; linarith
  have hCeCE : 2 * CE ≤ Ce := by rw [hCe]; linarith
  have hcontJ := jumpWeighted_contHyp_mono hcont hCeCj
  have hcontU := jumpWeighted_contHyp_mono hcont hCeCu
  obtain ⟨hβ, hy, hdet, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJρ, hΦ, h𝔥, hQ, hc1, hc2⟩ :=
    jumpWeighted_contHyp_mono hcont hCeC0
  have hR0 : 0 < R := by linarith
  have hρR : 1 ≤ ρ * R ^ 2 := one_le_mul_of_one_le_of_one_le hρ (one_le_pow₀ hR)
  have hdt0 : 0 ≤ δ + t := add_nonneg hδ ht
  have hρRdt : 0 ≤ ρ * R ^ 2 * (δ + t) := mul_nonneg (by linarith) hdt0
  have hsmallJ : Cj * ρ * R ^ 2 * (δ + t) ≤ 1 := by
    calc Cj * ρ * R ^ 2 * (δ + t) = Cj * (ρ * R ^ 2 * (δ + t)) := by ring
      _ ≤ Ce * (ρ * R ^ 2 * (δ + t)) := mul_le_mul_of_nonneg_right hCeCj hρRdt
      _ = Ce * ρ * R ^ 2 * (δ + t) := by ring
      _ ≤ 1 := hsmall
  have ht2 : t ≤ 1 / 2 := by
    have h1 : 2 * (δ + t) ≤ Ce * ρ * R ^ 2 * (δ + t) := by
      have : 2 ≤ Ce * (ρ * R ^ 2) := hCe2.trans (le_mul_of_one_le_right (by linarith) hρR)
      calc 2 * (δ + t) ≤ Ce * (ρ * R ^ 2) * (δ + t) := mul_le_mul_of_nonneg_right this hdt0
        _ = Ce * ρ * R ^ 2 * (δ + t) := by ring
    linarith
  -- the continued state
  have hwW : ∀ x, 0 < jumpW d x := fun x => by
    have := hy x
    simp only [jumpW]
    positivity
  obtain ⟨u, hu, hpos, hfix, huniq, hPunit, -⟩ :=
    Hc (realL d) (cellLegs d cell V) _ (jumpW d) ρ δ t KQ hL hΦs hwW hρ hδ ht hKQ hJρ hΦ h𝔥
      hQ hc1 hc2
  have hfix1 : fieldMap (realL d) 1 (jumpPhi d (cellEtot cell V Φ)) (jumpW d) u = u := by
    rw [hΦJ, ← jumpWeighted_fieldMap_eq]
    exact hfix
  have huniq1 : ∀ v : Site l → ℂ, (∀ x, ‖v x‖ ≤ t) →
      fieldMap (realL d) 1 (jumpPhi d (cellEtot cell V Φ)) (jumpW d) v = v → v = u :=
    fun v hv h => huniq v hv (by rw [jumpWeighted_fieldMap_eq, ← hΦJ]; exact h)
  have hP1u : IsUnit (CommonJump.pencil (realL d) 1 (jumpPhi d (cellEtot cell V Φ)) u).det := by
    rw [hΦJ, ← jumpWeighted_pencil_eq]
    exact hPunit
  obtain ⟨hm', hβ', hy', hdet'⟩ := jumpWeighted_state (t := t) hβ hy hu hpos hfix1 huniq1 hP1u
  have hv : ∀ a, |(u a).im| ≤ t := fun a => (Complex.abs_im_le_norm _).trans (hu a)
  -- the scales
  have hh : 0 < d.h := div_pos hβ hm
  have h'h : d'.h = d.h := by
    change (jumpState d (cellEtot cell V Φ) t).β / (jumpState d (cellEtot cell V Φ) t).m = _
    rw [hm', hβ']
    rfl
  have hmass : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    simp only [RespData.mass]
    positivity
  have hmass' : ∀ a, 0 < d'.mass a := fun a => by
    change 0 < d'.h * (jumpState d (cellEtot cell V Φ) t).y a ^ 2
    rw [h'h, hy' a]
    have := hy a
    have := hpos a
    positivity
  have h𝔪0 : 0 ≤ 𝔪 := by linarith
  obtain ⟨hP31, hscale⟩ := jumpWeighted_scales h𝔪 hh hsc1 hsc2
  set kap := (1 + 2 * C) * 𝔪 ^ 16 with hkap
  have hkap0 : 0 ≤ kap := by positivity
  have hC2 : 1 / (2 * C) ≤ C⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hkapd : ∀ a, 1 ≤ kap ^ 4 * d.mass a := fun a =>
    jumpWeighted_kappa hC hscale (hC2.trans (hyb a).1)
  have hkapd' : ∀ a, 1 ≤ kap ^ 4 * d'.mass a := by
    intro a
    change 1 ≤ kap ^ 4 * (d'.h * (jumpState d (cellEtot cell V Φ) t).y a ^ 2)
    rw [h'h, hy' a]
    refine jumpWeighted_kappa hC hscale ?_
    have h1v : 1 / 2 ≤ 1 + (u a).im := by linarith [(abs_le.1 (hv a)).1]
    calc 1 / (2 * C) = C⁻¹ * (1 / 2) := by field_simp
      _ ≤ d.y a * (1 + (u a).im) :=
        mul_le_mul (hyb a).1 h1v (by norm_num) (le_trans (by positivity) (hyb a).1)
  -- the operator bound (15.16) [co:conj]
  set ε₁ := Cj * ρ ^ 16 * R ^ 4 * (δ + t) with hε₁
  have hε₁0 : 0 ≤ ε₁ := mul_nonneg (by positivity) hdt0
  have hconj := fun q' hq'0 hq' w hw F hF σ hσ =>
    HJ l d R κt cell V Φ ρ δ t KQ hR hcontJ hν hyb hm hSF hG hsmallJ hcell q' hq'0 hq' w hw F hF
      σ hσ
  set q₁ := aS / 16 with hq₁def
  have hq₁ : 0 < q₁ := by positivity
  have hend : ∀ (I : Finset (Site l)), I.Nonempty → ∀ v : Site l → ℂ,
      ∑ a, ‖(setWeight d q₁ bS R I *ᵥ ((d'.C - d.C) *ᵥ (restr I *ᵥ v))) a‖ ^ 2 ≤
        ε₁ ^ 2 * ∑ a, ‖(restr I *ᵥ v) a‖ ^ 2 := by
    intro I hI v
    have h := hconj q₁ hq₁.le le_rfl 1 le_rfl _ (jumpWeighted_lip I hI) 1 (Or.inl rfl)
    rw [jumpWeighted_passiveC_one hdet', jumpWeighted_passiveC_one hdet] at h
    simp only [Complex.ofReal_one, one_smul] at h
    rw [jumpWeighted_setWeight_eq d q₁ bS R I hI]
    exact jumpWeighted_conj_apply d q₁ bS R _ _ ε₁ hbS I (jumpWeighted_dist_zero I hI) h v
  -- the weighted column of `C` from (14.3)
  have hspat : ∀ x, Real.sqrt (∑ a, ‖(setWeight d q₁ bS R {x} *ᵥ fun z => d.C z x) a‖ ^ 2) ≤
      C := by
    intro x
    have h := hSF.2 1 le_rfl (fun z => (torusDist x z : ℝ)) ⟨x, rfl⟩ 1 (Or.inl rfl)
    rw [jumpWeighted_passiveC_one hdet] at h
    simp only [Complex.ofReal_one, one_smul] at h
    have hF0 : ∀ z ∈ ({x} : Finset (Site l)), (fun z => (torusDist x z : ℝ)) z = 0 := by
      intro z hz
      rw [Finset.mem_singleton] at hz
      subst hz
      simp [torusDist, cyclicDist]
    have h2 := jumpWeighted_conj_apply d aS bS R _ _ C hbS {x} hF0 h (fun _ => 1)
    rw [jumpWeighted_col, jumpWeighted_col_norm, mul_one] at h2
    rw [jumpWeighted_setWeight_eq d q₁ bS R {x} (Finset.singleton_nonempty x),
      jumpWeighted_dist_single]
    have hq₁a : q₁ ≤ aS := by rw [hq₁def]; linarith
    calc Real.sqrt (∑ a, ‖(expWeight d q₁ bS R 1 (fun z => (torusDist x z : ℝ)) *ᵥ
          fun z => d.C z x) a‖ ^ 2)
        ≤ Real.sqrt (∑ a, ‖(expWeight d aS bS R 1 (fun z => (torusDist x z : ℝ)) *ᵥ
          fun z => d.C z x) a‖ ^ 2) :=
          jumpWeighted_l2_mono fun a => jumpWeighted_expWeight_mono d _
            (fun z => Nat.cast_nonneg _) hR0 hq₁a _ a
      _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt h2
      _ = C := Real.sqrt_sq hC.le
  -- the column at the rate `a_*/16`
  have hcolq₁ : ∀ x, Real.sqrt (∑ a, ‖(setWeight d q₁ bS R {x} *ᵥ
      (colY d' x - colY d x)) a‖ ^ 2) ≤ 2 * C * (ε₁ + C * t) * 𝔪 ^ 31 := by
    intro x
    have hcolE : Real.sqrt (∑ a, ‖(setWeight d q₁ bS R {x} *ᵥ
        fun z => (d'.C - d.C) z x) a‖ ^ 2) ≤ ε₁ := by
      have h := hend {x} (Finset.singleton_nonempty x) (fun _ => 1)
      rw [jumpWeighted_col, jumpWeighted_col_norm, mul_one] at h
      calc _ ≤ Real.sqrt (ε₁ ^ 2) := Real.sqrt_le_sqrt h
        _ = ε₁ := Real.sqrt_sq hε₁0
    exact jumpWeighted_column x _ hβ hm hC (hyb x).1 hm' h'h (hy' x) (hv x) ht2 hP31 hcolE
      (hspat x)
  -- the scalar bookkeeping
  set G := KQ * ρ ^ 16 * R ^ 4 * M₁ * (δ + t) with hGdef
  have hKM : 1 ≤ KQ * M₁ := one_le_mul_of_one_le_of_one_le hKQ hM₁
  have hρR4 : 1 ≤ ρ ^ 16 * R ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hρ)
    (one_le_pow₀ hR)
  have hGe : G = (KQ * M₁ * (ρ ^ 16 * R ^ 4)) * (δ + t) := by rw [hGdef]; ring
  have hK1' : 1 ≤ KQ * M₁ * (ρ ^ 16 * R ^ 4) := one_le_mul_of_one_le_of_one_le hKM hρR4
  have hG0 : 0 ≤ G := by rw [hGe]; exact mul_nonneg (by linarith) hdt0
  have hε₁G : ε₁ ≤ Cj * G := by
    have e : Cj * G = ε₁ * (KQ * M₁) := by rw [hGdef, hε₁]; ring
    rw [e]
    exact le_mul_of_one_le_right hε₁0 hKM
  have htG : t ≤ G := by
    rw [hGe]
    calc t ≤ δ + t := by linarith
      _ ≤ (KQ * M₁ * (ρ ^ 16 * R ^ 4)) * (δ + t) := le_mul_of_one_le_left hdt0 hK1'
  have hηG : Cu * KQ * ρ ^ 13 * M₁ * (δ + t) ≤ Cu * G := by
    have h13 : ρ ^ 13 ≤ ρ ^ 16 * R ^ 4 :=
      (pow_le_pow_right₀ hρ (by norm_num)).trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hR))
    have e1 : Cu * KQ * ρ ^ 13 * M₁ * (δ + t) = (Cu * (KQ * M₁) * (δ + t)) * ρ ^ 13 := by ring
    have e2 : Cu * G = (Cu * (KQ * M₁) * (δ + t)) * (ρ ^ 16 * R ^ 4) := by rw [hGdef]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h13 (mul_nonneg (by positivity) hdt0)
  have hX2 : 2 * C * (ε₁ + C * t) ≤ X * G := by
    have e : X * G = 2 * C * (Cj * G + C * G) := by rw [hXdef]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left htG hC.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA16 : 1 ≤ A * 𝔪 ^ 16 := by
    rw [Real.rpow_neg h𝔪0, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_le_iff_one_le_mul₀ (by positivity)] at hA𝔪
    linarith [mul_comm A (𝔪 ^ 16)]
  obtain ⟨hm47, hm32⟩ := jumpWeighted_crude h𝔪 hA hA16
  have hK80 : (𝔪 ^ 80) ^ θ = 𝔪 ^ (80 * θ) := by
    rw [← Real.rpow_natCast_mul h𝔪0 80 θ]
    norm_num
  have hK1 : (1 : ℝ) ≤ 𝔪 ^ 80 := one_le_pow₀ h𝔪
  have hqθ : q ≤ θ * q₁ := by
    rw [hq₁def]
    linarith [show θ * aS / 16 = θ * (aS / 16) by ring]
  have hq16 : q ≤ aS / 16 := by
    refine hq.trans ?_
    rw [mul_div_assoc]
    exact mul_le_of_le_one_left (by positivity) hθ1
  have hm31 : 𝔪 ^ 31 ≤ 𝔪 ^ 80 := pow_le_pow_right₀ h𝔪 (by norm_num)
  have hY₁ : 2 * C * (ε₁ + C * t) * 𝔪 ^ 31 ≤ CE * G * 𝔪 ^ 80 :=
    mul_le_mul ((hX2.trans (mul_le_mul_of_nonneg_right hCEX hG0))) hm31 (by positivity)
      (mul_nonneg hCE0 hG0)
  have hkY₁ : kap * (2 * C * (ε₁ + C * t) * 𝔪 ^ 31) ≤ CE * G * A * 𝔪 ^ 80 := by
    calc kap * (2 * C * (ε₁ + C * t) * 𝔪 ^ 31)
        ≤ kap * ((X * G) * 𝔪 ^ 31) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX2 (by positivity)) hkap0
      _ = (P * X) * G * (𝔪 ^ 16 * 𝔪 ^ 31) := by rw [hkap, hPdef]; ring
      _ ≤ CE * G * (A * 𝔪 ^ 80) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCEPX hG0) hm47 (by positivity)
            (mul_nonneg hCE0 hG0)
      _ = CE * G * A * 𝔪 ^ 80 := by ring
  have hkε : kap ^ 2 * ε₁ ≤ CE * G * A ^ 2 * 𝔪 ^ 80 := by
    calc kap ^ 2 * ε₁ ≤ kap ^ 2 * (Cj * G) := mul_le_mul_of_nonneg_left hε₁G (by positivity)
      _ = (P ^ 2 * Cj) * G * (𝔪 ^ 16 * 𝔪 ^ 16) := by rw [hkap, hPdef]; ring
      _ ≤ CE * G * (A ^ 2 * 𝔪 ^ 80) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCEPj hG0) hm32 (by positivity)
            (mul_nonneg hCE0 hG0)
      _ = CE * G * A ^ 2 * 𝔪 ^ 80 := by ring
  have hξ : 2 * (CE * G * (𝔪 ^ 80) ^ θ) ≤
      Ce * KQ * ρ ^ 16 * R ^ 4 * M₁ * (δ + t) * 𝔪 ^ (80 * θ) := by
    rw [hK80]
    have e : Ce * KQ * ρ ^ 16 * R ^ 4 * M₁ * (δ + t) * 𝔪 ^ (80 * θ) =
        Ce * G * 𝔪 ^ (80 * θ) := by rw [hGdef]; ring
    rw [e, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCeCE hG0)
      (Real.rpow_nonneg h𝔪0 _)
  have hεE : ε₁ ≤ CE * G := hε₁G.trans (mul_le_mul_of_nonneg_right hCEj hG0)
  have hηE : Cu * KQ * ρ ^ 13 * M₁ * (δ + t) ≤ CE * G :=
    hηG.trans (mul_le_mul_of_nonneg_right hCEu hG0)
  -- the two weights
  have hUW := HU l d _ _ _ ρ δ t KQ A M₁ hcontU hν hyb hm hA hM₁ hJ0 hmixC hmixN
  dsimp only at hUW
  have hU1 := hUW d.mass (Set.mem_insert _ _)
  have hU2 := hUW d'.mass (Set.mem_insert_of_mem _ rfl)
  exact ⟨jumpWeighted_lines hmass hkap0 hkapd hq₁ hq0 hqθ hθ0.le hθ1 hA hε₁0
      (mul_nonneg hCE0 hG0) hK1 (fun w hw F hF σ hσ => hconj q hq0 hq16 w hw F hF σ hσ) hend
      hcolq₁ hU1.1 hU1.2 hεE hηE hY₁ hkY₁ hkε hξ,
    jumpWeighted_lines hmass' hkap0 hkapd' hq₁ hq0 hqθ hθ0.le hθ1 hA hε₁0
      (mul_nonneg hCE0 hG0) hK1 (fun w hw F hF σ hσ => hconj q hq0 hq16 w hw F hF σ hσ) hend
      hcolq₁ hU2.1 hU2.2 hεE hηE hY₁ hkY₁ hkε hξ⟩

end Anderson2D.Stage
