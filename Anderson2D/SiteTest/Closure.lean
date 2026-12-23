module

public import Anderson2D.SiteTest.Scalar
public import Anderson2D.Flow.MassMaximal
public import Anderson2D.Grid.Taylor
public import Anderson2D.SiteTest.ScalarBase

/-!
# The closures of the probe ratios at a state

Orientation symmetry, equal lengths, the bound before the hit, the pairings and the drift and
bracket closures of `Y₀` and `Y_m` at a state (§7.1.3–§7.1.5).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Probe

/-! ## The hopping matrix is real symmetric -/

/-- The hopping matrix `A` is Hermitian. -/
theorem realSym_hopping_herm {l : ℕ} [NeZero l] : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- The hopping matrix `A` is real symmetric (§9.1.1 at `H₀ = A`). -/
theorem realSym_hopping {l : ℕ} [NeZero l] : RealSym (hopping l) := by
  refine ⟨realSym_hopping_herm, fun x z => ?_⟩
  simp only [hopping, Matrix.of_apply]
  split_ifs <;> simp

section ClosureDefs

variable {l : ℕ} [NeZero l]

/-- The output in orientation `o`: `z` for `true`, `ẑ` for `false`. -/
def probeOut (o : Bool) (d : RespData l) (ζ : Site l → ℂ) : Site l → ℂ :=
  if o then probeZ d ζ else probeZhat d ζ

/-- `Y₀` of (7.3) along `(s, Z)`, window end `f`, orientation `o`. -/
def Y0Fun (E γ H f : ℝ) (B : Finset (Site l)) (ζ : Site l → ℂ) (o : Bool) (s : ℝ)
    (Z : Site l → ℝ) : ℝ :=
  ratioY0 (stateData E γ (Z, s)) H (Real.exp ((s - f) / 4)) B
    (probeOut o (stateData E γ (Z, s)) ζ)

/-- `Y_m` of (7.3) along `(s, Z)` with the constant weight value `c`. -/
def YmFun (E γ f c : ℝ) (m : ℕ) (B : Finset (Site l)) (ζ : Site l → ℂ) (o : Bool) (s : ℝ)
    (Z : Site l → ℝ) : ℝ :=
  ratioYm (stateData E γ (Z, s)) (Real.exp ((s - f) / 4)) c m B
    (probeOut o (stateData E γ (Z, s)) ζ)

/-- The envelope `e^{m(s − s₀)/25}Y_m` from the node time `s₀`, constant weight value `c`. -/
def YmEnv (E γ f c : ℝ) (m : ℕ) (B : Finset (Site l)) (ζ : Site l → ℂ) (o : Bool)
    (s₀ s : ℝ) (Z : Site l → ℝ) : ℝ :=
  Real.exp (m * (s - s₀) / 25) * YmFun E γ f c m B ζ o s Z

/-- `Y₀` of (7.3) along `(s, Z)` for the base `H₀ + diag Z`, window end `f`, orientation `o`. -/
def Y0Fun' (H0 : Matrix (Site l) (Site l) ℂ) (E γ H f : ℝ) (B : Finset (Site l))
    (ζ : Site l → ℂ) (o : Bool) (s : ℝ) (Z : Site l → ℝ) : ℝ :=
  ratioY0 (stateData' H0 E γ (Z, s)) H (Real.exp ((s - f) / 4)) B
    (probeOut o (stateData' H0 E γ (Z, s)) ζ)

/-- `Y_m` of (7.3) along `(s, Z)` for the base `H₀ + diag Z` with the constant weight `c`. -/
def YmFun' (H0 : Matrix (Site l) (Site l) ℂ) (E γ f c : ℝ) (m : ℕ) (B : Finset (Site l))
    (ζ : Site l → ℂ) (o : Bool) (s : ℝ) (Z : Site l → ℝ) : ℝ :=
  ratioYm (stateData' H0 E γ (Z, s)) (Real.exp ((s - f) / 4)) c m B
    (probeOut o (stateData' H0 E γ (Z, s)) ζ)

/-- The envelope `e^{m(s − s₀)/25}Y_m` for the base `H₀ + diag Z`. -/
def YmEnv' (H0 : Matrix (Site l) (Site l) ℂ) (E γ f c : ℝ) (m : ℕ) (B : Finset (Site l))
    (ζ : Site l → ℂ) (o : Bool) (s₀ s : ℝ) (Z : Site l → ℝ) : ℝ :=
  Real.exp (m * (s - s₀) / 25) * YmFun' H0 E γ f c m B ζ o s Z

/-- The pairing `⟨v²u, v²Pu⟩_c = ∑_x c_xv_x⁴u_x(Pu)_x`, `u_x = |z_x|²/c_x`, of (7.14)
[eq-A8-8-276]. -/
def closurePair (d : RespData l) (v : Site l → ℝ) (z : Site l → ℂ) : ℝ :=
  ∑ x, d.mass x * v x ^ 4 * (‖z x‖ ^ 2 / d.mass x) * ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y)

end ClosureDefs

/-- The split constant `D₆₀ = (1 − 2^{−1/59})^{−59}` of `W_x⁶⁰ ≤ 2W_y⁶⁰ + D₆₀ρ_{xy}⁶⁰`
(§7.1.5). -/
def closureD60 : ℝ := (1 - (2 : ℝ) ^ (-(1 / 59 : ℝ))) ^ (-(59 : ℝ))

/-- The bound `η_m = m/(96(16m)^mH^{1/4})` of (7.1) that closes the `Y_m`
pairing (§7.1.5). -/
def closureEta (H : ℝ) (m : ℕ) : ℝ := m / (96 * (16 * (m : ℝ)) ^ m * H ^ (1 / 4 : ℝ))

section ClosureState

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- `H₀ + diag Z` is Hermitian when `H₀` is real symmetric. -/
private theorem closure_respHam_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- `H₀ + diag Z` has real entries when `H₀` is real symmetric. -/
private theorem closure_respHam_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

omit [NeZero l] in
/-- `H₀ + diag Z` is a symmetric matrix when `H₀` is real symmetric. -/
private theorem closure_ham_transpose {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z)ᵀ = respHam' H0 Z := by
  ext x y
  rw [transpose_apply]
  have h1 := (closure_respHam_herm hH Z).apply x y
  have h2 : (starRingEnd ℂ) (respHam' H0 Z y x) = respHam' H0 Z y x :=
    Complex.conj_eq_iff_im.2 (closure_respHam_real hH Z y x)
  rw [← h1, Complex.star_def, h2]

/-- The resolvent of a state is a symmetric matrix. -/
private theorem closure_G_transpose {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ : ℝ) (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).Gᵀ = (stateData' H0 E γ p).G := by
  change (stateG' H0 E γ p)ᵀ = stateG' H0 E γ p
  unfold stateG'
  rw [transpose_nonsing_inv]
  congr 1
  unfold fieldPencil
  rw [transpose_sub, transpose_sub, closure_ham_transpose hH, transpose_smul, transpose_smul,
    transpose_one, diagonal_transpose]

/-- At a state of the root domain the root field is a gapped positive root. -/
private theorem closure_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) ∧
      ∃ q, 0 ≤ q ∧ q < 1 ∧ AnalyticGap (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) q := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq' hH hν hγ).2
  refine ⟨he ▸ hν.1, q, hν.2.1, hν.2.2.1, ?_⟩
  unfold stateG'
  rw [he]
  exact hν.2.2.2

/-- At a state of `𝒰`: `𝔪, β > 0`, `y > 0`, `c > 0`, `D` symmetric and nonnegative with
`∑_b c_b D_ab = 1`, `CC* = C*C`, `Cᵀ = C`, and the pencil is invertible. -/
private theorem closure_state {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ p).m ∧ 0 < (stateData' H0 E γ p).β ∧
      (∀ a, 0 < (stateData' H0 E γ p).y a) ∧ (∀ a, 0 < (stateData' H0 E γ p).mass a) ∧
      (∀ a b, (stateData' H0 E γ p).D a b = (stateData' H0 E γ p).D b a) ∧
      (∀ a b, 0 ≤ (stateData' H0 E γ p).D a b) ∧
      (∀ a, ∑ b, (stateData' H0 E γ p).mass b * (stateData' H0 E γ p).D a b = 1) ∧
      (stateData' H0 E γ p).C * (stateData' H0 E γ p).Cᴴ =
        (stateData' H0 E γ p).Cᴴ * (stateData' H0 E γ p).C ∧
      (stateData' H0 E γ p).Cᵀ = (stateData' H0 E γ p).C ∧
      IsUnit (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)).det := by
  obtain ⟨hroot, q, hq0, hq1, hgap⟩ := closure_root hH hγ hp
  have hm : 0 < (stateData' H0 E γ p).m := one_div_pos.mpr hγ
  have hβ : 0 < (stateData' H0 E γ p).β := mul_pos hγ (Real.exp_pos _)
  obtain ⟨hsym, -, hcm, -, -, hsum, hms, -⟩ :=
    resp_markov (closure_respHam_herm hH p.1) (closure_respHam_real hH p.1)
      (stateData' H0 E γ p) hm hβ hroot rfl ⟨hq0, hq1⟩ hgap
  set d := stateData' H0 E γ p
  have hc : ∀ a, 0 < d.mass a := fun a => (hms a).1
  refine ⟨hm, hβ, hroot.2.2, hc, fun a b => ?_, fun a b => ?_, hsum, hcm, hsym, hroot.1⟩
  · have e : d.C b a = d.C a b := by
      have := congrFun (congrFun hsym a) b
      simpa [Matrix.transpose_apply] using this
    simp only [RespData.D, e]
    ring
  · exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hc a)) (hc b)).le

/-- `z = Cw` and `ẑ = C*w` with `w_b = ξ_b (h y_b)^{−1/2}`, for `𝔪, β, y > 0`. -/
private theorem closure_zw (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) :
    probeZ d ξ = d.C *ᵥ (fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)) ∧
      probeZhat d ξ = d.Cᴴ *ᵥ (fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hsh : Real.sqrt d.h * Real.sqrt d.h = d.h := Real.mul_self_sqrt hh.le
  have hmh : d.m * d.h = d.β := by
    simp only [RespData.h]
    field_simp
  have key : ∀ a b, d.m * Real.sqrt (d.h * d.y a) =
      d.β * Real.sqrt (d.y a) * Real.sqrt (d.y b) * (Real.sqrt (d.h * d.y b))⁻¹ := fun a b => by
    have hb : 0 < Real.sqrt (d.y b) := Real.sqrt_pos.mpr (hy b)
    have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.mpr hh
    rw [Real.sqrt_mul hh.le, Real.sqrt_mul hh.le, ← hmh]
    set sh := Real.sqrt d.h
    have hh' : d.h = sh * sh := hsh.symm
    rw [hh']
    field_simp
  have hsy : ∀ a, star ((Real.sqrt (d.y a) : ℝ) : ℂ) = ((Real.sqrt (d.y a) : ℝ) : ℂ) :=
    fun a => Complex.conj_ofReal _
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · simp only [probeZ, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e := congrArg (fun t : ℝ => (t : ℂ)) (key x b)
    simp only [RespData.C, of_apply]
    push_cast at e ⊢
    linear_combination (d.G x b * ξ b) * e
  · simp only [probeZhat, mulVec, dotProduct, Finset.mul_sum, conjTranspose_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e := congrArg (fun t : ℝ => (t : ℂ)) (key x b)
    simp only [RespData.C, of_apply, star_mul', hsy, Complex.star_def, Complex.conj_ofReal]
    push_cast at e ⊢
    linear_combination ((starRingEnd ℂ) (d.G b x) * ξ b) * e

/-- `‖ẑ‖₂ = ‖z‖₂` when `CC* = C*C`. -/
private theorem closure_ward (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hcm : d.C * d.Cᴴ = d.Cᴴ * d.C) (ξ : Site l → ℂ) :
    ∑ a, ‖probeZhat d ξ a‖ ^ 2 = ∑ a, ‖probeZ d ξ a‖ ^ 2 := by
  obtain ⟨hz, hzh⟩ := closure_zw d hm hβ hy ξ
  have hdot : ∀ v : Site l → ℂ, star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := fun v => by
    push_cast
    exact Finset.sum_congr rfl fun a _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [← hdot, ← hdot, hz, hzh, star_mulVec, star_mulVec, ← dotProduct_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, conjTranspose_conjTranspose, hcm]

end ClosureState

section ClosurePairs

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The cyclic distance is symmetric. -/
private theorem closure_cyclicDist_comm (x y : ZMod l) : cyclicDist x y = cyclicDist y x := by
  unfold cyclicDist
  exact min_comm _ _

/-- `ρ` is symmetric. -/
private theorem closure_rho_comm (d : RespData l) (x y : Site l) : d.rho x y = d.rho y x := by
  unfold RespData.rho torusDist
  rw [closure_cyclicDist_comm x.1, closure_cyclicDist_comm x.2]

/-- `ρ ≥ 0`. -/
private theorem closure_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The triangle inequality for the cyclic distance. -/
private theorem closure_cyclicDist_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  obtain ⟨a, ha⟩ : ∃ a, x - y = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, y - z = b := ⟨_, rfl⟩
  have h1 : x - z = a + b := by rw [← ha, ← hb]; ring
  have h2 : z - x = -a + -b := by rw [← ha, ← hb]; ring
  have h3 : y - x = -a := by rw [← ha]; ring
  have h4 : z - y = -b := by rw [← hb]; ring
  simp only [cyclicDist, h1, h2, h3, h4, ha, hb]
  have mixed : ∀ u v : ZMod l, min (u + v).val (-u + -v).val ≤ u.val + (-v).val := by
    intro u v
    rcases le_total (-v).val u.val with h | h
    · have e : u + v = u - -v := by ring
      exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
    · have e : -u + -v = -v - u := by ring
      exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  have m1 := mixed a b
  have m2 := mixed b a
  rw [add_comm b a, add_comm (-b) (-a)] at m2
  have p := ZMod.val_add_le a b
  have q := ZMod.val_add_le (-a) (-b)
  omega

/-- The triangle inequality for `ρ`. -/
private theorem closure_rho_triangle (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  have h : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le
      ((closure_cyclicDist_triangle x.1 y.1 z.1).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((closure_cyclicDist_triangle x.2 y.2 z.2).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  unfold RespData.rho
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.sqrt_nonneg _)

/-- `ρ_{xB} ≥ 0`. -/
private theorem closure_rhoSet_nonneg (d : RespData l) (B : Finset (Site l)) (x : Site l) :
    0 ≤ rhoSet d B x := by
  unfold rhoSet
  split_ifs with hB
  · exact Finset.le_inf' _ _ fun b _ => closure_rho_nonneg d x b
  · exact le_rfl

/-- `ρ_{xB} ≤ ρ_{xy} + ρ_{yB}` for every `B`. -/
private theorem closure_rhoSet_lip (d : RespData l) (B : Finset (Site l)) (x y : Site l) :
    rhoSet d B x ≤ d.rho x y + rhoSet d B y := by
  by_cases hB : B.Nonempty
  · obtain ⟨b, hb, e⟩ := Finset.exists_mem_eq_inf' hB (d.rho y)
    have hy : rhoSet d B y = d.rho y b := by rw [rhoSet, dite_eq_left hB, e]
    have hx : rhoSet d B x ≤ d.rho x b := by
      rw [rhoSet, dite_eq_left hB]
      exact Finset.inf'_le _ hb
    rw [hy]
    exact hx.trans (closure_rho_triangle d x y b)
  · have : rhoSet d B x = 0 := by rw [rhoSet, dite_eq_right hB]
    rw [this]
    exact add_nonneg (closure_rho_nonneg d x y) (closure_rhoSet_nonneg d B y)

/-- `D` is symmetric and nonnegative when `Cᵀ = C`, `𝔪 > 0` and `c > 0`. -/
private theorem closure_D (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hC : d.Cᵀ = d.C) : (∀ a b, d.D a b = d.D b a) ∧ ∀ a b, 0 ≤ d.D a b := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have e : d.C b a = d.C a b := by
      simpa [transpose_apply] using congrFun (congrFun hC a) b
    simp only [RespData.D, e]
    ring
  · exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hc a)) (hc b)).le

/-- The pairing in counting form: `∑_x v_x⁴|z_x|² ∑_y D_xy|z_y|²`. -/
private theorem closure_pair_eq (d : RespData l) (hc : ∀ a, 0 < d.mass a) (v : Site l → ℝ)
    (z : Site l → ℂ) :
    closurePair d v z = ∑ x, v x ^ 4 * ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2 := by
  unfold closurePair
  refine Finset.sum_congr rfl fun x _ => ?_
  have hP : ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y) = ∑ y, d.D x y * ‖z y‖ ^ 2 :=
    Finset.sum_congr rfl fun y _ => by
      have := (hc y).ne'
      simp only [RespData.P]
      field_simp
  have := (hc x).ne'
  rw [hP, show d.mass x * v x ^ 4 * (‖z x‖ ^ 2 / d.mass x) = v x ^ 4 * ‖z x‖ ^ 2 by
    field_simp]

/-- The column moments: `∫_x ρ_{xy}^{2n}D_{xy}² ≤ J_n`. -/
private theorem closure_col (d : RespData l) (hDs : ∀ a b, d.D a b = d.D b a) (n : ℕ)
    (y : Site l) : ∑ x, d.mass x * (d.rho x y ^ n * d.D x y) ^ 2 ≤ d.J n := by
  refine le_ciSup_of_le (Finite.bddAbove_range _) y (le_of_eq ?_)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [closure_rho_comm d x y, hDs x y]
  ring

/-- Jensen against `|z_y|²`: `∫_x (∑_y g_{xy}|z_y|²)² ≤ K R²` when every column has
`∫_x g_{xy}² ≤ K`. -/
private theorem closure_jensen (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (g : Site l → Site l → ℝ) {K : ℝ} (hg : ∀ y, ∑ x, d.mass x * g x y ^ 2 ≤ K)
    (z : Site l → ℂ) :
    ∑ x, d.mass x * (∑ y, g x y * ‖z y‖ ^ 2) ^ 2 ≤ K * sqSum z ^ 2 := by
  have h1 : ∀ x, (∑ y, g x y * ‖z y‖ ^ 2) ^ 2 ≤ sqSum z * ∑ y, g x y ^ 2 * ‖z y‖ ^ 2 :=
    fun x => by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖z y‖)
        (fun y => g x y * ‖z y‖)
      unfold sqSum
      convert this using 2
      · exact Finset.sum_congr rfl fun y _ => by ring
      · exact Finset.sum_congr rfl fun y _ => by ring
  have hR : 0 ≤ sqSum z := Finset.sum_nonneg fun a _ => sq_nonneg _
  calc ∑ x, d.mass x * (∑ y, g x y * ‖z y‖ ^ 2) ^ 2
      ≤ ∑ x, d.mass x * (sqSum z * ∑ y, g x y ^ 2 * ‖z y‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hc x).le
    _ = sqSum z * ∑ y, ‖z y‖ ^ 2 * ∑ x, d.mass x * g x y ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ sqSum z * ∑ y, ‖z y‖ ^ 2 * K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hg y) (sq_nonneg _)) hR
    _ = K * sqSum z ^ 2 := by
        rw [← Finset.sum_mul]
        unfold sqSum
        ring

/-- Cauchy–Schwarz in `L²(c)`: `∑_x a_xG_x ≤ (∑ a²/c)^{1/2}(∑ cG²)^{1/2}`. -/
private theorem closure_cs_c (d : RespData l) (hc : ∀ a, 0 < d.mass a) (a G : Site l → ℝ) :
    ∑ x, a x * G x ≤
      Real.sqrt (∑ x, a x ^ 2 / d.mass x) * Real.sqrt (∑ x, d.mass x * G x ^ 2) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => a x / Real.sqrt (d.mass x))
    (fun x => Real.sqrt (d.mass x) * G x)
  convert this using 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    have := (Real.sqrt_pos.2 (hc x)).ne'
    field_simp
  · congr 2
    · exact Finset.sum_congr rfl fun x _ => by rw [div_pow, Real.sq_sqrt (hc x).le]
    · exact Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hc x).le]

/-- A distance term of a pairing: `∑_x a_x ∑_y g_{xy}|z_y|² ≤ (∑ a²/c)^{1/2}√K·R`. -/
private theorem closure_cs_term (d : RespData l) (hc : ∀ a, 0 < d.mass a) (a : Site l → ℝ)
    (g : Site l → Site l → ℝ) {K : ℝ} (hg : ∀ y, ∑ x, d.mass x * g x y ^ 2 ≤ K)
    (z : Site l → ℂ) :
    ∑ x, a x * ∑ y, g x y * ‖z y‖ ^ 2 ≤
      Real.sqrt (∑ x, a x ^ 2 / d.mass x) * (Real.sqrt K * sqSum z) := by
  refine (closure_cs_c d hc a _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hR : 0 ≤ sqSum z := Finset.sum_nonneg fun a _ => sq_nonneg _
  calc Real.sqrt (∑ x, d.mass x * (∑ y, g x y * ‖z y‖ ^ 2) ^ 2)
      ≤ Real.sqrt (K * sqSum z ^ 2) := Real.sqrt_le_sqrt (closure_jensen d hc g hg z)
    _ = Real.sqrt K * sqSum z := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hR]

/-- The pure term of a pairing: `⟨b, Pb⟩_c ≤ ‖b‖²_{L²(c)}`, written for `a = cb`. -/
private theorem closure_pure (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (hDs : ∀ a b, d.D a b = d.D b a) (hD0 : ∀ a b, 0 ≤ d.D a b)
    (hP : ∀ a, ∑ b, d.mass b * d.D a b = 1) (a : Site l → ℝ) :
    ∑ x, a x * ∑ y, d.D x y * a y ≤ ∑ x, a x ^ 2 / d.mass x := by
  have hpt : ∀ x y, a x * (d.D x y * a y) ≤
      (d.mass y * d.D x y * (a x ^ 2 / d.mass x) +
        d.mass x * d.D y x * (a y ^ 2 / d.mass y)) / 2 := fun x y => by
    rw [hDs y x]
    have hx := hc x
    have hy := hc y
    have key : (d.mass y * d.D x y * (a x ^ 2 / d.mass x) +
        d.mass x * d.D x y * (a y ^ 2 / d.mass y)) / 2 - a x * (d.D x y * a y) =
        d.D x y * (a x * d.mass y - a y * d.mass x) ^ 2 / (2 * d.mass x * d.mass y) := by
      field_simp
      ring
    have : 0 ≤ d.D x y * (a x * d.mass y - a y * d.mass x) ^ 2 / (2 * d.mass x * d.mass y) := by
      have := hD0 x y
      positivity
    linarith
  have e1 : ∑ x, ∑ y, d.mass y * d.D x y * (a x ^ 2 / d.mass x) = ∑ x, a x ^ 2 / d.mass x :=
    Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hP x, one_mul]
  have e2 : ∑ x, ∑ y, d.mass x * d.D y x * (a y ^ 2 / d.mass y) = ∑ x, a x ^ 2 / d.mass x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, hP y, one_mul]
  calc ∑ x, a x * ∑ y, d.D x y * a y = ∑ x, ∑ y, a x * (d.D x y * a y) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ x, ∑ y, (d.mass y * d.D x y * (a x ^ 2 / d.mass x) +
          d.mass x * d.D y x * (a y ^ 2 / d.mass y)) / 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = (∑ x, ∑ y, d.mass y * d.D x y * (a x ^ 2 / d.mass x)) / 2 +
          (∑ x, ∑ y, d.mass x * d.D y x * (a y ^ 2 / d.mass y)) / 2 := by
        simp only [add_div, Finset.sum_add_distrib, Finset.sum_div]
    _ = ∑ x, a x ^ 2 / d.mass x := by rw [e1, e2]; ring

/-- The split `(a + b)⁶⁰ ≤ 2a⁶⁰ + D₆₀b⁶⁰` for `a, b ≥ 0` (convexity with weights `2^{−1/59}`,
`1 − 2^{−1/59}`). -/
private theorem closure_split60 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 60 ≤ 2 * a ^ 60 + closureD60 * b ^ 60 := by
  set lam : ℝ := (2 : ℝ) ^ (-(1 / 59 : ℝ)) with hlam
  have hl0 : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hl1 : lam < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h1l : (0 : ℝ) < 1 - lam := by linarith
  have hl59 : lam ^ 59 = 1 / 2 := by
    rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have hD : closureD60 = 1 / (1 - lam) ^ 59 := by
    rw [closureD60, ← hlam, Real.rpow_neg h1l.le, Real.rpow_ofNat, one_div]
  have hcv := (convexOn_pow 60).2 (Set.mem_Ici.2 (div_nonneg ha hl0.le))
    (Set.mem_Ici.2 (div_nonneg hb h1l.le)) hl0.le h1l.le (by ring : lam + (1 - lam) = 1)
  simp only [smul_eq_mul] at hcv
  have e1 : lam * (a / lam) + (1 - lam) * (b / (1 - lam)) = a + b := by field_simp
  rw [e1] at hcv
  refine hcv.trans (le_of_eq ?_)
  rw [hD, div_pow, div_pow, show lam ^ 60 = lam * lam ^ 59 by ring, hl59,
    show (1 - lam) ^ 60 = (1 - lam) * (1 - lam) ^ 59 by ring]
  field_simp

/-- `D₆₀ > 0`. -/
private theorem closure_D60_pos : 0 < closureD60 := by
  have hl1 : (2 : ℝ) ^ (-(1 / 59 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact Real.rpow_pos_of_pos (by linarith) _

/-- The split `(X + Y)^{2m} ≤ 2X^{2m} + 2Y^{2m} + (16m)^mX^mY^m` for `X, Y ≥ 0`, `m ≥ 1`. -/
private theorem closure_split (m : ℕ) (hm : 1 ≤ m) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (X + Y) ^ (2 * m) ≤
      2 * X ^ (2 * m) + 2 * Y ^ (2 * m) + (16 * (m : ℝ)) ^ m * X ^ m * Y ^ m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2))
    have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hq : (1 + 1 / (4 * (m : ℝ))) ^ (2 * m) ≤ 2 := by
    have h1 : 1 + 1 / (4 * (m : ℝ)) ≤ Real.exp (1 / (4 * m)) := by
      have := Real.add_one_le_exp (1 / (4 * (m : ℝ)))
      linarith
    calc (1 + 1 / (4 * (m : ℝ))) ^ (2 * m) ≤ Real.exp (1 / (4 * m)) ^ (2 * m) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp (1 / 2) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          push_cast
          field_simp
          ring
      _ ≤ 2 := he
  have hX2 := pow_nonneg hX (2 * m)
  have hY2 := pow_nonneg hY (2 * m)
  have hXY : 0 ≤ (16 * (m : ℝ)) ^ m * X ^ m * Y ^ m := by positivity
  by_cases h1 : 4 * (m : ℝ) * Y ≤ X
  · have hle : X + Y ≤ X * (1 + 1 / (4 * (m : ℝ))) := by
      have : Y ≤ X * (1 / (4 * m)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        linarith
      linarith
    calc (X + Y) ^ (2 * m) ≤ (X * (1 + 1 / (4 * (m : ℝ)))) ^ (2 * m) :=
          pow_le_pow_left₀ (add_nonneg hX hY) hle _
      _ = X ^ (2 * m) * (1 + 1 / (4 * (m : ℝ))) ^ (2 * m) := mul_pow _ _ _
      _ ≤ X ^ (2 * m) * 2 := mul_le_mul_of_nonneg_left hq hX2
      _ ≤ _ := by linarith
  · by_cases h2 : 4 * (m : ℝ) * X ≤ Y
    · have hle : X + Y ≤ Y * (1 + 1 / (4 * (m : ℝ))) := by
        have : X ≤ Y * (1 / (4 * m)) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          linarith
        linarith
      calc (X + Y) ^ (2 * m) ≤ (Y * (1 + 1 / (4 * (m : ℝ)))) ^ (2 * m) :=
            pow_le_pow_left₀ (add_nonneg hX hY) hle _
        _ = Y ^ (2 * m) * (1 + 1 / (4 * (m : ℝ))) ^ (2 * m) := mul_pow _ _ _
        _ ≤ Y ^ (2 * m) * 2 := mul_le_mul_of_nonneg_left hq hY2
        _ ≤ _ := by linarith
    · push Not at h1 h2
      have hsq : (X + Y) ^ 2 ≤ 16 * m * (X * Y) := by
        nlinarith [mul_le_mul_of_nonneg_left h1.le hX, mul_le_mul_of_nonneg_left h2.le hY,
          mul_nonneg (by linarith : (0 : ℝ) ≤ 8 * m - 2) (mul_nonneg hX hY)]
      calc (X + Y) ^ (2 * m) = ((X + Y) ^ 2) ^ m := by rw [pow_mul]
        _ ≤ (16 * m * (X * Y)) ^ m := pow_le_pow_left₀ (sq_nonneg _) hsq m
        _ = (16 * (m : ℝ)) ^ m * X ^ m * Y ^ m := by rw [mul_pow, mul_pow]; ring
        _ ≤ _ := by linarith

/-- `√(√F₁√F_v) = (F₁F_v)^{1/4}`. -/
private theorem closure_sqrt_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (Real.sqrt a * Real.sqrt b) = (a * b) ^ (1 / 4 : ℝ) := by
  rw [← Real.sqrt_mul ha, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg ha hb)]
  norm_num

/-- The mixed term of the `Y_m` pairing: if `M_ab = (cρ_ab)^mP_ab` has `L²(c)` norm at most
`η ≥ 0`, then `∑_x a_x∑_y D_xy(cρ_xy)^mt_y^m|z_y|² ≤ √F_v·η(F₁F_v)^{1/4}` with `a = t^{2m}|z|²`
and `F_v = ∑ a²/c`. -/
private theorem closure_mixed (d : RespData l) (hc : ∀ a, 0 < d.mass a) (c η : ℝ) (m : ℕ)
    (hη : L2cLe d.mass (of fun a b => (((c * d.rho a b) ^ m * d.P a b : ℝ) : ℂ)) η)
    (hη0 : 0 ≤ η) (t : Site l → ℝ) (z : Site l → ℂ) :
    ∑ x, t x ^ (2 * m) * ‖z x‖ ^ 2 *
        ∑ y, d.D x y * ((c * d.rho x y) ^ m * (t y ^ m * ‖z y‖ ^ 2)) ≤
      Real.sqrt (∑ x, (t x ^ (2 * m) * ‖z x‖ ^ 2) ^ 2 / d.mass x) *
        (η * (probeF d (fun _ => 1) z *
          ∑ x, (t x ^ (2 * m) * ‖z x‖ ^ 2) ^ 2 / d.mass x) ^ (1 / 4 : ℝ)) := by
  set A := ∑ x, (t x ^ (2 * m) * ‖z x‖ ^ 2) ^ 2 / d.mass x with hA
  set G : Site l → ℝ := fun x => ∑ y, d.D x y * ((c * d.rho x y) ^ m * (t y ^ m * ‖z y‖ ^ 2))
    with hGdef
  set f : Site l → ℝ := fun y => t y ^ m * ‖z y‖ ^ 2 / d.mass y with hf
  have hMf : ∀ x, ((of fun a b => (((c * d.rho a b) ^ m * d.P a b : ℝ) : ℂ)) *ᵥ
      fun y => (f y : ℂ)) x = (G x : ℂ) := fun x => by
    simp only [mulVec, dotProduct, of_apply, hGdef, hf]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    have : (d.mass y : ℂ) ≠ 0 := by exact_mod_cast (hc y).ne'
    simp only [RespData.P]
    push_cast
    field_simp
  have hG2 : ∑ x, d.mass x * G x ^ 2 ≤ η ^ 2 * ∑ y, d.mass y * f y ^ 2 := by
    have h := hη (fun y => (f y : ℂ))
    simp only [hMf, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le
  have hF1 : probeF d (fun _ => 1) z = ∑ x, (‖z x‖ ^ 2) ^ 2 / d.mass x :=
    Finset.sum_congr rfl fun x _ => by ring
  have hF10 : 0 ≤ probeF d (fun _ => 1) z := by
    rw [hF1]
    exact Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le
  have hS : ∑ y, d.mass y * f y ^ 2 ≤
      Real.sqrt (probeF d (fun _ => 1) z) * Real.sqrt A := by
    have h := closure_cs_c d hc (fun y => ‖z y‖ ^ 2)
      (fun y => t y ^ (2 * m) * ‖z y‖ ^ 2 / d.mass y)
    have e1 : ∑ y, d.mass y * f y ^ 2 =
        ∑ y, ‖z y‖ ^ 2 * (t y ^ (2 * m) * ‖z y‖ ^ 2 / d.mass y) :=
      Finset.sum_congr rfl fun y _ => by
        have := (hc y).ne'
        simp only [hf]
        field_simp
        ring
    have e2 : ∑ y, d.mass y * (t y ^ (2 * m) * ‖z y‖ ^ 2 / d.mass y) ^ 2 = A :=
      Finset.sum_congr rfl fun y _ => by
        have := (hc y).ne'
        field_simp
    rw [e1, hF1]
    rw [e2] at h
    exact h
  have hS0 : 0 ≤ ∑ y, d.mass y * f y ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hc y).le (sq_nonneg _)
  refine (closure_cs_c d hc (fun x => t x ^ (2 * m) * ‖z x‖ ^ 2) G).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  calc Real.sqrt (∑ x, d.mass x * G x ^ 2)
      ≤ Real.sqrt (η ^ 2 * ∑ y, d.mass y * f y ^ 2) := Real.sqrt_le_sqrt hG2
    _ = η * Real.sqrt (∑ y, d.mass y * f y ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη0]
    _ ≤ η * Real.sqrt (Real.sqrt (probeF d (fun _ => 1) z) * Real.sqrt A) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS) hη0
    _ = _ := by rw [closure_sqrt_sqrt hF10 hA0]

end ClosurePairs

/-- Orientation symmetry at any state of the base `H₀ + diag Z`, `H₀` real symmetric (the
adjoints of §7.1.3). -/
theorem closure_symm' {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (ξ : Site l → ℂ) :
    probeZhat (stateData' H0 E γ p) ξ = star (probeZ (stateData' H0 E γ p) (star ξ)) := by
  have hG := closure_G_transpose hH E γ p
  funext x
  simp only [probeZhat, probeZ, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
    mulVec, dotProduct, map_sum, map_mul, conjTranspose_apply, Pi.star_apply, Complex.star_def,
    Complex.conj_conj]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← transpose_apply (stateData' H0 E γ p).G y x, hG]

/-- Equal lengths of the two orientations and `R > 0` for `ξ ≠ 0` at a state of the root
domain of `H₀ + diag Z` (§7.1.3). -/
theorem closure_sqSum' {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (ξ : Site l → ℂ) :
    sqSum (probeZhat (stateData' H0 E γ p) ξ) = sqSum (probeZ (stateData' H0 E γ p) ξ) ∧
      (ξ ≠ 0 → 0 < sqSum (probeZ (stateData' H0 E γ p) ξ)) := by
  obtain ⟨hm, hβ, hy, -, -, -, -, hcm, -, hdet⟩ := closure_state hH hγ hp
  refine ⟨closure_ward _ hm hβ hy hcm ξ, fun hξ => ?_⟩
  set d := stateData' H0 E γ p
  have h0 : 0 ≤ sqSum (probeZ d ξ) := Finset.sum_nonneg fun a _ => sq_nonneg _
  refine lt_of_le_of_ne h0 fun hR => hξ ?_
  have hz : ∀ x, probeZ d ξ x = 0 := fun x => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖probeZ d ξ a‖).1 hR.symm x
      (Finset.mem_univ x)
    simpa using this
  have hh : 0 < d.h := div_pos hβ hm
  have hGξ : d.G *ᵥ ξ = 0 := funext fun x => by
    have h1 := hz x
    have hne : ((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < d.m * Real.sqrt (d.h * d.y x) :=
        mul_pos hm (Real.sqrt_pos.2 (mul_pos hh (hy x)))
      exact_mod_cast this.ne'
    simp only [probeZ] at h1
    simpa using (mul_eq_zero.1 h1).resolve_left hne
  have hG : d.G =
      (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p))⁻¹ := rfl
  have e := congrArg
    (fun w => (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)) *ᵥ w) hGξ
  simp only [hG, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, mulVec_zero] at e
  exact e

section ClosureHit

variable {l : ℕ} [NeZero l]

/-- `∑_a f_a⁴/c_a ≥ 0`. -/
private theorem closure_sum4_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    0 ≤ ∑ a, f a ^ 4 / c a :=
  Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le

/-- The fourth power of the weighted `L⁴` norm is `∑_a f_a⁴/c_a`. -/
private theorem closure_N4_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    feedback_N4 c f ^ 4 = ∑ a, f a ^ 4 / c a := by
  rw [feedback_N4, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (closure_sum4_nonneg hc f) (by norm_num)

/-- A bound on the weighted `L⁴` norm from its fourth power. -/
private theorem closure_N4_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (h : ∑ a, f a ^ 4 / c a ≤ t ^ 4) : feedback_N4 c f ≤ t := by
  rw [← closure_N4_pow hc f] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) ht h

/-- The weighted `L⁴` norm through the unweighted `ℓ⁴` sum of `f c^{−1/4}`. -/
private theorem closure_N4_eq_Lp {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    feedback_N4 c f = (∑ a, |f a * (c a)⁻¹ ^ (1 / 4 : ℝ)| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
  rw [feedback_N4]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hk : ((c a)⁻¹ ^ (1 / 4 : ℝ)) ^ 4 = (c a)⁻¹ := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (inv_nonneg.2 (hc a).le) (by norm_num)
  rw [Real.rpow_ofNat, abs_mul, abs_of_nonneg (Real.rpow_nonneg (inv_nonneg.2 (hc a).le) _),
    mul_pow, hk, Even.pow_abs (by decide : Even 4), div_eq_mul_inv]

/-- Minkowski for the weighted `L⁴` norm. -/
private theorem closure_N4_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f g : Site l → ℝ) :
    feedback_N4 c (fun a => f a + g a) ≤ feedback_N4 c f + feedback_N4 c g := by
  rw [closure_N4_eq_Lp hc, closure_N4_eq_Lp hc f, closure_N4_eq_Lp hc g]
  have := Real.Lp_add_le Finset.univ (fun a => f a * (c a)⁻¹ ^ (1 / 4 : ℝ))
    (fun a => g a * (c a)⁻¹ ^ (1 / 4 : ℝ)) (p := 4) (by norm_num)
  refine le_of_eq_of_le ?_ this
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [add_mul]

/-- Minkowski for a finite sum. -/
private theorem closure_N4_sum {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    (f : ι → Site l → ℝ) :
    feedback_N4 c (fun a => ∑ i ∈ s, f i a) ≤ ∑ i ∈ s, feedback_N4 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine closure_N4_le hc _ le_rfl ?_
    simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (closure_N4_add hc _ _).trans (add_le_add le_rfl ih)

/-- `wNorm 4` is the weighted `L⁴` norm of the modulus. -/
private theorem closure_wNorm4 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 4 c x = feedback_N4 c (fun a => ‖x a‖) := by
  rw [wNorm, feedback_N4]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat,
      div_eq_mul_inv, mul_comm]

/-- `‖vz‖₄ ≤ t` when `F_v ≤ t⁴`. -/
private theorem closure_N4_F (d : RespData l) (hc : ∀ a, 0 < d.mass a) (v : Site l → ℝ)
    (z : Site l → ℂ) {t : ℝ} (ht : 0 ≤ t) (h : probeF d v z ≤ t ^ 4) :
    feedback_N4 d.mass (fun a => v a * ‖z a‖) ≤ t := by
  refine closure_N4_le hc _ ht (le_of_eq_of_le ?_ h)
  exact Finset.sum_congr rfl fun a _ => by rw [mul_pow]

/-- `F_v ≥ 0`. -/
private theorem closure_F_nonneg (d : RespData l) (hc : ∀ a, 0 < d.mass a) (v : Site l → ℝ)
    (z : Site l → ℂ) : 0 ≤ probeF d v z :=
  Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le

/-- `F_v = 0` when `R = 0`. -/
private theorem closure_F_zero (d : RespData l) (v : Site l → ℝ) (z : Site l → ℂ)
    (hR : sqSum z = 0) : probeF d v z = 0 := by
  have hz : ∀ x, ‖z x‖ = 0 := fun x => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖z a‖).1 hR x
      (Finset.mem_univ x)
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  exact Finset.sum_eq_zero fun x _ => by rw [hz x]; ring

/-- The facts on a valid schedule used below. -/
private theorem closure_sched {sc : Schedule} {δ Amin : ℝ} (hv : sc.Valid δ Amin) :
    (∀ m ∈ sc.orders, m = sc.k ∨ m = 4 * sc.k) ∧ sc.orders.card ≤ 2 ∧
      (∀ m ∈ sc.orders, ∀ s, 0 < sc.dw m s) ∧ 600 ≤ sc.k ∧ (∀ s, 1 ≤ sc.A s) := by
  obtain ⟨hk, hord, hδ, hdk, hdm, -, -, -, -, hA1, hAmin, -, -⟩ := hv
  have hmem : ∀ m ∈ sc.orders, m = sc.k ∨ m = 4 * sc.k := fun m hm => by
    rcases hord with h | h <;> rw [h] at hm <;> simp at hm <;> omega
  refine ⟨hmem, ?_, fun m hm s => ?_, hk, fun s => hA1.trans (hAmin s)⟩
  · rcases hord with h | h <;> rw [h]
    · simp
    · exact (Finset.card_insert_le _ _).trans (by simp)
  · by_cases hmk : m = sc.k
    · subst hmk
      rw [hdk s]
      exact hδ
    · exact (hdm m hm hmk s).1

/-- One orientation before the hit: if the ratios of (7.3) of `z` are below one, then
`‖Uz‖₄ ≤ (2H^{1/4} + 2)√R`. -/
private theorem closure_U_bound (sc : Schedule) (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (s f : ℝ) (hd : ∀ m ∈ sc.orders, 0 < sc.dw m s) (hcard : sc.orders.card ≤ 2) {H : ℝ}
    (hH : 0 < H) (B : Finset (Site l)) (z : Site l → ℂ)
    (h0 : ratioY0 d H (Real.exp ((s - f) / 4)) B z < 1)
    (hm : ∀ m ∈ sc.orders, ratioYm d (Real.exp ((s - f) / 4)) (sc.dw m s) m B z < 1) :
    wNorm 4 d.mass (fun x => (Uw sc d s f B x : ℂ) * z x) ≤
      (2 * H ^ (1 / 4 : ℝ) + 2) * Real.sqrt (sqSum z) := by
  set α := Real.exp ((s - f) / 4) with hα
  set R := sqSum z with hRdef
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hα0 : 0 < α := Real.exp_pos _
  have hρ : ∀ x, 0 ≤ rhoSet d B x := closure_rhoSet_nonneg d B
  have hU0 : ∀ x, 0 ≤ Uw sc d s f B x := fun x => by
    unfold Uw
    have := Finset.sum_nonneg fun m (hm : m ∈ sc.orders) =>
      pow_nonneg (mul_nonneg (mul_nonneg (hd m hm).le hα0.le) (hρ x)) m
    have := pow_nonneg (mul_nonneg hα0.le (hρ x)) 30
    linarith
  -- the bounds on the `F`s
  have hF : probeF d (fun _ => 1) z + probeF d (fun x => (α * rhoSet d B x) ^ 30) z ≤
      H * R ^ 2 ∧ ∀ m ∈ sc.orders,
        probeF d (fun x => (sc.dw m s * α * rhoSet d B x) ^ m) z ≤ R ^ 2 := by
    rcases hR0.eq_or_lt with hR | hR
    · simp only [closure_F_zero d _ z hR.symm, ← hR]
      exact ⟨by norm_num, fun m _ => by norm_num⟩
    · have hHR : 0 < H * R ^ 2 := by positivity
      refine ⟨?_, fun m hm' => ?_⟩
      · have := h0
        unfold ratioY0 at this
        exact ((div_lt_one hHR).1 this).le
      · have := hm m hm'
        unfold ratioYm at this
        exact ((div_lt_one (by positivity)).1 this).le
  have hF1 := closure_F_nonneg d hc (fun _ => 1) z
  have hFW := closure_F_nonneg d hc (fun x => (α * rhoSet d B x) ^ 30) z
  set h4 := H ^ (1 / 4 : ℝ) with hh4
  have hh40 : 0 ≤ h4 := Real.rpow_nonneg hH.le _
  have hsR := Real.sqrt_nonneg R
  have hpow : (h4 * Real.sqrt R) ^ 4 = H * R ^ 2 := by
    have e1 : h4 ^ 4 = H := by
      rw [hh4, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow hH.le (by norm_num)
    have e2 : Real.sqrt R ^ 4 = R ^ 2 := by
      rw [show Real.sqrt R ^ 4 = (Real.sqrt R ^ 2) ^ 2 by ring, Real.sq_sqrt hR0]
    rw [mul_pow, e1, e2]
  have hpowR : Real.sqrt R ^ 4 = R ^ 2 := by
    rw [show Real.sqrt R ^ 4 = (Real.sqrt R ^ 2) ^ 2 by ring, Real.sq_sqrt hR0]
  have hb1 : feedback_N4 d.mass (fun a => (fun _ => (1 : ℝ)) a * ‖z a‖) ≤ h4 * Real.sqrt R :=
    closure_N4_F d hc _ z (mul_nonneg hh40 hsR) (by rw [hpow]; linarith [hF.1])
  have hbW : feedback_N4 d.mass (fun a => (fun x => (α * rhoSet d B x) ^ 30) a * ‖z a‖) ≤
      h4 * Real.sqrt R :=
    closure_N4_F d hc _ z (mul_nonneg hh40 hsR) (by rw [hpow]; linarith [hF.1])
  have hbm : ∀ m ∈ sc.orders, feedback_N4 d.mass
      (fun a => (fun x => (sc.dw m s * α * rhoSet d B x) ^ m) a * ‖z a‖) ≤ Real.sqrt R :=
    fun m hm' => closure_N4_F d hc _ z hsR (by rw [hpowR]; exact hF.2 m hm')
  have hU : (fun a => ‖(Uw sc d s f B a : ℂ) * z a‖) = fun a =>
      ((fun _ => (1 : ℝ)) a * ‖z a‖ + (fun x => (α * rhoSet d B x) ^ 30) a * ‖z a‖) +
        ∑ m ∈ sc.orders, (fun x => (sc.dw m s * α * rhoSet d B x) ^ m) a * ‖z a‖ := by
    funext a
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hU0 a), ← Finset.sum_mul]
    unfold Uw
    ring
  rw [closure_wNorm4, hU]
  have hsum := closure_N4_sum hc sc.orders
    (fun m a => (fun x => (sc.dw m s * α * rhoSet d B x) ^ m) a * ‖z a‖)
  have hsum2 : ∑ m ∈ sc.orders, feedback_N4 d.mass
      (fun a => (fun x => (sc.dw m s * α * rhoSet d B x) ^ m) a * ‖z a‖) ≤ 2 * Real.sqrt R := by
    refine (Finset.sum_le_card_nsmul _ _ _ hbm).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hsR
  calc feedback_N4 d.mass (fun a =>
        ((fun _ => (1 : ℝ)) a * ‖z a‖ + (fun x => (α * rhoSet d B x) ^ 30) a * ‖z a‖) +
          ∑ m ∈ sc.orders, (fun x => (sc.dw m s * α * rhoSet d B x) ^ m) a * ‖z a‖)
      ≤ feedback_N4 d.mass (fun a =>
          (fun _ => (1 : ℝ)) a * ‖z a‖ + (fun x => (α * rhoSet d B x) ^ 30) a * ‖z a‖) +
        feedback_N4 d.mass (fun a =>
          ∑ m ∈ sc.orders, (fun x => (sc.dw m s * α * rhoSet d B x) ^ m) a * ‖z a‖) :=
        closure_N4_add hc _ _
    _ ≤ (h4 * Real.sqrt R + h4 * Real.sqrt R) + 2 * Real.sqrt R :=
        add_le_add ((closure_N4_add hc _ _).trans (add_le_add hb1 hbW)) (hsum.trans hsum2)
    _ = (2 * h4 + 2) * Real.sqrt R := by ring

end ClosureHit

/-- Before the hit, `‖Uz‖₄, ‖Uẑ‖₄ ≤ (2H^{1/4} + 2)√R` at a state of the root domain of
`H₀ + diag Z` (§7.1.3). -/
theorem closure_beforeHit' {l : ℕ} [NeZero l] (sc : Schedule) (δ Amin H : ℝ)
    (hsc : sc.Valid δ Amin) (hH : 0 < H) {H0 : Matrix (Site l) (Site l) ℂ} (hR : RealSym H0)
    {E γ f : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (B : Finset (Site l)) (ξ : Site l → ℂ)
    (hhit : ¬ Hit sc (stateData' H0 E γ p) H p.2 f B ξ) :
    wNorm 4 (stateData' H0 E γ p).mass (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
        probeZ (stateData' H0 E γ p) ξ x) ≤
      (2 * H ^ (1 / 4 : ℝ) + 2) * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) ∧
    wNorm 4 (stateData' H0 E γ p).mass (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
        probeZhat (stateData' H0 E γ p) ξ x) ≤
      (2 * H ^ (1 / 4 : ℝ) + 2) * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) := by
  obtain ⟨-, -, -, hc, -⟩ := closure_state hR hγ hp
  obtain ⟨-, hcard, hdw, -⟩ := closure_sched hsc
  have hd : ∀ m ∈ sc.orders, 0 < sc.dw m p.2 := fun m hm => hdw m hm p.2
  set d := stateData' H0 E γ p
  have hr : ∀ z ∈ ({probeZ d ξ, probeZhat d ξ} : Set (Site l → ℂ)),
      ratioY0 d H (Real.exp ((p.2 - f) / 4)) B z < 1 ∧
        ∀ m ∈ sc.orders, ratioYm d (Real.exp ((p.2 - f) / 4)) (sc.dw m p.2) m B z < 1 :=
    fun z hz => by
      refine ⟨lt_of_not_ge fun h => hhit ⟨z, hz, Or.inl h⟩,
        fun m hm => lt_of_not_ge fun h => hhit ⟨z, hz, Or.inr ⟨m, hm, h⟩⟩⟩
  obtain ⟨hz0, hzm⟩ := hr _ (Set.mem_insert _ _)
  obtain ⟨hzh0, hzhm⟩ := hr _ (Set.mem_insert_of_mem _ rfl)
  refine ⟨closure_U_bound sc d hc p.2 f hd hcard hH B _ hz0 hzm, ?_⟩
  rw [← (closure_sqSum' hR hγ hp ξ).1]
  exact closure_U_bound sc d hc p.2 f hd hcard hH B _ hzh0 hzhm

/-- Before the hit (no ratio of (7.3) at least one, in either orientation):
`‖Uz‖₄, ‖Uẑ‖₄ ≤ (2H^{1/4} + 2)√R` (§7.1.3). -/
theorem closure_beforeHit {l : ℕ} [NeZero l] (sc : Schedule) (δ Amin H : ℝ)
    (hsc : sc.Valid δ Amin) (hH : 0 < H) {E γ f : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (B : Finset (Site l)) (ξ : Site l → ℂ)
    (hhit : ¬ Hit sc (stateData E γ p) H p.2 f B ξ) :
    wNorm 4 (stateData E γ p).mass (fun x => (Uw sc (stateData E γ p) p.2 f B x : ℂ) *
        probeZ (stateData E γ p) ξ x) ≤
      (2 * H ^ (1 / 4 : ℝ) + 2) * Real.sqrt (sqSum (probeZ (stateData E γ p) ξ)) ∧
    wNorm 4 (stateData E γ p).mass (fun x => (Uw sc (stateData E γ p) p.2 f B x : ℂ) *
        probeZhat (stateData E γ p) ξ x) ≤
      (2 * H ^ (1 / 4 : ℝ) + 2) * Real.sqrt (sqSum (probeZ (stateData E γ p) ξ)) := by
  exact closure_beforeHit' sc δ Amin H hsc hH realSym_hopping hγ hp B ξ hhit

/-- The bare pairing of §7.1.5 for a reversible Markov kernel `P_xy = c_yD_xy`:
`⟨u, Pu⟩_c ≤ √(J₀F₁)·R`, `R = ‖z‖₂²`. -/
theorem closure_pairJ0 {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m)
    (hc : ∀ a, 0 < d.mass a) (hC : d.Cᵀ = d.C) (hP : ∀ a, ∑ b, d.mass b * d.D a b = 1)
    (z : Site l → ℂ) :
    closurePair d (fun _ => 1) z ≤ Real.sqrt (d.J 0 * probeF d (fun _ => 1) z) * sqSum z := by
  obtain ⟨hDs, -⟩ := closure_D d hm hc hC
  have hcol : ∀ y, ∑ x, d.mass x * d.D x y ^ 2 ≤ d.J 0 := fun y => by
    simpa using closure_col d hDs 0 y
  have h := closure_cs_term d hc (fun x => ‖z x‖ ^ 2) d.D hcol z
  have hF : probeF d (fun _ => 1) z = ∑ x, (‖z x‖ ^ 2) ^ 2 / d.mass x :=
    Finset.sum_congr rfl fun x _ => by ring
  have hF0 : 0 ≤ ∑ x, (‖z x‖ ^ 2) ^ 2 / d.mass x :=
    Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le
  rw [closure_pair_eq d hc, hF, Real.sqrt_mul' _ hF0]
  calc ∑ x, (1 : ℝ) ^ 4 * ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2
      = ∑ x, ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2 := by simp
    _ ≤ _ := h
    _ = _ := by ring

/-- The `W³⁰` pairing of §7.1.5, `W = αρ_{·B}`, `0 < α ≤ 1`:
`⟨W⁶⁰u, W⁶⁰Pu⟩_c ≤ 2F_W + D₆₀√(J₆₀F_W)·R`. -/
theorem closure_pairW {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m)
    (hc : ∀ a, 0 < d.mass a) (hC : d.Cᵀ = d.C) (hP : ∀ a, ∑ b, d.mass b * d.D a b = 1)
    (B : Finset (Site l)) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (z : Site l → ℂ) :
    closurePair d (fun x => (α * rhoSet d B x) ^ 30) z ≤
      2 * probeF d (fun x => (α * rhoSet d B x) ^ 30) z +
        closureD60 * Real.sqrt (d.J 60 * probeF d (fun x => (α * rhoSet d B x) ^ 30) z) *
          sqSum z := by
  obtain ⟨hDs, hD0⟩ := closure_D d hm hc hC
  set t : Site l → ℝ := fun x => α * rhoSet d B x with ht
  set a : Site l → ℝ := fun x => t x ^ 60 * ‖z x‖ ^ 2 with ha
  have ht0 : ∀ x, 0 ≤ t x := fun x => mul_nonneg hα.le (closure_rhoSet_nonneg d B x)
  have ha0 : ∀ x, 0 ≤ a x := fun x => mul_nonneg (pow_nonneg (ht0 x) _) (sq_nonneg _)
  have hlip : ∀ x y, t x ^ 60 ≤ 2 * t y ^ 60 + closureD60 * d.rho x y ^ 60 := fun x y => by
    have h1 : t x ≤ t y + d.rho x y := by
      have h := mul_le_mul_of_nonneg_left (closure_rhoSet_lip d B x y) hα.le
      have h2 : α * d.rho x y ≤ d.rho x y := by
        have := closure_rho_nonneg d x y
        nlinarith
      simp only [ht]
      linarith
    exact (pow_le_pow_left₀ (ht0 x) h1 60).trans
      (closure_split60 (ht0 y) (closure_rho_nonneg d x y))
  have hcol : ∀ y, ∑ x, d.mass x * (d.rho x y ^ 60 * d.D x y) ^ 2 ≤ d.J 60 :=
    closure_col d hDs 60
  have hpt : ∀ x, (t x ^ 30) ^ 4 * ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2 ≤
      2 * (a x * ∑ y, d.D x y * a y) +
        closureD60 * (a x * ∑ y, d.rho x y ^ 60 * d.D x y * ‖z y‖ ^ 2) := fun x => by
    have hs : ∑ y, d.D x y * ‖z y‖ ^ 2 * t x ^ 60 ≤
        ∑ y, (2 * (d.D x y * a y) + closureD60 * (d.rho x y ^ 60 * d.D x y * ‖z y‖ ^ 2)) :=
      Finset.sum_le_sum fun y _ => by
        have h := mul_le_mul_of_nonneg_left (hlip x y)
          (mul_nonneg (hD0 x y) (sq_nonneg ‖z y‖))
        simp only [ha]
        nlinarith
    calc (t x ^ 30) ^ 4 * ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2
        = a x * ∑ y, d.D x y * ‖z y‖ ^ 2 * t x ^ 60 := by
          rw [← Finset.sum_mul]
          simp only [ha]
          ring
      _ ≤ a x * ∑ y, (2 * (d.D x y * a y) +
            closureD60 * (d.rho x y ^ 60 * d.D x y * ‖z y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hs (ha0 x)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hF : probeF d (fun x => (α * rhoSet d B x) ^ 30) z = ∑ x, a x ^ 2 / d.mass x :=
    Finset.sum_congr rfl fun x _ => by simp only [ha, ht]; ring
  have hF0 : 0 ≤ ∑ x, a x ^ 2 / d.mass x :=
    Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le
  have hpure := closure_pure d hc hDs hD0 hP a
  have hdist := closure_cs_term d hc a (fun x y => d.rho x y ^ 60 * d.D x y) hcol z
  rw [closure_pair_eq d hc, hF, Real.sqrt_mul' _ hF0]
  have hD60 := closure_D60_pos
  calc ∑ x, ((α * rhoSet d B x) ^ 30) ^ 4 * ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2
      ≤ ∑ x, (2 * (a x * ∑ y, d.D x y * a y) +
          closureD60 * (a x * ∑ y, d.rho x y ^ 60 * d.D x y * ‖z y‖ ^ 2)) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = 2 * (∑ x, a x * ∑ y, d.D x y * a y) +
          closureD60 * ∑ x, a x * ∑ y, d.rho x y ^ 60 * d.D x y * ‖z y‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (∑ x, a x ^ 2 / d.mass x) + closureD60 * (Real.sqrt (∑ x, a x ^ 2 / d.mass x) *
          (Real.sqrt (d.J 60) * sqSum z)) := by
        gcongr
    _ = _ := by ring

/-- The `Y_m` pairing of §7.1.5 for `v = (cαρ_{·B})^m`, `0 < α ≤ 1`, with the row
ceiling `c^{4m}J_{2m} ≤ 4` and `‖((cρ_{ab})^mP_{ab})‖_{L²(c)} ≤ η` of (7.1):
`⟨v²u, v²Pu⟩_c ≤ 2F_v + 4√F_v·R + (16m)^mη√F_v(F₁F_v)^{1/4}`. -/
theorem closure_pairYm {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m)
    (hc : ∀ a, 0 < d.mass a) (hC : d.Cᵀ = d.C) (hP : ∀ a, ∑ b, d.mass b * d.D a b = 1)
    (B : Finset (Site l)) (α c η : ℝ) (m : ℕ) (hm1 : 1 ≤ m) (hα : 0 < α) (hα1 : α ≤ 1)
    (hc0 : 0 < c) (hJ : c ^ (4 * m) * d.J (2 * m) ≤ 4)
    (hη : L2cLe d.mass (of fun a b => (((c * d.rho a b) ^ m * d.P a b : ℝ) : ℂ)) η) (hη0 : 0 ≤ η)
    (z : Site l → ℂ) :
    closurePair d (fun x => (c * α * rhoSet d B x) ^ m) z ≤
      2 * probeF d (fun x => (c * α * rhoSet d B x) ^ m) z +
        4 * Real.sqrt (probeF d (fun x => (c * α * rhoSet d B x) ^ m) z) * sqSum z +
        (16 * (m : ℝ)) ^ m * η * Real.sqrt (probeF d (fun x => (c * α * rhoSet d B x) ^ m) z) *
          (probeF d (fun _ => 1) z * probeF d (fun x => (c * α * rhoSet d B x) ^ m) z) ^
            (1 / 4 : ℝ) := by
  obtain ⟨hDs, hD0⟩ := closure_D d hm hc hC
  set t : Site l → ℝ := fun x => c * α * rhoSet d B x with ht
  set a : Site l → ℝ := fun x => t x ^ (2 * m) * ‖z x‖ ^ 2 with ha
  set Cm : ℝ := (16 * (m : ℝ)) ^ m with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  have ht0 : ∀ x, 0 ≤ t x := fun x =>
    mul_nonneg (mul_nonneg hc0.le hα.le) (closure_rhoSet_nonneg d B x)
  have hcρ : ∀ x y, 0 ≤ c * d.rho x y := fun x y => mul_nonneg hc0.le (closure_rho_nonneg d x y)
  have hlip : ∀ x y, t x ^ (2 * m) ≤ 2 * t y ^ (2 * m) + 2 * (c * d.rho x y) ^ (2 * m) +
      Cm * t y ^ m * (c * d.rho x y) ^ m := fun x y => by
    have h1 : t x ≤ t y + c * d.rho x y := by
      have h := mul_le_mul_of_nonneg_left (closure_rhoSet_lip d B x y)
        (mul_nonneg hc0.le hα.le)
      have h2 : c * α * d.rho x y ≤ c * d.rho x y := by
        have := closure_rho_nonneg d x y
        have : c * α ≤ c := by nlinarith
        nlinarith
      simp only [ht]
      linarith
    exact (pow_le_pow_left₀ (ht0 x) h1 _).trans (closure_split m hm1 (ht0 y) (hcρ x y))
  have hcol : ∀ y, ∑ x, d.mass x * ((c * d.rho x y) ^ (2 * m) * d.D x y) ^ 2 ≤ 4 := fun y => by
    have h := closure_col d hDs (2 * m) y
    calc ∑ x, d.mass x * ((c * d.rho x y) ^ (2 * m) * d.D x y) ^ 2
        = c ^ (4 * m) * ∑ x, d.mass x * (d.rho x y ^ (2 * m) * d.D x y) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ c ^ (4 * m) * d.J (2 * m) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 4 := hJ
  have hpt : ∀ x, (t x ^ m) ^ 4 * ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2 ≤
      2 * (a x * ∑ y, d.D x y * a y) +
        2 * (a x * ∑ y, (c * d.rho x y) ^ (2 * m) * d.D x y * ‖z y‖ ^ 2) +
        Cm * (t x ^ (2 * m) * ‖z x‖ ^ 2 *
          ∑ y, d.D x y * ((c * d.rho x y) ^ m * (t y ^ m * ‖z y‖ ^ 2))) := fun x => by
    have hs : ∑ y, d.D x y * ‖z y‖ ^ 2 * t x ^ (2 * m) ≤
        ∑ y, (2 * (d.D x y * a y) + 2 * ((c * d.rho x y) ^ (2 * m) * d.D x y * ‖z y‖ ^ 2) +
          Cm * (d.D x y * ((c * d.rho x y) ^ m * (t y ^ m * ‖z y‖ ^ 2)))) :=
      Finset.sum_le_sum fun y _ => by
        have h := mul_le_mul_of_nonneg_left (hlip x y)
          (mul_nonneg (hD0 x y) (sq_nonneg ‖z y‖))
        simp only [ha]
        nlinarith
    have ha0 : 0 ≤ a x := mul_nonneg (pow_nonneg (ht0 x) _) (sq_nonneg _)
    calc (t x ^ m) ^ 4 * ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2
        = a x * ∑ y, d.D x y * ‖z y‖ ^ 2 * t x ^ (2 * m) := by
          rw [← Finset.sum_mul]
          simp only [ha]
          ring
      _ ≤ a x * ∑ y, (2 * (d.D x y * a y) +
            2 * ((c * d.rho x y) ^ (2 * m) * d.D x y * ‖z y‖ ^ 2) +
            Cm * (d.D x y * ((c * d.rho x y) ^ m * (t y ^ m * ‖z y‖ ^ 2)))) :=
          mul_le_mul_of_nonneg_left hs ha0
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
          simp only [ha]
          ring
  have hF : probeF d (fun x => (c * α * rhoSet d B x) ^ m) z = ∑ x, a x ^ 2 / d.mass x :=
    Finset.sum_congr rfl fun x _ => by simp only [ha, ht]; ring
  have hF0 : 0 ≤ ∑ x, a x ^ 2 / d.mass x :=
    Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le
  have hpure := closure_pure d hc hDs hD0 hP a
  have hdist := closure_cs_term d hc a (fun x y => (c * d.rho x y) ^ (2 * m) * d.D x y) hcol z
  have hmix := closure_mixed d hc c η m hη hη0 t z
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4] at hdist
  rw [closure_pair_eq d hc, hF]
  calc ∑ x, (t x ^ m) ^ 4 * ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2
      ≤ ∑ x, (2 * (a x * ∑ y, d.D x y * a y) +
          2 * (a x * ∑ y, (c * d.rho x y) ^ (2 * m) * d.D x y * ‖z y‖ ^ 2) +
          Cm * (t x ^ (2 * m) * ‖z x‖ ^ 2 *
            ∑ y, d.D x y * ((c * d.rho x y) ^ m * (t y ^ m * ‖z y‖ ^ 2)))) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = 2 * (∑ x, a x * ∑ y, d.D x y * a y) +
          2 * (∑ x, a x * ∑ y, (c * d.rho x y) ^ (2 * m) * d.D x y * ‖z y‖ ^ 2) +
          Cm * ∑ x, t x ^ (2 * m) * ‖z x‖ ^ 2 *
            ∑ y, d.D x y * ((c * d.rho x y) ^ m * (t y ^ m * ‖z y‖ ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ ≤ 2 * (∑ x, a x ^ 2 / d.mass x) +
          2 * (Real.sqrt (∑ x, a x ^ 2 / d.mass x) * (2 * sqSum z)) +
          Cm * (Real.sqrt (∑ x, a x ^ 2 / d.mass x) * (η * (probeF d (fun _ => 1) z *
            ∑ x, a x ^ 2 / d.mass x) ^ (1 / 4 : ℝ))) := by
        gcongr
    _ = _ := by ring

section ClosureGen

variable {l : ℕ} [NeZero l]

/-- `ρ_{xB}` along the root field: `ρ_{xB}(s) = γe^{−s/2}·dist(x, B)`, a function of `s` alone. -/
private theorem closure_rhoSet_closed (H0 : Matrix (Site l) (Site l) ℂ) {γ : ℝ} (hγ : 0 < γ)
    (E : ℝ) (B : Finset (Site l)) :
    ∃ DB : Site l → ℝ, (∀ x, 0 ≤ DB x) ∧ ∀ (p : (Site l → ℝ) × ℝ) (x : Site l),
      rhoSet (stateData' H0 E γ p) B x = γ * Real.exp (-(p.2 / 2)) * DB x := by
  classical
  refine ⟨fun x => if h : B.Nonempty then B.inf' h (fun b => (torusDist x b : ℝ)) else 0,
    fun x => ?_, fun p x => ?_⟩
  · split_ifs with hB
    · exact Finset.le_inf' _ _ fun b _ => Nat.cast_nonneg _
    · exact le_rfl
  · have hh : (stateData' H0 E γ p).h = (γ * Real.exp (-(p.2 / 2))) ^ 2 := by
      change remVar γ p.2 / (1 / γ) = _
      rw [remVar, mul_pow, sq (Real.exp _), ← Real.exp_add]
      field_simp
      ring_nf
    have hk : Real.sqrt (stateData' H0 E γ p).h = γ * Real.exp (-(p.2 / 2)) := by
      rw [hh, Real.sqrt_sq (by positivity)]
    set k := γ * Real.exp (-(p.2 / 2)) with hkdef
    have hk0 : 0 ≤ k := by positivity
    unfold rhoSet
    split_ifs with hB
    · obtain ⟨b, hb, e⟩ := Finset.exists_mem_eq_inf' hB (fun b => (torusDist x b : ℝ))
      have hr : (stateData' H0 E γ p).rho x = fun b => (torusDist x b : ℝ) * k := by
        funext b
        rw [RespData.rho, hk]
      rw [hr]
      refine le_antisymm ((Finset.inf'_le _ hb).trans (le_of_eq ?_)) (Finset.le_inf' _ _ ?_)
      · dsimp only
        rw [e]
        ring
      · intro b' hb'
        have := Finset.inf'_le (fun b => (torusDist x b : ℝ)) hb'
        dsimp only at this ⊢
        nlinarith
    · ring

/-- `‖w‖²` is `C²` where `w` is. -/
private theorem closure_normSq {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun p' => ‖f p'‖ ^ 2) p := by
  have h : (fun p' => ‖f p'‖ ^ 2) = fun p' => (f p').re ^ 2 + (f p').im ^ 2 :=
    funext fun p' => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p hf).pow 2).add
    ((Complex.imCLM.contDiff.contDiffAt.comp p hf).pow 2)

/-- `q_x = |z_x|⁴/c_x` is `C²` at a state of `𝒰`. -/
private theorem closure_qsmooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (x : Site l) :
    ContDiffAt ℝ 2 (fun p' => ‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
      (stateData' H0 E γ p').mass x) p := by
  have hsd := stateData_contDiff' hH hγ hp ξ x x
  have h := ((closure_normSq hsd.2.2.2.2.1).pow 2).div hsd.2.2.1
    ((closure_state hH hγ hp).2.2.2.1 x).ne'
  simp only [← pow_mul] at h
  exact h

/-- `F_v` is `C²` at a state of `𝒰` for a fixed multiplier `v`. -/
private theorem closure_Fsmooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (v : Site l → ℝ) :
    ContDiffAt ℝ 2
      (fun p' => probeF (stateData' H0 E γ p') v (probeZ (stateData' H0 E γ p') ξ)) p := by
  have h : ∀ x, ContDiffAt ℝ 2 (fun p' => v x ^ 4 * (‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
      (stateData' H0 E γ p').mass x)) p :=
    fun x => contDiffAt_const.mul (closure_qsmooth hH hγ hp ξ x)
  have e : (fun p' => probeF (stateData' H0 E γ p') v (probeZ (stateData' H0 E γ p') ξ)) =
      fun p' => ∑ x, v x ^ 4 * (‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
        (stateData' H0 E γ p').mass x) := by
    funext p'
    simp only [probeF, mul_div_assoc]
  rw [e]
  exact ContDiffAt.sum fun x _ => h x

/-- `R = ‖z‖₂²` is `C²` at a state of `𝒰`. -/
private theorem closure_Rsmooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p' => sqSum (probeZ (stateData' H0 E γ p') ξ)) p :=
  ContDiffAt.sum fun x _ => closure_normSq (stateData_contDiff' hH hγ hp ξ x x).2.2.2.2.1

/-- The `s`-slice of a real function that is `C²` at a state is differentiable. -/
private theorem closure_sliceS {F : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- The `Z`-slice of a real function that is `C²` at a state is `C²`. -/
private theorem closure_sliceZ {F : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- Regularity of the ratio `F_{v(s)}/R²` with a multiplier `v(s)` differentiable at `s`:
its `Z`-slice is `C²` and its `s`-slice is differentiable. -/
private theorem closure_Yreg {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (v : ℝ → Site l → ℝ) (v4' : Site l → ℝ)
    (hv : ∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2)
    (hR : 0 < sqSum (probeZ (stateData' H0 E γ p) ξ)) :
    ContDiffAt ℝ 2 (fun Z => probeF (stateData' H0 E γ (Z, p.2)) (v p.2)
        (probeZ (stateData' H0 E γ (Z, p.2)) ξ) / sqSum (probeZ (stateData' H0 E γ (Z, p.2)) ξ) ^ 2)
        p.1 ∧
      DifferentiableAt ℝ (fun s => probeF (stateData' H0 E γ (p.1, s)) (v s)
        (probeZ (stateData' H0 E γ (p.1, s)) ξ) / sqSum (probeZ (stateData' H0 E γ (p.1, s)) ξ) ^ 2)
        p.2 := by
  have hRs := closure_Rsmooth hH hγ hp ξ
  have hR2 : sqSum (probeZ (stateData' H0 E γ p) ξ) ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  refine ⟨closure_sliceZ ((closure_Fsmooth hH hγ hp ξ (v p.2)).div (hRs.pow 2) hR2), ?_⟩
  have hnum : DifferentiableAt ℝ (fun s => probeF (stateData' H0 E γ (p.1, s)) (v s)
      (probeZ (stateData' H0 E γ (p.1, s)) ξ)) p.2 := by
    have e : (fun s => probeF (stateData' H0 E γ (p.1, s)) (v s)
        (probeZ (stateData' H0 E γ (p.1, s)) ξ)) = fun s => ∑ x, v s x ^ 4 *
          (‖probeZ (stateData' H0 E γ (p.1, s)) ξ x‖ ^ 4 /
            (stateData' H0 E γ (p.1, s)).mass x) := by
      funext s
      simp only [probeF, mul_div_assoc]
    rw [e]
    exact DifferentiableAt.fun_sum fun x _ =>
      (hv x).differentiableAt.mul (closure_sliceS (closure_qsmooth hH hγ hp ξ x))
  exact hnum.div ((closure_sliceS hRs).pow 2) hR2

/-- Linearity of the generator on two real coordinates with regular slices. -/
private theorem closure_gen_lin (γ a b : ℝ) {A B : (Site l → ℝ) × ℝ → ℝ}
    {p : (Site l → ℝ) × ℝ} (hAZ : ContDiffAt ℝ 2 (fun Z => A (Z, p.2)) p.1)
    (hBZ : ContDiffAt ℝ 2 (fun Z => B (Z, p.2)) p.1)
    (hAs : DifferentiableAt ℝ (fun s => A (p.1, s)) p.2)
    (hBs : DifferentiableAt ℝ (fun s => B (p.1, s)) p.2) :
    gen γ (fun p' => ((a * A p' + b * B p' : ℝ) : ℂ)) p =
      (a : ℂ) * gen γ (fun p' => ((A p' : ℝ) : ℂ)) p +
        (b : ℂ) * gen γ (fun p' => ((B p' : ℝ) : ℂ)) p := by
  have hAZc : ContDiffAt ℝ 2 (fun Z => ((A (Z, p.2) : ℝ) : ℂ)) p.1 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ hAZ
  have hBZc : ContDiffAt ℝ 2 (fun Z => ((B (Z, p.2) : ℝ) : ℂ)) p.1 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ hBZ
  have hAsc : DifferentiableAt ℝ (fun s => ((A (p.1, s) : ℝ) : ℂ)) p.2 :=
    Complex.ofRealCLM.differentiableAt.comp _ hAs
  have hBsc : DifferentiableAt ℝ (fun s => ((B (p.1, s) : ℝ) : ℂ)) p.2 :=
    Complex.ofRealCLM.differentiableAt.comp _ hBs
  simp only [gen]
  have e1 : (fun s => ((a * A (p.1, s) + b * B (p.1, s) : ℝ) : ℂ)) =
      fun s => (a : ℂ) * ((A (p.1, s) : ℝ) : ℂ) + (b : ℂ) * ((B (p.1, s) : ℝ) : ℂ) := by
    funext s
    push_cast
    ring
  have e2 : (fun Z => ((a * A (Z, p.2) + b * B (Z, p.2) : ℝ) : ℂ)) =
      (fun Z => a • ((A (Z, p.2) : ℝ) : ℂ)) + fun Z => b • ((B (Z, p.2) : ℝ) : ℂ) := by
    funext Z
    simp only [Pi.add_apply, Complex.real_smul]
    push_cast
    ring
  rw [e1, e2, deriv_fun_add (hAsc.const_mul _) (hBsc.const_mul _), deriv_const_mul _ hAsc,
    deriv_const_mul _ hBsc,
    iteratedFDeriv_add_apply (hAZc.const_smul a) (hBZc.const_smul b),
    iteratedFDeriv_const_smul_apply' hAZc, iteratedFDeriv_const_smul_apply' hBZc]
  simp only [_root_.add_apply, _root_.smul_apply,
    Complex.real_smul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end ClosureGen

section ClosureOrient

variable {l : ℕ} [NeZero l]

/-- `F_v(z̄) = F_v(z)`. -/
private theorem closure_F_star (d : RespData l) (v : Site l → ℝ) (z : Site l → ℂ) :
    probeF d v (star z) = probeF d v z := by
  simp only [probeF, Pi.star_apply, norm_star]

/-- `‖z̄‖₂ = ‖z‖₂`. -/
private theorem closure_sqSum_star (z : Site l → ℂ) : sqSum (star z) = sqSum z := by
  simp only [sqSum, Pi.star_apply, norm_star]

/-- The ratio `Y₀` only sees `|z|`. -/
private theorem closure_ratioY0_star (d : RespData l) (H α : ℝ) (B : Finset (Site l))
    (z : Site l → ℂ) : ratioY0 d H α B (star z) = ratioY0 d H α B z := by
  simp only [ratioY0, closure_F_star, closure_sqSum_star]

/-- The ratio `Y_m` only sees `|z|`. -/
private theorem closure_ratioYm_star (d : RespData l) (α dm : ℝ) (m : ℕ) (B : Finset (Site l))
    (z : Site l → ℂ) : ratioYm d α dm m B (star z) = ratioYm d α dm m B z := by
  simp only [ratioYm, closure_F_star, closure_sqSum_star]

/-- The `ẑ`-orientation of `Y₀` at `ζ` is the `z`-orientation at `ζ̄`. -/
private theorem closure_Y0_false {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ H f : ℝ) (B : Finset (Site l)) (ζ : Site l → ℂ) (s : ℝ) (Z : Site l → ℝ) :
    Y0Fun' H0 E γ H f B ζ false s Z = Y0Fun' H0 E γ H f B (star ζ) true s Z := by
  simp only [Y0Fun', probeOut, Bool.false_eq_true, ↓reduceIte, closure_symm' hH,
    closure_ratioY0_star]

/-- The `ẑ`-orientation of `Y_m` at `ζ` is the `z`-orientation at `ζ̄`. -/
private theorem closure_Ym_false {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ f c : ℝ) (m : ℕ) (B : Finset (Site l)) (ζ : Site l → ℂ) (s : ℝ) (Z : Site l → ℝ) :
    YmFun' H0 E γ f c m B ζ false s Z = YmFun' H0 E γ f c m B (star ζ) true s Z := by
  simp only [YmFun', probeOut, Bool.false_eq_true, ↓reduceIte, closure_symm' hH,
    closure_ratioYm_star]

/-- The `ẑ`-orientation of the envelope at `ζ` is the `z`-orientation at `ζ̄`. -/
private theorem closure_Env_false {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ f c : ℝ) (m : ℕ) (B : Finset (Site l)) (ζ : Site l → ℂ) (s₀ s : ℝ) (Z : Site l → ℝ) :
    YmEnv' H0 E γ f c m B ζ false s₀ s Z = YmEnv' H0 E γ f c m B (star ζ) true s₀ s Z := by
  simp only [YmEnv', closure_Ym_false hH]

/-- No hit at `ξ` is no hit at `ξ̄`. -/
private theorem closure_hit_star {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (sc : Schedule) (E γ H s f : ℝ) (p : (Site l → ℝ) × ℝ) (B : Finset (Site l))
    (ξ : Site l → ℂ) (h : ¬ Hit sc (stateData' H0 E γ p) H s f B ξ) :
    ¬ Hit sc (stateData' H0 E γ p) H s f B (star ξ) := by
  rintro ⟨z, hz, hr⟩
  apply h
  have e1 : probeZ (stateData' H0 E γ p) (star ξ) = star (probeZhat (stateData' H0 E γ p) ξ) := by
    rw [closure_symm' hH, star_star]
  have e2 : probeZhat (stateData' H0 E γ p) (star ξ) = star (probeZ (stateData' H0 E γ p) ξ) := by
    rw [closure_symm' hH, star_star]
  refine ⟨star z, ?_, ?_⟩
  · rcases hz with hz | hz
    · rw [hz, e1, star_star]
      exact Set.mem_insert_of_mem _ rfl
    · rw [Set.mem_singleton_iff.1 hz, e2, star_star]
      exact Set.mem_insert _ _
  · simpa only [closure_ratioY0_star, closure_ratioYm_star] using hr

/-- `1`, `W³⁰` and each `(d_mW)^m`, `m ∈ 𝓜`, are at most `U`. -/
private theorem closure_Uw_ge (sc : Schedule) (d : RespData l) (s f : ℝ) (B : Finset (Site l))
    (hd : ∀ m ∈ sc.orders, 0 < sc.dw m s) (x : Site l) :
    1 ≤ Uw sc d s f B x ∧ (Real.exp ((s - f) / 4) * rhoSet d B x) ^ 30 ≤ Uw sc d s f B x ∧
      ∀ m ∈ sc.orders,
        (sc.dw m s * Real.exp ((s - f) / 4) * rhoSet d B x) ^ m ≤ Uw sc d s f B x := by
  have hρ := closure_rhoSet_nonneg d B x
  have hα := Real.exp_pos ((s - f) / 4)
  have hT : ∀ m ∈ sc.orders, 0 ≤ (sc.dw m s * Real.exp ((s - f) / 4) * rhoSet d B x) ^ m :=
    fun m hm => pow_nonneg (mul_nonneg (mul_nonneg (hd m hm).le hα.le) hρ) m
  have hT0 := Finset.sum_nonneg hT
  have hW := pow_nonneg (mul_nonneg hα.le hρ) 30
  unfold Uw
  refine ⟨by linarith, by linarith, fun m hm => ?_⟩
  have := Finset.single_le_sum hT hm
  linarith

/-- The threshold `γA^{2(2+d)} ≤ (2C_* + 2)^{−2}` makes the error `C_*(A^{2+d}√γ + A^{2(2+d)}γ)`
of the injection at most one. -/
private theorem closure_thr {Cst A γ : ℝ} (hC : 0 < Cst) (hA : 1 ≤ A) (hγ : 0 < γ)
    (h : γ * A ^ (2 * (2 + dExp)) ≤ (1 / (2 * Cst + 2)) ^ 2) :
    Cst * (A ^ (2 + dExp) * Real.sqrt γ + A ^ (2 * (2 + dExp)) * γ) ≤ 1 := by
  have hA0 : 0 ≤ A := by linarith
  have hpow : A ^ (2 * (2 + dExp)) = (A ^ (2 + dExp)) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hA0, Real.rpow_two]
  set a := A ^ (2 + dExp) * Real.sqrt γ with ha
  have ha0 : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hA0 _) (Real.sqrt_nonneg _)
  have ha2 : A ^ (2 * (2 + dExp)) * γ = a ^ 2 := by
    rw [hpow, ha, mul_pow, Real.sq_sqrt hγ.le]
  set ε := 1 / (2 * Cst + 2) with hε
  have hε0 : 0 < ε := by positivity
  have hεC : ε * (2 * Cst + 2) = 1 := by rw [hε]; field_simp
  have hale : a ≤ ε := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hε0.le ?_
    rw [← ha2, mul_comm]
    exact h
  rw [ha2]
  nlinarith

/-- `g(s) = e^{(s−f)/4}·γe^{−s/2}D` has `g′ = −g/4`. -/
private theorem closure_dg (f γ D s : ℝ) :
    HasDerivAt (fun s => Real.exp ((s - f) / 4) * (γ * Real.exp (-(s / 2)) * D))
      (-(1 / 4) * (Real.exp ((s - f) / 4) * (γ * Real.exp (-(s / 2)) * D))) s := by
  have h1 : HasDerivAt (fun s => Real.exp ((s - f) / 4)) (Real.exp ((s - f) / 4) * (1 / 4)) s :=
    (((hasDerivAt_id' s).sub_const f).div_const 4).exp
  have h2 : HasDerivAt (fun s => Real.exp (-(s / 2))) (Real.exp (-(s / 2)) * -(1 / 2)) s :=
    ((hasDerivAt_id' s).div_const 2).neg.exp
  exact (h1.mul ((h2.const_mul γ).mul_const D)).congr_deriv (by ring)

end ClosureOrient

/-- The drift closure (7.16) of `Y₀` before the hit for the base `H₀ + diag Z`,
`H₀` real symmetric, with `𝒜` bound after the schedule (§7.1.5). -/
theorem closure_driftY0' (q₀ KJ K60 KV KI κm κp C₀ H : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hH : 10 ^ 14 * (1 + KJ + (1 + closureD60 ^ 2) * K60) ≤ H) :
    ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Amin₀ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k → sc.lamOp = lamOp →
      Amin₀ ≤ Amin → ∀ Ac : ℝ,
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ f : ℝ) (p : (Site l → ℝ) × ℝ)
        (G : Spatial.CellGrid l) (B : Finset (Site l)) (ξ : Site l → ℂ) (o : Bool),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → p.2 ≤ f →
      RespGuard (stateData' H0 E γ p) q₀ KJ Ac KV KI 8 → (stateData' H0 E γ p).J 60 ≤ K60 →
      G.Comparable κm κp (1 / Real.sqrt (stateData' H0 E γ p).h) →
      MatrixBounds sc (stateData' H0 E γ p) p.2 G → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (stateData' H0 E γ p).rho a b ≤ C₀ * Real.exp ((f - p.2) / 2)) →
      ξ ≠ 0 → ¬ Hit sc (stateData' H0 E γ p) H p.2 f B ξ →
      γ * sc.A p.2 ^ (2 * (2 + dExp)) ≤ γ₀ →
      (gen γ (fun p' => ((Y0Fun' H0 E γ H f B ξ o p'.2 p'.1 : ℝ) : ℂ)) p).re ≤
        -Y0Fun' H0 E γ H f B ξ o p.2 p.1 / 2 + 1 / 8 := by
  intro k δ lamOp hk hδ hl0 hl1
  obtain ⟨Cst, Amin₀, hCst, hInj⟩ := probe_injection'' q₀ KJ K60 KV KI
    (2 * H ^ (1 / 4 : ℝ) + 2) 1 κm κp C₀ hq hKJ hκ k δ lamOp hk hδ hl0 hl1
  refine ⟨Amin₀, (1 / (2 * Cst + 2)) ^ 2, by positivity, ?_⟩
  intro sc Amin hsc hsk hsl hAmin Ac l _ H0 E γ f p G B ξ o hS hγ hp hpf hRG hJ60 hcomp hMB
    hBne hdiam hξ hhit hthr
  obtain ⟨ξ', hξ', hhit', hY⟩ : ∃ ξ' : Site l → ℂ, ξ' ≠ 0 ∧
      ¬ Hit sc (stateData' H0 E γ p) H p.2 f B ξ' ∧
      ∀ s Z, Y0Fun' H0 E γ H f B ξ o s Z = Y0Fun' H0 E γ H f B ξ' true s Z := by
    cases o
    · exact ⟨star ξ, star_ne_zero.2 hξ, closure_hit_star hS sc E γ H p.2 f p B ξ hhit,
        closure_Y0_false hS E γ H f B ξ⟩
    · exact ⟨ξ, hξ, hhit, fun s Z => rfl⟩
  simp only [hY]
  obtain ⟨hm, -, -, hc, hDs, -, hP, -, hC, -⟩ := closure_state hS hγ hp
  have hR : 0 < sqSum (probeZ (stateData' H0 E γ p) ξ') := (closure_sqSum' hS hγ hp ξ').2 hξ'
  have hK60 : 0 ≤ K60 := by
    refine le_trans (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hJ60
    exact mul_nonneg (mul_nonneg (hc b).le (pow_nonneg (closure_rho_nonneg _ a b) _))
      (sq_nonneg _)
  have hHbig : 2 * 10 ^ 14 ≤ H := by nlinarith [sq_nonneg closureD60]
  have hH0 : 0 < H := by linarith
  obtain ⟨hb1, hb2⟩ := closure_beforeHit' sc δ Amin H hsc hH0 hS hγ hp B ξ' hhit'
  obtain ⟨DB, -, hDB⟩ := closure_rhoSet_closed H0 hγ E B
  obtain ⟨-, -, hdw, -, hA1⟩ := closure_sched hsc
  have hU := closure_Uw_ge sc (stateData' H0 E γ p) p.2 f B fun m hm => hdw m hm p.2
  obtain ⟨vW, hvWd⟩ : ∃ vW : ℝ → Site l → ℝ, vW = fun s x =>
      (Real.exp ((s - f) / 4) * (γ * Real.exp (-(s / 2)) * DB x)) ^ 30 := ⟨_, rfl⟩
  have hvW : ∀ p' : (Site l → ℝ) × ℝ,
      vW p'.2 = fun x => (Real.exp ((p'.2 - f) / 4) * rhoSet (stateData' H0 E γ p') B x) ^ 30 :=
    fun p' => funext fun x => by rw [hvWd, hDB p' x]
  have hd1 : ∀ x, HasDerivAt (fun s => (fun (_ : ℝ) (_ : Site l) => (1 : ℝ)) s x ^ 4) 0 p.2 :=
    fun x => by simpa using hasDerivAt_const p.2 (1 : ℝ)
  have hdW : ∀ x, HasDerivAt (fun s => vW s x ^ 4) (-30 * vW p.2 x ^ 4) p.2 := fun x => by
    rw [hvWd]
    exact (((closure_dg f γ (DB x) p.2).pow 30).pow 4).congr_deriv
      (by simp only [Pi.pow_apply]; ring)
  have hI1 := hInj sc Amin hsc hsk hsl hAmin Ac l H0 E γ 0 f p G B ξ'
    (fun _ _ => (1 : ℝ)) (fun _ => 0) hS hγ hp le_rfl hpf hRG hJ60 hcomp hMB hBne hdiam
    (fun x => ⟨zero_le_one, by simpa using (hU x).1⟩) hd1 (fun x => by simp) hb1 hb2 hR
  have hIW := hInj sc Amin hsc hsk hsl hAmin Ac l H0 E γ 30 f p G B ξ' vW
    (fun x => -30 * vW p.2 x ^ 4) hS hγ hp (by norm_num) hpf hRG hJ60 hcomp hMB hBne hdiam
    (fun x => by
      rw [hvW p, one_mul]
      exact ⟨pow_nonneg (mul_nonneg (Real.exp_pos _).le (closure_rhoSet_nonneg _ _ _)) _,
        (hU x).2.1⟩) hdW (fun x => le_refl _) hb1 hb2 hR
  set d := stateData' H0 E γ p with hd
  set z := probeZ d ξ' with hz
  set R := sqSum z with hRdef
  set e := Cst * (sc.A p.2 ^ (2 + dExp) * Real.sqrt γ + sc.A p.2 ^ (2 * (2 + dExp)) * γ)
    with he
  set F1 := probeF d (fun _ => 1) z with hF1
  set FW := probeF d (fun x => (Real.exp ((p.2 - f) / 4) * rhoSet d B x) ^ 30) z with hFW
  have hI1' : (gen γ (fun p' => ((probeF (stateData' H0 E γ p') ((fun _ _ => (1 : ℝ)) p'.2)
      (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
        p).re ≤ -(1 + 0) * (F1 / R ^ 2) + 6 * closurePair d (fun _ => 1) z / R ^ 2 + e := hI1
  have hIW' : (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (vW p'.2)
      (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
        p).re ≤ -(1 + 30) * (FW / R ^ 2) +
          6 * closurePair d (fun x => (Real.exp ((p.2 - f) / 4) * rhoSet d B x) ^ 30) z /
            R ^ 2 + e := by
    have h := hIW
    rw [hvW p] at h
    exact h
  -- the generator is linear in the two ratios
  have hpt : ∀ p' : (Site l → ℝ) × ℝ, Y0Fun' H0 E γ H f B ξ' true p'.2 p'.1 =
      1 / H * (probeF (stateData' H0 E γ p') ((fun _ _ => (1 : ℝ)) p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2) +
      1 / H * (probeF (stateData' H0 E γ p') (vW p'.2) (probeZ (stateData' H0 E γ p') ξ') /
        sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2) := fun p' => by
    rw [hvW p']
    simp only [Y0Fun', ratioY0, probeOut, ↓reduceIte, Prod.mk.eta]
    ring
  obtain ⟨hZ1, hs1⟩ := closure_Yreg hS hγ hp ξ' (fun _ _ => (1 : ℝ)) (fun _ => 0) hd1 hR
  obtain ⟨hZW, hsW⟩ := closure_Yreg hS hγ hp ξ' vW (fun x => -30 * vW p.2 x ^ 4) hdW hR
  have hgen : (gen γ (fun p' => ((Y0Fun' H0 E γ H f B ξ' true p'.2 p'.1 : ℝ) : ℂ)) p).re =
      1 / H * (gen γ (fun p' => ((probeF (stateData' H0 E γ p') ((fun _ _ => (1 : ℝ)) p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
          p).re +
      1 / H * (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (vW p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
          p).re := by
    simp only [hpt]
    rw [closure_gen_lin γ (1 / H) (1 / H) hZ1 hZW hs1 hsW]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
  rw [hgen, hpt p]
  -- the pairings
  have hR2 : 0 < R ^ 2 := by positivity
  have hF10 : 0 ≤ F1 := closure_F_nonneg d hc _ z
  have hFW0 : 0 ≤ FW := closure_F_nonneg d hc _ z
  have hJ0 : d.J 0 ≤ KJ := hRG.2.1
  have hα : 0 < Real.exp ((p.2 - f) / 4) := Real.exp_pos _
  have hα1 : Real.exp ((p.2 - f) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hP1 : closurePair d (fun _ => 1) z ≤ Real.sqrt (KJ * F1) * R :=
    (closure_pairJ0 d hm hc hC hP z).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hJ0 hF10)) hR.le)
  have hPW : closurePair d (fun x => (Real.exp ((p.2 - f) / 4) * rhoSet d B x) ^ 30) z ≤
      2 * FW + closureD60 * Real.sqrt (K60 * FW) * R :=
    (closure_pairW d hm hc hC hP B _ hα hα1 z).trans (by
      have := closure_D60_pos
      gcongr)
  have hsq : ∀ K F : ℝ, 0 ≤ F → Real.sqrt (K * F) * R / R ^ 2 = Real.sqrt (K * (F / R ^ 2)) :=
    fun K F hF => by
      rw [← mul_div_assoc, Real.sqrt_div' _ hR2.le, Real.sqrt_sq hR.le]
      field_simp
  have hP1' : closurePair d (fun _ => 1) z / R ^ 2 ≤ Real.sqrt (KJ * (F1 / R ^ 2)) := by
    rw [← hsq KJ F1 hF10]
    exact div_le_div_of_nonneg_right hP1 hR2.le
  have hPW' : closurePair d (fun x => (Real.exp ((p.2 - f) / 4) * rhoSet d B x) ^ 30) z / R ^ 2 ≤
      2 * (FW / R ^ 2) + closureD60 * Real.sqrt (K60 * (FW / R ^ 2)) := by
    rw [← hsq K60 FW hFW0]
    refine (div_le_div_of_nonneg_right hPW hR2.le).trans (le_of_eq ?_)
    field_simp
  -- the error under the threshold
  have he1 : e ≤ 1 := closure_thr hCst (hA1 p.2) hγ hthr
  have hcl := probe_closureY0 KJ K60 closureD60 H (F1 / R ^ 2) (FW / R ^ 2) (2 * e / H)
    (by linarith) hK60 hH (div_nonneg hF10 hR2.le) (div_nonneg hFW0 hR2.le)
    (by rw [div_le_iff₀ hH0]; linarith)
  rw [abs_of_pos closure_D60_pos] at hcl
  have hkey : (gen γ (fun p' => ((probeF (stateData' H0 E γ p') ((fun _ _ => (1 : ℝ)) p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
          p).re +
      (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (vW p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
          p).re ≤
      -(F1 / R ^ 2) + 6 * Real.sqrt (KJ * (F1 / R ^ 2)) - 19 * (FW / R ^ 2) +
        6 * closureD60 * Real.sqrt (K60 * (FW / R ^ 2)) + 2 * e := by
    have h6 : 6 * closurePair d (fun _ => 1) z / R ^ 2 =
        6 * (closurePair d (fun _ => 1) z / R ^ 2) := by ring
    have h6' : 6 * closurePair d (fun x => (Real.exp ((p.2 - f) / 4) * rhoSet d B x) ^ 30) z /
        R ^ 2 = 6 * (closurePair d (fun x => (Real.exp ((p.2 - f) / 4) * rhoSet d B x) ^ 30) z /
          R ^ 2) := by ring
    rw [h6] at hI1'
    rw [h6'] at hIW'
    nlinarith
  have hval : 1 / H * (F1 / R ^ 2) + 1 / H * (FW / R ^ 2) = (F1 / R ^ 2 + FW / R ^ 2) / H := by
    ring
  have hval' : 1 / H * (probeF (stateData' H0 E γ p) ((fun _ _ => (1 : ℝ)) p.2)
        (probeZ (stateData' H0 E γ p) ξ') / sqSum (probeZ (stateData' H0 E γ p) ξ') ^ 2) +
      1 / H * (probeF (stateData' H0 E γ p) (vW p.2) (probeZ (stateData' H0 E γ p) ξ') /
        sqSum (probeZ (stateData' H0 E γ p) ξ') ^ 2) = (F1 / R ^ 2 + FW / R ^ 2) / H := by
    rw [hvW p, ← hval]
  rw [hval']
  have hsplit : (-(F1 / R ^ 2) + 6 * Real.sqrt (KJ * (F1 / R ^ 2)) - 19 * (FW / R ^ 2) +
      6 * closureD60 * Real.sqrt (K60 * (FW / R ^ 2)) + 2 * e) / H =
      (-(F1 / R ^ 2) + 6 * Real.sqrt (KJ * (F1 / R ^ 2)) - 19 * (FW / R ^ 2) +
        6 * closureD60 * Real.sqrt (K60 * (FW / R ^ 2))) / H + 2 * e / H := by ring
  have hdiv := div_le_div_of_nonneg_right hkey hH0.le
  rw [hsplit] at hdiv
  have hlhs : 1 / H * (gen γ (fun p' => ((probeF (stateData' H0 E γ p') ((fun _ _ => (1 : ℝ)) p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
          p).re +
      1 / H * (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (vW p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
          p).re =
      ((gen γ (fun p' => ((probeF (stateData' H0 E γ p') ((fun _ _ => (1 : ℝ)) p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
          p).re +
      (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (vW p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
          p).re) / H := by ring
  rw [hlhs]
  linarith

section ClosureYm

variable {l : ℕ} [NeZero l]

/-- `((cg)^m)⁴` with `g′ = −g/4` has derivative `−m((cg)^m)⁴`. -/
private theorem closure_dpow (c f γ D s : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    HasDerivAt (fun s => ((c * Real.exp ((s - f) / 4) * (γ * Real.exp (-(s / 2)) * D)) ^ m) ^ 4)
      (-(m : ℝ) * ((c * Real.exp ((s - f) / 4) * (γ * Real.exp (-(s / 2)) * D)) ^ m) ^ 4) s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := (((closure_dg f γ D s).const_mul c).pow (n + 1)).pow 4
  convert h using 1
  · funext s
    simp only [Pi.pow_apply]
    ring
  · simp only [Pi.pow_apply, Nat.add_sub_cancel]
    push_cast
    ring

/-- The envelope `(e^{m(s−s₀)/100}(cg)^m)⁴` has derivative `−0.96m(e^{m(s−s₀)/100}(cg)^m)⁴`. -/
private theorem closure_denv (c f γ D s₀ s : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    HasDerivAt (fun s => (Real.exp (m * (s - s₀) / 100) *
        (c * Real.exp ((s - f) / 4) * (γ * Real.exp (-(s / 2)) * D)) ^ m) ^ 4)
      (-(24 / 25 * m) * (Real.exp (m * (s - s₀) / 100) *
        (c * Real.exp ((s - f) / 4) * (γ * Real.exp (-(s / 2)) * D)) ^ m) ^ 4) s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hE : HasDerivAt (fun s => Real.exp (((n + 1 : ℕ) : ℝ) * (s - s₀) / 100))
      (Real.exp (((n + 1 : ℕ) : ℝ) * (s - s₀) / 100) * (((n + 1 : ℕ) : ℝ) * 1 / 100)) s :=
    ((((hasDerivAt_id' s).sub_const s₀).const_mul (((n + 1 : ℕ) : ℝ))).div_const 100).exp
  have h := (hE.mul (((closure_dg f γ D s).const_mul c).pow (n + 1))).pow 4
  convert h using 1
  · funext s
    simp only [Pi.pow_apply, Pi.mul_apply]
    push_cast
    ring
  · simp only [Pi.pow_apply, Pi.mul_apply, Nat.add_sub_cancel]
    push_cast
    ring

/-- The closure of the `Y_m` pairing: with `F ≤ R²`, `F₁ ≤ HR²` and
`η ≤ m/(96(16m)^mH^{1/4})`, `6⟨v²u, v²Pu⟩_c/R² ≤ 12Y + 24√Y + m/16` for `Y = F/R²`. -/
private theorem closure_YmBound {F F1 R H η Cm P m : ℝ} (hR : 0 < R) (hF0 : 0 ≤ F)
    (hF10 : 0 ≤ F1) (hFR : F ≤ R ^ 2) (hF1R : F1 ≤ H * R ^ 2) (hH : 0 < H) (hCm : 0 < Cm)
    (hη0 : 0 ≤ η) (hη : η ≤ m / (96 * Cm * H ^ (1 / 4 : ℝ)))
    (hP : P ≤ 2 * F + 4 * Real.sqrt F * R +
      Cm * η * Real.sqrt F * (F1 * F) ^ (1 / 4 : ℝ)) :
    6 * P / R ^ 2 ≤ 12 * (F / R ^ 2) + 24 * Real.sqrt (F / R ^ 2) + m / 16 := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hh4 : 0 < H ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hH _
  have hsF : Real.sqrt F ≤ R := by
    rw [← Real.sqrt_sq hR.le]
    exact Real.sqrt_le_sqrt hFR
  have hsF0 := Real.sqrt_nonneg F
  have h14 : (F1 * F) ^ (1 / 4 : ℝ) ≤ H ^ (1 / 4 : ℝ) * R := by
    have h1 : F1 * F ≤ H * R ^ 4 := by
      calc F1 * F ≤ H * R ^ 2 * R ^ 2 := mul_le_mul hF1R hFR hF0 (by positivity)
        _ = H * R ^ 4 := by ring
    calc (F1 * F) ^ (1 / 4 : ℝ) ≤ (H * R ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg hF10 hF0) h1 (by norm_num)
      _ = H ^ (1 / 4 : ℝ) * R := by
          rw [Real.mul_rpow hH.le (by positivity), show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
            Real.pow_rpow_inv_natCast hR.le (by norm_num)]
  have hη' : Cm * η * H ^ (1 / 4 : ℝ) ≤ m / 96 := by
    rw [le_div_iff₀ (by positivity)] at hη
    nlinarith
  have h14' := Real.rpow_nonneg (mul_nonneg hF10 hF0) (1 / 4 : ℝ)
  have hmix : Cm * η * Real.sqrt F * (F1 * F) ^ (1 / 4 : ℝ) ≤ m / 96 * R ^ 2 := by
    have hCη : 0 ≤ Cm * η := mul_nonneg hCm.le hη0
    calc Cm * η * Real.sqrt F * (F1 * F) ^ (1 / 4 : ℝ)
        ≤ Cm * η * R * (H ^ (1 / 4 : ℝ) * R) := by gcongr
      _ = Cm * η * H ^ (1 / 4 : ℝ) * R ^ 2 := by ring
      _ ≤ m / 96 * R ^ 2 := mul_le_mul_of_nonneg_right hη' hR2.le
  have hsY : Real.sqrt (F / R ^ 2) = Real.sqrt F / R := by
    rw [Real.sqrt_div' _ hR2.le, Real.sqrt_sq hR.le]
  rw [hsY, div_le_iff₀ hR2]
  have e : (12 * (F / R ^ 2) + 24 * (Real.sqrt F / R) + m / 16) * R ^ 2 =
      12 * F + 24 * Real.sqrt F * R + m / 16 * R ^ 2 := by
    field_simp
  rw [e]
  nlinarith

omit [NeZero l] in
/-- The noise coefficient only sees the `Z`-slice at the time of the state. -/
private theorem closure_noise_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (h : ∀ Z, F (Z, p.2) = G (Z, p.2)) (j : Site l) :
    noiseCoef γ F p j = noiseCoef γ G p j := by
  simp only [noiseCoef]
  congr 3
  funext Z
  exact h Z

end ClosureYm

/-- The drift closure of `Y_m` and of its envelope before the hit (§7.1.5) for the
base `H₀ + diag Z`, `H₀` real symmetric, with `𝒜` bound after the schedule. -/
theorem closure_driftYm' (q₀ KJ K60 KV KI κm κp C₀ H : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hκ : 0 < κm ∧ κm ≤ κp) (hH : 0 < H) :
    ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Amin₀ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k → sc.lamOp = lamOp →
      Amin₀ ≤ Amin → ∀ Ac : ℝ,
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ f : ℝ) (p : (Site l → ℝ) × ℝ)
        (G : Spatial.CellGrid l) (B : Finset (Site l)) (ξ : Site l → ℂ) (o : Bool)
        (η : ℕ → ℝ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → p.2 ≤ f →
      RespGuard (stateData' H0 E γ p) q₀ KJ Ac KV KI 8 → (stateData' H0 E γ p).J 60 ≤ K60 →
      G.Comparable κm κp (1 / Real.sqrt (stateData' H0 E γ p).h) →
      MatrixBounds sc (stateData' H0 E γ p) p.2 G → EtaBound sc (stateData' H0 E γ p) p.2 η →
      (∀ m ∈ sc.orders, 0 ≤ η m ∧ η m ≤ closureEta H m) → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (stateData' H0 E γ p).rho a b ≤ C₀ * Real.exp ((f - p.2) / 2)) →
      ξ ≠ 0 → ¬ Hit sc (stateData' H0 E γ p) H p.2 f B ξ →
      γ * sc.A p.2 ^ (2 * (2 + dExp)) ≤ γ₀ →
      ∀ m ∈ sc.orders,
        (gen γ (fun p' => ((YmFun' H0 E γ f (sc.dw m p.2) m B ξ o p'.2 p'.1 : ℝ) : ℂ))
            p).re ≤
          -(m * YmFun' H0 E γ f (sc.dw m p.2) m B ξ o p.2 p.1) / 2 + m / 8 ∧
        (gen γ (fun p' => ((YmEnv' H0 E γ f (sc.dw m p.2) m B ξ o p.2 p'.2 p'.1 : ℝ) : ℂ))
            p).re ≤
          -(m * YmFun' H0 E γ f (sc.dw m p.2) m B ξ o p.2 p.1) / 2 + m / 8 := by
  intro k δ lamOp hk hδ hl0 hl1
  obtain ⟨Cst, Amin₀, hCst, hInj⟩ := probe_injection'' q₀ KJ K60 KV KI
    (2 * H ^ (1 / 4 : ℝ) + 2) 1 κm κp C₀ hq hKJ hκ k δ lamOp hk hδ hl0 hl1
  refine ⟨Amin₀, (1 / (2 * Cst + 2)) ^ 2, by positivity, ?_⟩
  intro sc Amin hsc hsk hsl hAmin Ac l _ H0 E γ f p G B ξ o η hS hγ hp hpf hRG hJ60 hcomp hMB
    hEta hη hBne hdiam hξ hhit hthr m hmo
  obtain ⟨ξ', hξ', hhit', hY, hE⟩ : ∃ ξ' : Site l → ℂ, ξ' ≠ 0 ∧
      ¬ Hit sc (stateData' H0 E γ p) H p.2 f B ξ' ∧
      (∀ c s Z, YmFun' H0 E γ f c m B ξ o s Z = YmFun' H0 E γ f c m B ξ' true s Z) ∧
      ∀ c s₀ s Z, YmEnv' H0 E γ f c m B ξ o s₀ s Z = YmEnv' H0 E γ f c m B ξ' true s₀ s Z := by
    cases o
    · exact ⟨star ξ, star_ne_zero.2 hξ, closure_hit_star hS sc E γ H p.2 f p B ξ hhit,
        fun c => closure_Ym_false hS E γ f c m B ξ, fun c => closure_Env_false hS E γ f c m B ξ⟩
    · exact ⟨ξ, hξ, hhit, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  simp only [hY, hE]
  obtain ⟨hm, -, -, hc, -, -, hP, -, hC, -⟩ := closure_state hS hγ hp
  have hR : 0 < sqSum (probeZ (stateData' H0 E γ p) ξ') := (closure_sqSum' hS hγ hp ξ').2 hξ'
  obtain ⟨hb1, hb2⟩ := closure_beforeHit' sc δ Amin H hsc hH hS hγ hp B ξ' hhit'
  obtain ⟨DB, -, hDB⟩ := closure_rhoSet_closed H0 hγ E B
  obtain ⟨hord, -, hdw, hk600, hA1⟩ := closure_sched hsc
  have hm600 : (600 : ℝ) ≤ m := by
    have hk' : (600 : ℝ) ≤ sc.k := by exact_mod_cast hk600
    rcases hord m hmo with h | h
    · rw [h]
      exact hk'
    · rw [h]
      push_cast
      linarith
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hU := closure_Uw_ge sc (stateData' H0 E γ p) p.2 f B fun m hm => hdw m hm p.2
  set c := sc.dw m p.2 with hcdef
  have hc0 : 0 < c := hdw m hmo p.2
  obtain ⟨vc, hvcd⟩ : ∃ vc : ℝ → Site l → ℝ, vc = fun s x =>
      (c * Real.exp ((s - f) / 4) * (γ * Real.exp (-(s / 2)) * DB x)) ^ m := ⟨_, rfl⟩
  obtain ⟨ve, hved⟩ : ∃ ve : ℝ → Site l → ℝ, ve = fun s x => Real.exp (m * (s - p.2) / 100) *
      (c * Real.exp ((s - f) / 4) * (γ * Real.exp (-(s / 2)) * DB x)) ^ m := ⟨_, rfl⟩
  have hvc : ∀ p' : (Site l → ℝ) × ℝ, vc p'.2 =
      fun x => (c * Real.exp ((p'.2 - f) / 4) * rhoSet (stateData' H0 E γ p') B x) ^ m :=
    fun p' => funext fun x => by rw [hvcd, hDB p' x]
  have hve : ve p.2 =
      fun x => (c * Real.exp ((p.2 - f) / 4) * rhoSet (stateData' H0 E γ p) B x) ^ m :=
    funext fun x => by
      simp only [hved, hDB p x, sub_self, mul_zero, zero_div, Real.exp_zero, one_mul]
  have hdc : ∀ x, HasDerivAt (fun s => vc s x ^ 4) (-(m : ℝ) * vc p.2 x ^ 4) p.2 := fun x => by
    rw [hvcd]
    exact closure_dpow c f γ (DB x) p.2 m hm1
  have hde : ∀ x, HasDerivAt (fun s => ve s x ^ 4) (-(24 / 25 * m) * ve p.2 x ^ 4) p.2 :=
    fun x => by
      rw [hved]
      exact closure_denv c f γ (DB x) p.2 p.2 m hm1
  have hvbd : ∀ x, 0 ≤ (c * Real.exp ((p.2 - f) / 4) * rhoSet (stateData' H0 E γ p) B x) ^ m ∧
      (c * Real.exp ((p.2 - f) / 4) * rhoSet (stateData' H0 E γ p) B x) ^ m ≤
        1 * Uw sc (stateData' H0 E γ p) p.2 f B x := fun x =>
    ⟨pow_nonneg (mul_nonneg (mul_nonneg hc0.le (Real.exp_pos _).le)
      (closure_rhoSet_nonneg _ _ _)) _, by rw [one_mul]; exact (hU x).2.2 m hmo⟩
  have hIc := hInj sc Amin hsc hsk hsl hAmin Ac l H0 E γ m f p G B ξ' vc
    (fun x => -(m : ℝ) * vc p.2 x ^ 4) hS hγ hp (Nat.cast_nonneg _) hpf hRG hJ60 hcomp hMB hBne
    hdiam (fun x => by rw [hvc p]; exact hvbd x) hdc (fun x => le_refl _) hb1 hb2 hR
  have hIe := hInj sc Amin hsc hsk hsl hAmin Ac l H0 E γ (24 / 25 * m) f p G B ξ' ve
    (fun x => -(24 / 25 * m) * ve p.2 x ^ 4) hS hγ hp (by positivity) hpf hRG hJ60 hcomp hMB hBne
    hdiam (fun x => by rw [hve]; exact hvbd x) hde (fun x => le_refl _) hb1 hb2 hR
  rw [hvc p] at hIc
  rw [hve] at hIe
  -- the two functionals in the form of the injection
  have hptc : ∀ p' : (Site l → ℝ) × ℝ, YmFun' H0 E γ f c m B ξ' true p'.2 p'.1 =
      probeF (stateData' H0 E γ p') (vc p'.2) (probeZ (stateData' H0 E γ p') ξ') /
        sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 := fun p' => by
    rw [hvc p']
    simp only [YmFun', ratioYm, probeOut, ↓reduceIte, Prod.mk.eta]
  have hpte : ∀ p' : (Site l → ℝ) × ℝ, YmEnv' H0 E γ f c m B ξ' true p.2 p'.2 p'.1 =
      probeF (stateData' H0 E γ p') (ve p'.2) (probeZ (stateData' H0 E γ p') ξ') /
        sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 := fun p' => by
    have hexp : ∀ t : ℝ, Real.exp (t / 100) ^ 4 = Real.exp (t / 25) := fun t => by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [YmEnv', hptc p', ← mul_div_assoc]
    congr 1
    simp only [probeF, Finset.mul_sum, hvcd, hved]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow (Real.exp ((m : ℝ) * (p'.2 - p.2) / 100)), hexp]
    ring
  simp only [hptc, hpte]
  rw [hvc p]
  -- the bounds before the hit
  set d := stateData' H0 E γ p with hd
  set z := probeZ d ξ' with hz
  set R := sqSum z with hRdef
  set α := Real.exp ((p.2 - f) / 4) with hαdef
  set F := probeF d (fun x => (c * α * rhoSet d B x) ^ m) z with hF
  set F1 := probeF d (fun _ => 1) z with hF1
  set e := Cst * (sc.A p.2 ^ (2 + dExp) * Real.sqrt γ + sc.A p.2 ^ (2 * (2 + dExp)) * γ)
    with he
  have hR2 : 0 < R ^ 2 := by positivity
  have hF0 : 0 ≤ F := closure_F_nonneg d hc _ z
  have hF10 : 0 ≤ F1 := closure_F_nonneg d hc _ z
  have hFW0 := closure_F_nonneg d hc (fun x => (α * rhoSet d B x) ^ 30) z
  have hr0 : ratioY0 d H α B z < 1 :=
    lt_of_not_ge fun h => hhit' ⟨z, Set.mem_insert _ _, Or.inl h⟩
  have hrm : ratioYm d α c m B z < 1 :=
    lt_of_not_ge fun h => hhit' ⟨z, Set.mem_insert _ _, Or.inr ⟨m, hmo, h⟩⟩
  have hFR : F ≤ R ^ 2 := by
    unfold ratioYm at hrm
    exact ((div_lt_one hR2).1 hrm).le
  have hF1R : F1 ≤ H * R ^ 2 := by
    unfold ratioY0 at hr0
    have := (div_lt_one (by positivity)).1 hr0
    linarith
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hpair := closure_pairYm d hm hc hC hP B α c (η m) m hm1 hα0 hα1 hc0 (hMB.1 m hmo)
    (hEta m hmo) (hη m hmo).1 z
  have hηle : η m ≤ m / (96 * (16 * (m : ℝ)) ^ m * H ^ (1 / 4 : ℝ)) := (hη m hmo).2
  have hb := closure_YmBound hR hF0 hF10 hFR hF1R hH (by positivity) (hη m hmo).1 hηle hpair
  have he1 : e ≤ 1 := closure_thr hCst (hA1 p.2) hγ hthr
  have hY0 : 0 ≤ F / R ^ 2 := div_nonneg hF0 hR2.le
  have hcl := probe_closureYm m (F / R ^ 2) e hm600 hY0 (by linarith)
  have h6 : ∀ X : ℝ, 6 * X / R ^ 2 = 6 * (X / R ^ 2) := fun X => by ring
  rw [h6] at hIc hIe hb
  constructor
  · have hmY : -(1 + (m : ℝ)) * (F / R ^ 2) ≤ -(1 + 0.96 * m) * (F / R ^ 2) := by nlinarith
    have hIc' : (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (vc p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
          p).re ≤ -(1 + (m : ℝ)) * (F / R ^ 2) +
            6 * (closurePair d (fun x => (c * α * rhoSet d B x) ^ m) z / R ^ 2) + e := hIc
    linarith
  · have hIe' : (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (ve p'.2)
        (probeZ (stateData' H0 E γ p') ξ') / sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ))
          p).re ≤ -(1 + 24 / 25 * (m : ℝ)) * (F / R ^ 2) +
            6 * (closurePair d (fun x => (c * α * rhoSet d B x) ^ m) z / R ^ 2) + e := hIe
    have h96 : (0.96 : ℝ) = 24 / 25 := by norm_num
    rw [h96] at hcl
    linarith

/-- The bracket rates (7.15) before the hit for `Y₀`, `Y_m` and its envelope
(§7.1.4) for the base `H₀ + diag Z`, `H₀` real symmetric, with `𝒜` bound after the
schedule. -/
theorem closure_bracket' (q₀ KJ K60 KV KI H κm κp C₀ : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hκ : 0 < κm ∧ κm ≤ κp) (hH : 0 < H) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Cst Amin₀ : ℝ, 0 < Cst ∧ ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ Ac : ℝ, ∀ (l : ℕ) [NeZero l]
        (H0 : Matrix (Site l) (Site l) ℂ) (E γ f : ℝ)
        (p : (Site l → ℝ) × ℝ) (G : Spatial.CellGrid l) (B : Finset (Site l))
        (ξ : Site l → ℂ) (o : Bool),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → p.2 ≤ f →
      RespGuard (stateData' H0 E γ p) q₀ KJ Ac KV KI 8 →
      (stateData' H0 E γ p).J 60 ≤ K60 →
      G.Comparable κm κp (1 / Real.sqrt (stateData' H0 E γ p).h) →
      MatrixBounds sc (stateData' H0 E γ p) p.2 G → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (stateData' H0 E γ p).rho a b ≤ C₀ * Real.exp ((f - p.2) / 2)) →
      ξ ≠ 0 → ¬ Hit sc (stateData' H0 E γ p) H p.2 f B ξ →
      ∑ j, ‖noiseCoef γ (fun p' => ((Y0Fun' H0 E γ H f B ξ o p'.2 p'.1 : ℝ) : ℂ)) p j‖ ^ 2 ≤
          Cst * sc.A p.2 ^ (4 + 60 * dExp / k) * γ ∧
        ∀ m ∈ sc.orders,
          ∑ j, ‖noiseCoef γ (fun p' =>
              ((YmFun' H0 E γ f (sc.dw m p.2) m B ξ o p'.2 p'.1 : ℝ) : ℂ)) p j‖ ^ 2 ≤
            100 * B₀ ^ 2 * sc.Lfun p.2 ^ 2 * γ ∧
          ∑ j, ‖noiseCoef γ (fun p' =>
              ((YmEnv' H0 E γ f (sc.dw m p.2) m B ξ o p.2 p'.2 p'.1 : ℝ) : ℂ)) p j‖ ^ 2 ≤
            100 * B₀ ^ 2 * sc.Lfun p.2 ^ 2 * γ := by
  obtain ⟨B₀, hB₀, hBr⟩ := probe_bracket'' q₀ KJ K60 KV KI (2 * H ^ (1 / 4 : ℝ) + 2) H κm κp C₀
    hq hκ
  refine ⟨B₀, hB₀, fun k δ lamOp hk hδ hl0 hl1 => ?_⟩
  obtain ⟨Cst, Amin₀, hCst, hBk⟩ := hBr k δ lamOp hk hδ hl0 hl1
  refine ⟨Cst, Amin₀, hCst, ?_⟩
  intro sc Amin hsc hsk hsl hAmin Ac l _ H0 E γ f p G B ξ o hS hγ hp hpf hRG hJ60 hcomp hMB
    hBne hdiam hξ hhit
  obtain ⟨ξ', hξ', hhit', hY0, hY, hE⟩ : ∃ ξ' : Site l → ℂ, ξ' ≠ 0 ∧
      ¬ Hit sc (stateData' H0 E γ p) H p.2 f B ξ' ∧
      (∀ s Z, Y0Fun' H0 E γ H f B ξ o s Z = Y0Fun' H0 E γ H f B ξ' true s Z) ∧
      (∀ c m s Z, YmFun' H0 E γ f c m B ξ o s Z = YmFun' H0 E γ f c m B ξ' true s Z) ∧
      ∀ c m s₀ s Z, YmEnv' H0 E γ f c m B ξ o s₀ s Z = YmEnv' H0 E γ f c m B ξ' true s₀ s Z := by
    cases o
    · exact ⟨star ξ, star_ne_zero.2 hξ, closure_hit_star hS sc E γ H p.2 f p B ξ hhit,
        closure_Y0_false hS E γ H f B ξ, fun c m => closure_Ym_false hS E γ f c m B ξ,
        fun c m => closure_Env_false hS E γ f c m B ξ⟩
    · exact ⟨ξ, hξ, hhit, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  simp only [hY0, hY, hE]
  have hR : 0 < sqSum (probeZ (stateData' H0 E γ p) ξ') := (closure_sqSum' hS hγ hp ξ').2 hξ'
  obtain ⟨hb1, hb2⟩ := closure_beforeHit' sc δ Amin H hsc hH hS hγ hp B ξ' hhit'
  obtain ⟨h0, hm⟩ := hBk sc Amin hsc hsk hsl hAmin Ac l H0 E γ f p G B ξ' hS hγ hp hpf hRG hJ60
    hcomp hMB hBne hdiam hR hb1 hb2
  refine ⟨?_, fun m hmo => ⟨?_, ?_⟩⟩
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) h0
    rw [closure_noise_congr γ (G := fun p' => ((ratioY0 (stateData' H0 E γ p') H
      (Real.exp ((p'.2 - f) / 4)) B (probeZ (stateData' H0 E γ p') ξ') : ℝ) : ℂ)) (fun Z => rfl)]
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (hm m hmo)
    rw [closure_noise_congr γ (G := fun p' => ((ratioYm (stateData' H0 E γ p')
      (Real.exp ((p'.2 - f) / 4)) (sc.dw m p'.2) m B (probeZ (stateData' H0 E γ p') ξ') : ℝ) : ℂ))
      (fun Z => rfl)]
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (hm m hmo)
    rw [closure_noise_congr γ (G := fun p' => ((ratioYm (stateData' H0 E γ p')
      (Real.exp ((p'.2 - f) / 4)) (sc.dw m p'.2) m B (probeZ (stateData' H0 E γ p') ξ') : ℝ) : ℂ))
      (fun Z => by simp only [YmEnv', sub_self, mul_zero, zero_div, Real.exp_zero, one_mul]; rfl)]

/-! ### Nondegenerate instances -/

section ClosureExample

/-- The pairing data on the side-2 torus: `𝔪 = β = 1`, `G = ½𝟙𝟙ᵀ`, `ν ≡ i`, so `c ≡ 1` and
`D ≡ 1/4`. -/
local notation "exD" =>
  (RespData.mk (l := 2) 1 1 (Matrix.of fun _ _ => (1 / 2 : ℂ)) fun _ => Complex.I)

/-- The side-2 state `(0, log(37/260))` of `𝒰` at `E = 66/37`, `γ = 1/2`. -/
local notation "exS" =>
  stateData (66 / 37) (1 / 2) ((0 : Site 2 → ℝ), Real.log (37 / 260))

/-- The side-2 state of `exS` as the data of `stateData'` for the base `H₀ = A`. -/
local notation "exSB" =>
  stateData' (hopping 2) (66 / 37) (1 / 2) ((0 : Site 2 → ℝ), Real.log (37 / 260))

/-- The schedule `k = 600`, `𝓜 = {600}`, `d_k ≡ 1/100`, `A ≡ 1`, `λ_op = 1`. -/
local notation "exSc" =>
  (Schedule.mk 600 {600} (fun _ _ => 1 / 100) (fun _ => 1) 1)

/-- The input `z = δ_{(1,0)}` on the side-2 torus. -/
local notation "exZ" => (Pi.single ((1, 0) : Site 2) (1 : ℂ))

end ClosureExample

end Anderson2D.Probe
