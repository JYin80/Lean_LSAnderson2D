module

public import Anderson2D.Stage.RowExpColumn
public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.RowNode
public import Anderson2D.Stage.RowBarrier
public import Anderson2D.Stage.RowClean
public import Anderson2D.Evol.TypicalImproveSteps
public import Anderson2D.Native.CombesThomas

/-!
# The exponential row tests at a stage start

§14.5 of Proposition 8 [wa:prop] at the stage starts, and the restart of §14.7: the tests of
(14.11) [wa:high] before the first correction, from the Combes–Thomas bound for the hopping matrix;
their change across a join under the weighted column change (15.5) [co:weighted], where the ramp
restarts at `ζ₋`; and the first fourth test (14.12) [wa:decline] at the first stage start `j₀`
after `30Λ`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem rowExpStart_distComm (x z : Site l) :
    torusDist x z = torusDist z x := by
  unfold torusDist
  rw [Anderson2D.Native.combesThomas_cyc_comm x.1, Anderson2D.Native.combesThomas_cyc_comm x.2]


/-! ### The weights against the stretched exponential -/

section Weights

/-- `(1 + r)^n` is bounded by a multiple of the stretched exponential `exp(q r^b)`. -/
private theorem rowExpStart_expBound (n : ℕ) {q b : ℝ} (hq : 0 < q) (hb : 0 < b) :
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


/-- `h(r) = exp((δζ)^b r^b)`. -/
private theorem rowExpStart_rowH {δ ζ r : ℝ} (b : ℝ) (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r) :
    rowH δ ζ b r = Real.exp ((δ * ζ) ^ b * r ^ b) := by
  rw [rowH, Real.mul_rpow ha hr]

/-- The weight `h` against the weight `exp(q r^b)` of (15.5) [co:weighted]: `h(r) ≤ exp(q r^b)`
when `(δζ)^b ≤ q`. -/
theorem rowExpStart_rowH_exp {δ ζ b q r : ℝ} (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r) (hq : (δ * ζ) ^ b ≤ q) :
    rowH δ ζ b r ≤ Real.exp (q * r ^ b) := by
  rw [rowExpStart_rowH b ha hr]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hr b))

/-- The weight `w` against the weight `exp(q r^b)` of (15.5) [co:weighted]: when `τ(δζ)^b < q`, the
exponential absorbs the factor `(δζr)^{400}` up to a constant (§14.7). -/
theorem rowExpStart_wt_exp {δ ζ b τ q : ℝ} (ha : 0 ≤ δ * ζ) (hb : 0 < b)
    (hq : τ * (δ * ζ) ^ b < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → rowWt δ ζ b τ r ≤ C * Real.exp (q * r ^ b) := by
  obtain ⟨A, hA1, hA⟩ := rowExpStart_expBound 400 (sub_pos.2 hq) hb
  have hD : 0 ≤ (δ * ζ) ^ (400 : ℕ) := pow_nonneg ha _
  refine ⟨(1 + (δ * ζ) ^ (400 : ℕ)) * A, one_le_mul_of_one_le_of_one_le (by linarith) hA1,
    fun r hr => ?_⟩
  have h1 : rowH δ ζ b r ^ τ = Real.exp (τ * (δ * ζ) ^ b * r ^ b) := by
    rw [rowExpWeight_rowH_rpow, Real.mul_rpow ha hr, mul_assoc]
  have h2 : (δ * ζ * r) ^ (400 : ℕ) ≤
      (1 + (δ * ζ) ^ (400 : ℕ)) * (A * Real.exp ((q - τ * (δ * ζ) ^ b) * r ^ b)) := by
    rw [mul_pow]
    refine mul_le_mul (by linarith) ?_ (pow_nonneg hr _) (by linarith)
    exact (pow_le_pow_left₀ hr (by linarith) _).trans (hA r hr)
  rw [rowWt, h1]
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [show q * r ^ b = (q - τ * (δ * ζ) ^ b) * r ^ b + τ * (δ * ζ) ^ b * r ^ b by ring,
    Real.exp_add]
  ring

/-- Near `r = 0` the square of `w` is absorbed by `exp(2q r^b) − 1`: for `τ(δζ)^b < q` and `b ≤ 1`,
`w(r)² ≤ C(exp(2q r^b) − 1)`. -/
theorem rowExpStart_wt_sub {δ ζ b τ q : ℝ} (ha : 0 ≤ δ * ζ) (hb : 0 < b) (hb1 : b ≤ 1)
    (hτ : 0 ≤ τ) (hq0 : 0 < q) (hq : τ * (δ * ζ) ^ b < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      rowWt δ ζ b τ r ^ 2 ≤ C * (Real.exp (2 * q * r ^ b) - 1) := by
  obtain ⟨A, hA1, hA⟩ := rowExpStart_wt_exp ha hb hq
  -- the two regimes `r ≤ 1` and `r ≥ 1`
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (δ * ζ) ^ (400 : ℕ) * Real.exp q := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hE : 0 < 1 - Real.exp (-(2 * q)) := by
    have := Real.exp_lt_one_iff.2 (show -(2 * q) < 0 by linarith)
    linarith
  refine ⟨1 + B ^ 2 / (2 * q) + A ^ 2 / (1 - Real.exp (-(2 * q))), by
    have : 0 ≤ B ^ 2 / (2 * q) := by positivity
    have : 0 ≤ A ^ 2 / (1 - Real.exp (-(2 * q))) := div_nonneg (sq_nonneg _) hE.le
    linarith, fun r hr => ?_⟩
  have hrb : 0 ≤ r ^ b := Real.rpow_nonneg hr b
  have hX : 2 * q * r ^ b ≤ Real.exp (2 * q * r ^ b) - 1 := by
    linarith [Real.add_one_le_exp (2 * q * r ^ b)]
  have hX0 : 0 ≤ Real.exp (2 * q * r ^ b) - 1 := le_trans (by positivity) hX
  have hw0 := rowExpWeight_rowWt_nonneg b τ ha hr
  have hAE : 0 ≤ A ^ 2 / (1 - Real.exp (-(2 * q))) := div_nonneg (sq_nonneg _) hE.le
  have hBE : 0 ≤ B ^ 2 / (2 * q) := by positivity
  rcases le_total r 1 with h1 | h1
  · have hle : rowWt δ ζ b τ r ≤ B * r ^ (400 : ℕ) := by
      rw [rowWt, hB, mul_pow, rowExpWeight_rowH_rpow, Real.mul_rpow ha hr]
      have h2 : τ * ((δ * ζ) ^ b * r ^ b) ≤ q := by
        rw [← mul_assoc]
        have h3 := Real.rpow_le_one hr h1 hb.le
        have h4 : 0 ≤ τ * (δ * ζ) ^ b := mul_nonneg hτ (Real.rpow_nonneg ha b)
        exact (mul_le_of_le_one_right h4 h3).trans hq.le
      calc (δ * ζ) ^ (400 : ℕ) * r ^ (400 : ℕ) * Real.exp (τ * ((δ * ζ) ^ b * r ^ b))
          ≤ (δ * ζ) ^ (400 : ℕ) * r ^ (400 : ℕ) * Real.exp q :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)
        _ = _ := by ring
    have h2 : (r ^ (400 : ℕ)) ^ 2 ≤ r ^ b := by
      rw [← pow_mul, ← Real.rpow_natCast]
      rcases hr.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow hb.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (hb1.trans (by norm_num))
    calc rowWt δ ζ b τ r ^ 2 ≤ (B * r ^ (400 : ℕ)) ^ 2 := pow_le_pow_left₀ hw0 hle 2
      _ = B ^ 2 * (r ^ (400 : ℕ)) ^ 2 := mul_pow _ _ _
      _ ≤ B ^ 2 * r ^ b := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = B ^ 2 / (2 * q) * (2 * q * r ^ b) := by field_simp
      _ ≤ B ^ 2 / (2 * q) * (Real.exp (2 * q * r ^ b) - 1) := mul_le_mul_of_nonneg_left hX hBE
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX0
  · have h2 : Real.exp (2 * q * r ^ b) * (1 - Real.exp (-(2 * q))) ≤
        Real.exp (2 * q * r ^ b) - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have h3 := Real.one_le_rpow h1 hb.le
      have : 1 ≤ Real.exp (2 * q * r ^ b + -(2 * q)) := Real.one_le_exp (by nlinarith)
      linarith
    calc rowWt δ ζ b τ r ^ 2 ≤ (A * Real.exp (q * r ^ b)) ^ 2 := pow_le_pow_left₀ hw0 (hA r hr) 2
      _ = A ^ 2 * Real.exp (2 * q * r ^ b) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        congr 2
        push_cast
        ring
      _ = A ^ 2 / (1 - Real.exp (-(2 * q))) *
          (Real.exp (2 * q * r ^ b) * (1 - Real.exp (-(2 * q)))) := by field_simp
      _ ≤ A ^ 2 / (1 - Real.exp (-(2 * q))) * (Real.exp (2 * q * r ^ b) - 1) :=
        mul_le_mul_of_nonneg_left h2 hAE
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX0

/-- The restart of the row weight (§14.7): for `0 ≤ ζ₋ ≤ 1` the weight at the ramp start is at most
`ζ₋^{400}` times the weight at ramp value one. -/
theorem rowExpStart_wt_restart {δ ζ b τ r : ℝ} (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hr : 0 ≤ r) :
    rowWt δ ζ b τ r ≤ ζ ^ (400 : ℕ) * rowWt δ 1 b τ r := by
  have h1 : δ * ζ * r ≤ δ * 1 * r := by gcongr
  have h2 : rowH δ ζ b r ^ τ ≤ rowH δ 1 b r ^ τ :=
    Real.rpow_le_rpow (rowExpWeight_rowH_pos _ _ _ _).le
      (rowExpWeight_rowH_le hb (by positivity) h1) hτ
  rw [rowWt, rowWt, show δ * ζ * r = ζ * (δ * 1 * r) by ring, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)

/-- The restart of the high weight (§14.7): if `ζ₋^b ≤ τ` then
`h(r)²` at the ramp start is at most `e^{2ζ₋^b}` plus `w(r)²` at ramp value one. -/
theorem rowExpStart_rowH_restart {δ ζ b τ r : ℝ} (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hb : 0 ≤ b)
    (hτ : ζ ^ b ≤ τ) (hr : 0 ≤ r) :
    rowH δ ζ b r ^ 2 ≤ Real.exp (2 * ζ ^ b) + rowWt δ 1 b τ r ^ 2 := by
  have hz : 0 ≤ ζ ^ b := Real.rpow_nonneg hζ b
  have e : rowH δ ζ b r ^ 2 = rowH δ 1 b r ^ (2 * ζ ^ b) := by
    rw [rowExpWeight_rowH_rpow, rowH, ← Real.exp_natCast_mul,
      show δ * ζ * r = ζ * (δ * 1 * r) by ring, Real.mul_rpow hζ (by positivity)]
    congr 1
    push_cast
    ring
  rw [e]
  exact rowExpWeight_rowH_le_wt hb (by linarith) (by linarith) (by linarith) hr

end Weights

/-! ### The tests across a join -/

section Join

/-- Minkowski's inequality for a natural exponent in terms of bounds of the `p`-th powers. -/
private theorem rowExpStart_mink {ι : Type*} [Fintype ι] {p : ℕ} (hp : p ≠ 0) {f g e : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (he : ∀ i, 0 ≤ e i) (h : ∀ i, f i ≤ g i + e i)
    {G T : ℝ} (hG0 : 0 ≤ G) (hT0 : 0 ≤ T) (hG : ∑ i, g i ^ p ≤ G ^ p) (hT : ∑ i, e i ^ p ≤ T ^ p) :
    ∑ i, f i ^ p ≤ (G + T) ^ p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp
  have hp0 : (0 : ℝ) < p := by linarith
  have key := Real.Lp_add_le_of_nonneg (s := Finset.univ) hp1 (fun i _ => hg i) (fun i _ => he i)
  simp only [Real.rpow_natCast] at key
  have root : ∀ {S B : ℝ}, 0 ≤ S → 0 ≤ B → S ≤ B ^ p → S ^ (1 / (p : ℝ)) ≤ B := by
    intro S B hS hB hSB
    calc S ^ (1 / (p : ℝ)) ≤ (B ^ p) ^ (1 / (p : ℝ)) := Real.rpow_le_rpow hS hSB (by positivity)
      _ = B := by rw [one_div, Real.pow_rpow_inv_natCast hB hp]
  have hS0 : 0 ≤ ∑ i, (g i + e i) ^ p :=
    Finset.sum_nonneg fun i _ => pow_nonneg (add_nonneg (hg i) (he i)) _
  have h1 : (∑ i, (g i + e i) ^ p) ^ (1 / (p : ℝ)) ≤ G + T :=
    key.trans (add_le_add (root (Finset.sum_nonneg fun i _ => pow_nonneg (hg i) _) hG0 hG)
      (root (Finset.sum_nonneg fun i _ => pow_nonneg (he i) _) hT0 hT))
  have h2 : ∑ i, (g i + e i) ^ p ≤ (G + T) ^ p := by
    calc ∑ i, (g i + e i) ^ p = ((∑ i, (g i + e i) ^ p) ^ (1 / (p : ℝ))) ^ p := by
          rw [one_div, Real.rpow_inv_natCast_pow hS0 hp]
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hS0 _) h1 p
  exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hf i) (h i) p).trans h2

variable {d d' : RespData l} {q b R : ℝ}

/-- `|Y_x(z)|² = 𝒫_xz` for the normalized column of a positive solution. -/
private theorem rowExpStart_colSq (hd : RootState d) (x z : Site l) :
    ‖Stage.colY d x z‖ ^ 2 = d.P x z := by
  have hc := (field_markov d hd).2.2.2.2.1
  have h1 : 0 < d.m * d.mass x := mul_pos hd.2.1 (hc x)
  have h2 := (hc x).ne'
  have h3 := hd.2.1.ne'
  rw [Stage.colY, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h1.le, rowExpWeight_normSq hd, (rowExpWeight_ker hd one_pos).D_symm z x,
    RespData.P]
  field_simp

/-- The set weight of (15.5) [co:weighted] acts on a column by the factor `exp(q r_xz^b)`. -/
private theorem rowExpStart_weight (d : RespData l) (q b R : ℝ) (x z : Site l) (v : Site l → ℂ) :
    ‖(setWeight d q b R {x} *ᵥ v) z‖ = Real.exp (q * rDist d R x z ^ b) * ‖v z‖ := by
  have h : Stage.rhoSet d z {x} / R = rDist d R x z := by
    simp [Stage.rhoSet, rDist, RespData.rho, rowExpStart_distComm z x]
  rw [setWeight, mulVec_diagonal, h, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- States with the same `𝔪` and `β` have the same scaled distance. -/
private theorem rowExpStart_rEq (hm : d'.m = d.m) (hβ : d'.β = d.β) (x z : Site l) :
    rDist d' R x z = rDist d R x z := by
  rw [rDist, rDist, RespData.rho, RespData.rho, RespData.h, RespData.h, hm, hβ]

/-- The change of the weighted columns at one site. -/
private theorem rowExpStart_pt (d d' : RespData l) (hm : d'.m = d.m) (hβ : d'.β = d.β) {C : ℝ}
    {W : ℝ → ℝ} (hR : 0 < R) (hd : RootState d) (hW0 : ∀ r, 0 ≤ r → 0 ≤ W r)
    (hW : ∀ r, 0 ≤ r → W r ≤ C * Real.exp (q * r ^ b)) (x z : Site l) :
    W (rDist d' R x z) * ‖Stage.colY d' x z‖ ≤ W (rDist d R x z) * ‖Stage.colY d x z‖ +
      C * ‖(setWeight d q b R {x} *ᵥ (Stage.colY d' x - Stage.colY d x)) z‖ := by
  have hr := (rowExpWeight_ker hd hR).r_nonneg x z
  rw [rowExpStart_rEq hm hβ, rowExpStart_weight, Pi.sub_apply, ← mul_assoc]
  have h1 : ‖Stage.colY d' x z‖ ≤ ‖Stage.colY d x z‖ + ‖Stage.colY d' x z - Stage.colY d x z‖ := by
    have := norm_add_le (Stage.colY d x z) (Stage.colY d' x z - Stage.colY d x z)
    rwa [add_sub_cancel] at this
  calc W (rDist d R x z) * ‖Stage.colY d' x z‖ ≤ W (rDist d R x z) *
        (‖Stage.colY d x z‖ + ‖Stage.colY d' x z - Stage.colY d x z‖) :=
        mul_le_mul_of_nonneg_left h1 (hW0 _ hr)
    _ = W (rDist d R x z) * ‖Stage.colY d x z‖ +
        W (rDist d R x z) * ‖Stage.colY d' x z - Stage.colY d x z‖ := mul_add _ _ _
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (hW _ hr) (norm_nonneg _)) _

/-- A weighted row across a join: under the Euclidean line of (15.5) [co:weighted] with bound `ξ`,
a weight `W ≤ C exp(q r^b)` gives `(∑_z W²𝒫⁺_xz)^{1/2} ≤ (∑_z W²𝒫_xz)^{1/2} + Cξ`. -/
theorem rowExpStart_joinRow (hd : RootState d) (hd' : RootState d') (hm : d'.m = d.m)
    (hβ : d'.β = d.β) (hR : 0 < R) {C ξ θ : ℝ} (hC : 0 ≤ C) {W : ℝ → ℝ}
    (hW0 : ∀ r, 0 ≤ r → 0 ≤ W r) (hW : ∀ r, 0 ≤ r → W r ≤ C * Real.exp (q * r ^ b))
    {c : Site l → ℝ} (x : Site l)
    (h2 : wNorm 2 c (setWeight d q b R {x} *ᵥ (Stage.colY d' x - Stage.colY d x)) ≤ ξ)
    (hθ : ∑ z, W (rDist d R x z) ^ 2 * d.P x z ≤ θ) :
    ∑ z, W (rDist d' R x z) ^ 2 * d'.P x z ≤ (Real.sqrt θ + C * ξ) ^ 2 := by
  have hr := (rowExpWeight_ker hd hR).r_nonneg x
  have hr' := (rowExpWeight_ker hd' hR).r_nonneg x
  have hθ0 : 0 ≤ θ := le_trans (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg _) ((field_markov d hd).1 x z)) hθ
  obtain ⟨v, hv⟩ : ∃ v, v = setWeight d q b R {x} *ᵥ (Stage.colY d' x - Stage.colY d x) :=
    ⟨_, rfl⟩
  have hsq : Real.sqrt (∑ z, ‖v z‖ ^ 2) ≤ ξ := by
    refine le_of_eq_of_le ?_ (hv ▸ h2)
    rw [wNorm, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    norm_num
  have hξ : 0 ≤ ξ := (Real.sqrt_nonneg _).trans hsq
  have hv2 : ∑ z, ‖v z‖ ^ 2 ≤ ξ ^ 2 := (Real.sqrt_le_left hξ).1 hsq
  have h := rowExpStart_mink (p := 2) two_ne_zero
    (f := fun z => W (rDist d' R x z) * ‖Stage.colY d' x z‖)
    (g := fun z => W (rDist d R x z) * ‖Stage.colY d x z‖) (e := fun z => C * ‖v z‖)
    (fun z => mul_nonneg (hW0 _ (hr' z)) (norm_nonneg _))
    (fun z => mul_nonneg (hW0 _ (hr z)) (norm_nonneg _))
    (fun z => mul_nonneg hC (norm_nonneg _))
    (fun z => by rw [hv]; exact rowExpStart_pt d d' hm hβ hR hd hW0 hW x z)
    (Real.sqrt_nonneg θ) (mul_nonneg hC hξ)
    (by simpa only [mul_pow, rowExpStart_colSq hd, Real.sq_sqrt hθ0] using hθ)
    (by
      simp only [mul_pow, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hv2 (sq_nonneg _))
  simpa only [mul_pow, rowExpStart_colSq hd'] using h

/-- A weighted fourth moment across a join: under the `L⁴` line of (15.5) [co:weighted] in the
masses after the jump with bound `ξA`, a weight `W ≤ C exp(q r^b)` and masses with `c ≤ 2c⁺` give
`(∫W⁴(D⁺_xz)² dc⁺_z)^{1/4} ≤ (2∫W⁴D_xz² dc_z)^{1/4} + CξA`. -/
theorem rowExpStart_joinFourth (hd : RootState d) (hd' : RootState d') (hm : d'.m = d.m)
    (hβ : d'.β = d.β) (hR : 0 < R) {C ξA θ : ℝ} (hC : 0 ≤ C) {W : ℝ → ℝ}
    (hW0 : ∀ r, 0 ≤ r → 0 ≤ W r) (hW : ∀ r, 0 ≤ r → W r ≤ C * Real.exp (q * r ^ b))
    (hcc : ∀ z, d.mass z ≤ 2 * d'.mass z) (x : Site l)
    (h4 : wNorm 4 d'.mass (setWeight d q b R {x} *ᵥ (Stage.colY d' x - Stage.colY d x)) ≤ ξA)
    (hθ : ∑ z, d.mass z * W (rDist d R x z) ^ 4 * d.D x z ^ 2 ≤ θ) :
    ∑ z, d'.mass z * W (rDist d' R x z) ^ 4 * d'.D x z ^ 2 ≤
      ((2 * θ) ^ (1 / 4 : ℝ) + C * ξA) ^ 4 := by
  have hr := (rowExpWeight_ker hd hR).r_nonneg x
  have hr' := (rowExpWeight_ker hd' hR).r_nonneg x
  have hc := (field_markov d hd).2.2.2.2.1
  have hc' := (field_markov d' hd').2.2.2.2.1
  have hθ0 : 0 ≤ 2 * θ := by
    have : 0 ≤ θ := le_trans (Finset.sum_nonneg fun z _ => mul_nonneg
      (mul_nonneg (hc z).le (pow_nonneg (hW0 _ (hr z)) 4)) (sq_nonneg _)) hθ
    linarith
  obtain ⟨v, hv⟩ : ∃ v, v = setWeight d q b R {x} *ᵥ (Stage.colY d' x - Stage.colY d x) :=
    ⟨_, rfl⟩
  rw [← hv] at h4
  -- the weights `c⁺^{-1/4}` of the counting norm
  obtain ⟨s, hs⟩ : ∃ s : Site l → ℝ, s = fun z => d'.mass z ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  have hs0 : ∀ z, 0 ≤ s z := fun z => by rw [hs]; exact Real.rpow_nonneg (hc' z).le _
  have hs4 : ∀ z, s z ^ 4 = (d'.mass z)⁻¹ := fun z => by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (hc' z).le, ← Real.rpow_neg_one]
    norm_num
  have hS0 : 0 ≤ ∑ z, (s z * ‖v z‖) ^ 4 := Finset.sum_nonneg fun z _ => by positivity
  have hw4 : wNorm 4 d'.mass v = (∑ z, (s z * ‖v z‖) ^ 4) ^ (1 / 4 : ℝ) := by
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, hs4, show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat]
  have hξ : 0 ≤ ξA := by
    refine le_trans ?_ h4
    rw [hw4]
    exact Real.rpow_nonneg hS0 _
  have hv4 : ∑ z, (s z * ‖v z‖) ^ 4 ≤ ξA ^ 4 := by
    have h5 := pow_le_pow_left₀ (Real.rpow_nonneg hS0 _) (hw4 ▸ h4) 4
    rwa [show (1 / 4 : ℝ) = (((4 : ℕ) : ℝ)⁻¹) by norm_num,
      Real.rpow_inv_natCast_pow hS0 four_ne_zero] at h5
  have hY : ∀ {d : RespData l}, RootState d → ∀ z, ‖Stage.colY d x z‖ ^ 4 =
      (d.mass z * d.D x z) ^ 2 := fun hd z => by
    rw [show 4 = 2 * 2 from rfl, pow_mul, rowExpStart_colSq hd, RespData.P]
  have h := rowExpStart_mink (p := 4) four_ne_zero
    (f := fun z => s z * (W (rDist d' R x z) * ‖Stage.colY d' x z‖))
    (g := fun z => s z * (W (rDist d R x z) * ‖Stage.colY d x z‖))
    (e := fun z => C * (s z * ‖v z‖))
    (fun z => mul_nonneg (hs0 z) (mul_nonneg (hW0 _ (hr' z)) (norm_nonneg _)))
    (fun z => mul_nonneg (hs0 z) (mul_nonneg (hW0 _ (hr z)) (norm_nonneg _)))
    (fun z => mul_nonneg hC (mul_nonneg (hs0 z) (norm_nonneg _)))
    (fun z => by
      have h5 := mul_le_mul_of_nonneg_left
        (rowExpStart_pt d d' hm hβ hR hd hW0 hW x z) (hs0 z)
      rw [← hv] at h5
      refine h5.trans_eq ?_
      ring)
    (Real.rpow_nonneg hθ0 (1 / 4)) (mul_nonneg hC hξ)
    (by
      rw [show (1 / 4 : ℝ) = (((4 : ℕ) : ℝ)⁻¹) by norm_num,
        Real.rpow_inv_natCast_pow hθ0 four_ne_zero]
      refine le_trans (Finset.sum_le_sum fun z _ => ?_)
        ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hθ two_pos.le))
      rw [mul_pow, mul_pow, hs4, hY hd]
      have h6 : (d'.mass z)⁻¹ * d.mass z ≤ 2 := by
        rw [inv_mul_le_iff₀ (hc' z), mul_comm]
        exact hcc z
      have h7 : 0 ≤ d.mass z * W (rDist d R x z) ^ 4 * d.D x z ^ 2 :=
        mul_nonneg (mul_nonneg (hc z).le (pow_nonneg (hW0 _ (hr z)) 4)) (sq_nonneg _)
      calc (d'.mass z)⁻¹ * (W (rDist d R x z) ^ 4 * (d.mass z * d.D x z) ^ 2)
          = (d'.mass z)⁻¹ * d.mass z * (d.mass z * W (rDist d R x z) ^ 4 * d.D x z ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h6 h7)
    (by
      simp only [mul_pow C, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hv4 (by positivity))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) h
  have := (hc' z).ne'
  rw [mul_pow, mul_pow, hs4, hY hd']
  field_simp

end Join

/-! ### The tests at a stage start -/

section Start

variable {d : RespData l} {δ ζ b τ R : ℝ}

/-- `RowLine` is monotone in the ratio. -/
theorem rowExpStart_mono {𝔪 side DS j₀ s θ θ' : ℝ} (h𝔪 : 0 ≤ 𝔪) (hθ : θ ≤ θ')
    (h : RowLine d 𝔪 side DS R δ ζ b τ j₀ s θ) : RowLine d 𝔪 side DS R δ ζ b τ j₀ s θ' := by
  have hB : 0 ≤ rowB4 𝔪 j₀ s := by unfold rowB4; positivity
  exact ⟨h.1, fun x => (h.2.1 x).trans hθ, fun hj x => (h.2.2 hj x).trans (by gcongr)⟩

/-- `∑_z h²|C_xz|² = βy_x² ∑_z h²𝒫_xz`. -/
private theorem rowExpStart_rowC (hd : RootState d) (H : Site l → ℝ) (x : Site l) :
    ∑ z, H z ^ 2 * ‖d.C x z‖ ^ 2 = d.β * d.y x ^ 2 * ∑ z, H z ^ 2 * d.P x z := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hm := hd.2.1.ne'
  rw [rowExpWeight_normSq hd, RespData.P, RespData.mass, RespData.h]
  field_simp

/-- The functional `Z_h` of (14.11) [wa:high] from a bound of the rows `∑_z h²𝒫_xz ≤ K` and
`y ≤ 3/2`: `Z_h ≤ 9K/4`. -/
theorem rowExpStart_high (hd : RootState d) (hy : ∀ x, d.y x ≤ 3 / 2) {K : ℝ}
    (H : Site l → Site l → ℝ) (hK : ∀ x, ∑ z, H x z ^ 2 * d.P x z ≤ K) :
    rowExpHigh_Z d H ≤ 9 / 4 * K := by
  obtain ⟨hP0, -, -, -, -, -, -⟩ := field_markov d hd
  have hy0 : ∀ x, 0 < d.y x := by
    obtain ⟨-, -, H, E, -, hroot, -⟩ := hd
    exact hroot.2.2
  have hβ := hd.1
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  rw [rowExpHigh_Z, div_le_iff₀ (by positivity)]
  have h1 : ∀ x, ∑ z, H x z ^ 2 * ‖d.C x z‖ ^ 2 ≤ 9 / 4 * K * d.β := fun x => by
    rw [rowExpStart_rowC hd]
    have h2 : 0 ≤ ∑ z, H x z ^ 2 * d.P x z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (hP0 x z)
    have h3 : d.y x ^ 2 ≤ 9 / 4 := by nlinarith [hy x, hy0 x]
    calc d.β * d.y x ^ 2 * ∑ z, H x z ^ 2 * d.P x z ≤ d.β * (9 / 4) * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hβ.le) (hK x) h2 (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- The restart of the ramp (§14.7): the three tests of (14.11) [wa:high] and (14.12) [wa:decline]
at ramp value one give, for the weights at a ramp start `ζ₋ ≤ 1/2` with `ζ₋^b ≤ τ`, the rows
`∑_z h²𝒫_xz ≤ 9` and `∑_z w²𝒫_xz ≤ 1/16` and the fourth test at ratio `1/512`. -/
theorem rowExpStart_ramp {𝔪 side DS j₀ s : ℝ} (hd : RootState d) (h𝔪 : 0 ≤ 𝔪) (hR : 0 < R)
    (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 2) (hb : 0 < b) (hζτ : ζ ^ b ≤ τ)
    (h : RowLine d 𝔪 side DS R δ 1 b τ j₀ s 1) :
    (∀ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * d.P x z ≤ 9) ∧
      (∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1 / 16) ∧
      (j₀ ≤ s → ∀ x, ∑ z, d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2 ≤
        rowB4 𝔪 j₀ s / 512) := by
  obtain ⟨hP0, hP1, -, -, hc, -, -⟩ := field_markov d hd
  have hr := (rowExpWeight_ker hd hR).r_nonneg
  have hζb : ζ ^ b ≤ 1 := Real.rpow_le_one hζ (by linarith) hb.le
  have hτ : 0 ≤ τ := (Real.rpow_nonneg hζ b).trans hζτ
  have hB : 0 ≤ rowB4 𝔪 j₀ s := by unfold rowB4; positivity
  have hδ1 : 0 ≤ δ * 1 := by linarith
  have h400 : ζ ^ (400 : ℕ) ≤ 1 / 16 := by
    calc ζ ^ (400 : ℕ) ≤ (1 / 2) ^ (400 : ℕ) := pow_le_pow_left₀ hζ hζ1 _
      _ ≤ (1 / 2) ^ (4 : ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 16 := by norm_num
  have hwt : ∀ x z, rowWt δ ζ b τ (rDist d R x z) ≤ 1 / 16 * rowWt δ 1 b τ (rDist d R x z) :=
    fun x z => (rowExpStart_wt_restart hδ hζ (by linarith) hb.le hτ (hr x z)).trans
      (mul_le_mul_of_nonneg_right h400 (rowExpWeight_rowWt_nonneg b τ hδ1 (hr x z)))
  have hwt0 : ∀ x z, 0 ≤ rowWt δ ζ b τ (rDist d R x z) := fun x z =>
    rowExpWeight_rowWt_nonneg b τ (mul_nonneg hδ hζ) (hr x z)
  refine ⟨fun x => ?_, fun x => ?_, fun hj x => ?_⟩
  · have h1 : ∀ z, rowH δ ζ b (rDist d R x z) ^ 2 * d.P x z ≤
        Real.exp 2 * d.P x z + rowWt δ 1 b τ (rDist d R x z) ^ 2 * d.P x z := fun z => by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hP0 x z)
      refine (rowExpStart_rowH_restart hδ hζ hb.le hζτ (hr x z)).trans ?_
      have := Real.exp_le_exp.2 (show 2 * ζ ^ b ≤ 2 by linarith)
      linarith
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP1 x, mul_one]
    have h2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    linarith [h.2.1 x]
  · refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hwt0 x z) (hwt x z) 2) (hP0 x z)).trans ?_
    simp only [mul_pow, mul_assoc, ← Finset.mul_sum]
    have := h.2.1 x
    linarith
  · have h1 : ∀ z, d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2 ≤
        (1 / 16) ^ 4 * (d.mass z * rowWt δ 1 b τ (rDist d R x z) ^ 4 * d.D x z ^ 2) := fun z => by
      have h2 := pow_le_pow_left₀ (hwt0 x z) (hwt x z) 4
      calc _ ≤ d.mass z * (1 / 16 * rowWt δ 1 b τ (rDist d R x z)) ^ 4 * d.D x z ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (hc z).le) (sq_nonneg _)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [← Finset.mul_sum]
    have := h.2.2 hj x
    linarith

/-- The tests at a stage start (§14.5 and §14.7): from the rows `∑_z h²𝒫_xz ≤ 9`,
`∑_z w²𝒫_xz ≤ 1/16` and, for `j₀ ≤ s`, the fourth test at ratio `1/512` at the state before the
join, for the weights at the ramp start `ζ`, the two column bounds of (15.5) [co:weighted] at a rate
`q` with `τ(δζ)^b < q`, `(δζ)^b ≤ q` and small `ξ`, `ξA` give after the join `Z_h ≤ 36` and the
tests (14.11) [wa:high], (14.12) [wa:decline] at ratio `1/4`. -/
theorem rowExpStart_join {q : ℝ} (ha : 0 ≤ δ * ζ) (hb : 0 < b) (hτ : τ * (δ * ζ) ^ b < q)
    (hq : (δ * ζ) ^ b ≤ q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (𝔪 DS R j₀ s ξ A : ℝ),
      RootState d → RootState d' → d'.m = d.m → d'.β = d.β → 0 < R → 3 ≤ 𝔪 → 0 ≤ DS →
      (∀ x, d'.y x ≤ 3 / 2) → (∀ x, d.mass x ≤ 2 * d'.mass x) →
      (∀ x, wNorm 2 d'.mass (setWeight d q b R {x} *ᵥ
        (Stage.colY d' x - Stage.colY d x)) ≤ ξ) →
      (∀ x, wNorm 4 d'.mass (setWeight d q b R {x} *ᵥ
        (Stage.colY d' x - Stage.colY d x)) ≤ ξ * A) →
      C * ξ ≤ 1 / 4 →
      (j₀ ≤ s → C * (ξ * A) ≤ 1 / 4) →
      (∀ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * d.P x z ≤ 9) →
      (∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1 / 16) →
      (j₀ ≤ s → ∀ x, ∑ z, d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2 ≤
        rowB4 𝔪 j₀ s / 512) →
      RowLine d' 𝔪 l DS R δ ζ b τ j₀ s (1 / 4) ∧
        rowExpHigh_Z d' (fun x z => rowH δ ζ b (rDist d' R x z)) ≤ 36 := by
  obtain ⟨C, hC1, hC⟩ := rowExpStart_wt_exp ha hb hτ
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC1, ?_⟩
  intro l _ d d' 𝔪 DS R j₀ s ξ A hd hd' hm hβ hR h𝔪 hDS hy hcc h2' h4 hCξ hCA hH hW hF
  have hξ1 : ξ ≤ 1 := by nlinarith
  have hH0 : ∀ r, 0 ≤ r → 0 ≤ rowH δ ζ b r := fun r _ => (rowExpWeight_rowH_pos _ _ _ _).le
  have hZ : rowExpHigh_Z d' (fun x z => rowH δ ζ b (rDist d' R x z)) ≤ 36 := by
    refine (rowExpStart_high hd' hy _ (K := 16) fun x => ?_).trans (by norm_num)
    refine (rowExpStart_joinRow hd hd' hm hβ hR (C := 1) zero_le_one hH0
      (fun r hr => by rw [one_mul]; exact rowExpStart_rowH_exp ha hr hq) x (h2' x) (hH x)).trans ?_
    have hξ0 : 0 ≤ ξ := le_trans (Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg ((field_markov d' hd').2.2.2.2.1 a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _) (h2' x)
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith
  refine ⟨⟨hZ.trans ?_, fun x => ?_, fun hj x => ?_⟩, hZ⟩
  · calc (36 : ℝ) ≤ 3 ^ (4 : ℝ) := by norm_num
      _ ≤ 𝔪 ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) h𝔪 (by norm_num)
      _ ≤ 𝔪 ^ (DS + 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · have hξ0 : 0 ≤ ξ := le_trans (Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg ((field_markov d' hd').2.2.2.2.1 a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _) (h2' x)
    refine (rowExpStart_joinRow hd hd' hm hβ hR hC0
      (fun r hr => rowExpWeight_rowWt_nonneg b τ ha hr) hC x (h2' x) (hW x)).trans ?_
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : 0 ≤ C * ξ := mul_nonneg hC0 hξ0
    nlinarith
  · have hB1 : 1 ≤ rowB4 𝔪 j₀ s := by
      have : 0 ≤ 𝔪 ^ (0.01 : ℝ) * Real.exp (-(s - j₀)) := by positivity
      unfold rowB4
      linarith
    have hξA : 0 ≤ ξ * A := le_trans (Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg ((field_markov d' hd').2.2.2.2.1 a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _) (h4 x)
    refine (rowExpStart_joinFourth hd hd' hm hβ hR hC0
      (fun r hr => rowExpWeight_rowWt_nonneg b τ ha hr) hC hcc x (h4 x) (hF hj x)).trans ?_
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = rowB4 𝔪 j₀ s ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    have ht1 : 1 ≤ t := ht ▸ Real.one_le_rpow hB1 (by norm_num)
    have ht4 : t ^ 4 = rowB4 𝔪 j₀ s := by
      rw [ht, show (1 / 4 : ℝ) = (((4 : ℕ) : ℝ)⁻¹) by norm_num]
      exact Real.rpow_inv_natCast_pow (by linarith) four_ne_zero
    have e : (2 * (rowB4 𝔪 j₀ s / 512)) ^ (1 / 4 : ℝ) = t / 4 := by
      rw [← ht4, show 2 * (t ^ 4 / 512) = (t / 4) ^ 4 by ring,
        show (1 / 4 : ℝ) = (((4 : ℕ) : ℝ)⁻¹) by norm_num]
      exact Real.pow_rpow_inv_natCast (by linarith) four_ne_zero
    rw [e, ← ht4]
    have h5 : t / 4 + C * (ξ * A) ≤ t / 2 := by linarith [hCA hj]
    calc (t / 4 + C * (ξ * A)) ^ 4 ≤ (t / 2) ^ 4 :=
          pow_le_pow_left₀ (add_nonneg (by linarith) (mul_nonneg hC0 hξA)) h5 4
      _ = t ^ 4 / 16 := by ring
      _ ≤ _ := by linarith [pow_nonneg (by linarith : 0 ≤ t) 4]

end Start

/-! ### The first fourth test -/

section First

/-- The first fourth test of §14.5: at a stage start `s ≤ j₀`, the bounds `Z_h ≤ 𝔪^{D_*+4}` and
`J₀ ≤ C_J` give, by interpolation between no weight and the weight `h`, the fourth test
(14.12) [wa:decline] at any fixed ratio `θ` for `𝔪` large, when
`4τ(4a + D_* + 4) ≤ 1/200`. -/
theorem rowExpStart_first (a CJ DS b τ θ : ℝ) (hb : 0 < b) (hτ0 : 0 < τ)
    (hτ1 : 4 * τ < 1) (hexp : 4 * τ * (4 * a + DS + 4) ≤ 1 / 200) (hθ : 0 < θ) :
    ∃ 𝔪₁ : ℝ, 1 < 𝔪₁ ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (𝔪 δ ζ R j₀ s : ℝ),
      𝔪₁ ≤ 𝔪 → RootState d → PolySize d 𝔪 a → d.β ≤ 1 → d.J 0 ≤ CJ → 0 < R → 0 ≤ δ * ζ →
      rowExpHigh_Z d (fun x z => rowH δ ζ b (rDist d R x z)) ≤ 𝔪 ^ (DS + 4) → s ≤ j₀ →
      ∀ x, ∑ z, d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2 ≤
        θ * rowB4 𝔪 j₀ s := by
  obtain ⟨C, hC1, hC⟩ := rowExpWeight_rowWt_le_rowH hb hτ0
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C ^ 4 * max 1 CJ / θ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact div_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))) hθ.le
  refine ⟨2 + M ^ (200 : ℕ), by have := pow_nonneg hM0 200; linarith, ?_⟩
  intro l _ d 𝔪 δ ζ R j₀ s h𝔪 hd hPS hβ hJ hR ha hZ hs x
  have hM200 := pow_nonneg hM0 200
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hP0, hP1, -, -, hc, -, -⟩ := field_markov d hd
  have hK := rowExpWeight_ker hd hR
  have hm := hd.2.1
  obtain ⟨hcard, hcM, hm1, hm2⟩ := hPS
  have hpa : 0 < 𝔪 ^ a := Real.rpow_pos_of_pos h𝔪0 a
  have hinv : ∀ {t : ℝ}, 𝔪 ^ (-a) ≤ t → 1 / t ≤ 𝔪 ^ a := fun {t} ht => by
    rw [Real.rpow_neg h𝔪0.le] at ht
    rw [one_div]
    exact inv_le_of_inv_le₀ hpa ht
  -- no weight
  have h0 : ∑ z, d.mass z * d.D x z ^ 2 ≤ max 1 CJ := by
    have h1 := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    simp only [mul_zero, pow_zero, mul_one] at h1
    refine (h1.trans ?_).trans (le_max_right _ _)
    simpa only [RespData.J, mul_zero, pow_zero, mul_one] using hJ
  -- the weight `h`
  have hh : ∑ z, d.mass z * rowH δ ζ b (rDist d R x z) ^ 2 * d.D x z ^ 2 ≤
      𝔪 ^ (4 * a + DS + 4) := by
    have h1 : ∀ z, d.mass z * rowH δ ζ b (rDist d R x z) ^ 2 * d.D x z ^ 2 ≤
        𝔪 ^ a * (𝔪 ^ a * 𝔪 ^ a) * (rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2) := fun z => by
      have hle : d.D x z ≤ 𝔪 ^ a := by
        have h2 : d.P x z ≤ 1 := (Finset.single_le_sum (fun z _ => hP0 x z)
          (Finset.mem_univ z)).trans_eq (hP1 x)
        rw [RespData.P, mul_comm, ← le_div_iff₀ (hc z)] at h2
        exact h2.trans (hinv (hcM z).1)
      have he : d.mass z * d.D x z = 1 / d.m * (1 / d.mass x) * ‖d.C x z‖ ^ 2 := by
        rw [rowExpWeight_normSq hd]
        have := (hc x).ne'
        have := hm.ne'
        field_simp
      have h3 : 1 / d.m * (1 / d.mass x) ≤ 𝔪 ^ a * 𝔪 ^ a :=
        mul_le_mul (hinv hm1) (hinv (hcM x).1) (by have := hc x; positivity) hpa.le
      calc _ = d.D x z * (rowH δ ζ b (rDist d R x z) ^ 2 * (d.mass z * d.D x z)) := by ring
        _ ≤ 𝔪 ^ a * (rowH δ ζ b (rDist d R x z) ^ 2 *
            (𝔪 ^ a * 𝔪 ^ a * ‖d.C x z‖ ^ 2)) := by
          rw [he]
          have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖d.C x z‖)
          have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (rowH δ ζ b (rDist d R x z)))
          refine mul_le_mul hle h5 ?_ hpa.le
          have := hc x
          positivity
        _ = _ := by ring
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2 ≤ 𝔪 ^ a * 𝔪 ^ (DS + 4) := by
      have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
      have hl2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ a := by
        have e : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
          rw [Fintype.card_prod, ZMod.card]
          push_cast
          ring
        rwa [e] at hcard
      have hβ0 := hd.1
      rw [rowExpHigh_Z, div_le_iff₀ (by positivity)] at hZ
      have h3 := Finset.single_le_sum
        (f := fun x => ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2)
        (fun x _ => Finset.sum_nonneg fun z _ => by positivity) (Finset.mem_univ x)
      refine (h3.trans hZ).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (l : ℝ) ^ 2 * d.β ≤ (l : ℝ) ^ 2 * 1 := by gcongr
        _ ≤ 𝔪 ^ a := by rwa [mul_one]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    simp only [← Real.rpow_add h𝔪0]
    congr 1
    ring
  -- interpolation
  have hpt : ∀ z, d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2 ≤
      C ^ 4 * ((d.mass z * d.D x z ^ 2) ^ (1 - 4 * τ) *
        (d.mass z * rowH δ ζ b (rDist d R x z) ^ 2 * d.D x z ^ 2) ^ (4 * τ)) := fun z => by
    have hr := hK.r_nonneg x z
    have hX : 0 ≤ d.mass z * d.D x z ^ 2 := mul_nonneg (hc z).le (sq_nonneg _)
    have hH := (rowExpWeight_rowH_pos δ ζ b (rDist d R x z)).le
    have h1 : rowWt δ ζ b τ (rDist d R x z) ^ 4 ≤
        C ^ 4 * (rowH δ ζ b (rDist d R x z) ^ 2) ^ (4 * τ) := by
      refine (pow_le_pow_left₀ (rowExpWeight_rowWt_nonneg b τ ha hr) (hC δ ζ _ ha hr) 4).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (_ ^ (2 * τ)) 4, ← Real.rpow_mul hH,
        ← Real.rpow_natCast (rowH δ ζ b (rDist d R x z)) 2, ← Real.rpow_mul hH]
      congr 2
      push_cast
      ring
    have h2 : (d.mass z * d.D x z ^ 2) ^ (1 - 4 * τ) *
        (d.mass z * rowH δ ζ b (rDist d R x z) ^ 2 * d.D x z ^ 2) ^ (4 * τ) =
        d.mass z * d.D x z ^ 2 * (rowH δ ζ b (rDist d R x z) ^ 2) ^ (4 * τ) := by
      rw [show d.mass z * rowH δ ζ b (rDist d R x z) ^ 2 * d.D x z ^ 2 =
        d.mass z * d.D x z ^ 2 * rowH δ ζ b (rDist d R x z) ^ 2 by ring,
        Real.mul_rpow hX (sq_nonneg _), ← mul_assoc,
        ← Real.rpow_add_of_nonneg hX (by linarith) (by linarith), sub_add_cancel, Real.rpow_one]
    rw [h2]
    calc _ = d.mass z * d.D x z ^ 2 * rowWt δ ζ b τ (rDist d R x z) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hX
      _ = _ := by ring
  refine (Finset.sum_le_sum fun z _ => hpt z).trans ?_
  rw [← Finset.mul_sum]
  have h1 := rowExpWeight_holder_sum Finset.univ (by linarith : 0 < 4 * τ) hτ1
    (a := fun z => d.mass z * d.D x z ^ 2)
    (b := fun z => d.mass z * rowH δ ζ b (rDist d R x z) ^ 2 * d.D x z ^ 2)
    (fun z => mul_nonneg (hc z).le (sq_nonneg _))
    (fun z => mul_nonneg (mul_nonneg (hc z).le (sq_nonneg _)) (sq_nonneg _))
  have h2 : (∑ z, d.mass z * d.D x z ^ 2) ^ (1 - 4 * τ) ≤ max 1 CJ := by
    calc _ ≤ (max 1 CJ) ^ (1 - 4 * τ) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun z _ => mul_nonneg (hc z).le (sq_nonneg _)) h0 (by linarith)
      _ ≤ (max 1 CJ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)
      _ = _ := Real.rpow_one _
  have h3 : (∑ z, d.mass z * rowH δ ζ b (rDist d R x z) ^ 2 * d.D x z ^ 2) ^ (4 * τ) ≤
      𝔪 ^ (1 / 200 : ℝ) := by
    calc _ ≤ (𝔪 ^ (4 * a + DS + 4)) ^ (4 * τ) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hc z).le (sq_nonneg _))
            (sq_nonneg _)) hh (by linarith)
      _ = 𝔪 ^ (4 * τ * (4 * a + DS + 4)) := by rw [← Real.rpow_mul h𝔪0.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h𝔪1 hexp
  have hp0 : 0 ≤ 𝔪 ^ (1 / 200 : ℝ) := by positivity
  have h4 : C ^ 4 * (max 1 CJ * 𝔪 ^ (1 / 200 : ℝ)) ≤ θ * 𝔪 ^ (0.01 : ℝ) := by
    have h5 : M ≤ 𝔪 ^ (1 / 200 : ℝ) := by
      rw [show (1 / 200 : ℝ) = (((200 : ℕ) : ℝ)⁻¹) by norm_num]
      calc M = (M ^ (200 : ℕ)) ^ (((200 : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast hM0 (by norm_num)).symm
        _ ≤ _ := Real.rpow_le_rpow hM200 (by linarith) (by positivity)
    have h6 : 𝔪 ^ (0.01 : ℝ) = 𝔪 ^ (1 / 200 : ℝ) * 𝔪 ^ (1 / 200 : ℝ) := by
      rw [← Real.rpow_add h𝔪0]
      norm_num
    have h7 : C ^ 4 * max 1 CJ = θ * M := by rw [hM]; field_simp
    rw [← mul_assoc, h7, h6, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hp0) hθ.le
  have h5 : (1 : ℝ) ≤ Real.exp (-(s - j₀)) := Real.one_le_exp (by linarith)
  have h6 : 𝔪 ^ (0.01 : ℝ) ≤ rowB4 𝔪 j₀ s := by
    have := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg h𝔪0.le (0.01 : ℝ))
    unfold rowB4
    linarith
  calc _ ≤ C ^ 4 * (max 1 CJ * 𝔪 ^ (1 / 200 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        exact mul_le_mul h2 h3 (Real.rpow_nonneg (Finset.sum_nonneg fun z _ =>
          mul_nonneg (mul_nonneg (hc z).le (sq_nonneg _)) (sq_nonneg _)) _)
          (zero_le_one.trans (le_max_left _ _))
    _ ≤ θ * 𝔪 ^ (0.01 : ℝ) := h4
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 hθ.le

end First

/-! ### The Combes–Thomas bound for the hopping matrix -/

section Free

/-- The entries of the hopping matrix with a potential are those of the real torus Hamiltonian. -/
private theorem rowExpStart_hamEq (Z : Site l → ℝ) (y w : Site l) :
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
private theorem rowExpStart_pencilOp (Z : Site l → ℝ) (E β a : ℝ)
    (ν u : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν *ᵥ u = Anderson2D.Native.combesThomas_op
      (fun y => Z y - β * (ν y).re) (fun y => β * (ν y).im - a) E a u := by
  funext y
  have h1 : (respHam Z *ᵥ u) y = Anderson2D.Native.combesThomas_nbr u y + (Z y : ℂ) * u y := by
    rw [← Anderson2D.Native.combesThomas_ham_mulVec]
    simp only [mulVec, dotProduct, rowExpStart_hamEq]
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
private theorem rowExpStart_resolvent (Z : Site l → ℝ) (E β a : ℝ)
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
    rw [hv, hs, ← rowExpStart_pencilOp]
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

/-- The data of (11.1) over a positive root of the hopping matrix with a potential is a positive
solution. -/
private theorem rowExpStart_root (E γ Y s₀ : ℝ) (hγ : 0 < γ)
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
private theorem rowExpStart_entry (E γ Y s₀ : ℝ) (hγ : 0 < γ)
    (hY : 0 < Y) (Z : Site l → ℝ) (ν : Site l → ℂ)
    (hν : IsPositiveRoot (respHam Z) E (remVar γ s₀) ν) (x z : Site l) :
    (clData E γ Y (Z, s₀) ν).P x z = remVar γ s₀ *
      ‖(fieldPencil (respHam Z) E (remVar γ s₀) ν)⁻¹ x z‖ ^ 2 *
        ((clData E γ Y (Z, s₀) ν).y z / (clData E γ Y (Z, s₀) ν).y x) := by
  have hroot := rowExpStart_root E γ Y s₀ hγ hY Z ν hν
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


/-- The estimates in `𝔪` that the start reads hold for all large `𝔪`. -/
private theorem rowExpStart_large (C₀ K e ε L κ : ℝ) (he : 0 < e) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → 1 < 𝔪 ∧ C₀ * (2 + Real.log 𝔪) ≤ 𝔪 ^ (1 / 2 : ℝ) ∧
      256 * (C₀ * (2 + Real.log 𝔪)) ≤ 𝔪 ^ (2 * e) ∧ L ≤ 𝔪 ^ e ∧
      𝔪 ^ K * Real.exp (-(ε * (𝔪 ^ e - L))) ≤ κ := by
  have hlog : ∀ s : ℝ, 0 < s → ∀ᶠ x : ℝ in Filter.atTop,
      256 * (|C₀| * (2 + Real.log x)) ≤ x ^ s := fun s hs => by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ 1 / (768 * (|C₀| + 1)) * ‖x ^ s‖ :=
      (isLittleO_log_rpow_atTop hs).bound (by positivity)
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually_ge_atTop 1
    filter_upwards [h1, h2, Filter.eventually_ge_atTop (1 : ℝ)] with x h1 h2 h3
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity),
      one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    have := abs_nonneg C₀
    nlinarith
  have h1 := hlog (1 / 2) (by norm_num)
  have h2 := hlog (2 * e) (by linarith)
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, L ≤ x ^ e := (tendsto_rpow_atTop he).eventually_ge_atTop L
  have h4 : ∀ᶠ x : ℝ in Filter.atTop, x ^ K * Real.exp (-(ε * (x ^ e - L))) ≤ κ := by
    have h5 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K / e) ε hε).comp
      (tendsto_rpow_atTop he)).mul_const (Real.exp (ε * L))
    rw [zero_mul] at h5
    filter_upwards [h5.eventually_le_const hκ, Filter.eventually_ge_atTop (1 : ℝ)] with x h6 h7
    refine le_of_eq_of_le ?_ h6
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ he.ne', mul_assoc, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_gt_atTop (1 : ℝ)).and (h1.and (h2.and (h3.and h4))))
  refine ⟨M, fun x hx => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hM x hx
  have h6 : C₀ * (2 + Real.log x) ≤ |C₀| * (2 + Real.log x) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [Real.log_nonneg a1.le])
  have h7 : 0 ≤ |C₀| * (2 + Real.log x) :=
    mul_nonneg (abs_nonneg _) (by linarith [Real.log_nonneg a1.le])
  exact ⟨a1, by linarith, by linarith, a4, a5⟩

/-- §14.5 of Proposition 8 [wa:prop], before the first correction: at `s₀ = d log 𝔟`, for every
real potential `Z` and every positive root of the hopping matrix with `1/2 ≤ y ≤ 3/2`, the
Combes–Thomas bound gives `∑_z (exp(Q r_xz^b) − 1)𝒫_xz ≤ κ` for every fixed `Q`, `0 < b ≤ 1` and
`κ > 0`, for `𝔪` large depending on `Q, b, κ, A_b, B₀` and the bounds of `Y`. -/
theorem rowExpStart_free (c₀ C₀ Ab B₀ Q b κ : ℝ) (hc₀ : 0 < c₀) (hAb : 1 ≤ Ab)
    (hQ : 0 ≤ Q) (hb : 0 < b) (hb1 : b ≤ 1) (hκ : 0 < κ) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E Y : ℝ, c₀ ≤ Y → Y ≤ C₀ * (2 + Real.log 𝔪) →
    let s₀ := dExp * Real.log 𝔟
    ∀ (Z : Site l → ℝ) (ν : Site l → ℂ),
      IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s₀) ν →
      let d := clData E (1 / 𝔪) Y (Z, s₀) ν
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) → ∀ x,
      ∑ z, (Real.exp (Q * rDist d (capLen 𝔟 s₀ s₀) x z ^ b) - 1) * d.P x z ≤ κ := by
  have hd : 0 < dExp := by norm_num [dExp]
  have hAb0 : 0 < Ab := by linarith
  -- below `ε` the weight is close to one; above `ε` the rate `Q r^b` is at most `L r`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (Real.log (1 + κ / 2) / (Q + 1)) ^ (1 / b) := ⟨_, rfl⟩
  have hlogκ : 0 < Real.log (1 + κ / 2) := Real.log_pos (by linarith)
  have hε0 : 0 < ε := hε ▸ Real.rpow_pos_of_pos (by positivity) _
  have hεb : ε ^ b = Real.log (1 + κ / 2) / (Q + 1) := by
    rw [hε, ← Real.rpow_mul (by positivity), one_div_mul_cancel hb.ne', Real.rpow_one]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Q * ε ^ (b - 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = dExp / (4 * Ab) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  obtain ⟨𝔪₀, hlarge⟩ := rowExpStart_large C₀ (2 * (B₀ + 1) + 2) e ε L (κ / 2 * (c₀ ^ 2 / 96)) he0
    hε0 (by positivity)
  refine ⟨𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl E Y hcY hYC s₀ Z ν hν d hy x
  obtain ⟨h1𝔪', hC𝔪, hC2, hLe, hout⟩ := hlarge 𝔪 h𝔪
  have h1𝔪 : 1 ≤ 𝔪 := h1𝔪'.le
  have h0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := hc₀.trans_le hcY
  have h1𝔟 : 1 ≤ 𝔟 := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : 𝔟 ^ Ab ≤ 1 := Real.rpow_le_one h𝔟0.le hcon.le hAb0.le
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 𝔟 ^ dExp := ⟨_, rfl⟩
  have h1D : 1 ≤ D := hD ▸ Real.one_le_rpow h1𝔟 hd.le
  have hD0 : 0 < D := by linarith
  have hD2 : D ≤ 2 * 𝔪 := by
    have h2 : (1 : ℝ) ≤ 2 * 𝔪 := by linarith
    calc D ≤ (2 * 𝔪) ^ dExp := hD ▸ Real.rpow_le_rpow h𝔟0.le h𝔟2 hd.le
      _ ≤ (2 * 𝔪) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 (by norm_num [dExp])
      _ = 2 * 𝔪 := Real.rpow_one _
  have hDlow : 𝔪 ^ (4 * e) ≤ D := by
    have h1 : 𝔪 ^ Ab⁻¹ ≤ 𝔟 := by
      have h := Real.rpow_le_rpow h0.le h𝔪𝔟 (inv_nonneg.2 hAb0.le)
      rwa [Real.rpow_rpow_inv h𝔟0.le hAb0.ne'] at h
    rw [hD, show 4 * e = Ab⁻¹ * dExp by rw [he]; field_simp, Real.rpow_mul h0.le]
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
  have hYm : Y ≤ 𝔪 := by
    refine (hYC.trans hC𝔪).trans ?_
    calc 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1𝔪 (by norm_num)
      _ = 𝔪 := Real.rpow_one _
  have hroot : RootState d := rowExpStart_root E (1 / 𝔪) Y s₀ (one_div_pos.2 h0) hY0 Z ν hν
  obtain ⟨hPnn, hProw, -, -, -, -, -⟩ := field_markov d hroot
  have hdh : d.h = Y ^ 3 * D⁻¹ / 𝔪 ^ 2 := by
    change Y ^ 2 * remVar (1 / 𝔪) s₀ / (1 / (1 / 𝔪 * Y)) = _
    rw [← hβp, hβpD]
    have := h0.ne'
    have := hD0.ne'
    have := hY0.ne'
    field_simp
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.2 hD0
  have hsqrth : Real.sqrt d.h = Y * Real.sqrt Y / (Real.sqrt D * 𝔪) := by
    have e : d.h = (Y * Real.sqrt Y / (Real.sqrt D * 𝔪)) ^ 2 := by
      rw [hdh, div_pow, mul_pow, mul_pow, Real.sq_sqrt hY0.le, Real.sq_sqrt hD0.le]
      have := h0.ne'
      have := hD0.ne'
      field_simp
    rw [e, Real.sqrt_sq (by positivity)]
  -- the linear rate in the scaled distance
  have hrate : 𝔪 ^ e ≤ Real.sqrt D / (16 * Real.sqrt Y) := by
    rw [le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : 256 * Y ≤ 𝔪 ^ (2 * e) := le_trans (by linarith) hC2
    have h2 : (𝔪 ^ e) ^ 2 = 𝔪 ^ (2 * e) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
      congr 1
      push_cast
      ring
    calc (𝔪 ^ e * (16 * Real.sqrt Y)) ^ 2 = (𝔪 ^ e) ^ 2 * (256 * Real.sqrt Y ^ 2) := by ring
      _ = 𝔪 ^ (2 * e) * (256 * Y) := by rw [h2, Real.sq_sqrt hY0.le]
      _ ≤ 𝔪 ^ (2 * e) * 𝔪 ^ (2 * e) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 𝔪 ^ (4 * e) := by rw [← Real.rpow_add h0]; congr 1; ring
      _ ≤ D := hDlow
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
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 96 * 𝔪 ^ 2 / c₀ ^ 2 * Real.exp (-(ε * (𝔪 ^ e - L))) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hterm : ∀ z, (Real.exp (Q * rDist d D x z ^ b) - 1) * d.P x z ≤ κ / 2 * d.P x z + W := by
    intro z
    have hr0 : 0 ≤ rDist d D x z := (rowExpWeight_ker hroot hD0).r_nonneg x z
    by_cases hcase : rDist d D x z ≤ ε
    · have h1 : Real.exp (Q * rDist d D x z ^ b) ≤ 1 + κ / 2 := by
        rw [← Real.exp_log (show 0 < 1 + κ / 2 by linarith)]
        refine Real.exp_le_exp.2 ?_
        have h2 : rDist d D x z ^ b ≤ ε ^ b := Real.rpow_le_rpow hr0 hcase hb.le
        rw [hεb] at h2
        calc Q * rDist d D x z ^ b ≤ (Q + 1) * (Real.log (1 + κ / 2) / (Q + 1)) :=
              mul_le_mul (by linarith) h2 (Real.rpow_nonneg hr0 _) (by linarith)
          _ = _ := mul_div_cancel₀ _ (by linarith)
      have h3 := mul_le_mul_of_nonneg_right (show Real.exp (Q * rDist d D x z ^ b) - 1 ≤ κ / 2 by
        linarith) (hPnn x z)
      linarith
    · rw [not_le] at hcase
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = rDist d D x z := ⟨_, rfl⟩
      rw [← hr] at hcase hr0 ⊢
      have hrpos : 0 < r := hε0.trans hcase
      have hfar : a / 8 * (torusDist z x : ℝ) = r * (Real.sqrt D / (16 * Real.sqrt Y)) := by
        have hreq : r = (torusDist x z : ℝ) * Real.sqrt d.h / D := hr
        rw [hreq, hsqrth, rowExpStart_distComm z x, ha, hβpD]
        have h1 : D = Real.sqrt D * Real.sqrt D := (Real.mul_self_sqrt hD0.le).symm
        have h2 := hsD.ne'
        have h3 := hsY.ne'
        have h4 := h0.ne'
        generalize Real.sqrt D = u at *
        subst h1
        field_simp
        ring
      have hexp : Q * r ^ b ≤ L * r := by
        have h1 : r ^ b = r ^ (b - 1) * r := by
          rw [← Real.rpow_add_one hrpos.ne', sub_add_cancel]
        have h2 : r ^ (b - 1) ≤ ε ^ (b - 1) :=
          Real.rpow_le_rpow_of_nonpos hε0 hcase.le (by linarith)
        rw [h1, hL, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hr0) hQ
      have hres : ‖(fieldPencil (respHam Z) E βp ν)⁻¹ x z‖ ≤
          2 / a * Real.exp (-(a / 16 * (torusDist z x : ℝ))) := by
        rw [root_resolvent_symm (gen_herm Z) (gen_real Z) hdet]
        exact rowExpStart_resolvent Z E βp a ha0 ha1 ν hνim hdet x z
      have hsq : ‖(fieldPencil (respHam Z) E βp ν)⁻¹ x z‖ ^ 2 ≤
          4 / a ^ 2 * Real.exp (-(r * 𝔪 ^ e)) := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hres 2
        rw [mul_pow, div_pow, ← Real.exp_natCast_mul] at h
        refine h.trans ?_
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hrate hr0
        push_cast
        linarith
      have hyr : d.y z / d.y x ≤ 3 := by
        rw [div_le_iff₀ (by linarith [(hy x).1])]
        linarith [(hy z).2, (hy x).1]
      have hyr0 : 0 ≤ d.y z / d.y x :=
        div_nonneg (by linarith [(hy z).1]) (by linarith [(hy x).1])
      have hP : d.P x z ≤ 96 * 𝔪 ^ 2 / c₀ ^ 2 * Real.exp (-(r * 𝔪 ^ e)) := by
        have e1 : d.P x z = βp * ‖(fieldPencil (respHam Z) E βp ν)⁻¹ x z‖ ^ 2 *
            (d.y z / d.y x) := by
          rw [hβp]
          exact rowExpStart_entry E (1 / 𝔪) Y s₀ (one_div_pos.2 h0) hY0 Z ν hν x z
        rw [e1]
        have h := mul_le_mul (mul_le_mul_of_nonneg_left hsq hβp0.le) hyr hyr0 (by positivity)
        refine h.trans ?_
        have e2 : βp * (4 / a ^ 2 * Real.exp (-(r * 𝔪 ^ e))) * 3 =
            48 * 𝔪 * D / Y ^ 2 * Real.exp (-(r * 𝔪 ^ e)) := by
          rw [ha, hβpD]
          have := h0.ne'
          have := hD0.ne'
          have := hY0.ne'
          field_simp
          ring
        rw [e2]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : 48 * 𝔪 * D ≤ 96 * 𝔪 ^ 2 := by
          have h := mul_le_mul_of_nonneg_left hD2 (show (0 : ℝ) ≤ 48 * 𝔪 by positivity)
          exact h.trans_eq (by ring)
        exact div_le_div₀ (by positivity) h1 (pow_pos hc₀ 2) (pow_le_pow_left₀ hc₀.le hcY 2)
      have h1 : Real.exp (Q * r ^ b) - 1 ≤ Real.exp (L * r) := by
        have := Real.exp_le_exp.2 hexp
        linarith
      have h2 : (Real.exp (Q * r ^ b) - 1) * d.P x z ≤
          Real.exp (L * r) * (96 * 𝔪 ^ 2 / c₀ ^ 2 * Real.exp (-(r * 𝔪 ^ e))) :=
        mul_le_mul h1 hP (hPnn x z) (Real.exp_pos _).le
      have h3 : Real.exp (L * r) * (96 * 𝔪 ^ 2 / c₀ ^ 2 * Real.exp (-(r * 𝔪 ^ e))) ≤ W := by
        have e3 : Real.exp (L * r) * (96 * 𝔪 ^ 2 / c₀ ^ 2 * Real.exp (-(r * 𝔪 ^ e))) =
            96 * 𝔪 ^ 2 / c₀ ^ 2 * Real.exp (-(r * (𝔪 ^ e - L))) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
        rw [e3, hW]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
        exact mul_le_mul_of_nonneg_right hcase.le (by linarith)
      have h4 : 0 ≤ κ / 2 * d.P x z := mul_nonneg (by linarith) (hPnn x z)
      linarith
  have hsumW : (Fintype.card (Site l) : ℝ) * W ≤ κ / 2 := by
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    have hl2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * (B₀ + 1)) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, mul_comm]
      norm_num
    have e1 : 𝔪 ^ (2 * (B₀ + 1) + 2) = 𝔪 ^ (2 * (B₀ + 1)) * 𝔪 ^ 2 := by
      rw [Real.rpow_add h0, Real.rpow_two]
    rw [e1] at hout
    rw [hcard, hW]
    have h1 : (l : ℝ) ^ 2 * (96 * 𝔪 ^ 2 / c₀ ^ 2 * Real.exp (-(ε * (𝔪 ^ e - L)))) ≤
        𝔪 ^ (2 * (B₀ + 1)) * (96 * 𝔪 ^ 2 / c₀ ^ 2 * Real.exp (-(ε * (𝔪 ^ e - L)))) :=
      mul_le_mul_of_nonneg_right hl2 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hout (show 0 ≤ 96 / c₀ ^ 2 by positivity)
    refine h1.trans (le_trans (le_of_eq ?_) (h2.trans_eq ?_))
    · ring
    · field_simp
  rw [hR]
  refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hProw x, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  linarith

/-- The rows before the first correction at one state (§14.5): if
`∑_z (exp(2q r_xz^b) − 1)𝒫_xz ≤ κ` with `τ(δζ)^b < q`, `(δζ)^b ≤ q`, then `∑_z h²𝒫_xz ≤ 1 + κ`
and `∑_z w²𝒫_xz ≤ Cκ`, with `C` depending on `δζ, b, τ, q`. -/
theorem rowExpStart_freeRows {δ ζ b τ q : ℝ} (ha : 0 ≤ δ * ζ) (hb : 0 < b) (hb1 : b ≤ 1)
    (hτ0 : 0 ≤ τ) (hq0 : 0 < q) (hτ : τ * (δ * ζ) ^ b < q) (hq : (δ * ζ) ^ b ≤ q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (R κ : ℝ), RootState d → 0 < R →
      ∀ x, ∑ z, (Real.exp (2 * q * rDist d R x z ^ b) - 1) * d.P x z ≤ κ →
      ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * d.P x z ≤ 1 + κ ∧
        ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ C * κ := by
  obtain ⟨C, hC1, hC⟩ := rowExpStart_wt_sub ha hb hb1 hτ0 hq0 hτ
  refine ⟨C, hC1, fun l _ d R κ hd hR x h => ⟨?_, ?_⟩⟩
  · obtain ⟨hP0, hP1, -, -, -, -, -⟩ := field_markov d hd
    have h1 : ∀ z, rowH δ ζ b (rDist d R x z) ^ 2 * d.P x z ≤
        d.P x z + (Real.exp (2 * q * rDist d R x z ^ b) - 1) * d.P x z := fun z => by
      have hr := (rowExpWeight_ker hd hR).r_nonneg x z
      have h2 := pow_le_pow_left₀ (rowExpWeight_rowH_pos δ ζ b (rDist d R x z)).le
        (rowExpStart_rowH_exp ha hr hq) 2
      rw [← Real.exp_natCast_mul] at h2
      have h3 : ((2 : ℕ) : ℝ) * (q * rDist d R x z ^ b) = 2 * q * rDist d R x z ^ b := by
        push_cast
        ring
      rw [h3] at h2
      have := mul_le_mul_of_nonneg_right h2 (hP0 x z)
      linarith
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [Finset.sum_add_distrib, hP1 x]
    linarith
  · have hP0 := (field_markov d hd).1
    refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
      (hC _ ((rowExpWeight_ker hd hR).r_nonneg x z)) (hP0 x z)).trans ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [mul_assoc] at h
    exact mul_le_mul_of_nonneg_left h (by linarith)

end Free

/-! ### The tests at every stage start of a frame -/

section Node

/-- `𝔟^{−s} ≤ ε` for `𝔪` large when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem rowExpStart_small (Ab ε s : ℝ) (hAb : 1 ≤ Ab) (hε : 0 < ε) (hs : 0 < s) :
    ∃ M : ℝ, 3 ≤ M ∧ ∀ 𝔪 𝔟 : ℝ, M ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 1 < 𝔟 ∧ 𝔟 ^ (-s) ≤ ε := by
  have hAb0 : 0 < Ab := by linarith
  refine ⟨max 3 ((1 / ε) ^ (Ab / s)), le_max_left _ _, fun 𝔪 𝔟 h𝔪 h𝔟 h => ?_⟩
  have h1 : 1 < 𝔟 := by
    by_contra hcon
    have := Real.rpow_le_one h𝔟.le (not_lt.1 hcon) hAb0.le
    linarith [(le_max_left _ _).trans h𝔪]
  refine ⟨h1, ?_⟩
  have h2 := ((le_max_right _ _).trans h𝔪).trans h
  have h3 := Real.rpow_le_rpow (by positivity) h2 (show 0 ≤ s / Ab by positivity)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul h𝔟.le,
    show Ab / s * (s / Ab) = 1 by field_simp, Real.rpow_one,
    show Ab * (s / Ab) = s by field_simp] at h3
  rw [Real.rpow_neg h𝔟.le]
  rw [one_div] at h3
  exact inv_le_of_inv_le₀ hε h3

/-- The stage of a node: `lastJoin k i = j` for `k_j ≤ i < k_{j+1}`. -/
theorem rowExpStart_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

/-- The ramp of §14.5 at the start of its stage is `ζ₋`. -/
theorem rowExpStart_ramp_self {ζm : ℝ} (h : ζm ≤ 1) (s : ℝ) : zetaRamp ζm s s = ζm := by
  rw [zetaRamp, sub_self, zero_div, Real.exp_zero, mul_one, min_eq_right h]

/-- The ramp of §14.5 has reached one after the time `16 log(1/ζ₋)`. -/
theorem rowExpStart_ramp_full {ζm s t : ℝ} (h : 0 < ζm) (hst : 16 * Real.log (1 / ζm) ≤ t - s) :
    zetaRamp ζm s t = 1 := by
  rw [zetaRamp, min_eq_left]
  have h1 : 1 / ζm ≤ Real.exp ((t - s) / 16) := by
    rw [← Real.exp_log (show 0 < 1 / ζm by positivity)]
    exact Real.exp_le_exp.2 (by linarith)
  rwa [div_le_iff₀ h, mul_comm] at h1

/-- The first stage start at or after `x` is at least `x` when the last join is. -/
theorem rowExpStart_firstStart {n : ℕ} (g : GridNodes n) (k : ℕ → ℕ) (N : ℕ) {x : ℝ}
    (h : x ≤ gridTime g (k N)) : x ≤ firstStart g k N x := by
  refine le_csInf ⟨_, N, ⟨le_rfl, h⟩, rfl⟩ ?_
  rintro _ ⟨j, hj, rfl⟩
  exact hj.2

/-- The relations of the ramp start with the rates (§14.7): `ζ₋^b < τ/2` and
`ζ₋^b max(δ^b, a_ac, a_p) < a_endκ_w/(6400A_b)` with `τ ≤ 1` give `ζ₋ ≤ 1/2`, `ζ₋^b ≤ τ` and the
rates `(δζ₋)^b`, `τ(δζ₋)^b` below the rate `a_endκ_w/(1600A_b)` of (15.5) [co:weighted]. -/
theorem rowExpStart_rates {t6 : Tier6} (h6 : t6.OK) {Ab : ℝ} (hAb : 1 ≤ Ab) (hτ : t6.τ ≤ 1)
    (h1 : t6.ζm ^ t6.bS < t6.τ / 2)
    (h2 : t6.ζm ^ t6.bS * max (t6.δR ^ t6.bS) (max t6.aac t6.ap) <
      t6.aEnd * kwExp / (6400 * Ab)) :
    t6.ζm ≤ 1 / 2 ∧ t6.ζm ^ t6.bS ≤ t6.τ ∧
      t6.τ * (t6.δR * t6.ζm) ^ t6.bS < t6.aEnd * kwExp / (1600 * Ab) ∧
      (t6.δR * t6.ζm) ^ t6.bS ≤ t6.aEnd * kwExp / (1600 * Ab) := by
  obtain ⟨haS, haE, hb0, hb1, -, hτ0, hδ, hζ0, hζ1, -⟩ := h6
  have hζb : t6.ζm ≤ t6.ζm ^ t6.bS := by
    have := Real.rpow_le_rpow_of_exponent_ge hζ0 hζ1 hb1.le
    rwa [Real.rpow_one] at this
  have hzb0 : 0 ≤ t6.ζm ^ t6.bS := Real.rpow_nonneg hζ0.le _
  have hq : t6.aEnd * kwExp / (6400 * Ab) ≤ t6.aEnd * kwExp / (1600 * Ab) := by
    have hk : 0 < kwExp := by norm_num [kwExp]
    have := mul_pos (haS.trans haE) hk
    gcongr
    norm_num
  have h3 : (t6.δR * t6.ζm) ^ t6.bS < t6.aEnd * kwExp / (1600 * Ab) := by
    rw [Real.mul_rpow hδ.le hζ0.le, mul_comm]
    exact ((mul_le_mul_of_nonneg_left (le_max_left _ _) hzb0).trans_lt h2).trans_le hq
  refine ⟨by linarith, by linarith, ?_, h3.le⟩
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) hτ).trans_lt h3

/-- The tests at every stage start (§14.5 and §14.7 of Proposition 8 [wa:prop]) over a frame: on
the stopped bundle at the state before the join `r ≤ N` and under the join outputs (15.3)–(15.5),
the state after the join has `Z_h ≤ 36` and the tests (14.11) [wa:high] and (14.12) [wa:decline] at
the ramp start `ζ₋` with ratio `1/4`, for `𝔪` large. At `r = 0` the rows come from the
Combes–Thomas bound; at `r ≥ 1` from the bundle, whose ramp value is one. -/
theorem rowExpStart_node (U : UnitFrame) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hBase : U.BaseOK)
    (hRoot : U.RootOK c₀ C₀) (hDelta : U.DeltaOK) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6)
    (t8 : Tier8) (Ab B₀ DS : ℝ) (hAb : 1 ≤ Ab) (hDS : 0 ≤ DS) (h6 : t6.OK) (h8C : 0 < t8.C)
    (h8ϑ : 0 < t8.ϑ) (hζ : t6.ζm ≤ 1 / 2) (hζτ : t6.ζm ^ t6.bS ≤ t6.τ)
    (hq1 : t6.τ * (t6.δR * t6.ζm) ^ t6.bS < t6.aEnd * kwExp / (1600 * Ab))
    (hq2 : (t6.δR * t6.ζm) ^ t6.bS ≤ t6.aEnd * kwExp / (1600 * Ab)) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) (L₀ Ag : ℝ),
    t6.L₀s ≤ L₀ → U.frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    ∀ (Fam : Set (Site l → ℝ)) (Mo : ℕ) (ρ Cc : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ),
    CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc ℰ →
    let s₀ := dExp * Real.log 𝔟
    let Λ := Real.log 𝔪
    ∀ (A B : ℝ → ℝ) (θc CB : ℝ), CapHyp A B (𝔪 / m.im) 𝔟 s₀ Λ θc CB 2 →
    let c : Ctx :=
      ⟨𝔪, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
    let D : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i
    let Pre : GridSpace (Site l) n Ωs → ℕ → RespData l :=
      fun ω j => stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j
    let t : ℕ → ℝ := fun i => gridTime g i
    let fz : ℕ → ℕ := fun i => k (lastJoin k i)
    ∀ (d₀ : RespData l) (cr : ℝ) (ω : GridSpace (Site l) n Ωs) (r : ℕ), r ≤ N →
    JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀ (Pre ω r) (D ω (k r)) (ℰ r ω) (t (k r)) →
    ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) Fam Mo d₀ cr m (D ω (fz (k r - 1)))
      (t (fz (k r - 1))) (Pre ω r) (t (k r)) →
    RowLine (D ω (k r)) 𝔪 l DS (capLen 𝔟 s₀ (t (k r))) t6.δR (zetaRamp t6.ζm (t (k r)) (t (k r)))
        t6.bS t6.τ c.j30 (t (k r)) (1 / 4) ∧
      rowExpHigh_Z (D ω (k r)) (fun x z => rowH t6.δR t6.ζm t6.bS
        (rDist (D ω (k r)) (capLen 𝔟 s₀ (t (k r))) x z)) ≤ 36 := by
  obtain ⟨haS, haE, hb0, hb1, -, hτ0, hδ, hζ0, hζ1, -, -, -, -, hL₀ζ, -⟩ := h6
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = t6.aEnd * kwExp / (1600 * Ab) := ⟨_, rfl⟩
  have hAb0 : 0 < Ab := by linarith
  have hq0 : 0 < q := by
    have hk : 0 < kwExp := by norm_num [kwExp]
    have := mul_pos (haS.trans haE) hk
    rw [hq]
    positivity
  have ha : 0 ≤ t6.δR * t6.ζm := by positivity
  rw [← hq] at hq1 hq2
  obtain ⟨C, hC1, hjoin⟩ := rowExpStart_join ha hb0 hq1 hq2
  obtain ⟨C', hC'1, hrows⟩ := rowExpStart_freeRows ha hb0 hb1.le hτ0.le hq0 hq1 hq2
  have hC0 : 0 < C := by linarith
  have hC'0 : 0 < C' := by linarith
  have hbj : 0 < bjExp := by norm_num [bjExp]
  have hbja : 0 < bjExp - aExp := by norm_num [bjExp, aExp]
  have hbc : 0 < bcExp - 50 * kwExp := by norm_num [bcExp, kwExp]
  obtain ⟨𝔪₁, h1⟩ := hBase Ab
  obtain ⟨𝔪₂, h2⟩ := hRoot Ab
  obtain ⟨𝔪₃, h3⟩ := hDelta t8 h8ϑ h8C (1 / 4) (by norm_num) Ab
  obtain ⟨𝔪₄, h4⟩ := rowExpStart_free c₀ C₀ Ab B₀ (2 * q) t6.bS (1 / (16 * C')) hc₀ hAb
    (by linarith) hb0 hb1.le (by positivity)
  obtain ⟨𝔪₅, h53, h5⟩ := rowExpStart_small Ab (1 / (4 * C)) bjExp hAb (by positivity) hbj
  obtain ⟨𝔪₆, -, h6'⟩ := rowExpStart_small Ab (1 / (8 * C)) (bjExp - aExp) hAb (by positivity) hbja
  obtain ⟨𝔪₇, -, h7⟩ := rowExpStart_small Ab (1 / 5) (bcExp - 50 * kwExp) hAb (by norm_num) hbc
  refine ⟨max (max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄)) (max 𝔪₅ (max 𝔪₆ 𝔪₇)), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ g N k L₀ Ag hL₀ hU Fam Mo ρ Cc ℰ hcorr s₀ Λ A B θc CB hcap c D Pre t
    fz d₀ cr ω r hr hJ hprov
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, g5, g6, g7⟩ := h𝔪
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, -, hlB, -, -, hdiv⟩ := h1 B₀ L₀ Ag 𝔪 𝔟 l E m n g N k g1 hU
  obtain ⟨hcY, hYC, -⟩ := h2 B₀ L₀ Ag 𝔪 𝔟 l E m n g N k g2 hU
  obtain ⟨-, hΔ⟩ := h3 B₀ L₀ Ag 𝔪 𝔟 l E m n g N k g3 hU
  obtain ⟨h𝔟1, hξ⟩ := h5 𝔪 𝔟 g5 h𝔟0 h𝔪𝔟
  obtain ⟨-, hξa⟩ := h6' 𝔪 𝔟 g6 h𝔟0 h𝔪𝔟
  obtain ⟨-, htS⟩ := h7 𝔪 𝔟 g7 h𝔟0 h𝔪𝔟
  obtain ⟨hk, -, hk0, hkN, hstage⟩ := hdiv
  have h𝔪3 : 3 ≤ 𝔪 := h53.trans g5
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hcY
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hcorr.1.1
  have hΛ : 0 < Λ := Real.log_pos (by linarith)
  have hkr : k r < k (r + 1) := hk (Nat.lt_succ_self r)
  -- the root before and after the join
  obtain ⟨hOrd, -, -, -, -, -, hRow, -⟩ := hprov
  have hν : ∀ x, ‖(Pre ω r).ν x - m / (m.im : ℂ)‖ ≤ 1 / 4 := fun x => (hOrd.1 x).trans hΔ
  have hy : ∀ x, |(Pre ω r).y x - 1| ≤ 1 / 4 := rowNode_y hY hν
  have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome := by
    by_contra hcon
    rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hcon
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have h8 := hy x
    have h9 : (Pre ω r).y x = 0 := by
      change (((stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).getD 0 x) / (m.im : ℂ)).im = 0
      rw [hcon]
      simp
    rw [h9] at h8
    norm_num at h8
  have hpost := rowNode_post E 𝔪 𝔟 ρ m g ℰ k ω r hroot hJ.1
  have hD : D ω (k r) = stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r) :=
    (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl hkr).symm
  have hRS : RootState (Pre ω r) := rowBarrier_preRS hs hk h𝔪0 hY h𝔟1 r hroot
  have hRS' : RootState (D ω (k r)) := by
    rw [hD]
    exact rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY h𝔟1 r (k r) le_rfl hkr.le
      (by rw [hpost]; rfl)
  have hm' : (D ω (k r)).m = (Pre ω r).m := by
    rw [hD]
    exact Eq.trans (b := 1 / (1 / 𝔪 * m.im)) rfl rfl
  have hβ' : (D ω (k r)).β = (Pre ω r).β := by
    rw [hD]
    exact Eq.trans (b := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))) rfl rfl
  have hν' : ∀ x, (D ω (k r)).ν x = (jumpState (Pre ω r) (ℰ r ω) (tStar 𝔟)).ν x := fun x => by
    rw [hD]
    change ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).getD 0 x) / (m.im : ℂ) = _
    rw [hpost]
    change (m.im : ℂ) * _ / (m.im : ℂ) = _
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hY.ne' : (m.im : ℂ) ≠ 0)]
  have hyd : ∀ x, |(D ω (k r)).y x - (Pre ω r).y x| ≤ (Pre ω r).y x * (1 / 5) := fun x => by
    have h8 := rowNode_jump_nu (Pre ω r) (ℰ r ω) hJ.1 x
    rw [← hν'] at h8
    have h9 := Complex.abs_im_le_norm ((D ω (k r)).ν x - (Pre ω r).ν x)
    rw [Complex.sub_im] at h9
    have h10 : 0 ≤ (Pre ω r).y x := by linarith [(abs_le.1 (hy x)).1]
    rw [abs_of_nonneg h10] at h8
    exact h9.trans (h8.trans (mul_le_mul_of_nonneg_left htS h10))
  have hy32 : ∀ x, (D ω (k r)).y x ≤ 3 / 2 := fun x => by
    linarith [(abs_le.1 (hy x)).2, (abs_le.1 (hyd x)).2]
  have hcc : ∀ x, (Pre ω r).mass x ≤ 2 * (D ω (k r)).mass x := fun x => by
    have hh : (D ω (k r)).h = (Pre ω r).h := by rw [RespData.h, RespData.h, hm', hβ']
    have hh0 : 0 < (Pre ω r).h := div_pos hRS.1 hRS.2.1
    rw [RespData.mass, RespData.mass, hh]
    have h8 : 0 ≤ (Pre ω r).y x := by linarith [(abs_le.1 (hy x)).1]
    have h9 : 4 / 5 * (Pre ω r).y x ≤ (D ω (k r)).y x := by linarith [(abs_le.1 (hyd x)).1]
    have h10 := pow_le_pow_left₀ (by positivity) h9 2
    have h11 : (Pre ω r).y x ^ 2 ≤ 2 * (D ω (k r)).y x ^ 2 := by
      have := sq_nonneg ((Pre ω r).y x)
      nlinarith
    nlinarith
  -- the join
  have hR : 0 < capLen 𝔟 s₀ (t (k r)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨⟨t₁, t₂, ht, ht₁, -, hY2⟩, hY4, -⟩ := (hJ.2.2.2 q hq0.le hq.le).2
  have hj30 : 30 * Λ ≤ c.j30 := rowExpStart_firstStart g k N (by rw [hkN]; linarith)
  have hcap3 : c.j30 ≤ t (k r) → C * (𝔟 ^ (-bjExp) * A (t (k r))) ≤ 1 / 4 := fun hj => by
    have h8 := (hcap.2.2 (t (k r)) (hj30.trans hj)).2
    have h9 : 𝔟 ^ (-bjExp) * A (t (k r)) ≤ 2 * 𝔟 ^ (-(bjExp - aExp)) := by
      refine (mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg h𝔟0.le _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add h𝔟0]
      congr 2
      ring
    calc C * (𝔟 ^ (-bjExp) * A (t (k r))) ≤ C * (2 * (1 / (8 * C))) :=
          mul_le_mul_of_nonneg_left (h9.trans (by linarith)) hC0.le
      _ = 1 / 4 := by field_simp; norm_num
  have hcap2 : C * 𝔟 ^ (-bjExp) ≤ 1 / 4 := by
    calc C * 𝔟 ^ (-bjExp) ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hξ hC0.le
      _ = 1 / 4 := by field_simp
  rw [rowExpStart_ramp_self hζ1]
  suffices hold : (∀ x, ∑ z, rowH t6.δR t6.ζm t6.bS
        (rDist (Pre ω r) (capLen 𝔟 s₀ (t (k r))) x z) ^ 2 * (Pre ω r).P x z ≤ 9) ∧
      (∀ x, ∑ z, rowWt t6.δR t6.ζm t6.bS t6.τ
        (rDist (Pre ω r) (capLen 𝔟 s₀ (t (k r))) x z) ^ 2 * (Pre ω r).P x z ≤ 1 / 16) ∧
      (c.j30 ≤ t (k r) → ∀ x, ∑ z, (Pre ω r).mass z * rowWt t6.δR t6.ζm t6.bS t6.τ
        (rDist (Pre ω r) (capLen 𝔟 s₀ (t (k r))) x z) ^ 4 * (Pre ω r).D x z ^ 2 ≤
          rowB4 𝔪 c.j30 (t (k r)) / 512) from
    hjoin l (Pre ω r) (D ω (k r)) 𝔪 DS (capLen 𝔟 s₀ (t (k r))) c.j30 (t (k r)) (𝔟 ^ (-bjExp))
      (A (t (k r))) hRS hRS' hm' hβ' hR h𝔪3 hDS hy32 hcc
      (fun x => (hY2 x).trans (by linarith)) hY4 hcap2 hcap3 hold.1 hold.2.1 hold.2.2
  rcases r with _ | r
  · -- before the first correction
    obtain ⟨ν, hνs⟩ := Option.isSome_iff_exists.1 hroot
    have hνs' : rootPath E (1 / 𝔪) ρ m g ω (k 0) = some ν := hνs
    have hpr := typicalImproveSteps_rootPath_root E (1 / 𝔪) ρ m g ω (k 0) hνs'
    have ht0 : t (k 0) = s₀ := hk0
    have hP0 : Pre ω 0 = clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, s₀) ν := by
      change stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0 = _
      rw [stagePreE_zero, hνs', hk0]
      rfl
    rw [hk0] at hpr
    have hfree := h4 𝔪 𝔟 g4 h𝔟0 h𝔟2 h𝔪𝔟 l hlB E m.im hcY hYC (gridX g (1 / 𝔪) (k 0) ω) ν hpr
    rw [← hP0] at hfree
    have h8 := hfree fun x => ⟨by linarith [(abs_le.1 (hy x)).1], by linarith [(abs_le.1 (hy x)).2]⟩
    rw [ht0] at hR ⊢
    have h9 := fun x => hrows l (Pre ω 0) (capLen 𝔟 s₀ s₀) (1 / (16 * C')) hRS hR x (h8 x)
    refine ⟨fun x => (h9 x).1.trans ?_, fun x => (h9 x).2.trans_eq (by field_simp), fun hj => ?_⟩
    · have : 1 / (16 * C') ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    · exfalso
      have h10 : Real.log 𝔟 ≤ Real.log 2 + Λ := by
        rw [← Real.log_mul two_ne_zero h𝔪0.ne']
        exact Real.log_le_log h𝔟0 h𝔟2
      have h11 : Real.log 2 ≤ Λ := Real.log_le_log two_pos (by linarith)
      have h12 : s₀ ≤ dExp * (2 * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num [dExp])
      have h13 : dExp * (2 * Λ) ≤ 1 * (2 * Λ) :=
        mul_le_mul_of_nonneg_right (by norm_num [dExp]) (by linarith)
      linarith [hj30.trans hj]
  · -- at a later stage start the ramp of the bundle is complete
    have hlt : k r < k (r + 1) := hk (Nat.lt_succ_self r)
    have hfz : lastJoin k (k (r + 1) - 1) = r :=
      rowExpStart_lastJoin hk (by omega) (by omega)
    have hz : zetaRamp t6.ζm (t (fz (k (r + 1) - 1))) (t (k (r + 1))) = 1 := by
      refine rowExpStart_ramp_full hζ0 ?_
      change _ ≤ gridTime g (k (r + 1)) - gridTime g (k (lastJoin k (k (r + 1) - 1)))
      rw [hfz]
      linarith [(hstage r (by omega)).1]
    rw [hz] at hRow
    exact rowExpStart_ramp hRS h𝔪0.le hR hδ.le hζ0.le hζ hb0 hζτ hRow

end Node

end Anderson2D.Stage
