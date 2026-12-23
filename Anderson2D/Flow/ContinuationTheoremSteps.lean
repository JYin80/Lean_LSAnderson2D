module

public import Anderson2D.Flow.RunHyp
public import Anderson2D.Flow.HighImprove

/-!
# The continuation theorem at run level: row arithmetic and union bound

Monotonicity of the tests of §9.1.3 in their constants, the comparison of the bounds (7.17) at
two constant amplitudes, the field envelope (9.4) against `V = l²`, the truncation of the future
draws, and the union bound of the failure events of the continuation theorem of §9.1.2.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Flow

open Anderson2D.Spatial

/-- `‖x‖_{p,c} ≥ 0` for nonnegative masses. -/
theorem continuationTheoremSteps_wNorm_nonneg {l : ℕ} [NeZero l] (p : ℝ) {c : Site l → ℝ}
    (hc : ∀ a, 0 ≤ c a) (x : Site l → ℂ) : 0 ≤ wNorm p c x := by
  unfold wNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The global bound is monotone in its constant for nonnegative masses. -/
theorem continuationTheoremSteps_globalNorm_mono {l : ℕ} [NeZero l] {d : RespData l} {C C' : ℝ}
    (h : GlobalNorm d C) (hCC : C ≤ C') (hc : ∀ a, 0 ≤ d.mass a) : GlobalNorm d C' :=
  fun S hS x => (h S hS x).trans
    (mul_le_mul_of_nonneg_right hCC (continuationTheoremSteps_wNorm_nonneg _ hc x))

/-- (9.3) on the cells is monotone in its constant for nonnegative masses. -/
theorem continuationTheoremSteps_cellWeighted_mono {l : ℕ} [NeZero l] {d : RespData l} {k : ℕ}
    {C C' : ℝ} {G : Spatial.CellGrid l} (h : CellWeighted d k C G) (hCC : C ≤ C')
    (hc : ∀ a, 0 ≤ d.mass a) : CellWeighted d k C' G :=
  fun S hS I x => (h S hS I x).trans
    (mul_le_mul_of_nonneg_right hCC (continuationTheoremSteps_wNorm_nonneg _ hc _))

/-- `‖M‖_{2→2} ≤ t` is monotone in `t ≥ 0`. -/
theorem continuationTheoremSteps_opNorm_mono {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ}
    {t t' : ℝ} (h : OpNormLe M t) (ht : 0 ≤ t) (htt : t ≤ t') : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- (6.1) is monotone in its tolerance for `v ≤ u`. -/
theorem continuationTheoremSteps_massPair_mono {l : ℕ} [NeZero l] {dv du : RespData l}
    {v u η η' : ℝ} (h : MassPair dv du v u η) (hη : η ≤ η') (hvu : v ≤ u) :
    MassPair dv du v u η' := fun a =>
  (h a).trans (mul_le_mul_of_nonneg_right hη (by linarith))

/-- The mass cap is monotone in its constant. -/
theorem continuationTheoremSteps_massCap_mono {l : ℕ} [NeZero l] {d : RespData l} {K K' : ℝ}
    (h : MassCap d K) (hK : K ≤ K') : MassCap d K' := fun a R hR =>
  (h a R hR).trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))

/-- The local tests (7.17) carry over to a schedule with the same orders and weights whose
bound `θ'L(s)Λ_s` dominates `θL(s)Λ_s`. -/
theorem continuationTheoremSteps_localTests_of {l : ℕ} [NeZero l] {sc sc' : Schedule}
    {d : RespData l} {s C₀ θ θ' : ℝ} (hord : sc'.orders = sc.orders)
    (hdw : ∀ m, sc'.dw m s = sc.dw m s)
    (hb : ∀ x, θ * sc.Lfun s * sc.Lam d.mass s x ≤ θ' * sc'.Lfun s * sc'.Lam d.mass s x)
    (hT : LocalTests sc d s C₀ θ) : LocalTests sc' d s C₀ θ' := by
  intro B hB hdiam x hx S hS
  obtain ⟨h1, h2⟩ := hT B hB hdiam x hx S hS
  refine ⟨h1.trans (hb x), fun m hm => ?_⟩
  rw [hdw m]
  exact (h2 m (hord ▸ hm)).trans (hb x)

/-- (7.1)–(7.2) carry over to a schedule with the same orders and weights, a larger global
amplitude and a dominating bound `L(s)Λ_s`, for nonnegative masses. -/
theorem continuationTheoremSteps_matrixBounds_of {l : ℕ} [NeZero l] {sc sc' : Schedule}
    {d : RespData l} {s : ℝ} {G : Spatial.CellGrid l} (hord : sc'.orders = sc.orders)
    (hdw : ∀ m, sc'.dw m s = sc.dw m s) (hA : sc.A s ^ 2 ≤ sc'.A s ^ 2)
    (hb : ∀ x, sc.Lfun s * sc.Lam d.mass s x ≤ sc'.Lfun s * sc'.Lam d.mass s x)
    (hc : ∀ a, 0 ≤ d.mass a) (hM : MatrixBounds sc d s G) : MatrixBounds sc' d s G := by
  obtain ⟨h1, h2⟩ := hM
  refine ⟨fun m hm => ?_, fun S hS => ⟨fun x => ?_, fun I x m hm => ?_⟩⟩
  · rw [hdw m]
    exact h1 m (hord ▸ hm)
  · exact ((h2 S hS).1 x).trans
      (mul_le_mul_of_nonneg_right hA (continuationTheoremSteps_wNorm_nonneg _ hc x))
  · rw [hdw m]
    exact ((h2 S hS).2 I x m (hord ▸ hm)).trans (hb _)

/-- `A^{2+d}(a + A^{−d}b) = A^{2+d}a + A²b` for `A > 0`. -/
theorem continuationTheoremSteps_split (A a b : ℝ) (hA : 0 < A) :
    A ^ (2 + dExp) * (a + A ^ (-dExp) * b) = A ^ (2 + dExp) * a + A ^ 2 * b := by
  have h : A ^ (2 + dExp) * A ^ (-dExp) = A ^ 2 := by
    rw [← Real.rpow_add hA, show 2 + dExp + -dExp = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [mul_add, ← mul_assoc, h]

/-- The bound `λA^{2+d}(a + A^{−d}b)` of (7.17) increases with the amplitude `A ≥ 1`. -/
theorem continuationTheoremSteps_bound_mono {lam A A' a b : ℝ} (hl : 0 ≤ lam) (hA : 1 ≤ A)
    (hAA : A ≤ A') (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lam * A ^ (2 + dExp) * (a + A ^ (-dExp) * b) ≤
      lam * A' ^ (2 + dExp) * (a + A' ^ (-dExp) * b) := by
  have hA0 : 0 < A := by linarith
  rw [mul_assoc, mul_assoc, continuationTheoremSteps_split A a b hA0,
    continuationTheoremSteps_split A' a b (by linarith)]
  have hd : (0 : ℝ) ≤ 2 + dExp := by norm_num [dExp]
  have h1 : A ^ (2 + dExp) ≤ A' ^ (2 + dExp) := Real.rpow_le_rpow hA0.le hAA hd
  have h2 : A ^ 2 ≤ A' ^ 2 := pow_le_pow_left₀ hA0.le hAA 2
  refine mul_le_mul_of_nonneg_left ?_ hl
  exact add_le_add (mul_le_mul_of_nonneg_right h1 ha) (mul_le_mul_of_nonneg_right h2 hb)

/-- Half the bound at the amplitude `11A/10` is at most the bound at `A`. -/
theorem continuationTheoremSteps_bound_half {lam A a b : ℝ} (hl : 0 ≤ lam) (hA : 0 < A)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / 2 * (lam * (11 / 10 * A) ^ (2 + dExp) * (a + (11 / 10 * A) ^ (-dExp) * b)) ≤
      lam * A ^ (2 + dExp) * (a + A ^ (-dExp) * b) := by
  rw [mul_assoc, mul_assoc, continuationTheoremSteps_split A a b hA,
    continuationTheoremSteps_split _ a b (by positivity),
    Real.mul_rpow (by norm_num) hA.le]
  have hc : (11 / 10 : ℝ) ^ (2 + dExp) ≤ 2 := by
    have h1 : (11 / 10 : ℝ) ^ (2 + dExp) ≤ (11 / 10 : ℝ) ^ ((3 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [dExp])
    rw [Real.rpow_natCast] at h1
    linarith
  have hA1 : 0 ≤ A ^ (2 + dExp) := Real.rpow_nonneg hA.le _
  have e : (11 / 10 * A) ^ 2 = 121 / 100 * A ^ 2 := by ring
  rw [e]
  have h3 : (11 / 10 : ℝ) ^ (2 + dExp) * A ^ (2 + dExp) * a ≤ 2 * (A ^ (2 + dExp) * a) := by
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg hA1 ha)
    linarith
  have h4 : 0 ≤ A ^ 2 * b := mul_nonneg (sq_nonneg _) hb
  nlinarith

/-- `δ^{4k}J ≤ X` gives `J ≤ Xδ^{−4k}` (real exponent) for `δ > 0`. -/
theorem continuationTheoremSteps_pow_inv {δ X J : ℝ} (hδ : 0 < δ) (k : ℕ)
    (h : δ ^ (4 * k) * J ≤ X) :
    J ≤ X * δ ^ (-(4 * k : ℝ)) := by
  have hp : 0 < δ ^ (4 * k) := pow_pos hδ _
  have e : δ ^ (-(4 * k : ℝ)) = (δ ^ (4 * k))⁻¹ := by
    rw [Real.rpow_neg hδ.le, ← Real.rpow_natCast]
    push_cast
    rfl
  rw [e, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  exact h

/-- Thirteen pieces of `V^{−D₀−2}` sum to at most `V^{−D₀}` for `V ≥ 4`. -/
theorem continuationTheoremSteps_budget (V D0 : ℝ) (hV : 4 ≤ V) :
    13 * V ^ (-(D0 + 2)) ≤ V ^ (-D0) := by
  have hV0 : 0 < V := by linarith
  have h : V ^ (-(D0 + 2)) = V ^ (-D0) / V ^ 2 := by
    rw [neg_add, Real.rpow_add hV0, Real.rpow_neg hV0.le 2, Real.rpow_two, div_eq_mul_inv]
  have h16 : 16 ≤ V ^ 2 := by nlinarith
  have hp : 0 < V ^ (-D0) := Real.rpow_pos_of_pos hV0 _
  rw [h, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- `L(s)Λ_s(x) ≥ 0` for `λ_op ≥ 0`, `A(s) ≥ 0` and nonnegative masses. -/
theorem continuationTheoremSteps_LL_nonneg {l : ℕ} [NeZero l] (sc : Schedule) (hl : 0 ≤ sc.lamOp)
    (s : ℝ) (hA : 0 ≤ sc.A s) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (x : Site l → ℂ) :
    0 ≤ sc.Lfun s * sc.Lam c s x := by
  unfold Schedule.Lfun Schedule.Lam
  exact mul_nonneg (mul_nonneg hl (Real.rpow_nonneg hA _))
    (add_nonneg (continuationTheoremSteps_wNorm_nonneg _ hc x)
      (mul_nonneg (Real.rpow_nonneg hA _) (continuationTheoremSteps_wNorm_nonneg _ hc x)))

/-- Half the bound of (7.17) is at most the bound. -/
theorem continuationTheoremSteps_LL_raise {l : ℕ} [NeZero l] (sc : Schedule) (hl : 0 ≤ sc.lamOp)
    (s : ℝ) (hA : 0 ≤ sc.A s) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (x : Site l → ℂ) :
    1 / 2 * sc.Lfun s * sc.Lam c s x ≤ 1 * sc.Lfun s * sc.Lam c s x := by
  have h := continuationTheoremSteps_LL_nonneg sc hl s hA hc x
  rw [mul_assoc, mul_assoc]
  linarith

/-- The bound `L(s)Λ_s(x)` of (7.17) increases with the amplitude `A(s) ≥ 1` at equal `λ_op`. -/
theorem continuationTheoremSteps_LL_mono {l : ℕ} [NeZero l] (sc sc' : Schedule)
    (hl : sc'.lamOp = sc.lamOp) (hl0 : 0 ≤ sc.lamOp) (s : ℝ) (hA : 1 ≤ sc.A s)
    (hAA : sc.A s ≤ sc'.A s) {c : Site l → ℝ}
    (hc : ∀ a, 0 ≤ c a) (x : Site l → ℂ) :
    sc.Lfun s * sc.Lam c s x ≤ sc'.Lfun s * sc'.Lam c s x := by
  unfold Schedule.Lfun Schedule.Lam
  rw [hl]
  exact continuationTheoremSteps_bound_mono hl0 hA hAA
    (continuationTheoremSteps_wNorm_nonneg _ hc x)
    (continuationTheoremSteps_wNorm_nonneg _ hc x)

/-- Half the bound of (7.17) at the amplitude `11A/10` is at most the bound at `A`. -/
theorem continuationTheoremSteps_LL_half {l : ℕ} [NeZero l] (sc sc' : Schedule) (A : ℝ)
    (hA : 0 < A) (s : ℝ) (hsA : sc.A s = A) (hsA' : sc'.A s = 11 / 10 * A)
    (hl : sc'.lamOp = sc.lamOp)
    (hl0 : 0 ≤ sc.lamOp) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (x : Site l → ℂ) :
    1 / 2 * sc'.Lfun s * sc'.Lam c s x ≤ 1 * sc.Lfun s * sc.Lam c s x := by
  have h := continuationTheoremSteps_bound_half hl0 hA
    (continuationTheoremSteps_wNorm_nonneg bStar hc x)
    (continuationTheoremSteps_wNorm_nonneg (4 / 3) hc x)
  unfold Schedule.Lfun Schedule.Lam
  rw [hsA, hsA', hl, one_mul, mul_assoc (1 / 2 : ℝ)]
  exact h

/-- Thirteen conditional failure bounds at `D + 2` give the bound at `D` of an event
they cover on `A`, for `V = l² ≥ 4`. -/
theorem continuationTheoremSteps_union13 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : ℕ}
    {A B S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 : Set Ω} {D : ℝ}
    (hV : 4 ≤ (l : ℝ) ^ 2) (h1 : CondFail l μ A S1 (D + 2)) (h2 : CondFail l μ A S2 (D + 2))
    (h3 : CondFail l μ A S3 (D + 2)) (h4 : CondFail l μ A S4 (D + 2))
    (h5 : CondFail l μ A S5 (D + 2)) (h6 : CondFail l μ A S6 (D + 2))
    (h7 : CondFail l μ A S7 (D + 2)) (h8 : CondFail l μ A S8 (D + 2))
    (h9 : CondFail l μ A S9 (D + 2)) (h10 : CondFail l μ A S10 (D + 2))
    (h11 : CondFail l μ A S11 (D + 2)) (h12 : CondFail l μ A S12 (D + 2))
    (h13 : CondFail l μ A S13 (D + 2))
    (hB : ∀ ω ∈ A, ω ∈ B → ω ∈ S1 ∨ ω ∈ S2 ∨ ω ∈ S3 ∨ ω ∈ S4 ∨ ω ∈ S5 ∨ ω ∈ S6 ∨ ω ∈ S7 ∨
      ω ∈ S8 ∨ ω ∈ S9 ∨ ω ∈ S10 ∨ ω ∈ S11 ∨ ω ∈ S12 ∨ ω ∈ S13) :
    CondFail l μ A B D := by
  unfold CondFail at *
  have hsub : A ∩ B ⊆ A ∩ S1 ∪ (A ∩ S2 ∪ (A ∩ S3 ∪ (A ∩ S4 ∪ (A ∩ S5 ∪ (A ∩ S6 ∪ (A ∩ S7 ∪
      (A ∩ S8 ∪ (A ∩ S9 ∪ (A ∩ S10 ∪ (A ∩ S11 ∪ (A ∩ S12 ∪ A ∩ S13))))))))))) := by
    rintro ω ⟨hA, hB'⟩
    rcases hB ω hA hB' with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [hA, h]
  have hsum : μ (A ∩ S1 ∪ (A ∩ S2 ∪ (A ∩ S3 ∪ (A ∩ S4 ∪ (A ∩ S5 ∪ (A ∩ S6 ∪ (A ∩ S7 ∪
      (A ∩ S8 ∪ (A ∩ S9 ∪ (A ∩ S10 ∪ (A ∩ S11 ∪ (A ∩ S12 ∪ A ∩ S13)))))))))))) ≤
      μ (A ∩ S1) + (μ (A ∩ S2) + (μ (A ∩ S3) + (μ (A ∩ S4) + (μ (A ∩ S5) + (μ (A ∩ S6) +
        (μ (A ∩ S7) + (μ (A ∩ S8) + (μ (A ∩ S9) + (μ (A ∩ S10) + (μ (A ∩ S11) +
          (μ (A ∩ S12) + μ (A ∩ S13)))))))))))) := by
    repeat (first | exact le_rfl | refine (measure_union_le _ _).trans (add_le_add le_rfl ?_))
  have hV0 : (0 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (-(D + 2)) := Real.rpow_nonneg (by positivity) _
  calc μ (A ∩ B) ≤ _ := measure_mono hsub
    _ ≤ _ := hsum
    _ ≤ _ := add_le_add h1 (add_le_add h2 (add_le_add h3 (add_le_add h4 (add_le_add h5
        (add_le_add h6 (add_le_add h7 (add_le_add h8 (add_le_add h9 (add_le_add h10
          (add_le_add h11 (add_le_add h12 h13)))))))))))
    _ = ENNReal.ofReal (13 * ((l : ℝ) ^ 2) ^ (-(D + 2))) * μ A := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * μ A :=
        by gcongr; exact continuationTheoremSteps_budget _ D hV

/-- For `c_vol ≤ min(1/32, 1/(1024C_s²), e^{−8C})` and `i ≤ p/(4Cε_i + 4)`, the envelope
(9.4) at `t ∈ [0, p]` is at most `V`, when `p = 1 + log V ≤ c_vol/γ` and `1/γ ≤ V`. -/
theorem continuationTheoremSteps_env_le {C εi Cs cvol γ i t V : ℝ} (hC : 0 < C) (hεi : 0 ≤ εi)
    (hCs : 0 < Cs) (hcv32 : cvol ≤ 1 / 32) (hcvF : cvol ≤ 1 / (1024 * Cs ^ 2))
    (hcvC : cvol ≤ Real.exp (-(8 * C))) (hV : 1 ≤ V) (hγ : 0 < γ)
    (hpγ : 1 + Real.log V ≤ cvol / γ) (hγV : 1 / γ ≤ V)
    (hi : i ≤ 1 / (4 * C * εi + 4) * (1 + Real.log V)) (ht0 : 0 ≤ t)
    (htp : t ≤ 1 + Real.log V) :
    fieldEnv C εi i Cs (1 + Real.log V) (1 / γ) t ≤ V := by
  set p : ℝ := 1 + Real.log V with hp
  have hV0 : 0 < V := by linarith
  have hlog : 0 ≤ Real.log V := Real.log_nonneg hV
  have hp1 : 1 ≤ p := by rw [hp]; linarith
  have hpγ' : p * γ ≤ cvol := by rwa [le_div_iff₀ hγ] at hpγ
  have hγV' : 1 ≤ V * γ := by rwa [div_le_iff₀ hγ] at hγV
  have hγc : γ ≤ cvol := by nlinarith
  have hVc : 1 ≤ V * cvol := by nlinarith
  have hlogC : 8 * C ≤ Real.log V := by
    have h1 : Real.exp (-(Real.log V)) ≤ Real.exp (-(8 * C)) := by
      rw [Real.exp_neg, Real.exp_log hV0]
      refine le_trans ?_ hcvC
      rw [inv_le_iff_one_le_mul₀ hV0, mul_comm]
      exact hVc
    have := Real.exp_le_exp.1 h1
    linarith
  have hlog1 : 1 ≤ Real.log V := by
    rw [Real.le_log_iff_exp_le hV0]
    have h32 : 32 ≤ V := by nlinarith
    have := Real.exp_one_lt_d9
    linarith
  have hA : C * (1 + εi * i) ≤ C + p / 4 := by
    have hden : 0 < 4 * C * εi + 4 := by positivity
    have h1 : C * εi * i ≤ C * εi * (1 / (4 * C * εi + 4) * p) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    have h3 : C * εi / (4 * C * εi + 4) ≤ 1 / 4 := by
      rw [div_le_iff₀ hden]
      nlinarith
    have h2 : C * εi * (1 / (4 * C * εi + 4) * p) ≤ p / 4 := by
      rw [show C * εi * (1 / (4 * C * εi + 4) * p) = C * εi / (4 * C * εi + 4) * p by ring]
      nlinarith
    nlinarith
  have hs : Real.sqrt cvol * (32 * Cs) ≤ 1 := by
    have h1 : Real.sqrt cvol ≤ Real.sqrt (1 / (1024 * Cs ^ 2)) := Real.sqrt_le_sqrt hcvF
    have h2 : Real.sqrt (1 / (1024 * Cs ^ 2)) = 1 / (32 * Cs) := by
      rw [show (1 : ℝ) / (1024 * Cs ^ 2) = (1 / (32 * Cs)) ^ 2 by field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    rw [h2] at h1
    rwa [le_div_iff₀ (by positivity)] at h1
  have hsq0 : 0 ≤ Real.sqrt cvol := Real.sqrt_nonneg _
  have hX1 : Real.sqrt ((1 + t) * p / (1 / γ)) ≤ 2 * p * Real.sqrt cvol := by
    have e : (1 + t) * p / (1 / γ) = (1 + t) * p * γ := by field_simp
    rw [e, show 2 * p * Real.sqrt cvol = Real.sqrt ((2 * p) ^ 2 * cvol) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    have h1 : 1 + t ≤ 2 * p := by linarith
    have h2 := mul_le_mul h1 hpγ' (by positivity) (by positivity)
    have hcv0 : 0 < cvol := by linarith
    have h3 : 2 * p * cvol ≤ (2 * p) ^ 2 * cvol := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * p) hcv0.le)
        (by linarith : (0 : ℝ) ≤ 2 * p - 1)
      nlinarith
    nlinarith
  have hX2 : (1 + t) / Real.sqrt (1 / γ) ≤ 2 * p * Real.sqrt cvol := by
    have e : (1 + t) / Real.sqrt (1 / γ) = (1 + t) * Real.sqrt γ := by
      rw [one_div, Real.sqrt_inv, div_inv_eq_mul]
    rw [e]
    exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt hγc) (Real.sqrt_nonneg _) (by positivity)
  have hX : Cs * (Real.sqrt ((1 + t) * p / (1 / γ)) + (1 + t) / Real.sqrt (1 / γ)) ≤ p / 8 := by
    have h1 : Cs * (Real.sqrt ((1 + t) * p / (1 / γ)) + (1 + t) / Real.sqrt (1 / γ)) ≤
        Cs * (4 * p * Real.sqrt cvol) :=
      mul_le_mul_of_nonneg_left (by linarith) hCs.le
    have h2 : Cs * (4 * p * Real.sqrt cvol) ≤ p / 8 := by nlinarith
    linarith
  unfold fieldEnv
  calc Real.exp (C * (1 + εi * i) +
        Cs * (Real.sqrt ((1 + t) * p / (1 / γ)) + (1 + t) / Real.sqrt (1 / γ)))
      ≤ Real.exp (Real.log V) := Real.exp_le_exp.2 (by linarith)
    _ = V := Real.exp_log hV0

/-- The future draws `k₀, …, k₀ + n_T − 1` leave the box `[−x, x]` with conditional
probability at most `N_g^{−D−2}` given a past event at `k₀`, when `x` is above the cap. -/
theorem continuationTheoremSteps_future {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ nT : ℕ) {x Ng D : ℝ} (hNg : 1 ≤ Ng) (hD : 0 ≤ D)
    (hx : truncCap (Fintype.card (Site l)) n Ng D ≤ x) (A : Set (GridSpace (Site l) n Ωs))
    (hA : MeasurableSet[gridPast k₀] A) :
    gridMeasure P (A ∩ {ω | ∃ m < nT, ¬ ∀ y, |drawAt ω (k₀ + m) y| ≤ x}) ≤
      ENNReal.ofReal (Ng ^ (-(D + 2))) * gridMeasure P A := by
  set F : Set (GridSpace (Site l) n Ωs) := {ω | ∃ m < nT, ¬ ∀ y, |drawAt ω (k₀ + m) y| ≤ x}
    with hF
  have hx0 : 0 ≤ x := (Real.sqrt_nonneg _).trans hx
  have hFsub : F ⊆
      (truncEvent (ι := Site l) (Ωs := Ωs) (truncCap (Fintype.card (Site l)) n Ng D))ᶜ := by
    rintro ω ⟨m, -, hm⟩ hT
    apply hm
    intro y
    unfold drawAt
    split_ifs with h
    · exact (hT ⟨k₀ + m, h⟩ y).trans hx
    · simpa using hx0
  have hset : MeasurableSet {w : Site l → ℝ | ¬ ∀ y, |w y| ≤ x} := by
    have h : MeasurableSet {w : Site l → ℝ | ∀ y, |w y| ≤ x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
    exact h.compl
  have hFm : MeasurableSet[gridFuture k₀] F := by
    have e : F = ⋃ m ∈ Finset.range nT,
        {ω : GridSpace (Site l) n Ωs | ¬ ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
      ext ω
      simp [hF]
    rw [e]
    refine Finset.measurableSet_biUnion _ fun m _ => ?_
    by_cases h : k₀ + m < n
    · have e2 : {ω : GridSpace (Site l) n Ωs | ¬ ∀ y, |drawAt ω (k₀ + m) y| ≤ x} =
          (fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨k₀ + m, h⟩) ⁻¹'
            {w | ¬ ∀ y, |w y| ≤ x} := by
        ext ω
        simp [drawAt, h]
      rw [e2]
      have hle : MeasurableSpace.comap (fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨k₀ + m, h⟩)
          inferInstance ≤ gridFuture k₀ := by
        unfold gridFuture
        exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le (⟨k₀ + m, h⟩ : Fin n)
          (by simp) le_rfl))
      exact hle _ ⟨_, hset, rfl⟩
    · have e2 : {ω : GridSpace (Site l) n Ωs | ¬ ∀ y, |drawAt ω (k₀ + m) y| ≤ x} = ∅ := by
        ext ω
        simp [drawAt, h, hx0]
      rw [e2]
      exact @MeasurableSet.empty _ (gridFuture k₀)
  rw [(Indep_iff _ _ _).1 (gridFuture_indep P k₀) A F hA hFm, mul_comm]
  refine mul_le_mul_left ?_ _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : F = ∅ := by
      ext ω
      simp only [hF, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_not]
      intro m _ y
      simp [drawAt, hn, hx0]
    rw [this, measure_empty]
    exact bot_le
  · exact (measure_mono hFsub).trans (truncEvent_compl_le P hn hNg hD)

end Anderson2D.Flow
