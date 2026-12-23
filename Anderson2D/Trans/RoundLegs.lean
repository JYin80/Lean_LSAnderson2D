module

public import Anderson2D.Inner.LegOrder
public import Anderson2D.Resp.Sources
public import Anderson2D.Unif.UnifLegGood

/-!
# One leg with the sources of clusters

The stopped estimates of one leg of §18.2 [re:uniform] at its last node, together with the source
bounds of §30.4 on families of clusters that are fixed at the start of the leg.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Unif Anderson2D.Probe Anderson2D.Resp Anderson2D.Inner

namespace Anderson2D.Trans

section LegTools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The envelope (10.26) is monotone in both exponents. -/
private theorem roundLegs_envLe_mono {d : RespData l} {t c t' c' : ℝ} (h : EnvLe d t c)
    (ht : t ≤ t') (htc : t + c ≤ t' + c') : EnvLe d t' c' := fun x =>
  ⟨(h x).1.trans (Real.exp_le_exp.2 ht), (h x).2.trans (Real.exp_le_exp.2 htc)⟩

/-- The envelope (10.26) bounds the field: `|ν| + 1/y ≤ 2e^{t + c}` for `c ≥ 0`. -/
private theorem roundLegs_envLe_field {d : RespData l} {t c : ℝ} (h : EnvLe d t c) (hc : 0 ≤ c)
    (a : Site l) : ‖d.ν a‖ + 1 / d.y a ≤ 2 * Real.exp (t + c) := by
  have h1 : 1 / d.y a ≤ Real.exp (t + c) :=
    (le_max_right _ _).trans ((h a).1.trans (Real.exp_le_exp.2 (by linarith)))
  have h2 : ‖d.ν a‖ ≤ Real.exp (t + c) := (le_max_left _ _).trans (h a).2
  linarith

/-- The regularized source norm grows with the regularizer. -/
private theorem roundLegs_bNorm_mono (d : RespData l) {reg reg' : ℝ} (h : reg ≤ reg')
    (ξ : Site l → ℂ) : bNorm d reg ξ ≤ bNorm d reg' ξ := by
  unfold bNorm bNormSq
  refine Real.sqrt_le_sqrt ?_
  have : 0 ≤ l2sq ξ := Finset.sum_nonneg fun a _ => by positivity
  nlinarith

/-- `LΛ = λ_op(A^{2+d}‖x‖_{b_*} + A²‖x‖_{4/3})` is monotone in `λ_op ≥ 0` and in `A > 0`. -/
private theorem roundLegs_LLam_mono (sc sc2 : Schedule) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (s s2 : ℝ) (hl : 0 ≤ sc.lamOp) (hl2 : sc.lamOp ≤ sc2.lamOp) (hA : 0 < sc.A s)
    (hA2 : sc.A s ≤ sc2.A s2) (x : Site l → ℂ) :
    sc.Lfun s * sc.Lam c s x ≤ sc2.Lfun s2 * sc2.Lam c s2 x := by
  have hA2p : 0 < sc2.A s2 := hA.trans_le hA2
  have e : ∀ A : ℝ, 0 < A → A ^ (2 + dExp) * A ^ (-dExp) = A ^ 2 := fun A hA0 => by
    rw [← Real.rpow_add hA0, show (2 + dExp + -dExp) = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hb := detect_wNorm_nonneg bStar c hc x
  have hq := detect_wNorm_nonneg (4 / 3) c hc x
  have h1 : sc.A s ^ (2 + dExp) ≤ sc2.A s2 ^ (2 + dExp) :=
    Real.rpow_le_rpow hA.le hA2 (by norm_num [dExp])
  have h2 : sc.A s ^ 2 ≤ sc2.A s2 ^ 2 := pow_le_pow_left₀ hA.le hA2 2
  have hp1 : 0 ≤ sc.A s ^ (2 + dExp) := Real.rpow_nonneg hA.le _
  unfold Schedule.Lfun Schedule.Lam
  have E1 : sc.lamOp * sc.A s ^ (2 + dExp) *
      (wNorm bStar c x + sc.A s ^ (-dExp) * wNorm (4 / 3) c x) =
      sc.lamOp * (sc.A s ^ (2 + dExp) * wNorm bStar c x + sc.A s ^ 2 * wNorm (4 / 3) c x) := by
    rw [← e _ hA]
    ring
  have E2 : sc2.lamOp * sc2.A s2 ^ (2 + dExp) *
      (wNorm bStar c x + sc2.A s2 ^ (-dExp) * wNorm (4 / 3) c x) =
      sc2.lamOp * (sc2.A s2 ^ (2 + dExp) * wNorm bStar c x + sc2.A s2 ^ 2 * wNorm (4 / 3) c x) := by
    rw [← e _ hA2p]
    ring
  rw [E1, E2]
  have hin : sc.A s ^ (2 + dExp) * wNorm bStar c x + sc.A s ^ 2 * wNorm (4 / 3) c x ≤
      sc2.A s2 ^ (2 + dExp) * wNorm bStar c x + sc2.A s2 ^ 2 * wNorm (4 / 3) c x :=
    add_le_add (mul_le_mul_of_nonneg_right h1 hb) (mul_le_mul_of_nonneg_right h2 hq)
  have hin0 : 0 ≤ sc.A s ^ (2 + dExp) * wNorm bStar c x + sc.A s ^ 2 * wNorm (4 / 3) c x :=
    add_nonneg (mul_nonneg hp1 hb) (mul_nonneg (sq_nonneg _) hq)
  exact mul_le_mul hl2 hin hin0 (hl.trans hl2)

/-- The local tests (7.17) at fraction `1` give the local tests at fraction `1/2` for a schedule
with fewer orders, the same weights on them, a larger amplitude and twice `λ_op`. -/
private theorem roundLegs_lt_half (sc sc2 : Schedule) (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (s s2 C₀ : ℝ) (hord : sc2.orders ⊆ sc.orders)
    (hdw : ∀ m ∈ sc2.orders, sc2.dw m s2 = sc.dw m s) (hl : 0 ≤ sc.lamOp)
    (hl2 : sc2.lamOp = 2 * sc.lamOp) (hA : 0 < sc.A s) (hA2 : sc.A s ≤ sc2.A s2)
    (h : LocalTests sc d s C₀ 1) : LocalTests sc2 d s2 C₀ (1 / 2) := by
  have key : ∀ x : Site l → ℂ, 1 * sc.Lfun s * sc.Lam d.mass s x ≤
      1 / 2 * sc2.Lfun s2 * sc2.Lam d.mass s2 x := by
    intro x
    have hm := roundLegs_LLam_mono sc ⟨sc2.k, sc2.orders, sc2.dw, sc2.A, sc.lamOp⟩ hc s s2 hl
      le_rfl hA hA2 x
    have e : (⟨sc2.k, sc2.orders, sc2.dw, sc2.A, sc.lamOp⟩ : Schedule).Lfun s2 *
        (⟨sc2.k, sc2.orders, sc2.dw, sc2.A, sc.lamOp⟩ : Schedule).Lam d.mass s2 x =
        1 / 2 * sc2.Lfun s2 * sc2.Lam d.mass s2 x := by
      simp only [Schedule.Lfun, Schedule.Lam, hl2]
      ring
    linarith
  intro B hB hadm x hx S hS
  obtain ⟨h1, h2⟩ := h B hB hadm x hx S hS
  refine ⟨h1.trans (key x), fun m hm => ?_⟩
  rw [hdw m hm]
  exact (h2 m (hord hm)).trans (key x)

/-- The start bounds (10.26) at a state `(Z, t)` of a real symmetric `H₀ + diag Z` with
`𝔪 = 1/γ`: from `|ν_x| + 1/y_x ≤ e^{i_e}` with `y > 0`, the absorption `‖G‖ ≤ 1/(β min y)` with
`β = γe^{−t}` gives `log max(2, |ν| + 1/y, |G|) ≤ i_e + t + log 𝔪 + log 2`. -/
private theorem roundLegs_start (H0 : Matrix (Site l) (Site l) ℂ) (E γ t ie : ℝ) (Z : Site l → ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hie : 0 ≤ ie) (ht : 0 ≤ t + Real.log (1 / γ))
    (hy : ∀ a, 0 < (stateData' H0 E γ (Z, t)).y a)
    (hΛ : ∀ a, ‖(stateData' H0 E γ (Z, t)).ν a‖ + 1 / (stateData' H0 E γ (Z, t)).y a ≤
      Real.exp ie) :
    LogCapLe (stateData' H0 E γ (Z, t)) (ie + t + Real.log (1 / γ) + Real.log 2) := by
  set d := stateData' H0 E γ (Z, t) with hd
  have hRS : RealSym (respHam' H0 Z) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hyl : ∀ a, Real.exp (-ie) ≤ (d.ν a).im := fun a => by
    have h1 : 1 / d.y a ≤ Real.exp ie := by linarith [hΛ a, norm_nonneg (d.ν a)]
    rw [Real.exp_neg, ← one_div]
    rwa [one_div_le (hy a) (Real.exp_pos _)] at h1
  obtain ⟨-, hop⟩ := pencil_inv_le (E := E) hRS hβ (Real.exp_pos (-ie)) hyl
  have hGe : ∀ x' z, ‖d.G x' z‖ ≤ Real.exp (ie + t + Real.log (1 / γ)) := by
    intro x' z
    have h1 := runHypCaps_entry_le (by positivity) hop x' z
    have e : 1 / (d.β * Real.exp (-ie)) = Real.exp (ie + t + Real.log (1 / γ)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
      change 1 / (remVar γ t * Real.exp (-ie)) = _
      rw [remVar, Real.exp_neg, Real.exp_neg]
      field_simp
    rw [← e]
    exact h1
  have hE1 : Real.exp ie ≤ Real.exp (ie + t + Real.log (1 / γ)) :=
    Real.exp_le_exp.2 (by linarith)
  intro x x' z
  rw [Real.exp_add _ (Real.log 2), Real.exp_log (by norm_num)]
  have hE2 : 1 ≤ Real.exp (ie + t + Real.log (1 / γ)) := Real.one_le_exp (by linarith)
  refine max_le (by linarith) (max_le ?_ ?_)
  · linarith [hΛ x]
  · linarith [hGe x' z]

/-- The run hypotheses hold for every smaller size threshold `N₀`. -/
private theorem roundLegs_runHyps_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨g1, g2, g3, hN.trans g4, g5⟩, h6, h7⟩

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- `K√(2 + t) ≤ t` for `t ≥ max(2, 2K²)`. -/
private theorem roundLegs_sqrt_row {K t : ℝ} (ht2 : 2 ≤ t) (htK : 2 * K ^ 2 ≤ t) :
    K * Real.sqrt (2 + t) ≤ t := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 + t by linarith)
  have hs0 := Real.sqrt_nonneg (2 + t)
  have h1 : (K * Real.sqrt (2 + t)) ^ 2 ≤ t ^ 2 := by
    rw [mul_pow, hs]
    nlinarith [sq_nonneg K]
  nlinarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- `log x ≤ 2√x` for `x > 0`. -/
private theorem roundLegs_log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The union bound over four events, `V²` events indexed by pairs of sites and `V` events
indexed by sites, each of measure at most `c μ(A)`. -/
private theorem roundLegs_sum_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B s0 s1 s2 s3 : Set Ω) (sy : Site l × Site l → Set Ω) (sx : Site l → Set Ω) (c : ENNReal)
    (h0 : μ s0 ≤ c * μ A) (h1 : μ s1 ≤ c * μ A) (h2 : μ s2 ≤ c * μ A) (h3 : μ s3 ≤ c * μ A)
    (hy : ∀ i, μ (sy i) ≤ c * μ A) (hx : ∀ i, μ (sx i) ≤ c * μ A)
    (hsub : A ∩ B ⊆ s0 ∪ s1 ∪ s2 ∪ s3 ∪ (⋃ i, sy i) ∪ ⋃ i, sx i) :
    μ (A ∩ B) ≤ ((Fintype.card (Site l) : ENNReal) ^ 2 + Fintype.card (Site l) + 4) * c * μ A := by
  have hY : μ (⋃ i, sy i) ≤ (Fintype.card (Site l) : ENNReal) ^ 2 * (c * μ A) := by
    refine (measure_iUnion_fintype_le μ sy).trans ?_
    refine (Finset.sum_le_sum fun i _ => hy i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    rw [sq]
  have hX : μ (⋃ i, sx i) ≤ (Fintype.card (Site l) : ENNReal) * (c * μ A) := by
    refine (measure_iUnion_fintype_le μ sx).trans ?_
    refine (Finset.sum_le_sum fun i _ => hx i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc μ (A ∩ B) ≤ μ (s0 ∪ s1 ∪ s2 ∪ s3 ∪ (⋃ i, sy i) ∪ ⋃ i, sx i) := measure_mono hsub
    _ ≤ μ s0 + μ s1 + μ s2 + μ s3 + μ (⋃ i, sy i) + μ (⋃ i, sx i) := by
      have u1 := measure_union_le (μ := μ) (s0 ∪ s1 ∪ s2 ∪ s3 ∪ ⋃ i, sy i) (⋃ i, sx i)
      have u2 := measure_union_le (μ := μ) (s0 ∪ s1 ∪ s2 ∪ s3) (⋃ i, sy i)
      have u3 := measure_union_le (μ := μ) (s0 ∪ s1 ∪ s2) s3
      have u4 := measure_union_le (μ := μ) (s0 ∪ s1) s2
      have u5 := measure_union_le (μ := μ) s0 s1
      refine u1.trans (add_le_add (u2.trans (add_le_add (u3.trans (add_le_add (u4.trans
        (add_le_add u5 le_rfl)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ c * μ A + c * μ A + c * μ A + c * μ A +
        (Fintype.card (Site l) : ENNReal) ^ 2 * (c * μ A) +
        (Fintype.card (Site l) : ENNReal) * (c * μ A) := by gcongr
    _ = ((Fintype.card (Site l) : ENNReal) ^ 2 + Fintype.card (Site l) + 4) * c * μ A := by
      ring

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- `K√γ ≤ 1` for `log(1 + K²) ≤ log(1/γ)` and `γ > 0`. -/
private theorem roundLegs_sqrt_gamma {K γ : ℝ} (hγ : 0 < γ)
    (h : Real.log (1 + K ^ 2) ≤ Real.log (1 / γ)) : K * Real.sqrt γ ≤ 1 := by
  have h1 : 1 + K ^ 2 ≤ 1 / γ := (Real.log_le_log_iff (by positivity) (by positivity)).1 h
  have h2 : K ^ 2 * γ ≤ 1 := by
    rw [le_div_iff₀ hγ] at h1
    nlinarith
  have hs := Real.sq_sqrt hγ.le
  have hs0 := Real.sqrt_nonneg γ
  nlinarith [sq_nonneg (K * Real.sqrt γ - 1)]

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The envelope start row: for `t ≥ max(2, 128C_X²)`, `0 ≤ Δ ≤ t`, `2C_X√γ ≤ 1` and `i₀ ≤ t`,
`i₀ + C_X(√(1 + Δ) + Δ√γ) + C_X(1 + log(2 + Δ)) ≤ 2t`. -/
private theorem roundLegs_row_env {CX γ t Δ i₀ : ℝ} (hCX : 0 < CX) (hγ : 2 * CX * Real.sqrt γ ≤ 1)
    (ht2 : 2 ≤ t) (htC : 128 * CX ^ 2 ≤ t) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ t) (hi : i₀ ≤ t) :
    i₀ + CX * (Real.sqrt (1 + Δ) + Δ * Real.sqrt γ) + CX * (1 + Real.log (2 + Δ)) ≤ 2 * t := by
  set s := Real.sqrt (2 + t) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : Real.sqrt (1 + Δ) ≤ s := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.log (2 + Δ) ≤ 2 * s := (roundLegs_log_le_sqrt (by linarith)).trans
    (by linarith [Real.sqrt_le_sqrt (show 2 + Δ ≤ 2 + t by linarith)])
  have h3 : CX * (Δ * Real.sqrt γ) ≤ t / 2 := by
    have : CX * (Δ * Real.sqrt γ) = Δ * (CX * Real.sqrt γ) := by ring
    rw [this]
    nlinarith
  have h4 : 8 * CX * s ≤ t := by
    have := roundLegs_sqrt_row (K := 8 * CX) ht2 (by nlinarith)
    linarith
  nlinarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The cap row of the site pairs: for `T ≥ max(2, 2K²)` with `K = 4(3C + 2)/α`, `0 ≤ Δ ≤ T`
and `4C√γ ≤ α ≤ 1`, `C(√(1 + Δ) + Δ√γ + log(2 + Δ)) + 2 log 2 ≤ αT/2`. -/
private theorem roundLegs_row_cap {C α γ T Δ : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hγ : 4 * C * Real.sqrt γ ≤ α) (hT2 : 2 ≤ T) (hTK : 2 * (4 * (3 * C + 2) / α) ^ 2 ≤ T)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ T) :
    C * (Real.sqrt (1 + Δ) + Δ * Real.sqrt γ + Real.log (2 + Δ)) + 2 * Real.log 2 ≤
      α * T / 2 := by
  set s := Real.sqrt (2 + T) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : Real.sqrt (1 + Δ) ≤ s := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.log (2 + Δ) ≤ 2 * s := (roundLegs_log_le_sqrt (by linarith)).trans
    (by linarith [Real.sqrt_le_sqrt (show 2 + Δ ≤ 2 + T by linarith)])
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h3 : C * (Δ * Real.sqrt γ) ≤ α * T / 4 := by
    have : C * (Δ * Real.sqrt γ) = Δ * (C * Real.sqrt γ) := by ring
    rw [this]
    have hc0 : 0 ≤ C * Real.sqrt γ := mul_nonneg hC.le (Real.sqrt_nonneg _)
    nlinarith
  have h4 : 4 * (3 * C + 2) / α * s ≤ T := roundLegs_sqrt_row hT2 hTK
  have h5 : (3 * C + 2) * s ≤ α * T / 4 := by
    have e : 4 * (3 * C + 2) / α * s = 4 * ((3 * C + 2) * s) / α := by ring
    rw [e, div_le_iff₀ hα] at h4
    linarith
  nlinarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The regularizer row of the sources: with `C_κ ≥ 0`, `(C_κ + 1)η < 1/400`, `t′ ≤ s_r + 1 ≤ ηT`,
`s_r ≥ 0`, `400C_κ ≤ T`, `t″ ≥ T − 1` and `γ ≤ 1`,
`e^{C_κ(1 + t′)}e^{−(t″ − t′)/100}γ ≤ e^{−T/200}`. -/
private theorem roundLegs_row_reg {Cκ η sr t' t'' T γ : ℝ} (hCκ : 0 ≤ Cκ) (hη : 0 < η)
    (hCη : (Cκ + 1) * η < 1 / 400) (hsr : 0 ≤ sr) (ht' : t' ≤ sr + 1) (hsrT : sr + 1 ≤ η * T)
    (hCT : 400 * Cκ ≤ T) (ht'' : T - 1 ≤ t'') (hγ1 : γ ≤ 1) :
    kappaRegL Cκ t' (1 / 100) t'' * γ ≤ Real.exp (-(T / 200)) := by
  unfold kappaRegL
  rw [← Real.exp_add]
  have hT0 : 0 ≤ T := by linarith
  have hηT : t' ≤ η * T := ht'.trans hsrT
  have e1 : (Cκ + 1 / 100) * t' ≤ (Cκ + 1 / 100) * (η * T) :=
    mul_le_mul_of_nonneg_left hηT (by positivity)
  have e2 : (Cκ + 1) * η * T ≤ T / 400 := by nlinarith
  have hexp : Cκ * (1 + t') + -(1 / 100 * (t'' - t')) ≤ -(T / 200) := by nlinarith
  calc Real.exp (Cκ * (1 + t') + -(1 / 100 * (t'' - t'))) * γ
      ≤ Real.exp (Cκ * (1 + t') + -(1 / 100 * (t'' - t'))) * 1 :=
        mul_le_mul_of_nonneg_left hγ1 (Real.exp_pos _).le
    _ ≤ Real.exp (-(T / 200)) := by rw [mul_one]; exact Real.exp_le_exp.2 hexp

/-- The envelope (10.26) from node `j′` on, at node `j`, is an event of the past at `k₀ + j`. -/
private theorem roundLegs_ev1_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j j' : ℕ) (t c : ℝ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | j' ≤ j → EnvLe (r.dat ω j) t c} := by
  by_cases hj : j' ≤ j
  · simpa [hj] using unifLegGood_envLe_meas r gp aH Ng N0 AF D h j t c
  · simp only [hj, false_imp_iff, Set.ofPred_true]
    exact @MeasurableSet.univ _ (gridPast (r.k₀ + j))

/-- The caps (10.26) at two levels give the cap at the smaller level. -/
private theorem roundLegs_logCap_min {d : RespData l} {a b : ℝ} (ha : LogCapLe d a)
    (hb : LogCapLe d b) : LogCapLe d (min a b) := fun x x' z => by
  rw [Real.exp_monotone.map_min]
  exact le_min (ha x x' z) (hb x x' z)

/-- The cap (10.26) is monotone in its level. -/
theorem roundLegs_logCap_mono {d : RespData l} {a b : ℝ} (ha : LogCapLe d a) (h : a ≤ b) :
    LogCapLe d b := fun x x' z => (ha x x' z).trans (Real.exp_le_exp.2 h)

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The ceiling (9.5) after its start is at most `H° + H⁺` for `H⁺ ≥ 0`. -/
private theorem roundLegs_ceil_le {Hc Hp i s : ℝ} (hHp : 0 ≤ Hp) (hs : i ≤ s) :
    ceilH Hc Hp i s ≤ Hc + Hp := by
  unfold ceilH
  have : Real.exp (-(s - i) / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The ceiling (9.5) on the plateau: `H° + H⁺e^{−(s − i)/100} ≤ H° + 1` for
`0 ≤ H⁺ ≤ X` and `log(1 + X) ≤ (s − i)/100`. -/
private theorem roundLegs_ceil_plateau {Hc Hp X i s : ℝ} (hHp : 0 ≤ Hp) (hX : Hp ≤ X)
    (hs : Real.log (1 + X) ≤ (s - i) / 100) : ceilH Hc Hp i s ≤ Hc + 1 := by
  unfold ceilH
  have hX0 : 0 ≤ X := hHp.trans hX
  have h1 : Real.exp (-(s - i) / 100) ≤ 1 / (1 + X) := by
    rw [show -(s - i) / 100 = -((s - i) / 100) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.2 hs))
  have h2 : Hp * Real.exp (-(s - i) / 100) ≤ X * (1 / (1 + X)) :=
    mul_le_mul hX h1 (Real.exp_pos _).le hX0
  have h3 : X * (1 / (1 + X)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  linarith

/-- (9.3) persists under a larger constant. -/
theorem roundLegs_cellWeighted_mono {d : RespData l} {k : ℕ} {C C' : ℝ}
    {G : Spatial.CellGrid l} (hc : ∀ a, 0 < d.mass a) (h : CellWeighted d k C G) (hC : C ≤ C') :
    CellWeighted d k C' G :=
  fun S hS I x => (h S hS I x).trans (mul_le_mul_of_nonneg_right hC (detect_wNorm_nonneg _ _ hc _))

/-- The source bounds (10.8) persist under a larger regularizer and larger constants. -/
theorem roundLegs_src_mono {d : RespData l} {V : Set (Site l → ℂ)} {reg reg' : ℝ} {m : ℕ}
    {S S' : ℕ → ℝ} (h : SourceBoundOn d V reg m S) (hr : reg ≤ reg') (hS : ∀ j, 0 ≤ S j)
    (hS' : ∀ j, S j ≤ S' j) : SourceBoundOn d V reg' m S' := by
  intro i ξ hξ
  obtain ⟨h1, h2⟩ := h i ξ hξ
  have hb0 : ∀ ξ, 0 ≤ bNorm d reg ξ := fun ξ => Real.sqrt_nonneg _
  have hb := roundLegs_bNorm_mono d hr
  exact ⟨fun j hj A hA => (h1 j hj A hA).trans
      (mul_le_mul (hS' j) (hb ξ) (hb0 ξ) ((hS j).trans (hS' j))),
    fun j hj1 hj2 ζ hζ => (h2 j hj1 hj2 ζ hζ).trans (mul_le_mul
      (mul_le_mul (hS' j) (hb ξ) (hb0 ξ) ((hS j).trans (hS' j))) (hb ζ) (hb0 ζ)
      (mul_nonneg ((hS j).trans (hS' j)) ((hb0 ξ).trans (hb ξ))))⟩

end LegTools

/-- The stopped estimates of a leg at its last node `N`, of time `T`: the entry cap, (10.7) at order
`4m′` on the grid `cg` without the gap, and (10.8) on the spaces of the components and of the single
sites. -/
def RoundLegs_Good {l : ℕ} [NeZero l] (d : RespData l) (cg : Spatial.CellGrid l)
    (T αret Hn An : ℝ) (m' : ℕ) (S : ℕ → ℝ) (nc : ℕ) (cmp : ℕ → Matrix (Site l) (Site l) ℂ) :
    Prop :=
  LogCapLe d (αret * T) ∧
    (∀ x x' z, ‖d.ν x‖ + 1 / d.y x + ‖d.G x' z‖ ≤ Real.exp (αret * T)) ∧
    d.J 0 + d.J (2 * (4 * m')) ≤ Hn ∧ CellWeighted d (4 * m') An cg ∧
    (∀ c < nc, ∀ x, SourceBoundOn d (srcSpace (cmp c) x) (Real.exp (-(T / 200))) (m' + 10) S) ∧
    ∀ x, SourceBoundOn d (srcSpace 0 x) (Real.exp (-(T / 200))) (m' + 10) S

/-- The source bounds of §30.4 at time `T` on the pieces of one family of clusters. -/
def RoundLegs_Src {l : ℕ} [NeZero l] (d : RespData l) {M : ℕ} (Sc : Fin M → Finset (Site l))
    (γ cs a T : ℝ) (m₀ : ℕ) (S : ℕ → ℝ) : Prop :=
  (∀ x, SourceBoundOn d (srcSpace (projOn (Finset.univ.biUnion Sc)) x)
      (Real.exp (-(cs * a * T))) m₀ S) ∧
    ∀ c, SingLe d (Sc c) ⌊a / γ⌋₊ (Real.exp (-(10 * cs * a * T)))

set_option maxHeartbeats 1000000 in
-- the constants of the leg and of its clusters are chosen in one declaration
/-- §18.2 [re:uniform] along one leg from a start in `LegStart`, up to and including the last node
`N`, with the constants in the order of §33.7: outside one event of conditional probability
`(V² + V + 4)V^{−D}` the stopped estimates hold at `N` if every node up to `N` is alive in the guard
and tracked. For each family of clusters fixed at the start of the leg, at the scale `a`, one more
event of conditional probability `V^{−D}` gives the source bounds of §30.4 at `N`. -/
theorem roundLegs_good (q : ℝ) (hq : 0 < q ∧ q < 1)
    (aH κm κp cK D : ℝ) (mlo mhi b B Cinit C₀ Cε : ℝ) (Rst : ℝ → ℝ) (hD : 0 < D)
    (hR : ∀ KV K0 K60 K120 : ℝ, RespSourcesStmt' q aH D KV K0 K60 K120)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < b ∧ b ≤ B)
    (hC : 2 ≤ Cinit) (hC₀ : 5 < C₀) (hCε : 0 < Cε) (hRst : ∀ w, 1 ≤ Rst w) :
    ∃ Hc : ℕ → ℝ, (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) ∧ ∃ Dj : ℕ → ℝ → ℝ,
    ∀ KV : ℝ, ∃ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) ∧
    ∀ Hp : ℕ → ℝ, (∀ j ∈ ({0, 60} : Finset ℕ), 0 ≤ Hp j) →
    ∀ J K40 : ℝ, 1 ≤ J → ∃ k₀ : ℕ, ∀ m' : ℕ, k₀ ≤ m' → 600 ≤ m' → ∃ δn : ℝ, 0 < δn ∧ δn ≤ 1 ∧
    ∃ (Hn : ℝ) (S : ℕ → ℝ), 0 < Hn ∧ Monotone S ∧ (∀ j, 1 ≤ S j) ∧
      (∀ j : ℕ, j ≤ 30 → S j = 2 * Slo j) ∧
    ∃ Cκ : ℝ, 0 ≤ Cκ ∧
    ∀ αret : ℝ, 0 < αret → ∀ ηsrc : ℝ, 0 < ηsrc → (Cκ + 1) * ηsrc < 1 / 400 →
    ∀ H120p : ℝ, 0 ≤ H120p →
    ∃ W : Finset ℝ, 1 ∈ W ∧ (∀ w ∈ W, 0 < w) ∧
    ∃ δk0 : ℝ, 0 < δk0 ∧ ∀ δk : ℝ, 0 < δk → δk ≤ δk0 →
    ∃ lamOp D1 lamA : ℝ, 0 < lamOp ∧ lamOp ≤ 1 ∧ 0 < lamA ∧ lamA * D1 ≤ Real.log 2 ∧
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∃ An : ℝ, 0 < An ∧
    ∀ Cin : ℝ, ∃ Ap0 : ℝ, ∀ Ap : ℝ, Ap0 ≤ Ap →
    ∀ gp : GuardPar, gp.q = q → gp.J = J → gp.KV = KV → gp.K40 = K40 → 1 ≤ gp.Ac →
    ∃ a1 cs η Ca amax CXc : ℝ, 0 < a1 ∧ 0 < cs ∧ cs ≤ 1 ∧ 0 < η ∧ 1 ≤ Ca ∧ 0 < amax ∧ 0 < CXc ∧
    ∃ cpE aE : ℝ, 0 < cpE ∧ 0 < aE ∧ ∀ cp a0 : ℝ, 0 < cp → cp ≤ cpE → 0 < a0 → a0 ≤ aE →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng Tp TN : ℝ) (N rk nc : ℕ) (cg : Spatial.CellGrid l)
      (cmp : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (sup : ℕ → GridSpace (Site l) n Ωs → Finset (Site l))
      (env ic ie : ℝ) (Trk : ℕ → GridSpace (Site l) n Ωs → Prop)
      (A' : Set (GridSpace (Site l) n Ωs)),
      RunHyps r gp aH Ng N0 AF D → 1 ≤ N → r.k₀ + (N + 1) ≤ n → r.t 0 = Tp → r.t N = TN →
      (∀ c, Measurable[gridPast r.k₀] fun ω => cmp c ω) →
      TN ≤ pVol l / 100 → 1 / r.γ ≤ l →
      pVol l * r.γ ≤ cp → ((rk : ℝ) + 1) * r.γ ≤ a0 →
      (∀ c ω, c < nc → OrdComp (cmp c ω) (sup c ω) rk ((1 / r.γ) ^ cK)) →
      (∀ c c' ω, c < nc → c' < nc → c ≠ c' → Separated (sup c ω) (sup c' ω) TN) →
      cg.Comparable κm κp (Spatial.ellAt (1 / r.γ) TN) →
      (3 + 100 * Cinit) * Tp + 1 ≤ ηsrc * TN → 400 * Cκ ≤ TN →
      ie ≤ 100 * Cinit * Tp → 35 * (1 + ic) ≤ αret * TN / 2 →
      (∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) Tp s →
        Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) Tp s) →
      MeasurableSet[gridPast r.k₀] A' →
      (∀ ω ∈ A', LegStart (r.dat ω 0) r.γ Tp m' δk δn Cinit A0 Ap lamA
        lamOp C₀ Hc Hp H120p Cin env ic ie) →
      (∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Trk j ω}) →
      (∀ ω j, Trk j ω → ∀ G : Spatial.CellGrid l,
        G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) (r.t j)) →
        LegComp (r.dat ω j) (Spatial.ellAt (1 / r.γ) (r.t j)) G κm κp mlo mhi b B Cε Rst W) →
      ∃ Rec : Set (GridSpace (Site l) n Ωs),
        gridMeasure P (A' ∩ Rec) ≤
          ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) * ((l : ℝ) ^ 2) ^ (-D)) *
            gridMeasure P A' ∧
        (∀ ω ∈ A', ω ∉ Rec → (∀ j ≤ N, (r.st ω j).1 = true ∧
            (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) → (∀ j ≤ N, Trk j ω) →
          RoundLegs_Good (r.dat ω N) cg TN αret Hn An m' S nc fun c => cmp c ω) ∧
        ∀ (a : ℝ) (M : ℕ) (Sc : Fin M → GridSpace (Site l) n Ωs → Finset (Site l)),
          Ca * Real.sqrt r.γ ≤ a → a ≤ amax → Ca ≤ a ^ 2 * TN →
          (3 + 100 * Cinit) * Tp + 1 ≤ η * TN →
          35 * (1 + ic) + CXc * (Real.sqrt (1 + TN) + TN * Real.sqrt r.γ + Real.log (2 + TN)) ≤
            η * a * TN →
          (M : ℝ) * a ≤ a1 → (M : ℝ) ≤ (l : ℝ) ^ 2 → (∀ c, SetMeas r.k₀ (Sc c)) →
          (∀ ω ∈ A', ClusterOK r.γ TN a η fun c => Sc c ω) →
          ∃ bad : Set (GridSpace (Site l) n Ωs), CondFail l (gridMeasure P) A' bad D ∧
            ∀ ω ∈ A', ω ∉ Rec → ω ∉ bad → (∀ j ≤ N, (r.st ω j).1 = true ∧
              (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) → (∀ j ≤ N, Trk j ω) →
              RoundLegs_Src (r.dat ω N) (fun c => Sc c ω) r.γ cs a TN (m' + 10) S := by
  classical
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨hκm0, hκm4, hκp4⟩ := hκ
  -- the low ceilings `H°` and `D_j` of the leg recovery
  obtain ⟨Hc, hHc, Dj, HR1⟩ := leg_recovery_all' aH D κm κp mlo mhi b B Cinit C₀ Cε Rst hD
    ⟨hκm0, hκm4, hκp4⟩ hm hb hC hC₀ hCε hRst
  refine ⟨Hc, hHc, Dj, fun KV => ?_⟩
  -- the low source thresholds at the plateau ceilings `H_j° + 1`
  obtain ⟨Slo, hSlo, HS1⟩ := restart_sources'' q KV ⟨hq0, hq1⟩ aH D hD (Hc 0 + 1) (Hc 60 + 1)
    (Hc 120 + 1)
  obtain ⟨SloR, hSloR, HC1⟩ := hR KV (Hc 0 + 1) (Hc 60 + 1) (Hc 120 + 1)
  refine ⟨fun j => Slo j + SloR j, fun j => by linarith [hSlo j, hSloR j],
    fun Hp hHp J K40 hJ1 => ?_⟩
  have hHp0 : 0 ≤ Hp 0 := hHp 0 (by simp)
  have hHp60 : 0 ≤ Hp 60 := hHp 60 (by simp)
  have hHc0 : 0 < Hc 0 := hHc 0 (by simp)
  obtain ⟨k₀, HR1⟩ := HR1 Hp hHp q J KV K40 hq0 hq1 hJ1
  refine ⟨k₀, fun m' hmk hm'600 => ?_⟩
  obtain ⟨δn, hδn0, hδn1, HR2⟩ := HR1 m' hmk hm'600
  obtain ⟨Cκ, hCκ, HS2⟩ := HS1 J (m' + 10) (4 * m') (by omega) (by omega)
  obtain ⟨θ, hθ0, -, HC2⟩ := HC1 J (m' + 10) (4 * m') hJ1 (by omega) (by omega)
  set Ckrs : ℝ := 4 / δn ^ (16 * m') with hCkrs
  have hCkrs0 : 0 < Ckrs := by positivity
  obtain ⟨Srs, hSmono, hS1, hSlo30, HS3⟩ := HS2 δn Ckrs hδn0 hδn1
  obtain ⟨SfR, hSfm, hSf1, hSf30, HC3⟩ := HC2 δn Ckrs hδn0 hδn1
  set Hn' : ℝ := Hc 0 + Hp 0 + Ckrs + 1 with hHn'
  have hHn'1 : 1 ≤ Hn' := by linarith
  refine ⟨δn, hδn0, hδn1, Hn', fun j => 2 * (Srs j + SfR j), by linarith,
    fun i j hij => by simp only; linarith [hSmono hij, hSfm hij],
    fun j => by linarith [hS1 j, hSf1 j],
    fun j hj => by simp only; rw [hSlo30 j hj, hSf30 j hj], Cκ, hCκ, ?_⟩
  intro αret hα ηsrc hη hηC H120p hH120
  obtain ⟨W, hW1, hWpos, δk0, hδk00, HR3⟩ := HR2 H120p hH120
  refine ⟨W, hW1, hWpos, δk0, hδk00, fun δk hδk hδkle => ?_⟩
  obtain ⟨lamOp, D1, lamA, hl0, hl1, hlA, hlD, A0, hA0, HR4⟩ := HR3 δk hδk hδkle
  -- the cell constant of the plateau schedule with `2λ_op` (the local tests at fraction `1/2`)
  obtain ⟨Ccell, hCcell, HC⟩ := highImprove_cells κm κp KV C₀
    ⟨hκm0, by linarith⟩ (by linarith) (4 * m') δn (2 * lamOp) (A0 + 1) hδn0
  refine ⟨lamOp, D1, lamA, hl0, hl1, hlA, hlD, A0, hA0, max Ccell 1, by positivity,
    fun Cin => ?_⟩
  obtain ⟨Ap0r, HR5⟩ := HR4 Cin
  refine ⟨max Ap0r 0, fun Ap hAp gp e1 e2 e3 e4 hAc1 => ?_⟩
  subst e1 e2 e3 e4
  have hgp' : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac := ⟨hq0, hq1, hJ1, hAc1⟩
  -- the envelope constant `C_X` of the restarts
  obtain ⟨CX, hCX, cvE, hcvE, AFE, HE⟩ := restart_envelope gp hgp' aH D hD
  have hAp0 : 0 ≤ Ap := (le_max_right _ _).trans hAp
  obtain ⟨cvR, hcvR, AFR, HR6⟩ := HR5 Ap ((le_max_left _ _).trans hAp) gp rfl rfl rfl rfl hAc1
  -- the plateau schedule and the schedule of the site pairs
  set sc' : Schedule := ⟨4 * m', {4 * m'}, fun _ _ => δn, fun _ => A0 + 1, lamOp⟩ with hsc'
  set sclt : Schedule := ⟨m', {m'}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ with hsclt
  have hv' : sc'.Valid δn (A0 + 1) := by
    refine ⟨by simp only [hsc']; omega, Or.inl rfl, hδn0, fun _ => rfl, ?_, ?_,
      continuous_const, fun _ _ _ => le_rfl, ⟨A0 + 1, ?_⟩, by linarith, fun _ => le_rfl, hl0, hl1⟩
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · rintro _ ⟨s, rfl⟩
      exact le_rfl
  have hvlt : sclt.Valid δk (A0 + Ap) := by
    refine ⟨by simp only [hsclt]; omega, Or.inl rfl, hδk, fun _ => rfl, ?_, ?_,
      continuous_const, fun _ _ _ => le_rfl, ⟨A0 + Ap, ?_⟩, by linarith, fun _ => le_rfl, hl0,
      hl1⟩
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · rintro _ ⟨s, rfl⟩
      exact le_rfl
  obtain ⟨a0rs, cvrs, ha0rs, hcvrs, AFrs, HS4⟩ := HS3 gp rfl rfl rfl CX hCX (1 / 2) 2
    (by norm_num) (by norm_num) sc' (A0 + 1) hv' rfl
  obtain ⟨a1, csR, ηR, CaR, amax, cvc, ha1, hcs, hcs1, hηR, hCaR, hamax, -, hcvc, AFc, HC4⟩ :=
    HC3 gp rfl rfl rfl hAc1 CX hCX (1 / 2) 2 sc' (A0 + 1) (by norm_num) (by norm_num) hv' rfl
  set Cksp : ℝ := 4 / δk ^ (4 * m') with hCksp
  obtain ⟨CXp, hCXp, cvsp, hcvsp, AFsp, HSP1⟩ := restart_sitePairs gp hgp' aH D CX hD hCX
    (Hc 0 + Hp 0) (Hc 60 + Hp 60) (Hc 120 + H120p) (1 / 2) 2 (by norm_num) (by norm_num) sclt δk
    (A0 + Ap) hvlt (by simp only [hsclt]; omega) Cksp
  -- the threshold `L ≤ log(1/c_p)` that closes the rows
  set αm := min αret 1 with hαm
  have hαm0 : 0 < αm := lt_min hα one_pos
  set L : ℝ := max (max (max 1 (Real.log (1 + Hp 0 + Hp 60 + H120p)))
    (Real.log (1 + Ap) / lamA)) (max (max (2 + 128 * CX ^ 2) (Real.log (1 + 4 * CX ^ 2)))
      (max (Real.log (1 + 16 * CXp ^ 2 / αm ^ 2)) (2 + 2 * (4 * (3 * CXp + 2) / αm) ^ 2)))
    with hL
  refine ⟨a1, csR, ηR, CaR, amax, CXp, ha1, hcs, hcs1, hηR, hCaR, hamax, hCXp,
    min (min (min (min cvR cvE) (min cvrs cvsp)) (Real.exp (-L))) cvc, a0rs,
    lt_min (lt_min (lt_min (lt_min hcvR hcvE) (lt_min hcvrs hcvsp)) (Real.exp_pos _)) hcvc, ha0rs,
    fun cp a0 hcp hcpE0 ha0 ha0E => ?_⟩
  have hcpE := hcpE0.trans (min_le_left _ _)
  have hcpc := hcpE0.trans (min_le_right _ _)
  refine ⟨max (max (max AFR AFE) (max AFrs AFsp)) (max AFc 0), fun AF hAF => ?_⟩
  obtain ⟨N0R, HR7⟩ := HR6 AF ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hAF)))
  obtain ⟨N0E, HE2⟩ := HE AF ((le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hAF)))
  obtain ⟨N0rs, HS5⟩ := HS4 AF ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hAF)))
  obtain ⟨N0sp, HSP2⟩ := HSP1 AF ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hAF)))
  obtain ⟨N0c, HC5⟩ := HC4 AF ((le_max_left _ _).trans ((le_max_right _ _).trans hAF))
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans ((le_max_right _ _).trans hAF)
  refine ⟨max (max (max N0R N0E) (max N0rs N0sp)) N0c, ?_⟩
  intro l _ n Ωs _ P _ r Ng Tp TN N rk nc cg cmp sup env ic ie Trk A' hRp hN1 hNn ht0 htN hcomp
    hTvol hγl hvol hrk hord hsep hcg hrst hCκT hie hic hDj hA'k hstart hTrkm hTrk
  -- the clock and the sizes of the leg
  obtain ⟨hgpr, hBase, -, hBM, hsz, hE4, hTn⟩ := id hRp
  obtain ⟨hγ0, hγ1, -, hN0Ng, hVNg, hmesh, -, -, -⟩ := hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hpV1 : 1 ≤ pVol l := by
    unfold pVol
    linarith [Real.log_nonneg hV1]
  have hNg1 : 1 ≤ Ng := hV1.trans hVNg
  have hstep : ∀ j, r.t (j + 1) - r.t j ≤ 1 := fun j =>
    (Spatial.empiricalStep_step_le_mesh r.g (r.k₀ + j)).trans
      (hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith)))
  have htmono : ∀ a b, a ≤ b → r.t a ≤ r.t b := fun a b h => chain_time_mono r.g (by omega)
  have htnn : ∀ j, 0 ≤ r.t j := fun j => chain_time_nonneg r.g _
  -- an empty start event gives nothing
  rcases Set.eq_empty_or_nonempty A' with hA0 | ⟨ω₀, hω₀⟩
  · refine ⟨∅, by simp, fun ω hω => ?_, fun a M Sc _ _ _ _ _ _ _ _ _ => ⟨∅, by simp [CondFail],
      fun ω hω => ?_⟩⟩
    · rw [hA0] at hω
      exact absurd hω (Set.notMem_empty ω)
    · rw [hA0] at hω
      exact absurd hω (Set.notMem_empty ω)
  obtain ⟨-, hlogi, hlogic, -, hEnvω₀, -⟩ := hstart ω₀ hω₀
  have hie0 : 0 ≤ ie := by
    have h := (le_max_right _ _).trans (hEnvω₀ (0, 0)).2
    rw [add_zero] at h
    exact Real.one_le_exp_iff.1 h
  -- the thresholds on `L`
  have hγcp : r.γ ≤ cp := (le_mul_of_one_le_left hγ0.le hpV1).trans hvol
  have hcpL : cp ≤ Real.exp (-L) := hcpE.trans (min_le_right _ _)
  have hLγ : L ≤ Real.log (1 / r.γ) := by
    rw [one_div, Real.log_inv]
    have h := Real.log_le_log hγ0 (hγcp.trans hcpL)
    rw [Real.log_exp] at h
    linarith
  have hL1 : 1 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hLH : Real.log (1 + Hp 0 + Hp 60 + H120p) ≤ L :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hLA : Real.log (1 + Ap) / lamA ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hLX1 : 2 + 128 * CX ^ 2 ≤ L :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hLX2 : Real.log (1 + 4 * CX ^ 2) ≤ L :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hLP1 : Real.log (1 + 16 * CXp ^ 2 / αm ^ 2) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLP2 : 2 + 2 * (4 * (3 * CXp + 2) / αm) ^ 2 ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- the rows of the times
  have hTpL : L ≤ Tp := hLγ.trans hlogi
  have hTp0 : 0 ≤ Tp := by linarith
  have hT0 : 0 ≤ TN := htN ▸ htnn N
  have hη400 : ηsrc < 1 / 400 := (le_mul_of_one_le_left hη.le (by linarith only [hCκ])).trans_lt hηC
  set sr := (3 + 100 * Cinit) * Tp with hsr
  have hsr0 : 0 ≤ sr := by positivity
  have hsrT : 3 * Tp ≤ sr := by nlinarith only [hTp0, hC]
  have hsrie : ie ≤ sr := by nlinarith only [hTp0, hie]
  have hT400 : 400 * (sr + 1) ≤ TN := by nlinarith only [hrst, hη400, hT0]
  obtain ⟨j', hj'1, hj'2, hj'N⟩ : ∃ j', sr ≤ r.t j' ∧ r.t j' ≤ sr + 1 ∧ j' ≤ N := by
    have hex : ∃ j, sr ≤ r.t j := ⟨N, by linarith⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_, Nat.find_min' hex (by linarith)⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, ht0]
      linarith
    · have hlt := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at hlt
      have h := hstep (Nat.find hex - 1)
      rw [Nat.sub_add_cancel hpos] at h
      linarith
  have hplat : ∀ j, j' ≤ j → sr ≤ r.t j := fun j hj => hj'1.trans (htmono _ _ hj)
  have hplat' : ∀ s, sr ≤ s → Real.log (1 + Hp 0 + Hp 60 + H120p) ≤ (s - Tp) / 100 ∧
      Cinit * Tp ≤ (s - Tp) / 100 ∧ Real.log (1 + Ap) ≤ lamA * (s - Tp) ∧ Tp ≤ s := by
    intro s hs
    have h1 : Cinit * Tp ≤ (s - Tp) / 100 := by nlinarith only [hs, hTp0, hC]
    have h2 : Tp ≤ (s - Tp) / 100 := by nlinarith only [hs, hTp0, hC]
    have h3 : Real.log (1 + Ap) ≤ lamA * L := by
      have := (div_le_iff₀ hlA).1 hLA
      linarith
    refine ⟨by linarith only [h2, hTpL, hLH], h1, h3.trans ?_, by linarith only [h2, hTp0]⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [h2, hTpL, hTp0]) hlA.le
  -- the schedule of the leg and its ceilings
  set sch := legSched m' δk δn Cinit (Tp) A0 Ap lamA lamOp with hsch
  set Hp' := Function.update Hp 120 H120p with hHp'
  have hHp'b : ∀ jj ∈ ({0, 60, 120} : Finset ℕ), 0 ≤ Hp' jj ∧ Hp' jj ≤ Hp 0 + Hp 60 + H120p := by
    intro jj hjj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjj
    rcases hjj with rfl | rfl | rfl
    · rw [hHp', Function.update_of_ne (by norm_num)]
      exact ⟨hHp0, by linarith⟩
    · rw [hHp', Function.update_of_ne (by norm_num)]
      exact ⟨hHp60, by linarith⟩
    · rw [hHp', Function.update_self]
      exact ⟨hH120, by linarith⟩
  have hceil : ∀ jj ∈ ({0, 60, 120} : Finset ℕ), ∀ s, sr ≤ s →
      ceilH (Hc jj) (Hp' jj) (Tp) s ≤ Hc jj + 1 := fun jj hjj s hs =>
    roundLegs_ceil_plateau (hHp'b jj hjj).1 (hHp'b jj hjj).2
      (by rw [show 1 + (Hp 0 + Hp 60 + H120p) = 1 + Hp 0 + Hp 60 + H120p by ring]
          exact (hplat' s hs).1)
  have hschA := fun s => unifLegGood_sched_A m' δk δn Cinit (Tp) A0 Ap lamA lamOp s hA0 hAp0 hlA.le
  -- the grids of the nodes
  have hell1 : ∀ j, 1 ≤ Spatial.ellAt (1 / r.γ) (r.t j) := fun j => by
    unfold Spatial.ellAt
    exact one_le_mul_of_one_le_of_one_le (by rw [le_div_iff₀ hγ0]; linarith only [hγ1])
      (Real.one_le_exp (by linarith only [htnn j]))
  choose Gs hGs using fun j => highImprove_grid l (Spatial.ellAt (1 / r.γ) (r.t j)) (hell1 j)
  have hGell : ∀ ω j, (Gs j).Comparable (1 / 2) 2 (ellOf (r.dat ω j)) := fun ω j => by
    have e : ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) :=
      Spatial.empiricalLineRun_ellOf (r.H0 ω) r.E hγ0 _
    rw [e]
    exact (hGs j).1
  -- the exponents of the envelopes and the start levels
  set i₀ := min ie ic with hi₀
  set icS := min ic (ie + Real.log 2 + r.t 0 + Real.log (1 / r.γ) + Real.log 2) with hicS
  have hi₀S : i₀ ≤ icS := le_min (min_le_right _ _) ((min_le_left _ _).trans
    (by linarith only [hlog20, htnn 0, hLγ, hL1]))
  obtain ⟨envF, henvF⟩ : ∃ f : ℕ → ℝ, f = fun j => max env (2 * Real.exp
      (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ) +
        CX * (1 + Real.log (2 + (r.t j - r.t 0))))) := ⟨_, rfl⟩
  have hc0 : ∀ j, 0 ≤ CX * (1 + Real.log (2 + (r.t j - r.t 0))) := fun j =>
    mul_nonneg hCX.le (by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 + (r.t j - r.t 0) by
      linarith only [htmono 0 j (Nat.zero_le j)])])
  -- the four stops of the leg
  have hmAG := unifLegGood_aliveGuard_meas r gp aH Ng _ AF D hRp
  have hmEV0 := fun j => unifLegGood_envLe_meas r gp aH Ng _ AF D hRp j
    (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ))
    (CX * (1 + Real.log (2 + (r.t j - r.t 0))))
  have hmNT := fun j => unifLegGood_nt_meas r gp aH Ng _ AF D hRp j sch (Gs j) {0, 60, 120}
    (fun jj => ceilH (Hc jj) (Hp' jj) (Tp) (r.t j))
  have hmEV1 := fun j => roundLegs_ev1_meas r gp aH Ng _ AF D hRp j j'
    (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) + (r.t j - r.t j') * Real.sqrt r.γ))
    (CX * (1 + Real.log (2 + (r.t j - r.t j'))))
  obtain ⟨τa, hτaS, hτaA, hτaQ, hτaN⟩ := unifLegGood_stop r (fun j ω => (r.st ω j).1 = true ∧
    (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) (N + 1) hmAG hNn fun j ω h => h
  obtain ⟨τ1, hτ1S, hτ1A, hτ1Q, hτ1N⟩ := unifLegGood_stop r (fun j ω => ((r.st ω j).1 = true ∧
    (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧ Trk j ω ∧ EnvLe (r.dat ω j)
      (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t 0))))) (N + 1)
    (fun j => (hmAG j).inter ((hTrkm j).inter (hmEV0 j))) hNn fun j ω h => h.1
  obtain ⟨τ2, hτ2S, hτ2A, hτ2Q, hτ2N⟩ := unifLegGood_stop r (fun j ω => ((r.st ω j).1 = true ∧
    (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧ Trk j ω ∧ EnvLe (r.dat ω j)
      (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t 0)))) ∧
    ((∀ jj ∈ ({0, 60, 120} : Finset ℕ), (r.dat ω j).J jj ≤ ceilH (Hc jj) (Hp' jj) (Tp) (r.t j)) ∧
      MatrixBounds sch (r.dat ω j) (r.t j) (Gs j))) (N + 1)
    (fun j => (hmAG j).inter ((hTrkm j).inter ((hmEV0 j).inter (hmNT j)))) hNn fun j ω h => h.1
  obtain ⟨τ4, hτ4S, hτ4A, hτ4Q, hτ4N⟩ := unifLegGood_stop r (fun j ω => ((r.st ω j).1 = true ∧
    (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧ Trk j ω ∧ EnvLe (r.dat ω j)
      (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t 0)))) ∧
    ((∀ jj ∈ ({0, 60, 120} : Finset ℕ), (r.dat ω j).J jj ≤ ceilH (Hc jj) (Hp' jj) (Tp) (r.t j)) ∧
      MatrixBounds sch (r.dat ω j) (r.t j) (Gs j)) ∧
    (j' ≤ j → EnvLe (r.dat ω j)
      (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) + (r.t j - r.t j') * Real.sqrt r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t j')))))) (N + 1)
    (fun j => (hmAG j).inter ((hTrkm j).inter ((hmEV0 j).inter ((hmNT j).inter (hmEV1 j)))))
    hNn fun j ω h => h.1
  -- the bounds of the suppliers on events of the past
  have hA'j : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] A' := fun j =>
    gridPast_mono (Nat.le_add_right _ _) _ hA'k
  have hvolX : ∀ cv, cp ≤ cv → pVol l ≤ cv / r.γ := fun cv h => by
    rw [le_div_iff₀ hγ0]
    exact hvol.trans h
  have hcpR : cp ≤ cvR :=
    hcpE.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hcpE' : cp ≤ cvE :=
    hcpE.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hcprs : cp ≤ cvrs :=
    hcpE.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcpsp : cp ≤ cvsp :=
    hcpE.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hN0R : RunHyps r gp aH Ng N0R AF D := roundLegs_runHyps_mono hRp
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hN0E : RunHyps r gp aH Ng N0E AF D := roundLegs_runHyps_mono hRp
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hN0rs : RunHyps r gp aH Ng N0rs AF D := roundLegs_runHyps_mono hRp
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hN0sp : RunHyps r gp aH Ng N0sp AF D := roundLegs_runHyps_mono hRp
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  -- (10.26) from the start of the leg
  have hE0pre : ∀ ω ∈ A' ∩ {ω | 0 < τa ω}, 0 < τa ω ∧
      ∀ x, max ‖(r.dat ω 0).ν x‖ (1 / (r.dat ω 0).y x) ≤ Real.exp i₀ := by
    intro ω hω
    refine ⟨hω.2, fun x => ?_⟩
    obtain ⟨-, -, -, hcap, -, hmx⟩ := hstart ω hω.1
    have hy := (unifLegGood_guard_pos r hBase hγ0 ω 0 (hτaQ ω 0 hω.2).2).1 x
    rw [Real.exp_monotone.map_min]
    refine le_min (hmx x) ((max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (norm_nonneg _))).trans ?_)
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
  have hCE0 := HE2 l n Ωs P r Ng τa 0 i₀ (A' ∩ {ω | 0 < τa ω}) hN0E (hvolX cvE hcpE') hτaS hτaA
    (hA'k.inter (unifLegGood_lt_meas r hτaS 0)) hE0pre
  -- the leg recovery
  have hR1node : ∀ ω ∈ A', NodeTests sch (r.dat ω 0) (Tp) (Tp) (Gs 0) C₀ {0, 60, 120} Hc Hp'
        (envF 0) ∧
      (∀ j ∈ ({0, 60, 120} : Finset ℕ), (r.dat ω 0).J j ≤ ceilH (Hc j) (Hp' j) (Tp) (Tp) / 4) ∧
      (∀ mm ∈ ({m', 4 * m'} : Finset ℕ),
        sch.dw mm (Tp) ^ (4 * mm) * (r.dat ω 0).J (2 * mm) ≤ 1 / 10 ^ 12) ∧
      InitCells sch (r.dat ω 0) (Tp) (Gs 0) Cin := by
    intro ω hω
    obtain ⟨hNT, h2, h3, h4⟩ := (hstart ω hω).1 (Gs 0) (ht0 ▸ (hGs 0).1) (hGs 0).2
    refine ⟨⟨hNT.1, hNT.2.1, hNT.2.2.1, fun a => (hNT.2.2.2 a).trans ?_⟩, h2, h3, h4⟩
    rw [henvF]
    exact le_max_left _ _
  have hR1path : ∀ ω ∈ A', ∀ j < τ1 ω, LegComp (r.dat ω j) (Spatial.ellAt (1 / r.γ) (r.t j))
      (Gs j) κm κp mlo mhi b B Cε Rst W ∧
        ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ envF j := by
    intro ω _ j hj
    obtain ⟨-, htr, hev⟩ := hτ1Q ω j hj
    refine ⟨hTrk ω j htr (Gs j) (hGs j).1, fun a => ?_⟩
    rw [henvF]
    exact (roundLegs_envLe_field hev (hc0 j) a).trans (le_max_right _ _)
  have hCR1 := HR7 l n Ωs P r Ng (Tp) τ1 Gs envF A' hN0R (hvolX cvR hcpR) hτ1S hτ1A ht0 hlogi hGs
    hDj hA'k hR1node hR1path
  -- the site pairs from the start of the leg
  have hSPpre : ∀ ω ∈ A' ∩ {ω | 0 < τ2 ω}, 0 < τ2 ω ∧ LogCapLe (r.dat ω 0) icS := by
    intro ω hω
    refine ⟨hω.2, ?_⟩
    obtain ⟨-, -, -, hcap, -, hmx⟩ := hstart ω hω.1
    have hy := (unifLegGood_guard_pos r hBase hγ0 ω 0 (hτ2Q ω 0 hω.2).1.2).1
    refine roundLegs_logCap_min hcap (roundLegs_start (r.H0 ω) r.E r.γ (r.t 0) (ie + Real.log 2)
      (r.st ω 0).2 (hBase.2 ω) hγ0 (by linarith only [hie0, hlog20])
      (by linarith only [htnn 0, hLγ, hL1]) hy fun a => ?_)
    have h := hmx a
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    have h1 : ‖(r.dat ω 0).ν a‖ ≤ Real.exp ie := (le_max_left _ _).trans h
    have h2 : 1 / (r.dat ω 0).y a ≤ Real.exp ie := (le_max_right _ _).trans h
    change ‖(r.dat ω 0).ν a‖ + 1 / (r.dat ω 0).y a ≤ Real.exp ie * 2
    linarith
  have hSPpath : ∀ ω j, 0 ≤ j → j < τ2 ω → (Gs j).Comparable (1 / 2) 2 (ellOf (r.dat ω j)) ∧
      (r.dat ω j).J 0 ≤ Hc 0 + Hp 0 ∧ (r.dat ω j).J 60 ≤ Hc 60 + Hp 60 ∧
      (r.dat ω j).J 120 ≤ Hc 120 + H120p ∧ (r.dat ω j).J (2 * sclt.k) ≤ Cksp ∧
      MatrixBounds sclt (r.dat ω j) (r.t j) (Gs j) ∧
      EnvLe (r.dat ω j) (icS + CX * (Real.sqrt (1 + (r.t j - r.t 0)) +
        (r.t j - r.t 0) * Real.sqrt r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t 0)))) := by
    intro ω j _ hj
    obtain ⟨hAG, -, hev, hJ, hMB⟩ := hτ2Q ω j hj
    have hc := (unifLegGood_guard_pos r hBase hγ0 ω j hAG.2).2.1
    have hij : Tp ≤ r.t j := ht0 ▸ htmono 0 j (Nat.zero_le j)
    have hJc : ∀ jj ∈ ({0, 60, 120} : Finset ℕ), (r.dat ω j).J jj ≤ Hc jj + Hp' jj :=
      fun jj hjj => (hJ jj hjj).trans (roundLegs_ceil_le (hHp'b jj hjj).1 hij)
    have hdk : sch.dw m' (r.t j) = δk := by
      change (if m' = m' then δk else dWeight δn Cinit (Tp) (r.t j)) = δk
      simp
    refine ⟨hGell ω j, ?_, ?_, ?_, ?_, ?_,
      roundLegs_envLe_mono hev (by linarith only [hi₀S]) (by linarith only [hi₀S])⟩
    · have h := hJc 0 (by simp)
      rwa [hHp', Function.update_of_ne (by norm_num)] at h
    · have h := hJc 60 (by simp)
      rwa [hHp', Function.update_of_ne (by norm_num)] at h
    · have h := hJc 120 (by simp)
      rwa [hHp', Function.update_self] at h
    · have h := hMB.1 m' (by simp [hsch, legSched])
      rw [hdk] at h
      change (r.dat ω j).J (2 * m') ≤ 4 / δk ^ (4 * m')
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, mul_comm (δk ^ (4 * m')) ((r.dat ω j).J (2 * m'))]
    · exact unifLegGood_mb_mono sch sclt _ hc (r.t j) (r.t j) (Gs j)
        (show ({m'} : Finset ℕ) ⊆ {m', 4 * m'} from Finset.singleton_subset_iff.2 (by simp))
        (fun mm hmm => by rw [Finset.mem_singleton.1 hmm, hdk]) hl0.le le_rfl
        (hschA (r.t j)).1 (hschA (r.t j)).2 hMB
  have hCSP := HSP2 l n Ωs P r Ng τ2 0 icS Gs (A' ∩ {ω | 0 < τ2 ω}) hN0sp (hvolX cvsp hcpsp)
    hτ2S hτ2A (le_min hlogic (by linarith only [hie0, hlog20, htnn 0]))
    (hA'k.inter (unifLegGood_lt_meas r hτ2S 0)) hSPpre hSPpath
  -- (10.26) from the plateau start `j′`
  have hE1pre : ∀ ω ∈ A' ∩ {ω | j' < τ2 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0},
      j' < τ2 ω ∧ ∀ x, max ‖(r.dat ω j').ν x‖ (1 / (r.dat ω j').y x) ≤ Real.exp (2 * r.t j') := by
    intro ω hω
    refine ⟨hω.1.2, fun x => max_le ?_ ((le_max_right _ _).trans (hω.2 x).1)⟩
    have h := (hω.2 x).2
    rw [add_zero] at h
    exact (le_max_left _ _).trans h
  have hCE1 := HE2 l n Ωs P r Ng τ2 j' (2 * r.t j')
    (A' ∩ {ω | j' < τ2 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) hN0E (hvolX cvE hcpE') hτ2S
    hτ2A (((hA'j j').inter (unifLegGood_lt_meas r hτ2S j')).inter
      (unifLegGood_envLe_meas r gp aH Ng _ AF D hRp j' _ _)) hE1pre
  -- the sources on the plateau, for the selections and the singletons
  have hsel := uniform_compSel (gridPast r.k₀) nc cmp sup rk ((1 / r.γ) ^ cK) TN hcomp hord hsep
  have hrank : ∀ M : Matrix (Site l) (Site l) ℂ, M.rank ≤ rk →
      (M.rank : ℝ) + 1 ≤ a0rs / r.γ := fun M hM => by
    rw [le_div_iff₀ hγ0]
    have h : (M.rank : ℝ) ≤ rk := by exact_mod_cast hM
    nlinarith only [h, hrk, ha0E, hγ0]
  have hSpath : ∀ ω j, j' ≤ j → j < τ4 ω → (Gs j).Comparable (1 / 2) 2 (ellOf (r.dat ω j)) ∧
      (r.dat ω j).J 0 ≤ Hc 0 + 1 ∧ (r.dat ω j).J 60 ≤ Hc 60 + 1 ∧
      (r.dat ω j).J 120 ≤ Hc 120 + 1 ∧ (r.dat ω j).J (2 * (4 * m')) ≤ Ckrs ∧
      MatrixBounds sc' (r.dat ω j) (r.t j) (Gs j) ∧
      EnvLe (r.dat ω j) (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) +
        (r.t j - r.t j') * Real.sqrt r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t j')))) := by
    intro ω j hj'j hj
    obtain ⟨hAG, -, -, ⟨hJ, hMB⟩, hev1⟩ := hτ4Q ω j hj
    have hc := (unifLegGood_guard_pos r hBase hγ0 ω j hAG.2).2.1
    have hs := hplat j hj'j
    obtain ⟨-, hCi, hAi, hij⟩ := hplat' (r.t j) hs
    have hd4 : sch.dw (4 * m') (r.t j) = δn := by
      change (if 4 * m' = m' then δk else dWeight δn Cinit (Tp) (r.t j)) = δn
      simp only [show ¬(4 * m' = m') by omega, ↓reduceIte]
      exact unifLegGood_dWeight_plat hδn1 hCi
    have hAp := unifLegGood_sched_A_plat m' δk δn Cinit (Tp) A0 Ap lamA lamOp (r.t j) hAp0 hij hAi
    refine ⟨hGell ω j, (hJ 0 (by simp)).trans (hceil 0 (by simp) _ hs),
      (hJ 60 (by simp)).trans (hceil 60 (by simp) _ hs),
      (hJ 120 (by simp)).trans (hceil 120 (by simp) _ hs), ?_, ?_, hev1 hj'j⟩
    · have h := hMB.1 (4 * m') (by simp [hsch, legSched])
      rw [hd4] at h
      rw [hCkrs, le_div_iff₀ (by positivity), show 16 * m' = 4 * (4 * m') by ring]
      linarith only [h, mul_comm (δn ^ (4 * (4 * m'))) ((r.dat ω j).J (2 * (4 * m')))]
    · exact unifLegGood_mb_mono sch sc' _ hc (r.t j) (r.t j) (Gs j)
        (show ({4 * m'} : Finset ℕ) ⊆ {m', 4 * m'} from Finset.singleton_subset_iff.2 (by simp))
        (fun mm hmm => by rw [Finset.mem_singleton.1 hmm, hd4]) hl0.le le_rfl
        (hschA (r.t j)).1 hAp hMB
  have hmAsrc : MeasurableSet[gridPast (r.k₀ + j')]
      (A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) :=
    ((hA'j j').inter (unifLegGood_lt_meas r hτ4S j')).inter
      (unifLegGood_envLe_meas r gp aH Ng _ AF D hRp j' _ _)
  have hSpre : ∀ ω ∈ A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0},
      j' < τ4 ω ∧ EnvLe (r.dat ω j') (2 * r.t j') 0 := fun ω hω => ⟨hω.1.2, hω.2⟩
  have h203 : 203 * Tp ≤ r.t j' := by nlinarith only [hj'1, hTp0, hC, hsr]
  have hselm : ∀ y, Measurable[gridPast (r.k₀ + j')]
      (compSel nc cmp y) := fun y =>
    (hsel.1 y).mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl
  have hCS := fun y x => HS5 l n Ωs P r Ng τ4 j' (Tp) (1 / 100) Gs
    (compSel nc cmp y) x
    (A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) hN0rs (hvolX cvrs hcprs)
    hτ4S hτ4A (by norm_num) le_rfl h203 hlogi (hselm y)
    (fun ω => hrank _ (hsel.2.2.2.1 y ω)) hmAsrc hSpre hSpath
  have hCS0 := fun x => HS5 l n Ωs P r Ng τ4 j' (Tp) (1 / 100) Gs
    (fun _ => (0 : Matrix (Site l) (Site l) ℂ)) x
    (A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) hN0rs (hvolX cvrs hcprs)
    hτ4S hτ4A (by norm_num) le_rfl h203 hlogi measurable_const
    (fun ω => hrank 0 (by simp)) hmAsrc hSpre hSpath
  -- the deterministic rows at the plateau start and at the incoming trace
  have hd4 : ∀ s, sr ≤ s → sch.dw (4 * m') s = δn := fun s hs => by
    change (if 4 * m' = m' then δk else dWeight δn Cinit (Tp) s) = δn
    simp only [show ¬(4 * m' = m') by omega, ↓reduceIte]
    exact unifLegGood_dWeight_plat hδn1 (hplat' s hs).2.1
  have hAplat : ∀ s, sr ≤ s → sch.A s ≤ A0 + 1 := fun s hs =>
    unifLegGood_sched_A_plat m' δk δn Cinit (Tp) A0 Ap lamA lamOp s hAp0 (hplat' s hs).2.2.2
      (hplat' s hs).2.2.1
  have hγX : 2 * CX * Real.sqrt r.γ ≤ 1 := roundLegs_sqrt_gamma hγ0
    (by rw [show (2 * CX) ^ 2 = 4 * CX ^ 2 by ring]; linarith only [hLX2, hLγ])
  have hrowE := roundLegs_row_env (t := r.t j') (Δ := r.t j' - r.t 0) (i₀ := i₀) hCX hγX
    (by linarith only [hj'1, hsrT, hTpL, hL1]) (by linarith only [hj'1, hsrT, hTpL, hLX1, hTp0])
    (by linarith only [htmono 0 j' (Nat.zero_le _)]) (by linarith only [htnn 0])
    (by linarith only [min_le_left ie ic, hsrie, hj'1])
  have hR3a : i₀ + CX * (Real.sqrt (1 + (r.t j' - r.t 0)) + (r.t j' - r.t 0) * Real.sqrt r.γ) ≤
      2 * r.t j' := by linarith only [hrowE, hc0 j']
  have hR3b : i₀ + CX * (Real.sqrt (1 + (r.t j' - r.t 0)) + (r.t j' - r.t 0) * Real.sqrt r.γ) +
      CX * (1 + Real.log (2 + (r.t j' - r.t 0))) ≤ 2 * r.t j' + 0 := by linarith only [hrowE]
  have hαm1 : αm ≤ αret := min_le_left _ _
  have hαm2 : αm ≤ 1 := min_le_right _ _
  have hγP : 4 * CXp * Real.sqrt r.γ ≤ αm := by
    have h := roundLegs_sqrt_gamma (K := 4 * CXp / αm) hγ0
      (by rw [show (4 * CXp / αm) ^ 2 = 16 * CXp ^ 2 / αm ^ 2 by ring]; linarith only [hLP1, hLγ])
    rwa [div_mul_eq_mul_div, div_le_one hαm0] at h
  have hTL : L ≤ TN := by linarith only [hT400, hsr0, hsrT, hTpL]
  have hTN1 : r.t N ≤ TN := htN.le
  have hrowC := roundLegs_row_cap (T := TN) (Δ := r.t N - r.t 0) hCXp hαm0 hγP
    (by linarith only [hTL, hLP2, sq_nonneg (4 * (3 * CXp + 2) / αm)])
    (by linarith only [hTL, hLP2]) (by linarith only [htmono 0 N (Nat.zero_le _)])
    (by linarith only [hTN1, htnn 0])
  set tcap := 35 * (1 + icS) + CXp * (Real.sqrt (1 + (r.t N - r.t 0)) +
    (r.t N - r.t 0) * Real.sqrt r.γ + Real.log (2 + (r.t N - r.t 0))) with htcap
  have hαT : αm * TN / 2 ≤ αret * TN / 2 := by nlinarith only [hαm1, hT0]
  have hαT1 : αm * TN / 2 ≤ TN / 2 := by nlinarith only [hαm2, hT0]
  have hicS2 : icS ≤ sr + 2 := (min_le_right _ _).trans
    (by linarith only [hie, ht0, hLγ, hlogi, hlog2, hsr, hTp0])
  have hcapRow : tcap + 2 * Real.log 2 ≤ αret * TN := by
    have hm : icS ≤ ic := min_le_left _ _
    have h35 : 35 * (1 + icS) ≤ 35 * (1 + ic) := by linarith only [hm]
    linarith only [hrowC, hαT, h35, hic]
  have hcapV : tcap ≤ pVol l := by
    linarith only [hrowC, hαT1, hicS2, hT400, hTvol, hlog20, hsr0, htcap]
  have hregRow := roundLegs_row_reg (t'' := r.t N) hCκ hη hηC hsr0 hj'2 hrst hCκT
    (by linarith only [htN]) hγ1
  have hplatN := hplat N hj'N
  -- the union bound
  have hcf : ∀ {A bad : Set (GridSpace (Site l) n Ωs)}, A ⊆ A' →
      CondFail l (gridMeasure P) A bad D →
        gridMeasure P (A ∩ bad) ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P A' :=
    fun hA h => h.trans (by gcongr)
  have hsubS : A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0} ⊆ A' :=
    Set.inter_subset_left.trans Set.inter_subset_left
  have hcardV : ((Fintype.card (Site l) : ENNReal) ^ 2 + Fintype.card (Site l) + 4) *
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P A' =
      ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) * ((l : ℝ) ^ 2) ^ (-D)) *
        gridMeasure P A' := by
    have hcard : (Fintype.card (Site l) : ENNReal) = ENNReal.ofReal ((l : ℝ) ^ 2) := by
      rw [show ((l : ℝ)) ^ 2 = ((l * l : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast,
        Fintype.card_prod, ZMod.card]
    rw [hcard, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), show (4 : ENNReal) = ENNReal.ofReal 4 by simp,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have key := fun B hB => (roundLegs_sum_bound (gridMeasure P) A' B _ _ _ _ _ _ _
    (hcf Set.inter_subset_left hCE0) (hcf subset_rfl hCR1) (hcf Set.inter_subset_left hCSP)
    (hcf (Set.inter_subset_left.trans Set.inter_subset_left) hCE1)
    (fun yx => hcf hsubS (hCS yx.1 yx.2)) (fun x => hcf hsubS (hCS0 x)) hB).trans hcardV.le
  -- off the `V² + V + 4` events the node estimates hold up to `N`
  obtain ⟨Rec, hRm, hRs⟩ : ∃ Rec : Set (GridSpace (Site l) n Ωs), gridMeasure P (A' ∩ Rec) ≤
      ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) * ((l : ℝ) ^ 2) ^ (-D)) *
        gridMeasure P A' ∧
      ∀ ω ∈ A', ω ∉ Rec → (∀ j ≤ N, (r.st ω j).1 = true ∧
        (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) → (∀ j ≤ N, Trk j ω) →
        (∀ j ≤ N, NodeTests sch (r.dat ω j) (r.t j) Tp (Gs j) C₀ {0, 60, 120} Hc Hp' (envF j)) ∧
        (∀ j ≤ N, LogCapLe (r.dat ω j) (35 * (1 + icS) + CXp * (Real.sqrt (1 + (r.t j - r.t 0)) +
          (r.t j - r.t 0) * Real.sqrt r.γ + Real.log (2 + (r.t j - r.t 0))))) ∧
        ω ∈ A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0} ∧ N < τ4 ω ∧
        (∀ y x, SourceBoundOn (r.dat ω N) (srcSpace (compSel nc cmp y ω) x)
          (kappaRegL Cκ (r.t j') (1 / 100) (r.t N) * r.γ) (m' + 10) Srs) ∧
        ∀ x, SourceBoundOn (r.dat ω N) (srcSpace 0 x)
          (kappaRegL Cκ (r.t j') (1 / 100) (r.t N) * r.γ) (m' + 10) Srs := by
    refine ⟨_, key _ Set.inter_subset_right, fun ω hωA hcon hal htrk => ?_⟩
    have hn0 : ∀ {S S' : Set (GridSpace (Site l) n Ωs)}, ω ∉ S ∪ S' → ω ∉ S ∧ ω ∉ S' :=
      fun h => ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
    obtain ⟨hc', hcx⟩ := hn0 hcon
    obtain ⟨hc', hcy⟩ := hn0 hc'
    obtain ⟨hc', hc3⟩ := hn0 hc'
    obtain ⟨hc', hc2⟩ := hn0 hc'
    obtain ⟨hc0', hc1⟩ := hn0 hc'
    have hτa : τa ω = N + 1 := hτaN ω fun j hj => hal j (by omega)
    have hEV0 : ∀ j ≤ N, EnvLe (r.dat ω j)
        (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ))
        (CX * (1 + Real.log (2 + (r.t j - r.t 0)))) := by
      intro j hj
      by_contra hb
      exact hc0' ⟨⟨hωA, show 0 < τa ω by omega⟩, j, Nat.zero_le j, by omega, hb⟩
    have hτ1 : τ1 ω = N + 1 := hτ1N ω fun j hj =>
      ⟨hal j (by omega), htrk j (by omega), hEV0 j (by omega)⟩
    have hNTs : ∀ j ≤ N, NodeTests sch (r.dat ω j) (r.t j) Tp (Gs j) C₀ {0, 60, 120} Hc Hp'
        (envF j) := by
      intro j hj
      by_contra hb
      exact hc1 ⟨hωA, j, by omega, hb⟩
    have hτ2 : τ2 ω = N + 1 := hτ2N ω fun j hj => ⟨hal j (by omega), htrk j (by omega),
      hEV0 j (by omega), (hNTs j (by omega)).1, (hNTs j (by omega)).2.1⟩
    have hR3 : EnvLe (r.dat ω j') (2 * r.t j') 0 :=
      roundLegs_envLe_mono (hEV0 j' (by omega)) hR3a hR3b
    have hEV1 : ∀ j, j' ≤ j → j ≤ N → EnvLe (r.dat ω j)
        (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) +
          (r.t j - r.t j') * Real.sqrt r.γ))
        (CX * (1 + Real.log (2 + (r.t j - r.t j')))) := by
      intro j hj'j hj
      by_contra hb
      exact hc3 ⟨⟨⟨hωA, show j' < τ2 ω by omega⟩, hR3⟩, j, hj'j, by omega, hb⟩
    have hτ4 : τ4 ω = N + 1 := hτ4N ω fun j hj => ⟨hal j (by omega), htrk j (by omega),
      hEV0 j (by omega), ⟨(hNTs j (by omega)).1, (hNTs j (by omega)).2.1⟩,
      fun h => hEV1 j h (by omega)⟩
    have hAsrc : ω ∈ A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0} :=
      ⟨⟨hωA, show j' < τ4 ω by omega⟩, hR3⟩
    refine ⟨hNTs, fun j hj => ?_, hAsrc, by omega, fun y x => ?_, fun x => ?_⟩
    · by_contra hb
      exact hc2 ⟨⟨hωA, show 0 < τ2 ω by omega⟩, j, Nat.zero_le _, by omega, hb⟩
    · by_contra hb
      exact hcy (Set.mem_iUnion.2 ⟨(y, x), hAsrc, N, hj'N, by omega, hb⟩)
    · by_contra hb
      exact hcx (Set.mem_iUnion.2 ⟨x, hAsrc, N, hj'N, by omega, hb⟩)
  refine ⟨Rec, hRm, fun ω hωA hcon hal htrk => ?_,
    fun a M Sc hs1 hs2 hs3 hs4 hs5 hMa hMl hScm hcl => ?_⟩
  · -- the estimates at `N`
    obtain ⟨hNTs, hcaps, -, -, hSB, hSB0⟩ := hRs ω hωA hcon hal htrk
    have hcapN : LogCapLe (r.dat ω N) tcap := hcaps N le_rfl
    obtain ⟨-, hcN, hhN, hMC⟩ := unifLegGood_guard_pos r hBase hγ0 ω N (hal N le_rfl).2
    have hNT := hNTs N le_rfl
    have hsrcN : ∀ V, SourceBoundOn (r.dat ω N) V
        (kappaRegL Cκ (r.t j') (1 / 100) (r.t N) * r.γ) (m' + 10) Srs →
        SourceBoundOn (r.dat ω N) V (Real.exp (-(TN / 200))) (m' + 10)
          (fun j => 2 * (Srs j + SfR j)) := fun V h =>
      roundLegs_src_mono h hregRow (fun j => by linarith only [hS1 j])
        fun j => by linarith only [hS1 j, hSf1 j]
    refine ⟨roundLegs_logCap_mono hcapN (by linarith only [hcapRow, hlog20]), fun x x' z => ?_, ?_,
      ?_, fun c hc x => ?_, fun x => hsrcN _ (hSB0 x)⟩
    · have h := hcapN x x' z
      have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans h)
      have h2 := (le_max_right _ _).trans ((le_max_right _ _).trans h)
      have h3 := Real.exp_le_exp.2 (show tcap + Real.log 2 ≤ αret * TN by
        linarith only [hcapRow, hlog20])
      rw [Real.exp_add, Real.exp_log two_pos] at h3
      linarith only [h1, h2, h3]
    · have h0 := (hNT.1 0 (by simp)).trans (roundLegs_ceil_le (hHp'b 0 (by simp)).1
        (by linarith only [hplatN, hsrT, hTp0]))
      have h1 := hNT.2.1.1 (4 * m') (by simp [hsch, legSched])
      rw [hd4 _ hplatN] at h1
      have h2 : (r.dat ω N).J (2 * (4 * m')) ≤ Ckrs := by
        rw [hCkrs, le_div_iff₀ (by positivity), show 16 * m' = 4 * (4 * m') by ring]
        linarith only [h1, mul_comm (δn ^ (4 * (4 * m'))) ((r.dat ω N).J (2 * (4 * m')))]
      have h3 : Hp' 0 = Hp 0 := by rw [hHp', Function.update_of_ne (by norm_num)]
      rw [h3] at h0
      linarith only [h0, h2, hHn']
    · have hLT := roundLegs_lt_half sch ⟨4 * m', {4 * m'}, fun _ _ => δn, fun _ => A0 + 1,
        2 * lamOp⟩ _ hcN (r.t N) (r.t N) C₀
        (show ({4 * m'} : Finset ℕ) ⊆ {m', 4 * m'} from Finset.singleton_subset_iff.2 (by simp))
        (fun mm hmm => by rw [Finset.mem_singleton.1 hmm, hd4 _ hplatN]) hl0.le rfl
        (hschA _).1 (hAplat _ hplatN) hNT.2.2.1
      have hMC' : MassCap (r.dat ω N) gp.KV := hgpr ▸ hMC
      have hell : ellOf (r.dat ω N) = Spatial.ellAt (1 / r.γ) TN := by
        rw [← htN]
        exact Spatial.empiricalLineRun_ellOf (r.H0 ω) r.E hγ0 _
      exact roundLegs_cellWeighted_mono hcN (HC l ⟨4 * m', {4 * m'}, fun _ _ => δn, fun _ => A0 + 1,
        2 * lamOp⟩ (r.dat ω N) (r.t N) cg rfl (fun _ => rfl) rfl
        (by simp only; linarith only [hA0]) le_rfl hhN hcN (by rw [hell]; exact hcg) hMC' hLT)
        (le_max_left _ _)
    · refine hsrcN _ ?_
      dsimp only
      by_cases h0 : cmp c ω = 0
      · rw [h0]
        exact hSB0 x
      · obtain ⟨y, hy⟩ := hsel.2.2.2.2 ω c hc h0
        rw [← hy]
        exact hSB y x
  · -- the sources of the clusters
    have hsM : ∀ c, SetMeas (r.k₀ + j') (Sc c) := fun c U =>
      gridPast_mono (Nat.le_add_right _ _) _ (hScm c U)
    have h203' : 203 * Real.log (1 / r.γ) ≤ r.t j' := by linarith only [h203, hlogi]
    have hC := HC5 l n Ωs P r Ng τ4 j' N Gs
      (A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) a M Sc
      ⟨roundLegs_runHyps_mono hRp (le_max_right _ _), hvolX cvc hcpc, hτ4S, hτ4A, h203', hmAsrc,
        hSpre, hSpath⟩ ⟨hj'N, hs1, hs2, by rw [htN]; exact hs3, by
          rw [htN]; exact hj'2.trans hs4⟩ hMa hMl hsM
      (fun ω hω => by rw [htN]; exact hcl ω (hsubS hω))
    refine ⟨_, (measure_mono Set.inter_subset_right).trans (hcf hsubS hC),
      fun ω hωA hcon hbad hal htrk => ?_⟩
    obtain ⟨-, hcaps, hAsrc, hN4, -, -⟩ := hRs ω hωA hcon hal htrk
    by_contra hb
    refine hbad ⟨hAsrc, hN4, fun j hj _ => ?_, fun h => hb ?_⟩
    · rw [htN]
      refine roundLegs_logCap_mono (hcaps j hj) (le_trans ?_ hs5)
      have hΔ0 : 0 ≤ r.t j - r.t 0 := by linarith only [htmono 0 j (Nat.zero_le _)]
      have hΔ : r.t j - r.t 0 ≤ TN := by linarith only [htmono j N hj, htN, htnn 0]
      have h1 : icS ≤ ic := min_le_left _ _
      have h2 : Real.sqrt (1 + (r.t j - r.t 0)) ≤ Real.sqrt (1 + TN) :=
        Real.sqrt_le_sqrt (by linarith only [hΔ])
      have h3 : (r.t j - r.t 0) * Real.sqrt r.γ ≤ TN * Real.sqrt r.γ :=
        mul_le_mul_of_nonneg_right hΔ (Real.sqrt_nonneg _)
      have h4 : Real.log (2 + (r.t j - r.t 0)) ≤ Real.log (2 + TN) :=
        Real.log_le_log (by linarith only [hΔ0]) (by linarith only [hΔ])
      have h5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2 h3) h4) hCXp.le
      linarith only [h1, h5]
    · rw [htN] at h
      exact ⟨fun x => roundLegs_src_mono (h.1 x) le_rfl (fun j => by linarith only [hSf1 j])
        fun j => by linarith only [hS1 j, hSf1 j], h.2⟩

end Anderson2D.Trans
