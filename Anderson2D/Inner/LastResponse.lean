module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Resp.Sources

/-!
# The response at the last time

The source bounds with regularizer and the singular values for every last component, §33.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-- The source bounds of §30 after the choice of the ceilings `S`. -/
def SourcesAt (gp : GuardPar) (aH D CX K0 K60 K120 θ δ Ck κm κp : ℝ) (sc : Schedule) (Amin : ℝ)
    (m₀ : ℕ) (S : ℕ → ℝ) : Prop :=
  ∃ a1 cs' η Ca amax cvol : ℝ, 0 < a1 ∧ 0 < cs' ∧ cs' ≤ 1 ∧ 0 < η ∧ 1 ≤ Ca ∧ 0 < amax ∧
      amax ≤ 1 ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' jT : ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (a : ℝ) (M : ℕ)
      (Sc : Fin M → GridSpace (Site l) n Ωs → Finset (Site l)),
      RunInput ⟨gp, aH, CX, K0, K60, K120, κm, κp, sc, δ, Amin, Ck⟩ D cvol Ng N0 AF r τ j' Gs A →
      ScaleOK r j' jT a η Ca amax → (M : ℝ) * a ≤ a1 → (M : ℝ) ≤ (l : ℝ) ^ 2 →
      (∀ c, SetMeas (r.k₀ + j') (Sc c)) →
      (∀ ω ∈ A, ClusterOK r.γ (r.t jT) a η fun c => Sc c ω) →
      CondFail l (gridMeasure P) A {ω | jT < τ ω ∧ CapOn r ω jT θ (η * a * r.t jT) ∧
        ¬ ((∀ x, SourceBoundOn (r.dat ω jT)
            (srcSpace (projOn (Finset.univ.biUnion fun c => Sc c ω)) x)
            (Real.exp (-(cs' * a * r.t jT))) m₀ S) ∧
          ∀ c, SingLe (r.dat ω jT) (Sc c ω) ⌊a / r.γ⌋₊
            (Real.exp (-(10 * cs' * a * r.t jT))))} D

/-! ### Scales -/

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem lastResponse_dPow_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- A constant multiple of `1 + log M` is eventually at most `M^r`, `r > 0`. -/
private theorem lastResponse_log_le {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    ∀ᶠ M in atTop, c * (1 + Real.log M) ≤ M ^ r := by
  have hK : (0 : ℝ) < 2 * c + 1 := by linarith
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with M hM h1 hΛ
  have hpow : 0 ≤ M ^ r := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hpow, one_div, inv_mul_eq_div,
    le_div_iff₀ hK] at hM
  nlinarith

/-- The scale rows of the last leg: the number of parts, `a_*`, `a_*²T`, and the start of the leg,
the logarithm, `√T` and `T/√K` against `a_*T`. -/
private theorem lastResponse_rows {C₁ Rs C ε : ℝ} (hC₁ : 0 < C₁) (hRs : 1 < Rs) (hC : 0 < C)
    (hε : 0 < ε) : ∀ᶠ M in atTop, 1 ≤ M ∧ 1 ≤ Real.log M ∧ 2 ≤ cenJ C₁ Rs M ∧
      dPow M (73 / 1000000) * aStar M ≤ ε ∧ dPow M (73 / 1000000) ≤ M ∧
      1 ≤ dPow M (73 / 1000000) ∧ 0 < aStar M ∧ aStar M ≤ 1 ∧ aStar M ≤ ε ∧ 0 < lastTime M ∧
      1 / ε ≤ aStar M ^ 2 * lastTime M ∧
      ∀ K : ℝ, 0 < K → M / Real.log M ≤ C * K →
        1 + levelTime C₁ Rs M (cenJ C₁ Rs M) + Real.log M + √(lastTime M) +
          lastTime M * √(1 / K) ≤ ε * (aStar M * lastTime M) := by
  have hc1 : (0 : ℝ) ≤ 4 / ε := by positivity
  have hc2 : (0 : ℝ) ≤ 4 * Rs / ε := by positivity
  have hc3 : (0 : ℝ) ≤ 16 * C / ε ^ 2 := by positivity
  filter_upwards [cen_schedule_eventually one_pos hC₁ hRs, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    lastResponse_log_le hc1 (show (0 : ℝ) < 7 / 10 ^ 10 by norm_num),
    lastResponse_log_le hc2 (show (0 : ℝ) < 118 / 10 ^ 9 by norm_num),
    lastResponse_log_le hc3 (show (0 : ℝ) < 1 / 4 by norm_num)] with M hS hM hΛ h1 h2 h3
  obtain ⟨hJ, -, -, -, hTJ, -⟩ := hS
  have hM0 : 0 < M := by linarith
  have hp : ∀ x : ℝ, 0 < M ^ x := fun x => Real.rpow_pos_of_pos hM0 x
  have hmono : ∀ {x y : ℝ}, x ≤ y → M ^ x ≤ M ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hM h
  have hm : dPow M (73 / 1000000) = M ^ (73 / 10 ^ 10 : ℝ) := by
    rw [lastResponse_dPow_eq hM0.le]; norm_num
  have ha : aStar M = M ^ (-(8 / 10 ^ 9) : ℝ) := by
    unfold aStar; rw [lastResponse_dPow_eq hM0.le]; norm_num
  have hT : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime
    rw [lastResponse_dPow_eq hM0.le, sub_eq_add_neg, Real.rpow_add hM0, Real.rpow_one]
    norm_num
  have h1' : 4 / ε ≤ M ^ (7 / 10 ^ 10 : ℝ) := by nlinarith
  have hr : dPow M (-(126 / 100000)) = M ^ (-(126 / 10 ^ 9) : ℝ) := by
    rw [lastResponse_dPow_eq hM0.le]; norm_num
  have ha0 : 0 < aStar M := by rw [ha]; exact hp _
  have hT0 : 0 < lastTime M := by rw [hT]; exact hp _
  have hε1 : ∀ {y z : ℝ}, 4 / ε ≤ M ^ z → y * M ^ z ≤ 1 → 0 ≤ y → y ≤ ε / 4 := by
    intro y z h4 hy hy0
    rw [div_le_iff₀ hε] at h4
    nlinarith [mul_le_mul_of_nonneg_left h4 hy0]
  have ha1 : aStar M ≤ ε / 4 := by
    refine hε1 h1' ?_ ha0.le
    rw [ha, ← Real.rpow_add hM0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  have haT : aStar M * lastTime M = M ^ (1 - 18 / 10 ^ 9 : ℝ) := by
    rw [ha, hT, ← Real.rpow_add hM0]; norm_num
  refine ⟨hM, hΛ, hJ, ?_, ?_, ?_, ha0, ?_, by linarith, hT0, ?_, fun K hK hKM => ?_⟩
  · refine (hε1 h1' ?_ ?_).trans (by linarith)
    · rw [hm, ha, ← Real.rpow_add hM0, ← Real.rpow_add hM0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
    · rw [hm]; exact (mul_pos (hp _) ha0).le
  · rw [hm]
    calc M ^ (73 / 10 ^ 10 : ℝ) ≤ M ^ (1 : ℝ) := hmono (by norm_num)
      _ = M := Real.rpow_one M
  · rw [hm]; exact Real.one_le_rpow hM (by norm_num)
  · rw [ha]; exact Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  · have e : aStar M ^ 2 * lastTime M = M ^ (1 - 26 / 10 ^ 9 : ℝ) := by
      rw [sq, mul_assoc, haT, ha, ← Real.rpow_add hM0]; norm_num
    rw [e]
    refine le_trans ?_ (h1'.trans (hmono (by norm_num)))
    rw [div_le_div_iff_of_pos_right hε]; norm_num
  · -- the four terms
    have b1 : 1 + Real.log M ≤ ε / 4 * (aStar M * lastTime M) := by
      rw [haT]
      have h := h1.trans (hmono (show (7 / 10 ^ 10 : ℝ) ≤ 1 - 18 / 10 ^ 9 by norm_num))
      rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h
      linarith
    have b2 : levelTime C₁ Rs M (cenJ C₁ Rs M) ≤ ε / 4 * (aStar M * lastTime M) := by
      rw [div_lt_iff₀ hT0] at hTJ
      refine hTJ.le.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hT0.le
      have h : 4 * Rs / ε ≤ M ^ (118 / 10 ^ 9 : ℝ) := by nlinarith
      rw [div_le_iff₀ hε] at h
      have e : aStar M = M ^ (118 / 10 ^ 9 : ℝ) * M ^ (-(126 / 10 ^ 9) : ℝ) := by
        rw [ha, ← Real.rpow_add hM0]; norm_num
      rw [e, hr]
      nlinarith [mul_le_mul_of_nonneg_right h (hp (-(126 / 10 ^ 9))).le]
    have b3 : √(lastTime M) ≤ ε / 4 * (aStar M * lastTime M) := by
      have e : √(lastTime M) = M ^ (1 / 2 - 1 / 2 / 10 ^ 8 : ℝ) := by
        rw [hT, Real.sqrt_eq_rpow, ← Real.rpow_mul hM0.le]; norm_num
      have e2 : M ^ (1 - 18 / 10 ^ 9 : ℝ) =
          M ^ (1 / 2 - 13 / 10 ^ 9 : ℝ) * M ^ (1 / 2 - 1 / 2 / 10 ^ 8 : ℝ) := by
        rw [← Real.rpow_add hM0]; norm_num
      have h := h1'.trans (hmono (show (7 / 10 ^ 10 : ℝ) ≤ 1 / 2 - 13 / 10 ^ 9 by norm_num))
      rw [div_le_iff₀ hε] at h
      rw [haT, e, e2]
      nlinarith [mul_le_mul_of_nonneg_right h (hp (1 / 2 - 1 / 2 / 10 ^ 8)).le]
    have b4 : lastTime M * √(1 / K) ≤ ε / 4 * (aStar M * lastTime M) := by
      have h5 : √(1 / K) ≤ ε / 4 * aStar M := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have hΛ0 : 0 < Real.log M := by linarith
        have h6 : 1 / K ≤ C * Real.log M / M := by
          rw [div_le_div_iff₀ hK hM0, one_mul]
          rw [div_le_iff₀ hΛ0] at hKM
          linarith
        refine h6.trans ?_
        rw [div_le_iff₀ hM0]
        have e : (ε / 4 * aStar M) ^ 2 * M = ε ^ 2 / 16 * M ^ (1 - 16 / 10 ^ 9 : ℝ) := by
          have : aStar M ^ 2 * M = M ^ (1 - 16 / 10 ^ 9 : ℝ) := by
            nth_rewrite 2 [← Real.rpow_one M]
            rw [sq, ha, ← Real.rpow_add hM0, ← Real.rpow_add hM0]; norm_num
          rw [← this]; ring
        have h7 := h3.trans (hmono (show (1 / 4 : ℝ) ≤ 1 - 16 / 10 ^ 9 by norm_num))
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h7
        rw [e]
        nlinarith
      calc lastTime M * √(1 / K) ≤ lastTime M * (ε / 4 * aStar M) :=
            mul_le_mul_of_nonneg_left h5 hT0.le
        _ = _ := by ring
    linarith

/-! ### The envelope on the tail of a leg -/

/-- The envelope is monotone in its two exponents. -/
private theorem lastResponse_env_mono {l : ℕ} [NeZero l] {d : RespData l} {t c t' c' : ℝ}
    (h : EnvLe d t c) (h1 : t ≤ t') (h2 : t + c ≤ t' + c') : EnvLe d t' c' := fun x =>
  ⟨(h x).1.trans (Real.exp_le_exp.2 h1), (h x).2.trans (Real.exp_le_exp.2 h2)⟩

/-- The exponents of the envelope from the start `s` of a leg against those from the later node
`s + u`: `u ≥ 12C_X²` and `4C_X√γ ≤ 1`. -/
private theorem lastResponse_env_row {cx s u v g : ℝ} (hcx : 1 ≤ cx) (hs : 0 ≤ s)
    (hu : 12 * cx ^ 2 ≤ u) (hv : 0 ≤ v) (hg : 4 * cx * g ≤ 1) :
    s + cx * (√(1 + (u + v)) + (u + v) * g) ≤ 2 * (s + u) + cx * (√(1 + v) + v * g) ∧
      s + cx * (√(1 + (u + v)) + (u + v) * g) + cx * (1 + Real.log (2 + (u + v))) ≤
        2 * (s + u) + cx * (√(1 + v) + v * g) + cx * (1 + Real.log (2 + v)) ∧
      s + cx * (√(1 + u) + u * g) + cx * (1 + Real.log (2 + u)) ≤ 2 * (s + u) + 0 := by
  have hcx0 : 0 < cx := by linarith
  have hu12 : 12 * cx ≤ u := by nlinarith
  have hu0 : 0 < u := by nlinarith
  have hq : 0 ≤ √u := Real.sqrt_nonneg u
  have hqq := Real.sq_sqrt hu0.le
  have h1 : 2 * cx ≤ √u := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have h2 : cx * √u ≤ u / 2 := by nlinarith
  have h3 : cx * (u * g) ≤ u / 4 := by nlinarith [mul_le_mul_of_nonneg_right hg hu0.le]
  have h4 : ∀ w : ℝ, 0 ≤ w → √(1 + (u + w)) ≤ √u + √(1 + w) := fun w hw => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have q2 := Real.sq_sqrt (by linarith : 0 ≤ 1 + w)
    nlinarith [mul_nonneg hq (Real.sqrt_nonneg (1 + w))]
  have h5 : Real.log (1 + u) ≤ 2 * √u := by
    have e : Real.log (1 + u) = 2 * Real.log √(1 + u) := by
      rw [Real.log_sqrt (by linarith)]; ring
    have q := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : 0 < 1 + u))
    have q2 := h4 0 le_rfl
    rw [add_zero, add_zero, Real.sqrt_one] at q2
    rw [e]; linarith
  have h6 : ∀ w : ℝ, 0 ≤ w → Real.log (2 + (u + w)) ≤ Real.log (2 + w) + 2 * √u := fun w hw => by
    refine le_trans ?_ (add_le_add le_rfl h5)
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have m1 := mul_le_mul_of_nonneg_left (h4 v hv) hcx0.le
  have m2 := mul_le_mul_of_nonneg_left (h6 v hv) hcx0.le
  have m3 := mul_le_mul_of_nonneg_left (h4 0 le_rfl) hcx0.le
  have m4 := mul_le_mul_of_nonneg_left (h6 0 le_rfl) hcx0.le
  have h7 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have m5 := mul_le_mul_of_nonneg_left h7 hcx0.le
  rw [add_zero, add_zero, Real.sqrt_one] at m3
  rw [add_zero, add_zero] at m4
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-! ### Events of the past with finitely many values -/

/-- A function of a finite-valued variable with measurable fibres has measurable events. -/
private theorem lastResponse_factor {Ω β : Type*} {m : MeasurableSpace Ω} [Finite β] {f : Ω → β}
    (hf : ∀ b, MeasurableSet[m] {ω | f ω = b}) {p : Ω → Prop}
    (hp : ∀ ω ω', f ω = f ω' → p ω → p ω') : MeasurableSet[m] {ω | p ω} := by
  have e : {ω | p ω} = ⋃ b ∈ f '' {ω | p ω}, {ω | f ω = b} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨f ω, ⟨ω, h, rfl⟩, rfl⟩, fun ⟨_, ⟨ω', h, h1⟩, h2⟩ =>
      hp ω' ω (h1.trans h2.symm) h⟩
  rw [e]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun b _ => hf b

/-- The static selection is a function of the costs: its values are events of the past. -/
private theorem lastResponse_static_meas {Ω α : Type*} {m : MeasurableSpace Ω} [Fintype α]
    (G : ℕ → SimpleGraph α) (B : Ω → α → ℝ) (θ : ℕ → ℝ) (hB : ∀ x, Measurable[m] fun ω => B ω x)
    (h : ℕ) (U : Finset α) : MeasurableSet[m] {ω | staticSel G (B ω) θ h = U} := by
  classical
  have key : ∀ q : Ω → α → Prop, (∀ x, MeasurableSet[m] {ω | q ω x}) → ∀ X U : Finset α,
      MeasurableSet[m] {ω | ∀ x, (x ∈ X ∧ q ω x) ↔ x ∈ U} := by
    intro q hq X U
    have e : {ω | ∀ x, (x ∈ X ∧ q ω x) ↔ x ∈ U} =
        ⋂ x, {ω | (x ∈ X ∧ q ω x) ↔ x ∈ U} := by ext; simp
    rw [e]
    refine MeasurableSet.iInter fun x => ?_
    by_cases hx : x ∈ X <;> by_cases hU : x ∈ U
    · simpa [hx, hU] using hq x
    · simp only [hx, hU, true_and, iff_false]
      exact (hq x).compl
    · simp [hx, hU]
    · simp [hx, hU]
  induction h generalizing U with
  | zero =>
    have e : {ω | staticSel G (B ω) θ 0 = U} =
        {ω | ∀ x, (x ∈ (Finset.univ : Finset α) ∧ 0 < B ω x) ↔ x ∈ U} := by
      ext ω
      simp only [Set.mem_ofPred_eq, staticSel, Finset.ext_iff, Finset.mem_filter]
    rw [e]
    exact key _ (fun x => measurableSet_lt measurable_const (hB x)) _ _
  | succ h ih =>
    have e : {ω | staticSel G (B ω) θ (h + 1) = U} = ⋃ X : Finset α,
        {ω | staticSel G (B ω) θ h = X} ∩
          {ω | ∀ x, (x ∈ X ∧ θ (h + 1) < compWeight (G (h + 1)) X (B ω) x) ↔ x ∈ U} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_eq_left']
      simp only [staticSel, Finset.ext_iff, Finset.mem_filter]
    rw [e]
    refine MeasurableSet.iUnion fun X => MeasurableSet.inter ?_ (key _ (fun x => ?_) X U)
    · exact ih X
    · refine measurableSet_lt measurable_const ?_
      unfold compWeight
      exact Finset.measurable_fun_sum _ fun y _ => hB y

/-! ### The parts of a candidate -/

/-- The sets of `X` listed by an index `c < m`, the empty set for the unused indices. -/
def lastResponse_enum {α : Type*} (m : ℕ) (X : Finset (Finset α)) (c : Fin m) : Finset α :=
  X.toList.getD c ∅

/-- A listed set belongs to `X` or is empty. -/
private theorem lastResponse_enum_mem {α : Type*} {m : ℕ} (X : Finset (Finset α)) (c : Fin m) :
    lastResponse_enum m X c ∈ X ∨ lastResponse_enum m X c = ∅ := by
  unfold lastResponse_enum
  by_cases h : (c : ℕ) < X.toList.length
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact Finset.mem_toList.1 (List.getElem_mem h)
  · right
    exact List.getD_eq_default _ _ (not_lt.1 h)

/-- Every set of `X` is listed when `|X| ≤ m`. -/
private theorem lastResponse_enum_surj {α : Type*} {m : ℕ} {X : Finset (Finset α)}
    (hX : X.card ≤ m) {Q : Finset α} (hQ : Q ∈ X) : ∃ c : Fin m, lastResponse_enum m X c = Q := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem (Finset.mem_toList.2 hQ)
  refine ⟨⟨i, by rw [Finset.length_toList] at hi; omega⟩, ?_⟩
  unfold lastResponse_enum
  rw [List.getD_eq_getElem _ _ hi, h]

/-- Different indices list different sets, or an empty one. -/
private theorem lastResponse_enum_inj {α : Type*} {m : ℕ} (X : Finset (Finset α)) {c c' : Fin m}
    (hc : c ≠ c') (h : lastResponse_enum m X c = lastResponse_enum m X c') :
    lastResponse_enum m X c = ∅ := by
  by_cases h1 : (c : ℕ) < X.toList.length
  · by_cases h2 : (c' : ℕ) < X.toList.length
    · unfold lastResponse_enum at h
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at h
      exact absurd (Fin.ext ((X.nodup_toList.getElem_inj_iff).1 h)) hc
    · rw [h]
      exact List.getD_eq_default _ _ (not_lt.1 h2)
  · exact List.getD_eq_default _ _ (not_lt.1 h1)

/-- Two sets of `comps G X` with a common point are equal. -/
private theorem lastResponse_comps_disj {α : Type*} {G : SimpleGraph α} {X P Q : Finset α}
    (hP : P ∈ comps G X) (hQ : Q ∈ comps G X) {x : α} (h1 : x ∈ P) (h2 : x ∈ Q) : P = Q :=
  (graphs_eq_compOf hP h1).symm.trans (graphs_eq_compOf hQ h2)

/-- Sites of one part: every edge joins two tiles with sites at distance at most `s`, and a tile
has diameter at most `w`. -/
private theorem lastResponse_part_diam {L : ℕ} [NeZero L] {α : Type*} {tile : Site L → α}
    {G : SimpleGraph α} {X P : Finset α} {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hG : ∀ A A', G.Adj A A' → ∃ x z, tile x = A ∧ tile z = A' ∧ (torusDist x z : ℝ) ≤ s)
    (hT : ∀ x z, tile x = tile z → (torusDist x z : ℝ) ≤ w) (hP : P ∈ comps G X) {x z : Site L}
    (hx : tile x ∈ P) (hz : tile z ∈ P) :
    (torusDist x z : ℝ) ≤ X.card * (s + w) + w := by
  classical
  have hP' := graphs_eq_compOf hP hx
  rw [← hP'] at hz
  obtain ⟨hxX, hzX, hr⟩ := graphs_mem_compOf.1 hz
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hlen : p.length < X.card := by
    have h := hp.length_lt
    simpa using h
  have key : ∀ (u v : (X : Set α)) (q : (G.induce (X : Set α)).Walk u v) (x z : Site L),
      tile x = u → tile z = v → (torusDist x z : ℝ) ≤ q.length * (s + w) + w := by
    intro u v q
    induction q with
    | nil =>
      intro x z hx hz
      simpa using hT x z (hx.trans hz.symm)
    | @cons u v' v hadj q ih =>
      intro x z hx hz
      obtain ⟨a, b, ha, hb, hab⟩ := hG u v' hadj
      have h1 := hT x a (hx.trans ha.symm)
      have h2 := ih b z hb hz
      have t1 : (torusDist x z : ℝ) ≤ torusDist x a + torusDist a z := by
        exact_mod_cast transferSquares_torusDist_triangle x a z
      have t2 : (torusDist a z : ℝ) ≤ torusDist a b + torusDist b z := by
        exact_mod_cast transferSquares_torusDist_triangle a b z
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      linarith
  refine (key _ _ p x z rfl rfl).trans ?_
  have : (p.length : ℝ) ≤ X.card := by exact_mod_cast hlen.le
  nlinarith

/-! ### The stop of the last leg -/

section Stop

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The common stop of a leg at the data `p`: the first node at which the run is dead or outside
the guard or, from the node `j'` on, one of the bounds of `StopBounds` fails. It is after the last
node `je` where all of them hold. -/
private theorem lastResponse_stop (p : RespPar) (r : Run l n Ωs) {gp : GuardPar}
    {aH Ng N0 AF D : ℝ} (hR : RunHyps r gp aH Ng N0 AF D) (Gs : ℕ → Spatial.CellGrid l)
    (j' je : ℕ) (hjn : r.k₀ + je < n) :
    ∃ τ : GridSpace (Site l) n Ωs → ℕ, r.IsStop τ ∧ r.AliveBefore τ ∧ StopBounds p r τ j' Gs ∧
      ∀ ω, (∀ j ≤ je, ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
        (j' ≤ j → (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j)) ∧ (r.dat ω j).J 0 ≤ p.K0 ∧
          (r.dat ω j).J 60 ≤ p.K60 ∧ (r.dat ω j).J 120 ≤ p.K120 ∧
          (r.dat ω j).J (2 * p.sc.k) ≤ p.Ck ∧ MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j) ∧
          EnvLe (r.dat ω j) (2 * r.t j' + p.CX * (√(1 + (r.t j - r.t j')) +
            (r.t j - r.t j') * √r.γ)) (p.CX * (1 + Real.log (2 + (r.t j - r.t j')))))) →
        τ ω = je + 1 := by
  let e1 : ℕ → ℝ := fun j => 2 * r.t j' + p.CX * (√(1 + (r.t j - r.t j')) +
    (r.t j - r.t j') * √r.γ)
  let e2 : ℕ → ℝ := fun j => p.CX * (1 + Real.log (2 + (r.t j - r.t j')))
  let Q : ℕ → GridSpace (Site l) n Ωs → Prop := fun j ω =>
    ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
      (j' ≤ j → (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j)) ∧ (r.dat ω j).J 0 ≤ p.K0 ∧
        (r.dat ω j).J 60 ≤ p.K60 ∧ (r.dat ω j).J 120 ≤ p.K120 ∧
        (r.dat ω j).J (2 * p.sc.k) ≤ p.Ck ∧ MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j) ∧
        EnvLe (r.dat ω j) (e1 j) (e2 j))
  have hQm : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Q j ω} := by
    intro j
    have m0 := unifLegGood_aliveGuard_meas r gp aH Ng N0 AF D hR j
    have m1 := fun (a : ℕ) (b : ℝ) =>
      unifLegGood_nt_meas r gp aH Ng N0 AF D hR j p.sc (Gs j) {a} fun _ => b
    have m2 := unifLegGood_envLe_meas r gp aH Ng N0 AF D hR j (e1 j) (e2 j)
    have m3 : MeasurableSet[gridPast (r.k₀ + j)]
        {ω : GridSpace (Site l) n Ωs | (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j))} :=
      @MeasurableSet.const _ (gridPast (r.k₀ + j))
        ((Gs j).Comparable p.κm p.κp (1 / √(remVar r.γ (r.t j) / (1 / r.γ))))
    by_cases hj : j' ≤ j
    · have e : {ω | Q j ω} = {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} ∩
          ({ω | (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j))} ∩
          ({ω | (∀ jj ∈ ({0} : Finset ℕ), (r.dat ω j).J jj ≤ p.K0) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({60} : Finset ℕ), (r.dat ω j).J jj ≤ p.K60) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({120} : Finset ℕ), (r.dat ω j).J jj ≤ p.K120) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({2 * p.sc.k} : Finset ℕ), (r.dat ω j).J jj ≤ p.Ck) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          {ω | EnvLe (r.dat ω j) (e1 j) (e2 j)}))))) := by
        ext ω
        simp only [Q, hj, true_imp_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Finset.mem_singleton, forall_eq]
        constructor
        · rintro ⟨a, b, c0, c1, c2, c3, c4, c5⟩
          exact ⟨a, b, ⟨c0, c4⟩, ⟨c1, c4⟩, ⟨c2, c4⟩, ⟨c3, c4⟩, c5⟩
        · rintro ⟨a, b, ⟨c0, c4⟩, ⟨c1, -⟩, ⟨c2, -⟩, ⟨c3, -⟩, c5⟩
          exact ⟨a, b, c0, c1, c2, c3, c4, c5⟩
      rw [e]
      exact m0.inter (m3.inter ((m1 0 _).inter ((m1 60 _).inter ((m1 120 _).inter
        ((m1 (2 * p.sc.k) _).inter m2)))))
    · have e : {ω | Q j ω} =
          {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} := by
        ext ω
        simp [Q, hj]
      rw [e]
      exact m0
  obtain ⟨τ, hτ, hal, hbef, hfull⟩ :=
    unifLegGood_stop r Q (je + 1) hQm (by omega) fun j ω h => h.1
  exact ⟨τ, hτ, hal, fun ω j hj hjτ => (hbef ω j hjτ).2 hj, fun ω h =>
    hfull ω fun j hj => h j (by omega)⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The first node of a leg from `203` times its start time on, on a grid of mesh at most one. -/
private theorem lastResponse_node (r : Run l n Ωs) {jT : ℕ} (hmesh : r.g.mesh ≤ 1)
    (h0 : 0 < r.t 0) (hT : 203 * r.t 0 ≤ r.t jT) :
    ∃ j' ≤ jT, 203 * r.t 0 ≤ r.t j' ∧ r.t j' ≤ 203 * r.t 0 + 1 := by
  classical
  have hex : ∃ j, 203 * r.t 0 ≤ r.t j := ⟨jT, hT⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hT, Nat.find_spec hex, ?_⟩
  have h1 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex
    rw [h] at this
    linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h1
  have h2 := Nat.find_min hex (m := i) (by omega)
  have h3 := step_le_mesh r.g (r.k₀ + i)
  rw [hi]
  change r.t (i + 1) - r.t i ≤ _ at h3
  change r.t (i + 1) ≤ _
  linarith [not_le.1 h2]

end Stop

/-! ### Monotonicity of the conclusions -/

/-- Source bounds with larger ceilings, and with a larger regularizer when the new ceilings are
nonnegative. -/
private theorem lastResponse_source_mono {l : ℕ} [NeZero l] {d : RespData l}
    {V : Set (Site l → ℂ)} {reg reg' : ℝ} {m₀ : ℕ} {S S' : ℕ → ℝ} (hS : ∀ j ≤ m₀, S j ≤ S' j)
    (hr : reg = reg' ∨ (reg ≤ reg' ∧ ∀ j ≤ m₀, 0 ≤ S' j)) (h : SourceBoundOn d V reg m₀ S) :
    SourceBoundOn d V reg' m₀ S' := by
  have h0 : ∀ q ξ, 0 ≤ bNorm d q ξ := fun q ξ => Real.sqrt_nonneg _
  have hb : ∀ ξ, bNorm d reg ξ ≤ bNorm d reg' ξ := fun ξ => by
    have : reg ≤ reg' := by rcases hr with h | h; exacts [h.le, h.1]
    refine Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_right this ?_))
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : ∀ j ≤ m₀, ∀ ξ, S j * bNorm d reg ξ ≤ S' j * bNorm d reg' ξ := fun j hj ξ => by
    refine (mul_le_mul_of_nonneg_right (hS j hj) (h0 reg ξ)).trans ?_
    rcases hr with h | h
    · rw [h]
    · exact mul_le_mul_of_nonneg_left (hb ξ) (h.2 j hj)
  intro i ξ hξ
  obtain ⟨h1, h2⟩ := h i ξ hξ
  refine ⟨fun j hj A hA => (h1 j hj A hA).trans (hq j hj ξ), fun j hj hj' ζ hζ =>
    (h2 j hj hj' ζ hζ).trans ?_⟩
  rcases hr with h | h
  · rw [← h]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hS j hj') (h0 _ ξ)) (h0 _ ζ)
  · exact mul_le_mul (hq j hj' ξ) (hb ζ) (h0 _ ζ) (mul_nonneg (h.2 j hj') (h0 _ ξ))

/-- Larger ceilings. -/
theorem SourcesAt.mono {gp : GuardPar} {aH D CX K0 K60 K120 θ δ Ck κm κp : ℝ} {sc : Schedule}
    {Amin : ℝ} {m₀ : ℕ} {S S' : ℕ → ℝ} (hS : ∀ j ≤ m₀, S j ≤ S' j)
    (h : SourcesAt gp aH D CX K0 K60 K120 θ δ Ck κm κp sc Amin m₀ S) :
    SourcesAt gp aH D CX K0 K60 K120 θ δ Ck κm κp sc Amin m₀ S' := by
  obtain ⟨a1, cs, η, Ca, am, cv, b1, b2, b3, b4, b5, b6, b7, b8, AF0, h⟩ := h
  refine ⟨a1, cs, η, Ca, am, cv, b1, b2, b3, b4, b5, b6, b7, b8, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' jT Gs A a M Sc h1 h2 h3 h4 h5 h6
  refine le_trans (measure_mono ?_) (h l n Ωs P r Ng τ j' jT Gs A a M Sc h1 h2 h3 h4 h5 h6)
  rintro ω ⟨hA, g1, g2, g3⟩
  exact ⟨hA, g1, g2, fun g => g3 ⟨fun x => lastResponse_source_mono hS (Or.inl rfl) (g.1 x), g.2⟩⟩

/-! ### Logarithms of the sizes -/

/-- `log n ≤ log X` for a count `n ≤ X`, `X ≥ 1`. -/
private theorem lastResponse_log_nat {n : ℕ} {X : ℝ} (h : (n : ℝ) ≤ X) (hX : 1 ≤ X) :
    Real.log n ≤ Real.log X := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg hX
  · exact Real.log_le_log (by exact_mod_cast h0) h

/-- The size row of the clusters: `log|F| + log m + log K ≤ (D₂ + 3)Λ + 2 log(2H₃C)`. -/
private theorem lastResponse_size {M K p C H D₂ : ℝ} {F m : ℕ} (hM : 1 ≤ M)
    (hΛ : 1 ≤ Real.log M) (hC : 1 ≤ C) (hH : 1 ≤ H) (hD : 0 ≤ D₂) (hK0 : 0 < K)
    (hK : K ≤ C * (M / Real.log M)) (hp : p ≤ C * (M / Real.log M))
    (hF : (F : ℝ) ≤ M ^ D₂ * (2 * (H * p))) (hm : (m : ℝ) ≤ M) :
    Real.log F + Real.log m + Real.log K ≤ (D₂ + 3) * Real.log M + 2 * Real.log (2 * H * C) := by
  have hM0 : 0 < M := by linarith
  have hC0 : 0 < C := by linarith
  have hH0 : 0 < H := by linarith
  have hdiv : M / Real.log M ≤ M := div_le_self hM0.le hΛ
  have hCM : C * (M / Real.log M) ≤ C * M := mul_le_mul_of_nonneg_left hdiv hC0.le
  have hMD : 1 ≤ M ^ D₂ := Real.one_le_rpow hM hD
  have hB : 1 ≤ 2 * H * C := by nlinarith
  have h1 : Real.log F ≤ D₂ * Real.log M + (Real.log (2 * H * C) + Real.log M) := by
    refine (lastResponse_log_nat (X := M ^ D₂ * (2 * H * C * M)) (hF.trans ?_) ?_).trans_eq ?_
    · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left (hp.trans hCM) hH0.le]
    · exact one_le_mul_of_one_le_of_one_le hMD (one_le_mul_of_one_le_of_one_le hB hM)
    · rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hM0.ne',
        Real.log_rpow hM0]
  have h2 : Real.log m ≤ Real.log M := lastResponse_log_nat hm hM
  have h3 : Real.log K ≤ Real.log (2 * H * C) + Real.log M := by
    rw [← Real.log_mul (by positivity) hM0.ne']
    refine Real.log_le_log hK0 ((hK.trans hCM).trans (mul_le_mul_of_nonneg_right ?_ hM0.le))
    nlinarith
  linarith

/-- The diameter row of the clusters. -/
private theorem lastResponse_diam {M p C H C₁ t δ : ℝ} {N : ℕ} (hM : 1 ≤ M)
    (hΛ : 1 ≤ Real.log M) (hC : 1 ≤ C) (hH : 1 ≤ H) (hC₁ : 0 ≤ C₁) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hp : p ≤ C * (M / Real.log M)) (hN : (N : ℝ) ≤ H * p / Real.log M)
    (hd : δ ≤ N * (Real.exp (11 * t) + 2 * (M ^ (30 * C₁) * Real.log M ^ 2)) +
      2 * (M ^ (30 * C₁) * Real.log M ^ 2)) :
    Real.log (1 + δ) ≤ 11 * t + (30 * C₁ + 3) * Real.log M + 3 + Real.log (2 * H * C) := by
  have hM0 : 0 < M := by linarith
  have hC0 : 0 < C := by linarith
  have hH0 : 0 < H := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  set s := Real.exp (11 * t) with hs
  set W := M ^ (30 * C₁) * Real.log M ^ 2 with hW
  set X := 2 * H * C * M with hX
  have hs1 : 1 ≤ s := Real.one_le_exp (by linarith)
  have hP1 : 1 ≤ M ^ (30 * C₁) := Real.one_le_rpow hM (by linarith)
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ hΛ)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (by nlinarith) hM
  have hNX : (N : ℝ) ≤ X := by
    refine hN.trans ?_
    rw [div_le_iff₀ hΛ0]
    have h1 : p ≤ C * M := hp.trans (mul_le_mul_of_nonneg_left (div_le_self hM0.le hΛ) hC0.le)
    have h2 : H * p ≤ H * (C * M) := mul_le_mul_of_nonneg_left h1 hH0.le
    have h3 : 0 < H * (C * M) := by positivity
    rw [hX]
    nlinarith
  have hsW : 1 ≤ s * W := one_le_mul_of_one_le_of_one_le hs1 hW1
  have hfin : 1 + δ ≤ 8 * X * (s * W) := by
    have q1 : (N : ℝ) * (s + 2 * W) ≤ X * (s + 2 * W) :=
      mul_le_mul_of_nonneg_right hNX (by linarith)
    have q2 : s + 2 * W ≤ 3 * (s * W) := by nlinarith
    have q3 : X * (s + 2 * W) ≤ X * (3 * (s * W)) := mul_le_mul_of_nonneg_left q2 (by linarith)
    have q4 : W ≤ X * (s * W) := by
      have : W ≤ s * W := le_mul_of_one_le_left (by linarith) hs1
      exact this.trans (le_mul_of_one_le_left (by linarith) hX1)
    have q5 : 1 ≤ X * (s * W) := one_le_mul_of_one_le_of_one_le hX1 hsW
    linarith
  have hlog8 : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hll : Real.log (Real.log M) ≤ Real.log M := by
    linarith [Real.log_le_sub_one_of_pos hΛ0]
  refine (Real.log_le_log (by linarith) hfin).trans ?_
  have e1 : Real.log X = Real.log (2 * H * C) + Real.log M :=
    Real.log_mul (by positivity) hM0.ne'
  have e2 : Real.log W = 30 * C₁ * Real.log M + 2 * Real.log (Real.log M) := by
    rw [hW, Real.log_mul (by positivity) (by positivity), Real.log_rpow hM0, Real.log_pow]
    push_cast
    ring
  have e3 : Real.log s = 11 * t := Real.log_exp _
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (x := s) (by positivity) (by positivity), e1, e2, e3]
  linarith

/-! ### One deterministic candidate -/

section Host

variable (h : CenHost)

/-- The clusters: the residual cells of the parts of `S` in the actual graph of level `J`. -/
def lastResponse_cl (pr : CenPar) (M : ℝ) (S : Finset (TileIndex h.N₁ h.N₂))
    (c : Fin ⌊dPow M (73 / 1000000)⌋₊) (ω : h.Ω) : Finset (Site h.L) :=
  (h.rs ω).supp (lastResponse_enum _ (comps ((h.gd pr M ω).act (pr.J M)) S) c)

/-- The actual graph and the residual cells are functions of the marked set and of the cells; an
event of these is an event of the past at the start. -/
private theorem lastResponse_warm_meas {pr : CenPar} (M : ℝ)
    (hw : WarmData (h.R.ret 0) h.rs) {p : h.Ω → Prop}
    (hp : ∀ ω ω', (h.gd pr M ω).act (pr.J M) = (h.gd pr M ω').act (pr.J M) →
      (h.rs ω).cells = (h.rs ω').cells → p ω → p ω') :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | p ω} := by
  refine lastResponse_factor (f := fun ω => ((h.gd pr M ω).marked, (h.rs ω).cells)) ?_
    fun ω ω' he => ?_
  · rintro ⟨U, V⟩
    have e : {ω | ((h.gd pr M ω).marked, (h.rs ω).cells) = (U, V)} =
        {ω | (h.gd pr M ω).marked = U} ∩ ⋂ A, {ω | (h.rs ω).cells A = V A} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_inter_iff, Set.mem_iInter,
        funext_iff]
    rw [e]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun A => (hw A).2.2.2 (V A))
    exact lastResponse_static_meas h.Gs (fun ω => (h.rs ω).B)
      (fun j => (Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M j) (fun A => (hw A).1)
      (pr.J M) U
  · obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ he
    refine hp ω ω' ?_ h2
    ext x y
    change ((h.Ga _).Adj x y ∨ ((h.Gs _).Adj x y ∧ x ∈ (h.gd pr M ω).marked ∧
      y ∈ (h.gd pr M ω).marked)) ↔ ((h.Ga _).Adj x y ∨ ((h.Gs _).Adj x y ∧
        x ∈ (h.gd pr M ω').marked ∧ y ∈ (h.gd pr M ω').marked))
    rw [h1]

/-- The clusters cover the residual cells of the candidate. -/
private theorem lastResponse_cl_union {pr : CenPar} {M : ℝ} {S : Finset (TileIndex h.N₁ h.N₂)}
    {ω : h.Ω} (hc : (comps ((h.gd pr M ω).act (pr.J M)) S).card ≤ ⌊dPow M (73 / 1000000)⌋₊) :
    (Finset.univ.biUnion fun c => lastResponse_cl h pr M S c ω) = (h.rs ω).supp S := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, lastResponse_cl, Resid.supp]
  constructor
  · rintro ⟨c, A, hA, hx⟩
    rcases lastResponse_enum_mem (comps ((h.gd pr M ω).act (pr.J M)) S) c with h1 | h1
    · exact ⟨A, graphs_subset h1 hA, hx⟩
    · rw [h1] at hA
      exact absurd hA (Finset.notMem_empty A)
  · rintro ⟨A, hA, hx⟩
    obtain ⟨c, hc⟩ := lastResponse_enum_surj hc
      (graphs_mem_comps.2 ⟨A, hA, rfl⟩ : compOf ((h.gd pr M ω).act (pr.J M)) S A ∈ _)
    exact ⟨c, A, by rw [hc]; exact graphs_self_mem _ hA, hx⟩

/-- The clusters are disjoint, of logarithmic diameter `O(T_J + Λ)` and polynomial size. -/
private theorem lastResponse_cl_ok {lo : LowPar} {pr : CenPar} {e M η E : ℝ} (hok : h.OK lo pr e M)
    (hlo : lo.OK) (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hJ : 2 ≤ pr.J M) (hC₁ : 0 ≤ pr.C₁)
    (hH₃ : 1 ≤ pr.H₃) (hm : dPow M (73 / 1000000) ≤ M) (ha1 : aStar M ≤ 1)
    (hT : 0 ≤ lastTime M) (hη : 0 ≤ η) (hE : tN h.R (pr.J M) + Real.log M + 1 ≤ E)
    (hrow : (30 + 30 * pr.C₁ + lo.D₂ + 2 * Real.log (2 * pr.H₃ * (lo.Cq + 1))) * E ≤
      η * (aStar M * lastTime M))
    {S : Finset (TileIndex h.N₁ h.N₂)}
    (hS : (S.card : ℝ) ≤ pr.H₃ * pVol h.L / Real.log M) {ω : h.Ω}
    (hB : ∑ A ∈ S, (h.rs ω).B A ≤ pr.H₃ * pVol h.L) :
    ClusterOK (1 / h.K M) (lastTime M) (aStar M) η fun c => lastResponse_cl h pr M S c ω := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, -, hD₂, -⟩ := hlo
  obtain ⟨⟨-, hK1, hK2, hp1, hp2⟩, -⟩ := hok.range
  have hC : 1 ≤ lo.Cq + 1 := by linarith
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hK0 : 0 < h.K M := by
    by_contra hneg
    have h1 : 0 < M / Real.log M := by positivity
    have h2 : (lo.Cq + 1) * h.K M ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hneg)
    linarith
  have ht0 : 0 ≤ tN h.R (pr.J M) := chain_time_nonneg _ _
  have hB0 : 0 ≤ Real.log (2 * pr.H₃ * (lo.Cq + 1)) := Real.log_nonneg (by nlinarith)
  have hE1 : 1 ≤ E := by linarith
  have hres := hok.resid ω
  -- the row of the diameters is weaker than that of the sizes
  have hrow2 : (30 + 30 * pr.C₁ + lo.D₂ + 2 * Real.log (2 * pr.H₃ * (lo.Cq + 1))) * E ≤
      η * lastTime M :=
    hrow.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hT ha1) hη)
  have hexp : (30 + 30 * pr.C₁ + lo.D₂ + 2 * Real.log (2 * pr.H₃ * (lo.Cq + 1))) * E =
      30 * E + 30 * pr.C₁ * E + lo.D₂ * E + 2 * Real.log (2 * pr.H₃ * (lo.Cq + 1)) * E := by ring
  have hBE := le_mul_of_one_le_right hB0 hE1
  have hΛE : Real.log M ≤ E := by linarith
  have hDE : 0 ≤ lo.D₂ * E := by nlinarith
  have hCE := mul_le_mul_of_nonneg_left hΛE (by linarith : 0 ≤ 30 * pr.C₁)
  have hDE2 := mul_le_mul_of_nonneg_left hΛE (by linarith : 0 ≤ lo.D₂)
  -- the parts
  have hcell : ∀ (P : Finset (TileIndex h.N₁ h.N₂)) x, x ∈ (h.rs ω).supp P → h.tile x ∈ P := by
    intro P x hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
    rw [(hres A).2.2.1 x hxA]
    exact hA
  refine ⟨fun c x hx z hz => ?_, fun c c' hcc => ?_, ?_⟩
  · have hx' := hcell _ x hx
    have hz' := hcell _ z hz
    rcases lastResponse_enum_mem (comps ((h.gd pr M ω).act (pr.J M)) S) c with h1 | h1
    swap
    · rw [h1] at hx'
      exact absurd hx' (Finset.notMem_empty _)
    have hdist := lastResponse_part_diam (tile := h.tile) (s := Real.exp (11 * tN h.R (pr.J M)))
      (w := 2 * (M ^ (30 * pr.C₁) * Real.log M ^ 2)) (Real.exp_pos _).le (by positivity)
      (fun A A' hA => ?_) (fun x z hxz => ?_) h1 hx' hz'
    · refine (lastResponse_diam hM hΛ hC hH₃ hC₁ ht0 (Nat.cast_nonneg _) hp2 hS hdist).trans ?_
      refine le_trans ?_ hrow2
      rw [hexp]
      nlinarith
    · obtain ⟨hs, ha⟩ := hok.edges (pr.J M) hJ A A'
      rcases hA with hA | hA
      · obtain ⟨-, x, z, q1, q2, q3⟩ := ha.1 hA
        exact ⟨x, z, q1, q2, q3.trans (Real.exp_le_exp.2 (by linarith))⟩
      · exact (hs.1 hA.1).2
    · refine (hok.tiles _ _ x z rfl hxz.symm).2.trans_eq ?_
      have : indexDist (h.tile x) (h.tile x) = 0 := by simp [indexDist, cyclicDist]
      rw [this]
      push_cast
      ring
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    have h1 := hcell _ x hx
    have h2 := hcell _ x hx'
    rcases lastResponse_enum_mem (comps ((h.gd pr M ω).act (pr.J M)) S) c with q1 | q1
    swap
    · rw [q1] at h1
      exact absurd h1 (Finset.notMem_empty _)
    rcases lastResponse_enum_mem (comps ((h.gd pr M ω).act (pr.J M)) S) c' with q2 | q2
    swap
    · rw [q2] at h2
      exact absurd h2 (Finset.notMem_empty _)
    have q3 := lastResponse_enum_inj _ hcc (lastResponse_comps_disj q1 q2 h1 h2)
    rw [q3] at h1
    exact absurd h1 (Finset.notMem_empty _)
  · have hcard : (((Finset.univ.biUnion fun c => lastResponse_cl h pr M S c ω)).card : ℝ) ≤
        M ^ lo.D₂ * (2 * (pr.H₃ * pVol h.L)) := by
      have h1 : (Finset.univ.biUnion fun c => lastResponse_cl h pr M S c ω) ⊆
          (h.rs ω).supp S := by
        intro x hx
        obtain ⟨c, -, hx⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨A, hA, hx⟩ := Finset.mem_biUnion.1 hx
        rcases lastResponse_enum_mem (comps ((h.gd pr M ω).act (pr.J M)) S) c with h1 | h1
        · exact Finset.mem_biUnion.2 ⟨A, graphs_subset h1 hA, hx⟩
        · rw [h1] at hA
          exact absurd hA (Finset.notMem_empty A)
      have h2 : (((h.rs ω).supp S).card : ℝ) ≤ ∑ A ∈ S, (((h.rs ω).cells A).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h3 : ∑ A ∈ S, (((h.rs ω).cells A).card : ℝ) ≤
          ∑ A ∈ S, M ^ lo.D₂ * (1 + (h.rs ω).B A) :=
        Finset.sum_le_sum fun A _ => (hres A).2.2.2.2.2.2.2.2.1
      have h4 : ∑ A ∈ S, M ^ lo.D₂ * (1 + (h.rs ω).B A) =
          M ^ lo.D₂ * (S.card + ∑ A ∈ S, (h.rs ω).B A) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp
      have h5 : (S.card : ℝ) ≤ pr.H₃ * pVol h.L :=
        hS.trans (div_le_self (by nlinarith) hΛ)
      calc _ ≤ (((h.rs ω).supp S).card : ℝ) := by exact_mod_cast Finset.card_le_card h1
        _ ≤ _ := (h2.trans h3).trans_eq h4
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hM0.le _)
    have hmM : ((⌊dPow M (73 / 1000000)⌋₊ : ℕ) : ℝ) ≤ M := by
      refine le_trans (Nat.floor_le ?_) hm
      exact Real.rpow_nonneg (Real.rpow_nonneg hM0.le _) _
    have h1 := lastResponse_size hM hΛ hC hH₃ (by linarith) hK0 hK2 hp2 hcard hmM
    rw [one_div_one_div, mul_assoc]
    refine h1.trans (le_trans ?_ hrow)
    rw [hexp]
    nlinarith

set_option maxHeartbeats 400000 in
-- one proof: the stop, the event and the clusters share the run and the constants
/-- The premises of the source bounds on the last leg for one deterministic candidate `S`, and the
failure of the response at `S` inside the exceptional event. -/
private theorem lastResponse_input {lo : LowPar} {pr : CenPar} {e M η Ca amax cs cv N0 θ E : ℝ}
    (hok : h.OK lo pr e M) (hlo : lo.OK) (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hJ : 2 ≤ pr.J M)
    (hC₁ : lo.Cq + 1 + 12 * lo.CX ^ 2 ≤ pr.C₁) (hRs : 1 ≤ pr.Rs)
    (hH₂ : 0 ≤ pr.H₂) (hH₃ : 1 ≤ pr.H₃)
    (hHs : 0 ≤ pr.Hs) (hm : dPow M (73 / 1000000) ≤ M) (ha0 : 0 < aStar M) (ha1 : aStar M ≤ 1)
    (hT : 0 < lastTime M) (hη : 0 < η) (hcv : pr.cv ≤ cv) (hN : N0 ≤ pr.N0) (hAF : 0 ≤ pr.AF)
    (hcs : 0 ≤ cs) (hc₂ : pr.c₂ ≤ cs)
    (hE : tN h.R (pr.J M) + Real.log M + 1 + √(lastTime M) + lastTime M * √(1 / h.K M) ≤ E)
    (hrow : (300 + 30 * pr.C₁ + lo.D₂ + 2 * Real.log (2 * pr.H₃ * (lo.Cq + 1)) + pr.H₂) * E ≤
      min η 1 * (aStar M * lastTime M))
    (hrow2 : 4 * lo.CX * √(1 / h.K M) ≤ 1) (hCa1 : Ca * √(1 / h.K M) ≤ aStar M)
    (hamax : aStar M ≤ amax) (hCa2 : Ca ≤ aStar M ^ 2 * lastTime M)
    {S : Finset (TileIndex h.N₁ h.N₂)} (hS : (S.card : ℝ) ≤ pr.H₃ * pVol h.L / Real.log M) :
    ∃ (Ng : ℝ) (σ : h.Ω → ℕ) (j' jT : ℕ) (A : Set h.Ω),
      RunInput ⟨lo.gp, lo.aH, lo.CX, lo.Kt, lo.Kt, lo.Kt, lo.κm, lo.κp,
        refSched (4 * pr.k) (1 / pr.H₂) pr.H₂, 1 / pr.H₂, pr.H₂, pr.H₂⟩ lo.pow cv Ng N0 pr.AF
        (h.R.leg (pr.J M)) σ j' (h.Gl (pr.J M)) A ∧
      ScaleOK (h.R.leg (pr.J M)) j' jT (aStar M) η Ca amax ∧
      (∀ c, SetMeas ((h.R.leg (pr.J M)).k₀ + j') (lastResponse_cl h pr M S c)) ∧
      (∀ ω ∈ A, ClusterOK (h.R.leg (pr.J M)).γ ((h.R.leg (pr.J M)).t jT) (aStar M) η
        fun c => lastResponse_cl h pr M S c ω) ∧
      {ω | ω ∈ h.warm ∧ h.GrowGood lo pr M ω ∧ h.WarmCand pr M ω S ∧ ¬ h.RespGood lo pr M ω S} ⊆
        A ∩ {ω | jT < σ ω ∧ CapOn (h.R.leg (pr.J M)) ω jT θ
            (η * aStar M * (h.R.leg (pr.J M)).t jT) ∧
          ¬ ((∀ x, SourceBoundOn ((h.R.leg (pr.J M)).dat ω jT)
            (srcSpace (projOn (Finset.univ.biUnion fun c => lastResponse_cl h pr M S c ω)) x)
            (Real.exp (-(cs * aStar M * (h.R.leg (pr.J M)).t jT))) (pr.k + 10)
              (srcOf lo.Sl pr.Hs)) ∧
          ∀ c, SingLe ((h.R.leg (pr.J M)).dat ω jT) (lastResponse_cl h pr M S c ω)
            ⌊aStar M / (h.R.leg (pr.J M)).γ⌋₊
            (Real.exp (-(10 * cs * aStar M * (h.R.leg (pr.J M)).t jT))))} := by
  classical
  have hlo' := hlo
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, -, hD₂, -, -, hCX, hSl, -⟩ := hlo'
  obtain ⟨Ng, hhyp⟩ := hok.hyps
  have hM0 : 0 < M := by linarith
  have hC₁0 : 1 ≤ pr.C₁ := by nlinarith
  have hB0 : 0 ≤ Real.log (2 * pr.H₃ * (lo.Cq + 1)) := Real.log_nonneg (by nlinarith)
  -- the leg
  set r := h.R.leg (pr.J M) with hr
  set jT := h.R.ret (pr.J M + 1) - h.R.ret (pr.J M) with hjT
  have hcoh := hok.coh
  have hk0 : r.k₀ = h.R.ret (pr.J M) := hcoh.2.1 _
  have hg : r.g = (h.R.leg 0).g := (hcoh.2.2.1 (pr.J M)).2.2.2.1
  have hγ : r.γ = 1 / h.K M := (hcoh.2.2.1 (pr.J M)).2.1.trans hok.scale.2
  have hret : h.R.ret (pr.J M) < h.R.ret (pr.J M + 1) := hcoh.1 (Nat.lt_succ_self _)
  have hkT : r.k₀ + jT = h.R.ret (pr.J M + 1) := by omega
  have ht0 : r.t 0 = tN h.R (pr.J M) := by
    unfold Run.t tN
    rw [hg, hk0, add_zero]
  have htT : r.t jT = lastTime M := by
    rw [← hok.nodes.2.1]
    unfold Run.t tN
    rw [hg, hkT]
  have hRH := hhyp (pr.J M)
  rw [← hr] at hRH
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have hK0 : 0 < h.K M := by rw [hγ] at hγ0; exact one_div_pos.1 hγ0
  have hmono : Monotone r.t := fun a b hab => chain_time_mono _ (by omega)
  -- the scales
  set TJ := tN h.R (pr.J M) with hTJ
  set T := lastTime M with hTd
  have hTJ1 : pr.C₁ * Real.log M ≤ TJ := by
    rw [hTJ, hok.nodes.1 _ (by omega) le_rfl]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hRs)
  have hTJ2 : lo.Cq + 1 + 12 * lo.CX ^ 2 ≤ TJ := by
    refine hC₁.trans (le_trans ?_ hTJ1)
    exact le_mul_of_one_le_right (by linarith) hΛ
  have hTJ0 : 1 ≤ TJ := by nlinarith
  have hlogK : Real.log (h.K M) ≤ TJ := by
    obtain ⟨⟨-, -, hK2, -, -⟩, -⟩ := hok.range
    have h1 : h.K M ≤ (lo.Cq + 1) * M :=
      hK2.trans (mul_le_mul_of_nonneg_left (div_le_self hM0.le hΛ) (by linarith))
    have h2 := Real.log_le_log hK0 h1
    rw [Real.log_mul (by linarith) hM0.ne'] at h2
    have h3 := Real.log_le_sub_one_of_pos (by linarith : 0 < lo.Cq + 1)
    have h4 : lo.Cq * 1 ≤ lo.Cq * Real.log M := mul_le_mul_of_nonneg_left hΛ (by linarith)
    have h5 := mul_le_mul_of_nonneg_right hC₁ (by linarith : 0 ≤ Real.log M)
    nlinarith [mul_nonneg (sq_nonneg lo.CX) (by linarith : 0 ≤ Real.log M)]
  have hsT : 0 ≤ √T := Real.sqrt_nonneg _
  have hsK : 0 ≤ √(1 / h.K M) := Real.sqrt_nonneg _
  have hTK : 0 ≤ T * √(1 / h.K M) := mul_nonneg hT.le hsK
  have hE1 : 1 ≤ E := by linarith
  have haT0 : 0 < aStar M * T := mul_pos ha0 hT
  have haTT : aStar M * T ≤ T := mul_le_of_le_one_left hT.le ha1
  have hmin0 : 0 ≤ min η 1 := (lt_min hη one_pos).le
  have hbig : ∀ c : ℝ, c ≤ 300 + 30 * pr.C₁ + lo.D₂ +
      2 * Real.log (2 * pr.H₃ * (lo.Cq + 1)) + pr.H₂ → c * E ≤ min η 1 * (aStar M * T) :=
    fun c hc => (mul_le_mul_of_nonneg_right hc (by linarith)).trans hrow
  have h204 : 203 * TJ + 1 ≤ min η 1 * (aStar M * T) := by
    have := hbig 204 (by linarith)
    linarith
  have h204η : 203 * TJ + 1 ≤ η * T :=
    h204.trans (mul_le_mul (min_le_left _ _) haTT haT0.le hη.le)
  have h204T : 203 * TJ + 1 ≤ T :=
    h204.trans ((mul_le_mul (min_le_right _ _) haTT haT0.le zero_le_one).trans_eq (one_mul T))
  -- the node after `203T_J`
  have hNg : 1 ≤ Ng := by
    obtain ⟨-, -, -, -, h5, -⟩ := hRH.2.2.2.2.1
    refine le_trans ?_ h5
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h.L))
  have hmesh : r.g.mesh ≤ 1 := by
    obtain ⟨-, -, -, -, -, h6, -⟩ := hRH.2.2.2.2.1
    exact h6.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg (by linarith))
  obtain ⟨j', hj', hj1, hj2⟩ := lastResponse_node r hmesh (by rw [ht0]; linarith)
    (jT := jT) (by rw [ht0, htT]; linarith)
  rw [ht0] at hj1 hj2
  -- the stop
  set p : RespPar := ⟨lo.gp, lo.aH, lo.CX, lo.Kt, lo.Kt, lo.Kt, lo.κm, lo.κp,
    refSched (4 * pr.k) (1 / pr.H₂) pr.H₂, 1 / pr.H₂, pr.H₂, pr.H₂⟩ with hp
  obtain ⟨σ, hσ, hal, hsb, hfull⟩ := lastResponse_stop p r hRH (h.Gl (pr.J M)) j' jT
    (by rw [hkT]; exact hok.nodes.2.2)
  -- the event
  have hwd := hok.warmData
  have h0k : h.R.ret 0 ≤ r.k₀ + j' := by
    have := hcoh.1.monotone (Nat.zero_le (pr.J M))
    omega
  have hpast := gridPast_mono (ι := Site h.L) (n := h.n) (Ωs := h.Ωs) h0k
  set m := ⌊dPow M (73 / 1000000)⌋₊ with hmdef
  set A : Set h.Ω := (h.warm ∩
    ({ω | (comps ((h.gd pr M ω).act (pr.J M)) S).card ≤ m} ∩
      {ω | ∑ A ∈ S, (h.rs ω).B A ≤ pr.H₃ * pVol h.L})) ∩
    ({ω | j' < σ ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) with hA
  have hAm : MeasurableSet[gridPast (r.k₀ + j')] A := by
    refine MeasurableSet.inter (hpast _ (hwd.2.2.inter (MeasurableSet.inter ?_ ?_))) ?_
    · exact lastResponse_warm_meas h M hwd.1 fun ω ω' h1 _ h2 => by rwa [← h1]
    · exact measurableSet_le (Finset.measurable_fun_sum _ fun A _ => (hwd.1 A).1)
        measurable_const
    · exact (unifLegGood_lt_meas r hσ j').inter
        (unifLegGood_envLe_meas r lo.gp lo.aH Ng pr.N0 pr.AF lo.pow hRH j' _ _)
  refine ⟨Ng, σ, j', jT, A, ?_, ?_, ?_, ?_, ?_⟩
  · -- the input of the run
    refine RunInput.mono (N0 := pr.N0) (cv := pr.cv) (D := lo.pow) (A := A)
      ⟨hRH, ?_, hσ, hal, ?_, hAm, fun ω hω => hω.2, hsb⟩ subset_rfl hAm hN hcv le_rfl
    · rw [hγ, div_div_eq_mul_div, div_one]
      exact hok.vol.1
    · rw [hγ, one_div_one_div]
      linarith
  · refine ⟨hj', ?_, hamax, ?_, ?_⟩
    · rw [hγ]; exact hCa1
    · rw [htT]; exact hCa2
    · rw [htT]; linarith
  · intro c U
    refine hpast _ (lastResponse_warm_meas h (pr := pr) M hwd.1 fun ω ω' h1 h2 h3 => ?_)
    unfold lastResponse_cl Resid.supp at h3 ⊢
    rw [← h1, ← h2]
    exact h3
  · intro ω hω
    rw [hγ, htT]
    refine lastResponse_cl_ok h hok hlo hM hΛ hJ (by linarith) hH₃ hm ha1 hT.le hη.le
      (E := E) (by linarith) ?_ hS hω.1.2.2
    exact (hbig _ (by linarith)).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) haT0.le)
  · -- the failure of the response
    rintro ω ⟨hwarm, ⟨hgg, hln, henv⟩, hcand, hbad⟩
    obtain ⟨-, -, -, hBS, -, -, -, -, hcomp⟩ := hcand
    have hcm : (comps ((h.gd pr M ω).act (pr.J M)) S).card ≤ m := Nat.le_floor hcomp
    have hleg := hgg.1 (pr.J M) (Nat.lt_succ_self _)
    have hcap : ∀ j ≤ jT, LogCapLe (r.dat ω j) (η * aStar M * T) := by
      intro j hj x x' z
      refine ((hleg j hj).2.2 x x' z).trans (Real.exp_le_exp.2 ?_)
      change pr.H₂ * (1 + TJ + Real.log M) +
        pr.H₂ * (√(r.t j - r.t 0) + (r.t j - r.t 0) * √r.γ) ≤ _
      have q1 : r.t j - r.t 0 ≤ T := by
        have := hmono hj
        rw [htT] at this
        linarith
      have q2 := Real.sqrt_le_sqrt q1
      have q3 := mul_le_mul_of_nonneg_right q1 hsK
      rw [hγ]
      have q4 : (1 + TJ + Real.log M) +
          (√(r.t j - r.t 0) + (r.t j - r.t 0) * √(1 / h.K M)) ≤ E := by
        linarith
      have q5 := mul_le_mul_of_nonneg_left q4 hH₂
      have q6 := hbig pr.H₂ (by linarith)
      have q7 := mul_le_mul_of_nonneg_right (min_le_left η 1) haT0.le
      linarith
    -- the envelopes
    set u := r.t j' - TJ with hu
    have hu1 : 12 * lo.CX ^ 2 ≤ u := by
      rw [hu]
      nlinarith
    have henvj : ∀ j ≤ jT, EnvLe (r.dat ω j) (TJ + lo.CX * (√(1 + (r.t j - r.t 0)) +
        (r.t j - r.t 0) * √r.γ)) (lo.CX * (1 + Real.log (2 + (r.t j - r.t 0)))) := henv
    have hσ1 : σ ω = jT + 1 := by
      refine hfull ω fun j hj => ⟨⟨(hleg j hj).1, (hleg j hj).2.1⟩, fun hjj => ?_⟩
      have hjj' := hmono hjj
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hln j hj (hj1.trans hjj')
      rw [hok.sched.1] at n6
      refine ⟨n1, n2, n3, n4, n5, n6, ?_⟩
      have hv : 0 ≤ r.t j - r.t j' := by linarith
      have e : r.t j - r.t 0 = u + (r.t j - r.t j') := by rw [hu, ht0]; ring
      have e2 : r.t j' = TJ + u := by rw [hu]; ring
      have q := henvj j hj
      rw [e] at q
      obtain ⟨w1, w2, -⟩ := lastResponse_env_row (s := TJ) (g := √r.γ) hCX (by linarith) hu1 hv
        (by rw [hγ]; exact hrow2)
      rw [← e2] at w1 w2
      exact lastResponse_env_mono q w1 w2
    have hen0 : EnvLe (r.dat ω j') (2 * r.t j') 0 := by
      have e : r.t j' - r.t 0 = u := by rw [hu, ht0]
      have e2 : r.t j' = TJ + u := by rw [hu]; ring
      have q := henvj j' hj'
      rw [e] at q
      obtain ⟨-, -, w3⟩ := lastResponse_env_row (s := TJ) (g := √r.γ) hCX (by linarith) hu1 le_rfl
        (by rw [hγ]; exact hrow2)
      rw [← e2] at w3
      refine lastResponse_env_mono q ?_ w3
      have : 0 ≤ lo.CX * (1 + Real.log (2 + u)) := by
        have := Real.log_nonneg (by nlinarith : 1 ≤ 2 + u)
        exact mul_nonneg (by linarith) (by linarith)
      linarith
    refine ⟨⟨⟨hwarm, hcm, hBS⟩, by change j' < σ ω; omega, hen0⟩, by omega, ?_, ?_⟩
    · intro j hj _
      rw [htT]
      exact hcap j hj
    · rintro ⟨g1, g2⟩
      refine hbad ?_
      rw [lastResponse_cl_union h hcm, htT] at g1
      rw [htT] at g2
      have hreg : ∀ b : ℝ, pr.c₂ ≤ b → Real.exp (-(b * aStar M * T)) ≤
          Real.exp (-(pr.c₂ * aStar M * T)) := fun b hb => by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hb haT0.le
      refine ⟨fun x => lastResponse_source_mono (fun _ _ => le_rfl)
        (Or.inr ⟨hreg cs hc₂, fun j _ => ?_⟩) (g1 x), fun Q hQ => ?_⟩
      · unfold srcOf
        split_ifs <;> linarith
      · obtain ⟨c, hc⟩ := lastResponse_enum_surj hcm hQ
        have g3 := g2 c
        unfold lastResponse_cl at g3
        rw [hc, hγ, div_div_eq_mul_div, div_one] at g3
        exact g3.trans (hreg _ (by linarith))

end Host

/-! ### The number of candidates -/

/-- A union over at most `e^{C_Fp}` sets, each of failure at most `V^{−(91 + C_F)}`, with
`p = 1 + log V` and `C_F ≤ 30 log V`. -/
private theorem lastResponse_count {L : ℕ} [NeZero L] {CF p N : ℝ}
    (hp : p = pVol L) (hV : CF ≤ 30 * (p - 1)) (hN : N ≤ Real.exp (CF * p)) :
    N * ((L : ℝ) ^ 2) ^ (-(88 + CF + 3)) ≤ ((L : ℝ) ^ 2) ^ (-61 : ℝ) := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have h1 : Real.log ((L : ℝ) ^ 2) = p - 1 := by rw [hp]; unfold pVol; ring
  have h2 : ∀ x : ℝ, ((L : ℝ) ^ 2) ^ x = Real.exp ((p - 1) * x) := fun x => by
    rw [Real.rpow_def_of_pos hL, h1]
  rw [h2, h2]
  refine (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-! ### The response at the last time -/

/-- The source bounds at the last time, with the ceiling `sl` through order 30. -/
theorem inner_sources_low' (hR : ∀ q aH D KV K0 K60 K120 : ℝ, 0 < q ∧ q ≤ 1 / 8 → 0 < D →
      RespSourcesStmt' q aH D KV K0 K60 K120) (lo : LowPar) (hlo : lo.OK) (kt : ℝ) :
    ∀ᶠ sl : ℝ in atTop, ∀ c : ℝ, 1 ≤ c → ∀ cx : ℝ, 1 ≤ cx → ∀ k : ℕ, 600 ≤ k →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ ∀ H₂ : ℝ, 1 ≤ H₂ → ∀ᶠ Hs : ℝ in atTop,
        SourcesAt (lo.warm kt c H₂).gp lo.aH lo.pow cx kt kt kt θ (1 / H₂) H₂ lo.κm lo.κp
          (refSched (4 * k) (1 / H₂) H₂) H₂ (k + 10) (srcOf sl Hs) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -, -, -, -, -, -, -, -, -, -, -, a20, -⟩ := hlo
  obtain ⟨Slo, hS1, h⟩ := hR lo.gp.q lo.aH lo.pow kt kt kt kt
    ⟨by rw [a1]; norm_num, a1.le⟩ (by unfold LowPar.pow; linarith)
  filter_upwards [eventually_ge_atTop (∑ j ∈ Finset.range 31, Slo j)] with sl hsl c hc cx hcx k hk
  obtain ⟨θ, t0, t1, h⟩ := h c (k + 10) (4 * k) hc (by omega) (by omega)
  refine ⟨θ, t0, t1, fun H₂ hH => ?_⟩
  have h0 : 0 < 1 / H₂ := by positivity
  obtain ⟨Sf, -, hf1, hf30, h⟩ := h (1 / H₂) H₂ h0 (by rw [div_le_one (by linarith)]; exact hH)
  have h := h (lo.warm kt c H₂).gp rfl rfl rfl hH cx (by linarith) lo.κm lo.κp
    (refSched (4 * k) (1 / H₂) H₂) H₂ a4 (by linarith) (refSched_valid (by omega) h0 hH) rfl
  filter_upwards [eventually_ge_atTop (∑ j ∈ Finset.range (k + 11), Sf j)] with Hs hHs
  refine SourcesAt.mono (S := Sf) (fun j hj => ?_) h
  unfold srcOf
  split_ifs with hj30
  · rw [hf30 j hj30]
    exact (Finset.single_le_sum (fun i _ => zero_le_one.trans (hS1 i))
      (Finset.mem_range.2 (by omega))).trans hsl
  · exact (Finset.single_le_sum (fun i _ => zero_le_one.trans (hf1 i))
      (Finset.mem_range.2 (by omega))).trans hHs

/-- the response at `T` for every last component, a union over at most `e^{C_Fp}` candidates. -/
theorem inner_response' (lo : LowPar) (hlo : lo.OK) 
    (hR : ∀ q aH D KV K0 K60 K120 : ℝ, 0 < q ∧ q ≤ 1 / 8 → 0 < D →
      RespSourcesStmt' q aH D KV K0 K60 K120) :
    ForHosts' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧
      ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.RespGood lo pr M ω S} ≤ h.small := by
  classical
  refine InLow.of_mid (Q := fun lo pr _ M h => h.μ {ω | ω ∈ h.warm ∧ h.RunGood lo pr M ω ∧
      h.GrowGood lo pr M ω ∧ ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧
        ¬ h.RespGood lo pr M ω S} ≤ h.small) hlo ?_
  unfold InLow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt hkt
  filter_upwards [eventually_ge_atTop (1 : ℝ), inner_sources_low' hR lo hlo kt] with sl hsl hsrc
  filter_upwards [eventually_ge_atTop (2 * kt)] with c hc
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with cx hcx
  have hsrc := hsrc c (by linarith) cx hcx
  have hlo1 := hlo
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, -, hD₂, hCF, -, -, -, -,
    hcount⟩ := hlo
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  obtain ⟨θ, -, -, hsrc⟩ := hsrc k hk
  refine Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  have hlo2 := hlo1.mid (cx := cx) hkt hsl hc hcx hH₂
  filter_upwards [eventually_ge_atTop (0 : ℝ), hsrc H₂ hH₂] with Hs hHs hsrc
  obtain ⟨a1, cs, η, Ca, amax, cvol, ha1, hcs, -, hη, hCa, hamax, -, hcvol, AF0, hsrc⟩ := hsrc
  filter_upwards [eventually_ge_atTop (lo.Cq + 1 + 12 * cx ^ 2)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with Rs hRs
  filter_upwards [Ioc_mem_nhdsGT hcs] with c₂ hc₂
  refine Eventually.of_forall fun c₃ => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₃ hH₃ e _
  filter_upwards [Ioc_mem_nhdsGT hcvol] with cv hcv
  filter_upwards [eventually_ge_atTop AF0, eventually_ge_atTop (0 : ℝ)] with AF hAF hAF0
  obtain ⟨N0', hsrc⟩ := hsrc AF hAF
  filter_upwards [eventually_ge_atTop N0'] with N0 hN0
  -- the accuracy of the scale rows
  have hC₁0 : 1 ≤ C₁ := by nlinarith
  have hB0 : 0 ≤ Real.log (2 * H₃ * (lo.Cq + 1)) := Real.log_nonneg (by nlinarith)
  obtain ⟨B, hBdef⟩ : ∃ B, B = 300 + 30 * C₁ + lo.D₂ + 2 * Real.log (2 * H₃ * (lo.Cq + 1)) + H₂ :=
    ⟨_, rfl⟩
  have hB : 300 ≤ B := by linarith
  have hB1 : 0 < B := by linarith
  have hmin : 0 < min η 1 := lt_min hη one_pos
  obtain ⟨ε, hε, e1, e2, e3, e4, e5, e6⟩ : ∃ ε : ℝ, 0 < ε ∧ B * ε ≤ min η 1 ∧ 4 * cx * ε ≤ 1 ∧
      Ca * ε ≤ 1 ∧ ε ≤ amax ∧ ε ≤ a1 ∧ (lo.CF + 1) * ε ≤ 1 := by
    have p1 : 0 < min η 1 / B := by positivity
    have p2 : 0 < 1 / (4 * cx) := by positivity
    have p3 : 0 < 1 / Ca := by positivity
    have p4 : 0 < 1 / (lo.CF + 1) := by positivity
    have hle : ∀ {x y z : ℝ}, 0 < x → y ≤ z / x → x * y ≤ z := fun hx hy => by
      rwa [le_div_iff₀ hx, mul_comm] at hy
    refine ⟨min (min η 1 / B) (min (1 / (4 * cx)) (min (1 / Ca) (min (1 / (lo.CF + 1))
      (min amax a1)))), lt_min p1 (lt_min p2 (lt_min p3 (lt_min p4 (lt_min hamax ha1)))),
      hle hB1 (min_le_left _ _), hle (by positivity) ?_, hle (by positivity) ?_, ?_, ?_,
      hle (by positivity) ?_⟩ <;> simp
  filter_upwards [lastResponse_rows (C₁ := C₁) (Rs := Rs) (C := lo.Cq + 1) (by linarith)
    (by linarith) (by linarith) hε] with M hrows h hok
  obtain ⟨hM, hΛ, hJ, r1, r2, r3, ha0, haone, r4, hT, r5, r6⟩ := hrows
  obtain ⟨⟨-, hK1, -, -, -⟩, -⟩ := hok.range
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < h.K M := by
    by_contra hneg
    have q1 : 0 < M / Real.log M := div_pos hM0 (by linarith)
    have q2 : (lo.Cq + 1) * h.K M ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hneg)
    exact absurd (q1.trans_le hK1) (not_lt.2 q2)
  have hrow := r6 (h.K M) hK0 hK1
  set T := lastTime M with hTd
  set a := aStar M with ha
  have haT0 : 0 < a * T := mul_pos ha0 hT
  have hsT := Real.sqrt_nonneg T
  have hsK := Real.sqrt_nonneg (1 / h.K M)
  have hTK := mul_nonneg hT.le hsK
  have hTJ : tN h.R (cenJ C₁ Rs M) = levelTime C₁ Rs M (cenJ C₁ Rs M) :=
    hok.nodes.1 _ (by omega) le_rfl
  have hTJ0 : 0 ≤ levelTime C₁ Rs M (cenJ C₁ Rs M) := by
    rw [← hTJ]; exact chain_time_nonneg _ _
  have hε1 : ε ≤ 1 := by nlinarith
  have hsKa : √(1 / h.K M) ≤ ε * a := by
    have q : T * √(1 / h.K M) ≤ T * (ε * a) := by linarith
    exact le_of_mul_le_mul_left q hT
  have hTle : ε * (a * T) ≤ T := by
    have q1 : a * T ≤ T := mul_le_of_le_one_left hT.le haone
    exact (mul_le_of_le_one_left haT0.le hε1).trans q1
  -- the volume
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (h.L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
  have hV0 : 0 < V := by rw [hVdef]; positivity
  have hpV : pVol h.L = 1 + Real.log V := by rw [hVdef]; rfl
  have hp100 : 100 * T ≤ pVol h.L := hok.vol.2
  have hMV : M ≤ V := by
    refine (Real.log_le_log_iff hM0 hV0).1 ?_
    linarith
  have hCFp : lo.CF ≤ 30 * (pVol h.L - 1) := by
    have q1 : lo.CF + 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; exact e6
    have q2 : a ^ 2 * T ≤ T := mul_le_of_le_one_left hT.le (pow_le_one₀ ha0.le haone)
    linarith
  -- one candidate
  set pr : CenPar := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ with hpr
  set m := ⌊dPow M (73 / 1000000)⌋₊ with hmdef
  have hmle : (m : ℝ) ≤ dPow M (73 / 1000000) := Nat.floor_le (by linarith)
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site h.L) h.P) := by
    unfold gridMeasure stdGauss; infer_instance
  have hone : ∀ S : Finset (TileIndex h.N₁ h.N₂),
      h.μ {ω | ω ∈ h.warm ∧ h.GrowGood (lo.mid kt sl c cx H₂) pr M ω ∧ h.WarmCand pr M ω S ∧
        ¬ h.RespGood (lo.mid kt sl c cx H₂) pr M ω S} ≤
        ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-lo.pow)) := by
    intro S
    by_cases hS : (S.card : ℝ) ≤ H₃ * pVol h.L / Real.log M
    swap
    · refine le_of_eq_of_le ?_ zero_le
      refine measure_mono_null (t := ∅) ?_ measure_empty
      rintro ω ⟨-, -, hcand, -⟩
      exact hS hcand.2.2.2.2.1
    obtain ⟨Ng, σ, j', jT, A, i1, i2, i3, i4, i5⟩ := lastResponse_input h (θ := θ) (η := η)
      (Ca := Ca) (amax := amax) (cs := cs) (cv := cvol) (N0 := N0')
      (E := 1 + levelTime C₁ Rs M (cenJ C₁ Rs M) + Real.log M + √T + T * √(1 / h.K M))
      hok hlo2 hM hΛ hJ hC₁ (by change 1 ≤ Rs; linarith) (by change 0 ≤ H₂; linarith) hH₃ hHs r2 ha0
      haone hT hη hcv.2 hN0 hAF0 hcs.le hc₂.2
      (by
        have q : tN h.R (pr.J M) = levelTime C₁ Rs M (cenJ C₁ Rs M) := hTJ
        rw [q]; linarith)
      (by
        change (300 + 30 * C₁ + lo.D₂ + 2 * Real.log (2 * H₃ * (lo.Cq + 1)) + H₂) * _ ≤ _
        rw [← hBdef]
        calc _ ≤ B * (ε * (a * T)) := mul_le_mul_of_nonneg_left hrow hB1.le
          _ = B * ε * (a * T) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right e1 haT0.le)
      (by
        change 4 * cx * _ ≤ 1
        have q1 : 4 * cx * √(1 / h.K M) ≤ 4 * cx * (ε * a) :=
          mul_le_mul_of_nonneg_left hsKa (by linarith)
        have q2 : 4 * cx * ε * a ≤ 1 := (mul_le_of_le_one_left ha0.le e2).trans haone
        linarith)
      (by
        have q1 : Ca * √(1 / h.K M) ≤ Ca * (ε * a) :=
          mul_le_mul_of_nonneg_left hsKa (by linarith)
        have q2 : Ca * ε * a ≤ a := mul_le_of_le_one_left ha0.le e3
        linarith)
      (r4.trans e4)
      (by
        have q : Ca ≤ 1 / ε := by rw [le_div_iff₀ hε]; exact e3
        exact q.trans r5)
      hS
    refine (measure_mono i5).trans ?_
    refine (hsrc h.L h.n h.Ωs h.P _ Ng σ j' jT _ A a m (lastResponse_cl h pr M S) i1 i2 ?_ ?_ i3
      i4).trans ?_
    · exact ((mul_le_mul_of_nonneg_right hmle ha0.le).trans r1).trans e5
    · rw [← hVdef]
      exact (hmle.trans r2).trans hMV
    · exact mul_le_of_le_one_right' prob_le_one
  -- the union over the candidates
  have hpos : 0 ≤ pVol h.L := by linarith
  have hcard := hcount h.N₁ h.N₂ (pVol h.L) (by
    have q1 : (0 : ℝ) < (h.N₁ : ℝ) * h.N₂ := by
      have := Nat.pos_of_ne_zero (NeZero.ne h.N₁)
      have := Nat.pos_of_ne_zero (NeZero.ne h.N₂)
      positivity
    rw [hpV]
    have := Real.log_le_log q1 (hok.count.trans_eq hVdef.symm)
    linarith) hpos
  set F := {S : Finset (TileIndex h.N₁ h.N₂) | S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L} with hF
  have hFin : F.Finite := Set.toFinite F
  rw [Set.ncard_eq_toFinset_card F hFin] at hcard
  have hsub : {ω | ω ∈ h.warm ∧ h.RunGood (lo.mid kt sl c cx H₂) pr M ω ∧
      h.GrowGood (lo.mid kt sl c cx H₂) pr M ω ∧ ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧
        ¬ h.RespGood (lo.mid kt sl c cx H₂) pr M ω S} ⊆ ⋃ S ∈ hFin.toFinset,
      {ω | ω ∈ h.warm ∧ h.GrowGood (lo.mid kt sl c cx H₂) pr M ω ∧ h.WarmCand pr M ω S ∧
        ¬ h.RespGood (lo.mid kt sl c cx H₂) pr M ω S} := by
    rintro ω ⟨w1, -, w3, S, -, w4, w5⟩
    refine Set.mem_iUnion₂.2 ⟨S, ?_, w1, w3, w4, w5⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨w4.1, w4.2.2.1⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun S _ => hone S).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (lastResponse_count rfl hCFp hcard)

end Anderson2D.Inner
