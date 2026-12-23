module

public import Anderson2D.Growth.Schedule
public import Anderson2D.Growth.Noise
public import Anderson2D.Resp.Discard
public import Anderson2D.Growth.IncrementProp
public import Anderson2D.Growth.IncrementAlg

/-!
# The rank approximation of the increments

(32.8) [growth:discard] and (32.10) [growth:increments].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss Anderson2D.Resp
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

/-- (30.1) [low:E:1] at fixed ratios on one uninterrupted leg from `i` to `s`, at the failure
power `D`: the amplitude bound `A_max` and `D` first, then `a_max`; `a'`, `b₀`; `A, A_diam`; the
ratio `R_r`; the volume coefficient; the grid constants. The leg carries any valid schedule of
order `k` with amplitude at most `A_max`; `F'` is known at `i`. -/
def LowE1Stmt (pr : GrowPar) (Amax D : ℝ) : Prop :=
  ∃ amax : ℝ, 0 < amax ∧ ∀ a : ℝ, 0 < a → a ≤ amax → ∃ b0 : ℝ, 0 < b0 ∧
  ∀ A Adiam : ℝ, 0 ≤ A → 0 ≤ Adiam → ∃ Rr : ℝ, 1 ≤ Rr ∧
  ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng M : ℝ)
    (sc : Schedule) (Gs : ℕ → Spatial.CellGrid l) (je : ℕ)
    (F' : GridSpace (Site l) n Ωs → Finset (Site l)) (B : Set (GridSpace (Site l) n Ωs)),
    RunHyps r pr.gp pr.aH Ng N0 AF D → MassRel pr.cK M (1 / r.γ) → pVol l ≤ cvol * (1 / r.γ) →
    r.k₀ + je < n → Rr * r.t 0 ≤ r.t je → Rr * Real.log M ≤ r.t je → r.t je ≤ pVol l / 100 →
    sc.Valid pr.δ pr.Amin → sc.k = pr.k → (∀ s, sc.A s ≤ Amax) →
    (∀ S, MeasurableSet[gridPast r.k₀] {ω | F' ω = S}) → MeasurableSet[gridPast r.k₀] B →
    CondFail l (gridMeasure P) B {ω | LegGood pr r ω (r.t 0) (Real.log M) je ∧
      LegNodes pr r ω (r.t 0) sc Gs je ∧ ((F' ω).card : ℝ) ≤ M ^ A ∧
      (∀ x ∈ F' ω, ∀ z ∈ F' ω, (torusDist x z : ℝ) ≤ M ^ Adiam * Real.exp (12 * r.t 0)) ∧
      Real.exp (-(b0 * r.t je)) <
        sv (Rmat (r.dat ω je) * (r.dat ω je).G * projOn (F' ω)) (⌊a * (1 / r.γ)⌋₊ - 1)} D

/-! ### Measurability -/

/-- A function of a finite-valued map with measurable level sets and of a measurable map is
measurable. -/
theorem increment_fin_meas {Ω α γ δ : Type*} {m : MeasurableSpace Ω} [Finite α]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : Ω → α} (hf : ∀ S, MeasurableSet {ω | f ω = S})
    {g : Ω → γ} (hg : Measurable g) (Φ : α → γ → δ) (hΦ : ∀ S, Measurable (Φ S)) :
    Measurable fun ω => Φ (f ω) (g ω) := by
  intro t ht
  have e : (fun ω => Φ (f ω) (g ω)) ⁻¹' t = ⋃ S, {ω | f ω = S} ∩ g ⁻¹' (Φ S ⁻¹' t) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨f ω, rfl, h⟩, fun ⟨S, hS, h⟩ => hS ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun S => (hf S).inter (hg (hΦ S ht))

/-- The level sets of a function of a finite-valued map with measurable level sets are
measurable. -/
theorem increment_fin_level {Ω α β : Type*} {m : MeasurableSpace Ω} [Finite α] {f : Ω → α}
    (hf : ∀ S, MeasurableSet {ω | f ω = S}) (ψ : α → β) (S : β) :
    MeasurableSet {ω | ψ (f ω) = S} := by
  have e : {ω | ψ (f ω) = S} = ⋃ T, ⋃ (_ : ψ T = S), {ω | f ω = T} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨f ω, h, rfl⟩, fun ⟨T, hT, h⟩ => h ▸ hT⟩
  rw [e]
  exact MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun _ => hf T

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- At a node inside the guard, the state of a run is a positive root of `H₀ + diag Z`. -/
theorem increment_statePt (r : Run l n Ωs) (hB : r.BaseOK) (hγ : 0 < r.γ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (h : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    StatePt (respHam' (r.H0 ω) (r.st ω j).2) r.E (r.dat ω j) := by
  obtain ⟨hm, hβ, hν, hG, -⟩ :=
    dynGenR_state (r.H0 ω) r.E r.γ (r.st ω j).2 (r.t j) (hB.2 ω) hγ h.1
  exact ⟨dynGenR_ham _ (hB.2 ω) _, hm, hβ, hν, hG⟩

/-- `diag(√(β Im ν)) G` is measurable in measurable `ν` and `G`. -/
theorem increment_rmat_gen {Ω : Type*} {mΩ : MeasurableSpace Ω} (β : ℝ)
    {ν : Ω → Site l → ℂ} {G : Ω → Matrix (Site l) (Site l) ℂ} (hν : Measurable ν)
    (hG : Measurable G) :
    Measurable fun ω => diagonal (fun a => ((√(β * (ν ω a).im) : ℝ) : ℂ)) * G ω := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [diagonal_mul]
  have h1 : Measurable fun ω => (ν ω a).im :=
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  exact (Complex.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp (measurable_const.mul h1))).mul hG.eval_matrix

/-- `RG` of a run at node `i` is measurable for the past at `k₀ + i`. -/
theorem increment_rmat_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (hRH : RunHyps r gp aH Ng N0 AF D) (i : ℕ) :
    Measurable[gridPast (r.k₀ + i)] fun ω => Rmat (r.dat ω i) * (r.dat ω i).G := by
  obtain ⟨hZm, -, -, -⟩ := run_adapted gp aH D l n Ωs r Ng N0 AF (fun _ => 0) i hRH
    measurable_const
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have hB : r.BaseOK := hRH.2.1
  have hmono : (gridPast r.k₀ : MeasurableSpace (GridSpace (Site l) n Ωs)) ≤
      gridPast (r.k₀ + i) := gridPast_mono (Nat.le_add_right _ _)
  have hH : Measurable[gridPast (r.k₀ + i)] r.H0 := hB.1.mono hmono le_rfl
  have hpr : Measurable[gridPast (r.k₀ + i)] fun ω => ((⟨r.H0 ω, hB.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω i).2, r.t i)) := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i)
    exact hH.subtype_mk.prodMk (hZm.prodMk measurable_const)
  have hG := (rootField_smooth' (l := l) r.E r.γ hγ0).2.2.comp hpr
  have hν := (rootField_smooth' (l := l) r.E r.γ hγ0).2.1.comp hpr
  exact increment_rmat_gen (remVar r.γ (r.t i)) hν hG

/-! ### Deterministic steps -/

/-- The start values after a restoration: `r⁺ ≤ r⁻ + η` and `f⁺ ≤ 8𝔪e^{3c}|S|r⁻ + 8η⁴` for a real
`v` of norm at most one supported in `S ⊆ F`, when `‖(G⁺ − G⁻)P_F‖ ≤ η` and `𝔪β ≤ 1`. -/
theorem increment_start {Hm Hp : Matrix (Site l) (Site l) ℂ} {E : ℝ} {dm dp : RespData l}
    (hm : StatePt Hm E dm) (hp : StatePt Hp E dp) (hmm : dp.m = dm.m) (hββ : dp.β = dm.β)
    (hym : ∀ a, 0 < dm.y a) (hyp : ∀ a, 0 < dp.y a) (hmβ : dm.m * dm.β ≤ 1) {cc : ℝ}
    (hcc : LogCapLe dm cc) {F S : Finset (Site l)} (hSF : S ⊆ F) {η c : ℝ} (hη : 0 ≤ η)
    (hJ : OpNormLe ((dp.G - dm.G) * projOn F) η) (v : Site l → ℝ) (hv : l2sq (realVec v) ≤ 1)
    (hvS : ∀ x ∉ S, v x = 0) (hR : Rq dm (realVec v) ≤ c) :
    Rq dp (realVec v) ≤ c + η ∧
      Fq dp (realVec v) ≤ 8 * (dm.m * Real.exp (3 * cc) * S.card * c) + 8 * η ^ 4 := by
  have hvF : ∀ x ∉ F, v x = 0 := fun x hx => hvS x fun h => hx (hSF h)
  have hvF' : ∀ x ∉ F, realVec v x = 0 := fun x hx => by
    rw [realVec, hvF x hx, Complex.ofReal_zero]
  refine ⟨?_, ?_⟩
  · have := increment_jump_R hm hp hη hJ v hv hvF
    linarith
  · have h1 := increment_jump_F hm.2.1 hm.2.2.1 hym hyp hmm hββ hJ (realVec v) hv hvF'
    have h2 := fourth_init hm hcc (S := S) (realVec v) fun x hx => by
      rw [realVec, hvS x hx, Complex.ofReal_zero]
    have hR0 : 0 ≤ Rq dm (realVec v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hX : 0 ≤ dm.m * Real.exp (3 * cc) * S.card :=
      mul_nonneg (mul_nonneg hm.2.1.le (Real.exp_pos _).le) (Nat.cast_nonneg _)
    have h3 : dm.m * Real.exp (3 * cc) * S.card * l2sq (realVec v) * Rq dm (realVec v) ≤
        dm.m * Real.exp (3 * cc) * S.card * c := by
      calc dm.m * Real.exp (3 * cc) * S.card * l2sq (realVec v) * Rq dm (realVec v)
          ≤ dm.m * Real.exp (3 * cc) * S.card * 1 * Rq dm (realVec v) := by gcongr
        _ ≤ dm.m * Real.exp (3 * cc) * S.card * c := by rw [mul_one]; gcongr
    have h4 : dm.m * dm.β * η ^ 4 ≤ η ^ 4 :=
      mul_le_of_le_one_left (by positivity) hmβ
    linarith

/-! ### Scalar rows -/

/-- `e^s ≥ 20s` for `s ≥ 40`. -/
private theorem increment_exp_big {s : ℝ} (hs : 40 ≤ s) : 20 * s ≤ Real.exp s := by
  have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ s)
  nlinarith

/-- The exponent of rows J1–J3: `log K + 3c + AΛ ≤ 0.15bs` with
`c = C_ent(1 + i + Λ) + C_X(√(s − i) + (s − i)√γ)`. -/
private theorem increment_rows_exp {b s i Λ K M A cK Cent CX γ cvol Rs : ℝ} (hb : 0 < b)
    (hRs40 : 40 ≤ Rs) (hRs1 : 20 * (Real.log cK + 1 + A + 9 * Cent) / b ≤ Rs)
    (hRs2 : (60 * CX / b) ^ 2 ≤ Rs) (hcv : cvol ≤ (b / (60 * CX)) ^ 2) (hγc : γ ≤ cvol)
    (hK : 0 < K) (hKM : K ≤ cK * M) (hM : 0 < M) (hΛ : Λ = Real.log M) (hΛ1 : 1 ≤ Λ)
    (hΛi : Λ ≤ i) (hsi : Rs * i ≤ s) (hA : 0 ≤ A) (hcK : 1 ≤ cK) (hCent : 1 ≤ Cent)
    (hCX : 1 ≤ CX) :
    Real.log K + 3 * (Cent * (1 + i + Λ) + CX * (√(s - i) + (s - i) * √γ)) + A * Λ ≤
      0.15 * (b * s) := by
  have hi0 : 0 ≤ i := by linarith
  have hRs0 : 0 < Rs := by linarith
  have hiRs : i ≤ Rs * i := le_mul_of_one_le_left hi0 (by linarith)
  have hsi' : i ≤ s := hiRs.trans hsi
  have hRsΛ : Rs * Λ ≤ s := (mul_le_mul_of_nonneg_left hΛi hRs0.le).trans hsi
  have hRss : Rs ≤ s := by nlinarith
  have hlcK : 0 ≤ Real.log cK := Real.log_nonneg hcK
  have hlogK : Real.log K ≤ Real.log cK + Λ := by
    rw [hΛ, ← Real.log_mul (by positivity) hM.ne']
    exact Real.log_le_log hK hKM
  -- the first group
  set Q := Real.log cK + 1 + A + 9 * Cent with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; nlinarith
  have hQb : 20 * Q ≤ Rs * b := by
    have := (div_le_iff₀ hb).1 hRs1
    linarith
  have hg1 : Rs * (Real.log cK + Λ + A * Λ + 3 * (Cent * (1 + i + Λ))) ≤ Q * s := by
    have e1 : Rs * Real.log cK ≤ s * Real.log cK := mul_le_mul_of_nonneg_right hRss hlcK
    have e2 : Rs * (A * Λ) ≤ A * s := by nlinarith
    have e3 : Rs * 1 ≤ s := by linarith
    have e4 : Rs * (3 * (Cent * (1 + i + Λ))) ≤ 9 * Cent * s := by nlinarith
    rw [hQ]
    nlinarith
  have hg1' : Real.log cK + Λ + A * Λ + 3 * (Cent * (1 + i + Λ)) ≤ 0.05 * (b * s) := by
    have h2 : Q * s * 20 ≤ Rs * b * s := by nlinarith
    have h3 : Rs * (Real.log cK + Λ + A * Λ + 3 * (Cent * (1 + i + Λ))) ≤
        Rs * (0.05 * (b * s)) := by nlinarith
    exact le_of_mul_le_mul_left h3 hRs0
  -- the square root term
  have hsq : √s ≤ b * s / (60 * CX) := by
    have h1 : 60 * CX / b ≤ √s := by
      rw [show 60 * CX / b = √((60 * CX / b) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (hRs2.trans hRss)
    rw [le_div_iff₀ (by positivity)]
    have h2 : 60 * CX ≤ √s * b := by
      have := (div_le_iff₀ hb).1 h1
      linarith
    have h3 : √s * √s = s := Real.mul_self_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg s]
  have hg2 : 3 * (CX * √(s - i)) ≤ 0.05 * (b * s) := by
    have h1 : √(s - i) ≤ √s := Real.sqrt_le_sqrt (by linarith)
    have h2 : CX * √(s - i) ≤ CX * (b * s / (60 * CX)) :=
      mul_le_mul_of_nonneg_left (h1.trans hsq) (by linarith)
    have h3 : CX * (b * s / (60 * CX)) = b * s / 60 := by field_simp
    linarith
  -- the volume term
  have hg3 : 3 * (CX * ((s - i) * √γ)) ≤ 0.05 * (b * s) := by
    have h1 : √γ ≤ b / (60 * CX) := by
      rw [show b / (60 * CX) = √((b / (60 * CX)) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (hγc.trans hcv)
    have h2 : (s - i) * √γ ≤ s * (b / (60 * CX)) :=
      mul_le_mul (by linarith) h1 (Real.sqrt_nonneg _) (by linarith)
    have h3 : CX * (s * (b / (60 * CX))) = b * s / 60 := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ CX)
    linarith
  nlinarith

/-- Rows J1–J3 of the start values after the restoration at `T_h = s`. -/
private theorem increment_rows_J {b s i Λ K M A cK Cent CX γ cvol Rs card : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) (hRs40 : 40 ≤ Rs) (hRs1 : 20 * (Real.log cK + 1 + A + 9 * Cent) / b ≤ Rs)
    (hRs2 : (60 * CX / b) ^ 2 ≤ Rs) (hcv : cvol ≤ (b / (60 * CX)) ^ 2) (hγc : γ ≤ cvol)
    (hK : 0 < K) (hKM : K ≤ cK * M) (hM : 0 < M) (hΛ : Λ = Real.log M) (hΛ1 : 1 ≤ Λ)
    (hΛi : Λ ≤ i) (hsi : Rs * i ≤ s) (hA : 0 ≤ A) (hcK : 1 ≤ cK) (hCent : 1 ≤ Cent)
    (hCX : 1 ≤ CX) (hcard : card ≤ M ^ A) :
    Real.exp (-(b * s)) ^ 2 + Real.exp (-(Real.exp s / 10)) ≤ 2 * Real.exp (-(2 * b * s)) ∧
    8 * (K * Real.exp (3 * (Cent * (1 + i + Λ) + CX * (√(s - i) + (s - i) * √γ))) * card *
      Real.exp (-(b * s)) ^ 2) + 8 * Real.exp (-(Real.exp s / 10)) ^ 4 ≤
        16 * Real.exp (-(1.8 * b * s)) ∧
    Real.exp (-(Real.exp s / 10)) ≤ Real.exp (-(b * s / 5)) := by
  have hX := increment_rows_exp hb hRs40 hRs1 hRs2 hcv hγc hK hKM hM hΛ hΛ1 hΛi hsi hA hcK
    hCent hCX
  have hi0 : 0 ≤ i := by linarith
  have hRsΛ : Rs * Λ ≤ s := (mul_le_mul_of_nonneg_left hΛi (by linarith)).trans hsi
  have hs40 : 40 ≤ s := by nlinarith
  have hexp := increment_exp_big hs40
  have hbs : b * s ≤ s := by nlinarith
  have hη : Real.exp (-(Real.exp s / 10)) ≤ Real.exp (-(2 * b * s)) :=
    Real.exp_le_exp.2 (by linarith)
  have hsq : Real.exp (-(b * s)) ^ 2 = Real.exp (-(2 * b * s)) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hη0 := Real.exp_pos (-(Real.exp s / 10))
  have hη1 : Real.exp (-(Real.exp s / 10)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h18 : Real.exp (-(2 * b * s)) ≤ Real.exp (-(1.8 * b * s)) :=
    Real.exp_le_exp.2 (by nlinarith)
  refine ⟨by rw [hsq]; linarith, ?_, Real.exp_le_exp.2 (by nlinarith)⟩
  -- the fourth norm
  set cc := Cent * (1 + i + Λ) + CX * (√(s - i) + (s - i) * √γ) with hcc
  have hMA : M ^ A = Real.exp (Real.log M * A) := Real.rpow_def_of_pos hM A
  have hKe : K = Real.exp (Real.log K) := (Real.exp_log hK).symm
  have hY : K * Real.exp (3 * cc) * card ≤ Real.exp (0.15 * (b * s)) := by
    calc K * Real.exp (3 * cc) * card ≤ K * Real.exp (3 * cc) * M ^ A :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = Real.exp (Real.log K + 3 * cc + A * Λ) := by
          rw [hMA, hKe, ← Real.exp_add, ← Real.exp_add, Real.log_exp, hΛ]
          ring_nf
      _ ≤ Real.exp (0.15 * (b * s)) := Real.exp_le_exp.2 hX
  have hZ : Real.exp (0.15 * (b * s)) * Real.exp (-(2 * b * s)) ≤ Real.exp (-(1.8 * b * s)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h1 : K * Real.exp (3 * cc) * card * Real.exp (-(b * s)) ^ 2 ≤ Real.exp (-(1.8 * b * s)) := by
    rw [hsq]
    exact (mul_le_mul_of_nonneg_right hY (Real.exp_pos _).le).trans hZ
  have h2 : Real.exp (-(Real.exp s / 10)) ^ 4 ≤ Real.exp (-(Real.exp s / 10)) :=
    pow_le_of_le_one hη0.le hη1 (by norm_num)
  linarith

/-- `log 6 ≤ 2`. -/
private theorem increment_log6 : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [e]
  nlinarith

/-- The norm row of (32.10): `log(2 + ‖W^{1/2}CW^{1/2}‖) ≤ C_n(Λ + √u)` for a patch of at most
`M^A` sites, weights at most `K^{1.1}` and entries at most `exp(C₀(Λ + √u))`. -/
private theorem increment_norm_log {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℝ)
    {K M A cK C0 Λ u : ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ K ^ (1.1 : ℝ))
    (hC : ∀ i j, ‖C i j‖ ≤ Real.exp (C0 * (Λ + √u))) (hN : (N : ℝ) ≤ M ^ A) (hK : 0 < K)
    (hKM : K ≤ cK * M) (hM : 0 < M) (hΛ : Λ = Real.log M) (hΛ1 : 1 ≤ Λ) (hA : 0 ≤ A)
    (hcK : 1 ≤ cK) (hC0 : 0 ≤ C0) :
    Real.log (2 + ‖weightA w C‖) ≤ (C0 + A + 4 + 2 * Real.log cK) * (Λ + √u) := by
  have h := weightA_norm_le C w (fun _ => 1) (K ^ (1.1 : ℝ)) _ hw hC (fun _ => by simp)
  rw [diagonal_one, Matrix.one_mul] at h
  have hu := Real.sqrt_nonneg u
  have hb1 : 1 ≤ Real.exp (C0 * (Λ + √u)) := Real.one_le_exp (by positivity)
  have hM1 : 1 ≤ M := by
    by_contra hc
    have : Real.log M < 0 := Real.log_neg hM (by linarith)
    linarith
  have hMA1 : 1 ≤ M ^ A := Real.one_le_rpow hM1 hA
  have hcM1 : 1 ≤ cK * M := by nlinarith
  have hcMp : 1 ≤ (cK * M) ^ (1.1 : ℝ) := Real.one_le_rpow hcM1 (by norm_num)
  have hKp : K ^ (1.1 : ℝ) ≤ (cK * M) ^ (1.1 : ℝ) :=
    Real.rpow_le_rpow hK.le hKM (by norm_num)
  set b := Real.exp (C0 * (Λ + √u)) with hbdef
  have h2 : 2 + ‖weightA w C‖ ≤ 6 * M ^ A * (cK * M) ^ (1.1 : ℝ) * b := by
    have e1 : 4 * (N : ℝ) * K ^ (1.1 : ℝ) * b ≤ 4 * M ^ A * (cK * M) ^ (1.1 : ℝ) * b := by
      gcongr
    have e2 : 2 ≤ 2 * M ^ A * (cK * M) ^ (1.1 : ℝ) * b := by
      have := mul_le_mul hMA1 hcMp zero_le_one (by linarith)
      have := mul_le_mul this hb1 zero_le_one (by positivity)
      linarith
    linarith
  have h3 : Real.log (6 * M ^ A * (cK * M) ^ (1.1 : ℝ) * b) =
      Real.log 6 + A * Λ + 1.1 * (Real.log cK + Λ) + C0 * (Λ + √u) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hM, Real.log_rpow (by positivity),
      Real.log_mul (by positivity) hM.ne', hbdef, Real.log_exp, ← hΛ]
  have h4 := Real.log_le_log (by positivity) h2
  rw [h3] at h4
  have h6 := increment_log6
  have hlcK : 0 ≤ Real.log cK := Real.log_nonneg hcK
  nlinarith

/-- A sequence halving from index `2` on sums to at most twice its value at `2`. -/
private theorem increment_geom (x : ℕ → ℝ) (L : ℕ) (hx : ∀ h, 0 ≤ x h)
    (hstep : ∀ h, 2 ≤ h → h + 1 < L → x (h + 1) ≤ x h / 2) :
    ∑ h ∈ Finset.Ico 2 L, x h ≤ 2 * x 2 := by
  by_cases hL : L ≤ 2
  · rw [Finset.Ico_eq_empty_of_le hL, Finset.sum_empty]
    linarith [hx 2]
  have key : ∀ L', 3 ≤ L' → L' ≤ L → (∑ h ∈ Finset.Ico 2 L', x h) + x (L' - 1) ≤ 2 * x 2 := by
    intro L' hL'
    induction L', hL' using Nat.le_induction with
    | base =>
      intro _
      rw [show Finset.Ico 2 3 = {2} by rfl, Finset.sum_singleton]
      norm_num
      linarith
    | succ L' hL' ih =>
      intro hle
      have h1 := ih (by omega)
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ L'), Nat.add_sub_cancel]
      have h2 := hstep (L' - 1) (by omega) (by omega)
      rw [show L' - 1 + 1 = L' by omega] at h2
      linarith
  have := key L (by omega) le_rfl
  linarith [hx (L - 1)]

/-- The error row of (32.10): `Σ_h 4N K^{1.1}·2e^{-bT_h/5} ≤ M^{-A₁}`. -/
private theorem increment_err_sum {b M A A1 cK K Nc Λ : ℝ} (T : ℕ → ℝ) (ell : ℕ) (hb : 0 < b)
    (hT : ∀ h, 2 ≤ h → h + 1 < ell → 2 * T h ≤ T (h + 1))
    (hT5 : ∀ h, 2 ≤ h → h < ell → 5 ≤ b * T h)
    (hT2 : 5 * (Real.log 16 + 1.1 * Real.log cK + (A + 1.1 + A1) * Λ) ≤ b * T 2)
    (hNcM : Nc ≤ M ^ A) (hK : 0 < K) (hKM : K ≤ cK * M) (hM : 0 < M)
    (hΛ : Λ = Real.log M) (hcK : 1 ≤ cK) :
    ∑ h ∈ Finset.Ico 2 ell, 4 * Nc * K ^ (1.1 : ℝ) * (2 * Real.exp (-(b * T h / 5))) ≤
      M ^ (-A1) := by
  have hx : ∀ h, 0 ≤ Real.exp (-(b * T h / 5)) := fun h => (Real.exp_pos _).le
  have hstep : ∀ h, 2 ≤ h → h + 1 < ell →
      Real.exp (-(b * T (h + 1) / 5)) ≤ Real.exp (-(b * T h / 5)) / 2 := by
    intro h h2 h3
    have e1 := hT h h2 h3
    have e2 := hT5 h h2 (by omega)
    have e3 : Real.exp (-(b * T (h + 1) / 5)) ≤ Real.exp (-(b * T h / 5)) * Real.exp (-1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have e4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9
      norm_num
      linarith
    have := mul_le_mul_of_nonneg_left e4 (hx h)
    linarith
  have hg := increment_geom _ ell hx hstep
  have hsum : ∑ h ∈ Finset.Ico 2 ell, 4 * Nc * K ^ (1.1 : ℝ) * (2 * Real.exp (-(b * T h / 5))) =
      8 * Nc * K ^ (1.1 : ℝ) * ∑ h ∈ Finset.Ico 2 ell, Real.exp (-(b * T h / 5)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [hsum]
  have hKp : K ^ (1.1 : ℝ) ≤ (cK * M) ^ (1.1 : ℝ) :=
    Real.rpow_le_rpow hK.le hKM (by norm_num)
  have hc0 : 0 < cK * M := by positivity
  calc 8 * Nc * K ^ (1.1 : ℝ) * ∑ h ∈ Finset.Ico 2 ell, Real.exp (-(b * T h / 5))
      ≤ 8 * M ^ A * (cK * M) ^ (1.1 : ℝ) * (2 * Real.exp (-(b * T 2 / 5))) := by
        gcongr
    _ = Real.exp (Real.log 16 + A * Λ + 1.1 * (Real.log cK + Λ) - b * T 2 / 5) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
          Real.rpow_def_of_pos hM, Real.rpow_def_of_pos hc0, Real.log_mul (by positivity) hM.ne',
          Real.exp_neg, hΛ]
        field_simp
        ring_nf
    _ ≤ Real.exp (Real.log M * (-A1)) := Real.exp_le_exp.2 (by rw [← hΛ]; nlinarith)
    _ = M ^ (-A1) := (Real.rpow_def_of_pos hM _).symm

/-! ### One level of the increments -/

/-- One level of (32.10) at a fixed history, between the last node `jm` of the leg `rm` before
the restoration at `T_h` and the last node `jp` of the next leg `rp`: from the singular value
bounds of (32.8) on the parts of `F`, the jump bound (32.4) and the propagation on `rp`, the
retained projections have rank at most `q`, and every entry `v_xᵀ(G(T_{h+1}^-) − G(T_h^-))v_z`
of the discarded vectors is at most `2e^{-bT_h/5}`. -/
private theorem increment_level {rm rp : Run l n Ωs} (ω : GridSpace (Site l) n Ωs) {jm jp : ℕ}
    (hBm : rm.BaseOK) (hBp : rp.BaseOK) (hγm : 0 < rm.γ) (hγ : rp.γ = rm.γ) (hE : rp.E = rm.E)
    (htm : rp.t 0 = rm.t jm) (ht0 : 0 ≤ rm.t jm)
    (hgm : (rm.st ω jm).2 ∈ rm.guard ω (rm.k₀ + jm))
    (hgp : ∀ j ≤ jp, (rp.st ω j).1 = true ∧ (rp.st ω j).2 ∈ rp.guard ω (rp.k₀ + j))
    {cc : ℝ} (hcc : LogCapLe (rm.dat ω jm) cc) {F : Finset (Site l)} {η : ℝ} (hη : 0 ≤ η)
    (hJ : OpNormLe (((rp.dat ω 0).G - (rm.dat ω jm).G) * projOn F) η)
    (pt : Site l → ℕ) {c b : ℝ} {q : ℕ}
    (PrS : Finset (Site l) → Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℝ)
    (hPrS : ∀ S (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l), RealSym H → 0 < d.β →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      IsProjOn S (PrS S (Rmat d * d.G)) ∧
      (∀ y, Rq d (realVec (discVec S (PrS S (Rmat d * d.G)) y)) ≤ c ^ 2) ∧
      ∀ q : ℕ, sv (Rmat d * d.G * projOn S) q ≤ c → (PrS S (Rmat d * d.G)).rank ≤ q)
    (hsv : ∀ x ∈ F, sv (Rmat (rm.dat ω jm) * (rm.dat ω jm).G *
      projOn (F.filter fun y => pt y = pt x)) q ≤ c)
    (hrow1 : c ^ 2 + η ≤ 2 * Real.exp (-(2 * b * rp.t 0)))
    (hrow2 : 8 * ((rm.dat ω jm).m * Real.exp (3 * cc) * F.card * c ^ 2) + 8 * η ^ 4 ≤
      16 * Real.exp (-(1.8 * b * rp.t 0)))
    (hθ : η ≤ Real.exp (-(b * rp.t 0 / 5))) (V : Site l → Site l → ℝ)
    (hV : ∀ x ∈ F, V x = discVec (F.filter fun y => pt y = pt x)
      (PrS (F.filter fun y => pt y = pt x) (Rmat (rm.dat ω jm) * (rm.dat ω jm).G)) x)
    (hprop : ∀ x ∈ F, ∀ z ∈ F,
      ¬ ((∀ j ≤ jp, (rp.st ω j).1 = true ∧ (rp.st ω j).2 ∈ rp.guard ω (rp.k₀ + j)) ∧
        (∀ ξ ∈ ({V x, V z} : Set (Site l → ℝ)),
          Rq (rp.dat ω 0) (realVec ξ) ≤ 2 * Real.exp (-(2 * b * rp.t 0)) ∧
          Fq (rp.dat ω 0) (realVec ξ) ≤ 16 * Real.exp (-(1.8 * b * rp.t 0))) ∧
        ∃ j ≤ jp, Real.exp (-(b * rp.t 0 / 5)) <
          ‖realVec (V x) ⬝ᵥ ((rp.dat ω j).G *ᵥ realVec (V z)) -
            realVec (V x) ⬝ᵥ ((rp.dat ω 0).G *ᵥ realVec (V z))‖)) :
    (∀ S, IsProjOn S (PrS S (Rmat (rm.dat ω jm) * (rm.dat ω jm).G))) ∧
    (∀ x ∈ F, (PrS (F.filter fun y => pt y = pt x)
      (Rmat (rm.dat ω jm) * (rm.dat ω jm).G)).rank ≤ q) ∧
    ∀ x ∈ F, ∀ z ∈ F,
      ‖realVec (V x) ⬝ᵥ (((rp.dat ω jp).G - (rm.dat ω jm).G) *ᵥ realVec (V z))‖ ≤
        2 * Real.exp (-(b * rp.t 0 / 5)) := by
  have hm := increment_statePt rm hBm hγm ω jm hgm
  have hγp : 0 < rp.γ := hγ ▸ hγm
  have hp0 := increment_statePt rp hBp hγp ω 0 (hgp 0 (Nat.zero_le _)).2
  rw [hE] at hp0
  obtain ⟨hym, -, -, -⟩ := unifLegGood_guard_pos rm hBm hγm ω jm hgm
  obtain ⟨hyp, -, -, -⟩ := unifLegGood_guard_pos rp hBp hγp ω 0 (hgp 0 (Nat.zero_le _)).2
  have hmm : (rp.dat ω 0).m = (rm.dat ω jm).m := by
    change 1 / rp.γ = 1 / rm.γ
    rw [hγ]
  have hββ : (rp.dat ω 0).β = (rm.dat ω jm).β := by
    change remVar rp.γ (rp.t 0) = remVar rm.γ (rm.t jm)
    rw [hγ, htm]
  have hmβ : (rm.dat ω jm).m * (rm.dat ω jm).β ≤ 1 := by
    change 1 / rm.γ * remVar rm.γ (rm.t jm) ≤ 1
    rw [remVar, one_div, inv_mul_cancel_left₀ hγm.ne']
    exact Real.exp_le_one_iff.2 (by linarith)
  have hP := fun S => hPrS S _ _ _ hm.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
  refine ⟨fun S => (hP S).1, fun x hx => (hP _).2.2 q (hsv x hx), ?_⟩
  have hstart : ∀ x ∈ F, Rq (rp.dat ω 0) (realVec (V x)) ≤ 2 * Real.exp (-(2 * b * rp.t 0)) ∧
      Fq (rp.dat ω 0) (realVec (V x)) ≤ 16 * Real.exp (-(1.8 * b * rp.t 0)) ∧
      l2sq (realVec (V x)) ≤ 1 ∧ ∀ y ∉ F, V x y = 0 := by
    intro x hx
    have hSF : (F.filter fun y => pt y = pt x) ⊆ F := Finset.filter_subset _ _
    have hPj := hP (F.filter fun y => pt y = pt x)
    have hsupp : ∀ y ∉ F.filter (fun y => pt y = pt x), V x y = 0 := fun y hy => by
      rw [hV x hx]
      exact increment_discVec_supp hPj.1 x y hy
    have hn : l2sq (realVec (V x)) ≤ 1 := by
      rw [hV x hx]
      exact increment_discVec_norm hPj.1 x
    have hR : Rq (rm.dat ω jm) (realVec (V x)) ≤ c ^ 2 := by
      rw [hV x hx]
      exact hPj.2.1 x
    obtain ⟨h1, h2⟩ := increment_start hm hp0 hmm hββ hym hyp hmβ hcc hSF hη hJ (V x) hn hsupp hR
    have hcard : ((F.filter fun y => pt y = pt x).card : ℝ) ≤ F.card :=
      Nat.cast_le.2 (Finset.card_le_card hSF)
    have h3 : (rm.dat ω jm).m * Real.exp (3 * cc) * (F.filter fun y => pt y = pt x).card * c ^ 2 ≤
        (rm.dat ω jm).m * Real.exp (3 * cc) * F.card * c ^ 2 := by
      have := hm.2.1
      gcongr
    refine ⟨by linarith, by linarith, hn, fun y hy => hsupp y fun h => hy (hSF h)⟩
  intro x hx z hz
  obtain ⟨hRx, hFx, hnx, -⟩ := hstart x hx
  obtain ⟨hRz, hFz, hnz, hsz⟩ := hstart z hz
  have hall : ∀ j ≤ jp, ‖realVec (V x) ⬝ᵥ ((rp.dat ω j).G *ᵥ realVec (V z)) -
      realVec (V x) ⬝ᵥ ((rp.dat ω 0).G *ᵥ realVec (V z))‖ ≤ Real.exp (-(b * rp.t 0 / 5)) := by
    intro j hj
    by_contra hc
    refine hprop x hx z hz ⟨hgp, fun ξ hξ => ?_, j, hj, lt_of_not_ge hc⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hξ
    rcases hξ with rfl | rfl
    · exact ⟨hRx, hFx⟩
    · exact ⟨hRz, hFz⟩
  have h1 := hall jp le_rfl
  have h2 := increment_entry_le hη hJ hnx hnz fun y hy => by
    rw [realVec, hsz y hy, Complex.ofReal_zero]
  have e : realVec (V x) ⬝ᵥ (((rp.dat ω jp).G - (rm.dat ω jm).G) *ᵥ realVec (V z)) =
      (realVec (V x) ⬝ᵥ ((rp.dat ω jp).G *ᵥ realVec (V z)) -
        realVec (V x) ⬝ᵥ ((rp.dat ω 0).G *ᵥ realVec (V z))) +
      realVec (V x) ⬝ᵥ (((rp.dat ω 0).G - (rm.dat ω jm).G) *ᵥ realVec (V z)) := by
    rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub]
    ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- A projection on the empty set vanishes. -/
private theorem increment_rank_empty {S : Finset (Site l)} {Pr : Matrix (Site l) (Site l) ℝ}
    (h : IsProjOn S Pr) (hS : S = ∅) (q : ℕ) : Pr.rank ≤ q := by
  have : Pr = 0 := by
    ext x z
    exact h.2.2 x z (Or.inl (by simp [hS]))
  rw [this, rank_zero]
  exact Nat.zero_le _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- (32.10) at a fixed history from its levels: the splitting of every increment, the norm row
from (32.6) [growth:local], and the sum of the errors. -/
private theorem increment_fact {R : LegRun l n Ωs} {ω : GridSpace (Site l) n Ωs} {T : ℕ → ℝ}
    {m : ℕ → ℕ} {ell : ℕ} {F : Finset (Site l)} {w : Site l → ℝ} {a A A1 K M b C0 cK : ℝ}
    {q : ℕ} (pt : ℕ → Site l → ℕ) (Pr : ℕ → ℕ → Matrix (Site l) (Site l) ℝ)
    (hpt : ∀ h, 2 ≤ h → h < ell → ∀ x ∈ F, pt h x < m (h - 1))
    (hPr : ∀ h, 2 ≤ h → h < ell → ∀ k, IsProjOn (F.filter fun y => pt h y = k) (Pr h k))
    (hrk : ∀ h, 2 ≤ h → h < ell → ∀ x ∈ F, (Pr h (pt h x)).rank ≤ q) (hq : q ≤ ⌊a * K⌋₊)
    (hent : ∀ h, 2 ≤ h → h < ell → ∀ x ∈ F, ∀ z ∈ F,
      ‖realVec (discVec (F.filter fun y => pt h y = pt h x) (Pr h (pt h x)) x) ⬝ᵥ
        (((gIn R ω (h + 1)).G - (gIn R ω h).G) *ᵥ
          realVec (discVec (F.filter fun y => pt h y = pt h z) (Pr h (pt h z)) z))‖ ≤
        2 * Real.exp (-(b * T h / 5)))
    (hret : ∀ h, R.ret h ≤ R.ret (h + 1)) (hloc : LocalFact C0 (Real.log M) R ω T ell F)
    (hcard : (F.card : ℝ) ≤ M ^ A) (hw0 : ∀ x, 0 ≤ w x) (hwK : ∑ x ∈ F, w x ≤ K ^ (1.1 : ℝ))
    (hb : 0 < b) (hTs : ∀ h, 2 ≤ h → h + 1 < ell → 2 * T h ≤ T (h + 1))
    (hT5 : ∀ h, 2 ≤ h → h < ell → 5 ≤ b * T h)
    (hT2 : 5 * (Real.log 16 + 1.1 * Real.log cK + (A + 1.1 + A1) * Real.log M) ≤ b * T 2)
    (hK : 0 < K) (hKM : K ≤ cK * M) (hM : 0 < M) (hΛ1 : 1 ≤ Real.log M) (hA : 0 ≤ A)
    (hcK : 1 ≤ cK) (hC0 : 0 ≤ C0) :
    IncrFact a A1 (C0 + A + 4 + 2 * Real.log cK) K M R ω T m ell F w := by
  intro N e w' hsub
  obtain ⟨hinj, hsub⟩ := hsub
  have hNF : N ≤ F.card := by
    have := Fintype.card_le_of_injective (fun i => (⟨e i, (hsub i).1⟩ : F))
      fun i j h => hinj (Subtype.ext_iff.1 h)
    simpa using this
  have hN : (N : ℝ) ≤ M ^ A := (Nat.cast_le.2 hNF).trans hcard
  have hw' : ∀ i, 0 ≤ w' i ∧ w' i ≤ K ^ (1.1 : ℝ) := fun i =>
    ⟨(hsub i).2.1, (hsub i).2.2.trans ((Finset.single_le_sum (fun x _ => hw0 x)
      (hsub i).1).trans hwK)⟩
  have hstep : ∀ h, ∃ L E : Matrix (Fin N) (Fin N) ℂ, 2 ≤ h → h < ell →
      weightA w' (patchC (gIn R ω (h + 1)) e) - weightA w' (patchC (gIn R ω h) e) = L + E ∧
      L.rank ≤ 2 * ⌊a * K⌋₊ * m (h - 1) ∧
      ‖E‖ ≤ 4 * N * K ^ (1.1 : ℝ) * (2 * Real.exp (-(b * T h / 5))) := by
    intro h
    by_cases hh : 2 ≤ h ∧ h < ell
    · have hrk' : ∀ k < m (h - 1), (Pr h k).rank ≤ q := by
        intro k _
        by_cases hk : ∃ x ∈ F, pt h x = k
        · obtain ⟨x, hx, rfl⟩ := hk
          exact hrk h hh.1 hh.2 x hx
        · refine increment_rank_empty (hPr h hh.1 hh.2 k) ?_ q
          ext y
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          exact fun hy hyk => hk ⟨y, hy, hyk⟩
      obtain ⟨L, E, h1, h2, h3⟩ := increment_decomp ((gIn R ω (h + 1)).G - (gIn R ω h).G) F
        (pt h) (m (h - 1)) q (Pr h) (hpt h hh.1 hh.2) (hPr h hh.1 hh.2) hrk' e
        (fun i => (hsub i).1) w' (K ^ (1.1 : ℝ)) _ hw' (hent h hh.1 hh.2)
      refine ⟨L, E, fun _ _ => ⟨?_, h2.trans ?_, h3⟩⟩
      · rw [← h1, ← increment_weightA_sub]
        rfl
      · have := Nat.mul_le_mul_right (m (h - 1)) (Nat.mul_le_mul_left 2 hq)
        linarith [Nat.mul_comm (2 * m (h - 1)) q, Nat.mul_assoc 2 (m (h - 1)) q,
          Nat.mul_comm (m (h - 1)) q]
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hh⟩
  choose L E hLE using hstep
  refine ⟨L, E, fun h h1 h2 => ⟨(hLE h h1 h2).1, (hLE h h1 h2).2.1, ?_⟩, ?_⟩
  · have hC : ∀ i j, ‖patchC (gIn R ω (h + 1)) e i j‖ ≤
        Real.exp (C0 * (Real.log M + √(T (h + 1)))) := by
      intro i j
      have := ((hloc h h2 (R.ret (h + 1)) (hret h) le_rfl (e i) (hsub i).1).2 (e j) (hsub j).1)
      rw [Real.log_le_iff_le_exp (by positivity)] at this
      have e1 : patchC (gIn R ω (h + 1)) e i j = (R.datAt ω h (R.ret (h + 1))).G (e i) (e j) :=
        rfl
      rw [e1]
      linarith
    exact increment_norm_log _ w' hw' hC hN hK hKM hM rfl hΛ1 hA hcK hC0
  · calc ∑ h ∈ Finset.Ico 2 ell, ‖E h‖
        ≤ ∑ h ∈ Finset.Ico 2 ell, 4 * N * K ^ (1.1 : ℝ) * (2 * Real.exp (-(b * T h / 5))) :=
          Finset.sum_le_sum fun h hh =>
            (hLE h (Finset.mem_Ico.1 hh).1 (Finset.mem_Ico.1 hh).2).2.2
      _ ≤ M ^ (-A1) := increment_err_sum T ell hb hTs hT5 hT2 hN hK hKM hM rfl hcK

/-! ### The parts, the projections and the failure events -/

open scoped Classical in
/-- A cover of `T` by `m` parts of diameter at most `Dm`, when there is one. -/
def increment_pt (Dm : ℝ) (mm : ℕ) (T : Finset (Site l)) : Site l → ℕ :=
  if h : Covered T Dm mm then Classical.choose h else fun _ => 0

/-- The part of `x` in that cover, empty off `T`. -/
def increment_part (Dm : ℝ) (mm : ℕ) (x : Site l) (T : Finset (Site l)) : Finset (Site l) :=
  if x ∈ T then T.filter fun y => increment_pt Dm mm T y = increment_pt Dm mm T x else ∅

/-- The retained projection of `increment_retained_split` at the threshold `c`. -/
def increment_pr (c : ℝ) (S : Finset (Site l)) :
    Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℝ :=
  if hc : 0 ≤ c then Classical.choose (increment_retained_split l S c hc) else fun _ => 0

/-- `RG` at `T_h^-`, on the last node of the leg `h - 1`. -/
def increment_M (R : LegRun l n Ωs) (h : ℕ) (ω : GridSpace (Site l) n Ωs) :
    Matrix (Site l) (Site l) ℂ :=
  Rmat ((R.leg (h - 1)).dat ω (R.ret h - R.ret (h - 1))) *
    ((R.leg (h - 1)).dat ω (R.ret h - R.ret (h - 1))).G

/-- The discarded vector `(P_{F'} − Π)e_x` of the part `F'` of `x` at level `h`. -/
def increment_vec (R : LegRun l n Ωs) (T : ℕ → ℝ) (b M Adiam : ℝ) (m : ℕ → ℕ) (h : ℕ)
    (x : Site l) (F : GridSpace (Site l) n Ωs → Finset (Site l)) (ω : GridSpace (Site l) n Ωs) :
    Site l → ℝ :=
  discVec (increment_part (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) x (F ω))
    (increment_pr (Real.exp (-(b * T h)))
      (increment_part (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) x (F ω))
      (increment_M R h ω)) x

/-- The failure event of (32.8) [growth:discard] on the part of `x` at level `h`. -/
def increment_bad1 (pr : GrowPar) (R : LegRun l n Ωs) (T : ℕ → ℝ) (a b0 M A Adiam : ℝ)
    (m : ℕ → ℕ) (sc : ℕ → Schedule) (Gs : ℕ → ℕ → Spatial.CellGrid l)
    (F : GridSpace (Site l) n Ωs → Finset (Site l)) (h : ℕ) (x : Site l) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | LegGood pr (R.leg (h - 1)) ω ((R.leg (h - 1)).t 0) (Real.log M) (R.ret h - R.ret (h - 1)) ∧
    LegNodes pr (R.leg (h - 1)) ω ((R.leg (h - 1)).t 0) (sc (h - 1)) (Gs (h - 1))
      (R.ret h - R.ret (h - 1)) ∧
    (((fun ω => increment_part (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) x (F ω))
      ω).card : ℝ) ≤ M ^ A ∧
    (∀ y ∈ (fun ω => increment_part (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) x (F ω)) ω,
      ∀ z ∈ (fun ω => increment_part (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) x (F ω)) ω,
        (torusDist y z : ℝ) ≤ M ^ Adiam * Real.exp (12 * (R.leg (h - 1)).t 0)) ∧
    Real.exp (-(b0 * (R.leg (h - 1)).t (R.ret h - R.ret (h - 1)))) <
      sv (Rmat ((R.leg (h - 1)).dat ω (R.ret h - R.ret (h - 1))) *
        ((R.leg (h - 1)).dat ω (R.ret h - R.ret (h - 1))).G *
        projOn ((fun ω => increment_part (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) x
          (F ω)) ω))
        (⌊a * (1 / (R.leg (h - 1)).γ)⌋₊ - 1)}

/-- The failure event of the propagation on the leg `h` for the discarded vectors of `x`, `z`. -/
def increment_bad2 (R : LegRun l n Ωs) (T : ℕ → ℝ) (b M Adiam : ℝ) (m : ℕ → ℕ)
    (F : GridSpace (Site l) n Ωs → Finset (Site l)) (h : ℕ) (x z : Site l) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | (∀ j ≤ R.ret (h + 1) - R.ret h, ((R.leg h).st ω j).1 = true ∧
      ((R.leg h).st ω j).2 ∈ (R.leg h).guard ω ((R.leg h).k₀ + j)) ∧
    (∀ ξ ∈ ({increment_vec R T b M Adiam m h x F ω, increment_vec R T b M Adiam m h z F ω} :
        Set (Site l → ℝ)),
      Rq ((R.leg h).dat ω 0) (realVec ξ) ≤ 2 * Real.exp (-(2 * b * (R.leg h).t 0)) ∧
      Fq ((R.leg h).dat ω 0) (realVec ξ) ≤ 16 * Real.exp (-(1.8 * b * (R.leg h).t 0))) ∧
    ∃ j ≤ R.ret (h + 1) - R.ret h, Real.exp (-(b * (R.leg h).t 0 / 5)) <
      ‖realVec (increment_vec R T b M Adiam m h x F ω) ⬝ᵥ
          (((R.leg h).dat ω j).G *ᵥ realVec (increment_vec R T b M Adiam m h z F ω)) -
        realVec (increment_vec R T b M Adiam m h x F ω) ⬝ᵥ
          (((R.leg h).dat ω 0).G *ᵥ realVec (increment_vec R T b M Adiam m h z F ω))‖}

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The cover of `increment_pt`. -/
private theorem increment_pt_spec {Dm : ℝ} {mm : ℕ} {T : Finset (Site l)} (h : Covered T Dm mm) :
    (∀ x ∈ T, increment_pt Dm mm T x < mm) ∧
      ∀ x ∈ T, ∀ z ∈ T, increment_pt Dm mm T x = increment_pt Dm mm T z →
        (torusDist x z : ℝ) ≤ Dm := by
  rw [increment_pt, dite_eq_left h]
  exact Classical.choose_spec h

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The part of a site of `T`. -/
private theorem increment_part_eq {Dm : ℝ} {mm : ℕ} {T : Finset (Site l)} {x : Site l}
    (hx : x ∈ T) :
    increment_part Dm mm x T =
      T.filter fun y => increment_pt Dm mm T y = increment_pt Dm mm T x := by
  rw [increment_part, ite_eq_left hx]

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The part of `x` lies in `T`. -/
private theorem increment_part_sub {Dm : ℝ} {mm : ℕ} (T : Finset (Site l)) (x : Site l) :
    increment_part Dm mm x T ⊆ T := by
  rw [increment_part]
  split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The projections of `increment_pr` are measurable and retained as in
`increment_retained_split`. -/
private theorem increment_pr_spec {c : ℝ} (hc : 0 ≤ c) (S : Finset (Site l)) :
    Measurable (increment_pr c S) ∧ (∀ M, IsProjOn S (increment_pr c S M)) ∧
      ∀ (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l), RealSym H → 0 < d.β →
        IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
        (∀ y, Rq d (realVec (discVec S (increment_pr c S (Rmat d * d.G)) y)) ≤ c ^ 2) ∧
        ∀ q : ℕ, sv (Rmat d * d.G * projOn S) q ≤ c →
          (increment_pr c S (Rmat d * d.G)).rank ≤ q := by
  rw [increment_pr, dite_eq_left hc]
  exact Classical.choose_spec (increment_retained_split l S c hc)

/-- The node times of the legs: `t` of the leg `i` at the return node `j ≥ i` is `T_j`. -/
private theorem increment_times {R : LegRun l n Ωs} {T : ℕ → ℝ} (hOK : R.OK)
    (hT : ∀ i, T i = gridTime (R.leg 0).g (R.ret i)) {i j : ℕ} (hij : i ≤ j) :
    (R.leg i).t (R.ret j - R.ret i) = T j := by
  rw [Run.t, hOK.2.1 i, (hOK.2.2.1 i).2.2.2.1, Nat.add_sub_cancel' (hOK.1.monotone hij), hT]

/-- The start time of the leg `i` is `T_i`. -/
private theorem increment_time0 {R : LegRun l n Ωs} {T : ℕ → ℝ} (hOK : R.OK)
    (hT : ∀ i, T i = gridTime (R.leg 0).g (R.ret i)) (i : ℕ) : (R.leg i).t 0 = T i := by
  have := increment_times hOK hT (le_refl i)
  rwa [Nat.sub_self] at this

/-- One level `2 ≤ h < ℓ` of (32.10) at a history of the good event outside the failure events
of the level. -/
private theorem increment_level_at (pr : GrowPar) (hCent : 1 ≤ pr.Cent) (hCX : 1 ≤ pr.CX)
    (hcK : 1 ≤ pr.cK) {a b0 b A Adiam C1 Rs Cbar ε cvol AF N0 D : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) (hbb0 : b ≤ b0) (hA : 0 ≤ A) (hC1 : 2 ≤ C1) (hRs40 : 40 ≤ Rs)
    (hRs1 : 20 * (Real.log pr.cK + 1 + A + 9 * pr.Cent) / b ≤ Rs)
    (hRs2 : (60 * pr.CX / b) ^ 2 ≤ Rs) (hcv : cvol ≤ (b / (60 * pr.CX)) ^ 2)
    {R : LegRun l n Ωs} {Ng M : ℝ} {T : ℕ → ℝ} {sc : ℕ → Schedule}
    {Gs : ℕ → ℕ → Spatial.CellGrid l} {ell : ℕ} {m : ℕ → ℕ}
    {F : GridSpace (Site l) n Ωs → Finset (Site l)} {w : GridSpace (Site l) n Ωs → Site l → ℝ}
    (hRun : GrowthRun pr C1 Rs Cbar ε cvol AF N0 D R Ng M T sc ell) (ω : GridSpace (Site l) n Ωs)
    (hGood : GrowthGood pr R ω T (Real.log M) sc Gs ell)
    (hCand : CandOK A Adiam (1 / (R.leg 0).γ) M T m ell (F ω) (w ω))
    (hSurv : Survives R ω T ell (F ω)) {h : ℕ} (h2 : 2 ≤ h) (h3 : h < ell)
    (hn1 : ∀ x, ω ∉ increment_bad1 pr R T a b0 M A Adiam m sc Gs F h x)
    (hn2 : ∀ x z, ω ∉ increment_bad2 R T b M Adiam m F h x z) :
    (∀ S, IsProjOn S (increment_pr (Real.exp (-(b * T h))) S (increment_M R h ω))) ∧
    (∀ x ∈ F ω, (increment_pr (Real.exp (-(b * T h)))
      ((F ω).filter fun y =>
        increment_pt (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) (F ω) y =
          increment_pt (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) (F ω) x)
      (increment_M R h ω)).rank ≤ ⌊a * (1 / (R.leg 0).γ)⌋₊ - 1) ∧
    ∀ x ∈ F ω, ∀ z ∈ F ω,
      ‖realVec (increment_vec R T b M Adiam m h x F ω) ⬝ᵥ
        ((((R.leg h).dat ω (R.ret (h + 1) - R.ret h)).G -
          ((R.leg (h - 1)).dat ω (R.ret h - R.ret (h - 1))).G) *ᵥ
          realVec (increment_vec R T b M Adiam m h z F ω))‖ ≤ 2 * Real.exp (-(b * T h / 5)) := by
  obtain ⟨⟨hOK, hRH, hT, -, -, hMass⟩, hSch⟩ := hRun
  obtain ⟨hMlog, -, hKM⟩ := hMass
  have hTlog := sched_log_le hC1 (by linarith) hMlog hSch
  obtain ⟨-, -, -, hTRs, -, -, -, -, hpK⟩ := hSch
  have hγ0 : 0 < (R.leg 0).γ := (hRH 0).2.2.2.2.1.1
  have hK : 0 < 1 / (R.leg 0).γ := by positivity
  have hM : 0 < M := by
    by_contra hc
    have : pr.cK * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hc)
    linarith
  have hp1 : 1 ≤ pVol l := by
    have : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
      nlinarith)
    rw [pVol]
    linarith
  have hγc : (R.leg 0).γ ≤ cvol := by
    have h1 : 1 ≤ cvol * (1 / (R.leg 0).γ) := hp1.trans hpK
    rw [mul_one_div, le_div_iff₀ hγ0, one_mul] at h1
    exact h1
  have h1 : 1 ≤ h - 1 := by omega
  have hh : h - 1 + 1 = h := by omega
  have hγm : 0 < (R.leg (h - 1)).γ := (hRH (h - 1)).2.2.2.2.1.1
  have hγm0 : (R.leg (h - 1)).γ = (R.leg 0).γ := (hOK.2.2.1 (h - 1)).2.1
  have hγeq : (R.leg h).γ = (R.leg (h - 1)).γ := by rw [(hOK.2.2.1 h).2.1, hγm0]
  have hEeq : (R.leg h).E = (R.leg (h - 1)).E :=
    (hOK.2.2.1 h).1.trans (hOK.2.2.1 (h - 1)).1.symm
  have htm' : (R.leg (h - 1)).t (R.ret h - R.ret (h - 1)) = T h :=
    increment_times hOK hT (by omega)
  have htp : (R.leg h).t 0 = T h := increment_time0 hOK hT h
  have htm0 : (R.leg (h - 1)).t 0 = T (h - 1) := increment_time0 hOK hT (h - 1)
  have htm : (R.leg h).t 0 = (R.leg (h - 1)).t (R.ret h - R.ret (h - 1)) := htp.trans htm'.symm
  have hRsT : Rs * T (h - 1) ≤ T h := by
    have := hTRs (h - 1) h1 (by omega)
    rwa [hh] at this
  have hΛi : Real.log M ≤ T (h - 1) := hTlog (h - 1) h1 (by omega)
  have hTh0 : 0 ≤ T h := by nlinarith
  have hLGm := hGood.1 (h - 1) (by omega)
  rw [hh] at hLGm
  obtain ⟨-, hgm, hcc⟩ := hLGm _ le_rfl
  rw [htm0, htm'] at hcc
  have hLGp := hGood.1 h h3
  have hgp : ∀ j ≤ R.ret (h + 1) - R.ret h, ((R.leg h).st ω j).1 = true ∧
      ((R.leg h).st ω j).2 ∈ (R.leg h).guard ω ((R.leg h).k₀ + j) :=
    fun j hj => ⟨(hLGp j hj).1, (hLGp j hj).2.1⟩
  have hJ := hGood.2.2.1 h (by omega) h3 (F ω) fun x z u hxz hu =>
    (Real.exp_le_exp.2 (by nlinarith)).trans (hSurv h (by omega) h3 x z u hxz hu)
  have e1 : gOut R ω h = (R.leg h).dat ω 0 := by
    simp only [gOut, LegRun.datAt, Nat.sub_self]
  rw [e1] at hJ
  -- the cover of level `h - 1`
  set Dm := M ^ Adiam * Real.exp (12 * T (h - 1)) with hDm
  have hcov := increment_pt_spec (hCand.2.2.2 (h - 1) h1 (by omega))
  set pt := increment_pt Dm (m (h - 1)) (F ω) with hpt
  set c := Real.exp (-(b * T h)) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  -- (32.8) on the parts
  have hsv : ∀ x ∈ F ω, sv (Rmat ((R.leg (h - 1)).dat ω (R.ret h - R.ret (h - 1))) *
      ((R.leg (h - 1)).dat ω (R.ret h - R.ret (h - 1))).G *
      projOn ((F ω).filter fun y => pt y = pt x)) (⌊a * (1 / (R.leg 0).γ)⌋₊ - 1) ≤ c := by
    intro x hx
    have hnot := hn1 x
    simp only [increment_bad1, Set.mem_ofPred_eq, not_and, not_lt] at hnot
    have hpe : increment_part Dm (m (h - 1)) x (F ω) = (F ω).filter fun y => pt y = pt x :=
      increment_part_eq hx
    have hA1 : LegGood pr (R.leg (h - 1)) ω ((R.leg (h - 1)).t 0) (Real.log M)
        (R.ret h - R.ret (h - 1)) := by
      rw [htm0]
      exact hLGm
    have hA2 : LegNodes pr (R.leg (h - 1)) ω ((R.leg (h - 1)).t 0) (sc (h - 1)) (Gs (h - 1))
        (R.ret h - R.ret (h - 1)) := by
      have := hGood.2.1 (h - 1) h1 (by omega)
      rw [hh] at this
      rw [htm0]
      exact this
    have hA3 : ((increment_part Dm (m (h - 1)) x (F ω)).card : ℝ) ≤ M ^ A :=
      (Nat.cast_le.2 (Finset.card_le_card (increment_part_sub _ _))).trans hCand.1
    have hA4 : ∀ y ∈ increment_part Dm (m (h - 1)) x (F ω),
        ∀ z ∈ increment_part Dm (m (h - 1)) x (F ω),
        (torusDist y z : ℝ) ≤ M ^ Adiam * Real.exp (12 * (R.leg (h - 1)).t 0) := by
      intro y hy z hz
      rw [hpe, Finset.mem_filter] at hy hz
      rw [htm0]
      exact hcov.2 y hy.1 z hz.1 (hy.2.trans hz.2.symm)
    have h5 := hnot hA1 hA2 hA3 hA4
    rw [hpe, htm', hγm0] at h5
    refine h5.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  -- the rows J1–J3
  have hmK : ((R.leg (h - 1)).dat ω (R.ret h - R.ret (h - 1))).m = 1 / (R.leg 0).γ := by
    change 1 / (R.leg (h - 1)).γ = 1 / (R.leg 0).γ
    rw [hγm0]
  obtain ⟨hr1, hr2, hr3⟩ := increment_rows_J (i := T (h - 1)) (s := T h) (Λ := Real.log M)
    (K := 1 / (R.leg 0).γ) (M := M) (γ := (R.leg (h - 1)).γ) (cvol := cvol)
    (card := ((F ω).card : ℝ)) hb hb1 hRs40 hRs1 hRs2 hcv (hγm0 ▸ hγc) hK hKM hM rfl hMlog
    hΛi hRsT hA hcK hCent hCX hCand.1
  rw [← hmK] at hr2
  have hlev := increment_level (rm := R.leg (h - 1)) (rp := R.leg h) ω (hRH (h - 1)).2.1
    (hRH h).2.1 hγm hγeq hEeq htm (by rw [htm']; exact hTh0) hgm hgp hcc (Real.exp_pos _).le hJ
    pt (c := c) (b := b) (q := ⌊a * (1 / (R.leg 0).γ)⌋₊ - 1) (fun S => increment_pr c S)
    (fun S H E d hH hβ hν hG => ⟨(increment_pr_spec hc0 S).2.1 _,
      (increment_pr_spec hc0 S).2.2 H E d hH hβ hν hG⟩) hsv (by rw [htp]; exact hr1)
    (by rw [htp]; exact hr2)
    (by rw [htp]; exact hr3) (fun x => increment_vec R T b M Adiam m h x F ω)
    (fun x hx => by simp only [increment_vec]; rw [increment_part_eq hx]; rfl)
    (fun x _ z _ => hn2 x z)
  refine ⟨hlev.1, hlev.2.1, fun x hx z hz => ?_⟩
  have := hlev.2.2 x hx z hz
  rwa [htp] at this

/-- (32.10) at a history of the good event outside all failure events. -/
private theorem increment_pointwise (pr : GrowPar) (hCent : 1 ≤ pr.Cent) (hCX : 1 ≤ pr.CX)
    (hcK : 1 ≤ pr.cK) {a b0 b A Adiam A1 C1 Rs Cbar C0 ε cvol AF N0 D : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) (hbb0 : b ≤ b0) (hA : 0 ≤ A) (hC1 : 2 ≤ C1) (hC0 : 1 ≤ C0) (hA1 : A + 3 < A1)
    (hRs40 : 40 ≤ Rs) (hRs1 : 20 * (Real.log pr.cK + 1 + A + 9 * pr.Cent) / b ≤ Rs)
    (hRs2 : (60 * pr.CX / b) ^ 2 ≤ Rs)
    (hRs3 : 5 * (Real.log 16 + 1.1 * Real.log pr.cK + A + 1.1 + A1) / b ≤ Rs)
    (hcv : cvol ≤ (b / (60 * pr.CX)) ^ 2) {R : LegRun l n Ωs} {Ng M : ℝ} {T : ℕ → ℝ}
    {sc : ℕ → Schedule} {Gs : ℕ → ℕ → Spatial.CellGrid l} {ell : ℕ} {m : ℕ → ℕ}
    {F : GridSpace (Site l) n Ωs → Finset (Site l)} {w : GridSpace (Site l) n Ωs → Site l → ℝ}
    (hRun : GrowthRun pr C1 Rs Cbar ε cvol AF N0 D R Ng M T sc ell) (ω : GridSpace (Site l) n Ωs)
    (hGood : GrowthGood pr R ω T (Real.log M) sc Gs ell)
    (hCand : CandOK A Adiam (1 / (R.leg 0).γ) M T m ell (F ω) (w ω))
    (hSurv : Survives R ω T ell (F ω)) (hLoc : LocalFact C0 (Real.log M) R ω T ell (F ω))
    (hn1 : ∀ h, 2 ≤ h → h < ell → ∀ x, ω ∉ increment_bad1 pr R T a b0 M A Adiam m sc Gs F h x)
    (hn2 : ∀ h, 2 ≤ h → h < ell → ∀ x z, ω ∉ increment_bad2 R T b M Adiam m F h x z) :
    IncrFact a A1 (C0 + A + 4 + 2 * Real.log pr.cK) (1 / (R.leg 0).γ) M R ω T m ell (F ω)
      (w ω) := by
  have hlev := fun h (h2 : 2 ≤ h) (h3 : h < ell) => increment_level_at pr hCent hCX hcK hb hb1
    hbb0 hA hC1 hRs40 hRs1 hRs2 hcv hRun ω hGood hCand hSurv h2 h3 (hn1 h h2 h3) (hn2 h h2 h3)
  obtain ⟨⟨hOK, hRH, -, -, -, hMass⟩, hSch⟩ := hRun
  obtain ⟨hMlog, -, hKM⟩ := hMass
  have hTlog := sched_log_le hC1 (by linarith) hMlog hSch
  obtain ⟨hell3, hT1, -, hTRs, -, -, -, -, -⟩ := hSch
  have hγ0 : 0 < (R.leg 0).γ := (hRH 0).2.2.2.2.1.1
  have hK : 0 < 1 / (R.leg 0).γ := by positivity
  have hM : 0 < M := by
    by_contra hc
    have : pr.cK * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hc)
    linarith
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hlcK : 0 ≤ Real.log pr.cK := Real.log_nonneg hcK
  have hbRs : 5 * (Real.log 16 + 1.1 * Real.log pr.cK + A + 1.1 + A1) ≤ Rs * b :=
    (div_le_iff₀ hb).1 hRs3
  have hTge : ∀ h, 2 ≤ h → h < ell → Rs * Real.log M ≤ T h := by
    intro h h2 h3
    have e1 := hTRs (h - 1) (by omega) (by omega)
    rw [show h - 1 + 1 = h by omega] at e1
    have e2 := hTlog (h - 1) (by omega) (by omega)
    nlinarith
  refine increment_fact (q := ⌊a * (1 / (R.leg 0).γ)⌋₊ - 1) (b := b) (cK := pr.cK)
    (fun h => increment_pt (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) (F ω))
    (fun h k => increment_pr (Real.exp (-(b * T h)))
      ((F ω).filter fun y =>
        increment_pt (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) (F ω) y = k)
      (increment_M R h ω))
    (fun h h2 h3 x hx => (increment_pt_spec (hCand.2.2.2 (h - 1) (by omega) (by omega))).1 x hx)
    (fun h h2 h3 k => (hlev h h2 h3).1 _) (fun h h2 h3 x hx => (hlev h h2 h3).2.1 x hx)
    (Nat.sub_le _ _) (fun h h2 h3 x hx z hz => ?_) (fun h => (hOK.1 (Nat.lt_succ_self h)).le)
    hLoc hCand.1 hCand.2.1 hCand.2.2.1 hb (fun h h2 h3 => ?_) (fun h h2 h3 => ?_) ?_ hK hKM hM
    hMlog hA hcK (by linarith)
  · have := (hlev h h2 h3).2.2 x hx z hz
    simp only [increment_vec] at this
    rw [increment_part_eq hx, increment_part_eq hz] at this
    exact this
  · have e1 := hTRs h (by omega) (by omega)
    have e2 := hTge h h2 (by omega)
    have hT0 : 0 ≤ T h := by nlinarith
    have := mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Rs) hT0
    linarith
  · have e2 := hTge h h2 h3
    have e3 : Rs ≤ T h := by nlinarith
    have e4 : 5 ≤ Rs * b := by nlinarith
    nlinarith
  · have e1 := hTRs 1 le_rfl (by omega)
    have e2 : Real.log M ≤ T 1 := by nlinarith
    nlinarith

/-- The union bound over the levels, the sites and the pairs of sites. -/
private theorem increment_union {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (s : Finset ℕ) (B1 : ℕ → ι → Set Ω) (B2 : ℕ → ι → ι → Set Ω) {p1 p2 : ℝ} (hp1 : 0 ≤ p1)
    (hp2 : 0 ≤ p2) (h1 : ∀ h ∈ s, ∀ x, μ (B1 h x) ≤ ENNReal.ofReal p1)
    (h2 : ∀ h ∈ s, ∀ x z, μ (B2 h x z) ≤ ENNReal.ofReal p2) :
    μ (⋃ h ∈ s, ((⋃ x, B1 h x) ∪ ⋃ x, ⋃ z, B2 h x z)) ≤
      ENNReal.ofReal (s.card * (Fintype.card ι * p1 + Fintype.card ι ^ 2 * p2)) := by
  refine (measure_biUnion_finset_le s _).trans ?_
  have hh : ∀ h ∈ s, μ ((⋃ x, B1 h x) ∪ ⋃ x, ⋃ z, B2 h x z) ≤
      ENNReal.ofReal (Fintype.card ι * p1 + Fintype.card ι ^ 2 * p2) := by
    intro h hs
    refine (measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · refine (measure_iUnion_fintype_le μ _).trans ?_
      refine (Finset.sum_le_sum fun x _ => h1 h hs x).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    · refine (measure_iUnion_fintype_le μ _).trans ?_
      refine (Finset.sum_le_sum fun x _ => (measure_iUnion_fintype_le μ _).trans
        (Finset.sum_le_sum fun z _ => h2 h hs x z)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ← mul_assoc, sq]
      norm_cast
  refine (Finset.sum_le_sum hh).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- The count of the union bound: `ℓ(V·V^{-(D+3)} + V²·V^{-(D+5)}) ≤ V^{-D}` once
`2ℓ ≤ V²`. -/
private theorem increment_count {V ell D : ℝ} (hV : 1 ≤ V) (hell0 : 0 ≤ ell)
    (hell : 2 * ell ≤ V ^ 2) :
    ell * (V * V ^ (-(D + 3)) + V ^ 2 * V ^ (-(D + 5))) ≤ V ^ (-D) := by
  have hV0 : 0 < V := by linarith
  have e3 : V * V ^ (-(D + 3)) = V ^ (-D) / V ^ 2 := by
    rw [show -(D + 3) = -D + (-3 : ℤ) by push_cast; ring, Real.rpow_add hV0,
      Real.rpow_intCast]
    field_simp
  have e5 : V ^ 2 * V ^ (-(D + 5)) = V ^ (-D) / V ^ 3 := by
    rw [show -(D + 5) = -D + (-5 : ℤ) by push_cast; ring, Real.rpow_add hV0,
      Real.rpow_intCast]
    field_simp
  rw [e3, e5]
  have hX : 0 < V ^ (-D) := Real.rpow_pos_of_pos hV0 _
  have h1 : V ^ (-D) / V ^ 3 ≤ V ^ (-D) / V ^ 2 :=
    div_le_div_of_nonneg_left hX.le (by positivity) (by nlinarith)
  have h2 : ell * (V ^ (-D) / V ^ 2 + V ^ (-D) / V ^ 3) ≤ ell * (2 * (V ^ (-D) / V ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hell0
  refine h2.trans ?_
  rw [show ell * (2 * (V ^ (-D) / V ^ 2)) = 2 * ell / V ^ 2 * V ^ (-D) by ring]
  refine mul_le_of_le_one_left hX.le ?_
  rw [div_le_one (by positivity)]
  exact hell

/-- `T` is nondecreasing from `T_1` on, up to `T_ℓ`. -/
private theorem increment_T_mono {T : ℕ → ℝ} {ell : ℕ} {Rs Λ : ℝ} (hRs : 1 ≤ Rs) (hΛ : 0 ≤ Λ)
    (hTRs : ∀ j, 1 ≤ j → j < ell → Rs * T j ≤ T (j + 1))
    (hTlog : ∀ j, 1 ≤ j → j ≤ ell → Λ ≤ T j) :
    ∀ j, 1 ≤ j → ∀ k, j + k ≤ ell → T j ≤ T (j + k) := by
  intro j hj k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hTRs (j + k) (by omega) (by omega)
    have h3 := hTlog (j + k) (by omega) (by omega)
    have h4 : T (j + k) ≤ Rs * T (j + k) := le_mul_of_one_le_left (by linarith) hRs
    rw [← add_assoc]
    linarith

/-- The probability of the failure event of (32.8) [growth:discard] on the part of `x` at a
level `2 ≤ h < ℓ`: at most `V^{-(D+3)}`. -/
private theorem increment_bad1_le (pr : GrowPar)
    {Amax a b0 A Adiam C1 Rs Cbar cvol AF N0 D Rr cvolE εP N0E : ℝ} (hC1 : 2 ≤ C1)
    (hRs40 : 40 ≤ Rs) (hRsr : Rr ≤ Rs) (hcvE : cvol ≤ cvolE) (hAF : D + 3 ≤ AF)
    (hNE : N0E ≤ N0) (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (hLow : ∀ (r : Run l n Ωs) (Ng M : ℝ) (sc : Schedule) (Gs : ℕ → Spatial.CellGrid l) (je : ℕ)
      (F' : GridSpace (Site l) n Ωs → Finset (Site l)) (B : Set (GridSpace (Site l) n Ωs)),
      RunHyps r pr.gp pr.aH Ng N0E AF (D + 3) → MassRel pr.cK M (1 / r.γ) →
      pVol l ≤ cvolE * (1 / r.γ) → r.k₀ + je < n → Rr * r.t 0 ≤ r.t je →
      Rr * Real.log M ≤ r.t je → r.t je ≤ pVol l / 100 → sc.Valid pr.δ pr.Amin → sc.k = pr.k →
      (∀ s, sc.A s ≤ Amax) → (∀ S, MeasurableSet[gridPast r.k₀] {ω | F' ω = S}) →
      MeasurableSet[gridPast r.k₀] B →
      CondFail l (gridMeasure P) B {ω | LegGood pr r ω (r.t 0) (Real.log M) je ∧
        LegNodes pr r ω (r.t 0) sc Gs je ∧ ((F' ω).card : ℝ) ≤ M ^ A ∧
        (∀ x ∈ F' ω, ∀ z ∈ F' ω, (torusDist x z : ℝ) ≤ M ^ Adiam * Real.exp (12 * r.t 0)) ∧
        Real.exp (-(b0 * r.t je)) <
          sv (Rmat (r.dat ω je) * (r.dat ω je).G * projOn (F' ω)) (⌊a * (1 / r.γ)⌋₊ - 1)}
        (D + 3))
    {R : LegRun l n Ωs} {Ng M : ℝ} {T : ℕ → ℝ} {sc : ℕ → Schedule} {ell : ℕ}
    (hRun : GrowthRun pr C1 Rs Cbar εP cvol AF N0 D R Ng M T sc ell)
    {Gs : ℕ → ℕ → Spatial.CellGrid l} {m : ℕ → ℕ}
    {F : GridSpace (Site l) n Ωs → Finset (Site l)} {w : GridSpace (Site l) n Ωs → Site l → ℝ}
    (hAmax : ∀ h s, (sc h).A s ≤ Amax) (hWarm : WarmMeas R F w) {h : ℕ}
    (hh : h ∈ Finset.Ico 2 ell) (x : Site l) :
    gridMeasure P (increment_bad1 pr R T a b0 M A Adiam m sc Gs F h x) ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 3))) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨⟨hOK, hRH, hT, hretn, hsc, hMass⟩, hSch⟩ := hRun
  obtain ⟨hMlog, hMK1, hKM⟩ := hMass
  have hTlog := sched_log_le hC1 (by linarith) hMlog hSch
  obtain ⟨hell3, -, -, hTRs, hellC, hTe, -, hTp, hpK⟩ := hSch
  have hγ0 : 0 < (R.leg 0).γ := (hRH 0).2.2.2.2.1.1
  have hK : 0 < 1 / (R.leg 0).γ := by positivity
  have hγeq : ∀ i, (R.leg i).γ = (R.leg 0).γ := fun i => (hOK.2.2.1 i).2.1
  have hTmono := increment_T_mono (by linarith) (by linarith) hTRs hTlog
  obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hh
  have hh1 : h - 1 + 1 = h := by omega
  have htm' : (R.leg (h - 1)).t (R.ret h - R.ret (h - 1)) = T h :=
    increment_times hOK hT (by omega)
  have htm0 : (R.leg (h - 1)).t 0 = T (h - 1) := increment_time0 hOK hT (h - 1)
  have hRsT : Rs * T (h - 1) ≤ T h := by
    have := hTRs (h - 1) (by omega) (by omega)
    rwa [hh1] at this
  have hΛi : Real.log M ≤ T (h - 1) := hTlog (h - 1) (by omega) (by omega)
  have hn : (R.leg (h - 1)).k₀ + (R.ret h - R.ret (h - 1)) < n := by
    rw [hOK.2.1 (h - 1), Nat.add_sub_cancel' (hOK.1.monotone (by omega))]
    exact (hOK.1 h3).trans_le hretn
  have hc := hLow (R.leg (h - 1)) Ng M (sc (h - 1)) (Gs (h - 1)) (R.ret h - R.ret (h - 1))
    (fun ω => increment_part (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) x (F ω)) Set.univ
    (increment_runHyps_mono (hRH (h - 1)) hNE (by linarith))
    (by rw [hγeq]; exact ⟨hMlog, hMK1, hKM⟩)
    (by rw [hγeq]; exact hpK.trans (mul_le_mul_of_nonneg_right hcvE hK.le)) hn
    (by rw [htm0, htm']; nlinarith) (by rw [htm']; nlinarith)
    (by
      rw [htm']
      have e := hTmono h (by omega) (ell - h) (by omega)
      rw [Nat.add_sub_cancel' h3.le] at e
      exact e.trans hTp)
    (hsc (h - 1)).1 (hsc (h - 1)).2 (hAmax (h - 1)) (fun S => by
      rw [hOK.2.1 (h - 1)]
      exact gridPast_mono (hOK.1.monotone (Nat.zero_le _)) _
        (increment_fin_level hWarm.1 _ S)) MeasurableSet.univ
  rw [CondFail, Set.univ_inter, measure_univ, mul_one] at hc
  exact hc

/-- The probability of the failure event of the propagation for the pair `x, z` at a level
`2 ≤ h < ℓ`: at most `V^{-(D+5)}`. -/
private theorem increment_bad2_le (pr : GrowPar)
    {b Adiam C1 Rs Cbar cvol AF N0 D cvolP s0 εP N0P : ℝ} (hC1 : 2 ≤ C1)
    (hRs40 : 40 ≤ Rs) (hRs0 : s0 ≤ Rs) (hcvP : cvol ≤ cvolP) (hAF : D + 3 ≤ AF)
    (hNP : N0P ≤ N0) (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (hPrp : ∀ (r : Run l n Ωs) (Ng : ℝ) (v v' : GridSpace (Site l) n Ωs → Site l → ℝ) (je : ℕ),
      RunHyps r pr.gp pr.aH Ng N0P AF (D + 5) → pVol l ≤ cvolP * (1 / r.γ) → r.k₀ + je ≤ n →
      s0 ≤ r.t 0 → r.t je ≤ εP * (r.t 0 * √(1 / r.γ)) → r.t je ≤ εP * r.t 0 ^ 2 →
      Measurable[gridPast r.k₀] v → Measurable[gridPast r.k₀] v' →
      (∀ ω, l2sq (realVec (v ω)) ≤ 1 ∧ l2sq (realVec (v' ω)) ≤ 1) →
      gridMeasure P {ω | (∀ j ≤ je, (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
        (∀ ξ ∈ ({v ω, v' ω} : Set (Site l → ℝ)),
          Rq (r.dat ω 0) (realVec ξ) ≤ 2 * Real.exp (-(2 * b * r.t 0)) ∧
          Fq (r.dat ω 0) (realVec ξ) ≤ 16 * Real.exp (-(1.8 * b * r.t 0))) ∧
        ∃ j ≤ je, Real.exp (-(b * r.t 0 / 5)) <
          ‖realVec (v ω) ⬝ᵥ ((r.dat ω j).G *ᵥ realVec (v' ω)) -
            realVec (v ω) ⬝ᵥ ((r.dat ω 0).G *ᵥ realVec (v' ω))‖} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 5))))
    {R : LegRun l n Ωs} {Ng M : ℝ} {T : ℕ → ℝ} {sc : ℕ → Schedule} {ell : ℕ}
    (hRun : GrowthRun pr C1 Rs Cbar εP cvol AF N0 D R Ng M T sc ell)
    {m : ℕ → ℕ} {F : GridSpace (Site l) n Ωs → Finset (Site l)}
    {w : GridSpace (Site l) n Ωs → Site l → ℝ} (hWarm : WarmMeas R F w) {h : ℕ}
    (hh : h ∈ Finset.Ico 2 ell) (x z : Site l) :
    gridMeasure P (increment_bad2 R T b M Adiam m F h x z) ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 5))) := by
  obtain ⟨⟨hOK, hRH, hT, hretn, hsc, hMass⟩, hSch⟩ := hRun
  obtain ⟨hMlog, hMK1, hKM⟩ := hMass
  have hTlog := sched_log_le hC1 (by linarith) hMlog hSch
  obtain ⟨hell3, -, -, hTRs, hellC, hTe, -, hTp, hpK⟩ := hSch
  have hγ0 : 0 < (R.leg 0).γ := (hRH 0).2.2.2.2.1.1
  have hK : 0 < 1 / (R.leg 0).γ := by positivity
  have hγeq : ∀ i, (R.leg i).γ = (R.leg 0).γ := fun i => (hOK.2.2.1 i).2.1
  obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hh
  have htp : (R.leg h).t 0 = T h := increment_time0 hOK hT h
  have htp' : (R.leg h).t (R.ret (h + 1) - R.ret h) = T (h + 1) :=
    increment_times hOK hT (by omega)
  have hTge : Rs * Real.log M ≤ T h := by
    have e1 := hTRs (h - 1) (by omega) (by omega)
    rw [show h - 1 + 1 = h by omega] at e1
    have e2 := hTlog (h - 1) (by omega) (by omega)
    nlinarith
  have hc0 : 0 ≤ Real.exp (-(b * T h)) := (Real.exp_pos _).le
  have hMm : Measurable[gridPast (R.leg h).k₀] (increment_M R h) := by
    have := increment_rmat_meas (R.leg (h - 1)) pr.gp pr.aH Ng N0 AF D (hRH (h - 1))
      (R.ret h - R.ret (h - 1))
    have e : (R.leg (h - 1)).k₀ + (R.ret h - R.ret (h - 1)) = (R.leg h).k₀ := by
      rw [hOK.2.1 (h - 1), Nat.add_sub_cancel' (hOK.1.monotone (by omega)), hOK.2.1 h]
    rw [e] at this
    exact this
  have hFm : ∀ S, MeasurableSet[gridPast (R.leg h).k₀] {ω | F ω = S} := fun S => by
    rw [hOK.2.1 h]
    exact gridPast_mono (hOK.1.monotone (Nat.zero_le _)) _ (hWarm.1 S)
  have hvm : ∀ y,
      Measurable[gridPast (R.leg h).k₀] fun ω => increment_vec R T b M Adiam m h y F ω :=
    fun y => increment_fin_meas hFm hMm (fun T' M' =>
      discVec (increment_part (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) y T')
        (increment_pr (Real.exp (-(b * T h)))
          (increment_part (M ^ Adiam * Real.exp (12 * T (h - 1))) (m (h - 1)) y T') M') y)
      fun S => by
      refine measurable_pi_iff.2 fun u => ?_
      simp only [discVec]
      exact measurable_const.sub (increment_pr_spec hc0 _).1.eval_matrix
  have hnorm : ∀ y ω, l2sq (realVec (increment_vec R T b M Adiam m h y F ω)) ≤ 1 := fun y ω =>
    increment_discVec_norm ((increment_pr_spec hc0 _).2.1 _) y
  have hk : (R.leg h).k₀ + (R.ret (h + 1) - R.ret h) ≤ n := by
    rw [hOK.2.1 h, Nat.add_sub_cancel' (hOK.1.monotone (by omega))]
    exact (hOK.1.monotone (by omega : h + 1 ≤ ell)).trans hretn
  have hpv : pVol l ≤ cvolP * (1 / (R.leg h).γ) := by
    rw [hγeq]
    exact hpK.trans (mul_le_mul_of_nonneg_right hcvP hK.le)
  have hs0 : s0 ≤ (R.leg h).t 0 := by
    rw [htp]
    have : Rs ≤ Rs * Real.log M := le_mul_of_one_le_right (by linarith) hMlog
    linarith
  have he1 : (R.leg h).t (R.ret (h + 1) - R.ret h) ≤
      εP * ((R.leg h).t 0 * √(1 / (R.leg h).γ)) := by
    rw [htp, htp', hγeq]
    exact (hTe h h2 h3).1
  have he2 : (R.leg h).t (R.ret (h + 1) - R.ret h) ≤ εP * (R.leg h).t 0 ^ 2 := by
    rw [htp, htp']
    exact (hTe h h2 h3).2
  have hRHh := increment_runHyps_mono (D' := D + 5) (hRH h) hNP (by linarith)
  have hc := hPrp (R.leg h) Ng (fun ω => increment_vec R T b M Adiam m h x F ω)
    (fun ω => increment_vec R T b M Adiam m h z F ω) (R.ret (h + 1) - R.ret h) hRHh hpv hk hs0 he1
    he2
    (hvm x) (hvm z) fun ω => ⟨hnorm x ω, hnorm z ω⟩
  exact hc

/-- The count of the union bound of (32.10). -/
private theorem increment_count_le (pr : GrowPar) (hcK : 1 ≤ pr.cK)
    {C1 Rs Cbar cvol AF N0 D εP : ℝ} (hC1 : 2 ≤ C1) (hRs40 : 40 ≤ Rs)
    (hcvC : cvol ≤ 1 / (4 * max Cbar 1 * pr.cK))
    {R : LegRun l n Ωs} {Ng M : ℝ} {T : ℕ → ℝ} {sc : ℕ → Schedule} {ell : ℕ}
    (hRun : GrowthRun pr C1 Rs Cbar εP cvol AF N0 D R Ng M T sc ell) :
    ENNReal.ofReal ((Finset.Ico 2 ell).card * (Fintype.card (Site l) *
      ((l : ℝ) ^ 2) ^ (-(D + 3)) + Fintype.card (Site l) ^ 2 * ((l : ℝ) ^ 2) ^ (-(D + 5)))) ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) := by
  obtain ⟨⟨hOK, hRH, hT, hretn, hsc, hMass⟩, hSch⟩ := hRun
  obtain ⟨hMlog, hMK1, hKM⟩ := hMass
  have hTlog := sched_log_le hC1 (by linarith) hMlog hSch
  obtain ⟨hell3, -, -, hTRs, hellC, hTe, -, hTp, hpK⟩ := hSch
  have hγ0 : 0 < (R.leg 0).γ := (hRH 0).2.2.2.2.1.1
  have hK : 0 < 1 / (R.leg 0).γ := by positivity
  have hγeq : ∀ i, (R.leg i).γ = (R.leg 0).γ := fun i => (hOK.2.2.1 i).2.1
  have hp1 : 1 ≤ pVol l := by
    have : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
      nlinarith)
    rw [pVol]
    linarith
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
    nlinarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  rw [hcard]
  refine ENNReal.ofReal_le_ofReal (increment_count hV1 (Nat.cast_nonneg _) ?_)
  have hc1 : ((Finset.Ico 2 ell).card : ℝ) ≤ ell := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le _ _
  have hΛ0 : 0 < Real.log M := by linarith
  have hM : 0 < M := by
    by_contra hc
    have : pr.cK * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hc)
    linarith
  have hΛK : Real.log M ≤ 2 * pr.cK * (1 / (R.leg 0).γ) := by
    have e1 := Real.quadratic_le_exp_of_nonneg hΛ0.le
    rw [Real.exp_log hM] at e1
    have e2 : M ≤ pr.cK * (1 / (R.leg 0).γ) * Real.log M := (div_le_iff₀ hΛ0).1 hMK1
    nlinarith
  have hCb : (ell : ℝ) ≤ max Cbar 1 * Real.log M :=
    hellC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΛ0.le)
  have hK4 : 4 * max Cbar 1 * pr.cK ≤ 1 / (R.leg 0).γ := by
    have e1 : 1 ≤ cvol * (1 / (R.leg 0).γ) := hp1.trans hpK
    have e2 : 0 < 4 * max Cbar 1 * pr.cK := by positivity
    have e3 := mul_le_mul_of_nonneg_right hcvC hK.le
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ e2] at e3
    nlinarith
  have hC0' : 0 < max Cbar 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKV : 1 / (R.leg 0).γ ≤ (l : ℝ) ^ 2 := (hRH 0).2.2.2.2.1.2.2.1
  have s2 := mul_le_mul_of_nonneg_left hΛK hC0'.le
  have s3 := mul_le_mul_of_nonneg_right hK4 hK.le
  have s4 : 1 / (R.leg 0).γ * (1 / (R.leg 0).γ) ≤ (l : ℝ) ^ 2 * (l : ℝ) ^ 2 :=
    mul_le_mul hKV hKV hK.le (by positivity)
  rw [sq ((l : ℝ) ^ 2)]
  linarith


/-- (32.10) on one run: the failure events of (32.8) [growth:discard] on the parts and of the
propagation on the pairs cover the bad event, and their union has probability at most
`V^{-D}`. -/
private theorem increment_bound (pr : GrowPar) (hCent : 1 ≤ pr.Cent)
    (hCX : 1 ≤ pr.CX) (hcK : 1 ≤ pr.cK)
    {Amax a b0 b A Adiam A1 C1 Rs Cbar C0 cvol AF N0 D Rr cvolE cvolP s0 εP N0E N0P : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hbb0 : b ≤ b0) (hA : 0 ≤ A) (hC1 : 2 ≤ C1) (hC0 : 1 ≤ C0)
    (hA1 : A + 3 < A1) (hRs40 : 40 ≤ Rs) (hRsr : Rr ≤ Rs) (hRs0 : s0 ≤ Rs)
    (hRs1 : 20 * (Real.log pr.cK + 1 + A + 9 * pr.Cent) / b ≤ Rs)
    (hRs2 : (60 * pr.CX / b) ^ 2 ≤ Rs)
    (hRs3 : 5 * (Real.log 16 + 1.1 * Real.log pr.cK + A + 1.1 + A1) / b ≤ Rs)
    (hcvE : cvol ≤ cvolE) (hcvP : cvol ≤ cvolP) (hcv : cvol ≤ (b / (60 * pr.CX)) ^ 2)
    (hcvC : cvol ≤ 1 / (4 * max Cbar 1 * pr.cK)) (hAF : D + 3 ≤ AF) (hNE : N0E ≤ N0)
    (hNP : N0P ≤ N0) (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (hLow : ∀ (r : Run l n Ωs) (Ng M : ℝ) (sc : Schedule) (Gs : ℕ → Spatial.CellGrid l) (je : ℕ)
      (F' : GridSpace (Site l) n Ωs → Finset (Site l)) (B : Set (GridSpace (Site l) n Ωs)),
      RunHyps r pr.gp pr.aH Ng N0E AF (D + 3) → MassRel pr.cK M (1 / r.γ) →
      pVol l ≤ cvolE * (1 / r.γ) → r.k₀ + je < n → Rr * r.t 0 ≤ r.t je →
      Rr * Real.log M ≤ r.t je → r.t je ≤ pVol l / 100 → sc.Valid pr.δ pr.Amin → sc.k = pr.k →
      (∀ s, sc.A s ≤ Amax) → (∀ S, MeasurableSet[gridPast r.k₀] {ω | F' ω = S}) →
      MeasurableSet[gridPast r.k₀] B →
      CondFail l (gridMeasure P) B {ω | LegGood pr r ω (r.t 0) (Real.log M) je ∧
        LegNodes pr r ω (r.t 0) sc Gs je ∧ ((F' ω).card : ℝ) ≤ M ^ A ∧
        (∀ x ∈ F' ω, ∀ z ∈ F' ω, (torusDist x z : ℝ) ≤ M ^ Adiam * Real.exp (12 * r.t 0)) ∧
        Real.exp (-(b0 * r.t je)) <
          sv (Rmat (r.dat ω je) * (r.dat ω je).G * projOn (F' ω)) (⌊a * (1 / r.γ)⌋₊ - 1)}
        (D + 3))
    (hPrp : ∀ (r : Run l n Ωs) (Ng : ℝ) (v v' : GridSpace (Site l) n Ωs → Site l → ℝ) (je : ℕ),
      RunHyps r pr.gp pr.aH Ng N0P AF (D + 5) → pVol l ≤ cvolP * (1 / r.γ) → r.k₀ + je ≤ n →
      s0 ≤ r.t 0 → r.t je ≤ εP * (r.t 0 * √(1 / r.γ)) → r.t je ≤ εP * r.t 0 ^ 2 →
      Measurable[gridPast r.k₀] v → Measurable[gridPast r.k₀] v' →
      (∀ ω, l2sq (realVec (v ω)) ≤ 1 ∧ l2sq (realVec (v' ω)) ≤ 1) →
      gridMeasure P {ω | (∀ j ≤ je, (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
        (∀ ξ ∈ ({v ω, v' ω} : Set (Site l → ℝ)),
          Rq (r.dat ω 0) (realVec ξ) ≤ 2 * Real.exp (-(2 * b * r.t 0)) ∧
          Fq (r.dat ω 0) (realVec ξ) ≤ 16 * Real.exp (-(1.8 * b * r.t 0))) ∧
        ∃ j ≤ je, Real.exp (-(b * r.t 0 / 5)) <
          ‖realVec (v ω) ⬝ᵥ ((r.dat ω j).G *ᵥ realVec (v' ω)) -
            realVec (v ω) ⬝ᵥ ((r.dat ω 0).G *ᵥ realVec (v' ω))‖} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 5))))
    {R : LegRun l n Ωs} {Ng M : ℝ} {T : ℕ → ℝ} {sc : ℕ → Schedule}
    {Gs : ℕ → ℕ → Spatial.CellGrid l} {ell : ℕ} {m : ℕ → ℕ}
    {F : GridSpace (Site l) n Ωs → Finset (Site l)} {w : GridSpace (Site l) n Ωs → Site l → ℝ}
    (hRun : GrowthRun pr C1 Rs Cbar εP cvol AF N0 D R Ng M T sc ell)
    (hAmax : ∀ h s, (sc h).A s ≤ Amax) (hWarm : WarmMeas R F w) :
    gridMeasure P {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧
      CandOK A Adiam (1 / (R.leg 0).γ) M T m ell (F ω) (w ω) ∧ Survives R ω T ell (F ω) ∧
      LocalFact C0 (Real.log M) R ω T ell (F ω) ∧
      ¬ IncrFact a A1 (C0 + A + 4 + 2 * Real.log pr.cK) (1 / (R.leg 0).γ) M R ω T m ell (F ω)
        (w ω)} ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) := by
  classical
  have hsub : {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧
      CandOK A Adiam (1 / (R.leg 0).γ) M T m ell (F ω) (w ω) ∧ Survives R ω T ell (F ω) ∧
      LocalFact C0 (Real.log M) R ω T ell (F ω) ∧
      ¬ IncrFact a A1 (C0 + A + 4 + 2 * Real.log pr.cK) (1 / (R.leg 0).γ) M R ω T m ell (F ω)
        (w ω)} ⊆ ⋃ h ∈ Finset.Ico 2 ell,
          ((⋃ x, increment_bad1 pr R T a b0 M A Adiam m sc Gs F h x) ∪
            ⋃ x, ⋃ z, increment_bad2 R T b M Adiam m F h x z) := by
    intro ω ⟨hGood, hCand, hSurv, hLoc, hnot⟩
    by_contra hc
    refine hnot (increment_pointwise pr hCent hCX hcK hb hb1 hbb0 hA hC1 hC0 hA1 hRs40 hRs1 hRs2
      hRs3 hcv hRun ω hGood hCand hSurv hLoc (fun h h2 h3 x hx => hc ?_)
      (fun h h2 h3 x z hx => hc ?_))
    · exact Set.mem_iUnion₂.2 ⟨h, Finset.mem_Ico.2 ⟨h2, h3⟩, Or.inl (Set.mem_iUnion.2 ⟨x, hx⟩)⟩
    · exact Set.mem_iUnion₂.2 ⟨h, Finset.mem_Ico.2 ⟨h2, h3⟩,
        Or.inr (Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨z, hx⟩⟩)⟩
  refine (measure_mono hsub).trans ?_
  refine (increment_union (gridMeasure P) (Finset.Ico 2 ell) _ _
    (p1 := ((l : ℝ) ^ 2) ^ (-(D + 3))) (p2 := ((l : ℝ) ^ 2) ^ (-(D + 5)))
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    (fun h hh x => increment_bad1_le pr hC1 hRs40 hRsr hcvE hAF hNE P hLow hRun hAmax hWarm hh x)
    (fun h hh x z => increment_bad2_le pr hC1 hRs40 hRs0 hcvP hAF hNP P hPrp hRun hWarm hh x z)
    ).trans (increment_count_le pr hcK hC1 hRs40 hcvC hRun)

/-- (32.10): the rank approximation of every increment. -/
theorem growth_increments (pr : GrowPar) (hpr : pr.OK) (Amax : ℝ) (hAm : 1 ≤ Amax)
    (hE : ∀ D' : ℝ, 0 < D' → LowE1Stmt pr Amax D')
    (D : ℝ) (hD : 0 < D) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ C1 A Adiam A1 : ℝ, 2 ≤ C1 → 0 ≤ A → 0 ≤ Adiam → A + 3 < A1 →
    ∃ Rs0 : ℝ, 2 ≤ Rs0 ∧ ∀ Rs Cbar C0 : ℝ, Rs0 ≤ Rs → 1 ≤ C0 → ∃ Cn : ℝ, 1 ≤ Cn ∧
    ∃ ε cvol : ℝ, 0 < ε ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng M : ℝ) (T : ℕ → ℝ) (sc : ℕ → Schedule) (Gs : ℕ → ℕ → Spatial.CellGrid l) (ell : ℕ)
      (m : ℕ → ℕ) (F : GridSpace (Site l) n Ωs → Finset (Site l))
      (w : GridSpace (Site l) n Ωs → Site l → ℝ),
      GrowthRun pr C1 Rs Cbar ε cvol AF N0 D R Ng M T sc ell →
      (∀ h s, (sc h).A s ≤ Amax) → WarmMeas R F w →
      gridMeasure P {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧
        CandOK A Adiam (1 / (R.leg 0).γ) M T m ell (F ω) (w ω) ∧ Survives R ω T ell (F ω) ∧
        LocalFact C0 (Real.log M) R ω T ell (F ω) ∧
        ¬ IncrFact a A1 Cn (1 / (R.leg 0).γ) M R ω T m ell (F ω) (w ω)} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) := by
  classical
  obtain ⟨hq8, hJ1, hAc1, -, -, -, -, -, hCent, hCX, -, -, hcK⟩ := hpr
  have hgp : 0 < pr.gp.q ∧ pr.gp.q < 1 ∧ 1 ≤ pr.gp.J ∧ 1 ≤ pr.gp.Ac :=
    ⟨by rw [hq8]; norm_num, by rw [hq8]; norm_num, hJ1, hAc1⟩
  obtain ⟨amax, hamax, hE1⟩ := hE (D + 3) (by linarith)
  obtain ⟨b0, hb0, hE2⟩ := hE1 (min amax 1) (lt_min hamax one_pos) (min_le_left _ _)
  have hb : 0 < min b0 1 := lt_min hb0 one_pos
  obtain ⟨s0, εP, cvolP, -, hεP, hcvP, AF0P, hprop⟩ :=
    increment_discard_propagate pr.gp hgp pr.aH (min b0 1) (D + 5) hb (min_le_right _ _)
      (by linarith)
  refine ⟨min amax 1, lt_min hamax one_pos, min_le_right _ _, ?_⟩
  intro C1 A Adiam A1 hC1 hA hAd hA1
  obtain ⟨Rr, -, cvolE, hcvE, AF0E, hE3⟩ := hE2 A Adiam hA hAd
  obtain ⟨X1, hX1⟩ : ∃ X1 : ℝ, X1 = 20 * (Real.log pr.cK + 1 + A + 9 * pr.Cent) / min b0 1 :=
    ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℝ, X2 = (60 * pr.CX / min b0 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ X3 : ℝ,
      X3 = 5 * (Real.log 16 + 1.1 * Real.log pr.cK + A + 1.1 + A1) / min b0 1 := ⟨_, rfl⟩
  refine ⟨max (max (max 40 Rr) (max s0 X1)) (max X2 X3),
    le_trans (by norm_num) ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    ?_⟩
  intro Rs Cbar C0 hRs hC0
  have hR1 : max 40 Rr ≤ Rs := ((le_max_left _ _).trans (le_max_left _ _)).trans hRs
  have hR2 : max s0 X1 ≤ Rs := ((le_max_right _ _).trans (le_max_left _ _)).trans hRs
  have hR3 : max X2 X3 ≤ Rs := (le_max_right _ _).trans hRs
  have hC : 0 < 4 * max Cbar 1 * pr.cK :=
    mul_pos (mul_pos four_pos (lt_of_lt_of_le one_pos (le_max_right _ _))) (by linarith)
  have hX : 0 < min b0 1 / (60 * pr.CX) := div_pos hb (by linarith)
  refine ⟨C0 + A + 4 + 2 * Real.log pr.cK, by have := Real.log_nonneg hcK; linarith, εP,
    min (min cvolE cvolP) (min ((min b0 1 / (60 * pr.CX)) ^ 2) (1 / (4 * max Cbar 1 * pr.cK))),
    hεP, lt_min (lt_min hcvE hcvP) (lt_min (by positivity) (div_pos one_pos hC)),
    max (max AF0E AF0P) (D + 3), ?_⟩
  intro AF hAF
  obtain ⟨N0E, hLow⟩ := hE3 AF (((le_max_left _ _).trans (le_max_left _ _)).trans hAF)
  obtain ⟨N0P, hPrp⟩ := hprop AF (((le_max_right _ _).trans (le_max_left _ _)).trans hAF)
  refine ⟨max N0E N0P, ?_⟩
  intro l _ n Ωs _ P _ R Ng M T sc Gs ell m F w hRun hAmax hWarm
  exact increment_bound pr hCent hCX hcK hb (min_le_right _ _) (min_le_left _ _) hA hC1 hC0
    hA1 ((le_max_left _ _).trans hR1) ((le_max_right _ _).trans hR1)
    ((le_max_left _ _).trans hR2) (hX1 ▸ (le_max_right _ _).trans hR2)
    (hX2 ▸ (le_max_left _ _).trans hR3) (hX3 ▸ (le_max_right _ _).trans hR3)
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans hAF) (le_max_left _ _) (le_max_right _ _) P
    (fun r Ng M sc Gs je F' B => hLow l n Ωs P r Ng M sc Gs je F' B)
    (fun r Ng v v' je => hPrp l n Ωs P r Ng v v' je) hRun hAmax hWarm

end Anderson2D.Growth
