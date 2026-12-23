module

public import Anderson2D.MainDefs
public import Anderson2D.Comparison.SplitCell
public import Anderson2D.Comparison.Reference
public import Anderson2D.Comparison.Geometry
public import Anderson2D.Comparison.MaskLaw
public import Anderson2D.Transmission.ProbeRemoval
public import Anderson2D.Transmission.Params
public import Anderson2D.Transmission.Resonant.Concat
public import Anderson2D.Native.Budget
public import Anderson2D.Profiles.SmallEnergy
public import Anderson2D.Scatter.Angular

/-!
# Proposition 23 from the native output and the matched Proposition 27

§46: (41.1) at the matched splitting, the side bound of the reference torus, the exponent
arithmetic of the interpolation, and the fractional moment bound on `|v| ≤ 4 − κ/2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
open Anderson2D.Sampling Anderson2D.Variation Anderson2D.Comparison Anderson2D.Native

noncomputable section

namespace Anderson2D.Comparison

/-! ### Elementary facts about the scales -/

/-- The reference side is positive for `M > 0`. -/
private theorem fractional_refSide_pos {M : ℝ} (hM : 0 < M) (CN K : ℝ) : 0 < refSide M CN K := by
  have hL : 0 < cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM _)
  have hP : 0 < candPeriod M := by unfold candPeriod; omega
  unfold refSide
  refine Nat.mul_pos hP (Nat.ceil_pos.2 ?_)
  have : (0 : ℝ) < (candPeriod M : ℝ) := by exact_mod_cast hP
  positivity

/-- `𝔪 > 0` for `M > 0`. -/
private theorem fractional_trialMass_pos {M : ℝ} (hM : 0 < M) : 0 < trialMass M := by
  unfold trialMass
  have : 0 < etaF M := Real.exp_pos _
  have : 0 < M⁻¹ := inv_pos.2 hM
  positivity

/-- `𝔪 ≤ M` for `M > 0`. -/
private theorem fractional_trialMass_le {M : ℝ} (hM : 0 < M) : trialMass M ≤ M := by
  unfold trialMass
  have hη : 0 < etaF M := Real.exp_pos _
  have hMi : 0 < M⁻¹ := inv_pos.2 hM
  calc (M⁻¹ + etaF M)⁻¹ ≤ (M⁻¹)⁻¹ := inv_anti₀ hMi (by linarith)
    _ = M := inv_inv M

/-- `1 ≤ h(E) ≤ 1 + log M` for `M ≥ 1`. -/
private theorem fractional_height_bounds {M : ℝ} (hM : 1 ≤ M) (E : ℝ) :
    1 ≤ height M E ∧ height M E ≤ 1 + Real.log M := by
  have hM0 : 0 < M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  unfold height
  refine ⟨by linarith [le_max_right (Real.log (1 / (|E| + M⁻¹))) 0], ?_⟩
  have hMi : 0 < M⁻¹ := inv_pos.2 hM0
  have hden : M⁻¹ ≤ |E| + M⁻¹ := by linarith [abs_nonneg E]
  have h1 : 1 / (|E| + M⁻¹) ≤ M := by
    rw [div_le_iff₀ (by linarith [abs_nonneg E])]
    calc (1 : ℝ) = M * M⁻¹ := (mul_inv_cancel₀ hM0.ne').symm
      _ ≤ M * (|E| + M⁻¹) := mul_le_mul_of_nonneg_left hden hM0.le
  have h2 : Real.log (1 / (|E| + M⁻¹)) ≤ Real.log M :=
    Real.log_le_log (by have := abs_nonneg E; positivity) h1
  have := max_le h2 hlogM
  linarith

/-- (41.1) at the matched splitting: for every admissible profile a height `Y` with
`Y ≍ h(E)`, a copy count `n ≥ 1` and the setting of §46 with (41.1) at one translate. -/
theorem terminal_split (hS : SmallEnergySplit) {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ)
    (κ C₀ C c D₁ Db C₀' C₁ : ℝ) (L₁ : ℕ) (hκ : 0 < κ) (hκ4 : κ < 4) (hC₀ : 0 ≤ C₀) (hC : 0 < C)
    (hc : 0 < c) (hD₁ : C₀ + 5 < D₁) (hDb : 4 ≤ Db) (h5 : 5 * Db + 3 ≤ C₀')
    (h2 : 2 * C₀ + D₁ + 4 ≤ C₀') (hsp : ShellPathHyp (1 / 100) C₀' (κ / 4) 6 C₁ L₁)
    (cκ Cκ : ℝ) (hcκ : 0 < cκ) (hCκ : cκ ≤ Cκ)
    (hB : ∀ D₂ : ℝ, 2 * C₀ + 5 ≤ D₂ → CtBudgetOut' χ κ C₀ C c D₁ D₂ Db cκ Cκ) :
    ∃ D₂₀ : ℝ, 2 * C₀ + 5 ≤ D₂₀ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ ε₀ : ℝ, 0 < ε₀ →
    ∃ CT : ℝ, 1 ≤ CT ∧ ∃ CN : ℝ, 100 * (4 + CT) ≤ CN ∧ ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ cc₀ : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc₀ →
    ∃ Y : ℝ, cκ ≤ Y ∧ Y ≤ Cκ * Real.log M ∧ cκ * height M cc₀.E ≤ Y ∧
      Y ≤ Cκ * height M cc₀.E ∧
    ∃ (N : ℕ) (_ : NeZero N) (cc : CellChoice (cellSide M)) (n : ℕ) (c₀ : Site N),
      cc.E = cc₀.E ∧
      CompSetting κ C₀ C c M Y CT CN (Real.exp (-passTime M CT CN (trialMass M / Y)))
        (CT * (trialMass M / Y)) cc n N ∧
      TerminalSmall χ M D₁ D₂ Db cc N c₀ (Real.exp (-passTime M CT CN (trialMass M / Y)))
        (CT * (trialMass M / Y)) n ε₀ := by
  obtain ⟨D₂₀, hD₂₀, hSE⟩ := hS χ hχ κ C₀ C c D₁ Db C₀' C₁ L₁ hκ hκ4 hC₀ hC hc hD₁ hDb h5 h2 hsp
  refine ⟨D₂₀, hD₂₀, fun D₂ hD₂ ε₀ hε₀ => ?_⟩
  have hD₂' : 2 * C₀ + 5 ≤ D₂ := hD₂₀.trans hD₂
  obtain ⟨Cin, Cbox, hCin, hCbox, hBud⟩ := hB D₂ hD₂'
  obtain ⟨CT, hCT, CN, hCN, hCN2, hSE'⟩ :=
    hSE D₂ hD₂ cκ Cκ hcκ (hcκ.trans_le hCκ) Cin Cbox hCin hCbox ε₀ hε₀
  refine ⟨CT, hCT, CN, hCN, ?_⟩
  obtain ⟨M₁, hM₁⟩ := hSE' CN le_rfl
  obtain ⟨M₂, hM₂⟩ := hBud CN 1 201 one_pos (by linarith) (by norm_num)
  obtain ⟨M₃, hM₃⟩ := stdCellLaw_isProb hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂' hDb
  refine ⟨max (max (max M₁ M₂) M₃) 1, fun M hM cc₀ hcc₀ => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨⟨hMa, hMb⟩, hMc⟩, hMd⟩ := hM
  have hM0 : 0 < M := by linarith
  obtain ⟨Y, hY1, hY2, hY3, hY4, hY5⟩ := hM₂ M hMb cc₀ hcc₀
  refine ⟨Y, hY1, hY2, hY3, hY4, ?_⟩
  have hY0 : 0 < Y := hcκ.trans_le hY1
  set K : ℝ := trialMass M / Y with hK
  have hK0 : 0 < K := div_pos (fractional_trialMass_pos hM0) hY0
  have hNpos : 0 < refSide M CN K := fractional_refSide_pos hM0 CN K
  have hNZ : NeZero (refSide M CN K) := ⟨hNpos.ne'⟩
  set N : ℕ := refSide M CN K with hNdef
  set c₀ : Site N := ((0 : ZMod N), (0 : ZMod N)) with hc₀
  set τ : ℝ := Real.exp (-passTime M CT CN K) with hτ
  obtain ⟨n₀, hn₀⟩ := hM₁ M hMa cc₀ hcc₀ Y hY1 hY2 N rfl c₀
  set n : ℕ := max n₀ 1 with hn
  have hn1 : 1 ≤ n := le_max_right _ _
  -- the passage time is positive, so `τ ∈ (0, 1)`
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hs : 0 < passTime M CT CN K := by
    unfold passTime
    have hlog : 0 ≤ Real.log (10 * (refSide M CN K : ℝ) ^ 2) :=
      Real.log_nonneg (by nlinarith)
    have : 0 < CT * K := by positivity
    positivity
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτ1 : τ < 1 := by
    calc τ < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have hadm : CellAdmissible κ C₀ C c M (splitCell cc₀ (markProb M) τ n) :=
    splitCell_admissible hcc₀ hτ0.le hτ1.le hn1
  have hbud := hY5 (splitCell cc₀ (markProb M) τ n) rfl hadm N rfl c₀
  rw [one_mul] at hbud
  have hTH := hn₀ n (le_max_left _ _) hn1 hbud
  have hprob : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db (splitCell cc₀ (markProb M) τ n)) :=
    hM₃ M hMc _ hadm
  have hmass : (Experiment.mk χ M D₁ D₂ Db (splitCell cc₀ (markProb M) τ n) N c₀ n τ).law
      Set.univ ≤ 1 := by
    have : IsProbabilityMeasure
        (Experiment.mk χ M D₁ D₂ Db (splitCell cc₀ (markProb M) τ n) N c₀ n τ).law := by
      unfold Experiment.law stdExposed
      exact exposedLaw_isProbability _ _ _ _ _ _ _ _ fun _ => by
        have : IsProbabilityMeasure (Measure.dirac ((1 : ℝ), (0 : ℝ))) := inferInstance
        exact this
    exact (measure_univ (μ := (Experiment.mk χ M D₁ D₂ Db
      (splitCell cc₀ (markProb M) τ n) N c₀ n τ).law)).le
  have hdvd : candPeriod M ∣ N := Dvd.intro _ rfl
  have hT0 : 0 ≤ CT * K := by positivity
  have hEq := energy_eq_terminalMean hχ M D₁ D₂ Db (splitCell cc₀ (markProb M) τ n) N c₀ n τ
    (CT * K) hM0 hdvd hmass (by omega) hτ0 hτ1 hT0
  refine ⟨N, hNZ, splitCell cc₀ (markProb M) τ n, n, c₀, rfl, ⟨hadm, hn1, ?_, rfl, rfl, rfl⟩, ?_⟩
  · exact splitCell_copySplit cc₀ (Real.exp_pos _).le hτ0.le hτ1.le n
  · unfold TerminalSmall
    rw [← hEq]
    exact ENNReal.ofReal_le_ofReal hTH

/-- `N ≤ e^{(C_N/c_κ + 1) K_E}` once `Y ≥ c_κ h(E)` (§46.2). -/
theorem refSide_le_exp {cκ CN : ℝ} (hcκ : 0 < cκ) (hCN : 0 < CN) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ E Y : ℝ, cκ * height M E ≤ Y →
      (refSide M CN (trialMass M / Y) : ℝ) ≤ Real.exp ((CN / cκ + 1) * scale M E) := by
  refine ⟨(11 : ℝ) ^ 5, fun M hM E Y hY => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  obtain ⟨hh1, hh2⟩ := fractional_height_bounds hM1 E
  have hh0 : 0 < height M E := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  set s : ℝ := scale M E with hsdef
  have hs0 : 0 ≤ s := by
    rw [hsdef]; unfold scale; positivity
  -- `P ≤ s`, where `P = P_*`
  set t : ℝ := M ^ (1 / 5 : ℝ) with ht
  have ht11 : 11 ≤ t := by
    have h11 : ((11 : ℝ) ^ 5) ^ (1 / 5 : ℝ) = 11 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (11 : ℝ) = ((11 : ℝ) ^ 5) ^ (1 / 5 : ℝ) := h11.symm
      _ ≤ M ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hM (by norm_num)
  have htM : t ^ 5 = M := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    norm_num
  have hlog : Real.log M ≤ 5 * t := by
    have := Real.log_le_rpow_div hM0.le (by norm_num : (0 : ℝ) < 1 / 5)
    rw [← ht] at this
    linarith [show t / (1 / 5) = 5 * t by field_simp]
  have hcell : (cellSide M : ℝ) < t + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le _)
  have hP : (candPeriod M : ℝ) ≤ 200 * t := by
    have : (candPeriod M : ℝ) = 100 * (cellSide M : ℝ) := by unfold candPeriod; push_cast; ring
    rw [this]; linarith
  have hPs : (candPeriod M : ℝ) ≤ s := by
    rw [hsdef]; unfold scale
    rw [le_div_iff₀ hh0]
    have hh : height M E ≤ 6 * t := by linarith
    have hP0 : (0 : ℝ) ≤ candPeriod M := Nat.cast_nonneg _
    have h3 : (1200 : ℝ) ≤ t ^ 3 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - 11) (by linarith : (0 : ℝ) ≤ t)]
    calc (candPeriod M : ℝ) * height M E ≤ (200 * t) * (6 * t) :=
          mul_le_mul hP hh hh0.le (by linarith)
      _ = 1200 * t ^ 2 := by ring
      _ ≤ t ^ 3 * t ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = M := by rw [← htM]; ring
  -- `K ≤ s/cκ`
  have hmass0 : 0 < trialMass M := fractional_trialMass_pos hM0
  have hK : trialMass M / Y ≤ s / cκ := by
    calc trialMass M / Y ≤ M / (cκ * height M E) :=
          div_le_div₀ hM0.le (fractional_trialMass_le hM0) (by positivity) hY
      _ = s / cκ := by rw [hsdef]; unfold scale; field_simp
  set A : ℝ := Real.exp (CN / cκ * s) with hA
  have hA1 : 1 ≤ A := Real.one_le_exp (by positivity)
  have hx : Real.exp (CN * (trialMass M / Y)) ≤ A := by
    rw [hA]
    apply Real.exp_le_exp.2
    calc CN * (trialMass M / Y) ≤ CN * (s / cκ) := mul_le_mul_of_nonneg_left hK hCN.le
      _ = CN / cκ * s := by ring
  have hP0 : (0 : ℝ) < candPeriod M := by
    have : 0 < cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
    have : 0 < candPeriod M := by unfold candPeriod; omega
    exact_mod_cast this
  have hNle : (refSide M CN (trialMass M / Y) : ℝ) ≤ Real.exp (CN * (trialMass M / Y)) +
      candPeriod M := by
    unfold refSide
    push_cast
    have hceil := Nat.ceil_lt_add_one (div_nonneg (Real.exp_pos (CN * (trialMass M / Y))).le hP0.le)
    calc (candPeriod M : ℝ) * (⌈Real.exp (CN * (trialMass M / Y)) / candPeriod M⌉₊ : ℝ)
        ≤ candPeriod M * (Real.exp (CN * (trialMass M / Y)) / candPeriod M + 1) :=
          mul_le_mul_of_nonneg_left hceil.le hP0.le
      _ = Real.exp (CN * (trialMass M / Y)) + candPeriod M := by field_simp
  have hexp : Real.exp ((CN / cκ + 1) * s) = A * Real.exp s := by
    rw [hA, ← Real.exp_add]; ring_nf
  have h1P : (1 : ℝ) + candPeriod M ≤ Real.exp s :=
    calc (1 : ℝ) + candPeriod M = candPeriod M + 1 := add_comm _ _
      _ ≤ Real.exp (candPeriod M) := Real.add_one_le_exp _
      _ ≤ Real.exp s := Real.exp_le_exp.2 hPs
  rw [hexp]
  calc (refSide M CN (trialMass M / Y) : ℝ) ≤ Real.exp (CN * (trialMass M / Y)) + candPeriod M :=
        hNle
    _ ≤ A + candPeriod M := by linarith
    _ ≤ A * (1 + candPeriod M) := by nlinarith
    _ ≤ A * Real.exp s := mul_le_mul_of_nonneg_left h1P (by linarith)

/-- The exponent arithmetic of the interpolation of §46.2. -/
theorem interp_algebra {A C' M N X d : ℝ} (hA : 0 < A) (hC' : 0 < C') (hM : 0 < M)
    (hN : 0 < N) (hNX : N ≤ X) (hd : 0 ≤ d) :
    (A * M ^ (1 / 16 : ℝ) * Real.exp (-(2 * Real.log 2) * d / N)) ^ (2 / 5 : ℝ) *
        (C' * M ^ ((3 / 4 : ℝ) / 2)) ^ (3 / 5 : ℝ) ≤
      A ^ (2 / 5 : ℝ) * C' ^ (3 / 5 : ℝ) * Real.sqrt (Real.sqrt M) *
        Real.exp (-(4 / 5 * Real.log 2) * d / X) := by
  have hM' : 0 ≤ M := hM.le
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow hA.le (by positivity),
    Real.mul_rpow hC'.le (by positivity), ← Real.rpow_mul hM', ← Real.rpow_mul hM',
    ← Real.exp_mul, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM']
  have hMe : M ^ (1 / 16 * (2 / 5) : ℝ) * M ^ ((3 / 4 : ℝ) / 2 * (3 / 5)) =
      M ^ (1 / 2 * (1 / 2) : ℝ) := by
    rw [← Real.rpow_add hM]; norm_num
  have hexp : Real.exp (-(2 * Real.log 2) * d / N * (2 / 5)) ≤
      Real.exp (-(4 / 5 * Real.log 2) * d / X) := by
    apply Real.exp_le_exp.2
    have hl : 0 ≤ 4 / 5 * Real.log 2 * d := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
    have e1 : -(2 * Real.log 2) * d / N * (2 / 5) = -(4 / 5 * Real.log 2 * d / N) := by ring
    have e2 : -(4 / 5 * Real.log 2) * d / X = -(4 / 5 * Real.log 2 * d / X) := by ring
    rw [e1, e2, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hl hN hNX
  calc A ^ (2 / 5 : ℝ) * M ^ (1 / 16 * (2 / 5) : ℝ) *
        Real.exp (-(2 * Real.log 2) * d / N * (2 / 5)) *
        (C' ^ (3 / 5 : ℝ) * M ^ ((3 / 4 : ℝ) / 2 * (3 / 5)))
      = A ^ (2 / 5 : ℝ) * C' ^ (3 / 5 : ℝ) *
          (M ^ (1 / 16 * (2 / 5) : ℝ) * M ^ ((3 / 4 : ℝ) / 2 * (3 / 5))) *
          Real.exp (-(2 * Real.log 2) * d / N * (2 / 5)) := by ring
    _ = A ^ (2 / 5 : ℝ) * C' ^ (3 / 5 : ℝ) * M ^ (1 / 2 * (1 / 2) : ℝ) *
          Real.exp (-(2 * Real.log 2) * d / N * (2 / 5)) := by rw [hMe]
    _ ≤ A ^ (2 / 5 : ℝ) * C' ^ (3 / 5 : ℝ) * M ^ (1 / 2 * (1 / 2) : ℝ) *
          Real.exp (-(4 / 5 * Real.log 2) * d / X) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Proposition 23 [intro:thm], (intro:main), on `|v| ≤ 4 − κ/2` from the native output at `κ`
and the matched Proposition 27. -/
theorem fractional_of_native (hS : SmallEnergySplit) (κ : ℝ) (hκ : 0 < κ) (hκ4 : κ < 4)
    (hN : ∀ C₀ C c : ℝ, ∃ cκ Cκ : ℝ, 0 < cκ ∧ cκ ≤ Cκ ∧ CtNativeOut κ C₀ C c cκ Cκ) :
    ∃ c C C₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C₀ ∧ 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ v : ℝ,
      |v| ≤ 4 - κ / 2 → ∀ (l : ℕ) [NeZero l] (x y : Site l), greenBound M v c C C₀ x y := by
  obtain ⟨C, c, M₁, hC, hc, hcell⟩ := cellChoice_exists κ hκ
  have hC0 : 0 < C := by linarith
  obtain ⟨cκ, Cκ, hcκ, hCκ, hnat⟩ := hN C C c
  have hCκ0 : 0 < Cκ := hcκ.trans_le hCκ
  set C₀' : ℝ := max 23 (3 * C + 10) with hC₀'
  have h5 : 5 * (4 : ℝ) + 3 ≤ C₀' := le_trans (by norm_num) (le_max_left _ _)
  have h2 : 2 * C + (C + 6) + 4 ≤ C₀' := le_trans (by linarith) (le_max_right _ _)
  obtain ⟨C₁, L₁, hsp⟩ := shell_path (1 / 100) C₀' (κ / 4) 6 (by norm_num)
    (le_trans (by norm_num) (le_max_left _ _)) (by positivity) (by norm_num)
  have hK : CompConsts angular_exChi κ C C c (C + 6) 4 C₀' C₁ L₁ :=
    ⟨exChi_cutoff, hκ, hC0.le, hC0, hc, by linarith, le_rfl, h5, h2, hsp⟩
  have hB' : ∀ D₂ : ℝ, 2 * C + 5 ≤ D₂ →
      CtBudgetOut' angular_exChi κ C C c (C + 6) D₂ 4 cκ Cκ := fun D₂ hD₂ =>
    ctBudget_of_native' exChi_cutoff κ C C c (C + 6) D₂ 4 ⟨hκ, hκ4⟩ hC0.le hC0 hc
      (by linarith) hD₂ le_rfl cκ Cκ hcκ hCκ hnat
  obtain ⟨D₂T, -, hT⟩ := terminal_split hS exChi_cutoff κ C C c (C + 6) 4 C₀' C₁ L₁ hκ hκ4
    hC0.le hC0 hc (by linarith) le_rfl h5 h2 hsp cκ Cκ hcκ hCκ hB'
  obtain ⟨D₂R, hR⟩ := reference_moment hK
  obtain ⟨ε₀, C₅, hε₀, hC₅, hR'⟩ := hR (max D₂T D₂R) (le_max_right _ _)
  obtain ⟨CT, hCT, CN, hCN, M₂, hT'⟩ := hT (max D₂T D₂R) (le_max_left _ _) ε₀ hε₀
  have hCN0 : 0 < CN := by linarith
  obtain ⟨M₃, hR''⟩ := hR' CT CN cκ Cκ hCT hCN hcκ hCκ0
  obtain ⟨A, hA, hTC⟩ := reference_twoCut
  obtain ⟨C', hC', hmom⟩ := greenMoment_le_uniform (v := 3 / 4) (by norm_num) (by norm_num)
  obtain ⟨M₄, hM₄⟩ := eventually_atTop.1
    ((comparison_scales_eventually hcκ hCκ0 hCT hCN).and (twoCut_smallness_eventually hA hC₅))
  obtain ⟨M₅, hM₅⟩ := refSide_le_exp hcκ hCN0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 / 5 * Real.log 2, A ^ (2 / 5 : ℝ) * C' ^ (3 / 5 : ℝ), CN / cκ + 1,
    max (max (max M₁ M₂) (max M₃ M₄)) (max M₅ 2), by positivity, by positivity, by positivity,
    lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans (le_max_right _ _)),
    fun M hM v hv l _ x y => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨⟨hM1, hM2⟩, hM3, hM4⟩, hM5, hM6⟩ := hM
  have hM0 : 0 < M := by linarith
  obtain ⟨cc₀, hE, hadm⟩ := hcell M hM1 v hv
  obtain ⟨Y, hY1, hY2, hY3, -, N, _, cc, n, c₀, hccE, hset, hsm⟩ := hT' M hM2 cc₀ hadm
  have href := hR'' M hM3 Y hY1 hY2 cc _ _ n N hset c₀ hsm
  obtain ⟨hrows, hsmall⟩ := hM₄ M hM4
  obtain ⟨-, -, -, -, -, h26, -, hK9, hexp⟩ := hrows Y hY1 hY2
  have hNdef : N = refSide M CN (trialMass M / Y) := hset.2.2.2.1
  have hNr : (N : ℝ) = (refSide M CN (trialMass M / Y) : ℝ) := by rw [hNdef]
  have hsm' := hsmall (trialMass M / Y) N hK9 (by rw [hNr]; exact hexp)
  have h48 : 48 ≤ N := by
    have : (48 : ℝ) ≤ N := by rw [hNr]; linarith
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by linarith [show (48 : ℝ) ≤ N by exact_mod_cast h48]
  have hNle : (N : ℝ) ≤ Real.exp ((CN / cκ + 1) * scale M v) := by
    rw [hNr]; exact hM₅ M hM5 v Y (hE ▸ hY3)
  have h1 := hTC M cc.E C₅ hM0 hC₅.le N h48 href hsm' l x y
  have h2' := hmom M hM0 cc.E l x y
  have h3 := greenMoment_interpolate (by positivity) (by positivity) h1 h2'
  rw [hccE, hE] at h3
  refine greenBound_of_greenMoment hM0 (by positivity) (h3.trans (ENNReal.ofReal_le_ofReal ?_))
  have := interp_algebra (d := (torusDist x y : ℝ)) hA hC' hM0 hNpos hNle (Nat.cast_nonneg _)
  convert this using 2

end Anderson2D.Comparison
