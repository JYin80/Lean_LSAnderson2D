module

public import Anderson2D.Growth.Growth

/-!
# The growth of a separated patch, cover constant after the ratio

(32.3) [growth:required] with the cover constant `C_c` of (32.1) [growth:covers] chosen after `R_*`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss Anderson2D.Resp
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

/-- (32.12) and the budget give (32.3), that is (31.8) for every order up to `min(n, K)`. -/
private theorem required_of_final {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {K X HH : ℝ} {R : LegRun l n Ωs}
    {ω : GridSpace (Site l) n Ωs} {ell : ℕ} {F : Finset (Site l)} {w : Site l → ℝ}
    (h : FinalFact K X R ω ell F w) (hX : X + K * Real.log 2 ≤ HH) :
    RequiredFact K HH R ω ell F w := by
  intro x₀ N e w' hep k hkN hkK D' hD' j hj
  refine (h x₀ N e w' hep D' hD' j (hj.trans hkN)).trans ?_
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hjK : (j : ℝ) ≤ K := le_trans (by exact_mod_cast hj) hkK
  have h2 : (2 : ℝ) ^ j = Real.exp (j * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [h2, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_right hjK hl2
  linarith

/-- (32.3) [growth:required]: `growth_required` with the cover constant `C_c` of (32.1)
[growth:covers] chosen after `R_*` and before `c_vol`. -/
theorem growth_required' (pr : GrowPar) (hpr : pr.OK) (Amax : ℝ) (hAm : 1 ≤ Amax)
    (hE : ∀ D' : ℝ, 0 < D' → LowE1Stmt pr Amax D')
    (C1 A Adiam D₀ CF : ℝ)
    (hC1 : 2 ≤ C1) (hA : 0 ≤ A) (hAd : 0 ≤ Adiam)
    (hD₀ : 0 < D₀) (hCF : 0 ≤ CF) :
    ∃ Rs0 : ℝ, 2 ≤ Rs0 ∧ ∀ Rs : ℝ, Rs0 ≤ Rs → ∀ Cc : ℝ, 1 ≤ Cc →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 M0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng M HH : ℝ) (T : ℕ → ℝ) (sc : ℕ → Schedule) (Gs : ℕ → ℕ → Spatial.CellGrid l)
      (obs : Finset ℕ) (m : ℕ → ℕ) (ι : Type) [Fintype ι]
      (F : ι → GridSpace (Site l) n Ωs → Finset (Site l))
      (w : ι → GridSpace (Site l) n Ωs → Site l → ℝ),
      M0 ≤ M → pVol l ≤ cvol * (1 / (R.leg 0).γ) → obs.card ≤ 500 →
      (∀ ell ∈ obs, RunBase pr AF N0 (D₀ + CF + 3) R Ng M T sc ell ∧
        GrowthRegion Cc C1 Rs (1 / (R.leg 0).γ) (pVol l) M HH T m ell ∧ T ell ≤ pVol l / 100) →
      (Fintype.card ι : ℝ) ≤ Real.exp (CF * pVol l) → (∀ S, WarmMeas R (F S) (w S)) →
      (∀ h s, (sc h).A s ≤ Amax) →
      gridMeasure P {ω | ∃ ell ∈ obs, GrowthGood pr R ω T (Real.log M) sc Gs ell ∧ ∃ S : ι,
        CandOK A Adiam (1 / (R.leg 0).γ) M T m ell (F S ω) (w S ω) ∧ Survives R ω T ell (F S ω) ∧
        ¬ RequiredFact (1 / (R.leg 0).γ) HH R ω ell (F S ω) (w S ω)} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D₀)) := by
  obtain ⟨Rs0, hRs0, HF⟩ := growth_final pr hpr Amax hAm hE (D₀ + CF + 3) (by linarith) C1 A Adiam
    hC1 hA hAd
  refine ⟨Rs0, hRs0, fun Rs hRs Cc hCc => ?_⟩
  have hRs2 : 2 ≤ Rs := hRs0.trans hRs
  have hcK : 1 ≤ pr.cK := hpr.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨Cst, hCst, ε, c, hε, hc, AF0, HF⟩ := HF Rs (C1 * Rs) hRs
  obtain ⟨M1, HS⟩ := growth_sched Cc pr.cK C1 Rs ε hCc hcK hC1 hRs2 hε
  obtain ⟨M2, HB⟩ := growth_budget Cc pr.cK C1 Rs Cst hCc hcK hC1 hRs2 (by linarith)
  refine ⟨min c 1, by positivity, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, HF⟩ := HF AF hAF
  refine ⟨N0, max (max M1 M2) (Real.exp (8 + CF)), ?_⟩
  intro l _ n Ωs _ P _ R Ng M HH T sc Gs obs m ι _ F w hM hp hobs hreg hcard hmeas hA'
  rcases obs.eq_empty_or_nonempty with rfl | ⟨ell₀, hell₀⟩
  · simp
  set K := 1 / (R.leg 0).γ with hK
  have hγ : 0 < (R.leg 0).γ := ((hreg ell₀ hell₀).1.2.1 0).2.2.2.2.1.1
  have hK0 : 0 < K := one_div_pos.2 hγ
  have hpc : pVol l ≤ c * K := hp.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hK0.le)
  have hpK : pVol l ≤ K := hp.trans (by nlinarith [min_le_right c 1])
  have hM1 : M1 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : M2 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hrun : ∀ ell ∈ obs, GrowthRun pr C1 Rs (C1 * Rs) ε c AF N0 (D₀ + CF + 3) R Ng M T sc ell :=
    fun ell he => by
      obtain ⟨h1, h2, h3⟩ := hreg ell he
      exact ⟨h1, growthSched_mono hC1 hRs2 h1.2.2.2.2.2.1 hK0.le le_rfl (min_le_left _ _)
        (HS (min c 1) K (pVol l) M HH T m ell hM1 h1.2.2.2.2.2 h2 h3 (min_le_right _ _) hp)⟩
  -- one candidate at one observation time
  have hone : ∀ ell ∈ obs, ∀ S : ι, gridMeasure P {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧
      CandOK A Adiam K M T m ell (F S ω) (w S ω) ∧ Survives R ω T ell (F S ω) ∧
      ¬ RequiredFact K HH R ω ell (F S ω) (w S ω)} ≤
      3 * ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D₀ + CF + 3))) := fun ell he S => by
    refine (measure_mono ?_).trans
      (HF l n Ωs P R Ng M T sc Gs ell m (F S) (w S) (hrun ell he) hA' (hmeas S))
    rintro ω ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun h5 => h4 (required_of_final h5 ?_)⟩
    exact HB K (pVol l) M HH T m ell hM2 (hreg ell he).1.2.2.2.2.2 (hreg ell he).2.1
      (hreg ell he).2.2 hpK
  -- the volume pays for the candidates
  have hlogV : 8 + CF ≤ Real.log ((l : ℝ) ^ 2) := by
    have h1 : 8 + CF ≤ Real.log M := by
      rw [← Real.log_exp (8 + CF)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hM)
    have h2 := sched_log_le hC1 hRs2 (hreg ell₀ hell₀).1.2.2.2.2.2.1 (hrun ell₀ hell₀).2 ell₀
      (by have := (hrun ell₀ hell₀).2.1; omega) le_rfl
    have h3 := (hreg ell₀ hell₀).2.2
    unfold pVol at h3
    linarith
  set V := (l : ℝ) ^ 2 with hV
  have hV0 : 0 < V := by
    by_contra hcon
    have : V = 0 := le_antisymm (not_lt.1 hcon) (sq_nonneg _)
    rw [this, Real.log_zero] at hlogV
    linarith
  have hexp : ∀ x : ℝ, V ^ x = Real.exp (Real.log V * x) := fun x => Real.rpow_def_of_pos hV0 x
  have hfin : 500 * Real.exp (CF * pVol l) * (3 * V ^ (-(D₀ + CF + 3))) ≤ V ^ (-D₀) := by
    have h15 : (1500 : ℝ) ≤ Real.exp 8 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h2]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) h1.le 8)
    have hpv : pVol l = 1 + Real.log V := rfl
    calc 500 * Real.exp (CF * pVol l) * (3 * V ^ (-(D₀ + CF + 3)))
        = 1500 * (Real.exp (CF * pVol l) * V ^ (-(D₀ + CF + 3))) := by ring
      _ ≤ Real.exp 8 * (Real.exp (CF * pVol l) * V ^ (-(D₀ + CF + 3))) := by gcongr
      _ = Real.exp (8 + CF - 3 * Real.log V + Real.log V * (-D₀)) := by
          rw [hexp, ← Real.exp_add, ← Real.exp_add, hpv]; ring_nf
      _ ≤ Real.exp (Real.log V * (-D₀)) := Real.exp_le_exp.2 (by linarith)
      _ = V ^ (-D₀) := (hexp _).symm
  -- the union
  calc _ ≤ gridMeasure P (⋃ ell ∈ obs, ⋃ S ∈ (Finset.univ : Finset ι),
        {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧
          CandOK A Adiam K M T m ell (F S ω) (w S ω) ∧ Survives R ω T ell (F S ω) ∧
          ¬ RequiredFact K HH R ω ell (F S ω) (w S ω)}) := by
        refine measure_mono ?_
        rintro ω ⟨ell, he, h1, S, h2, h3, h4⟩
        simp only [Set.mem_iUnion]
        exact ⟨ell, he, S, Finset.mem_univ _, h1, h2, h3, h4⟩
    _ ≤ ∑ ell ∈ obs, ∑ S ∈ (Finset.univ : Finset ι),
        3 * ENNReal.ofReal (V ^ (-(D₀ + CF + 3))) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun ell he =>
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun S _ => hone ell he S))
    _ = ENNReal.ofReal ((obs.card : ℝ) * (Fintype.card ι : ℝ) *
          (3 * V ^ (-(D₀ + CF + 3)))) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat, mul_assoc]
    _ ≤ ENNReal.ofReal (V ^ (-D₀)) := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hfin)
        have h1 : (obs.card : ℝ) ≤ 500 := by exact_mod_cast hobs
        have : 0 ≤ V ^ (-(D₀ + CF + 3)) := Real.rpow_nonneg hV0.le _
        gcongr

end Anderson2D.Growth
