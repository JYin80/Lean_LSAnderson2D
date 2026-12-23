module

public import Anderson2D.Flow.BaseGapMaximal

/-!
# The gap along the frozen process with constants before the start bound

The maximal bound (5.35) for the analytic gap along the frozen process for `H₀ + diag Z`, with
`C_s`, `C_D`, `N₀` chosen before the start bound `q₀`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Flow

open Filter Topology

/-- (5.35) on the grid as in `resp_gapMaximal'`, with `C_s`, `C_D`, `N₀` chosen before the start
bound `q₀`, which is only asked to be nonnegative. -/
theorem resp_gapMaximal'' (q J Ac KV C8 D0 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hD0 : 0 < D0) :
    ∃ Cs CD : ℝ, 0 < Cs ∧ 0 < CD ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ q₀ : ℝ, 0 ≤ q₀ →
      ∀ (l : ℕ) [NeZero l]
      (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 10) → 1 ≤ x → truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x →
      x ^ 2 ≤ Ng → Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 →
      (∀ ω, RealSym (H0 ω)) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ ω, AnalyticGap (analyticQ (stateG' (H0 ω) E γ (z₀ ω, gridTime g k₀))
        (remVar γ (gridTime g k₀))) q₀) →
      (∀ ω k a b, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
          ContDiffAt ℝ 3 (fun Z'' => analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
            (remVar γ (gridTime g (k + 1))) a b) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun Z'' => analyticQ
            (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a b)
              Z'‖ ≤ Ng ^ AF) →
      (∀ ω k a b, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ‖analyticQ (stateG' (H0 ω) E γ (Z, gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a
              b -
            analyticQ (stateG' (H0 ω) E γ (Z, gridTime g k)) (remVar γ (gridTime g k)) a b -
            ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
              deriv (fun s => analyticQ (stateG' (H0 ω) E γ (Z, s)) (remVar γ s) a b)
                (gridTime g k)‖ ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).re) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).re) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).im) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) →
      gridMeasure P {ω | ∃ j : ℕ, k₀ + j ≤ n ∧
        (frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω
          j).1 = true ∧
        ¬ AnalyticGap (analyticQ (stateG' (H0 ω) E γ ((frozenSeq g γ
            (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω j).2,
            gridTime g (k₀ + j))) (remVar γ (gridTime g (k₀ + j))))
          (Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀)) * q₀ +
            (1 - Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) *
              (q ^ 2 + Cs * J * Real.sqrt γ) +
            CD * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ))} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D0)) := by
  have hq' : 0 < q ∧ q < 1 := hq
  obtain ⟨Cs, hCs, hgf⟩ := bgm_facts q J Ac KV C8 hq' hJ
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hcr0 : 0 < Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) :=
    div_pos (Real.sqrt_pos.2 (by positivity)) h1q
  refine ⟨Cs, Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) + 1, hCs, by positivity,
    fun AF hAF => ?_⟩
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D0 + 2) (1 / 128) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  refine ⟨max (max N1 100) (q + q ^ 2 + Cs * J), ?_⟩
  intro q₀ hq₀ l _ E γ n Ωs _ P _ g Ng x k₀ z₀ H0 hγ hγ1 hγl hN0 hlN hmesh hx hcap hxN hz₀ hH0 hHs
    hT h0 h3 h2
  have hN100 : 100 ≤ Ng := (le_max_right _ _).trans ((le_max_left _ _).trans hN0)
  have hNt := hN1 Ng ((le_max_left _ _).trans ((le_max_left _ _).trans hN0))
  have hE1N : q + q ^ 2 + Cs * J ≤ Ng := (le_max_right _ _).trans hN0
  have hNpos : 0 < Ng := by linarith
  by_cases hk₀ : k₀ ≤ n
  swap
  · refine le_trans (measure_mono (μ := gridMeasure P) (t := ∅) ?_) (by simp)
    rintro ω ⟨j, hjn, -⟩
    omega
  have hcV : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := bgm_card
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by nlinarith
  have hd1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  have hK0 : 0 ≤ Ng ^ AF := Real.rpow_nonneg hNpos.le _
  have hKδ : (Ng ^ AF) ^ 2 * Ng ^ (-(2 * AF + 10)) = 1 / Ng ^ 10 := bgm_Kδ hNpos
  have hδ0 : 0 ≤ Ng ^ (-(2 * AF + 10)) := Real.rpow_nonneg hNpos.le _
  have hδ1 : Ng ^ (-(2 * AF + 10)) ≤ 1 / 2 := by
    have hK1 : 1 ≤ Ng ^ AF := Real.one_le_rpow (by linarith) hAF
    have h1 : Ng ^ (-(2 * AF + 10)) ≤ (Ng ^ AF) ^ 2 * Ng ^ (-(2 * AF + 10)) :=
      le_mul_of_one_le_left hδ0 (one_le_pow₀ hK1)
    have hN10 : 1 / Ng ^ 10 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ Ng ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hN100 10)
      linarith
    linarith
  have hp1 : 1 ≤ 1 + Real.log ((l : ℝ) ^ 2) := by have := Real.log_nonneg hV1; linarith
  have hsJ : 1 ≤ Real.sqrt J := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hJ
  have hJ4 : 1 ≤ J ^ (1 / 4 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hsγ : Real.sqrt γ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hγ1
  have hγ0 : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hBgγ : 4 * γ ≤ 4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2 := by
    have h1q1 : (1 - q) ^ 2 ≤ 1 := by nlinarith [hq'.1, hq'.2]
    rw [le_div_iff₀ (by positivity)]
    have hA2 : 1 ≤ Ac ^ 2 := one_le_pow₀ hA
    have h1 : 1 ≤ Real.sqrt J * Ac ^ 2 := one_le_mul_of_one_le_of_one_le hsJ hA2
    have h4 : 0 ≤ 4 * γ := by positivity
    calc 4 * γ * (1 - q) ^ 2 ≤ 4 * γ * 1 := mul_le_mul_of_nonneg_left h1q1 h4
      _ ≤ 4 * γ * (Real.sqrt J * Ac ^ 2) := mul_le_mul_of_nonneg_left h1 h4
      _ = 4 * Real.sqrt J * Ac ^ 2 * γ := by ring
  have hσ2 : Real.sqrt (12 * Real.exp 2 * (4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2)) ^ 2 =
      12 * Real.exp 2 * (4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hσ2' := bgm_sigma hN100 hV1 hlN hxN hγ hγ1 hKδ hBgγ
  rw [← hcV, ← hσ2] at hσ2'
  have hr0 : 0 < Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) * Ac * J ^ (1 / 4 : ℝ) *
      Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) := by
    have : 0 < Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) := Real.sqrt_pos.2 (by positivity)
    have : 0 < Ac := by linarith
    positivity
  have hX0 : 0 ≤ q ^ 2 + Cs * J * Real.sqrt γ := by positivity
  have hE10 : 0 ≤ q + q ^ 2 + Cs * J := by
    have : 0 ≤ Cs * J := by positivity
    nlinarith [hq'.1]
  have hEd0 : 0 ≤ (3 * ((Fintype.card (Site l) : ℕ) : ℝ) + 5) * Ng ^ AF +
      (q + q ^ 2 + Cs * J) := by positivity
  -- the core
  have hcore := bgm_core (Θ := {H : Matrix (Site l) (Site l) ℂ // RealSym H}) P g hγ
    (fun (t : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) (k : ℕ) =>
      respGuardSet' t.1 E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k)
    (fun k => bgm_guard_measurable hγ ⟨hq'.1.le, hq'.2⟩ g k) hx hk₀
    (fun ω => (⟨H0 ω, hHs ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}))
    hH0.subtype_mk z₀ hz₀
    (fun t k Z => analyticQ (stateG' t.1 E γ (Z, gridTime g k)) (remVar γ (gridTime g k)))
    (fun k a b => bgm_Q_meas hγ _ a b) hK0 hmesh hδ1 (by positivity) hr0
    (by positivity : 0 < Real.sqrt γ / (16 * (l : ℝ) ^ 2))
    (Real.sqrt_pos.2 (by positivity)) (by positivity : 0 < Real.sqrt γ / Ng ^ 4) hq₀ hX0 hEd0
    hσ2' hT h0 (fun ω k a b Z hZ Z' hZ' => h3 ω k a b Z hZ Z' hZ')
    (fun ω k Z hZ => by
      obtain ⟨hp, hguard, -⟩ := id hZ
      have hW := hgf l (H0 ω) (hHs ω) E γ Z (gridTime g k) hγ hγ1 hp hguard
      refine ⟨_, hW, fun a b => ?_⟩
      have hΔ1 : gridTime g (k + 1) - gridTime g k ≤ 1 :=
        ((bgm_step_le_mesh g k).trans hmesh).trans (by linarith)
      have h3Z := h3 ω k a b Z hZ Z (Metric.mem_closedBall_self (by positivity))
      refine (bgm_step (hHs ω) hγ hγ1 g k hp hK0 hq'.1.le hX0 hguard.1 hW hΔ1 a b
        ⟨h3Z.1.of_le (by norm_num), h3Z.2 2 (by simp)⟩ (h2 ω k a b Z hZ)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : Cs * J * Real.sqrt γ ≤ Cs * J := by
        have := mul_le_mul_of_nonneg_left hsγ (by positivity : 0 ≤ Cs * J)
        linarith
      linarith)
    (fun ω k Z hZ w => by
      obtain ⟨hp, hguard, -⟩ := hZ
      exact bgm_hgrad (hHs ω) hγ hq' hp hguard w)
  -- the leftover terms
  have herr := bgm_err g hN100 hAF hγ hγ1 hd1 (by rw [hcV]; exact hlN)
    (by rw [hcV]; exact hγl) hx hxN hcap hmesh (by rw [hcV]; exact hT) hk₀ hE1N
  refine (measure_mono (μ := gridMeasure P) ?_).trans (hcore.trans ?_)
  · rintro ω ⟨j, hjn, halive, hng⟩
    refine ⟨j, hjn, halive, fun hg => hng ?_⟩
    have hτ : 0 ≤ gridTime g (k₀ + j) - gridTime g k₀ :=
      sub_nonneg.2 (bgm_time_mono g (Nat.le_add_right k₀ j))
    have he1 : Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have hx0 : 0 ≤ x := by linarith
    have hsum0 : 0 ≤ ∑ k ∈ Finset.Ico k₀ n,
        (2 * (Ng ^ AF * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
          ((3 * ((Fintype.card (Site l) : ℕ) : ℝ) + 5) * Ng ^ AF + (q + q ^ 2 + Cs * J)) *
            (gridTime g (k + 1) - gridTime g k) ^ 2) := by
      refine Finset.sum_nonneg fun k _ => ?_
      have hv := (bgm_stepVar_le g hγ.le k).1
      have hte : 0 ≤ taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x := by
        unfold taylorErr gaussTail
        have h1 := Real.rpow_nonneg hv (3 / 2)
        have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card (Site l)) : (0 : ℝ) ≤ _)
          (3 / 2)
        positivity
      positivity
    have hlev0 : 0 ≤ Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀)) * q₀ +
        (1 - Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) *
          (q ^ 2 + Cs * J * Real.sqrt γ) +
        Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) * Ac * J ^ (1 / 4 : ℝ) *
          Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) +
        (Fintype.card (Site l) : ℝ) * (Real.sqrt (γ * Ng ^ (-(2 * AF + 10))) * Ng ^ AF * x) +
        (Fintype.card (Site l) : ℝ) * (2 * (2 * (Real.sqrt γ / (16 * (l : ℝ) ^ 2)))) +
        (Fintype.card (Site l) : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
          (2 * (Ng ^ AF * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
            ((3 * ((Fintype.card (Site l) : ℕ) : ℝ) + 5) * Ng ^ AF + (q + q ^ 2 + Cs * J)) *
              (gridTime g (k + 1) - gridTime g k) ^ 2) := by
      have : 0 ≤ (1 - Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) *
          (q ^ 2 + Cs * J * Real.sqrt γ) := mul_nonneg (by linarith) hX0
      have := hq₀
      positivity
    refine bgm_gap_mono hlev0 ?_ hg
    have hVrA : (Fintype.card (Site l) : ℝ) * (2 * (2 * (Real.sqrt γ / (16 * (l : ℝ) ^ 2)))) =
        Real.sqrt γ / 4 := by
      rw [hcV]
      field_simp
      ring
    have hpγ : Real.sqrt γ ≤ Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ.le hp1)
    have hfin : Real.sqrt γ ≤ Ac * J ^ (1 / 4 : ℝ) *
        Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) := by
      have h1 : 1 ≤ Ac * J ^ (1 / 4 : ℝ) := one_le_mul_of_one_le_of_one_le hA hJ4
      have := mul_le_mul h1 hpγ hγ0.le (by positivity)
      linarith
    have hlev := bgm_level (e := Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) (q₀ := q₀)
      (X := q ^ 2 + Cs * J * Real.sqrt γ)
      (r := Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) * Ac * J ^ (1 / 4 : ℝ) *
        Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ))
      (cr := Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q)) (AJ := Ac * J ^ (1 / 4 : ℝ))
      (sp := Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ)) (by ring) hVrA herr hfin hγ0.le
    refine hlev.trans (le_of_eq ?_)
    ring
  -- the probabilities
  have hrσ := bgm_rσ hq'.2 hJ hA hD0 hγ hp1
  have hAz := bgm_az hN100 hV1 hlN hxN hγ hγ1 hKδ hδ0
  have t2 := bgm_tail2 hV1 hlN hD0 hNt hAz
  have hP := bgm_prob hV1 hD0 hrσ t2
  rw [← neg_div] at hP
  rw [hcV, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hP

end Anderson2D.Flow
