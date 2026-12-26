module

public import AndersonEdge.Current.EdgePair
public import AndersonEdge.Current.EdgeMoment

/-!
# The bound of `E₂` along the grid (§52.5)

(40.16) of the bulk paper on the good event of the tests with the masses of the cells.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial Anderson2D.Native

noncomputable section

namespace AndersonEdge.Current

variable {L : ℕ} [NeZero L]

/-! ### Bounds on a ball and the number of sites -/

/-- Uniform bounds of the derivatives of orders `0`–`3` of a `C³` function on a ball. -/
private lemma edgeEnergy_cap {Φ : energy_Sp L → ℝ} (hΦ : ContDiff ℝ 3 Φ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : energy_Sp L, ‖q‖ ≤ R → ∀ i : ℕ, i ≤ 3 →
      ‖iteratedFDeriv ℝ i Φ q‖ ≤ C := by
  set g : energy_Sp L → ℝ := fun q => ∑ i ∈ Finset.range 4, ‖iteratedFDeriv ℝ i Φ q‖
    with hg
  have hgc : Continuous g := continuous_finsetSum _ fun i hi =>
    (hΦ.continuous_iteratedFDeriv (by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i ≤ 3))).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : energy_Sp L) R).exists_bound_of_continuousOn
    hgc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun q hq i hi => ?_⟩
  have hq' : q ∈ Metric.closedBall (0 : energy_Sp L) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖iteratedFDeriv ℝ i Φ q‖ ≤ g q :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i Φ q‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by omega))
  have h2 := hC q hq'
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h2
  exact h1.trans (h2.trans (le_max_left _ _))

/-- The number of sites of the torus is `L²`. -/
private lemma edgeEnergy_card : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
  simp [Site, Fintype.card_prod, ZMod.card, sq]

/-! ### The state at a node as a point of the joint variable -/

/-- `½E₂` at the node `k` of the history is `½E₂` of the joint variable of that node. -/
private lemma edgeEnergy_E_node (Y E δ γ : ℝ) {n : ℕ} (g : GridNodes n)
    (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (hΦ : ∀ w x, 0 ≤ (Φ w).2 x) (f : Site L → ℝ)
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (k : ℕ) :
    ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
        (ctNode Y E δ γ g k₀ k₁ Φ ω k)) f =
      energy_E Y E δ γ f (energy_th Y γ g k₀ k₁ Φ ω,
        (ctGridZ g γ ω k - ctGridZ g γ ω k₁, gridTime g k)) := by
  obtain ⟨hs, hd⟩ := energy_node_eq Y E δ γ g k₀ k₁ Φ hΦ ω k
  rw [hs, hd]
  simp only [energy_E]

/-- `J` at the node `k` of the history is `J` of the joint variable of that node. -/
private lemma edgeEnergy_J_node (Y E δ γ : ℝ) {n : ℕ} (g : GridNodes n)
    (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (hΦ : ∀ w x, 0 ≤ (Φ w).2 x) (j : ℕ)
    (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (k : ℕ) :
    ctJ j (ctNode Y E δ γ g k₀ k₁ Φ ω k)
        (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k)) =
      energy_J Y E δ γ j (energy_th Y γ g k₀ k₁ Φ ω,
        (ctGridZ g γ ω k - ctGridZ g γ ω k₁, gridTime g k)) := by
  obtain ⟨hs, hd⟩ := energy_node_eq Y E δ γ g k₀ k₁ Φ hΦ ω k
  rw [hs, hd]
  simp only [energy_J]

/-- The tests at the node `k` of the history are tests of the state `ctSt` with the potential and
strengths after the time of `k₁` and the noise increment since `k₁`. -/
private lemma edgeEnergy_tests_node (Y E δ γ : ℝ) {n : ℕ} (g : GridNodes n)
    (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (hΦ : ∀ w x, 0 ≤ (Φ w).2 x) (ω : GridSpace (Site L) n fun _ => Site L → ℝ) (k : ℕ)
    (q env C₀ Cn : ℝ) (o : ℕ) (G : CellGrid L)
    (h : EdgeTests (ctNode Y E δ γ g k₀ k₁ Φ ω k) q env C₀ Cn o G) :
    EdgeTests (ctSt Y E δ γ (energy_th Y γ g k₀ k₁ Φ ω).1
      (ctHistStr Y γ g k₀ k₁ Φ ω) (gridTime g k) (ctGridZ g γ ω k - ctGridZ g γ ω k₁))
      q env C₀ Cn o G := by
  obtain ⟨hs, hd⟩ := energy_node_eq Y E δ γ g k₀ k₁ Φ hΦ ω k
  rw [hd] at h
  simp only [energy_st, ← hs] at h
  exact h

/-! ### The assembly -/

set_option maxHeartbeats 400000 in
-- The assembly holds two caps, the telescoping sum, the excursion and truncation events and the
-- error budget in one context.
/-- (40.16) of the bulk paper on the grid from the two generator bounds: the drift of `½E₂` with
the constant `C_v` and the drift of `J` with the constants `C_m`, `K₀`. -/
theorem edge_core (q : ℝ) (k o : ℕ) (C₀ Cn κm κp : ℝ) (Cv Cm K₀ : ℝ) (hCv : 0 < Cv)
    (hCm : 0 < Cm)
    (Hv : ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      (∀ x, 0 ≤ a x) →
      EdgeTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn o G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
        ctGen Y E δ γ v₀ a (fun d => ctEnergy (ctTwo Y δ a d) f) Z s ≤
          Cv * (L : ℝ) ^ 2 *
            (1 + ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))))
    (Hm : ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      K₀ ≤ 1 / γ → (∀ x, 0 ≤ a x) →
      EdgeTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn o G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ctGen Y E δ γ v₀ a (fun d => ctJ k d (ctTwo Y δ a d)) Z s ≤
        -ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z)) + Cm) :
    ∀ (L : ℕ) [NeZero L] (Y E δ γ env Bd s₀ s₁ s₂ AF : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 →
      K₀ ≤ 1 / γ → 0 ≤ AF → (1 / γ) ^ 2 * Real.exp s₂ ≤ (L : ℝ) ^ 2 →
    ∀ (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)), Measurable Φ →
      (∀ w x, |(Φ w).1 x| ≤ 1 ∧ 0 ≤ (Φ w).2 x ∧ (Φ w).2 x ≤ 1) →
    ∀ (Pseed : Measure (Site L → ℝ)) [IsProbabilityMeasure Pseed],
    ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ,
    ∀ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (Gr : ℕ → CellGrid L) (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      GridSizes L γ g Ng x N₀ AF 60 → k₀ < k₁ → g.time k₀ = s₀ → g.time k₁ = s₁ →
      g.time (Fin.last n) = s₂ → P k₀ = Pseed →
      P k₁ = Measure.pi (fun _ : Site L => unifLaw (1 / 2)) →
      (∀ k, (Gr k).Comparable κm κp (ellAt (1 / γ) (gridTime g k))) →
      MeasurableSet[gridPast k₁] A → (∀ ω ∈ A, ∀ z, |ω.1 k₀ z| ≤ Bd) →
      ∫ ω in edgeGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr,
          ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω n)) f
          ∂(gridMeasure P) ≤
        ∫ ω in A,
          (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) f +
            Cv * (L : ℝ) ^ 2 * ctJ k (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)
              (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)))
          ∂(gridMeasure P) +
        Cv * (1 + Cm) * (L : ℝ) ^ 2 * (s₂ - s₁) + ε := by
  intro L _ Y E δ γ env Bd s₀ s₁ s₂ AF hY hδ hγ hγ1 hK hAF hLs Φ hΦm hΦb Pseed _ f hf ε hε
  -- constants fixed by the data
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  set V : ℝ := (Fintype.card (Site L) : ℝ) with hV
  have hVL : V = (L : ℝ) ^ 2 := edgeEnergy_card
  have hV1 : 1 ≤ V := by rw [hVL]; nlinarith
  set c' := Cv * (L : ℝ) ^ 2 with hc'
  have hc'0 : 0 ≤ c' := by positivity
  set Ψ := energy_Psi (L := L) Y E δ γ f k c' with hΨdef
  have hΨ : ContDiff ℝ 3 Ψ := energy_Psi_contDiff Y E δ γ hY hδ hγ f k c'
  have hΨv : ∀ q, Ψ q = energy_E Y E δ γ f q + c' * energy_J Y E δ γ k q := fun q => by
    simp only [hΨdef, energy_Psi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hΨE : ∀ q, energy_E Y E δ γ f q ≤ Ψ q ∧ 0 ≤ Ψ q := fun q => by
    have h1 := energy_E_bounds Y E δ γ hY hδ hγ f q
    have h2 := (energy_J_bounds Y E δ γ hY hδ hγ hγ1 k q).1
    have h3 : 0 ≤ c' * energy_J Y E δ γ k q := mul_nonneg hc'0 h2
    rw [hΨv]
    constructor <;> linarith
  set Ef := energy_Ef f with hEfdef
  have hEf0 : 0 ≤ Ef := by
    have h := energy_E_bounds (L := L) Y E δ γ hY hδ hγ f 0
    linarith [h.1, h.2]
  set R := Real.sqrt (32 * V * (Ef + 1) / ε) with hRdef
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 32 * V * (Ef + 1) / ε := Real.sq_sqrt (by positivity)
  set Rθ := |Bd| + R / Y + 2 with hRθdef
  have hRθ0 : 0 ≤ Rθ := by positivity
  obtain ⟨C, hC0, hCb⟩ := edgeEnergy_cap hΨ (Rθ + (R + 1) + s₂)
  set Ktot := Ef + C * (1 + V) * |s₂| + C * (V ^ (3 / 2 : ℝ) / 2 + 3) with hKtot
  have hKtot0 : 0 ≤ Ktot := by positivity
  refine ⟨2 * Ktot / ε + 1, ?_⟩
  intro n g k₀ k₁ Ng x P _ Gr A hGS hk01 hs₀ hs₁ hs₂ hP0 hP1 hGr hA hAB
  obtain ⟨-, -, -, hN0, hLN, hmeshC, hx1, hcap, hxN⟩ := hGS
  -- the grid sizes
  have hNg1 : 1 ≤ Ng := le_trans (by nlinarith) hLN
  have hNg0 : 0 < Ng := by linarith
  have hmesh : g.mesh ≤ 1 / Ng ^ 2 := by
    refine hmeshC.trans ?_
    calc Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
      _ = 1 / Ng ^ 2 := by
          rw [Real.rpow_neg hNg0.le, one_div]
          norm_cast
  have hmesh1 : g.mesh ≤ 1 := hmesh.trans (by
    rw [div_le_one (by positivity)]
    nlinarith)
  have hk1n : (k₁ : ℕ) ≤ n := Nat.lt_succ_iff.1 k₁.isLt
  have hk01' : (k₀ : ℕ) < k₁ := hk01
  have hn : 0 < n := by omega
  have hx0 : 0 ≤ x := by linarith
  have hvx : ∀ j, Real.sqrt (g.stepVarN γ j) * x ≤ 1 := fun j =>
    (energy_v_small g hγ hγ1 hNg1 hmesh hx0 hxN j).2
  have hlast : g.time (Fin.last n) = s₂ := hs₂
  have hgt1 : gridTime g k₁ = s₁ := by rw [energy_gridTime_fin g k₁, hs₁]
  have hgtn : gridTime g n = s₂ := by
    have := energy_gridTime_fin g (Fin.last n)
    rw [Fin.val_last] at this
    rw [this, hs₂]
  set c := Cv * (1 + Cm) * (L : ℝ) ^ 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  set θ := energy_th Y γ g k₀ k₁ Φ with hθdef
  have hθ : Measurable[gridPast k₁] θ := energy_th_meas Y γ g k₀ k₁ hk01 hΦm
  have hθm : Measurable θ := hθ.mono (gridPast_le _) le_rfl
  have hC : ∀ q : energy_Sp L, ‖q‖ ≤ Rθ + (R + 1) + g.time (Fin.last n) →
      ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i Ψ q‖ ≤ C := by rw [hlast]; exact hCb
  set J := n - (k₁ : ℕ) with hJdef
  have hJ : (k₁ : ℕ) + J = n := by omega
  have hTel := energy_telescope P g hγ hγ1 hR0 hx1 hvx hmesh1 hRθ0 hc0 k₁ hΨ
    (fun q => (hΨE q).2) hC hθ hA J hJ.le
  set μ := gridMeasure (ι := Site L) P with hμ
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold gridMeasure; infer_instance
  -- the joint variable at the nodes
  set qk : ℕ → (GridSpace (Site L) n fun _ => Site L → ℝ) → energy_Sp L := fun j ω =>
    (θ ω, (ctGridZ g γ ω j - ctGridZ g γ ω k₁, gridTime g j)) with hqkdef
  have hqk : ∀ j, Measurable (qk j) := fun j =>
    hθm.prodMk ((((energy_Z_meas (L := L) g γ (le_refl j)).mono (gridPast_le _) le_rfl).sub
      ((energy_Z_meas (L := L) g γ (le_refl (k₁ : ℕ))).mono (gridPast_le _) le_rfl)).prodMk
      measurable_const)
  have hΦ0 : ∀ w x, 0 ≤ (Φ w).2 x := fun w x => (hΦb w x).2.1
  have hEn : ∀ ω, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
      (ctNode Y E δ γ g k₀ k₁ Φ ω n)) f = energy_E Y E δ γ f (qk n ω) := fun ω => by
    rw [edgeEnergy_E_node Y E δ γ g k₀ k₁ Φ hΦ0 f ω n]
  have hRHS : ∀ ω, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
      (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) f + Cv * (L : ℝ) ^ 2 * ctJ k
        (ctNode Y E δ γ g k₀ k₁ Φ ω k₁) (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
          (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) = Ψ (qk k₁ ω) := fun ω => by
    rw [edgeEnergy_E_node Y E δ γ g k₀ k₁ Φ hΦ0 f ω k₁,
      edgeEnergy_J_node Y E δ γ g k₀ k₁ Φ hΦ0 k ω k₁, hΨv]
  -- the good and bad events
  set Gd : Set (GridSpace (Site L) n fun _ => Site L → ℝ) :=
    {ω | ∀ j : ℕ, (k₀ : ℕ) ≤ j → j ≤ n → ∀ y, |ctGridZ g γ ω j y - ctGridZ g γ ω k₀ y| ≤ R / 2}
    with hGddef
  set T : Set (GridSpace (Site L) n fun _ => Site L → ℝ) := truncEvent x with hTdef
  set B := toMeasurable μ (Tᶜ ∪ Gdᶜ) with hBdef
  have hBm : MeasurableSet B := measurableSet_toMeasurable μ _
  have hGdc : μ Gdᶜ ≤ ENNReal.ofReal (2 * V * Real.exp (-(R / 2) ^ 2 / (2 * γ))) := by
    refine (measure_mono ?_).trans (energy_excursion P g hγ k₀ (by positivity : 0 ≤ R / 2))
    intro ω hω
    simp only [hGddef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨j, h1, h2, y, hy⟩ := hω
    exact ⟨j, h1, h2, y, hy⟩
  have hTc : μ Tᶜ ≤ ENNReal.ofReal (1 / Ng ^ 2) := by
    refine (truncEvent_compl_le_exp P hx0).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp := energy_exp_le (d := Fintype.card (Site L)) hn Fintype.card_pos hNg1
      (by positivity : (0 : ℝ) ≤ max (60 + 2) (AF + 4)) hcap
    have hA0 : (0 : ℝ) < 2 * n * Fintype.card (Site L) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    calc 2 * (n : ℝ) * (Fintype.card (Site L) : ℝ) * Real.exp (-x ^ 2 / 2) ≤
          2 * n * Fintype.card (Site L) * ((2 * n * Fintype.card (Site L) : ℝ)⁻¹ / Ng ^ 2) :=
          mul_le_mul_of_nonneg_left hexp hA0.le
      _ = 1 / Ng ^ 2 := by field_simp
  have hBr : μ.real B ≤ 1 / Ng ^ 2 + 2 * V * Real.exp (-(R / 2) ^ 2 / (2 * γ)) := by
    have h1 : μ.real B = μ.real (Tᶜ ∪ Gdᶜ) := by
      simp only [Measure.real, hBdef, measure_toMeasurable]
    rw [h1]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hTc
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hGdc
  -- the good event is in the surviving event, up to the bad event
  have hθ1 : ∀ ω y, (θ ω).1 y = ctHistVi Y γ g k₀ k₁ ω y +
      (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 y := fun ω y => by
    simp only [hθdef, energy_th, Pi.add_apply]
  have hθ2 : ∀ ω, (θ ω).2 = fun x => Real.sqrt (ctHistStr Y γ g k₀ k₁ Φ ω x) :=
    fun ω => by
    simp only [hθdef, energy_th]
  have hθdef' : ∀ ω,
      θ ω = ((θ ω).1, fun x => Real.sqrt (ctHistStr Y γ g k₀ k₁ Φ ω x)) :=
    fun ω => Prod.ext rfl (hθ2 ω)
  have hstr0 : ∀ ω x, 0 ≤ ctHistStr Y γ g k₀ k₁ Φ ω x := fun ω x => (hΦb _ x).2.1
  have hGood : edgeGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr ⊆
      energy_S g γ R x Rθ c k₁ Ψ θ A J ∪ B := by
    intro ω hω
    by_cases hbad : ω ∈ Tᶜ ∪ Gdᶜ
    · exact Or.inr (subset_toMeasurable μ _ hbad)
    left
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hbad
    obtain ⟨hT, hGd⟩ := hbad
    obtain ⟨hωA, htests⟩ := hω
    have hZ : ∀ j, (k₁ : ℕ) ≤ j → j ≤ n →
        ‖ctGridZ g γ ω j - ctGridZ g γ ω k₁‖ ≤ R := by
      intro j h1 h2
      refine (pi_norm_le_iff_of_nonneg hR0).2 fun y => ?_
      rw [Real.norm_eq_abs, Pi.sub_apply]
      have e1 := hGd j (by omega) h2 y
      have e2 := hGd k₁ hk01'.le hk1n y
      calc |ctGridZ g γ ω j y - ctGridZ g γ ω k₁ y| =
            |(ctGridZ g γ ω j y - ctGridZ g γ ω k₀ y) -
              (ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y)| := by ring_nf
        _ ≤ |ctGridZ g γ ω j y - ctGridZ g γ ω k₀ y| +
              |ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y| := abs_sub _ _
        _ ≤ R := by linarith
    have hθn : ‖θ ω‖ ≤ Rθ := by
      refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hRθ0).2 fun y => ?_,
        (pi_norm_le_iff_of_nonneg hRθ0).2 fun y => ?_⟩
      · have hVi : ctHistVi Y γ g k₀ k₁ ω y =
            ω.1 k₀ y + Y⁻¹ * (ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y) := by
          simp only [ctHistVi, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [Real.norm_eq_abs, hθ1, hVi]
        have e1 : |ω.1 k₀ y| ≤ |Bd| := (hAB ω hωA y).trans (le_abs_self _)
        have e2 : |Y⁻¹ * (ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y)| ≤ R / Y := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hY), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right ((hGd k₁ hk01'.le hk1n y).trans (by linarith))
            hY.le
        have e3 : |(Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 y| ≤ 1 := (hΦb _ y).1
        calc _ ≤ |ω.1 k₀ y + Y⁻¹ * (ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y)| +
              |(Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 y| := abs_add_le _ _
          _ ≤ |ω.1 k₀ y| + |Y⁻¹ * (ctGridZ g γ ω k₁ y - ctGridZ g γ ω k₀ y)| +
              |(Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 y| := by
            gcongr; exact abs_add_le _ _
          _ ≤ Rθ := by rw [hRθdef]; linarith
      · rw [hθ2]
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have : Real.sqrt (ctHistStr Y γ g k₀ k₁ Φ ω y) ≤ 1 :=
          Real.sqrt_le_one.2 (hΦb _ y).2.2
        have : (2 : ℝ) ≤ Rθ := by
          have h1 := abs_nonneg Bd
          have h2 : 0 ≤ R / Y := by positivity
          rw [hRθdef]
          linarith
        linarith
    have hclamp : energy_clamp Rθ (θ ω) = θ ω := by
      unfold energy_clamp
      rw [ite_eq_left hθn]
    have halive : ∀ j ≤ J, (frozenSeq g γ (fun _ => Metric.closedBall (0 : Site L → ℝ) R) x
        k₁ (fun _ => 0) ω j).1 = true := fun j hj =>
      energy_alive_of g γ R hx0 k₁ ω hT j fun i hi => hZ (k₁ + i) (by omega) (by omega)
    have hX : ∀ j ≤ J,
        energy_X g γ R x k₁ j ω = ctGridZ g γ ω (k₁ + j) - ctGridZ g γ ω k₁ :=
      fun j hj => energy_X_alive g γ R x k₁ ω j (halive j hj)
    refine ⟨⟨⟨hωA, hθn⟩, fun j hj => ?_⟩, halive J le_rfl, ?_⟩
    · rw [hclamp, hX j hj, hθdef' ω]
      set s := gridTime g (k₁ + j) with hsdef
      set Zj := ctGridZ g γ ω (k₁ + j) - ctGridZ g γ ω k₁ with hZjdef
      set a := ctHistStr Y γ g k₀ k₁ Φ ω with hadef
      have hs0 : 0 ≤ s := energy_gridTime_nonneg g _
      have htest : EdgeTests (ctSt Y E δ γ (θ ω).1 a s Zj) q env C₀ Cn o (Gr (k₁ + j)) :=
        edgeEnergy_tests_node Y E δ γ g k₀ k₁ Φ hΦ0 ω (k₁ + j) q env C₀ Cn o _
          (htests (k₁ + j) (Nat.le_add_right _ _) (by omega))
      have hcomp : (Gr (k₁ + j)).Comparable κm κp
          (ellOf (ctSt Y E δ γ (θ ω).1 a s Zj)) := by
        rw [energy_ellOf Y E δ γ hγ]
        exact hGr (k₁ + j)
      have hhL : 1 / (ctSt Y E δ γ (θ ω).1 a s Zj).h ≤ (L : ℝ) ^ 2 := by
        rw [energy_inv_h Y E δ γ hγ]
        refine le_trans ?_ hLs
        gcongr
        rw [← hlast]
        exact energy_gridTime_le_last g _
      have hv := Hv L Y E δ γ env (θ ω).1 a (Gr (k₁ + j)) Zj s hY hδ hγ hγ1 hs0 (hstr0 ω)
        htest hcomp hhL f hf
      have hm := Hm L Y E δ γ env (θ ω).1 a (Gr (k₁ + j)) Zj s hY hδ hγ hγ1 hs0 hK
        (hstr0 ω) htest hcomp hhL
      exact energy_genJ_le Y E δ γ hY hδ hγ f k hCv.le (θ ω).1 a (hstr0 ω) Zj s hv hm
    · change energy_X g γ R x k₁ J ω ∈ Metric.closedBall (0 : Site L → ℝ) R
      rw [hX J le_rfl, hJ]
      simpa using hZ n hk1n le_rfl
  -- on the surviving event the energy at the last node is at most `Ψ`
  have hSJ : ∀ ω ∈ energy_S g γ R x Rθ c k₁ Ψ θ A J,
      energy_E Y E δ γ f (qk n ω) ≤ energy_Ph g γ R x Rθ k₁ Ψ θ J ω := by
    rintro ω ⟨⟨⟨-, hθn⟩, -⟩, hact⟩
    have hθn' : ‖θ ω‖ ≤ Rθ := hθn
    have hclamp : energy_clamp Rθ (θ ω) = θ ω := by
      unfold energy_clamp
      rw [ite_eq_left hθn']
    unfold energy_Ph
    rw [hclamp, energy_X_alive g γ R x k₁ ω J hact.1, hJ]
    exact (hΨE _).1
  -- on the start event `Ψ` along the frozen process is `Ψ` at node `k₁`
  have hS0 : ∀ ω ∈ energy_S g γ R x Rθ c k₁ Ψ θ A 0,
      energy_Ph g γ R x Rθ k₁ Ψ θ 0 ω = Ψ (qk k₁ ω) := by
    rintro ω ⟨⟨⟨-, hθn⟩, -⟩, -⟩
    have hθn' : ‖θ ω‖ ≤ Rθ := hθn
    have hclamp : energy_clamp Rθ (θ ω) = θ ω := by
      unfold energy_clamp
      rw [ite_eq_left hθn']
    have hX0 : energy_X g γ R x k₁ 0 ω = 0 := by simp only [energy_X, frozenSeq]
    unfold energy_Ph
    rw [hclamp, hX0]
    simp only [hqkdef, sub_self, add_zero]
  -- measurability and integrability
  have hEn0 : ∀ ω, 0 ≤ energy_E Y E δ γ f (qk n ω) := fun ω =>
    (energy_E_bounds Y E δ γ hY hδ hγ f _).1
  have hEnm : Measurable fun ω => energy_E Y E δ γ f (qk n ω) :=
    (energy_E_contDiff Y E δ γ hY hδ hγ f).continuous.measurable.comp (hqk n)
  have hEn_int : Integrable (fun ω => energy_E Y E δ γ f (qk n ω)) μ :=
    Integrable.of_bound hEnm.aestronglyMeasurable Ef (ae_of_all _ fun ω => by
      have h := energy_E_bounds Y E δ γ hY hδ hγ f (qk n ω)
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
  set Jc := (∑ b : Site L, ∑ y : Site L, (torusDist b y : ℝ) ^ k) /
    (remVar γ (gridTime g k₁) * (L : ℝ) ^ 2) with hJcdef
  have hΨ1_int : Integrable (fun ω => Ψ (qk k₁ ω)) μ :=
    Integrable.of_bound (hΨ.continuous.measurable.comp (hqk k₁)).aestronglyMeasurable
      (Ef + c' * Jc) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hΨE _).2, hΨv]
        have h1 := (energy_E_bounds Y E δ γ hY hδ hγ f (qk k₁ ω)).2
        have h2 := (energy_J_bounds Y E δ γ hY hδ hγ hγ1 k (qk k₁ ω)).2
          (energy_gridTime_nonneg g _)
        have := mul_le_mul_of_nonneg_left h2 hc'0
        linarith)
  have hSJm : MeasurableSet (energy_S g γ R x Rθ c k₁ Ψ θ A J) :=
    gridPast_le _ _ (energy_S_meas g γ R x Rθ c k₁ hΨ hθ hA J)
  have hS0m : MeasurableSet (energy_S g γ R x Rθ c k₁ Ψ θ A 0) :=
    gridPast_le _ _ (energy_S_meas g γ R x Rθ c k₁ hΨ hθ hA 0)
  have hPhJ_int : Integrable (energy_Ph g γ R x Rθ k₁ Ψ θ J) μ :=
    Integrable.of_bound (((energy_comp_meas g γ R x Rθ k₁ J hΨ.continuous hθ _).mono
      (gridPast_le _) le_rfl).aestronglyMeasurable) C (ae_of_all _ fun ω => by
        have hq := energy_q_norm hR0 _ (energy_clamp_norm hRθ0 (θ ω)) _
          (energy_X_norm g γ hR0 hx0 hvx k₁ ω J) (energy_gridTime_nonneg g (k₁ + J))
          (energy_gridTime_le_last g (k₁ + J))
        have := hC _ hq 0 (by norm_num)
        rwa [norm_iteratedFDeriv_zero] at this)
  -- the left side
  have hLeft : ∫ ω in edgeGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr,
      ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
        (ctNode Y E δ γ g k₀ k₁ Φ ω n)) f ∂μ ≤
      ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A J,
          energy_Ph g γ R x Rθ k₁ Ψ θ J ω ∂μ +
        μ.real B * Ef := by
    calc ∫ ω in edgeGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr,
          ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
            (ctNode Y E δ γ g k₀ k₁ Φ ω n)) f ∂μ
          = ∫ ω in edgeGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr,
              energy_E Y E δ γ f (qk n ω) ∂μ := integral_congr_ae (ae_of_all _ hEn)
      _ ≤ ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A J ∪ B,
            energy_E Y E δ γ f (qk n ω) ∂μ :=
          setIntegral_mono_set hEn_int.integrableOn (ae_of_all _ hEn0)
            (Filter.Eventually.of_forall hGood)
      _ ≤ ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A J, energy_E Y E δ γ f (qk n ω) ∂μ +
            ∫ ω in B, energy_E Y E δ γ f (qk n ω) ∂μ := energy_union_le hEn_int hEn0 hSJm hBm
      _ ≤ ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A J,
              energy_Ph g γ R x Rθ k₁ Ψ θ J ω ∂μ +
            ∫ ω in B, Ef ∂μ :=
          add_le_add (setIntegral_mono_on hEn_int.integrableOn hPhJ_int.integrableOn hSJm hSJ)
            (setIntegral_mono_on hEn_int.integrableOn (integrable_const Ef).integrableOn hBm
              fun ω _ => (energy_E_bounds Y E δ γ hY hδ hγ f _).2)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  -- the right side
  have hRight : ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A 0,
      energy_Ph g γ R x Rθ k₁ Ψ θ 0 ω ∂μ ≤
      ∫ ω in A, (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
          (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) f + Cv * (L : ℝ) ^ 2 * ctJ k
            (ctNode Y E δ γ g k₀ k₁ Φ ω k₁) (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
              (ctNode Y E δ γ g k₀ k₁ Φ ω k₁))) ∂μ := by
    calc ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A 0,
            energy_Ph g γ R x Rθ k₁ Ψ θ 0 ω ∂μ
          = ∫ ω in energy_S g γ R x Rθ c k₁ Ψ θ A 0, Ψ (qk k₁ ω) ∂μ :=
          setIntegral_congr_fun hS0m hS0
      _ ≤ ∫ ω in A, Ψ (qk k₁ ω) ∂μ :=
          setIntegral_mono_set hΨ1_int.integrableOn (ae_of_all _ fun ω => (hΨE _).2)
            (Filter.Eventually.of_forall fun ω hω => hω.1.1.1)
      _ = _ := integral_congr_ae (ae_of_all _ fun ω => (hRHS ω).symm)
  -- the summed step errors
  have hsum : ∑ m ∈ Finset.range J,
      (c * (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) +
        C * (1 + Fintype.card (Site L)) * (gridTime g (k₁ + m + 1) - gridTime g (k₁ + m)) ^ 2 +
        C * taylorErr (Fintype.card (Site L)) (g.stepVarN γ (k₁ + m)) x) ≤
      c * (s₂ - s₁) + C * (1 + V) * (|s₂| / Ng) + C * ((V ^ (3 / 2 : ℝ) / 2 + 3) / Ng) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, energy_time_sum g k₁ J, hJ, hgtn, hgt1]
    have h1 := energy_time_sq_sum g hNg1 hmesh k₁ J hJ.le
    rw [hlast] at h1
    have h1' : s₂ / Ng ≤ |s₂| / Ng := div_le_div_of_nonneg_right (le_abs_self _) hNg0.le
    have h2 := energy_taylor_sum g (d := Fintype.card (Site L)) hn Fintype.card_pos hγ hγ1
      hNg1 hmesh hx1 hxN (by rw [← hV, hVL]; exact hLN)
      (by positivity : (0 : ℝ) ≤ max (60 + 2) (AF + 4)) hcap k₁ J hJ.le
    have hCV : 0 ≤ C * (1 + V) := by positivity
    have e1 := mul_le_mul_of_nonneg_left (h1.trans h1') hCV
    have e2 := mul_le_mul_of_nonneg_left h2 hC0
    linarith
  -- the error budget
  have hK : Ktot / Ng ≤ ε / 2 := by
    rw [div_le_iff₀ hNg0]
    have h := hN0
    have : 2 * Ktot / ε ≤ Ng := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have hexpb : Ef * (2 * V * Real.exp (-(R / 2) ^ 2 / (2 * γ))) ≤ ε / 2 := by
    set u := (R / 2) ^ 2 / (2 * γ) with hudef
    have hu : u = 4 * V * (Ef + 1) / ε / γ := by
      rw [hudef, div_pow, hR2]
      field_simp
      ring
    have hu' : 4 * V * (Ef + 1) / ε ≤ u := by
      rw [hu]
      exact le_div_self (by positivity) hγ hγ1
    have h1 := energy_mul_exp_neg_le u
    have he : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    have h2 : (Ef + 1) * (2 * V) ≤ ε / 2 * u := by
      have : (Ef + 1) * (2 * V) = ε / 2 * (4 * V * (Ef + 1) / ε) := by
        field_simp
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hu' (by positivity)
    have hneg : -(R / 2) ^ 2 / (2 * γ) = -u := by rw [hudef, neg_div]
    rw [hneg]
    calc Ef * (2 * V * Real.exp (-u)) ≤ (Ef + 1) * (2 * V * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Ef + 1) * (2 * V) * Real.exp (-u) := by ring
      _ ≤ ε / 2 * u * Real.exp (-u) := mul_le_mul_of_nonneg_right h2 he
      _ = ε / 2 * (u * Real.exp (-u)) := by ring
      _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 2 := mul_one _
  have hBEf : μ.real B * Ef ≤ Ef / Ng + Ef * (2 * V * Real.exp (-(R / 2) ^ 2 / (2 * γ))) := by
    have h1 : 1 / Ng ^ 2 ≤ 1 / Ng := by
      rw [div_le_div_iff₀ (by positivity) hNg0]
      nlinarith
    have := mul_le_mul_of_nonneg_right (hBr.trans (add_le_add_left h1 _)) hEf0
    rw [div_eq_mul_one_div Ef Ng]
    linarith
  have hKexp : Ktot / Ng = Ef / Ng + C * (1 + V) * (|s₂| / Ng) +
      C * ((V ^ (3 / 2 : ℝ) / 2 + 3) / Ng) := by
    rw [hKtot]
    ring
  calc _ ≤ _ := hLeft
    _ ≤ ∫ ω in A, (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
          (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) f + Cv * (L : ℝ) ^ 2 * ctJ k
            (ctNode Y E δ γ g k₀ k₁ Φ ω k₁) (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
              (ctNode Y E δ γ g k₀ k₁ Φ ω k₁))) ∂μ +
        Cv * (1 + Cm) * (L : ℝ) ^ 2 * (s₂ - s₁) + ε := by
      have := hTel
      linarith

/-- (40.16) of the bulk paper on the grid: on the good event `½E₂` at the last node is at most
`½E₂ + A V J` at the start node plus `C V` times the elapsed time, up to `ε`; `ℓ ≤ L` at the last
node. -/
theorem edge_energy (q : ℝ) (k o : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k ∧ 4 * ((1 - q)⁻¹) ^ 2 + 4 < (k : ℝ) / 2) (ho : k + 20 ≤ o)
    (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst Ac K₀ : ℝ, 0 < Cst ∧ 0 < Ac ∧
    ∀ (L : ℕ) [NeZero L] (Y E δ γ env Bd s₀ s₁ s₂ AF : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 →
      K₀ ≤ 1 / γ → 0 ≤ AF → (1 / γ) ^ 2 * Real.exp s₂ ≤ (L : ℝ) ^ 2 →
    ∀ (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)), Measurable Φ →
      (∀ w x, |(Φ w).1 x| ≤ 1 ∧ 0 ≤ (Φ w).2 x ∧ (Φ w).2 x ≤ 1) →
    ∀ (Pseed : Measure (Site L → ℝ)) [IsProbabilityMeasure Pseed],
    ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ,
    ∀ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (Gr : ℕ → CellGrid L) (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      GridSizes L γ g Ng x N₀ AF 60 → k₀ < k₁ → g.time k₀ = s₀ → g.time k₁ = s₁ →
      g.time (Fin.last n) = s₂ → P k₀ = Pseed →
      P k₁ = Measure.pi (fun _ : Site L => unifLaw (1 / 2)) →
      (∀ k, (Gr k).Comparable κm κp (ellAt (1 / γ) (gridTime g k))) →
      MeasurableSet[gridPast k₁] A → (∀ ω ∈ A, ∀ z, |ω.1 k₀ z| ≤ Bd) →
      ∫ ω in edgeGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr,
          ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω n)) f
          ∂(gridMeasure P) ≤
        ∫ ω in A,
          (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) f +
            Ac * (L : ℝ) ^ 2 * ctJ k (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)
              (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)))
          ∂(gridMeasure P) +
        Cst * (L : ℝ) ^ 2 * (s₂ - s₁) + ε := by
  obtain ⟨Cv, hCv, Hv⟩ := edge_variation q k o C₀ Cn κm κp hq ⟨hk.1, hk.2.1⟩ ho hC hκ
  obtain ⟨Cm, K₀, hCm, Hm⟩ := edge_moment q k o C₀ Cn κm κp hq hk ho hC hκ
  exact ⟨Cv * (1 + Cm), Cv, K₀, by positivity, hCv,
    edge_core q k o C₀ Cn κm κp Cv Cm K₀ hCv hCm Hv Hm⟩

end AndersonEdge.Current
