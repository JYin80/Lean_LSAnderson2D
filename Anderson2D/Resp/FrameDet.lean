module

public import Anderson2D.Resp.FrameRate
public import Anderson2D.Resp.FrameStep
public import Anderson2D.Resp.DiscardStep

/-!
# One prescribed frame

(30.6) [low:E:6] and (30.7) [low:E:7] for a frame prescribed at the restart.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Unif

noncomputable section

namespace Anderson2D.Resp

/-! ### Nodes and regularizers of the run -/

section Nodes

/-- One grid step: `0 ≤ Δ_k ≤ δ_g` and `0 ≤ v_k ≤ β_kΔ_k`. -/
private theorem frameDet_step {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ g.mesh ∧
      0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) := by
  have hmesh0 : 0 ≤ g.mesh := Real.iSup_nonneg fun j =>
    sub_nonneg.2 (g.strictMono.monotone (Fin.castSucc_le_succ j))
  by_cases hk : k < n
  · obtain ⟨h1, h2⟩ := i9_step g hk
    have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) := by
      simp only [gridTime, Nat.min_eq_left hk.le]
      rfl
    have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) := by
      simp only [gridTime, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      rfl
    have hsv : g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
      rw [e1, e2]
      simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
    obtain ⟨D, hD⟩ : ∃ D, D = gridTime g (k + 1) - gridTime g k := ⟨_, rfl⟩
    have hv : g.stepVarN γ k = remVar γ (gridTime g k) * (1 - Real.exp (-D)) := by
      have hexp : Real.exp (-gridTime g (k + 1)) =
          Real.exp (-gridTime g k) * Real.exp (-D) := by
        rw [← Real.exp_add, hD]
        ring_nf
      rw [hsv]
      unfold remVar
      rw [hexp]
      ring
    have hD0 : 0 ≤ D := by linarith
    have hβ : 0 ≤ remVar γ (gridTime g k) := (mul_pos hγ (Real.exp_pos _)).le
    have h3 : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 := Real.add_one_le_exp (-D)
    refine ⟨by linarith, h2, ?_, ?_⟩
    · rw [hv]
      exact mul_nonneg hβ (by linarith)
    · rw [hv, ← hD]
      exact mul_le_mul_of_nonneg_left (by linarith) hβ
  · have hk' : n ≤ k := not_lt.1 hk
    have e : gridTime g (k + 1) = gridTime g k := by
      simp only [gridTime, Nat.min_eq_right hk', Nat.min_eq_right (hk'.trans (Nat.le_succ k))]
    have hsv : g.stepVarN γ k = 0 := by simp [GridNodes.stepVarN, hk]
    rw [e, hsv, sub_self]
    exact ⟨le_rfl, hmesh0, le_rfl, by simp⟩

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem frameDet_t_mono (r : Run l n Ωs) {i j : ℕ} (h : i ≤ j) : r.t i ≤ r.t j :=
  chain_time_mono r.g (by omega)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The first node at or after the time `c`, between two nodes. -/
private theorem frameDet_node (r : Run l n Ωs) (hγ : 0 < r.γ) {j' jT : ℕ} {c : ℝ}
    (h1 : r.t j' < c) (h2 : c ≤ r.t jT) (hm : r.g.mesh ≤ 1) :
    ∃ j, j' < j ∧ j ≤ jT ∧ c ≤ r.t j ∧ r.t j ≤ c + 1 ∧ ∀ i, c ≤ r.t i → j ≤ i := by
  classical
  have hex : ∃ j, c ≤ r.t j := ⟨jT, h2⟩
  have hs := Nat.find_spec hex
  have hj : j' < Nat.find hex := by
    by_contra h
    have := frameDet_t_mono r (not_lt.1 h)
    linarith
  refine ⟨Nat.find hex, hj, Nat.find_min' hex h2, hs, ?_, fun i hi => Nat.find_min' hex hi⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have h3 : ¬ c ≤ r.t k := Nat.find_min hex (by omega)
  have h4 := (frameDet_step r.g hγ (r.k₀ + k)).2.1
  rw [hk]
  change r.t (k + 1) - r.t k ≤ _ at h4
  linarith [not_le.1 h3]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The regularizer along the run: `κ(t) = 𝔪⁻¹e^{C_κ(1+s)−λ(t−s)}`. -/
private theorem frameDet_reg (r : Run l n Ωs) (hγ : 0 < r.γ) (j' j : ℕ) (Cκ lam : ℝ)
    (ω : GridSpace (Site l) n Ωs) :
    regOf (frameK0 r j' Cκ lam) lam (r.dat ω j) =
      r.γ * Real.exp (Cκ * (1 + r.t j') - lam * (r.t j - r.t j')) := by
  have e : (r.dat ω j).m * (r.dat ω j).β = Real.exp (-r.t j) := by
    change 1 / r.γ * (r.γ * Real.exp (-r.t j)) = _
    field_simp
  rw [regOf, e, frameK0, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

omit [NeZero l] in
private theorem frameDet_kappaReg (Cκ s lam t γ : ℝ) :
    kappaRegL Cκ s lam t * γ = γ * Real.exp (Cκ * (1 + s) - lam * (t - s)) := by
  rw [kappaRegL, ← Real.exp_add, mul_comm, ← sub_eq_add_neg]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- `γ ≤ κ₀ ≤ e^{(2C_κ+1)p}`. -/
private theorem frameDet_K0 (r : Run l n Ωs) (hγ : 0 < r.γ) (hγ1 : r.γ ≤ 1)
    (hT : gridTime r.g n ≤ pVol l) (j' : ℕ) {Cκ lam : ℝ} (hC : 0 ≤ Cκ) (hl : 0 < lam)
    (hl1 : lam ≤ 1 / 100) :
    0 < frameK0 r j' Cκ lam ∧ r.γ ≤ frameK0 r j' Cκ lam ∧
      frameK0 r j' Cκ lam ≤ Real.exp ((2 * Cκ + 1) * pVol l) := by
  have hs0 : 0 ≤ r.t j' := chain_time_nonneg _ _
  have hsp : r.t j' ≤ pVol l := (i9_time_le_end _ _).trans hT
  have hp1 : 1 ≤ pVol l := by
    unfold pVol
    have : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
    linarith [Real.log_nonneg this]
  unfold frameK0
  refine ⟨mul_pos hγ (Real.exp_pos _), le_mul_of_one_le_right hγ.le (Real.one_le_exp ?_), ?_⟩
  · positivity
  · refine (mul_le_of_le_one_left (Real.exp_pos _).le hγ1).trans (Real.exp_le_exp.2 ?_)
    have h1 : Cκ * (1 + r.t j') ≤ Cκ * (2 * pVol l) := mul_le_mul_of_nonneg_left (by linarith) hC
    have h2 : lam * r.t j' ≤ 1 * pVol l := mul_le_mul (by linarith) hsp hs0 zero_le_one
    linarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The facts at a node where the run is alive and inside the guard. -/
private theorem frameDet_guard (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
      RespGuard (r.dat ω j) r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 40 := ⟨h.1, h.2.1⟩

/-- The volume: `1 ≤ p ≤ c𝔪` with `c ≤ 1/4` gives `V ≥ 4`. -/
private theorem frameDet_vol {γ c : ℝ} (hγ : 0 < γ) (hγV : 1 / γ ≤ (l : ℝ) ^ 2)
    (hv : pVol l ≤ c / γ) (hc : c ≤ 1 / 4) :
    4 ≤ (l : ℝ) ^ 2 ∧ 1 ≤ pVol l ∧ γ * pVol l ≤ c ∧ γ ≤ c := by
  have hp1 : 1 ≤ pVol l := by
    unfold pVol
    have : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
    linarith [Real.log_nonneg this]
  have h1 : γ * pVol l ≤ c := by
    rw [le_div_iff₀ hγ] at hv
    linarith
  have h2 : γ ≤ c := (le_mul_of_one_le_right hγ.le hp1).trans h1
  refine ⟨le_trans ?_ hγV, hp1, h1, h2⟩
  rw [le_div_iff₀ hγ]
  linarith

/-- `V^{−(D+1)} ≤ V^{−D}/4` for `V ≥ 4`. -/
private theorem frameDet_rpow {V D : ℝ} (hV : 4 ≤ V) : V ^ (-(D + 1)) ≤ V ^ (-D) / 4 := by
  have hV0 : 0 < V := by linarith
  rw [show -(D + 1) = -D - 1 by ring, Real.rpow_sub_one hV0.ne']
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hV0.le _) (by norm_num) hV

/-- `RunHyps` at the squared size `N_g²` and a smaller cap exponent. -/
private theorem frameDet_square {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF A' D : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) (hN1 : 1 ≤ Ng) (hN' : N0' ≤ Ng) (h1 : 2 * A' + 18 ≤ AF)
    (h2 : 2 * D + 2 ≤ AF) : RunHyps r gp aH (Ng ^ 2) N0' A' D := by
  obtain ⟨hgp, hB, hz, hBM, ⟨g1, g2, g3, -, g5, g6, g7, g8, g9⟩, hE, hT⟩ := hR
  have hN0 : 0 < Ng := by linarith
  have hNN : Ng ≤ Ng ^ 2 := by nlinarith
  refine ⟨hgp, hB, hz, hBM, ⟨g1, g2, g3, hN'.trans hNN, g5.trans hNN, ?_, g7, le_trans ?_ g8,
    g9.trans hNN⟩, hE, hT⟩
  · refine le_trans g6 ?_
    rw [← Real.rpow_natCast Ng 2, ← Real.rpow_mul hN0.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    push_cast
    linarith
  · unfold truncCap
    refine Real.sqrt_le_sqrt ?_
    have hl : 0 ≤ Real.log Ng := Real.log_nonneg hN1
    rw [Real.log_pow]
    push_cast
    have h3 : 2 * (max (D + 2) (A' + 4) + 2) ≤ max (D + 2) (AF + 4) + 2 := by
      have h4 : max (D + 2) (A' + 4) ≤ AF / 2 + 1 := max_le (by linarith) (by linarith)
      have h5 := le_max_right (D + 2) (AF + 4)
      linarith
    have h6 := mul_le_mul_of_nonneg_right h3 hl
    linarith

/-- Raising the failure exponent by one changes nothing once `A_F ≥ D`. -/
private theorem frameDet_exponent {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) (hAF : D ≤ AF) :
    RunHyps r gp aH Ng N0' AF (D + 1) := by
  obtain ⟨hgp, hB, hz, hBM, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, hE, hT⟩ := hR
  refine ⟨hgp, hB, hz, hBM, ⟨g1, g2, g3, hN.trans g4, g5, g6, g7, ?_, g9⟩, hE, hT⟩
  rw [max_eq_right (by linarith : D + 1 + 2 ≤ AF + 4)]
  rwa [max_eq_right (by linarith : D + 2 ≤ AF + 4)] at g8

/-- A frame that is orthonormal on an event of the past extends to one orthonormal everywhere. -/
private theorem frameDet_extend {m k : ℕ} {A : Set (GridSpace (Site l) n Ωs)}
    (hA : MeasurableSet[gridPast k] A) (hAn : A.Nonempty)
    (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin m) ℝ) (hU : Measurable[gridPast k] U)
    (hUo : ∀ ω ∈ A, (U ω)ᵀ * U ω = 1) :
    ∃ U' : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin m) ℝ, Measurable[gridPast k] U' ∧
      (∀ ω, (U' ω)ᵀ * U' ω = 1) ∧ ∀ ω ∈ A, U' ω = U ω := by
  classical
  obtain ⟨ω₀, hω₀⟩ := hAn
  refine ⟨fun ω => if ω ∈ A then U ω else U ω₀, ?_, fun ω => ?_, fun ω hω => ?_⟩
  · exact Measurable.ite hA hU measurable_const
  · dsimp only
    split_ifs with h
    · exact hUo ω h
    · exact hUo ω₀ hω₀
  · simp only [ite_eq_left hω]

end Nodes

/-! ### The source bounds of the span of the frame -/

section Sources

variable {l : ℕ} [NeZero l]

/-- The source bounds pass to a larger regularizer and a smaller order. -/
private theorem frameDet_srcMono {d : RespData l} {V : Set (Site l → ℂ)} {reg reg' : ℝ}
    {m₀ m₁ : ℕ} {S : ℕ → ℝ} (h : SourceBoundOn d V reg m₀ S) (hr : reg ≤ reg') (hm : m₁ ≤ m₀)
    (hS : ∀ j, 0 ≤ S j) : SourceBoundOn d V reg' m₁ S := by
  have hb : ∀ ξ, bNorm d reg ξ ≤ bNorm d reg' ξ := fun ξ => by
    refine Real.sqrt_le_sqrt ?_
    unfold bNormSq
    have h0 : 0 ≤ l2sq ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_right hr h0
    linarith
  have hb0 : ∀ ρ ξ, 0 ≤ bNorm d ρ ξ := fun ρ ξ => Real.sqrt_nonneg _
  intro i ξ hξ
  obtain ⟨h1, h2⟩ := h i ξ hξ
  refine ⟨fun j hj B hB => (h1 j (hj.trans hm) B hB).trans
    (mul_le_mul_of_nonneg_left (hb ξ) (hS j)), fun j hj1 hj ζ hζ => ?_⟩
  exact (h2 j hj1 (hj.trans hm) ζ hζ).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hb ξ) (hS j))
    (hb ζ) (hb0 _ _) (mul_nonneg (hS j) (hb0 _ _)))

private theorem frameDet_rank {m : ℕ} (U : Matrix (Site l) (Fin m) ℝ) :
    (frameP U).rank ≤ m := by
  have e : frameP U = U.map (fun t => (t : ℂ)) * Uᵀ.map (fun t => (t : ℂ)) := by
    ext a b
    simp [frameP, Matrix.mul_apply]
  rw [e]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
  exact Fintype.card_fin m

/-- The source bounds of §18.2 for the span of a prescribed frame, orders `0` and `1`, at the
failure exponent `D + 1`. -/
private theorem frameDet_sources (p : RespPar) (D : ℝ) (hp : p.OK) (hD : 0 < D) :
    ∃ (S0 Cκ a0 cvol : ℝ) (Sf : ℕ → ℝ), 1 ≤ S0 ∧ 0 ≤ Cκ ∧ 0 < a0 ∧ 0 < cvol ∧ (∀ j, 0 ≤ Sf j) ∧
    Sf 0 ≤ S0 ∧ Sf 1 ≤ S0 ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' m : ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (lam : ℝ)
      (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin m) ℝ) (x : Site l),
      RunInput p D cvol Ng N0 AF r τ j' Gs A → 0 < lam → lam ≤ 1 / 100 →
      (m : ℝ) + 1 ≤ a0 / r.γ → Measurable[gridPast (r.k₀ + j')] U →
      CondFail l (gridMeasure P) A {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧
        ¬ SourceBoundOn (r.dat ω j) (srcSpace (frameP (U ω)) x)
          (r.γ * Real.exp (Cκ * (1 + r.t j') - lam * (r.t j - r.t j'))) 1 Sf} (D + 1) := by
  obtain ⟨⟨hq0, hq, hJ, hAc⟩, hCX, hκm, hκp, hsc, hδ1, hk⟩ := hp
  have hδ0 : 0 < p.δ := hsc.2.2.1
  obtain ⟨Slo, hSlo, H⟩ := restart_sources' p.gp ⟨hq0, by linarith, hJ, hAc⟩ p.aH (D + 1) p.CX
    (by linarith) hCX p.K0 p.K60 p.K120
  obtain ⟨Cκ, hCκ, H⟩ := H 32 p.sc.k le_rfl (by omega)
  obtain ⟨S, -, hS1, -, H⟩ := H p.δ p.Ck hδ0 hδ1
  obtain ⟨a0, cvol, ha0, hcvol, AF0, H⟩ := H p.κm p.κp hκm hκp p.sc p.Amin hsc rfl
  refine ⟨max (S 0) (S 1), Cκ, a0, cvol, S, (hS1 0).trans (le_max_left _ _), hCκ, ha0, hcvol,
    fun j => zero_le_one.trans (hS1 j), le_max_left _ _, le_max_right _ _, max AF0 D,
    fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF ((le_max_left _ _).trans hAF)
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' m Gs A lam U x hRI hlam hlam1 hm hU
  obtain ⟨hR, hvol, hτ, hal, hs, hA, hent, hstop⟩ := hRI
  have hΔ : Measurable[gridPast (r.k₀ + j')] fun ω => frameP (U ω) := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j')
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    simp only [frameP, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ =>
      hU.eval_matrix.mul hU.eval_matrix)
  have h := H l n Ωs P r Ng τ j' (Real.log (1 / r.γ)) lam Gs (fun ω => frameP (U ω)) x A
    (frameDet_exponent hR le_rfl ((le_max_right _ _).trans hAF)) hvol hτ hal hlam hlam1 hs le_rfl
    hΔ (fun ω => le_trans (by
      have : ((frameP (U ω)).rank : ℝ) ≤ m := by exact_mod_cast frameDet_rank (U ω)
      linarith) hm) hA hent hstop
  refine le_trans (measure_mono ?_) h
  rintro ω ⟨hωA, j, hj1, hj2, hn⟩
  refine ⟨hωA, j, hj1, hj2, fun hc => hn ?_⟩
  rw [frameDet_kappaReg] at hc
  exact frameDet_srcMono hc le_rfl (by norm_num) fun j => zero_le_one.trans (hS1 j)

end Sources

/-! ### Adapted values and gradients along the run -/

section Adapted

private theorem frameDet_det_meas {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (M : Ω → Matrix n n ℝ) (hM : ∀ i j, Measurable fun ω => M ω i j) :
    Measurable fun ω => (M ω).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

/-- The two functionals are Borel along a measurable family of states and frames. -/
private theorem frameDet_meas_data {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l] {m : ℕ}
    (d : α → RespData l) (U : α → Matrix (Site l) (Fin m) ℝ) (κ₀ lam : ℝ)
    (hm : Measurable fun q => (d q).m) (hβ : Measurable fun q => (d q).β)
    (hGe : ∀ a b, Measurable fun q => (d q).G a b) (hν : ∀ a, Measurable fun q => (d q).ν a)
    (hUe : ∀ a i, Measurable fun q => U q a i) :
    (Measurable fun q => frameLog κ₀ lam (U q) (d q)) ∧
      Measurable fun q => frameFn κ₀ lam (U q) (d q) := by
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a => Complex.measurable_im.comp (hν a)
  have hreg : Measurable fun q => regOf κ₀ lam (d q) :=
    ((hm.mul hβ).pow_const lam).const_mul κ₀
  have hM : ∀ i j, Measurable fun q => frameB κ₀ lam (U q) (d q) i j := by
    intro i j
    have e : (fun q => frameB κ₀ lam (U q) (d q) i j) = fun q =>
        (∑ b, ∑ a, U q a i * ((d q).G a b).im * U q b j) +
          regOf κ₀ lam (d q) * (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      funext q
      simp only [frameB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    rw [e]
    refine Measurable.add (Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun a _ =>
      ?_) (hreg.mul_const _)
    exact ((hUe a i).mul (Complex.measurable_im.comp (hGe a b))).mul (hUe b j)
  have hdet := frameDet_det_meas (fun q => frameB κ₀ lam (U q) (d q)) hM
  refine ⟨Real.measurable_log.comp hdet, ?_⟩
  have hinv : ∀ i j, Measurable fun q => (frameB κ₀ lam (U q) (d q))⁻¹ i j := by
    intro i j
    simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
      smul_eq_mul]
    refine hdet.inv.mul (frameDet_det_meas _ fun a b => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact measurable_const
    · exact hM a b
  have hX : ∀ x i, Measurable fun q => frameX (U q) (d q) x i := by
    intro x i
    have e : (fun q => frameX (U q) (d q) x i) = fun q =>
        ((Real.sqrt ((d q).β * (d q).y x) : ℝ) : ℂ) * ∑ b, (d q).G x b * (U q b i : ℂ) := by
      funext q
      rw [frameX, Matrix.mul_assoc, Rmat, Matrix.diagonal_mul, Matrix.mul_apply]
      rfl
    rw [e]
    exact (Complex.measurable_ofReal.comp ((hβ.mul (hy x)).sqrt)).mul
      (Finset.measurable_sum _ fun b _ => (hGe x b).mul (Complex.measurable_ofReal.comp (hUe b i)))
  have hu : ∀ x, Measurable fun q => frameu κ₀ lam (U q) (d q) x := by
    intro x
    simp_rw [frameu, Matrix.mul_apply, Matrix.transpose_apply, frameBi, Matrix.map_apply]
    exact Finset.measurable_sum _ fun j _ => (Finset.measurable_sum _ fun i _ =>
      (hX x i).mul (Complex.measurable_ofReal.comp (hinv i j))).mul (hX x j)
  have hmass : ∀ x, Measurable fun q => (d q).mass x := fun x =>
    (hβ.div hm).mul ((hy x).pow_const 2)
  have hF : Measurable fun q => frameF κ₀ lam (U q) (d q) :=
    Finset.measurable_sum _ fun x _ => ((hu x).norm.pow_const 2).div (hmass x)
  exact hF.div_const _

/-- The two functionals are Borel in the base matrix, the frame and the potential. -/
private theorem frameDet_meas {l : ℕ} [NeZero l] (m : ℕ) (E γ : ℝ) (hγ : 0 < γ) (κ₀ lam t : ℝ) :
    (Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) =>
      frameLog κ₀ lam q.1.2 (stateData' q.1.1.val E γ (q.2, t))) ∧
    Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) =>
      frameFn κ₀ lam q.1.2 (stateData' q.1.1.val E γ (q.2, t)) := by
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hq : Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) => (q.1.1, (q.2, t)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
  have h1 := hG.comp hq
  have h2 := hν.comp hq
  exact frameDet_meas_data
    (fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × Matrix (Site l) (Fin m) ℝ) ×
      (Site l → ℝ) => stateData' q.1.1.val E γ (q.2, t))
    (fun q => q.1.2) κ₀ lam (measurable_const (a := 1 / γ)) (measurable_const (a := remVar γ t))
    (fun _ _ => h1.eval_matrix)
    (fun _ => h2.eval) fun _ _ => (measurable_snd.comp measurable_fst).eval_matrix

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A functional `F(θ, s, Z)` of the state with a parameter `θ` measurable at the restart: its
gradient along the run, cut off where the bracket exceeds `c`, is adapted and has bracket at most
`c` per unit time. -/
private theorem frameDet_coef {gp : GuardPar} {aH D Ng N0 AF : ℝ} (r : Run l n Ωs)
    (hR : RunHyps r gp aH Ng N0 AF D) (j' : ℕ) {Θ : Type} [MeasurableSpace Θ]
    (θ : GridSpace (Site l) n Ωs → Θ) (F : Θ → ℝ → (Site l → ℝ) → ℝ)
    (Φ : GridSpace (Site l) n Ωs → RespData l → ℝ) (hθ : Measurable[gridPast (r.k₀ + j')] θ)
    (hF : ∀ t, Measurable fun q : Θ × (Site l → ℝ) => F q.1 t q.2)
    (hΦ : ∀ ω s Z, fOf (r.H0 ω) r.E r.γ (Φ ω) s Z = F (θ ω) s Z)
    (hd : ∀ ω i, (r.st ω i).2 ∈ r.guard ω (r.k₀ + i) →
      DifferentiableAt ℝ (fOf (r.H0 ω) r.E r.γ (Φ ω) (r.t i)) (r.st ω i).2) {c : ℝ}
    (hc : 0 ≤ c) :
    ∃ b : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ,
      (∀ i, j' ≤ i → ∀ y, Measurable[gridPast (r.k₀ + i)] fun ω => b i ω y) ∧
      (∀ i ω, r.g.stepVarN r.γ (r.k₀ + i) * ∑ y, b i ω y ^ 2 ≤ c * (r.t (i + 1) - r.t i)) ∧
      ∀ i ω, (r.st ω i).1 = true → (r.st ω i).2 ∈ r.guard ω (r.k₀ + i) →
        bracketAt (r.H0 ω) r.E r.γ (Φ ω) (r.st ω i).2 (r.t i) ≤ c →
        ∀ y, b i ω y =
          fderiv ℝ (fOf (r.H0 ω) r.E r.γ (Φ ω) (r.t i)) (r.st ω i).2 (Pi.single y 1) := by
  classical
  have hγ : 0 < r.γ := hR.2.2.2.2.1.1
  have hfun : ∀ ω t, fOf (r.H0 ω) r.E r.γ (Φ ω) t = F (θ ω) t := fun ω t => funext (hΦ ω t)
  have had := fun i => run_adapted gp aH D l n Ωs r Ng N0 AF (fun _ => 0) i hR measurable_const
  set A : ℕ → Set (GridSpace (Site l) n Ωs) := fun i =>
    {ω | (r.st ω i).1 = true ∧ (r.st ω i).2 ∈ r.guard ω (r.k₀ + i)} with hA
  set g : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun i ω y =>
    (A i).indicator (fun ω => fderiv ℝ (F (θ ω) (r.t i)) (r.st ω i).2 (Pi.single y 1)) ω with hg
  have hgm : ∀ i, j' ≤ i → ∀ y, Measurable[gridPast (r.k₀ + i)] fun ω => g i ω y := by
    intro i hi y
    have hθi : Measurable[gridPast (r.k₀ + i)] θ := hθ.mono (gridPast_mono (by omega)) le_rfl
    obtain ⟨hZ, hAm, -, -⟩ := had i
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i)
    set h : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1) with hh
    set Q : ℕ → GridSpace (Site l) n Ωs → ℝ := fun N => (A i).indicator fun ω =>
      (h N)⁻¹ • (F (θ ω) (r.t i) ((r.st ω i).2 + h N • Pi.single y 1) -
        F (θ ω) (r.t i) (r.st ω i).2) with hQ
    have hQm : ∀ N, Measurable (Q N) := fun N => by
      refine Measurable.indicator ?_ hAm
      have h1 : Measurable fun ω => F (θ ω) (r.t i) ((r.st ω i).2 + h N • Pi.single y 1) :=
        (hF _).comp (hθi.prodMk (hZ.add_const _))
      have h2 : Measurable fun ω => F (θ ω) (r.t i) (r.st ω i).2 := (hF _).comp (hθi.prodMk hZ)
      exact (h1.sub h2).const_mul _
    refine measurable_of_tendsto_metrizable hQm (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ A i
    · have hdiff := hd ω i hω.2
      rw [hfun] at hdiff
      have hline : HasDerivAt (fun τ : ℝ => (r.st ω i).2 + τ • Pi.single y (1 : ℝ))
          (Pi.single y 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single y (1 : ℝ))).const_add
          (r.st ω i).2
      have hF0 : HasFDerivAt (F (θ ω) (r.t i)) (fderiv ℝ (F (θ ω) (r.t i)) (r.st ω i).2)
          ((r.st ω i).2 + (0 : ℝ) • Pi.single y (1 : ℝ)) := by
        rw [zero_smul, add_zero]
        exact hdiff.hasFDerivAt
      have h3 := (hF0.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero
      have h4 : Filter.Tendsto h Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Filter.Eventually.of_forall fun N => ?_⟩
        have : 0 < h N := by positivity
        exact this.ne'
      have h5 := h3.comp h4
      simp only [hQ, hg, Set.indicator_of_mem hω]
      simpa only [Function.comp_def, zero_add, zero_smul, add_zero] using h5
    · simp only [hQ, hg, Set.indicator_of_notMem hω]
      exact tendsto_const_nhds
  refine ⟨fun i ω y => if remVar r.γ (r.t i) * ∑ z, g i ω z ^ 2 ≤ c then g i ω y else 0,
    fun i hi y => ?_, fun i ω => ?_, fun i ω h1 h2 h3 y => ?_⟩
  · have hm := hgm i hi
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i)
    exact Measurable.ite (measurableSet_le (measurable_const.mul
      (Finset.measurable_sum _ fun z _ => (hm z).pow_const 2)) measurable_const) (hm y)
      measurable_const
  · obtain ⟨h1, -, h3, h4⟩ := frameDet_step r.g hγ (r.k₀ + i)
    change 0 ≤ r.t (i + 1) - r.t i at h1
    change _ ≤ remVar r.γ (r.t i) * (r.t (i + 1) - r.t i) at h4
    dsimp only
    split_ifs with h
    · refine (mul_le_mul_of_nonneg_right h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right h h1
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero]
      exact mul_nonneg hc h1
  · have hω : ω ∈ A i := ⟨h1, h2⟩
    have e : ∀ z, g i ω z =
        fderiv ℝ (fOf (r.H0 ω) r.E r.γ (Φ ω) (r.t i)) (r.st ω i).2 (Pi.single z 1) := fun z => by
      rw [hfun]
      simp only [hg, Set.indicator_of_mem hω]
    have h4 : remVar r.γ (r.t i) * ∑ z, g i ω z ^ 2 ≤ c := by
      rw [Finset.sum_congr rfl fun z _ => by rw [e z]]
      exact h3
    simp only [ite_eq_left h4]
    exact e y

/-- Both functionals of a prescribed frame: adapted values and adapted cut-off gradients. -/
private theorem frameDet_adapted {gp : GuardPar} {aH D Ng N0 AF : ℝ} (r : Run l n Ωs)
    (hR : RunHyps r gp aH Ng N0 AF D) (hq : 0 ≤ gp.q ∧ gp.q < 1) (j' : ℕ) {m : ℕ} {κ₀ lam Cr : ℝ}
    (hκ : r.γ ≤ κ₀) (hκC : κ₀ ≤ Real.exp (Cr * pVol l)) (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 100)
    (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin m) ℝ)
    (hU : Measurable[gridPast (r.k₀ + j')] U) (hUo : ∀ ω, (U ω)ᵀ * U ω = 1)
    (Φ : Matrix (Site l) (Fin m) ℝ → RespData l → ℝ)
    (hΦ : Φ = frameLog κ₀ lam ∨ Φ = frameFn κ₀ lam) :
    (∀ i, j' ≤ i → Measurable[gridPast (r.k₀ + i)] fun ω => Φ (U ω) (r.dat ω i)) ∧
    ∀ c : ℝ, 0 ≤ c → ∃ b : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ,
      (∀ i, j' ≤ i → ∀ y, Measurable[gridPast (r.k₀ + i)] fun ω => b i ω y) ∧
      (∀ i ω, r.g.stepVarN r.γ (r.k₀ + i) * ∑ y, b i ω y ^ 2 ≤ c * (r.t (i + 1) - r.t i)) ∧
      ∀ i ω, (r.st ω i).1 = true → (r.st ω i).2 ∈ r.guard ω (r.k₀ + i) →
        bracketAt (r.H0 ω) r.E r.γ (Φ (U ω)) (r.st ω i).2 (r.t i) ≤ c →
        ∀ y, b i ω y =
          fderiv ℝ (fOf (r.H0 ω) r.E r.γ (Φ (U ω)) (r.t i)) (r.st ω i).2 (Pi.single y 1) := by
  have hR' := hR
  obtain ⟨hgp, hB, hz, hBM, ⟨hγ, hγ1, hγV, -⟩, hE, hT⟩ := hR'
  set θ : GridSpace (Site l) n Ωs →
      {H : Matrix (Site l) (Site l) ℂ // RealSym H} × Matrix (Site l) (Fin m) ℝ :=
    fun ω => (⟨r.H0 ω, hB.2 ω⟩, U ω) with hθdef
  have hθ : Measurable[gridPast (r.k₀ + j')] θ :=
    ((hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk).prodMk hU
  have hF : ∀ t, Measurable fun q : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      Matrix (Site l) (Fin m) ℝ) × (Site l → ℝ) =>
      Φ q.1.2 (stateData' q.1.1.val r.E r.γ (q.2, t)) := fun t => by
    rcases hΦ with h | h <;> rw [h]
    · exact (frameDet_meas m r.E r.γ hγ κ₀ lam t).1
    · exact (frameDet_meas m r.E r.γ hγ κ₀ lam t).2
  refine ⟨fun i hi => ?_, fun c hc => ?_⟩
  · have hZ := (run_adapted gp aH D l n Ωs r Ng N0 AF (fun _ => 0) i hR measurable_const).1
    exact (hF (r.t i)).comp ((hθ.mono (gridPast_mono (by omega)) le_rfl).prodMk hZ)
  · refine frameDet_coef r hR j' θ (fun q s Z => Φ q.2 (stateData' q.1.val r.E r.γ (Z, s)))
      (fun ω => Φ (U ω)) hθ hF (fun _ _ _ => rfl) (fun ω i hg => ?_) hc
    obtain ⟨c₀, hc₀, a₀, a₂, C, H⟩ := frameStep_jointCap gp.q hq aH Cr
    have hcp := derivCaps_guard_capped r ω (r.k₀ + i) _ hg
    rw [hgp] at hcp
    have h := H l m (r.H0 ω) r.E r.γ (r.t i) κ₀ lam (r.st ω i).2 (U ω) (hBM ω) hE hγ hγ1 hγV
      (chain_time_nonneg _ _) ((i9_time_le_end _ _).trans hT) hcp hκ hκC hlam hlam1 (hUo ω)
    have hV : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le (one_div_pos.2 hγ) hγV
    have hρ : 0 ≤ c₀ * ((l : ℝ) ^ 2) ^ (-a₀) :=
      (mul_pos hc₀ (Real.rpow_pos_of_pos hV _)).le
    have h2 : ContDiffAt ℝ 3 (fun p => Φ (U ω) (stateData' (r.H0 ω) r.E r.γ p))
        ((r.st ω i).2, r.t i) := by
      rcases hΦ with h' | h' <;> rw [h']
      · exact (h.1 _ _ (by rw [sub_self, norm_zero]; exact hρ)
          (by rw [sub_self, abs_zero]; exact hρ)).1
      · exact (h.2 _ _ (by rw [sub_self, norm_zero]; exact hρ)
          (by rw [sub_self, abs_zero]; exact hρ)).1
    have h3 : ContDiffAt ℝ 3 (fun Z : Site l → ℝ => (Z, r.t i)) (r.st ω i).2 :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (ContDiffAt.comp (r.st ω i).2 h2 h3).differentiableAt (by norm_num)

end Adapted

/-! ### Fluctuations over a block of nodes -/

section Fluct

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- The centred remainders summed over a block of nodes exceed `1` with conditional probability at
most `2e^{−N_g/2}`. -/
private theorem frameDet_azuma (r : Run l n Ωs) {Ng : ℝ} {j' js K : ℕ} (hj : j' ≤ js)
    (hK : js + K ≤ n) (dd : ℕ → GridSpace (Site l) n Ωs → ℝ) (ddc : ℕ → ℝ)
    (hm : ∀ i, j' ≤ i → Measurable[gridPast (r.k₀ + i + 1)] (dd i))
    (h0 : ∀ i, j' ≤ i → (gridMeasure P)[dd i | gridPast (r.k₀ + i)] =ᵐ[gridMeasure P] 0)
    (hb : ∀ i ω, |dd i ω| ≤ ddc i) (hsum : ∑ i ∈ Finset.range n, ddc i ^ 2 ≤ Ng ^ (-7 : ℝ))
    (hN : 1 ≤ Ng) {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast (r.k₀ + js)] A) :
    (gridMeasure P).real (A ∩ {ω | 1 ≤ |∑ i ∈ Finset.range K, dd (js + i) ω|}) ≤
      2 * Real.exp (-Ng / 2) * (gridMeasure P).real A := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hN0 : 0 < Ng := by linarith
  set cc : ℕ → ℝ := fun i => ddc (js + i) with hcc
  have hcs : ∑ i ∈ Finset.range K, cc i ^ 2 ≤ Ng ^ (-7 : ℝ) := by
    refine le_trans ?_ hsum
    have e : ∑ i ∈ Finset.range K, cc i ^ 2 = ∑ j ∈ Finset.Ico js (js + K), ddc j ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by
      have := (Finset.mem_Ico.1 hj).2
      omega)) fun _ _ _ => sq_nonneg _
  by_cases hS : ∑ i ∈ Finset.range K, cc i ^ 2 = 0
  · have h : A ∩ {ω | 1 ≤ |∑ i ∈ Finset.range K, dd (js + i) ω|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω => ?_
      rintro ⟨-, hle⟩
      have h1 : ∀ i ∈ Finset.range K, dd (js + i) ω = 0 := fun i hi => by
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hS i hi
        have h4 : ddc (js + i) = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
        exact abs_nonpos_iff.1 ((hb (js + i) ω).trans h4.le)
      rw [Set.mem_ofPred_eq, Finset.sum_eq_zero h1, abs_zero] at hle
      exact absurd hle (by norm_num)
    rw [h, measureReal_empty]
    positivity
  have h := grid_condAzuma (Site l) n Ωs P (r.k₀ + js) K
    (fun j ω => ∑ i ∈ Finset.range j, dd (js + i) ω) cc A
    (fun j => by
      refine Finset.measurable_sum _ fun i hi => ?_
      have hij : i < j := Finset.mem_range.1 hi
      exact (hm (js + i) (by omega)).mono (gridPast_mono (by omega)) le_rfl)
    (fun ω => Finset.sum_range_zero _)
    (fun j ω => by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
      exact hb (js + j) ω)
    (fun j => by
      have e : (fun ω => (∑ i ∈ Finset.range (j + 1), dd (js + i) ω) -
          ∑ i ∈ Finset.range j, dd (js + i) ω) = dd (js + j) := by
        funext ω
        rw [Finset.sum_range_succ, add_sub_cancel_left]
      rw [e, add_assoc]
      exact h0 (js + j) (by omega))
    hA 1 one_pos
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (h.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg))
  · rintro ω ⟨hωA, hω⟩
    exact ⟨hωA, K, le_rfl, hω⟩
  · have hS0 : 0 < ∑ i ∈ Finset.range K, cc i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS)
    have h1 : Ng / 2 ≤ 1 ^ 2 / (2 * ∑ i ∈ Finset.range K, cc i ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : Ng * ∑ i ∈ Finset.range K, cc i ^ 2 ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left hcs hN0.le).trans ?_
        rw [mul_comm, ← Real.rpow_add_one hN0.ne']
        exact Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
      linarith
    rw [neg_div, neg_div]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h1)) (by norm_num)

/-- The linear noise over the nodes `js ≤ j < jT` exceeds `L` with conditional probability at most
`2e^{−L²/(2cT)}`, if the bracket is at most `c` per unit time and the span at most `T`. -/
private theorem frameDet_noise (r : Run l n Ωs) (hγ : 0 < r.γ) {j' js jT : ℕ} (hj : j' ≤ js)
    (hjT : js ≤ jT) (b : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ) {c T L : ℝ}
    (hbm : ∀ i, j' ≤ i → ∀ y, Measurable[gridPast (r.k₀ + i)] fun ω => b i ω y)
    (hbr : ∀ i ω, r.g.stepVarN r.γ (r.k₀ + i) * ∑ y, b i ω y ^ 2 ≤ c * (r.t (i + 1) - r.t i))
    (hc : 0 < c) (hT : 0 < T) (hspan : r.t jT - r.t js ≤ T) (hL : 0 ≤ L)
    {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast (r.k₀ + js)] A) :
    (gridMeasure P).real (A ∩ {ω | L ≤ |∑ i ∈ Finset.range (jT - js),
        boxInd r.x (drawAt ω (r.k₀ + (js + i))) *
          Real.sqrt (r.g.stepVarN r.γ (r.k₀ + (js + i))) *
          ∑ y, b (js + i) ω y * drawAt ω (r.k₀ + (js + i)) y|}) ≤
      2 * Real.exp (-L ^ 2 / (2 * (c * T))) * (gridMeasure P).real A := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hcT : 0 < c * T := mul_pos hc hT
  set u : ℕ → ℕ := fun i => if i = 0 then r.k₀ + js else r.k₀ + jT with hu
  have h0 : u 0 = r.k₀ + js := by simp [hu]
  have h1 : u (0 + 1) = r.k₀ + jT := by simp [hu]
  set b' : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun j ω y =>
    if r.k₀ + js ≤ j then b (j - r.k₀) ω y else 0 with hb'
  have hbk : ∀ i ω y, b' (r.k₀ + (js + i)) ω y = b (js + i) ω y := fun i ω y => by
    have h : r.k₀ + js ≤ r.k₀ + (js + i) := by omega
    simp only [hb', ite_eq_left h, Nat.add_sub_cancel_left]
  have hu_mono : Monotone u := by
    intro i i' h
    simp only [hu]
    split_ifs <;> omega
  have h := grid_condUnitMax (Site l) n Ωs P r.g r.γ r.x (Real.sqrt (c * T)) L 1 u b' A hγ
    (Real.sqrt_pos.2 hcT) hL hu_mono
    (fun j y => by
      by_cases hjk : r.k₀ + js ≤ j
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
        rw [add_assoc]
        simp only [hbk]
        exact hbm (js + i) (by omega) y
      · simp only [hb', ite_eq_right hjk]
        exact measurable_const)
    (fun i hi ω => by
      obtain rfl : i = 0 := by omega
      rw [h0, h1, Real.sq_sqrt hcT.le, Finset.sum_Ico_eq_sum_range,
        show r.k₀ + jT - (r.k₀ + js) = jT - js by omega]
      simp only [add_assoc, hbk]
      refine (Finset.sum_le_sum fun i _ => hbr (js + i) ω).trans ?_
      have e : ∑ i ∈ Finset.range (jT - js), (r.t (js + i + 1) - r.t (js + i)) =
          r.t jT - r.t js := by
        have := Finset.sum_range_sub (fun i => r.t (js + i)) (jT - js)
        rw [show js + (jT - js) = jT by omega] at this
        exact this
      rw [← Finset.mul_sum, e]
      exact mul_le_mul_of_nonneg_left hspan hc.le)
    (by rw [h0]; exact hA)
  rw [Real.sq_sqrt hcT.le, Nat.cast_one, mul_one] at h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  rintro ω ⟨hωA, hω⟩
  refine ⟨hωA, 0, one_pos, r.k₀ + jT, by omega, by rw [h1], ?_⟩
  rw [h0, Finset.sum_Ico_eq_sum_range, show r.k₀ + jT - (r.k₀ + js) = jT - js by omega]
  simp only [add_assoc, hbk]
  exact hω

/-- From real measures to the conditional failure form. -/
private theorem frameDet_toENN {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E A : Set Ω} {c : ℝ} (hc : 0 ≤ c)
    (h : μ.real E ≤ c * μ.real A) : μ E ≤ ENNReal.ofReal c * μ A := by
  rw [← ofReal_measureReal (measure_ne_top μ E), ← ofReal_measureReal (measure_ne_top μ A),
    ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

end Fluct

/-! ### Deterministic steps -/

section Det

/-- One step of `X = f/h` with a decreasing `h ≥ ε/2`, `h_i − h_{i+1} ≤ Δh_i/4`: the drift is at
most `(1/4)(1/4 − X)` if the source of the drift of `f` is at most `ε/32`. -/
private theorem frameDet_ratio {f f' h h' Δ g N dd er R ε : ℝ} (hε : 0 < ε) (hf : 0 ≤ f)
    (hh' : ε / 2 ≤ h') (hhh : h' ≤ h) (hcon : h - h' ≤ Δ * h / 4)
    (hinc : |f' - f - (Δ * g + N + dd)| ≤ er) (hg : g ≤ -f / 2 + R) (hR : R ≤ ε / 32) :
    f' / h' - f / h ≤ Δ * (g / h' + f / (4 * h')) + N / h' + dd / h' + er / h' ∧
      g / h' + f / (4 * h') ≤ 1 / 2 / 2 * (1 / 4 - f / h) := by
  have hh0 : 0 < h' := by linarith
  have hh1 : 0 < h := by linarith
  constructor
  · have h1 : f' ≤ f + Δ * g + N + dd + er := by linarith [(abs_le.1 hinc).2]
    have h2 : f' / h' ≤ (f + Δ * g + N + dd + er) / h' := div_le_div_of_nonneg_right h1 hh0.le
    have h3 : f / h' - f / h ≤ Δ * f / (4 * h') := by
      have e : f / h' - f / h = f * (h - h') / (h * h') := by field_simp
      have e' : Δ * f / (4 * h') = f * (Δ * h / 4) / (h * h') := by field_simp
      rw [e, e']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcon hf) (by positivity)
    have e : (f + Δ * g + N + dd + er) / h' =
        f / h' + Δ * (g / h') + N / h' + dd / h' + er / h' := by
      ring
    have e' : Δ * (g / h' + f / (4 * h')) = Δ * (g / h') + Δ * f / (4 * h') := by ring
    rw [e] at h2
    rw [e']
    linarith
  · have h1 : g / h' + f / (4 * h') ≤ (-f / 4 + R) / h' := by
      have e : g / h' + f / (4 * h') = (g + f / 4) / h' := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hh0.le
    have h2 : f / h ≤ f / h' := div_le_div_of_nonneg_left hf hh0 hhh
    have h3 : R / h' ≤ 1 / 16 := by
      rw [div_le_iff₀ hh0]
      linarith
    have e : (-f / 4 + R) / h' = -(f / h') / 4 + R / h' := by ring
    rw [e] at h1
    linarith

/-- The start of `log det B` for a frame of a patch: `log det B ≤ 3cn` if the entries of `G` and
the size of the patch are at most `e^c` and the regularizer at most `1`. -/
private theorem frameDet_start {l : ℕ} [NeZero l] {n : ℕ} {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) {κ₀ lam c : ℝ} (hκ : 0 < κ₀) (hn : 1 ≤ n)
    {U : Matrix (Site l) (Fin n) ℝ} {S : Finset (Site l)} (hU : IsFrame U S)
    (hcap : LogCapLe d c) (hS : (S.card : ℝ) ≤ Real.exp c) (hreg : regOf κ₀ lam d ≤ 1) :
    frameLog κ₀ lam U d ≤ 3 * c * n := by
  have hB := (frame_gram (lam := lam) hd hκ U).2.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : ∀ i, 0 < hB.1.eigenvalues i := hB.eigenvalues_pos
  have hlog : frameLog κ₀ lam U d = ∑ i, Real.log (hB.1.eigenvalues i) := by
    have hdet : (frameB κ₀ lam U d).det = ∏ i, hB.1.eigenvalues i := by
      simpa using hB.1.det_eq_prod_eigenvalues
    rw [frameLog, hdet]
    exact Real.log_prod fun i _ => (hμ i).ne'
  have htr : (frameB κ₀ lam U d).trace = ∑ i, hB.1.eigenvalues i := by
    simpa using hB.1.trace_eq_sum_eigenvalues
  have hG : ∀ a b, |(d.G a b).im| ≤ Real.exp c := fun a b =>
    (Complex.abs_im_le_norm _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans
      (hcap a a b))
  have h2 : 2 ≤ Real.exp c := (le_max_left _ _).trans (hcap 0 0 0)
  -- one column
  have hcol : ∀ i, (Uᵀ * d.G.map Complex.im * U) i i ≤ Real.exp c ^ 2 := by
    intro i
    have hu1 : ∑ x, U x i ^ 2 = 1 := by
      have h := congrFun (congrFun hU.1 i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      rw [← h]
      exact Finset.sum_congr rfl fun x _ => by rw [Matrix.transpose_apply, sq]
    have hs1 : (∑ x, |U x i|) ^ 2 ≤ S.card := by
      have e : ∑ x, |U x i| = ∑ x ∈ S, |U x i| :=
        (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by
          rw [hU.2 x hx i, abs_zero]).symm
      rw [e]
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_)
      rw [← hu1]
      refine (Finset.sum_le_sum fun x _ => (sq_abs _).le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
    have e : (Uᵀ * d.G.map Complex.im * U) i i = ∑ b, ∑ a, U a i * (d.G a b).im * U b i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    have h3 : (Uᵀ * d.G.map Complex.im * U) i i ≤ Real.exp c * (∑ x, |U x i|) ^ 2 := by
      rw [e, sq, Finset.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      calc |U a i| * |(d.G a b).im| * |U b i| ≤ |U a i| * Real.exp c * |U b i| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG a b) (abs_nonneg _))
              (abs_nonneg _)
        _ = Real.exp c * (|U a i| * |U b i|) := by ring
    refine h3.trans ?_
    rw [sq (Real.exp c)]
    exact mul_le_mul_of_nonneg_left (hs1.trans hS) (Real.exp_pos _).le
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (3 * c) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos _
  have hX3 : Real.exp c ^ 2 + 1 ≤ X := by
    have e : X = Real.exp c ^ 2 * Real.exp c := by
      rw [hX, ← pow_succ, ← Real.exp_natCast_mul]
      norm_num
    rw [e]
    nlinarith [sq_nonneg (Real.exp c)]
  have htrX : ∑ i, hB.1.eigenvalues i ≤ n * X := by
    rw [← htr, Matrix.trace]
    refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ X)).trans_eq ?_
    · rw [diag_apply, frameB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      linarith [hcol i]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hone : ∀ i, Real.log (hB.1.eigenvalues i) ≤ hB.1.eigenvalues i / X - 1 + 3 * c := by
    intro i
    have h4 := Real.log_le_sub_one_of_pos (div_pos (hμ i) hX0)
    rw [Real.log_div (hμ i).ne' hX0.ne', hX, Real.log_exp, ← hX] at h4
    linarith
  rw [hlog]
  refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have h5 : (∑ i, hB.1.eigenvalues i) / X ≤ n := by
    rw [div_le_iff₀ hX0]
    exact htrX
  linarith

end Det

/-! ### (30.6) [low:E:6] -/

/-- (30.6) [low:E:6] on the grid, for a frame prescribed at the restart: `F ≤ εn²` on the last
quarter, `n = ⌊a𝔪⌋`; `ε` before `λ`, `λ` before the ratios, `c_vol` last; no constant on `a`. -/
def FrameFSmallStmt (p : RespPar) (D : ℝ) : Prop :=
  ∃ Cκ : ℝ, 0 ≤ Cκ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ lam0 : ℝ, 0 < lam0 ∧ lam0 ≤ 1 / 100 ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam0 →
    ∃ η Ca amax cvol : ℝ, 0 < η ∧ 1 ≤ Ca ∧ 0 < amax ∧ amax ≤ 1 ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' jT : ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (a : ℝ)
      (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin ⌊a / r.γ⌋₊) ℝ),
      RunInput p D cvol Ng N0 AF r τ j' Gs A → ScaleOK r j' jT a η Ca amax →
      Measurable[gridPast (r.k₀ + j')] U → (∀ ω ∈ A, (U ω)ᵀ * U ω = 1) →
      CondFail l (gridMeasure P) A {ω | jT < τ ω ∧ ∃ j ≤ jT, 3 / 4 * r.t jT ≤ r.t j ∧
        ε * (⌊a / r.γ⌋₊ : ℝ) ^ 2 < frameF (frameK0 r j' Cκ lam) lam (U ω) (r.dat ω j)} D

/-- The scale: `T ≥ C_a` and `μ = γ⌊a/γ⌋ ∈ [a/2, a]`, `⌊a/γ⌋ ≥ C_a/2`, if `C_a ≥ 2`. -/
private theorem frameDet_scale {γ a Ca T : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hCa : 2 ≤ Ca)
    (h1 : Ca * Real.sqrt γ ≤ a) (ha1 : a ≤ 1) (h2 : Ca ≤ a ^ 2 * T) :
    0 < a ∧ Ca ≤ T ∧ (⌊a / γ⌋₊ : ℝ) * γ ≤ a ∧ a / 2 ≤ (⌊a / γ⌋₊ : ℝ) * γ ∧
      Ca / 2 ≤ (⌊a / γ⌋₊ : ℝ) ∧ 1 ≤ ⌊a / γ⌋₊ := by
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hs1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hγ1
  have hsq : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h1
  have hT : Ca ≤ T := by
    have h3 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
    have h4 : 0 ≤ T := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (not_le.1 h).le
      linarith
    exact h2.trans (mul_le_of_le_one_left h4 h3)
  have hγa : γ ≤ a / 2 := by
    have h3 : 2 * Real.sqrt γ ≤ a := (mul_le_mul_of_nonneg_right hCa hs.le).trans h1
    have h4 : γ ≤ Real.sqrt γ := by
      have := mul_le_mul_of_nonneg_left hs1 hs.le
      rwa [hsq, mul_one] at this
    linarith
  have h5 : (⌊a / γ⌋₊ : ℝ) * γ ≤ a := by
    have := Nat.floor_le (div_pos ha hγ).le
    rwa [le_div_iff₀ hγ] at this
  have h6 : a / 2 ≤ (⌊a / γ⌋₊ : ℝ) * γ := by
    have := (Nat.lt_floor_add_one (a / γ)).le
    rw [div_le_iff₀ hγ] at this
    linarith
  have h7 : Ca / 2 ≤ (⌊a / γ⌋₊ : ℝ) := by
    have h8 : Ca / 2 * γ ≤ a / 2 := by
      have : Ca * γ ≤ a := by
        calc Ca * γ = Ca * Real.sqrt γ * Real.sqrt γ := by rw [mul_assoc, hsq]
          _ ≤ a * 1 := mul_le_mul h1 hs1 hs.le ha.le
          _ = a := mul_one a
      linarith
    exact le_of_mul_le_mul_right (h8.trans h6) hγ
  refine ⟨ha, hT, h5, h6, h7, ?_⟩
  have : (1 : ℝ) ≤ (⌊a / γ⌋₊ : ℝ) := by linarith
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
-- one proof: the stopped ratio carries the whole run context
/-- (30.6) [low:E:6] for a prescribed frame. -/
theorem frame_F_small (hR : FrameRateStmt) (hS : FrameStepStmt) :
    ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → FrameFSmallStmt p D := by
  intro p D hp hD
  obtain ⟨S0, Cκ, a0, cv0, Sf, hS01, hCκ, ha0, hcv0, hSf, hSf0, -, AFs, hsrc⟩ :=
    frameDet_sources p D hp hD
  obtain ⟨⟨hq0, hq, hJ, hAc⟩, -⟩ := hp
  obtain ⟨C, m₁, hC1, hrate⟩ := hR p.gp.q p.gp.J p.gp.Ac p.gp.KV p.gp.K40 S0 hq0.le hq hJ hAc hS01
  have hC0 : 0 < C := by linarith
  refine ⟨Cκ, hCκ, fun ε hε hε1 => ?_⟩
  refine ⟨min (1 / 100) (ε / (192 * C)), by positivity, min_le_left _ _, fun lam hlam hlam0 => ?_⟩
  have hlam1 : lam ≤ 1 / 100 := hlam0.trans (min_le_left _ _)
  have hlamC : C * lam ^ 2 ≤ ε / 192 := by
    have h1 : lam ≤ ε / (192 * C) := hlam0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : lam ^ 2 ≤ lam := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hC0.le
    linarith
  obtain ⟨cvol, hcv⟩ : ∃ cvol, cvol = min (1 / 4) (min (a0 / 2) (min (1 / max m₁ 1)
    (min (ε ^ 2 / (4096 * C * (D + 6))) cv0))) := ⟨_, rfl⟩
  have hm1 : 0 < max m₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcvp : 0 < cvol := by rw [hcv]; positivity
  have hcv1 : cvol ≤ 1 / 4 := by rw [hcv]; exact min_le_left _ _
  have hcv2 : cvol ≤ a0 / 2 := by rw [hcv]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcv3 : cvol ≤ 1 / max m₁ 1 := by
    rw [hcv]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcv4 : cvol ≤ ε ^ 2 / (4096 * C * (D + 6)) := by
    rw [hcv]
    exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have hcv5 : cvol ≤ cv0 := by
    rw [hcv]
    exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  obtain ⟨A', hstep⟩ := hS p.gp p.aH D (2 * Cκ + 1) ⟨hq0, by linarith, hJ, hAc⟩ hD
  obtain ⟨N1, hstep⟩ := hstep A' le_rfl
  obtain ⟨N2, hratio⟩ := ratio_noCrossing
  refine ⟨1 / 8, 500 * C / ε + 10, min (ε / (192 * C)) (min (a0 / 2) 1), cvol, by norm_num,
    ?_, by positivity, (min_le_right _ _).trans (min_le_right _ _), hcvp,
    max AFs (max (2 * A' + 18) (max (2 * D + 2) 0)), fun AF hAF => ?_⟩
  · have : 0 ≤ 500 * C / ε := by positivity
    linarith
  have hAFs : AFs ≤ AF := (le_max_left _ _).trans hAF
  have hAF1 : 2 * A' + 18 ≤ AF := ((le_max_left _ _).trans (le_max_right _ _)).trans hAF
  have hAF2 : 2 * D + 2 ≤ AF :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hAF
  have hAF3 : 0 ≤ AF :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hAF
  obtain ⟨N3, hsrc⟩ := hsrc AF hAFs
  refine ⟨max N3 (max N2 (max N1 (max (64 * D ^ 2) (16 + 4 / ε ^ 2)))), ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' jT Gs A a U hRI hscale hU hUo
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  unfold CondFail
  -- the event is empty unless some history survives through `jT`
  by_cases hne : (A ∩ {ω | jT < τ ω ∧ ∃ j ≤ jT, 3 / 4 * r.t jT ≤ r.t j ∧
      ε * (⌊a / r.γ⌋₊ : ℝ) ^ 2 < frameF (frameK0 r j' Cκ lam) lam (U ω) (r.dat ω j)}) = ∅
  · rw [hne, measure_empty]
    exact zero_le
  obtain ⟨ω₀, hω₀, hτ₀, -⟩ := Set.ne_empty_iff_nonempty.1 hne
  obtain ⟨hRH, hvol, hτ, hAl, hs203, hA, hent, hstop⟩ := hRI
  have hRH' := hRH
  obtain ⟨hgpr, hB, hz, hBase, ⟨hγ0, hγ1, hγV, hN0, hVNg, hmesh, hx1, htrunc, hxNg⟩, hE, hgn⟩ :=
    hRH'
  obtain ⟨hjj, hsc1, hsc2, hsc3, hsc4⟩ := hscale
  -- sizes
  have hN3 : N3 ≤ Ng := (le_max_left _ _).trans hN0
  have hN2 : N2 ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN0
  have hN1' : N1 ≤ Ng :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN0
  have hND : 64 * D ^ 2 ≤ Ng := ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hN0
  have hNε : 16 + 4 / ε ^ 2 ≤ Ng := ((((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hN0
  have hε2 : 0 < 4 / ε ^ 2 := by positivity
  have hN16 : 16 ≤ Ng := by linarith
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  obtain ⟨hV4, hp1, hγp, hγc⟩ := frameDet_vol hγ0 hγV hvol hcv1
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hpV : pVol l = 1 + Real.log V := by rw [hV]; rfl
  rw [← hV] at hV4 hVNg ⊢
  have hV1 : 1 ≤ V := by linarith
  have ha1 : a ≤ 1 := hsc2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨T, hTd⟩ : ∃ T, T = r.t jT := ⟨_, rfl⟩
  have hCε : 0 < 500 * C / ε := by positivity
  obtain ⟨ha, hTC, hma, hma2, hmC, hm⟩ := frameDet_scale hγ0 hγ1
    (by linarith : (2 : ℝ) ≤ 500 * C / ε + 10) hsc1 ha1 hsc3
  obtain ⟨m, hmd⟩ : ∃ m, m = ⌊a / r.γ⌋₊ := ⟨_, rfl⟩
  revert U
  rw [← hmd] at hma hma2 hmC hm ⊢
  rw [← hTd] at hTC hsc4 ⊢
  rintro U hU hUo -
  have hT0 : 0 < T := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs0 : 0 ≤ r.t j' := chain_time_nonneg _ _
  have hmesh1 : r.g.mesh ≤ 1 :=
    hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  have hkT : r.k₀ + jT < n := by
    have := hτ.2 ω₀
    omega
  -- a frame orthonormal everywhere
  obtain ⟨U', hU'm, hU'o, hU'e⟩ := frameDet_extend hA ⟨ω₀, hω₀⟩ U hU hUo
  have hsub0 : A ∩ {ω | jT < τ ω ∧ ∃ j ≤ jT, 3 / 4 * T ≤ r.t j ∧
      ε * (m : ℝ) ^ 2 < frameF (frameK0 r j' Cκ lam) lam (U ω) (r.dat ω j)} ⊆
      A ∩ {ω | jT < τ ω ∧ ∃ j ≤ jT, 3 / 4 * T ≤ r.t j ∧
      ε * (m : ℝ) ^ 2 < frameF (frameK0 r j' Cκ lam) lam (U' ω) (r.dat ω j)} := by
    rintro ω ⟨hωA, hω⟩
    refine ⟨hωA, ?_⟩
    rw [Set.mem_ofPred_eq, hU'e ω hωA]
    exact hω
  refine (measure_mono hsub0).trans ?_
  -- the sources
  have hsrc' := hsrc l n Ωs P r Ng τ j' m Gs A lam U' 0
    ⟨⟨hgpr, hB, hz, hBase, ⟨hγ0, hγ1, hγV, hN3, hV ▸ hVNg, hmesh, hx1, htrunc, hxNg⟩, hE, hgn⟩,
      hvol.trans (div_le_div_of_nonneg_right hcv5 hγ0.le), hτ, hAl, hs203, hA, hent, hstop⟩
    hlam hlam1 (by
      have h1 : a ≤ a0 / 2 := hsc2.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ hγ0]
      linarith) hU'm
  unfold CondFail at hsrc'
  rw [← hV] at hsrc'
  obtain ⟨Bs, hBs⟩ : ∃ Bs : Set (GridSpace (Site l) n Ωs), Bs = {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧
    ¬ SourceBoundOn (r.dat ω j) (srcSpace (frameP (U' ω)) 0)
      (r.γ * Real.exp (Cκ * (1 + r.t j') - lam * (r.t j - r.t j'))) 1 Sf} := ⟨_, rfl⟩
  rw [← hBs] at hsrc'
  -- the rates at a good node
  obtain ⟨hκp, hκ1, hκ2⟩ := frameDet_K0 r hγ0 hγ1 hgn j' hCκ hlam hlam1
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = frameK0 r j' Cκ lam := ⟨_, rfl⟩
  have hregκ : ∀ ω j, regOf κ₀ lam (r.dat ω j) =
      r.γ * Real.exp (Cκ * (1 + r.t j') - lam * (r.t j - r.t j')) := fun ω j => by
    rw [hκ₀]
    exact frameDet_reg r hγ0 j' j Cκ lam ω
  rw [← hκ₀] at hκp hκ1 hκ2 ⊢
  have hρ : C * (lam ^ 2 + m * r.γ + 1 / m) ≤ ε / 32 := by
    have h1 : C * (m * r.γ) ≤ ε / 192 := by
      have h2 : a ≤ ε / (192 * C) := hsc2.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h2
      have := mul_le_mul_of_nonneg_left hma hC0.le
      linarith
    have h3 : C * (1 / m) ≤ ε / 192 := by
      rw [mul_one_div, div_le_iff₀ hm0]
      have h4 : 500 * C / ε / 2 ≤ m := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ε / 192)
      have e : ε / 192 * (500 * C / ε / 2) = 500 / 384 * C := by field_simp; ring
      linarith
    rw [mul_add, mul_add]
    linarith
  have hrates : ∀ ω j, ω ∉ Bs → j' ≤ j → j < τ ω →
      genAt (r.H0 ω) r.E r.γ (frameFn κ₀ lam (U' ω)) (r.st ω j).2 (r.t j) ≤
        -frameFn κ₀ lam (U' ω) (r.dat ω j) / 2 + C * (lam ^ 2 + m * r.γ + 1 / m) ∧
      bracketAt (r.H0 ω) r.E r.γ (frameFn κ₀ lam (U' ω)) (r.st ω j).2 (r.t j) ≤ C * r.γ ∧
      frameFn κ₀ lam (U' ω) (r.dat ω j) ≤ C := by
    intro ω j hω hj1 hj2
    obtain ⟨hdom, hgu⟩ := frameDet_guard r ω j (hAl ω j hj2).2
    rw [hgpr] at hgu
    have hsb : SourceBoundOn (r.dat ω j) (srcSpace (frameP (U' ω)) 0)
        (regOf κ₀ lam (r.dat ω j)) 1 Sf := by
      by_contra hc
      rw [hregκ] at hc
      exact hω (by rw [hBs]; exact ⟨j, hj1, hj2, hc⟩)
    have hmγ : m₁ ≤ 1 / r.γ := by
      refine (le_max_left m₁ 1).trans ?_
      rw [le_div_iff₀ hγ0]
      have := hγc.trans hcv3
      rw [le_div_iff₀ hm1] at this
      linarith
    obtain ⟨h1, h2, h3, -⟩ := hrate l m (r.H0 ω) r.E r.γ (r.t j) κ₀ lam (r.st ω j).2 (U' ω) Sf 0
      (hB.2 ω) hγ0 hmγ hdom hκp hlam hlam1 hm (hma.trans ha1) (hU'o ω) hSf0 hgu hsb
    exact ⟨h1, h2, h3⟩
  -- the start node, just after `T/2`
  obtain ⟨jh, hjh1, hjh2, hjh3, hjh4, hjh5⟩ := frameDet_node r hγ0 (j' := j') (jT := jT)
    (c := T / 2) (by linarith) (by linarith) hmesh1
  -- the step of `f`
  obtain ⟨-, -, -, hdec⟩ := hstep l n Ωs P r (Ng ^ 2) j' m κ₀ lam U'
    (frameDet_square hRH hNg1 hN1' hAF1 hAF2) hm hκ1 hκ2 hlam hlam1 hU'm hU'o
  obtain ⟨dd, ddc, er, hddm, hdd0, hddb, hddsum, her0, hersum, hinc⟩ := hdec
  obtain ⟨hfm, hcoef⟩ := frameDet_adapted r hRH ⟨hq0.le, by linarith⟩ j' hκ1 hκ2 hlam hlam1 U' hU'm
    hU'o (frameFn κ₀ lam) (Or.inr rfl)
  obtain ⟨b, hbm, hbr, hbe⟩ := hcoef (C * r.γ) (by positivity)
  -- the comparison function
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = r.t jh := ⟨_, rfl⟩
  obtain ⟨hh, hhd⟩ : ∃ hh : ℕ → ℝ, ∀ j, hh j = ε / 2 + 8 * C * Real.exp (-((r.t j - t0) / 4)) :=
    ⟨_, fun _ => rfl⟩
  have hhε : ∀ j, ε / 2 ≤ hh j := fun j => by
    rw [hhd]
    have : 0 ≤ 8 * C * Real.exp (-((r.t j - t0) / 4)) := by positivity
    linarith
  have hh0 : ∀ j, 0 < hh j := fun j => lt_of_lt_of_le (by positivity) (hhε j)
  have hΔ : ∀ j, 0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ Ng ^ (-(2 * AF + 36)) := fun j =>
    ⟨(frameDet_step r.g hγ0 (r.k₀ + j)).1, (frameDet_step r.g hγ0 (r.k₀ + j)).2.1.trans hmesh⟩
  have hhstep : ∀ j, hh (j + 1) ≤ hh j ∧
      hh j - hh (j + 1) ≤ (r.t (j + 1) - r.t j) * hh j / 4 := fun j => by
    obtain ⟨Δ, hΔd⟩ : ∃ Δ, Δ = r.t (j + 1) - r.t j := ⟨_, rfl⟩
    have h1 : 0 ≤ Δ := hΔd ▸ (hΔ j).1
    have e : Real.exp (-((r.t (j + 1) - t0) / 4)) =
        Real.exp (-((r.t j - t0) / 4)) * Real.exp (-(Δ / 4)) := by
      rw [← Real.exp_add, hΔd]
      congr 1
      ring
    obtain ⟨X, hX⟩ : ∃ X, X = 8 * C * Real.exp (-((r.t j - t0) / 4)) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have h2 : Real.exp (-(Δ / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 := Real.add_one_le_exp (-(Δ / 4))
    rw [← hΔd, hhd, hhd, e, ← mul_assoc, ← hX]
    have h4 := mul_le_mul_of_nonneg_left h2 hX0
    have h5 := mul_le_mul_of_nonneg_left h3 hX0
    have h6 : 0 ≤ Δ * (ε / 2) := by positivity
    constructor <;> nlinarith
  have hf0 : ∀ ω j, 0 ≤ frameFn κ₀ lam (U' ω) (r.dat ω j) := fun ω j => by
    refine div_nonneg (Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) ?_) (sq_nonneg _)
    exact mul_nonneg (div_nonneg (mul_pos hγ0 (Real.exp_pos _)).le (one_div_pos.2 hγ0).le)
      (sq_nonneg _)
  have hk : ∀ i, r.k₀ + jh + i = r.k₀ + (jh + i) := fun i => add_assoc _ _ _
  have ht : ∀ i, gridTime r.g (r.k₀ + jh + i) = r.t (jh + i) := fun i => by rw [hk]; rfl
  have ht1 : ∀ i, gridTime r.g (r.k₀ + jh + i + 1) = r.t (jh + i + 1) := fun i => by
    rw [hk]
    rfl
  obtain ⟨v, hv⟩ : ∃ v, v = 4 * C * r.γ / ε ^ 2 := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have hnjh : ∀ ω i, i < min (τ ω) jT - jh → jh + i < τ ω ∧ jh + i < n ∧ jh + i < jT := by
    intro ω i hi
    have := hτ.2 ω
    omega
  have hN7 : 4 / ε ^ 2 * (Ng ^ 2) ^ (-7 : ℝ) ≤ Ng ^ (-7 : ℝ) := by
    rw [← Real.rpow_natCast Ng 2, ← Real.rpow_mul hNg0.le]
    have e : Ng ^ (((2 : ℕ) : ℝ) * -7) = Ng ^ (-7 : ℝ) * Ng ^ (-7 : ℝ) := by
      rw [← Real.rpow_add hNg0]
      norm_num
    rw [e, ← mul_assoc]
    refine mul_le_of_le_one_left (Real.rpow_nonneg hNg0.le _) ?_
    have h1 : Ng ^ (-7 : ℝ) ≤ Ng⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hNg1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left h1 hε2.le).trans ?_
    rw [mul_inv_le_iff₀ hNg0]
    linarith
  have hN3' : 2 / ε * (Ng ^ 2) ^ (-3 : ℝ) ≤ Ng ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast Ng 2, ← Real.rpow_mul hNg0.le]
    have e : Ng ^ (((2 : ℕ) : ℝ) * -3) = Ng ^ (-3 : ℝ) * Ng ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hNg0]
      norm_num
    rw [e, ← mul_assoc]
    refine mul_le_of_le_one_left (Real.rpow_nonneg hNg0.le _) ?_
    have h1 : Ng ^ (-3 : ℝ) ≤ Ng⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hNg1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [mul_inv_le_iff₀ hNg0, one_mul]
    have h2 : 2 / ε ≤ 4 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε (by positivity)]
      nlinarith
    linarith
  have h := hratio (Site l) n Ωs P r.g r.γ r.x Ng (1 / 2) v (pVol l) (r.k₀ + jh)
    (fun ω i => frameFn κ₀ lam (U' ω) (r.dat ω (jh + i)) / hh (jh + i))
    (fun ω => min (τ ω) jT - jh)
    (fun i ω => genAt (r.H0 ω) r.E r.γ (frameFn κ₀ lam (U' ω)) (r.st ω (jh + i)).2 (r.t (jh + i)) /
        hh (jh + i + 1) + frameFn κ₀ lam (U' ω) (r.dat ω (jh + i)) / (4 * hh (jh + i + 1)))
    (fun i ω => if jh + i < n then dd (jh + i) ω / hh (jh + i + 1) else 0)
    (fun i _ => er (jh + i) / hh (jh + i + 1))
    (fun i ω y => b (jh + i) ω y / hh (jh + i + 1))
    (fun i => if jh + i < n then ddc (jh + i) / hh (jh + i + 1) else 0) A Bsᶜ hγ0 hx1 hN2
    (by
      have : (Fintype.card (Site l) : ℝ) = V := by
        rw [hV]
        simp [Site, ZMod.card, sq]
      rw [this]
      exact hVNg) (by norm_num) hv0
    (by
      have h2 : 0 ≤ gridTime r.g (r.k₀ + jh) := chain_time_nonneg _ _
      linarith)
    (fun i => by
      rw [ht, ht1]
      have h1 : Ng ^ (-(2 * AF + 36)) ≤ 1 / 16 := by
        refine (Real.rpow_le_rpow_of_exponent_le hNg1
          (show -(2 * AF + 36) ≤ -1 by linarith)).trans ?_
        rw [Real.rpow_neg_one, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hN16
      have := (hΔ (jh + i)).2
      linarith)
    (fun i => by
      rw [hk]
      exact (hfm (jh + i) (by omega)).div_const _)
    (fun i y => by
      rw [hk]
      exact (hbm (jh + i) (by omega) y).div_const _)
    (fun i => by
      rw [hk]
      split_ifs with hi
      · exact (hddm (jh + i) (by omega)).div_const _
      · exact measurable_const)
    (fun i => by
      rw [hk]
      split_ifs with hi
      · have e : (fun ω => dd (jh + i) ω / hh (jh + i + 1)) =
            (hh (jh + i + 1))⁻¹ • dd (jh + i) := by
          funext ω
          rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
        rw [e]
        refine (condExp_smul _ _ _).trans ?_
        filter_upwards [hdd0 (jh + i) (by omega)] with ω hω
        rw [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]
      · rw [show (fun _ : GridSpace (Site l) n Ωs => (0 : ℝ)) = 0 from rfl, condExp_zero])
    (fun i ω => by
      split_ifs with hi
      · rw [abs_div, abs_of_pos (hh0 _)]
        exact div_le_div_of_nonneg_right (hddb _ _) (hh0 _).le
      · rw [abs_zero])
    (by
      refine le_trans ?_ hN7
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hddsum hε2.le)
      rw [Finset.mul_sum]
      have h1 : ∀ i ∈ Finset.range n,
          (if jh + i < n then ddc (jh + i) / hh (jh + i + 1) else 0) ^ 2 ≤
            if jh + i < n then 4 / ε ^ 2 * ddc (jh + i) ^ 2 else 0 := fun i _ => by
        split_ifs with hi
        · rw [div_pow, div_le_iff₀ (pow_pos (hh0 _) 2)]
          have h2 : (ε / 2) ^ 2 ≤ hh (jh + i + 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hhε _) 2
          have h3 := mul_le_mul_of_nonneg_left h2
            (by positivity : 0 ≤ 4 / ε ^ 2 * ddc (jh + i) ^ 2)
          have e : 4 / ε ^ 2 * ddc (jh + i) ^ 2 * (ε / 2) ^ 2 = ddc (jh + i) ^ 2 := by
            field_simp
            ring
          linarith
        · simp
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.sum_filter]
      have e : ∑ i ∈ (Finset.range n).filter (fun i => jh + i < n),
          4 / ε ^ 2 * ddc (jh + i) ^ 2 =
          ∑ j ∈ ((Finset.range n).filter (fun i => jh + i < n)).image (jh + ·),
            4 / ε ^ 2 * ddc j ^ 2 :=
        (Finset.sum_image (f := fun j => 4 / ε ^ 2 * ddc j ^ 2)
          (fun x _ y _ hxy => Nat.add_left_cancel hxy)).symm
      rw [e]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => by positivity
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
    (fun i => by
      have e : {ω | min (τ ω) jT - jh ≤ i} = {ω | τ ω ≤ jh + i} ∪ {_ω | jT ≤ jh + i} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        omega
      rw [e, hk]
      exact (hτ.1 (jh + i)).union (MeasurableSet.const _))
    (fun ω => by omega)
    (gridPast_mono (by omega) _ hA)
    (fun ω _ i _ _ => by
      rw [ht, ht1, hk]
      have h1 : ∑ y, (b (jh + i) ω y / hh (jh + i + 1)) ^ 2 =
          (∑ y, b (jh + i) ω y ^ 2) / hh (jh + i + 1) ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun y _ => div_pow _ _ _
      rw [h1, ← mul_div_assoc, div_le_iff₀ (pow_pos (hh0 _) 2)]
      refine (hbr (jh + i) ω).trans ?_
      have h2 : (ε / 2) ^ 2 ≤ hh (jh + i + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (hhε _) 2
      have h3 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg hv0.le (hΔ (jh + i)).1)
      have e : v * (r.t (jh + i + 1) - r.t (jh + i)) * (ε / 2) ^ 2 =
          C * r.γ * (r.t (jh + i + 1) - r.t (jh + i)) := by
        rw [hv]
        field_simp
        ring
      linarith)
    (fun ω hω i hi _ => by
      obtain ⟨h1, h2, h3⟩ := hnjh ω i hi
      obtain ⟨g1, g2, -⟩ := hrates ω (jh + i) hω.2 (by omega) h1
      obtain ⟨al1, al2⟩ := hAl ω (jh + i) h1
      have hin := hinc ω (jh + i) (by omega) h2 al1 al2
      rw [Finset.sum_congr rfl fun y _ => by
        rw [← hbe (jh + i) ω al1 al2 g2 y]] at hin
      obtain ⟨k1, k2⟩ := frameDet_ratio (g := genAt (r.H0 ω) r.E r.γ (frameFn κ₀ lam (U' ω))
          (r.st ω (jh + i)).2 (r.t (jh + i))) hε (hf0 ω (jh + i)) (hhε (jh + i + 1))
        (hhstep (jh + i)).1 (hhstep (jh + i)).2 hin g1 hρ
      refine ⟨?_, k2⟩
      rw [ht, ht1, hk]
      simp only [ite_eq_left h2]
      refine k1.trans (le_of_eq ?_)
      have e : ∑ y, b (jh + i) ω y / hh (jh + i + 1) * drawAt ω (r.k₀ + (jh + i)) y =
          (∑ y, b (jh + i) ω y * drawAt ω (r.k₀ + (jh + i)) y) / hh (jh + i + 1) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e, mul_div_assoc])
    (fun ω hω => by
      have h1 : ∀ i ∈ Finset.range (min (τ ω) jT - jh),
          (if ∀ i' ≤ i, frameFn κ₀ lam (U' ω) (r.dat ω (jh + i')) / hh (jh + i') < 1 then
            |er (jh + i) / hh (jh + i + 1)| else 0) ≤ 2 / ε * er (jh + i) := by
        intro i _
        have h2 : 0 ≤ 2 / ε * er (jh + i) := mul_nonneg (by positivity) (her0 _)
        split_ifs
        · rw [abs_of_nonneg (div_nonneg (her0 _) (hh0 _).le), div_le_iff₀ (hh0 _)]
          have h3 := mul_le_mul_of_nonneg_left (hhε (jh + i + 1)) h2
          have e : 2 / ε * er (jh + i) * (ε / 2) = er (jh + i) := by field_simp
          linarith
        · exact h2
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hersum) (by positivity)) hN3'
      have e : ∑ i ∈ Finset.range (min (τ ω) jT - jh), er (jh + i) =
          ∑ j ∈ Finset.Ico jh (jh + (min (τ ω) jT - jh)), er j := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      rw [e]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by
        have := (Finset.mem_Ico.1 hj).2
        omega)) fun j _ _ => her0 j)
  -- the inclusion
  have hsub : A ∩ {ω | jT < τ ω ∧ ∃ j ≤ jT, 3 / 4 * T ≤ r.t j ∧
      ε * (m : ℝ) ^ 2 < frameF κ₀ lam (U' ω) (r.dat ω j)} ⊆
      (A ∩ Bsᶜ ∩ {ω | frameFn κ₀ lam (U' ω) (r.dat ω (jh + 0)) / hh (jh + 0) ≤ 1 / 8} ∩
        {ω | ∃ t ≤ min (τ ω) jT - jh, 1 ≤ frameFn κ₀ lam (U' ω) (r.dat ω (jh + t)) / hh (jh + t)}) ∪
      (A ∩ Bs) := by
    rintro ω ⟨hωA, hωτ, j, hjT, hj34, hbad⟩
    by_cases hωB : ω ∈ Bs
    · exact Or.inr ⟨hωA, hωB⟩
    refine Or.inl ⟨⟨⟨hωA, hωB⟩, ?_⟩, ?_⟩
    · rw [Set.mem_ofPred_eq, Nat.add_zero, div_le_iff₀ (hh0 _)]
      have h1 := (hrates ω jh hωB hjh1.le (by omega)).2.2
      have h2 : hh jh = ε / 2 + 8 * C := by rw [hhd, ht0]; simp
      rw [h2]
      linarith
    · have hjhj : jh ≤ j := hjh5 j (by linarith)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjhj
      refine ⟨i, by omega, ?_⟩
      rw [le_div_iff₀ (hh0 _), one_mul]
      have h1 : ε ≤ frameFn κ₀ lam (U' ω) (r.dat ω (jh + i)) := by
        rw [frameFn, le_div_iff₀ (by positivity)]
        exact hbad.le
      refine le_trans ?_ h1
      rw [hhd]
      have h2 : T / 16 - 1 / 4 ≤ (r.t (jh + i) - t0) / 4 := by rw [ht0]; linarith
      have h3 : 16 * C / ε ≤ Real.exp ((r.t (jh + i) - t0) / 4) := by
        have h4 := Real.add_one_le_exp ((r.t (jh + i) - t0) / 4)
        have h5 : 16 * C / ε ≤ 500 * C / ε / 16 := by
          have : 500 * C / ε / 16 = 500 / 16 * (C / ε) := by ring
          rw [this, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        linarith
      have h6 : 8 * C * Real.exp (-((r.t (jh + i) - t0) / 4)) ≤ ε / 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ε / 2)
        have e : ε / 2 * (16 * C / ε) = 8 * C := by field_simp; ring
        linarith
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h hsrc').trans ?_))
  rw [← add_mul]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_add (by positivity) (Real.rpow_nonneg (by linarith) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (D + 6) * pVol l ≤ 1 / 2 / (512 * v) := by
    rw [le_div_iff₀ (by positivity), hv]
    have h2 : r.γ * pVol l ≤ ε ^ 2 / (4096 * C * (D + 6)) := hγp.trans hcv4
    rw [le_div_iff₀ (by positivity)] at h2
    have e : (D + 6) * pVol l * (512 * (4 * C * r.γ / ε ^ 2)) =
        r.γ * pVol l * (4096 * C * (D + 6)) / (2 * ε ^ 2) := by
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have h2 : Real.exp (-(1 / 2) / (512 * v)) ≤ Real.exp (-((D + 6) * pVol l)) := by
    rw [neg_div]
    exact Real.exp_le_exp.2 (neg_le_neg h1)
  have h3 := discard_contact hV1 hD hpV
  have h4 := discard_tail hV1 hD hVNg hND hN16
  have h5 := frameDet_rpow (D := D) hV4
  have h6 : 2 * (1 + 2 * (1 / 2) * pVol l) * Real.exp (-(1 / 2) / (512 * v)) ≤
      2 * (1 + 2 * pVol l) * Real.exp (-((D + 6) * pVol l)) :=
    mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by linarith)
  have h7 : 0 ≤ V ^ (-D) := Real.rpow_nonneg (by linarith) _
  linarith

/-! ### (30.7) [low:E:7] -/

/-- (30.7) [low:E:7] on the grid, for a frame prescribed at the restart: `log det B_T ≤ −c₃naT`
(`λ` is fixed, so `min(a, λ) ≥ λa`). -/
def FrameLogDetStmt (p : RespPar) (D : ℝ) : Prop :=
  ∃ Cκ lam c₃ η Ca amax cvol : ℝ, 0 ≤ Cκ ∧ 0 < lam ∧ lam ≤ 1 / 100 ∧ 0 < c₃ ∧ c₃ ≤ 1 ∧ 0 < η ∧
    1 ≤ Ca ∧ 0 < amax ∧ amax ≤ 1 ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' jT : ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (a : ℝ) (S : GridSpace (Site l) n Ωs → Finset (Site l))
      (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin ⌊a / r.γ⌋₊) ℝ),
      RunInput p D cvol Ng N0 AF r τ j' Gs A → ScaleOK r j' jT a η Ca amax →
      SetMeas (r.k₀ + j') S → (∀ ω ∈ A, PatchOK r.γ (r.t jT) a η (S ω)) →
      Measurable[gridPast (r.k₀ + j')] U → (∀ ω ∈ A, IsFrame (U ω) (S ω)) →
      CondFail l (gridMeasure P) A {ω | jT < τ ω ∧ CapOn r ω jT (1 / 2) (η * a * r.t jT) ∧
        ¬ frameLog (frameK0 r j' Cκ lam) lam (U ω) (r.dat ω jT) ≤
          -(c₃ * ⌊a / r.γ⌋₊ * a * r.t jT)} D

/-- The sum of the start, the drift, the noise and the errors: with `𝒜 = mμT` it is at most
`c₂𝒜(1/16 − 1/4 + 1/32 + 1/16 + 1/32) = −c₂𝒜/16`. -/
private theorem frameDet_sum {c₂ η a T m μ Φ0 Φ1 t0 N dd er : ℝ} (hm : 0 < m)
    (hμ0 : a / 2 ≤ μ) (hc : 0 < c₂) (hη0 : 0 ≤ η) (hη : η ≤ c₂ / 96) (hT : 32 ≤ T)
    (h64 : 64 ≤ c₂ * (m * μ * T)) (hμ : 0 < μ) (h0 : Φ0 ≤ 3 * (η * a * T) * m)
    (ht : T / 4 - 1 ≤ T - t0) (hN : N ≤ c₂ * (m * μ * T) / 16) (hdd : dd ≤ 1) (her : er ≤ 1)
    (h1 : Φ1 - Φ0 ≤ -(c₂ * m * μ) * (T - t0) + N + dd + er) :
    Φ1 ≤ -(c₂ / 32 * m * a * T) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = c₂ * (m * μ * T) := ⟨_, rfl⟩
  have hmT : 0 < m * T := mul_pos hm hT0
  have h2 : a * (m * T) ≤ 2 * μ * (m * T) := mul_le_mul_of_nonneg_right (by linarith) hmT.le
  have h3 : 3 * (η * a * T) * m ≤ X / 16 := by
    have h4 := mul_le_mul_of_nonneg_left h2 hη0
    have h5 := mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ 2 * μ * (m * T))
    have e : X / 16 = 3 * (c₂ / 96 * (2 * μ * (m * T))) := by rw [hX]; ring
    rw [e]
    linarith
  have h6 : c₂ * m * μ ≤ X / 32 := by
    have h7 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ c₂ * m * μ)
    have e : X = c₂ * m * μ * T := by rw [hX]; ring
    rw [e]
    linarith
  have h8 : c₂ * m * μ * (T / 4 - 1) ≤ c₂ * m * μ * (T - t0) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have e8 : c₂ * m * μ * (T / 4 - 1) = X / 4 - c₂ * m * μ := by rw [hX]; ring
  have h9 : c₂ / 32 * m * a * T ≤ X / 16 := by
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c₂ / 32)
    have e : X / 16 = c₂ / 32 * (2 * μ * (m * T)) := by rw [hX]; ring
    rw [e]
    linarith
  rw [← hX] at h64 hN
  linarith

/-- One increment: the drift bound inserted in the step. -/
private theorem frameDet_incr {f f' Δ g R N dd er : ℝ}
    (h : |f' - f - (Δ * g + N + dd)| ≤ er) (hΔ : 0 ≤ Δ) (hg : g ≤ -R) :
    f' - f ≤ -R * Δ + N + dd + er := by
  have h1 := (abs_le.1 h).2
  have h2 := mul_le_mul_of_nonneg_left hg hΔ
  linarith

set_option maxHeartbeats 1000000 in
-- one proof: the stopped logarithm carries the whole run context
/-- (30.7) [low:E:7] for a prescribed frame. -/
theorem frame_logDet (hR : FrameRateStmt) (hDr : FrameDriftStmt) (hS : FrameStepStmt)
    (hF : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → FrameFSmallStmt p D) :
    ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → FrameLogDetStmt p D := by
  intro p D hp hD
  obtain ⟨S0, Cs, a0, cv0, Sf, hS01, hCs, ha0, hcv0, hSf, hSf0, hSf1, AFs, hsrc⟩ :=
    frameDet_sources p D hp hD
  obtain ⟨Cκ, hCκ, hF⟩ := hF p (D + 1) hp (by linarith)
  obtain ⟨⟨hq0, hq, hJ, hAc⟩, -⟩ := hp
  obtain ⟨C₁, m₁, hC1, hrate⟩ := hR p.gp.q p.gp.J p.gp.Ac (max p.gp.KV 1) p.gp.K40 S0 hq0.le hq hJ
    hAc hS01
  obtain ⟨ε₀, c₂, C₂, m₂, hε₀, hc₂, hc₂1, hC2, hdrift⟩ := hDr p.gp.q p.gp.J p.gp.Ac (max p.gp.KV 1)
    p.gp.K40 S0 hq0.le hq hJ hAc (le_max_right _ _) hS01
  have hC10 : 0 < C₁ := by linarith
  have hC20 : 0 < C₂ := by linarith
  obtain ⟨lam0, hlam00, hlam01, hF⟩ := hF (min ε₀ 1) (by positivity) (min_le_right _ _)
  obtain ⟨lam, hlamd⟩ : ∃ lam, lam = min lam0 (1 / 200) := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlamd]; positivity
  have hlam2 : lam ≤ 1 / 200 := by rw [hlamd]; exact min_le_right _ _
  have hlam1 : lam ≤ 1 / 100 := by linarith
  obtain ⟨ηF, CaF, amF, cvF, hηF, hCaF, hamF, hamF1, hcvF, AFF, hF⟩ :=
    hF lam hlam (hlamd ▸ min_le_left _ _)
  obtain ⟨A', hstep⟩ := hS p.gp p.aH D (2 * Cκ + 1) ⟨hq0, by linarith, hJ, hAc⟩ hD
  -- the constants
  obtain ⟨η, hηd⟩ : ∃ η, η = min ηF (min (1 / 20) (min (c₂ / 96) (min (lam / (4 * (Cκ + 1)))
    (1 / (800 * (Cs + 1)))))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηd]; positivity
  have hη1 : η ≤ ηF := by rw [hηd]; exact min_le_left _ _
  have hη2 : η ≤ 1 / 20 := by rw [hηd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ c₂ / 96 := by
    rw [hηd]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη4 : η * (4 * (Cκ + 1)) ≤ lam := by
    rw [← le_div_iff₀ (by positivity), hηd]
    exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have hη5 : η * (800 * (Cs + 1)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), hηd]
    exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  obtain ⟨Ca, hCad⟩ : ∃ Ca, Ca = CaF + 2 * C₂ + 800 * (Cs + 1) + 4 * (Cκ + 1) / lam + 256 / c₂ +
    32 := ⟨_, rfl⟩
  have hp1' : 0 < 800 * (Cs + 1) := by positivity
  have hp2' : 0 < 4 * (Cκ + 1) / lam := by positivity
  have hp3' : 0 < 256 / c₂ := by positivity
  obtain ⟨amax, hamd⟩ : ∃ amax, amax = min amF (min lam (a0 / 2)) := ⟨_, rfl⟩
  have ham0 : 0 < amax := by rw [hamd]; positivity
  have ham1 : amax ≤ amF := by rw [hamd]; exact min_le_left _ _
  have ham2 : amax ≤ lam := by rw [hamd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ham3 : amax ≤ a0 / 2 := by rw [hamd]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M, hMd⟩ : ∃ M, M = max (max m₁ m₂) 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMd]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨cvol, hcv⟩ : ∃ cvol, cvol = min cvF (min (1 / 4) (min (a0 / 2) (min ((lam / C₂) ^ 2)
    (min (1 / M) (min (c₂ ^ 2 / (2048 * C₁ * (D + 6))) cv0))))) := ⟨_, rfl⟩
  have hcvp : 0 < cvol := by rw [hcv]; positivity
  obtain ⟨hcv1, hcv2, hcv3, hcv4, hcv5, hcv6, hcv7⟩ : cvol ≤ cvF ∧ cvol ≤ 1 / 4 ∧ cvol ≤ a0 / 2 ∧
      cvol ≤ (lam / C₂) ^ 2 ∧ cvol ≤ 1 / M ∧ cvol ≤ c₂ ^ 2 / (2048 * C₁ * (D + 6)) ∧
      cvol ≤ cv0 := by
    have h := hcv.le
    simpa only [le_min_iff] using h
  refine ⟨Cκ, lam, c₂ / 32, η, Ca, amax, cvol, hCκ, hlam, hlam1, by positivity, by linarith, hη0,
    by linarith, ham0, ham2.trans (by linarith), hcvp, max AFs (max AFF (max A' D)),
    fun AF hAF => ?_⟩
  obtain ⟨hAFs, hAFF, hAFA, hAFD⟩ : AFs ≤ AF ∧ AFF ≤ AF ∧ A' ≤ AF ∧ D ≤ AF := by
    simpa only [max_le_iff] using hAF
  obtain ⟨N1, hsrc⟩ := hsrc AF hAFs
  obtain ⟨N2, hF⟩ := hF AF hAFF
  obtain ⟨N3, hstep⟩ := hstep AF hAFA
  refine ⟨max N1 (max N2 (max N3 (max (64 * D ^ 2) 16))), ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' jT Gs A a S U hRI hscale hSm hpatch hU hUf
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  unfold CondFail
  -- the event is empty unless some history survives through `jT`
  by_cases hne : (A ∩ {ω | jT < τ ω ∧ CapOn r ω jT (1 / 2) (η * a * r.t jT) ∧
      ¬ frameLog (frameK0 r j' Cκ lam) lam (U ω) (r.dat ω jT) ≤
        -(c₂ / 32 * ⌊a / r.γ⌋₊ * a * r.t jT)}) = ∅
  · rw [hne, measure_empty]
    exact zero_le
  obtain ⟨ω₀, hω₀, hτ₀, -⟩ := Set.ne_empty_iff_nonempty.1 hne
  obtain ⟨hRH, hvol, hτ, hAl, hs203, hA, hent, hstop⟩ := hRI
  have hRH' := hRH
  obtain ⟨hgpr, hB, hz, hBase, ⟨hγ0, hγ1, hγV, hN0, hVNg, hmesh, hx1, htrunc, hxNg⟩, hE, hgn⟩ :=
    hRH'
  obtain ⟨hjj, hsc1, hsc2, hsc3, hsc4⟩ := hscale
  -- sizes
  obtain ⟨hN1, hN2, hN3, hND, hN16⟩ : N1 ≤ Ng ∧ N2 ≤ Ng ∧ N3 ≤ Ng ∧ 64 * D ^ 2 ≤ Ng ∧ 16 ≤ Ng := by
    simpa only [max_le_iff] using hN0
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  obtain ⟨hV4, hp1, hγp, hγc⟩ := frameDet_vol hγ0 hγV hvol hcv2
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hpV : pVol l = 1 + Real.log V := by rw [hV]; rfl
  have hRF := frameDet_exponent (N0' := N2) hRH
    ((le_max_left _ _).trans (le_max_right _ _)) hAFD
  have hRs : RunHyps r p.gp p.aH Ng N1 AF D :=
    ⟨hgpr, hB, hz, hBase, ⟨hγ0, hγ1, hγV, hN1, hVNg, hmesh, hx1, htrunc, hxNg⟩, hE, hgn⟩
  have hRt : RunHyps r p.gp p.aH Ng N3 AF D :=
    ⟨hgpr, hB, hz, hBase, ⟨hγ0, hγ1, hγV, hN3, hVNg, hmesh, hx1, htrunc, hxNg⟩, hE, hgn⟩
  rw [← hV] at hV4 hVNg ⊢
  have hV1 : 1 ≤ V := by linarith
  have ha1 : a ≤ 1 := hsc2.trans (ham1.trans hamF1)
  obtain ⟨ha, hTC, hma, hma2, hmC, hm⟩ := frameDet_scale hγ0 hγ1
    (by linarith : (2 : ℝ) ≤ Ca) hsc1 ha1 hsc3
  have hT0 : 0 < r.t jT := by linarith
  have hs0 : 0 ≤ r.t j' := chain_time_nonneg _ _
  have hAF0 : 0 ≤ AF := by linarith
  have hmesh1 : r.g.mesh ≤ 1 :=
    hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  have hkT : r.k₀ + jT < n := by
    have := hτ.2 ω₀
    omega
  -- a frame orthonormal everywhere
  obtain ⟨U', hU'm, hU'o, hU'e⟩ := frameDet_extend hA ⟨ω₀, hω₀⟩ U hU fun ω hω => (hUf ω hω).1
  -- (30.6) at the exponent `D + 1`
  have hF' := hF l n Ωs P r Ng τ j' jT Gs A a U'
    ⟨hRF, hvol.trans (div_le_div_of_nonneg_right hcv1 hγ0.le), hτ, hAl, hs203, hA, hent, hstop⟩
    ⟨hjj, (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans hsc1,
      hsc2.trans ham1, le_trans (by linarith) hsc3,
      hsc4.trans (mul_le_mul_of_nonneg_right hη1 hT0.le)⟩ hU'm fun ω _ => hU'o ω
  -- the sources, with decay rate `1/100`
  have hsrc' := hsrc l n Ωs P r Ng τ j' _ Gs A (1 / 100) U' 0
    ⟨hRs, hvol.trans (div_le_div_of_nonneg_right hcv7 hγ0.le), hτ, hAl, hs203, hA, hent, hstop⟩
    (by norm_num) le_rfl (by
      have h1 : a ≤ a0 / 2 := hsc2.trans ham3
      rw [le_div_iff₀ hγ0]
      linarith) hU'm
  have hsub0 : A ∩ {ω | jT < τ ω ∧ CapOn r ω jT (1 / 2) (η * a * r.t jT) ∧
      ¬ frameLog (frameK0 r j' Cκ lam) lam (U ω) (r.dat ω jT) ≤
        -(c₂ / 32 * ⌊a / r.γ⌋₊ * a * r.t jT)} ⊆
      A ∩ {ω | jT < τ ω ∧ CapOn r ω jT (1 / 2) (η * a * r.t jT) ∧
      ¬ frameLog (frameK0 r j' Cκ lam) lam (U' ω) (r.dat ω jT) ≤
        -(c₂ / 32 * ⌊a / r.γ⌋₊ * a * r.t jT)} := by
    rintro ω ⟨hωA, hω⟩
    refine ⟨hωA, ?_⟩
    rw [Set.mem_ofPred_eq, hU'e ω hωA]
    exact hω
  refine (measure_mono hsub0).trans ?_
  have hU'f : ∀ ω ∈ A, IsFrame (U' ω) (S ω) := fun ω hω => by
    rw [hU'e ω hω]
    exact hUf ω hω
  clear hsub0 hU'e hU hUf hne hF hsrc
  revert U'
  obtain ⟨m, hmd⟩ : ∃ m, m = ⌊a / r.γ⌋₊ := ⟨_, rfl⟩
  rw [← hmd] at hma hma2 hmC hm ⊢
  obtain ⟨T, hTd⟩ : ∃ T, T = r.t jT := ⟨_, rfl⟩
  rw [← hTd] at hTC hsc4 hsc3 hT0 hpatch ⊢
  intro U' hU'm hU'o hF' hsrc' hU'f
  unfold CondFail at hF' hsrc'
  rw [← hV] at hsrc' hF'
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨c, hcd⟩ : ∃ c, c = η * a * T := ⟨_, rfl⟩
  rw [← hcd]
  have hηT : 0 < η * T := mul_pos hη0 hT0
  have hcT : c ≤ η * T := by
    have := mul_le_mul_of_nonneg_left ha1 hηT.le
    rw [hcd]
    linarith
  obtain ⟨Bs, hBs⟩ : ∃ Bs : Set (GridSpace (Site l) n Ωs), Bs = {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧
    ¬ SourceBoundOn (r.dat ω j) (srcSpace (frameP (U' ω)) 0)
      (r.γ * Real.exp (Cs * (1 + r.t j') - 1 / 100 * (r.t j - r.t j'))) 1 Sf} := ⟨_, rfl⟩
  rw [← hBs] at hsrc'
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = frameK0 r j' Cκ lam := ⟨_, rfl⟩
  obtain ⟨hκp, hκ1, hκ2⟩ := frameDet_K0 r hγ0 hγ1 hgn j' hCκ hlam hlam1
  have hregκ : ∀ ω j, regOf κ₀ lam (r.dat ω j) =
      r.γ * Real.exp (Cκ * (1 + r.t j') - lam * (r.t j - r.t j')) := fun ω j => by
    rw [hκ₀]
    exact frameDet_reg r hγ0 j' j Cκ lam ω
  rw [← hκ₀] at hκp hκ1 hκ2 hF' ⊢
  obtain ⟨Bf, hBf⟩ : ∃ Bf : Set (GridSpace (Site l) n Ωs), Bf = {ω | jT < τ ω ∧
    ∃ j ≤ jT, 3 / 4 * T ≤ r.t j ∧ min ε₀ 1 * (m : ℝ) ^ 2 < frameF κ₀ lam (U' ω) (r.dat ω j)} :=
    ⟨_, rfl⟩
  rw [← hBf] at hF'
  -- times
  have hsT : r.t j' ≤ T / 20 := by
    have := mul_le_mul_of_nonneg_right hη2 hT0.le
    linarith
  have hκT : Cκ * (1 + r.t j') ≤ lam * (T / 2) := by
    have h1 : 4 * (Cκ + 1) ≤ lam * T := by
      have h2 : 4 * (Cκ + 1) / lam ≤ T := by linarith
      rw [div_le_iff₀ hlam] at h2
      linarith
    have h3 : (Cκ + 1) * r.t j' ≤ lam * T / 4 := by
      have h4 := mul_le_mul_of_nonneg_left hsc4 (by linarith : 0 ≤ Cκ + 1)
      have h5 := mul_le_mul_of_nonneg_right hη4 hT0.le
      linarith
    linarith
  have hsT' : Cs * (1 + r.t j') ≤ T / 400 := by
    have h1 : 800 * (Cs + 1) ≤ T := by linarith
    have h3 : (Cs + 1) * r.t j' ≤ T / 800 := by
      have h4 := mul_le_mul_of_nonneg_left hsc4 (by linarith : 0 ≤ Cs + 1)
      have h5 := mul_le_mul_of_nonneg_right hη5 hT0.le
      linarith
    linarith
  -- the sources at the regularizer of the frame, on the last quarter
  have hsb : ∀ ω j, ω ∉ Bs → j' ≤ j → j < τ ω → 3 / 4 * T ≤ r.t j →
      SourceBoundOn (r.dat ω j) (srcSpace (frameP (U' ω)) 0)
        (regOf κ₀ lam (r.dat ω j)) 1 Sf := by
    intro ω j hω hj1 hj2 hj3
    have h1 : SourceBoundOn (r.dat ω j) (srcSpace (frameP (U' ω)) 0)
        (r.γ * Real.exp (Cs * (1 + r.t j') - 1 / 100 * (r.t j - r.t j'))) 1 Sf := by
      by_contra hc
      exact hω (by rw [hBs]; exact ⟨j, hj1, hj2, hc⟩)
    refine frameDet_srcMono h1 ?_ le_rfl hSf
    rw [hregκ]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hγ0.le
    have h2 : 0 ≤ Cκ * (1 + r.t j') := mul_nonneg hCκ (by linarith)
    have h3 : lam * (r.t j - r.t j') ≤ 1 / 200 * (r.t j - r.t j') :=
      mul_le_mul_of_nonneg_right hlam2 (by linarith)
    linarith
  have hguard : ∀ ω j, j < τ ω → ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
      RespGuard (r.dat ω j) p.gp.q p.gp.J p.gp.Ac (max p.gp.KV 1) p.gp.K40 40 := by
    intro ω j hj
    obtain ⟨hdom, hgu⟩ := frameDet_guard r ω j (hAl ω j hj).2
    rw [hgpr] at hgu
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgu
    exact ⟨hdom, g1, g2, g3, g4, fun x R hR => (g5 x R hR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg R)), g6⟩
  have hMγ : M ≤ 1 / r.γ := by
    rw [le_div_iff₀ hγ0]
    have := hγc.trans hcv5
    rw [le_div_iff₀ hM0] at this
    linarith
  have hm₁ : m₁ ≤ 1 / r.γ :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans hMd.ge).trans hMγ
  have hm₂ : m₂ ≤ 1 / r.γ :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans hMd.ge).trans hMγ
  have hsize : C₂ * Real.sqrt r.γ ≤ min (m * r.γ) lam := by
    refine le_min ?_ ?_
    · have h1 : 2 * C₂ * Real.sqrt r.γ ≤ Ca * Real.sqrt r.γ :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith
    · have h1 : Real.sqrt r.γ ≤ lam / C₂ :=
        Real.sqrt_le_iff.2 ⟨by positivity, hγc.trans hcv4⟩
      rw [le_div_iff₀ hC20] at h1
      linarith
  have hmin : min (m * r.γ) lam = m * r.γ := min_eq_left (hma.trans (hsc2.trans ham2))
  -- the size of the patch
  have hcard : ∀ ω ∈ A, ((S ω).card : ℝ) ≤ r.γ * Real.exp c := by
    intro ω hω
    have h1 := (hpatch ω hω).2
    rw [← hcd] at h1
    rcases Nat.eq_zero_or_pos (S ω).card with h0 | h0
    · rw [h0, Nat.cast_zero]
      positivity
    · have h2 : (0 : ℝ) < (S ω).card := by exact_mod_cast h0
      rw [one_div, Real.log_inv] at h1
      have h3 : Real.log (S ω).card ≤ Real.log r.γ + c := by linarith
      rw [Real.log_le_iff_le_exp h2, Real.exp_add, Real.exp_log hγ0] at h3
      exact h3
  -- drift and bracket on the last quarter
  have hrates : ∀ ω ∈ A, ω ∉ Bs → ω ∉ Bf → jT < τ ω → CapOn r ω jT (1 / 2) c →
      ∀ j, j' ≤ j → j ≤ jT → 3 / 4 * T ≤ r.t j →
      genAt (r.H0 ω) r.E r.γ (frameLog κ₀ lam (U' ω)) (r.st ω j).2 (r.t j) ≤
        -(c₂ * m * (m * r.γ)) ∧
      bracketAt (r.H0 ω) r.E r.γ (frameLog κ₀ lam (U' ω)) (r.st ω j).2 (r.t j) ≤
        C₁ * (m : ℝ) ^ 2 * r.γ := by
    intro ω hωA hω1 hω2 hωτ hcap j hj1 hj2 hj3
    have hjτ : j < τ ω := by omega
    obtain ⟨hdom, hgu⟩ := hguard ω j hjτ
    have hsb' := hsb ω j hω1 hj1 hjτ hj3
    obtain ⟨-, -, -, hb⟩ := hrate l m (r.H0 ω) r.E r.γ (r.t j) κ₀ lam (r.st ω j).2 (U' ω) Sf 0
      (hB.2 ω) hγ0 hm₁ hdom hκp hlam hlam1 hm (hma.trans ha1) (hU'o ω) hSf0 hgu hsb'
    refine ⟨?_, hb⟩
    have hFs : frameF κ₀ lam (U' ω) (r.dat ω j) ≤ ε₀ * (m : ℝ) ^ 2 := by
      by_contra hc
      refine hω2 ?_
      rw [hBf]
      exact ⟨hωτ, j, hj2, hj3, lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (not_le.1 hc)⟩
    have hdiam : ∀ x ∈ S ω, ∀ z ∈ S ω, (torusDist x z : ℝ) ≤ Real.exp (η * T) := by
      intro x hx z hz
      have h1 := (hpatch ω hωA).1 x hx z hz
      rw [Real.log_le_iff_le_exp (by positivity)] at h1
      linarith
    have hsc : (∑ x ∈ S ω, (r.dat ω j).y x) * (Real.exp (η * T) ^ 2 * (r.dat ω j).h) ≤
        regOf κ₀ lam (r.dat ω j) := by
      have hcapj := hcap j hj2 (by rw [← hTd]; linarith)
      have hy : ∀ x, (r.dat ω j).y x ≤ Real.exp c := fun x => by
        have h1 := (le_max_right _ _).trans (hcapj x x x)
        have h2 := (le_max_left _ _).trans h1
        have h3 : (r.dat ω j).y x ≤ ‖(r.dat ω j).ν x‖ :=
          (le_abs_self _).trans (Complex.abs_im_le_norm _)
        have h4 : 0 ≤ 1 / (r.dat ω j).y x := by
          have := (dynGenR_state (r.H0 ω) r.E r.γ _ _ (hB.2 ω) hγ0 hdom).2.2.1.2.2 x
          exact (one_div_pos.2 this).le
        linarith
      have hh : (r.dat ω j).h = r.γ ^ 2 * Real.exp (-r.t j) := by
        change r.γ * Real.exp (-r.t j) / (1 / r.γ) = _
        field_simp
      have h5 : ∑ x ∈ S ω, (r.dat ω j).y x ≤ r.γ * Real.exp c * Real.exp c := by
        refine (Finset.sum_le_sum fun x _ => hy x).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard ω hωA) (Real.exp_pos _).le
      rw [hregκ, hh]
      refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
      have e : r.γ * Real.exp c * Real.exp c * (Real.exp (η * T) ^ 2 *
          (r.γ ^ 2 * Real.exp (-r.t j))) =
          r.γ ^ 2 * (r.γ * Real.exp (c + c + (η * T + η * T) + -r.t j)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      rw [e]
      refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hγ0.le hγ1)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hγ0.le
      have h6 : 0 ≤ Cκ * (1 + r.t j') := mul_nonneg hCκ (by linarith)
      have h7 : η * T ≤ T / 20 := by
        have := mul_le_mul_of_nonneg_right hη2 hT0.le
        linarith
      have h8 : lam * (r.t j - r.t j') ≤ 1 / 200 * r.t j :=
        mul_le_mul hlam2 (by linarith) (by linarith) (by norm_num)
      linarith
    have h := hdrift l m (r.H0 ω) r.E r.γ (r.t j) κ₀ lam (Real.exp (η * T)) (r.st ω j).2 (U' ω)
      (S ω) Sf 0 (hB.2 ω) hγ0 hm₂ hdom hκp hsize hlam1 hm (hU'f ω hωA) hSf0 hSf1 hgu hsb' hdiam
      hsc hFs
    rwa [hmin] at h
  -- the start node, just after `3T/4`
  obtain ⟨js, hjs1, hjs2, hjs3, hjs4, -⟩ := frameDet_node r hγ0 (j' := j') (jT := jT)
    (c := 3 / 4 * T) (by linarith) (by linarith) hmesh1
  -- the step of `log det B`
  obtain ⟨-, -, hdec, -⟩ := hstep l n Ωs P r Ng j' m κ₀ lam U' hRt hm hκ1 hκ2 hlam hlam1 hU'm hU'o
  obtain ⟨dd, ddc, er, hddm, hdd0, hddb, hddsum, her0, hersum, hinc⟩ := hdec
  obtain ⟨-, hcoef⟩ := frameDet_adapted r hRH ⟨hq0.le, by linarith⟩ j' hκ1 hκ2 hlam hlam1 U' hU'm
    hU'o (frameLog κ₀ lam) (Or.inl rfl)
  have hcb : 0 < C₁ * (m : ℝ) ^ 2 * r.γ := by positivity
  obtain ⟨b, hbm, hbr, hbe⟩ := hcoef (C₁ * (m : ℝ) ^ 2 * r.γ) hcb.le
  have hA' : MeasurableSet[gridPast (r.k₀ + js)] A := gridPast_mono (by omega) _ hA
  obtain ⟨L, hL⟩ : ∃ L, L = c₂ * (m * (m * r.γ) * T) / 16 := ⟨_, rfl⟩
  have hμ0 : 0 < (m : ℝ) * r.γ := mul_pos hm0 hγ0
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hnoise := frameDet_noise P r hγ0 hjs1.le hjs2 b hbm hbr hcb hT0
    (by linarith [hTd, (chain_time_nonneg r.g (r.k₀ + js) : 0 ≤ r.t js)]) hL0 hA'
  have hazu := frameDet_azuma P r hjs1.le (by omega : js + (jT - js) ≤ n) dd ddc hddm hdd0 hddb
    hddsum hNg1 hA'
  obtain ⟨E1, hE1⟩ : ∃ E1 : Set (GridSpace (Site l) n Ωs), E1 = {ω | L ≤
      |∑ i ∈ Finset.range (jT - js), boxInd r.x (drawAt ω (r.k₀ + (js + i))) *
          Real.sqrt (r.g.stepVarN r.γ (r.k₀ + (js + i))) *
          ∑ y, b (js + i) ω y * drawAt ω (r.k₀ + (js + i)) y|} := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2 : Set (GridSpace (Site l) n Ωs),
      E2 = {ω | 1 ≤ |∑ i ∈ Finset.range (jT - js), dd (js + i) ω|} := ⟨_, rfl⟩
  rw [← hE1] at hnoise
  rw [← hE2] at hazu
  -- the inclusion
  have hsub : A ∩ {ω | jT < τ ω ∧ CapOn r ω jT (1 / 2) c ∧
      ¬ frameLog κ₀ lam (U' ω) (r.dat ω jT) ≤ -(c₂ / 32 * m * a * T)} ⊆
      (A ∩ Bs ∪ A ∩ Bf) ∪ (A ∩ E1 ∪ A ∩ E2) := by
    rintro ω ⟨hωA, hωτ, hcap, hbad⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_inter_iff, hωA, true_and, not_or] at hcon
    obtain ⟨⟨hω1, hω2⟩, hω3, hω4⟩ := hcon
    rw [hE1, Set.mem_ofPred_eq, not_le] at hω3
    rw [hE2, Set.mem_ofPred_eq, not_le] at hω4
    refine hbad ?_
    have hrt := hrates ω hωA hω1 hω2 hωτ hcap
    -- the start
    have hstart : frameLog κ₀ lam (U' ω) (r.dat ω js) ≤ 3 * c * m := by
      obtain ⟨hdom, -⟩ := hguard ω js (by omega)
      obtain ⟨hdm, hdβ, hroot, hdG, -⟩ := dynGenR_state (r.H0 ω) r.E r.γ _ _ (hB.2 ω) hγ0 hdom
      have hd : StatePt (respHam' (r.H0 ω) (r.st ω js).2) r.E (r.dat ω js) :=
        ⟨dynGenR_ham (r.H0 ω) (hB.2 ω) _, hdm, hdβ, hroot, hdG⟩
      refine frameDet_start hd hκp hm (hU'f ω hωA) (hcap js hjs2 (by rw [← hTd]; linarith))
        ((hcard ω hωA).trans (mul_le_of_le_one_left (Real.exp_pos _).le hγ1)) ?_
      rw [hregκ]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le hγ1).trans (Real.exp_le_one_iff.2 ?_)
      have h1 : lam * (T / 2) ≤ lam * (r.t js - r.t j') :=
        mul_le_mul_of_nonneg_left (by linarith) hlam.le
      linarith
    -- the increments
    have hone : ∀ i ∈ Finset.range (jT - js),
        frameLog κ₀ lam (U' ω) (r.dat ω (js + (i + 1))) -
          frameLog κ₀ lam (U' ω) (r.dat ω (js + i)) ≤
        -(c₂ * m * (m * r.γ)) * (r.t (js + (i + 1)) - r.t (js + i)) +
          boxInd r.x (drawAt ω (r.k₀ + (js + i))) *
            Real.sqrt (r.g.stepVarN r.γ (r.k₀ + (js + i))) *
            (∑ y, b (js + i) ω y * drawAt ω (r.k₀ + (js + i)) y) + dd (js + i) ω +
          er (js + i) := by
      intro i hi
      have hij := Finset.mem_range.1 hi
      have hjt : 3 / 4 * T ≤ r.t (js + i) :=
        hjs3.trans (frameDet_t_mono r (Nat.le_add_right _ _))
      obtain ⟨g1, g2⟩ := hrt (js + i) (by omega) (by omega) hjt
      obtain ⟨al1, al2⟩ := hAl ω (js + i) (by omega)
      have hin := hinc ω (js + i) (by omega) (by omega) al1 al2
      rw [Finset.sum_congr rfl fun y _ => by
        rw [← hbe (js + i) ω al1 al2 g2 y]] at hin
      exact frameDet_incr hin (frameDet_step r.g hγ0 (r.k₀ + (js + i))).1 g1
    have hsum := Finset.sum_le_sum hone
    have hjsT : js + (jT - js) = jT := by omega
    rw [Finset.sum_range_sub (fun i => frameLog κ₀ lam (U' ω) (r.dat ω (js + i))),
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub (fun i => r.t (js + i)), hjsT, Nat.add_zero, ← hTd] at hsum
    have her1 : ∑ i ∈ Finset.range (jT - js), er (js + i) ≤ 1 := by
      have e : ∑ i ∈ Finset.range (jT - js), er (js + i) = ∑ j ∈ Finset.Ico js jT, er j := by
        rw [Finset.sum_Ico_eq_sum_range]
      rw [e]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by
        have := (Finset.mem_Ico.1 hj).2
        omega)) fun j _ _ => her0 j).trans (hersum.trans ?_)
      exact Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by norm_num)
    have h64 : 64 ≤ c₂ * (m * (m * r.γ) * T) := by
      have h1 : m * r.γ ≤ (m : ℝ) := mul_le_of_le_one_right hm0.le hγ1
      have h2 : (a / 2) ^ 2 ≤ m * (m * r.γ) := by
        rw [sq]
        exact mul_le_mul (hma2.trans h1) hma2 (by linarith) hm0.le
      have h3 := mul_le_mul_of_nonneg_right h2 hT0.le
      have h4 : 256 / c₂ ≤ Ca := by linarith
      rw [div_le_iff₀ hc₂] at h4
      have h5 : Ca / 4 ≤ m * (m * r.γ) * T := by
        have e : (a / 2) ^ 2 * T = a ^ 2 * T / 4 := by ring
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hc₂.le
      linarith
    rw [hcd] at hstart
    exact frameDet_sum hm0 hma2 hc₂ hη0.le hη3 (by linarith) h64 hμ0 hstart
      (by linarith) (hL ▸ (abs_lt.1 hω3).2.le) (abs_lt.1 hω4).2.le her1 hsum
  -- the probabilities
  have hVD : 0 ≤ V ^ (-D) := Real.rpow_nonneg (by linarith) _
  have h5 := frameDet_rpow (D := D) hV4
  have hP1 : μ (A ∩ E1) ≤ ENNReal.ofReal (V ^ (-D) / 4) * μ A := by
    refine frameDet_toENN (by positivity) (hnoise.trans
      (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg))
    have h1 : (D + 6) * pVol l ≤ L ^ 2 / (2 * (C₁ * (m : ℝ) ^ 2 * r.γ * T)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : r.γ * pVol l ≤ c₂ ^ 2 / (2048 * C₁ * (D + 6)) := hγp.trans hcv6
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (1 : ℝ) ≤ a ^ 2 * T := by linarith
      have h4 : (a / 2) ^ 2 ≤ (m * r.γ) ^ 2 := pow_le_pow_left₀ (by linarith) hma2 2
      have h6 := mul_le_mul h2 h3 zero_le_one (sq_nonneg c₂)
      have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ (m : ℝ) ^ 2 * T / 1024)
      have h8 := mul_le_mul_of_nonneg_left h4
        (by positivity : 0 ≤ c₂ ^ 2 * (m : ℝ) ^ 2 * T ^ 2 / 256)
      have e1 : r.γ * pVol l * (2048 * C₁ * (D + 6)) * 1 * ((m : ℝ) ^ 2 * T / 1024) =
          (D + 6) * pVol l * (2 * (C₁ * (m : ℝ) ^ 2 * r.γ * T)) := by ring
      have e2 : c₂ ^ 2 * (a ^ 2 * T) * ((m : ℝ) ^ 2 * T / 1024) =
          c₂ ^ 2 * (m : ℝ) ^ 2 * T ^ 2 / 256 * (a / 2) ^ 2 := by ring
      have e3 : L ^ 2 = c₂ ^ 2 * (m : ℝ) ^ 2 * T ^ 2 / 256 * (m * r.γ) ^ 2 := by rw [hL]; ring
      rw [e1, e2] at h7
      rw [e3]
      exact h7.trans h8
    have h2 : Real.exp (-L ^ 2 / (2 * (C₁ * (m : ℝ) ^ 2 * r.γ * T))) ≤
        Real.exp (-((D + 6) * pVol l)) := by
      rw [neg_div]
      exact Real.exp_le_exp.2 (neg_le_neg h1)
    have h3 := discard_contact hV1 hD hpV
    have h4 : 2 * Real.exp (-((D + 6) * pVol l)) ≤
        2 * (1 + 2 * pVol l) * Real.exp (-((D + 6) * pVol l)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    linarith
  have hP2 : μ (A ∩ E2) ≤ ENNReal.ofReal (V ^ (-D) / 4) * μ A :=
    frameDet_toENN (by positivity) (hazu.trans
      (mul_le_mul_of_nonneg_right (discard_tail hV1 hD hVNg hND hN16) measureReal_nonneg))
  have hP3 := hsrc'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h5) (μ A))
  have hP4 := hF'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h5) (μ A))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add hP3 hP4))
    ((measure_union_le _ _).trans (add_le_add hP1 hP2))).trans_eq ?_))
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end Anderson2D.Resp
