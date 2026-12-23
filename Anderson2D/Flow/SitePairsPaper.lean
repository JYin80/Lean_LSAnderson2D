module

public import Anderson2D.Flow.Sources
public import Anderson2D.Flow.SitePairs

/-!
# The site pairs of the resolvent derivative

(9.13) in its paper form, from the localized form and (9.12) on the pair spaces restarted at the
start node, and the order-zero source bound that composes them.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

section Helpers

variable {l : ℕ} [NeZero l]

/-- The source bounds up to order `m₀` with constants `C_j` give the order-zero bound with constant
`C_0` (§9.1.11). -/
theorem sourceBounds_orderZero (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (m₀ : ℕ) (Cj : ℕ → ℝ)
    (V : Submodule ℂ (Site l → ℂ)) (h : SourceBounds d κ φ m₀ Cj V) :
    SourceBounds d κ φ 0 (fun _ => Cj 0) V := fun ξ hξ rev =>
  ⟨fun j hj => by
    obtain rfl := Nat.le_zero.1 hj
    exact (h ξ hξ rev).1 0 (Nat.zero_le _),
   fun _ _ j h1 h2 => absurd (h1.trans h2) (by norm_num)⟩

omit [NeZero l] in
/-- The zero coordinate is 1-Lipschitz. -/
private theorem spp_lip_zero : IsLip (0 : Site l → ℝ) := fun x y => by simp

end Helpers

/-- A failure event inside the union of two events that fail with probability `V^{−D−1}` fails
with probability `V^{−D}` (`V = l²`; for `l = 1` the bound is trivial). -/
private theorem spp_condFail_union {Ω : Type*} [MeasurableSpace Ω] (l : ℕ) [NeZero l]
    (μ : Measure Ω) (A bad loc src : Set Ω) (D : ℝ) (hsub : bad ⊆ loc ∪ src)
    (h1 : CondFail l μ A loc (D + 1)) (h2 : CondFail l μ A src (D + 1)) :
    CondFail l μ A bad D := by
  unfold CondFail at *
  rcases Nat.lt_or_ge l 2 with hl | hl
  · have hl1 : l = 1 := by
      have := NeZero.pos l
      omega
    subst hl1
    simp only [Nat.cast_one, one_pow, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    exact measure_mono Set.inter_subset_left
  · have h2l : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have hV : (4 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
    have key : 2 * ((l : ℝ) ^ 2) ^ (-(D + 1)) ≤ ((l : ℝ) ^ 2) ^ (-D) := by
      have e : ((l : ℝ) ^ 2) ^ (-(D + 1)) = ((l : ℝ) ^ 2) ^ (-D) * ((l : ℝ) ^ 2)⁻¹ := by
        rw [neg_add, Real.rpow_add hV0, Real.rpow_neg_one]
      have hpos : 0 < ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_pos_of_pos hV0 _
      have hi : ((l : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ hV0 (by norm_num)]
        linarith
      rw [e]
      nlinarith
    calc μ (A ∩ bad) ≤ μ (A ∩ loc ∪ A ∩ src) := by
          refine measure_mono fun ω ⟨ha, hb⟩ => ?_
          rcases hsub hb with h | h
          · exact Or.inl ⟨ha, h⟩
          · exact Or.inr ⟨ha, h⟩
      _ ≤ μ (A ∩ loc) + μ (A ∩ src) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * μ A +
          ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * μ A := add_le_add h1 h2
      _ = (ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) +
          ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1)))) * μ A := (add_mul _ _ _).symm
      _ ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * μ A := by
          refine mul_le_mul' ?_ le_rfl
          have hx : 0 ≤ ((l : ℝ) ^ 2) ^ (-(D + 1)) := (Real.rpow_pos_of_pos hV0 _).le
          rw [← ENNReal.ofReal_add hx hx]
          exact ENNReal.ofReal_le_ofReal (by linarith)

/-- (9.13) (paper form, §9.1.11): for the guard `gp`,
`ε_i ≥ 0`, `K_f`, `D > 0`, `a_H`, the low data `K₀, K₆₀, K₁₂₀`, `B > 0`, the comparability
constants, a schedule with `k > 264`, the high data `C_k` and the envelope constants `C_f, C_s^env`,
there is `C_s > 0` such that, at every alive node `≤ τ` and at all site pairs,
`|G'_{xy}(s)| ≤ exp[C_s(1 + i + log 𝔪 + √((1+s−i)p/𝔪) + (1+s−i)/√𝔪)]` outside probability
`V^{−D}`. Its hypotheses are those of the localized form and those of (9.12) for
the pair spaces restarted at the start node, with a start state of positive `y` on `A`. -/
theorem flow_sitePairs (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (εi Kf D aH K0 K60 K120 Bw : ℝ) (hεi : 0 ≤ εi) (hD : 0 < D) (hBw : 0 < Bw) :
    ∀ κm κp : ℝ, 0 < κm → κm ≤ κp → ∀ (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    264 < sc.k → ∀ Ck Cf Cse : ℝ, ∃ Cs : ℝ, 0 < Cs ∧ ∃ cvol : ℝ, 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng i : ℝ)
      (Gs : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = gp → r.BaseOK →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → pVol l ≤ cvol / r.γ → r.t 0 = i →
      Bw * Real.log (1 / r.γ) ≤ i → gridTime r.g n ≤ pVol l →
      (∀ m : ℕ, gridTime r.g r.k₀ + m ≤ gridTime r.g n →
        ∃ k, gridTime r.g k = gridTime r.g r.k₀ + m) →
      Measurable[gridPast r.k₀] r.z₀ → MeasurableSet[gridPast r.k₀] A → r.IsStop τ →
      r.AliveBefore τ →
      (∀ ω ∈ A, ∀ a, ‖(r.dat ω 0).ν a‖ + 1 / (r.dat ω 0).y a ≤ Kf * Real.exp (εi * i)) →
      (∀ ω ∈ A, ∀ a, 0 < (r.dat ω 0).y a) →
      (∀ ω ∈ A, (r.dat ω 0).J (2 * sc.k) ≤ Ck) →
      (∀ ω j, j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * sc.k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j) ∧
        ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤
          fieldEnv Cf εi i Cse (pVol l) (1 / r.γ) (r.t j - i)) →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ∃ x y, pairEnv Cs i (1 / r.γ) (r.t j) (pVol l) < ‖gPr (r.dat ω j) x y‖} D := by
  intro κm κp hκm hκp sc δ Amin hv hk Ck Cf Cse
  have hq0 : 0 ≤ gp.q := hgp.1.le
  have hq1 : gp.q < 1 := hgp.2.1
  have hD1 : 0 < D + 1 := by linarith
  -- (9.12) for the pair spaces: `m₀ = 32`, `A₀ = 2`, at `D + 1`
  obtain ⟨Clow, hClow, HS⟩ := flow_sources 32 le_rfl K0 K60 K120 gp.KV
  obtain ⟨Cj, hCj, -, Cκ, hCκ, a0, cv, ha0, hcv, AF1, HS⟩ :=
    HS gp.q gp.J gp.K40 κm κp 2 (D + 1) Bw hq0 hq1 hκm hκp hD1 hBw sc δ Amin hv (by omega)
      gp.Ac aH Ck Cf Cse εi hεi
  -- the localized form at `C_κ`, `C₀ = C_0`, `D + 1`
  obtain ⟨Cs, hCs, AF2, HL⟩ := flow_sitePairsLoc gp hgp εi Kf Cκ (Cj 0) (D + 1) aH hεi hCκ
    (hCj 0) hD1 κm κp hκm hκp sc δ Amin hv (by omega)
  refine ⟨Cs, hCs, min cv (a0 / 2), lt_min hcv (by positivity), max (max AF1 AF2) (D - 1), ?_⟩
  intro AF hAF
  have hAF1 : AF1 ≤ AF := (le_max_left _ _).trans ((le_max_left _ _).trans hAF)
  have hAF2 : AF2 ≤ AF := (le_max_right _ _).trans ((le_max_left _ _).trans hAF)
  have hAFD : D - 1 ≤ AF := (le_max_right _ _).trans hAF
  obtain ⟨N1, HS⟩ := HS AF hAF1
  obtain ⟨N2, HL⟩ := HL AF hAF2
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ r Ng i Gs τ A hsz hE hgpr hbase hBM hcv' ht0 hBwi hTp hgrid hz hA hτ
    halive henv0 hy0 hCk hnode
  obtain ⟨hγ0, hγ1, hγV, hN0, hlV, hmesh, hx1, htr, hx2⟩ := hsz
  -- the sizes at `D + 1` for both suppliers (`A_F ≥ D − 1`)
  have hmx : max (D + 1 + 2) (AF + 4) = max (D + 2) (AF + 4) := by
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  have hsz' : ∀ N, N ≤ max N1 N2 → GridSizes l r.γ r.g Ng r.x N AF (D + 1) :=
    fun N hN => ⟨hγ0, hγ1, hγV, hN.trans hN0, hlV, hmesh, hx1, by rw [hmx]; exact htr, hx2⟩
  -- `p ≤ c_vol𝔪` and `dim = 2 ≤ a₀𝔪` from `p ≤ min(c_vol, a₀/2)𝔪`, `p ≥ 1`
  have hp1 := sourcesSteps_pVol_ge l
  have hcv1 : pVol l ≤ cv / r.γ :=
    hcv'.trans (div_le_div_of_nonneg_right (min_le_left _ _) hγ0.le)
  have hdim : ((2 : ℕ) : ℝ) ≤ a0 / r.γ := by
    have h1 : pVol l ≤ a0 / 2 / r.γ :=
      hcv'.trans (div_le_div_of_nonneg_right (min_le_right _ _) hγ0.le)
    have h2 : a0 / 2 / r.γ = (a0 / r.γ) / 2 := by ring
    push_cast
    linarith
  have hi0 : 0 ≤ i := by
    have : 0 ≤ Real.log (1 / r.γ) := Real.log_nonneg (by rw [le_div_iff₀ hγ0]; linarith)
    nlinarith
  rcases isEmpty_or_nonempty (GridSpace (Site l) n Ωs) with hem | ⟨⟨ω₀⟩⟩
  · -- no history: the event is empty
    unfold CondFail
    rw [Set.eq_empty_of_isEmpty (A ∩ _), measure_empty]
    exact zero_le
  have hk₀n : r.k₀ ≤ n := (Nat.le_add_right _ _).trans (hτ.2 ω₀)
  have hcard : (Fintype.card (Site l × Site l) : ℝ) ≤ ((l : ℝ) ^ 2) ^ (2 : ℝ) := by
    rw [Real.rpow_two, Fintype.card_prod]
    simp [Site, ZMod.card]
    ring_nf
    exact le_rfl
  -- (9.12) on the spaces `span{e_x, e_y}`, `(x, y) ∈ Site l × Site l`, restarted at `k₀`
  have HS' := HS l n Ωs P r Ng i (gridTime r.g n) Gs τ A (Site l × Site l) (fun _ => 2)
    (fun v e _ => ![Pi.single v.1 1, Pi.single v.2 1] e) (fun _ => r.k₀) 0
    (hsz' N1 (le_max_left _ _)) hE (by rw [hgpr]) hbase hBM hcv1 ht0 hBwi le_rfl hTp hz hA hτ
    halive spp_lip_zero hcard (fun _ => hdim) (fun _ => ⟨le_rfl, hk₀n⟩)
    (fun _ _ => measurable_const) (fun _ m hm => hgrid m hm) hCk hnode
  have HS'' : CondFail l (gridMeasure P) A
      {ω | ∃ v : Site l × Site l, ∃ j ≤ τ ω, r.k₀ ≤ r.k₀ + j ∧ r.k₀ < r.k₀ + τ ω ∧
        (r.st ω j).1 = true ∧
        (∀ a, ‖(r.dat ω (r.k₀ - r.k₀)).ν a‖ + 1 / (r.dat ω (r.k₀ - r.k₀)).y a ≤
          fieldEnv Cf εi i Cse (pVol l) (1 / r.γ) (gridTime r.g r.k₀ - i)) ∧
        ¬ SourceBounds (r.dat ω j) (kappaReg Cκ (gridTime r.g r.k₀) (r.t j)) 0 32 Cj
          (spanOf fun e => ![Pi.single v.1 1, Pi.single v.2 1] e)} (D + 1) := HS'
  -- the localized form
  have HL' : CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
      (∀ j' < j, ∀ x y : Site l, SourceBounds (r.dat ω j') (kappaReg Cκ i (r.t j')) 0 0
        (fun _ => Cj 0) (spanOf ![Pi.single x 1, Pi.single y 1])) ∧
      ∃ x y, pairEnv Cs i (1 / r.γ) (r.t j) (pVol l) < ‖gPr (r.dat ω j) x y‖} (D + 1) :=
    HL l n Ωs P r Ng i Gs τ A (hsz' N2 (le_max_right _ _)) hE hgpr hbase hBM ht0 hi0 hTp hz hA
      hτ halive henv0 hy0 fun ω j hj => ⟨(hnode ω j hj).1, (hnode ω j hj).2.2.2.2.2.1⟩
  -- every failure of (9.13) is a failure of the localized form or of (9.12) on a pair space:
  -- the order-zero bound at `κ_s = kappaReg C_κ i s` follows from (9.12) at the restart `k₀`
  have hsub : {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ∃ x y, pairEnv Cs i (1 / r.γ) (r.t j) (pVol l) < ‖gPr (r.dat ω j) x y‖} ⊆
      {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        (∀ j' < j, ∀ x y : Site l, SourceBounds (r.dat ω j') (kappaReg Cκ i (r.t j')) 0 0
          (fun _ => Cj 0) (spanOf ![Pi.single x 1, Pi.single y 1])) ∧
        ∃ x y, pairEnv Cs i (1 / r.γ) (r.t j) (pVol l) < ‖gPr (r.dat ω j) x y‖} ∪
      {ω | ∃ v : Site l × Site l, ∃ j ≤ τ ω, r.k₀ ≤ r.k₀ + j ∧ r.k₀ < r.k₀ + τ ω ∧
        (r.st ω j).1 = true ∧
        (∀ a, ‖(r.dat ω (r.k₀ - r.k₀)).ν a‖ + 1 / (r.dat ω (r.k₀ - r.k₀)).y a ≤
          fieldEnv Cf εi i Cse (pVol l) (1 / r.γ) (gridTime r.g r.k₀ - i)) ∧
        ¬ SourceBounds (r.dat ω j) (kappaReg Cκ (gridTime r.g r.k₀) (r.t j)) 0 32 Cj
          (spanOf fun e => ![Pi.single v.1 1, Pi.single v.2 1] e)} := by
    rintro ω ⟨j, hjτ, hal, x, y, hxy⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hloc : ∀ j' < j, ∀ x y : Site l, SourceBounds (r.dat ω j')
        (kappaReg Cκ i (r.t j')) 0 0 (fun _ => Cj 0) (spanOf ![Pi.single x 1, Pi.single y 1])
    · exact Or.inl ⟨j, hjτ, hal, hloc, x, y, hxy⟩
    · push Not at hloc
      obtain ⟨j', hj', x', y', hbad⟩ := hloc
      have hτ' : j' < τ ω := lt_of_lt_of_le hj' hjτ
      have hτ0 : 0 < τ ω := lt_of_le_of_lt (Nat.zero_le _) hτ'
      have hti : gridTime r.g r.k₀ = i := ht0
      refine Or.inr ⟨(x', y'), j', hτ'.le, Nat.le_add_right _ _, by omega,
        (halive ω j' hτ').1, ?_, fun hS => hbad ?_⟩
      · rw [Nat.sub_self, hti]
        have h0 := (hnode ω 0 hτ0).2.2.2.2.2.2
        rwa [ht0] at h0
      · rw [hti] at hS
        exact sourceBounds_orderZero _ _ _ _ _ _ hS
  exact spp_condFail_union l _ A _ _ _ D hsub HL' HS''

end Anderson2D.Flow
