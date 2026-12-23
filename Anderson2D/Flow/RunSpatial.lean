module

public import Anderson2D.Flow.RunCompare
public import Anderson2D.Spatial.StoppedRun
public import Anderson2D.Spatial.FormEquiv
public import Anderson2D.Spatial.FarCut
public import Anderson2D.Flow.RootJoint

/-!
# The spatial facts along the run

The track hypotheses of §6.1.3 along the run up to the band stop, the event of (6.3) on the run
guard family, and from them the run predicates of (9.1), (9.7) and the shell bound along the run
(§9.1.2–§9.1.3).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Flow

open Anderson2D.Spatial

section Helpers

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- `H₀ + diag Z` is Hermitian for a real symmetric `H₀`. -/
private theorem runSpatial_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- `H₀ + diag Z` has real entries for a real symmetric `H₀`. -/
private theorem runSpatial_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h; simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- The state facts of (5.9) at a point of the root domain of `H₀ + diag Z`: positive masses,
`h > 0`, `∑_b P_ab = 1`, `D ≥ 0`, `D` symmetric. -/
private theorem runSpatial_state {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    (∀ a, 0 < (stateData' H0 E γ p).mass a) ∧ 0 < (stateData' H0 E γ p).h ∧
      (∀ a, ∑ b, (stateData' H0 E γ p).P a b = 1) ∧
      (∀ a b, 0 ≤ (stateData' H0 E γ p).D a b) ∧
      ∀ a b, (stateData' H0 E γ p).D a b = (stateData' H0 E γ p).D b a := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  have hm : 0 < (stateData' H0 E γ p).m := by
    change (0 : ℝ) < 1 / γ
    positivity
  have hβ : 0 < (stateData' H0 E γ p).β := by
    change 0 < remVar γ p.2
    unfold remVar
    positivity
  have hpos : IsPositiveRoot (respHam' H0 p.1) E (stateData' H0 E γ p).β
      (stateData' H0 E γ p).ν := by
    change IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)
    rw [hrf]
    exact hν.1
  have hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q := by
    change AnalyticGap (analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2)
      (rootField' H0 E γ p))⁻¹ (remVar γ p.2)) q
    rw [hrf]
    exact hν.2.2.2
  obtain ⟨hCT, -, -, -, -, hsum, hmass, -⟩ := resp_markov (runSpatial_herm hH p.1)
    (runSpatial_real hH p.1) (stateData' H0 E γ p) hm hβ hpos rfl ⟨hν.2.1, hν.2.2.1⟩ hgap
  have hmp : ∀ a, 0 < (stateData' H0 E γ p).mass a := fun a => (hmass a).1
  have hh : 0 < (stateData' H0 E γ p).h := div_pos hβ hm
  refine ⟨hmp, hh, fun a => hsum a, fun a b => ?_, fun a b => ?_⟩
  · exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hmp a)) (hmp b)).le
  · have e : (stateData' H0 E γ p).C a b = (stateData' H0 E γ p).C b a := by
      have := congrFun (congrFun hCT b) a
      rw [Matrix.transpose_apply] at this
      exact this
    simp only [RespData.D]
    rw [e]
    ring_nf

/-- The union bound of three conditional failures at `D + 2`: `3V^{−D−2} ≤ V^{−D}` for
`V = L² ≥ 4`; for `L = 1` the bound `V^{−D} = 1` is trivial. -/
private theorem runSpatial_union3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A S₁ S₂ S₃ S : Set Ω} {D : ℝ} (h1 : CondFail l μ A S₁ (D + 2))
    (h2 : CondFail l μ A S₂ (D + 2)) (h3 : CondFail l μ A S₃ (D + 2))
    (hS : ∀ ω ∈ A, ω ∈ S → ω ∈ S₁ ∨ ω ∈ S₂ ∨ ω ∈ S₃) : CondFail l μ A S D := by
  unfold CondFail at h1 h2 h3 ⊢
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  rcases hl1.eq_or_lt with hl | hl
  · have e : (((l : ℕ) : ℝ) ^ 2) ^ (-D) = 1 := by
      rw [← hl]
      simp
    rw [e, ENNReal.ofReal_one, one_mul]
    exact measure_mono Set.inter_subset_left
  · set V : ℝ := (l : ℝ) ^ 2 with hV
    have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have hV4 : 4 ≤ V := by rw [hV]; nlinarith
    have hV0 : 0 < V := by linarith
    have hsub : A ∩ S ⊆ (A ∩ S₁) ∪ ((A ∩ S₂) ∪ (A ∩ S₃)) := by
      intro ω hω
      rcases hS ω hω.1 hω.2 with h | h | h
      · exact Or.inl ⟨hω.1, h⟩
      · exact Or.inr (Or.inl ⟨hω.1, h⟩)
      · exact Or.inr (Or.inr ⟨hω.1, h⟩)
    have hx0 : 0 ≤ V ^ (-(D + 2)) := Real.rpow_nonneg hV0.le _
    have hreal : V ^ (-(D + 2)) + V ^ (-(D + 2)) + V ^ (-(D + 2)) ≤ V ^ (-D) := by
      have e1 : V ^ (-(D + 2)) = V ^ (-D) * (1 / V ^ 2) := by
        rw [show -(D + 2) = -D + (-2 : ℝ) by ring, Real.rpow_add hV0, Real.rpow_neg hV0.le,
          one_div]
        norm_cast
      rw [e1]
      have hVD : 0 ≤ V ^ (-D) := Real.rpow_nonneg hV0.le _
      have h16 : 3 * (1 / V ^ 2) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        nlinarith
      nlinarith
    have hE : ENNReal.ofReal (V ^ (-(D + 2))) + ENNReal.ofReal (V ^ (-(D + 2))) +
        ENNReal.ofReal (V ^ (-(D + 2))) ≤ ENNReal.ofReal (V ^ (-D)) := by
      rw [← ENNReal.ofReal_add hx0 hx0, ← ENNReal.ofReal_add (by positivity) hx0]
      exact ENNReal.ofReal_le_ofReal hreal
    calc μ (A ∩ S) ≤ μ ((A ∩ S₁) ∪ ((A ∩ S₂) ∪ (A ∩ S₃))) := measure_mono hsub
      _ ≤ μ (A ∩ S₁) + (μ (A ∩ S₂) + μ (A ∩ S₃)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ ENNReal.ofReal (V ^ (-(D + 2))) * μ A + (ENNReal.ofReal (V ^ (-(D + 2))) * μ A +
            ENNReal.ofReal (V ^ (-(D + 2))) * μ A) := add_le_add h1 (add_le_add h2 h3)
      _ = (ENNReal.ofReal (V ^ (-(D + 2))) + ENNReal.ofReal (V ^ (-(D + 2))) +
            ENNReal.ofReal (V ^ (-(D + 2)))) * μ A := by ring
      _ ≤ ENNReal.ofReal (V ^ (-D)) * μ A := mul_le_mul_left hE _

/-- The mean value bound from a joint cap: inside the product ball,
`|F(Z′, s′) − F(Z, s)| ≤ K max(‖Z′ − Z‖, |s′ − s|)`. -/
private theorem runSpatial_jointLip {F : (Site l → ℝ) × ℝ → ℝ} {Z Z' : Site l → ℝ}
    {s s' ρ K ε : ℝ} (h : JointCap F Z s ρ K) (hε : ε ≤ ρ) (hZ : ‖Z' - Z‖ ≤ ε)
    (hs : |s' - s| ≤ ε) : |F (Z', s') - F (Z, s)| ≤ K * ε := by
  have hmem : ∀ p : (Site l → ℝ) × ℝ, p ∈ Metric.closedBall (Z, s) ρ →
      ‖p.1 - Z‖ ≤ ρ ∧ |p.2 - s| ≤ ρ := by
    intro p hp
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq] at hp
    exact hp
  have hdiff : ∀ p ∈ Metric.closedBall (Z, s) ρ, DifferentiableAt ℝ F p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmem p hp
    have := (h p.1 p.2 h1 h2).1
    rw [Prod.mk.eta] at this
    exact this.differentiableAt (by norm_num)
  have hbd : ∀ p ∈ Metric.closedBall (Z, s) ρ, ‖fderiv ℝ F p‖ ≤ K := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmem p hp
    have := (h p.1 p.2 h1 h2).2 1 (by simp)
    rw [Prod.mk.eta, norm_iteratedFDeriv_one] at this
    exact this
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hs.trans hε)
  have hx : (Z, s) ∈ Metric.closedBall (Z, s) ρ := Metric.mem_closedBall_self hρ0
  have hy : (Z', s') ∈ Metric.closedBall (Z, s) ρ := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq]
    exact ⟨hZ.trans hε, hs.trans hε⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hbd _ hx)
  have key := (convex_closedBall (Z, s) ρ).norm_image_sub_le_of_norm_fderiv_le hdiff hbd hx hy
  rw [Real.norm_eq_abs] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hK0)
  rw [Prod.mk_sub_mk, Prod.norm_mk, max_le_iff, Real.norm_eq_abs]
  exact ⟨hZ, hs⟩

omit [NeZero l] in
/-- `e^x ≤ 2` for `x ≤ 1/2`. -/
private theorem runSpatial_exp_le_two {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 := Real.add_one_le_exp (-x)
  have hm : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos x
  nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]

omit [NeZero l] in
/-- The radius `cV^{−a₀}` is at least `N_g^{−(A_F+17)}` once `1/c ≤ N_g`, `1 ≤ V ≤ N_g` and
`a₀⁺ ≤ A_F + 16`. -/
private theorem runSpatial_radius {Ng V c a₀ AF : ℝ} (hc : 0 < c) (hcN : 1 / c ≤ Ng)
    (hV1 : 1 ≤ V) (hVN : V ≤ Ng) (ha : max a₀ 0 ≤ AF + 16) :
    Ng ^ (-(AF + 17)) ≤ c * V ^ (-a₀) := by
  set A0 := max a₀ 0 with hA0def
  have hA0 : 0 ≤ A0 := le_max_right _ _
  have ha0 : a₀ ≤ A0 := le_max_left _ _
  have hNg1 : 1 ≤ Ng := hV1.trans hVN
  have hNg0 : 0 < Ng := by linarith
  have hV0 : 0 < V := by linarith
  have h1 : Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := by
    rw [neg_add, Real.rpow_add hNg0, Real.rpow_neg_one]
  have h2 : Ng ^ (-A0) ≤ V ^ (-A0) := Real.rpow_le_rpow_of_nonpos hV0 hVN (by linarith)
  have h3 : V ^ (-A0) ≤ V ^ (-a₀) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have h4 : Ng⁻¹ ≤ c := by
    rw [div_le_iff₀ hc] at hcN
    rw [inv_le_iff_one_le_mul₀ hNg0]
    linarith
  have hr : Ng ^ (-(A0 + 1)) ≤ c * V ^ (-a₀) := by
    calc Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := h1
      _ ≤ V ^ (-a₀) * c := mul_le_mul (h2.trans h3) h4 (by positivity) (by positivity)
      _ = c * V ^ (-a₀) := mul_comm _ _
  exact (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)).trans hr

omit [NeZero l] in
/-- `N_g^{−(A_F+17)} ≤ 1/32` for `N_g ≥ 32`, `A_F ≥ 0`. -/
private theorem runSpatial_epsSmall {Ng AF : ℝ} (hN : 32 ≤ Ng) (hAF : 0 ≤ AF) :
    Ng ^ (-(AF + 17)) ≤ 1 / 32 := by
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  have h1 : Ng ^ (-(AF + 17)) ≤ Ng ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
  rw [Real.rpow_neg_one] at h1
  refine h1.trans ?_
  rw [inv_eq_one_div, div_le_div_iff₀ hNg0 (by norm_num)]
  linarith

omit [NeZero l] in
/-- The cap `CV^{a₂}` times `N_g^{−(A_F+17)}` is at most `1/32` once `C ≤ N_g`,
`1 ≤ V ≤ N_g`, `N_g ≥ 32` and `a₂⁺ + 1 ≤ A_F`. -/
private theorem runSpatial_capSmall {Ng V C a₂ AF : ℝ} (hCN : C ≤ Ng) (hV1 : 1 ≤ V)
    (hVN : V ≤ Ng) (hN : 32 ≤ Ng) (ha : max a₂ 0 + 1 ≤ AF) :
    C * V ^ a₂ * Ng ^ (-(AF + 17)) ≤ 1 / 32 := by
  set A2 := max a₂ 0 with hA2def
  have hA2 : 0 ≤ A2 := le_max_right _ _
  have ha2 : a₂ ≤ A2 := le_max_left _ _
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  have hV0 : 0 < V := by linarith
  have hε0 : 0 ≤ Ng ^ (-(AF + 17)) := Real.rpow_nonneg hNg0.le _
  rcases le_or_gt C 0 with hC0 | hC0
  · have : C * V ^ a₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hV0.le _)
    nlinarith
  · have hVa : V ^ a₂ ≤ Ng ^ A2 :=
      (Real.rpow_le_rpow_of_exponent_le hV1 ha2).trans (Real.rpow_le_rpow hV0.le hVN hA2)
    have hK : C * V ^ a₂ ≤ Ng ^ (A2 + 1) := by
      calc C * V ^ a₂ ≤ Ng * Ng ^ A2 := mul_le_mul hCN hVa (by positivity) hNg0.le
        _ = Ng ^ (A2 + 1) := by rw [Real.rpow_add hNg0, Real.rpow_one, mul_comm]
    have he : Ng ^ (A2 + 1) * Ng ^ (-(AF + 17)) ≤ 1 / 32 := by
      rw [← Real.rpow_add hNg0]
      have h1 : Ng ^ (A2 + 1 + -(AF + 17)) ≤ Ng ^ (-((0 : ℝ) + 17)) :=
        Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
      exact h1.trans (runSpatial_epsSmall hN le_rfl)
    exact (mul_le_mul_of_nonneg_right hK hε0).trans he

omit [NeZero l] in
/-- On a mesh `N_g^{−(2A_F+36)}` with `v ≤ Δ` and `x² ≤ N_g`, both the time step `Δ` and the
step `√v x` in the potential are at most `N_g^{−(A_F+17)}`. -/
private theorem runSpatial_stepSmall {Ng AF Δ v x : ℝ} (hN : 1 ≤ Ng) (hAF : 0 ≤ AF)
    (hΔ : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hv : v ≤ Δ) (hx0 : 0 ≤ x)
    (hxN : x ^ 2 ≤ Ng) : Δ ≤ Ng ^ (-(AF + 17)) ∧ Real.sqrt v * x ≤ Ng ^ (-(AF + 17)) := by
  have hNg0 : 0 < Ng := by linarith
  refine ⟨hΔ.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)), ?_⟩
  have hε0 : 0 ≤ Ng ^ (-(AF + 17)) := Real.rpow_nonneg hNg0.le _
  refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) hx0) hε0 two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hv0]
  have h1 : v * x ^ 2 ≤ Ng ^ (-(2 * AF + 36)) * Ng :=
    mul_le_mul (hv.trans hΔ) hxN (sq_nonneg _) (Real.rpow_nonneg hNg0.le _)
  have h2 : Ng ^ (-(2 * AF + 36)) * Ng = Ng ^ (-(2 * AF + 35)) := by
    rw [show -(2 * AF + 35) = -(2 * AF + 36) + 1 by ring, Real.rpow_add hNg0, Real.rpow_one]
  have h3 : (Ng ^ (-(AF + 17))) ^ 2 = Ng ^ (-(2 * AF + 34)) := by
    rw [sq, ← Real.rpow_add hNg0]
    ring_nf
  rw [h3]
  exact (h1.trans h2.le).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))

omit [NeZero l] in
/-- Comparability under a change of the window and the scale: `κ′₋ℓ′ ≤ κ₋ℓ` and
`κ₊ℓ ≤ κ′₊ℓ′`. -/
private theorem runSpatial_comp_scale (G : CellGrid l) {κa κb κa' κb' ℓ ℓ' : ℝ}
    (ha : κa' * ℓ' ≤ κa * ℓ) (hb : κb * ℓ ≤ κb' * ℓ') (h : G.Comparable κa κb ℓ) :
    G.Comparable κa' κb' ℓ' := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), ArcComparable cz κa κb ℓ →
      ArcComparable cz κa' κb' ℓ' := by
    intro k cz hc i
    obtain ⟨a, len, h0, hl, hiff, hor, hle⟩ := hc i
    exact ⟨a, len, h0, hl, hiff, hor.imp_left ha.trans, hle.trans hb⟩
  exact ⟨key _ h.1, key _ h.2⟩

/-- Site masses within the factors `θ, Θ` give cell masses within the same factors. -/
private theorem runSpatial_cellMass_ratio (G : CellGrid l) {c c' : Site l → ℝ} {θ Θ : ℝ}
    (h : ∀ a, θ * c a ≤ c' a ∧ c' a ≤ Θ * c a) (I : Fin G.k₁ × Fin G.k₂) :
    θ * G.cellMass c I ≤ G.cellMass c' I ∧ G.cellMass c' I ≤ Θ * G.cellMass c I := by
  unfold CellGrid.cellMass
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun a _ => ?_ <;> split_ifs
  · exact (h a).1
  · simp
  · exact (h a).2
  · simp

/-- Between two nodes of a run the mass at a site changes by `e^{−(t−t′)}` times the square of
the ratio of `y`, since `h = γ²e^{−t}`. -/
private theorem runSpatial_mass_ratio {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ : 0 < r.γ) (ω : GridSpace (Site l) n Ωs)
    (j j' : ℕ) (a : Site l) (hy : 0 < (r.dat ω j').y a) :
    (r.dat ω j).mass a / (r.dat ω j').mass a =
      Real.exp (-(r.t j - r.t j')) * ((r.dat ω j).y a / (r.dat ω j').y a) ^ 2 := by
  have e1 : (r.dat ω j).mass a =
      r.γ * Real.exp (-r.t j) / (1 / r.γ) * (r.dat ω j).y a ^ 2 := rfl
  have e2 : (r.dat ω j').mass a =
      r.γ * Real.exp (-r.t j') / (1 / r.γ) * (r.dat ω j').y a ^ 2 := rfl
  have e3 : Real.exp (-(r.t j - r.t j')) = Real.exp (-r.t j) / Real.exp (-r.t j') := by
    rw [← Real.exp_sub]
    ring_nf
  rw [e1, e2, e3]
  have := Real.exp_pos (-r.t j')
  field_simp

/-- The moments of the node data at `ℓ_t = 𝔪e^{t/2}` are the moments `J_k` of the state. -/
private theorem runSpatial_jmom {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ : 0 < r.γ) (ω : GridSpace (Site l) n Ωs)
    (j k : ℕ) :
    (SpatialData.ofResp (r.dat ω j)).Jmom (ellAt (1 / r.γ) (r.t j)) k = (r.dat ω j).J k := by
  have hsqh : Real.sqrt (r.dat ω j).h = 1 / ellAt (1 / r.γ) (r.t j) :=
    empiricalStep_sqrt_h (r.H0 ω) r.E hγ _
  unfold SpatialData.Jmom RespData.J
  refine iSup_congr fun a => Finset.sum_congr rfl fun b _ => ?_
  simp only [SpatialData.ofResp, Matrix.of_apply, SpatialData.rho, RespData.rho, hsqh]
  ring

/-- One step of the run after a guarded node `j`: the next state lies in the root domain,
`log y` moves by at most `1/32` at every site, and the time step is at most `1/32` (the joint
caps of `log Im ν` and the continuation of the root on the product ball, against the mesh). -/
private theorem runSpatial_step (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng N0' D : ℝ)
      (ω : GridSpace (Site l) n Ωs) (j : ℕ),
      N0 ≤ Ng → GridSizes l r.γ r.g Ng r.x N0' AF D → |r.E| ≤ 4 → r.gp.q = q →
      BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2) → gridTime r.g n ≤ pVol l →
      (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      ((r.st ω (j + 1)).2, r.t (j + 1)) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
      (∀ a, |Real.log ((r.dat ω (j + 1)).y a) - Real.log ((r.dat ω j).y a)| ≤ 1 / 32) ∧
      0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ 1 / 32 := by
  obtain ⟨c₁, hc₁, a₀₁, a₂₁, C₁, hDS⟩ := derivCaps_state' q hq aH
  obtain ⟨c₂, hc₂, a₀₂, hRC⟩ := rootField_continuation' q hq.2 aH
  refine ⟨max a₀₁ 0 + max a₀₂ 0 + max a₂₁ 0 + 1, fun AF hAF => ?_⟩
  have hA1 : 0 ≤ max a₀₁ 0 := le_max_right _ _
  have hA2 : 0 ≤ max a₀₂ 0 := le_max_right _ _
  have hA3 : 0 ≤ max a₂₁ 0 := le_max_right _ _
  have hAF0 : 0 ≤ AF := by linarith
  refine ⟨max 32 (max (1 / c₁) (max (1 / c₂) C₁)), ?_⟩
  intro l _ n Ωs _ r Ng N0' D ω j hN hsz hE hq' hB hT hZ
  obtain ⟨hγ, hγ1, hγV, -, hlN, hmesh, hx1, -, hxN⟩ := hsz
  have hN32 : 32 ≤ Ng := (le_max_left _ _).trans hN
  have hc₁N : 1 / c₁ ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hc₂N : 1 / c₂ ≤ Ng :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hCN : C₁ ≤ Ng :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hΔ0 : 0 ≤ r.t (j + 1) - r.t j :=
    sub_nonneg.2 (chain_time_mono r.g (Nat.le_succ (r.k₀ + j)))
  have hΔ : r.t (j + 1) - r.t j ≤ Ng ^ (-(2 * AF + 36)) :=
    (empiricalStep_step_le_mesh r.g (r.k₀ + j)).trans hmesh
  obtain ⟨hv0, hv⟩ := empiricalStep_stepVar_le r.g hγ.le (r.k₀ + j)
  have hvΔ : r.g.stepVarN r.γ (r.k₀ + j) ≤ r.t (j + 1) - r.t j :=
    hv.trans (mul_le_of_le_one_left hΔ0 hγ1)
  obtain ⟨hΔε, hvε⟩ := runSpatial_stepSmall hNg1 hAF0 hΔ hv0 hvΔ (by linarith) hxN
  have hZε : ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ Ng ^ (-(AF + 17)) :=
    (frozenSeq_step_le r.g r.γ (r.guard ω) (by linarith) r.k₀ r.z₀ ω j).trans hvε
  have hsε : |r.t (j + 1) - r.t j| ≤ Ng ^ (-(AF + 17)) := by
    rw [abs_of_nonneg hΔ0]
    exact hΔε
  have hε32 := runSpatial_epsSmall hN32 hAF0
  obtain ⟨hdom, hRG, hcap⟩ := hZ
  have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
  have hsV : r.t j ≤ 1 + Real.log ((l : ℝ) ^ 2) := (i9_time_le_end r.g _).trans hT
  have hcp : CappedPt (r.H0 ω) r.E r.γ q ((l : ℝ) ^ 2) (r.st ω j).2 (r.t j) := by
    rw [← hq']
    exact ⟨hdom, hRG.1, hcap⟩
  have hpos : IsPositiveRoot (respHam' (r.H0 ω) (r.st ω j).2) r.E (remVar r.γ (r.t j))
      (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) := by
    have e : rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) = hdom.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true hdom)
    rw [e]
    exact hdom.choose_spec.choose_spec.1
  have hgr : IsGappedRoot (respHam' (r.H0 ω) (r.st ω j).2) r.E (remVar r.γ (r.t j)) q
      (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) := ⟨hpos, hq.1, hq.2, hcp.2.1⟩
  have hr₂ := runSpatial_radius hc₂ hc₂N hV1 hlN (a₀ := a₀₂) (AF := AF) (by linarith)
  have hr₁ := runSpatial_radius hc₁ hc₁N hV1 hlN (a₀ := a₀₁) (AF := AF) (by linarith)
  have hrd := (hRC l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) (r.st ω j).2 _ hB hE hγ hγ1 hV1 hγV
    le_rfl hs0 hsV hgr (fun a => hcap a) (r.st ω (j + 1)).2 (r.t (j + 1)) (hZε.trans hr₂)
    (hsε.trans hr₂)).1
  refine ⟨hrd, fun a => ?_, hΔ0, hΔε.trans hε32⟩
  have hJ := (hDS l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) (r.st ω j).2 hB hE hγ hγ1 hV1 hγV
    le_rfl hs0 hsV hcp a a).1
  have hlip := runSpatial_jointLip hJ hr₁ hZε hsε
  have hK := runSpatial_capSmall (a₂ := a₂₁) (AF := AF) hCN hV1 hlN hN32 (by linarith)
  exact hlip.trans hK

/-- The operator norm of a linear functional on `ℝ^{Λ}` with the sup norm is at most the sum of
its values on the coordinate vectors. -/
private theorem runSpatial_opNorm_le (L : (Site l → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ y, |L (Pi.single y 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound L (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    fun v => ?_
  have e := LinearMap.pi_apply_eq_sum_univ (L : (Site l → ℝ) →ₗ[ℝ] ℝ) v
  have e' : ∀ i : Site l, (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := fun i => by
    funext j
    simp [Pi.single_apply, eq_comm]
  simp only [ContinuousLinearMap.coe_coe, e'] at e
  rw [e, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [smul_eq_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs (v y)) ▸ norm_le_pi_norm v y) (abs_nonneg _)

end Helpers

/-- The track hypotheses of §6.1.3 along the run up to `τ ∧ σ`, `σ` the first band failure:
on `A`, at every node `k ≤ τ ∧ σ` of the run guard family, the basic data at `κ′` with masses
in `[m₋/4, 4m₊]`, the entrance forms `b, B` and moments `K 0`, `K 60`, and (6.1) at `η = 1/4`
up to `k`. -/
theorem run_trackHyp (qin εi Kf Cm ym ρ₀ b B κm κp aH : ℝ) (low : Finset ℕ) (K : ℕ → ℝ)
    (hym : 0 < ym) (hκ : 0 < κm ∧ κm ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16) (hb : 0 < b ∧ b ≤ B)
    (hlow : 0 ∈ low ∧ 60 ∈ low) (q J Ac KV K40 : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs)
      (Ng N0' D cvol i ei κm' κp' ηst : ℝ) (m : ℂ) (G : Spatial.CellGrid l)
      (Gs : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ → N0 ≤ Ng → cvol ≤ 1 / 2 → 0 < ηst → ηst ≤ 1 / 8 →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0' AF D cvol i m G
        Gs τ A →
      ∀ ω ∈ A, ∀ k ≤ min (τ ω) (firstBad (bandBad r ym Cm κm κp) n ω),
        (respTrack r.E r.γ r.g (runFam r.E r.γ q J Ac KV K40 r.g) r.x r.k₀ r.z₀ r.H0 ω).BasicHyp
          (1 / r.γ) (kapW κm) (kapE κp) (mloM1 ym κm / 4) (4 * mhiM1 ym Cm κm κp) b B (K 0)
          (K 60) k ∧
        (respTrack r.E r.γ r.g (runFam r.E r.γ q J Ac KV K40 r.g) r.x r.k₀ r.z₀ r.H0 ω).MassDrift
          (1 / 4) k :=
  by
  obtain ⟨-, -⟩ := hb
  have hmm := i9_masses ym Cm κm κp hym hκ.1
  have hw0 : 0 < kapW κm := lt_min hκ.1 (by norm_num)
  have hE4 : (4 : ℝ) ≤ kapE κp := le_max_right _ _
  have hge := egeo_pos (κp := κp) hym hκ.1
  obtain ⟨AFs, hstep⟩ := runSpatial_step q ⟨hq.1.le, hq.2⟩ aH
  refine ⟨AFs, fun AF hAF => ?_⟩
  obtain ⟨Ns, hs⟩ := hstep AF hAF
  refine ⟨Ns, ?_⟩
  rintro l _ n Ωs _ ⟨E, γ, gp, g, x, k₀, z₀, H0⟩ Ng N0' D cvol i ei κm' κp' ηst m G Gs τ A hgp hN
    hcv hη hη8 hCR ω hω k hk
  subst hgp
  set r : Run l n Ωs := ⟨E, γ, ⟨q, J, Ac, KV, K40⟩, g, x, k₀, z₀, H0⟩ with hr
  obtain ⟨⟨hsz, hE, hbase, hbm, hvol, ht0, -, hgn, -, -, -, halive, hwin, -, hent, hMP⟩,
    hei, -, -, -, hroot0⟩ := hCR
  have hγ : 0 < r.γ := hsz.1
  set σ := firstBad (bandBad r ym Cm κm κp) n ω with hσ
  have hkτ : k ≤ τ ω := hk.trans (min_le_left _ _)
  have hkσ : k ≤ σ := hk.trans (min_le_right _ _)
  have hone : ∀ j, j < τ ω → _ := fun j hj =>
    hs l n Ωs r Ng N0' D ω j hN hsz hE rfl (hbm ω) hgn (halive ω j hj).2
  have hdom : ∀ j ≤ τ ω, ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ := by
    intro j hj
    cases j with
    | zero =>
      change (r.z₀ ω, r.t 0) ∈ rootDomain' (r.H0 ω) r.E r.γ
      rw [ht0]
      exact hroot0 ω hω
    | succ j => exact (hone j (by omega)).1
  have hst : ∀ j ≤ τ ω, (∀ a, 0 < (r.dat ω j).mass a) ∧ 0 < (r.dat ω j).h ∧
      (∀ a, ∑ b, (r.dat ω j).P a b = 1) ∧ (∀ a b, 0 ≤ (r.dat ω j).D a b) ∧
      ∀ a b, (r.dat ω j).D a b = (r.dat ω j).D b a := fun j hj =>
    runSpatial_state (hbase.2 ω) hγ (hdom j hj)
  have hell : ∀ j, ellOf (r.dat ω j) = ellAt (1 / r.γ) (r.t j) := fun j =>
    empiricalLineRun_ellOf (r.H0 ω) r.E hγ _
  have hellnn : ∀ j, 0 ≤ ellAt (1 / r.γ) (r.t j) := fun j => by
    unfold ellAt
    positivity
  -- the mass change over one step: `log(c′/c) + Δ = 2 log(y′/y)`
  have hmstep : ∀ j, j < τ ω → ∀ a, |Real.log ((r.dat ω (j + 1)).mass a / (r.dat ω j).mass a) +
      (r.t (j + 1) - r.t j)| ≤ 1 / 16 := by
    intro j hj a
    have hy0 : 0 < (r.dat ω j).y a := i9_y_pos (hbase.2 ω) hγ (hdom j hj.le) a
    have hy1 : 0 < (r.dat ω (j + 1)).y a := i9_y_pos (hbase.2 ω) hγ (hdom (j + 1) hj) a
    have h := (hone j hj).2.1 a
    rw [runSpatial_mass_ratio r hγ ω (j + 1) j a hy0,
      Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos hy1 hy0) 2).ne', Real.log_exp,
      Real.log_pow, Real.log_div hy1.ne' hy0.ne']
    push_cast
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  -- one step multiplies the masses by a factor in `[1/2, 2]`
  have hratio : ∀ j, j < τ ω → ∀ a, 1 / 2 * (r.dat ω j).mass a ≤ (r.dat ω (j + 1)).mass a ∧
      (r.dat ω (j + 1)).mass a ≤ 2 * (r.dat ω j).mass a := by
    intro j hj a
    have hc0 := (hst j hj.le).1 a
    have hc1 := (hst (j + 1) hj).1 a
    have h := hmstep j hj a
    obtain ⟨hΔ0, hΔ1⟩ := (hone j hj).2.2
    have hu : -(1 / 8) ≤ Real.log ((r.dat ω (j + 1)).mass a / (r.dat ω j).mass a) ∧
        Real.log ((r.dat ω (j + 1)).mass a / (r.dat ω j).mass a) ≤ 1 / 16 := by
      rw [abs_le] at h
      constructor <;> linarith [h.1, h.2]
    have he : (r.dat ω (j + 1)).mass a / (r.dat ω j).mass a =
        Real.exp (Real.log ((r.dat ω (j + 1)).mass a / (r.dat ω j).mass a)) :=
      (Real.exp_log (div_pos hc1 hc0)).symm
    have hlo : 1 / 2 ≤ Real.exp (Real.log ((r.dat ω (j + 1)).mass a / (r.dat ω j).mass a)) := by
      have := Real.add_one_le_exp (Real.log ((r.dat ω (j + 1)).mass a / (r.dat ω j).mass a))
      linarith
    have hhi := runSpatial_exp_le_two (x := Real.log ((r.dat ω (j + 1)).mass a /
      (r.dat ω j).mass a)) (by linarith)
    rw [← he, le_div_iff₀ hc0] at hlo
    rw [← he, div_le_iff₀ hc0] at hhi
    constructor <;> linarith
  have hgood : ∀ j, j < σ → ¬ bandBad r ym Cm κm κp j ω := by
    intro j hj hb
    have hjn : j ≤ n := (hj.trans_le (firstBad_le _ n ω)).le
    have := (firstBad_le_iff _ n ω j).2 (Or.inr ⟨j, le_rfl, hjn, hb⟩)
    omega
  -- the cell masses at node `0` from the entrance (row M1)
  have hcell0 : ∀ G' : CellGrid l,
      G'.Comparable (kapW κm / 2) (2 * kapE κp) (ellOf (r.dat ω 0)) → ∀ I,
        mloM1 ym κm ≤ G'.cellMass (r.dat ω 0).mass I ∧
          G'.cellMass (r.dat ω 0).mass I ≤ mhiM1 ym Cm κm κp := by
    intro G' hG' I
    have hℓ1 : 1 ≤ ellOf (r.dat ω 0) := by
      rw [hell]
      exact i9_ell_one hγ hsz.2.1 (chain_time_nonneg _ _)
    exact cells_M1 ym Cm κm κp ρ₀ hym hκ hρ l (r.dat ω 0) m ei G' (hst 0 (Nat.zero_le _)).2.1
      hℓ1 (by rw [hell]; exact hwin ω 0 (Nat.zero_le _)) (hent ω hω).2.2.1.1
      (hent ω hω).2.2.1.2.1 (by linarith) (hent ω hω).2.2.1.2.2 hG' I
  -- the cell masses at every node `j ≤ τ ∧ σ` (rows Bar, M1)
  have hmass : ∀ j ≤ k, ∀ G' : CellGrid l,
      G'.Comparable (kapW κm) (kapE κp) (ellAt (1 / r.γ) (r.t j)) → ∀ I,
        mloM1 ym κm / 4 ≤ G'.cellMass (r.dat ω j).mass I ∧
          G'.cellMass (r.dat ω j).mass I ≤ 4 * mhiM1 ym Cm κm κp := by
    intro j hj G' hG' I
    cases j with
    | zero =>
      have hG'' : G'.Comparable (kapW κm / 2) (2 * kapE κp) (ellOf (r.dat ω 0)) := by
        rw [hell]
        exact i9_comp_mono G' (hellnn 0) (by linarith) (by linarith) hG'
      have h := hcell0 G' hG'' I
      constructor <;> linarith [hmm.1, hmm.2, h.1, h.2]
    | succ j =>
      have hjτ : j < τ ω := by omega
      have hnb := hgood j (by omega)
      obtain ⟨hΔ0, hΔ1⟩ := (hone j hjτ).2.2
      have hex : Real.exp ((r.t (j + 1) - r.t j) / 2) ≤ 2 := runSpatial_exp_le_two (by linarith)
      have hℓ : ellAt (1 / r.γ) (r.t (j + 1)) =
          ellAt (1 / r.γ) (r.t j) * Real.exp ((r.t (j + 1) - r.t j) / 2) := by
        unfold ellAt
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      have hex1 : 1 ≤ Real.exp ((r.t (j + 1) - r.t j) / 2) := Real.one_le_exp (by linarith)
      have hG'' : G'.Comparable (kapW κm / 2) (2 * kapE κp) (ellOf (r.dat ω j)) := by
        rw [hell]
        refine runSpatial_comp_scale G' ?_ ?_ hG'
        · rw [hℓ]
          have := mul_nonneg (mul_nonneg hw0.le (hellnn j))
            (by linarith : (0 : ℝ) ≤ Real.exp ((r.t (j + 1) - r.t j) / 2) - 1 / 2)
          nlinarith
        · rw [hℓ]
          have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ kapE κp) (hellnn j))
            (by linarith : (0 : ℝ) ≤ 2 - Real.exp ((r.t (j + 1) - r.t j) / 2))
          nlinarith
      have hb : ∀ I, mloM1 ym κm / 2 < G'.cellMass (r.dat ω j).mass I ∧
          G'.cellMass (r.dat ω j).mass I < 2 * mhiM1 ym Cm κm κp := by
        intro I
        by_contra hc
        refine hnb ⟨G', hG'', I, ?_⟩
        rw [not_and_or, not_lt, not_lt] at hc
        exact hc
      have hr := runSpatial_cellMass_ratio G' (hratio j hjτ) I
      have h := hb I
      constructor <;> linarith [hr.1, hr.2, h.1, h.2]
  set T := respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω with hT
  have hTd : ∀ j, T.dat j = SpatialData.ofResp (r.dat ω j) := fun _ => rfl
  have hTp : ∀ j, T.pre j = SpatialData.ofResp (r.dat ω j) := fun _ => rfl
  have hTs : ∀ j, T.s j = r.t j := fun _ => rfl
  refine ⟨⟨fun j hj => ?_, fun j hj G' hG' I => ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h := hst j (hj.trans hkτ)
    rw [hTd, hTp]
    exact ⟨i9_markov _ h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2,
      i9_markov _ h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  · rw [hTs] at hG'
    have h := hmass j hj G' hG' I
    rw [hTd, hTp]
    exact ⟨h.1, h.2, h.1, h.2⟩
  · rw [hTs]
    exact i9_ell_two hγ hvol hcv (chain_time_nonneg _ _)
  · rw [hTs]
    exact hwin ω k hkτ
  · refine ⟨G, ?_, fun f => ?_⟩
    · rw [hTs, ← hell]
      exact i9_comp_mono G (by rw [hell]; exact hellnn 0) (min_le_left _ _) (le_max_left _ _)
        (hent ω hω).2.2.2.1
    · rw [hTd, i9_lap_energy (r.dat ω 0) (hst 0 (Nat.zero_le _)).1 f]
      exact (hent ω hω).2.2.2.2.1 f
  · rw [hTd, hTs, runSpatial_jmom r hγ ω 0 0]
    exact (hent ω hω).2.2.2.2.2 0 hlow.1
  · rw [hTd, hTs, runSpatial_jmom r hγ ω 0 60]
    exact (hent ω hω).2.2.2.2.2 60 hlow.2
  · intro v u hvu huk _ a
    rw [hTp, hTd, hTs, hTs]
    change |Real.log ((r.dat ω u).mass a / (r.dat ω v).mass a) + (r.t u - r.t v)| ≤
      1 / 4 * (1 + (r.t u - r.t v))
    have hvu' : r.t v ≤ r.t u := chain_time_mono g (by omega)
    rcases Nat.lt_or_ge u (τ ω) with hu | hu
    · have h := hMP ω u hu v hvu.le a
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    · obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
      have hw : w < τ ω := by omega
      have h1 := hMP ω w hw v (by omega) a
      have h2 := hmstep w hw a
      have hcv := (hst v (by omega)).1 a
      have hcw := (hst w hw.le).1 a
      have hcu := (hst (w + 1) hw).1 a
      have htw : r.t v ≤ r.t w := chain_time_mono g (by omega)
      have htu : r.t w ≤ r.t (w + 1) := chain_time_mono g (by omega)
      have e : Real.log ((r.dat ω (w + 1)).mass a / (r.dat ω v).mass a) =
          Real.log ((r.dat ω (w + 1)).mass a / (r.dat ω w).mass a) +
            Real.log ((r.dat ω w).mass a / (r.dat ω v).mass a) := by
        rw [Real.log_div hcu.ne' hcv.ne', Real.log_div hcu.ne' hcw.ne',
          Real.log_div hcw.ne' hcv.ne']
        ring
      have hηw : ηst * (1 + (r.t w - r.t v)) ≤ 1 / 8 * (1 + (r.t (w + 1) - r.t v)) :=
        mul_le_mul hη8 (by linarith) (by linarith) (by norm_num)
      rw [e]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]


/-- (6.3) on the run guard family up to `τ ∧ σ` (`σ` the band stop), with the basic data
and (6.1) at `1/4` from `run_trackHyp`, the caps of `𝓛` from `derivCaps_lap` and the stopping
index of `τ ∧ σ` supplied: outside conditional probability `V^{−D}` the martingale bound with
`e = C_M(√(pγ) + pγ)` holds at every node `0 < t ≤ τ ∧ σ`. -/
theorem i9_compareEvent (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hym : 0 < ym) (hκ : 0 < κm ∧ κm ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16)
    (hb : 0 < b ∧ b ≤ B) (hlow : 0 ∈ low ∧ 60 ∈ low) (q J Ac KV K40 D : ℝ)
    (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac) (hD : 0 < D) :
    ∃ CM m₀ : ℝ, 0 < CM ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l]
      (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng N0' Dr cvol i ei ηst : ℝ) (m : ℂ) (G : Spatial.CellGrid l)
      (Gs : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      N0 ≤ Ng → m₀ ≤ 1 / r.γ → cvol ≤ 1 / 2 → 0 < ηst → ηst ≤ 1 / 8 →
      r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0' AF Dr cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ t, 0 < t ∧
        t ≤ min (τ ω) (firstBad (bandBad r ym Cm κm κp) n ω) ∧ ∃ w z,
        (respTrack r.E r.γ r.g (runFam r.E r.γ q J Ac KV K40 r.g) r.x r.k₀ r.z₀ r.H0 ω).Admissible
          t w ∧
        (respTrack r.E r.γ r.g (runFam r.E r.γ q J Ac KV K40 r.g) r.x r.k₀ r.z₀ r.H0 ω).Admissible
          t z ∧
        CM * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * r.γ) +
            (1 + Real.log ((l : ℝ) ^ 2)) * r.γ) *
          Real.sqrt ((respTrack r.E r.γ r.g (runFam r.E r.γ q J Ac KV K40 r.g) r.x r.k₀ r.z₀
              r.H0 ω).action t w *
            (respTrack r.E r.γ r.g (runFam r.E r.γ q J Ac KV K40 r.g) r.x r.k₀ r.z₀
              r.H0 ω).action t z) <
          |(respTrack r.E r.γ r.g (runFam r.E r.γ q J Ac KV K40 r.g) r.x r.k₀ r.z₀
              r.H0 ω).gridMart t w z|} D := by
  have hmm := i9_masses ym Cm κm κp hym hκ.1
  have hκ' : 0 < kapW κm ∧ kapW κm ≤ 1 / 4 ∧ 4 ≤ kapE κp :=
    ⟨lt_min hκ.1 (by norm_num), min_le_right _ _, le_max_right _ _⟩
  obtain ⟨CM, m₀, hCM, hSC⟩ := spatial_stoppedCompare_resp q J Ac KV K40 (kapW κm) (kapE κp)
    (mloM1 ym κm / 4) (4 * mhiM1 ym Cm κm κp) b B (K 0) (K 60) D ⟨hq.1.le, hq.2⟩ hJ hA hκ'
    ⟨by linarith [hmm.1], by linarith [hmm.1, hmm.2]⟩ hb hD
  obtain ⟨cL, hcL, a₀L, a₂L, CL, hDL⟩ := derivCaps_lap q ⟨hq.1.le, hq.2⟩ aH
  obtain ⟨AF8, hDC⟩ := flow_derivCap ⟨q, J, Ac, KV, K40⟩ aH cL a₀L a₂L CL hcL
  obtain ⟨AFg, hDG⟩ := derivCaps_grid cL a₀L a₂L CL hcL
  obtain ⟨AFt, htr⟩ := run_trackHyp qin εi Kf Cm ym ρ₀ b B κm κp aH low K hym hκ hρ hb hlow q J
    Ac KV K40 hq
  refine ⟨CM, m₀, hCM, max (max (AF8 + 13) AFt) (max 13 (AFg + 14)), fun AF hAF => ?_⟩
  have hA1 : AF8 + 13 ≤ AF := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hAF
  have hA2 : AFt ≤ AF := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hAF
  have hA3 : 13 ≤ AF := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hAF
  have hA4 : AFg + 14 ≤ AF := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hAF
  obtain ⟨N1, h1⟩ := hSC (AF - 13) (by linarith)
  obtain ⟨N2, h2⟩ := hDC (AF - 13) (by linarith)
  obtain ⟨N3, h3⟩ := htr AF hA2
  obtain ⟨N4, h4⟩ := hDG (AF - 14) (by linarith)
  refine ⟨max N1 (max N2 (max N3 N4)), ?_⟩
  rintro l _ n Ωs _ P _ ⟨E, γ, gp, g, x, k₀, z₀, H0⟩ Ng N0' Dr cvol i ei ηst m G Gs τ A hN hm₀
    hcv hη hη8 hgp hCR
  subst hgp
  set r : Run l n Ωs := ⟨E, γ, ⟨q, J, Ac, KV, K40⟩, g, x, k₀, z₀, H0⟩ with hr
  obtain ⟨⟨hsz, hE, hbase, hbm, -, -, -, hgn, hz, hAm, hstop, halive, -, -, -, -⟩, -, -, -, -, -⟩ :=
    id hCR
  obtain ⟨hγ, hγ1, hγV, -, hlN, hmesh, hx, -, hxN⟩ := id hsz
  obtain ⟨hNg1, -, htr4⟩ := i9_probeSizes hsz
  have hNg0 : 0 < Ng := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hJL := fun (H0' : Matrix (Site l) (Site l) ℂ) (s : ℝ) (Z : Site l → ℝ)
      (hB : BaseMat H0' aH ((l : ℝ) ^ 2)) (hs : 0 ≤ s) (hsp : s ≤ pVol l)
      (hcap : CappedPt H0' E γ q ((l : ℝ) ^ 2) Z s) =>
    hDL l H0' E γ ((l : ℝ) ^ 2) s Z hB hE hγ hγ1 hV1 hγV le_rfl hs hsp hcap
  have hDCr := fun (F : Matrix (Site l) (Site l) ℂ → ℝ → (Site l → ℝ) → ℝ) =>
    h2 l n Ωs r Ng Dr F
      (i9_sizesAF hsz ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) (by linarith))
      rfl hbm hgn
  have htrk := h3 l n Ωs r Ng N0' Dr cvol i ei κm' κp' ηst m G Gs τ A rfl
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))) hcv hη
    hη8 hCR
  have hσ : ∀ j, MeasurableSet[gridPast (k₀ + j)]
      {ω | min (τ ω) (firstBad (bandBad r ym Cm κm κp) n ω) ≤ j} := by
    intro j
    have e : {ω | min (τ ω) (firstBad (bandBad r ym Cm κm κp) n ω) ≤ j} =
        {ω | τ ω ≤ j} ∪ {ω | firstBad (bandBad r ym Cm κm κp) n ω ≤ j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, min_le_iff]
    rw [e]
    exact (hstop.1 j).union (firstBad_measurable _ gridPast_mono _ n k₀
      (fun j' => bandBad_measurable l r ym Cm κm κp hbase hz j') j)
  -- the time increment of the gradient of `𝓛_ab` on the guard (row B1)
  have hB1 : ∀ a b ω k, ∀ Z ∈ runFam E γ q J Ac KV K40 g (H0 ω) k,
      DifferentiableAt ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z ∧
      ‖fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g (k + 1))).Lap a b) Z -
          fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z‖ ≤
        Ng ^ (AF - 13) * (gridTime g (k + 1) - gridTime g k) := by
    intro a b ω k Z hZ
    have hcap : ∀ k', ∀ Z' ∈ runFam E γ q J Ac KV K40 g (H0 ω) k',
        JointCap (fun p => (fun s Z'' => (stateData' (H0 ω) E γ (Z'', s)).Lap a b) p.2 p.1) Z'
          (gridTime g k') (cL * ((l : ℝ) ^ 2) ^ (-a₀L)) (CL * ((l : ℝ) ^ 2) ^ a₂L) := by
      intro k' Z' hZ'
      have hs0 : 0 ≤ gridTime g k' := chain_time_nonneg g k'
      have hsp : gridTime g k' ≤ pVol l := (i9_time_le_end g k').trans hgn
      simpa only [Prod.mk.eta] using
        hJL (H0 ω) (gridTime g k') Z' (hbm ω) hs0 hsp ⟨hZ'.1, hZ'.2.1.1, hZ'.2.2⟩ a b
    have hmesh' : g.MeshCond Ng (2 * (AF - 14) + 10) :=
      hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
    obtain ⟨-, -, -, h4y, h5⟩ := h4 l n g γ Ng x (runFam E γ q J Ac KV K40 g (H0 ω))
      (fun s Z'' => (stateData' (H0 ω) E γ (Z'', s)).Lap a b) hγ hγ1
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))) hlN
      hmesh' hxN hcap k Z hZ
    have hΔ0 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
      sub_nonneg.2 (chain_time_mono g (Nat.le_succ k))
    refine ⟨(h5 Z (Metric.mem_closedBall_self le_rfl)).1.differentiableAt (by norm_num), ?_⟩
    refine (runSpatial_opNorm_le _).trans ?_
    have hsum : ∑ y : Site l, |(fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ
        (Z', gridTime g (k + 1))).Lap a b) Z - fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ
          (Z', gridTime g k)).Lap a b) Z) (Pi.single y 1)| ≤
        ∑ _y : Site l, Ng ^ (AF - 14) * (gridTime g (k + 1) - gridTime g k) :=
      Finset.sum_le_sum fun y _ => by
        rw [sub_apply]
        exact h4y y
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, empiricalLineRun_card]
    have e : Ng ^ (AF - 13) = Ng * Ng ^ (AF - 14) := by
      rw [show AF - 13 = 1 + (AF - 14) by ring, Real.rpow_add hNg0, Real.rpow_one]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlN (by positivity)) hΔ0
  exact h1 l E γ n Ωs P g Ng x k₀ z₀ H0 (runFam E γ q J Ac KV K40 g)
    (fun ω => min (τ ω) (firstBad (bandBad r ym Cm κm κp) n ω)) A hγ hγ1 hm₀ hγV
    ((le_max_left _ _).trans hN) hlN
    (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))) hx
    ((i9_truncCap_mono _ _ hNg1 (by linarith)).trans htr4) hxN hz hbase.1 hbase.2
    (fun k => stopRun_guard_measurable E γ hγ q J Ac KV K40 ((l : ℝ) ^ 2) 40 g k)
    (fun _ _ => subset_rfl) (i9_logV g k₀ hgn) hσ
    (fun ω => (Nat.add_le_add_left (min_le_left _ _) _).trans (hstop.2 ω))
    (fun ω j hj => halive ω j (lt_of_lt_of_le hj (min_le_left _ _))) hAm
    (fun ω hω => (htrk ω hω _ le_rfl).1) (fun ω hω => (htrk ω hω _ le_rfl).2)
    (fun a b => hDCr (fun H s Z => (stateData' H E γ (Z, s)).Lap a b)
      fun H0' s Z hB hs hsp hcap => by
        simpa only [Prod.mk.eta] using hJL H0' s Z hB hs hsp hcap a b)
    hB1


/-- (9.1) along the run on every grid comparable at `(κ′₋, κ′₊)`: at nodes `t > 0` from
`spatial_stoppedCompare_resp` up to `τ ∧ σ` and `spatial_formEquiv` (no returns, `η = 1/4`,
`d₀ = 1`); at `t = 0` from the entrance forms and `spatial_changeGrid`; the cell masses from
`run_emp` at `e_geo` keep `σ` after every alive node `≤ τ`. -/
theorem run_form (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hym : 0 < ym) (hκ : 0 < κm ∧ κm ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16)
    (hb : 0 < b ∧ b ≤ B) (hlow : 0 ∈ low ∧ 60 ∈ low) :
    RunForm' qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K := by
  have hmm := i9_masses ym Cm κm κp hym hκ.1
  have hκ' : 0 < kapW κm ∧ kapW κm ≤ 1 / 4 ∧ 4 ≤ kapE κp :=
    ⟨lt_min hκ.1 (by norm_num), min_le_right _ _, le_max_right _ _⟩
  have hWm : kapW κm ≤ κm := min_le_left _ _
  have hEp : κp ≤ kapE κp := le_max_left _ _
  obtain ⟨bFE, BFE, η₀, Λ₀, hbFE, -, -, hΛ₀, hFE⟩ := spatial_formEquiv (kapW κm) (kapE κp)
    (mloM1 ym κm / 4) (4 * mhiM1 ym Cm κm κp) b B (K 0) (K 60) 1 hκ'
    ⟨by linarith [hmm.1], by linarith [hmm.1, hmm.2]⟩ hb one_pos
  obtain ⟨Cch, hCch, hCG⟩ := spatial_changeGrid (kapW κm / 2) (2 * kapE κp) (mloM1 ym κm)
    (mhiM1 ym Cm κm κp) ⟨by linarith [hκ'.1], by linarith [hκ'.1, hκ'.2.1, hκ'.2.2]⟩ hmm
  refine ⟨min bFE (b / Cch), max (max BFE (B * Cch)) (min bFE (b / Cch)),
    lt_min hbFE (div_pos hb.1 hCch), le_max_right _ _, ?_⟩
  intro q J Ac KV K40 ηst D hq0 hq1 hJ hA hη hη8 hD
  have hge := egeo_pos (κp := κp) hym hκ.1
  obtain ⟨CM, m₀, hCM, AFc, hCmp⟩ := i9_compareEvent qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp'
    low K hym hκ hρ hb hlow q J Ac KV K40 (D + 2) ⟨hq0, hq1⟩ hJ hA (by linarith)
  obtain ⟨cvE, hcvE, AFe, hEm⟩ := run_emp qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K hρ q J
    Ac KV K40 ηst (D + 2) (egeo ym κm κp) hq0 hq1 hJ hA hη hη8 (by linarith) hge
  obtain ⟨AFr, hroot⟩ := i9_rootDom ⟨q, J, Ac, KV, K40⟩ hq1 hq0.le aH
  obtain ⟨AFt, htr⟩ := run_trackHyp qin εi Kf Cm ym ρ₀ b B κm κp aH low K hym hκ hρ hb hlow q J
    Ac KV K40 ⟨hq0, hq1⟩
  have hM0 : 0 < max m₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc0 : 0 < min (min cvE ((1 / (4 * CM + 4)) ^ 2)) (min (1 / 2) (1 / max m₀ 1)) :=
    lt_min (lt_min hcvE (by positivity)) (lt_min (by norm_num) (by positivity))
  refine ⟨min (min cvE ((1 / (4 * CM + 4)) ^ 2)) (min (1 / 2) (1 / max m₀ 1)), hc0,
    max (max AFc AFe) (max (max AFr AFt) (D + 2)), fun AF hAF => ?_⟩
  have hA1 : AFc ≤ AF := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hAF
  have hA2 : AFe ≤ AF := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hAF
  have hA3 : AFr ≤ AF :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hAF
  have hA4 : AFt ≤ AF :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hAF
  have hA5 : D + 2 ≤ AF := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hAF
  obtain ⟨N1, h1⟩ := hCmp AF hA1
  obtain ⟨N2, h2⟩ := hEm AF hA2
  obtain ⟨N3, h3⟩ := hroot AF hA3
  obtain ⟨N4, h4⟩ := htr AF hA4
  refine ⟨max (max N1 N2) (max N3 N4), ?_⟩
  rintro l _ n Ωs _ P _ ⟨E, γ, gp, g, x, k₀, z₀, H0⟩ Ng i ei m G Gs τ A hgp hCR
  subst hgp
  set r : Run l n Ωs := ⟨E, γ, ⟨q, J, Ac, KV, K40⟩, g, x, k₀, z₀, H0⟩ with hr
  set cvol := min (min cvE ((1 / (4 * CM + 4)) ^ 2)) (min (1 / 2) (1 / max m₀ 1)) with hcvol
  obtain ⟨⟨hsz, hE, -, hbm, hvol, ht0, hi0, hgn, -, -, hstop, halive, hwin, -, hent, -⟩, hei,
    hk1, hk2, hk3, hroot0⟩ := id hCR
  have hN := hsz.2.2.2.1
  obtain ⟨hγ, hγ1, -, -, hlN, hmesh, -, -, -⟩ := id hsz
  obtain ⟨hNg1, -, -⟩ := i9_probeSizes hsz
  have hNi : N1 ≤ Ng ∧ N2 ≤ Ng ∧ N3 ≤ Ng ∧ N4 ≤ Ng :=
    ⟨(le_trans (le_max_left _ _) (le_max_left _ _)).trans hN,
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN,
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN,
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hN⟩
  have hm₀ : m₀ ≤ 1 / γ := i9_m0 hγ hvol ((min_le_right _ _).trans (min_le_right _ _))
  have hcv12 : cvol ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e1 := h1 l n Ωs P r Ng _ D cvol i ei ηst m G Gs τ A hNi.1 hm₀ hcv12 hη hη8 rfl hCR
  have e2 := h2 l n Ωs P r Ng i ei m G Gs τ A rfl hei
    (i9_contRun_mod hCR hNi.2.1 (by linarith) (by linarith)
      ((min_le_left _ _).trans (min_le_left _ _)))
  have hrd := h3 l n Ωs r Ng D A (i9_sizesAF hsz hNi.2.2.1 le_rfl) hE rfl hbm
    (by rw [ht0]; exact hi0) hgn (fun ω hω => by rw [ht0]; exact hroot0 ω hω)
  have htrk := h4 l n Ωs r Ng _ D cvol i ei κm' κp' ηst m G Gs τ A rfl hNi.2.2.2 hcv12 hη hη8
    hCR
  have hw0 : 0 < kapW κm := hκ'.1
  -- row M1 on the grids comparable at `κ″`
  have hM1 : ∀ ω ∈ A, ∀ j ≤ τ ω, (r.st ω j).1 = true →
      EmpErr (r.dat ω j) m ρ₀ (egeo ym κm κp) → ∀ G' : Spatial.CellGrid l,
        G'.Comparable (kapW κm / 2) (2 * kapE κp) (ellOf (r.dat ω j)) → ∀ I,
          mloM1 ym κm ≤ G'.cellMass (r.dat ω j).mass I ∧
            G'.cellMass (r.dat ω j).mass I ≤ mhiM1 ym Cm κm κp := by
    intro ω hω j hj hal hem G' hG' I
    have hst := runSpatial_state (hbm ω).1 hγ (hrd ω hω j hal)
    have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / γ) (r.t j) :=
      empiricalLineRun_ellOf (H0 ω) E hγ _
    have hℓ1 : 1 ≤ ellOf (r.dat ω j) := by
      rw [hell]
      exact i9_ell_one hγ hγ1 (chain_time_nonneg g _)
    exact cells_M1 ym Cm κm κp ρ₀ hym hκ hρ l (r.dat ω j) m (egeo ym κm κp) G' hst.2.1 hℓ1
      (by rw [hell]; exact hwin ω j hj) (hent ω hω).2.2.1.1 (hent ω hω).2.2.1.2.1 le_rfl hem hG'
      I
  -- nodes `0 < j ≤ τ`: (6.3) up to `τ ∧ σ`, `run_trackHyp`, `spatial_formEquiv`
  have hnode : ∀ ω ∈ A,
      (¬ ∃ t, 0 < t ∧ t ≤ min (τ ω) (firstBad (bandBad r ym Cm κm κp) n ω) ∧ ∃ w z,
        (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).Admissible t w ∧
        (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).Admissible t z ∧
        CM * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) +
            (1 + Real.log ((l : ℝ) ^ 2)) * γ) *
          Real.sqrt ((respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).action t w *
            (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).action t z) <
          |(respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).gridMart t w z|) →
      (∀ j ≤ τ ω, (r.st ω j).1 = true → EmpErr (r.dat ω j) m ρ₀ (egeo ym κm κp)) →
      ∀ j ≤ τ ω, (r.st ω j).1 = true → 0 < j → ∀ G' : Spatial.CellGrid l,
        G'.Comparable κm' κp' (ellOf (r.dat ω j)) →
          FormBounds (r.dat ω j) G' (min bFE (b / Cch))
            (max (max BFE (B * Cch)) (min bFE (b / Cch))) := by
    intro ω hω hgood hemp j hj hal hj0 G' hG'
    have hjσ : j ≤ min (τ ω) (firstBad (bandBad r ym Cm κm κp) n ω) :=
      i9_le_band (bandBad r ym Cm κm κp) ω hj (hstop.2 ω) fun j' hj' hbad => by
        obtain ⟨G'', hG'', I, hI⟩ := hbad
        have hal' := (halive ω j' (lt_of_lt_of_le hj' hj)).1
        have hMj := hM1 ω hω j' (hj'.le.trans hj) hal' (hemp j' (hj'.le.trans hj) hal') G''
          hG'' I
        rcases hI with h | h
        · linarith [hMj.1, hmm.1]
        · linarith [hMj.2, hmm.1, hmm.2]
    have htk := htrk ω hω j hjσ
    have hX0 : 0 ≤ (1 + Real.log ((l : ℝ) ^ 2)) * γ := by
      have h := hvol
      unfold pVol at h
      have hp : 0 ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
        have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
        have := Real.log_nonneg (one_le_pow₀ (n := 2) hl1)
        linarith
      positivity
    have hXc : (1 + Real.log ((l : ℝ) ^ 2)) * γ ≤ cvol := by
      have h := hvol
      unfold pVol at h
      rwa [le_div_iff₀ hγ] at h
    have he12 : CM * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) +
        (1 + Real.log ((l : ℝ) ^ 2)) * γ) ≤ 1 / 2 := by
      have := i9_small hCM.le hX0 one_pos le_rfl
        (hXc.trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith
    have hcmp := i9_compare_of_good (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω)
      rfl _ _ j _ le_rfl hjσ hgood
    have hτn : k₀ + τ ω ≤ n := hstop.2 ω
    have hlt : ∀ j' < j, k₀ + j' < n := fun j' hj' => by omega
    have hFEj := hFE l (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω) (1 / γ)
      (1 / 4) 0 _ (fun _ => 0) j (fun _ _ => rfl) hj0 (fun j' hj' => (i9_step g (hlt j' hj')).1)
      (fun j' hj' => (i9_step g (hlt j' hj')).2.trans
        (hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))))
      htk.1 (by norm_num) (Or.inr ⟨rfl, le_rfl⟩) htk.2 le_rfl hΛ₀.le
      ⟨fun j' hj' => by simp [respTrack] at hj', fun j' hj' => by simp [respTrack] at hj',
        by simp [respTrack]⟩
      (mul_nonneg hCM.le (add_nonneg (Real.sqrt_nonneg _) hX0)) he12 hcmp
    have hst := runSpatial_state (hbm ω).1 hγ (hrd ω hω j hal)
    have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / γ) (r.t j) :=
      empiricalLineRun_ellOf (H0 ω) E hγ _
    have hG'κ :
        G'.Comparable (kapW κm) (kapE κp) (Spatial.ellAt (1 / γ) (gridTime g (k₀ + j))) := by
      have h := i9_comp_mono G' (by rw [hell]; exact (i9_ell_one hγ hγ1
        (chain_time_nonneg g _)).trans' zero_le_one) hk1 hk3 hG'
      rwa [hell] at h
    refine i9_fb_mono (fun a => (hst.1 a).le) (fun f => ?_) (min_le_left _ _)
      ((le_max_left _ _).trans (le_max_left _ _))
    have h2 : (SpatialData.ofResp (r.dat ω j)).energy f = lapForm (r.dat ω j) f :=
      i9_lap_energy _ hst.1 f
    exact ⟨(hFEj G' hG'κ f).1.trans h2.le, h2.symm.le.trans (hFEj G' hG'κ f).2⟩
  -- node `0`: the entrance forms and `spatial_changeGrid`
  have hnode0 : ∀ ω ∈ A, ∀ G' : Spatial.CellGrid l, G'.Comparable κm' κp' (ellOf (r.dat ω 0)) →
      FormBounds (r.dat ω 0) G' (min bFE (b / Cch))
        (max (max BFE (B * Cch)) (min bFE (b / Cch))) := by
    intro ω hω G' hG'
    have hem0 : EmpErr (r.dat ω 0) m ρ₀ (egeo ym κm κp) :=
      i9_empErr_mono (hent ω hω).2.2.1.2.2 (by linarith)
    have hst := runSpatial_state (hbm ω).1 hγ (hrd ω hω 0 rfl)
    have hell : ellOf (r.dat ω 0) = Spatial.ellAt (1 / γ) (r.t 0) :=
      empiricalLineRun_ellOf (H0 ω) E hγ _
    have hℓ1 : 1 ≤ ellOf (r.dat ω 0) := by
      rw [hell]
      exact i9_ell_one hγ hγ1 (chain_time_nonneg g _)
    have hGκ : G.Comparable (kapW κm / 2) (2 * kapE κp) (ellOf (r.dat ω 0)) :=
      i9_comp_mono G (κa := κm) (κb := κp) (by linarith) (by linarith [hWm])
        (by linarith [hEp, hκ'.2.2]) (hent ω hω).2.2.2.1
    have hG'κ : G'.Comparable (kapW κm / 2) (2 * kapE κp) (ellOf (r.dat ω 0)) :=
      i9_comp_mono G' (κa := κm') (κb := κp') (by linarith) (by linarith) (by linarith [hκ'.2.2])
        hG'
    have hMG := hM1 ω hω 0 (Nat.zero_le _) rfl hem0 G hGκ
    have hMG' := hM1 ω hω 0 (Nat.zero_le _) rfl hem0 G' hG'κ
    have hfb := (hent ω hω).2.2.2.2.1
    refine i9_fb_mono (fun a => (hst.1 a).le) (fun f => ?_) (min_le_right _ _)
      ((le_max_right _ _).trans (le_max_left _ _))
    have c1 := (hCG l (r.dat ω 0).mass (ellOf (r.dat ω 0)) G' G hst.1 hℓ1 hG'κ hGκ hMG' hMG f).1
    have c2 := (hCG l (r.dat ω 0).mass (ellOf (r.dat ω 0)) G G' hst.1 hℓ1 hGκ hG'κ hMG hMG' f).1
    constructor
    · calc b / Cch * G'.form (r.dat ω 0).mass f
          ≤ b / Cch * (Cch * G.form (r.dat ω 0).mass f) :=
            mul_le_mul_of_nonneg_left c1 (div_pos hb.1 hCch).le
        _ = b * G.form (r.dat ω 0).mass f := by field_simp
        _ ≤ lapForm (r.dat ω 0) f := (hfb f).1
    · calc lapForm (r.dat ω 0) f ≤ B * G.form (r.dat ω 0).mass f := (hfb f).2
        _ ≤ B * (Cch * G'.form (r.dat ω 0).mass f) :=
            mul_le_mul_of_nonneg_left c2 (by linarith [hb.1, hb.2])
        _ = B * Cch * G'.form (r.dat ω 0).mass f := by ring
  -- outside the events of (6.3) and (9.2) at `D + 2`, the bounds hold at every alive node
  refine runSpatial_union3 e1 e2 e2 fun ω hω hbad => ?_
  by_contra hno
  have n1 := fun h => hno (Or.inl h)
  have n2 := fun h => hno (Or.inr (Or.inl h))
  obtain ⟨j, hj, hal, hfail⟩ := hbad
  refine hfail fun G' hG' => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact hnode0 ω hω G' hG'
  · exact hnode ω hω n1 (fun j' hj' hal' => by_contra fun hc => n2 ⟨j', hj', hal', hc⟩) j hj
      hal hj0 G' hG'

/-- (9.7) along the run at `1/24` on a finite list `W`: at nodes `t > 0` from
`spatial_compact_resp` at each `w ∈ W`, with (6.3) at `e ≤ min(1/2, e₀(W))` and (6.1) at
`η ≤ η₀(W)` up to `τ ∧ σ`; at `t = 0` from `flow_compactInit` at the entrance moments `K 0`,
`K 60` and the mass cap of the cell masses (`massCap_of_cells`). -/
theorem run_compact (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hym : 0 < ym) (hκ : 0 < κm ∧ κm ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16)
    (hb : 0 < b ∧ b ≤ B) (hlow : 0 ∈ low ∧ 60 ∈ low) :
    RunCompact' qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K := by
  have hmm := i9_masses ym Cm κm κp hym hκ.1
  have hκ' : 0 < kapW κm ∧ kapW κm ≤ 1 / 4 ∧ 4 ≤ kapE κp :=
    ⟨lt_min hκ.1 (by norm_num), min_le_right _ _, le_max_right _ _⟩
  obtain ⟨Cξ, hCξ, hCS⟩ := spatial_compact_resp (kapW κm) (kapE κp) (mloM1 ym κm / 4)
    (4 * mhiM1 ym Cm κm κp) b B (K 0) (K 60) 1 (1 / 24) hκ'
    ⟨by linarith [hmm.1], by linarith [hmm.1, hmm.2]⟩ hb one_pos (by norm_num)
  choose Rs e₀ η₀ Λ₀ he₀ hη₀ hΛ₀ hCSw using hCS
  have hCI := fun (w : ℝ) (hw : 0 < w) => flow_compactInit (kapW κm / 2) (2 * kapE κp)
    (mloM1 ym κm) (mhiM1 ym Cm κm κp) (K 0) (K 60)
    ((2 / (kapW κm / 2) + 2) ^ 2 * mhiM1 ym Cm κm κp)
    ⟨by linarith [hκ'.1], by linarith [hκ'.1, hκ'.2.1, hκ'.2.2]⟩ hmm (1 / 24) w (by norm_num) hw
  choose Ci Ri hCi hRi hCIw using hCI
  refine ⟨max Cξ (Ci 1 one_pos),
    fun w => if h : 0 < w then max (max (Rs w h) (Ri w h)) 1 else 1,
    lt_of_lt_of_le hCξ (le_max_left _ _), fun w => ?_, ?_⟩
  · by_cases h : 0 < w
    · simp only [h, ↓reduceDIte]
      exact le_max_right _ _
    · simp only [h, ↓reduceDIte, le_refl]
  intro q J Ac KV K40 ηst D hq0 hq1 hJ hA hη hη8 hD W hW
  have hge := egeo_pos (κp := κp) hym hκ.1
  obtain ⟨he0W, he0Wle⟩ := i9_inv_sum W (fun w => if h : 0 < w then e₀ w h else 1)
    (fun w hw => by simp only [hW w hw, ↓reduceDIte]; exact he₀ w (hW w hw))
  obtain ⟨hη0W, hη0Wle⟩ := i9_inv_sum W (fun w => if h : 0 < w then η₀ w h else 1)
    (fun w hw => by simp only [hW w hw, ↓reduceDIte]; exact hη₀ w (hW w hw))
  set eW := 1 / (1 + ∑ v ∈ W, 1 / (fun w => if h : 0 < w then e₀ w h else 1) v) with heW
  set ηW := 1 / (1 + ∑ v ∈ W, 1 / (fun w => if h : 0 < w then η₀ w h else 1) v) with hηW
  obtain ⟨CM, m₀, hCM, AFc, hCmp⟩ := i9_compareEvent qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp'
    low K hym hκ hρ hb hlow q J Ac KV K40 (D + 2) ⟨hq0, hq1⟩ hJ hA (by linarith)
  obtain ⟨CY, hCY, AFm, hMa⟩ := i9_massEvent qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K q J
    Ac KV K40 (D + 2) ⟨hq0, hq1⟩ hJ hA (by linarith)
  obtain ⟨cvE, hcvE, AFe, hEm⟩ := run_emp qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K hρ q J
    Ac KV K40 ηst (D + 2) (egeo ym κm κp) hq0 hq1 hJ hA hη hη8 (by linarith) hge
  obtain ⟨AFr, hroot⟩ := i9_rootDom ⟨q, J, Ac, KV, K40⟩ hq1 hq0.le aH
  obtain ⟨AFt, htr⟩ := run_trackHyp qin εi Kf Cm ym ρ₀ b B κm κp aH low K hym hκ hρ hb hlow q J
    Ac KV K40 ⟨hq0, hq1⟩
  have hM0 : 0 < max m₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcW : 0 < min 1 eW := lt_min one_pos he0W
  have hc0 : 0 < min (min cvE ((min 1 eW / (4 * CM + 4)) ^ 2))
      (min (min (1 / 2) (1 / max m₀ 1)) ((ηW / (4 * CY * J + 1)) ^ 2)) :=
    lt_min (lt_min hcvE (by positivity)) (lt_min (lt_min (by norm_num) (by positivity))
      (pow_pos (div_pos hη0W (by positivity)) 2))
  refine ⟨_, hc0, max (max (max AFc AFm) AFe) (max (max AFr AFt) (D + 2)), fun AF hAF => ?_⟩
  have hA1 : AFc ≤ AF := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hAF
  have hA2 : AFm ≤ AF := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hAF
  have hA3 : AFe ≤ AF := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hAF
  have hA4 : AFr ≤ AF := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hAF
  have hA5 : AFt ≤ AF := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hAF
  have hA6 : D + 2 ≤ AF := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hAF
  obtain ⟨N1, h1⟩ := hCmp AF hA1
  obtain ⟨N2, h2⟩ := hMa AF hA2
  obtain ⟨N3, h3⟩ := hEm AF hA3
  obtain ⟨N4, h4⟩ := hroot AF hA4
  obtain ⟨N5, h5⟩ := htr AF hA5
  refine ⟨max (max N1 N2) (max N3 (max N4 N5)), ?_⟩
  rintro l _ n Ωs _ P _ ⟨E, γ, gp, g, x, k₀, z₀, H0⟩ Ng i ei m G Gs τ A hgp hCR
  subst hgp
  set r : Run l n Ωs := ⟨E, γ, ⟨q, J, Ac, KV, K40⟩, g, x, k₀, z₀, H0⟩ with hr
  set cvol := min (min cvE ((min 1 eW / (4 * CM + 4)) ^ 2))
    (min (min (1 / 2) (1 / max m₀ 1)) ((ηW / (4 * CY * J + 1)) ^ 2)) with hcvol
  obtain ⟨⟨hsz, hE, -, hbm, hvol, ht0, hi0, hgn, -, -, hstop, halive, hwin, hGs, hent, -⟩, hei,
    hk1, hk2, hk3, hroot0⟩ := id hCR
  have hN := hsz.2.2.2.1
  obtain ⟨hγ, hγ1, -, -, hlN, hmesh, -, -, -⟩ := id hsz
  obtain ⟨hNg1, -, -⟩ := i9_probeSizes hsz
  have hNi : N1 ≤ Ng ∧ N2 ≤ Ng ∧ N3 ≤ Ng ∧ N4 ≤ Ng ∧ N5 ≤ Ng :=
    ⟨(le_trans (le_max_left _ _) (le_max_left _ _)).trans hN,
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN,
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN,
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans hN,
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)).trans hN⟩
  have hm₀ : m₀ ≤ 1 / γ :=
    i9_m0 hγ hvol ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hcv12 : cvol ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e1 := h1 l n Ωs P r Ng _ D cvol i ei ηst m G Gs τ A hNi.1 hm₀ hcv12 hη hη8 rfl hCR
  have e2 := h2 l n Ωs P r Ng _ D cvol i ei ηst m G Gs τ A hNi.2.1 rfl hCR
  have e3 := h3 l n Ωs P r Ng i ei m G Gs τ A rfl hei
    (i9_contRun_mod hCR hNi.2.2.1 (by linarith) (by linarith)
      ((min_le_left _ _).trans (min_le_left _ _)))
  have hrd := h4 l n Ωs r Ng D A (i9_sizesAF hsz hNi.2.2.2.1 le_rfl) hE rfl hbm
    (by rw [ht0]; exact hi0) hgn (fun ω hω => by rw [ht0]; exact hroot0 ω hω)
  have htrk := h5 l n Ωs r Ng _ D cvol i ei κm' κp' ηst m G Gs τ A rfl hNi.2.2.2.2 hcv12 hη hη8
    hCR
  have hw0 : 0 < kapW κm := hκ'.1
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hp1 : 1 ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
    have := Real.log_nonneg (one_le_pow₀ (n := 2) hl1)
    linarith
  have hXc : (1 + Real.log ((l : ℝ) ^ 2)) * γ ≤ cvol := by
    have h := hvol
    unfold pVol at h
    rwa [le_div_iff₀ hγ] at h
  have hX0 : 0 ≤ (1 + Real.log ((l : ℝ) ^ 2)) * γ := by positivity
  -- rows Cmp and Mη
  have he : CM * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) +
      (1 + Real.log ((l : ℝ) ^ 2)) * γ) ≤ min 1 eW / 2 :=
    i9_small hCM.le hX0 hcW (min_le_left _ _)
      (hXc.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hηb : 2 * CY * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * γ) + J * Real.sqrt γ) ≤
      ηW := i9_small2 hCY.le hJ hγ.le hp1 hη0W.le
    (hXc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- row M1 on the grids comparable at `κ″`
  have hM1 : ∀ ω ∈ A, ∀ j ≤ τ ω, (r.st ω j).1 = true →
      EmpErr (r.dat ω j) m ρ₀ (egeo ym κm κp) → ∀ G' : Spatial.CellGrid l,
        G'.Comparable (kapW κm / 2) (2 * kapE κp) (ellOf (r.dat ω j)) → ∀ I,
          mloM1 ym κm ≤ G'.cellMass (r.dat ω j).mass I ∧
            G'.cellMass (r.dat ω j).mass I ≤ mhiM1 ym Cm κm κp := by
    intro ω hω j hj hal hem G' hG' I
    have hst := runSpatial_state (hbm ω).1 hγ (hrd ω hω j hal)
    have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / γ) (r.t j) :=
      empiricalLineRun_ellOf (H0 ω) E hγ _
    have hℓ1 : 1 ≤ ellOf (r.dat ω j) := by
      rw [hell]
      exact i9_ell_one hγ hγ1 (chain_time_nonneg g _)
    exact cells_M1 ym Cm κm κp ρ₀ hym hκ hρ l (r.dat ω j) m (egeo ym κm κp) G' hst.2.1 hℓ1
      (by rw [hell]; exact hwin ω j hj) (hent ω hω).2.2.1.1 (hent ω hω).2.2.1.2.1 le_rfl hem hG'
      I
  -- the grids `Gs j` at `κ′` and `κ″`
  have hGsκ : ∀ ω j, (Gs j).Comparable (kapW κm) (kapE κp) (ellOf (r.dat ω j)) := by
    intro ω j
    have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / γ) (r.t j) :=
      empiricalLineRun_ellOf (H0 ω) E hγ _
    rw [hell]
    exact i9_comp_mono (Gs j) (κa := κm') (κb := κp')
      ((i9_ell_one hγ hγ1 (chain_time_nonneg g _)).trans' zero_le_one) hk1 hk3 (hGs j)
  -- nodes `0 < j ≤ τ`: (6.3), (6.1), `run_trackHyp`, `spatial_compact_resp` at each `w ∈ W`
  have hnode : ∀ ω ∈ A,
      (¬ ∃ t, 0 < t ∧ t ≤ min (τ ω) (firstBad (bandBad r ym Cm κm κp) n ω) ∧ ∃ w z,
        (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).Admissible t w ∧
        (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).Admissible t z ∧
        CM * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) +
            (1 + Real.log ((l : ℝ) ^ 2)) * γ) *
          Real.sqrt ((respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).action t w *
            (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).action t z) <
          |(respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).gridMart t w z|) →
      (¬ ∃ i' j' : ℕ, i' ≤ j' ∧ j' ≤ τ ω ∧ (r.st ω j').1 = true ∧
        ¬ MassPair (r.dat ω i') (r.dat ω j') (r.t i') (r.t j')
          (2 * CY * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * γ) + J * Real.sqrt γ))) →
      (∀ j ≤ τ ω, (r.st ω j).1 = true → EmpErr (r.dat ω j) m ρ₀ (egeo ym κm κp)) →
      ∀ j ≤ τ ω, (r.st ω j).1 = true → 0 < j → ∀ w ∈ W,
        Compact (r.dat ω j) (Gs j) (1 / 24) (max Cξ (Ci 1 one_pos)) w
          (if h : 0 < w then max (max (Rs w h) (Ri w h)) 1 else 1) := by
    intro ω hω hgood hmass hemp j hj hal hj0 w hw
    have hw0' := hW w hw
    have hjσ : j ≤ min (τ ω) (firstBad (bandBad r ym Cm κm κp) n ω) :=
      i9_le_band (bandBad r ym Cm κm κp) ω hj (hstop.2 ω) fun j' hj' hbad => by
        obtain ⟨G'', hG'', I, hI⟩ := hbad
        have hal' := (halive ω j' (lt_of_lt_of_le hj' hj)).1
        have hMj := hM1 ω hω j' (hj'.le.trans hj) hal' (hemp j' (hj'.le.trans hj) hal') G''
          hG'' I
        rcases hI with h | h
        · linarith [hMj.1, hmm.1]
        · linarith [hMj.2, hmm.1, hmm.2]
    have htk := htrk ω hω j hjσ
    have hcmp := i9_compare_of_good (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω)
      rfl _ _ j _ le_rfl hjσ hgood
    have hτn : k₀ + τ ω ≤ n := hstop.2 ω
    have hlt : ∀ j' < j, k₀ + j' < n := fun j' hj' => by omega
    push Not at hmass
    have hMD : (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω).MassDrift
        (2 * CY * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * γ) + J * Real.sqrt γ)) j := by
      intro v u hvu huj _ a
      have halu : (r.st ω u).1 = true := by
        rcases lt_or_eq_of_le huj with h | h
        · exact (halive ω u (lt_of_lt_of_le h hj)).1
        · rw [h]
          exact hal
      exact hmass v u hvu.le (huj.trans hj) halu a
    have he0 : e₀ w hw0' = (fun w => if h : 0 < w then e₀ w h else 1) w := by
      simp only [hw0', ↓reduceDIte]
    have hη0 : η₀ w hw0' = (fun w => if h : 0 < w then η₀ w h else 1) w := by
      simp only [hw0', ↓reduceDIte]
    have hst := runSpatial_state (hbm ω).1 hγ (hrd ω hω j hal)
    have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / γ) (r.t j) :=
      empiricalLineRun_ellOf (H0 ω) E hγ _
    have hC := hCSw w hw0' l (respTrack E γ g (runFam E γ q J Ac KV K40 g) x k₀ z₀ H0 ω) (1 / γ)
      _ 0 _ (fun _ => 0) j (fun _ _ => rfl) hj0 (fun j' hj' => (i9_step g (hlt j' hj')).1)
      (fun j' hj' => (i9_step g (hlt j' hj')).2.trans
        (hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))))
      htk.1 (by positivity) (hηb.trans (hη0 ▸ hη0Wle w hw)) hMD le_rfl (hΛ₀ w hw0').le
      ⟨fun j' hj' => by simp [respTrack] at hj', fun j' hj' => by simp [respTrack] at hj',
        by simp [respTrack]⟩
      (mul_nonneg hCM.le (add_nonneg (Real.sqrt_nonneg _) hX0))
      (he.trans ((div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans
        (by have := he0Wle w hw; simp only [hw0', ↓reduceDIte] at this; linarith [he0W])))
      hcmp (r.dat ω j) rfl hst.2.1 hell (Gs j) (hGsκ ω j)
    refine i9_compact_mono hC (le_max_left _ _) ?_
    simp only [hw0', ↓reduceDIte]
    exact (le_max_left _ _).trans (le_max_left _ _)
  -- node `0`: `flow_compactInit` at the entrance
  have hnode0 : ∀ ω ∈ A, ∀ w ∈ W,
      Compact (r.dat ω 0) (Gs 0) (1 / 24) (max Cξ (Ci 1 one_pos)) w
        (if h : 0 < w then max (max (Rs w h) (Ri w h)) 1 else 1) := by
    intro ω hω w hw
    have hw0' := hW w hw
    have hem0 : EmpErr (r.dat ω 0) m ρ₀ (egeo ym κm κp) :=
      i9_empErr_mono (hent ω hω).2.2.1.2.2 (by linarith)
    have hst := runSpatial_state (hbm ω).1 hγ (hrd ω hω 0 rfl)
    have hell : ellOf (r.dat ω 0) = Spatial.ellAt (1 / γ) (r.t 0) :=
      empiricalLineRun_ellOf (H0 ω) E hγ _
    have hℓ1 : 1 ≤ ellOf (r.dat ω 0) := by
      rw [hell]
      exact i9_ell_one hγ hγ1 (chain_time_nonneg g _)
    have hG0 : (Gs 0).Comparable (kapW κm / 2) (2 * kapE κp) (ellOf (r.dat ω 0)) :=
      i9_comp_mono (Gs 0) (κa := kapW κm) (κb := kapE κp) (by linarith) (by linarith)
        (by linarith [hκ'.2.2]) (hGsκ ω 0)
    have hMG := hM1 ω hω 0 (Nat.zero_le _) rfl hem0 (Gs 0) hG0
    have hcap := massCap_of_cells (kapW κm / 2) (2 * kapE κp) (mhiM1 ym Cm κm κp)
      ⟨by linarith, by linarith [hκ'.2.1, hκ'.2.2]⟩ (by linarith [hmm.1, hmm.2]) l (r.dat ω 0)
      (Gs 0) hst.1 hst.2.1 hℓ1 hG0 (fun I => (hMG I).2)
    have hJ0 := (hent ω hω).2.2.2.2.2 0 hlow.1
    have hJ60 := (hent ω hω).2.2.2.2.2 60 hlow.2
    have hc1 := hCIw 1 one_pos l (r.dat ω 0) (Gs 0) hst.1 hst.2.2.1 hst.2.2.2.2 hℓ1 hG0 hMG hcap
      hJ0 hJ60
    have hcw := hCIw w hw0' l (r.dat ω 0) (Gs 0) hst.1 hst.2.2.1 hst.2.2.2.2 hℓ1 hG0 hMG hcap
      hJ0 hJ60
    refine i9_compact_mono (C := Ci 1 one_pos) (R := Ri w hw0') ⟨hc1.1, hcw.2⟩
      (le_max_right _ _) ?_
    simp only [hw0', ↓reduceDIte]
    exact (le_max_right _ _).trans (le_max_left _ _)
  -- outside the events of (6.3), (6.1) and (9.2) at `D + 2`, (9.7) holds on `W`
  refine runSpatial_union3 e1 e2 e3 fun ω hω hbad => ?_
  by_contra hno
  have n1 := fun h => hno (Or.inl h)
  have n2 := fun h => hno (Or.inr (Or.inl h))
  have n3 := fun h => hno (Or.inr (Or.inr h))
  obtain ⟨j, hj, hal, hfail⟩ := hbad
  refine hfail fun w hw => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact hnode0 ω hω w hw
  · exact hnode ω hω n1 n2 (fun j' hj' hal' => by_contra fun hc => n3 ⟨j', hj', hal', hc⟩) j
      hj hal hj0 w hw

/-- (6.21) along the run with one constant for all orders, from `spatial_shell_resp` at `κ′` at
every alive node, with (9.1) (`run_form` at `κ′`) and the cell masses (`run_emp` at `e_geo`) on
every `κ′`-grid at the node. -/
theorem run_shell (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hym : 0 < ym) (hκ : 0 < κm ∧ κm ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16)
    (hb : 0 < b ∧ b ≤ B) (hlow : 0 ∈ low ∧ 60 ∈ low) :
    RunShell' qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K := by
  have hmm := i9_masses ym Cm κm κp hym hκ.1
  have hκ' : 0 < kapW κm ∧ kapW κm ≤ 1 / 4 ∧ 4 ≤ kapE κp :=
    ⟨lt_min hκ.1 (by norm_num), min_le_right _ _, le_max_right _ _⟩
  obtain ⟨bf, Bf, hbf, hBf, hF⟩ :=
    run_form qin εi Kf Cm ym ρ₀ b B κm κp aH (kapW κm) (kapE κp) low K hym hκ hρ hb hlow
  obtain ⟨C, hC, hSh⟩ := spatial_shell_resp (kapW κm) (kapE κp) (mloM1 ym κm)
    (mhiM1 ym Cm κm κp) bf Bf hκ' hmm ⟨hbf, hBf⟩
  refine ⟨fun _ => C, fun _ => hC, ?_⟩
  intro q J Ac KV K40 ηst D hq0 hq1 hJ hA hη hη8 hD
  have hge := egeo_pos (κp := κp) hym hκ.1
  obtain ⟨cvF, hcvF, AFf, hFm⟩ := hF q J Ac KV K40 ηst (D + 2) hq0 hq1 hJ hA hη hη8
    (by linarith)
  obtain ⟨cvE, hcvE, AFe, hEm⟩ := run_emp qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' low K hρ q J
    Ac KV K40 ηst (D + 2) (egeo ym κm κp) hq0 hq1 hJ hA hη hη8 (by linarith) hge
  obtain ⟨AFr, hroot⟩ := i9_rootDom ⟨q, J, Ac, KV, K40⟩ hq1 hq0.le aH
  refine ⟨min (min cvF cvE) (1 / 2), lt_min (lt_min hcvF hcvE) (by norm_num),
    max (max AFf AFe) (max AFr (D + 2)), fun AF hAF => ?_⟩
  have hA1 : AFf ≤ AF := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hAF
  have hA2 : AFe ≤ AF := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hAF
  have hA3 : AFr ≤ AF := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hAF
  have hA4 : D + 2 ≤ AF := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hAF
  obtain ⟨N1, h1⟩ := hFm AF hA1
  obtain ⟨N2, h2⟩ := hEm AF hA2
  obtain ⟨N3, h3⟩ := hroot AF hA3
  refine ⟨max N1 (max N2 N3), fun l _ n Ωs _ P _ r Ng i ei m G Gs τ A hgp hCR => ?_⟩
  obtain ⟨⟨hsz, hE, -, hbm, hvol, ht0, hi0, hgn, -, -, -, -, hwin, -, hent, -⟩, hei, hk1, hk2,
    hk3, hroot0⟩ := id hCR
  have hN := hsz.2.2.2.1
  have e1 := h1 l n Ωs P r Ng i ei m G Gs τ A hgp
    (i9_contRun_widen (i9_contRun_mod hCR ((le_max_left _ _).trans hN) (by linarith)
      (by linarith) ((min_le_left _ _).trans (min_le_left _ _))))
  have e2 := h2 l n Ωs P r Ng i ei m G Gs τ A hgp hei
    (i9_contRun_mod hCR ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) (by linarith)
      (by linarith) ((min_le_left _ _).trans (min_le_right _ _)))
  have hrd := h3 l n Ωs r Ng D A (i9_sizesAF hsz ((le_max_right _ _).trans
    ((le_max_right _ _).trans hN)) le_rfl) hE hgp hbm (by rw [ht0]; exact hi0) hgn
    (fun ω hω => by rw [ht0]; exact hroot0 ω hω)
  have hw0 : 0 < kapW κm := hκ'.1
  have hnode : ∀ ω ∈ A,
      (∀ j ≤ τ ω, (r.st ω j).1 = true → ∀ G' : Spatial.CellGrid l,
        G'.Comparable (kapW κm) (kapE κp) (ellOf (r.dat ω j)) → FormBounds (r.dat ω j) G' bf Bf) →
      (∀ j ≤ τ ω, (r.st ω j).1 = true → EmpErr (r.dat ω j) m ρ₀ (egeo ym κm κp)) →
      ∀ j ≤ τ ω, (r.st ω j).1 = true → ∀ (j' : ℕ) (K' : ℝ), 0 < K' →
        (r.dat ω j).J j' ≤ K' → Shell (r.dat ω j) C j' K' := by
    intro ω hω hform hemp j hj hal j' K' hK' hJK
    have hst := runSpatial_state (hbm ω).1 hsz.1 (hrd ω hω j hal)
    have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) :=
      empiricalLineRun_ellOf (r.H0 ω) r.E hsz.1 _
    have hℓ1 : 1 ≤ ellOf (r.dat ω j) := by
      rw [hell]
      exact i9_ell_one hsz.1 hsz.2.1 (chain_time_nonneg r.g _)
    refine hSh l (r.dat ω j) hst.2.1
      (i9_markov (r.dat ω j) hst.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2)
      (by rw [hell]; exact i9_ell_two hsz.1 hvol (min_le_right _ _) (chain_time_nonneg r.g _))
      (by rw [hell]; exact hwin ω j hj) (fun G' hG' => ⟨fun I => ?_, hform j hj hal G' hG'⟩) j' K'
      hK'.le hJK
    exact cells_M1 ym Cm κm κp ρ₀ hym hκ hρ l (r.dat ω j) m (egeo ym κm κp) G' hst.2.1 hℓ1
      (by rw [hell]; exact hwin ω j hj) (hent ω hω).2.2.1.1 (hent ω hω).2.2.1.2.1 le_rfl
      (hemp j hj hal) (i9_comp_mono G' (κa := kapW κm) (κb := kapE κp) (by linarith)
        (by linarith) (by linarith [hκ'.2.2]) hG') I
  -- outside the events of (9.1) and (9.2) at `D + 2`, (6.21) holds at every alive node
  refine runSpatial_union3 e1 e2 e2 fun ω hω hbad => ?_
  by_contra hno
  have n1 := fun h => hno (Or.inl h)
  have n2 := fun h => hno (Or.inr (Or.inl h))
  obtain ⟨j, hj, hal, hfail⟩ := hbad
  exact hfail (hnode ω hω (fun j' hj' hal' => by_contra fun hc => n1 ⟨j', hj', hal', hc⟩)
    (fun j' hj' hal' => by_contra fun hc => n2 ⟨j', hj', hal', hc⟩) j hj hal)

end Anderson2D.Flow
