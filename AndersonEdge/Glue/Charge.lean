module

public import AndersonEdge.Glue.Assign

/-!
# The charges of the tiles

(25.2) [eq:G96] for every deterministic set of tiles, and the maximum of the charges.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Assign

noncomputable section

namespace AndersonEdge

/-- (25.2) [eq:G96] for nonnegative charges `BA` of the tiles `σ`: for every deterministic set `S`
the exponential moment with the rate `a₁ = 1/16` on the event that all charges of `S` are positive
is at most `u^{−D₁|S|}`. -/
def TileMoment {Ω σ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (BA : Ω → σ → ℝ) (D₁ u : ℝ) :
    Prop :=
  (∀ ω a, 0 ≤ BA ω a) ∧ (∀ a, Measurable fun ω => BA ω a) ∧ ∀ S : Finset σ,
    ∫⁻ ω in {ω | ∀ a ∈ S, 0 < BA ω a}, ENNReal.ofReal (Real.exp (1 / 16 * ∑ a ∈ S, BA ω a)) ∂μ ≤
      ENNReal.ofReal ((u ^ (-D₁)) ^ S.card)

/-- The constant `C_a = 16(a + 13)` of the maximal charge, after (25.2) [eq:G96]. -/
def chargeMax (aT : ℝ) : ℝ := 16 * (aT + 13)

variable {L k np n : ℕ} [NeZero L] [NeZero np] {Ωs : Fin (n + 1) → Type}
  [∀ i, MeasurableSpace (Ωs i)] {κ : Type}

/-- (25.2) [eq:G96] from the conditional moments of the positions: one witness stage for every tile
of `S`, conditioning backwards over the ordered endpoints, at most `N_s` stages for a tile. No
independence of the accepted proposals is used. -/
theorem tile_moment {Ω σ : Type} [MeasurableSpace Ω] [Fintype σ] [DecidableEq σ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {mm Ns : ℕ} {b : Fin mm → Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : PosMoment μ b ε) (pos : Fin mm → σ)
    (hN : ∀ a, (Finset.univ.filter fun i => pos i = a).card ≤ Ns) (BA : Ω → σ → ℝ)
    (hB : ∀ ω a, 0 ≤ BA ω a) (hBm : ∀ a, Measurable fun ω => BA ω a)
    (hb : ∀ ω a, BA ω a ≤ ∑ i ∈ Finset.univ.filter fun i => pos i = a, b i ω) {D₁ u : ℝ}
    (hu : Ns * ε * (1 + ε) ^ Ns ≤ u ^ (-D₁)) : TileMoment μ BA D₁ u := by
  refine ⟨hB, hBm, fun S => ?_⟩
  obtain ⟨ℱ, X, hmono, hle, hmeas, hX, hmom⟩ := h
  have h1 := position_moment μ mm ℱ hmono hle X (fun i ω => (hX i ω).1) hmeas ε hε hmom pos Ns hN S
  have hY : ∀ ω a, BA ω a ≤ ∑ i ∈ Finset.univ.filter fun i => pos i = a, X i ω := fun ω a =>
    (hb ω a).trans (Finset.sum_le_sum fun i _ => (hX i ω).2)
  have hsub : {ω | ∀ a ∈ S, 0 < BA ω a} ⊆
      {ω | ∀ a ∈ S, 0 < ∑ i ∈ Finset.univ.filter fun i => pos i = a, X i ω} :=
    fun ω hω a ha => (hω a ha).trans_le (hY ω a)
  refine (lintegral_mono_set hsub).trans ?_
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hY ω a) (by norm_num)))).trans ?_
  refine h1.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ hu _))
  positivity

/-- The charges of the assignment satisfy (25.2) [eq:G96] at every power `D₁`, for `H = C_H log u`
with `C_H = 2^{20}(D₁ + 1)`, and they are functions of the past of `s_w`. -/
theorem glue_charge {F : Fr n} {A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty}
    (P : ∀ i, Measure (Ωs i)) [∀ i, IsProbabilityMeasure (P i)] {H D₁ u : ℝ}
    (hm : ∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable[gridPast (F.k F.N)] fun ω => A.G ω i)
    (hk : StrictMono F.k)
    (hu : (F.N + 1 : ℕ) * epsM H 0 * (1 + epsM H 0) ^ (F.N + 1) ≤ u ^ (-D₁))
    (e : Fin ((F.N + 1) * (k * k)) ≃ Fin (F.N + 1) × Tl k)
    (h : PosMoment (gridMeasure P) (fun i ω => tcost L k (A.dv F natD ω (e i).1) (e i).2)
      (epsM H 0)) :
    TileMoment (gridMeasure (ι := Site L) P) (tileCharge F A) D₁ u ∧
      ∀ a, Measurable[gridPast (F.k F.N)] fun ω => tileCharge F A ω a := by
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := run_grid_prob P
  have hε : 0 ≤ epsM H 0 := by
    unfold epsM Host.costConst
    positivity
  have hB : ∀ ω a, 0 ≤ tileCharge F A ω a := fun ω a => by
    unfold tileCharge tcost
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmeas : ∀ a, Measurable[gridPast (F.k F.N)] fun ω => tileCharge F A ω a := by
    intro a
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
    have hnat : ∀ i : Fin n, (i : ℕ) < F.k F.N →
        Measurable fun ω : GridSpace (Site L) n Ωs => natD ω i := fun i hi =>
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))
    -- an endpoint up to node `k_N` reads only draws of the past
    have hend : ∀ G : GridSpace (Site L) n Ωs → Fin n → Site L → ℝ,
        (∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable fun ω => G ω i) →
        ∀ j ≤ F.N, Measurable fun ω => F.stEnd j (G ω) := by
      intro G hG j hj
      obtain ⟨G', hG'⟩ : ∃ G' : GridSpace (Site L) n Ωs → Fin n → Site L → ℝ,
          G' = fun ω (i : Fin n) => if (i : ℕ) < F.k F.N then G ω i else 0 := ⟨_, rfl⟩
      have hm' : Measurable G' := by
        rw [hG']
        refine Measurable.of_eval fun i => ?_
        by_cases hi : (i : ℕ) < F.k F.N
        · simp only [hi, ite_true]
          exact hG i hi
        · simp only [hi, ite_false]
          exact measurable_const
      have e1 : (fun ω => F.stEnd j (G ω)) = fun ω => F.stEnd j (G' ω) := by
        funext ω x
        refine run_stEnd_congr F j fun i _ hi => ?_
        have hi' : (i : ℕ) < F.k F.N := hi.trans_le (hk.monotone hj)
        simp only [hG', hi', ite_true]
      rw [e1]
      exact (run_stEnd_meas F j).comp hm'
    unfold tileCharge
    refine Finset.measurable_sum _ fun j hj => (run_tcost_meas a).comp ?_
    have hj' : j ≤ F.N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact (hend natD hnat j hj').sub (hend A.G hm j hj')
  have hfib : ∀ a : Tl k, (Finset.univ.filter fun i => (e i).2 = a) =
      Finset.univ.image fun j : Fin (F.N + 1) => e.symm (j, a) := by
    intro a
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨(e i).1, by rw [← hi, Prod.mk.eta, e.symm_apply_apply]⟩
    · rintro ⟨j, rfl⟩
      rw [e.apply_symm_apply]
  have hinj : ∀ a : Tl k, Function.Injective fun j : Fin (F.N + 1) => e.symm (j, a) :=
    fun a j j' hj => (Prod.ext_iff.1 (e.symm.injective hj)).1
  refine ⟨tile_moment (gridMeasure P) hε h (fun i => (e i).2) (Ns := F.N + 1) (fun a => ?_)
    (tileCharge F A) hB (fun a => (hmeas a).mono (gridPast_le _) le_rfl) (fun ω a => ?_) hu, hmeas⟩
  · rw [hfib, Finset.card_image_of_injective _ (hinj a), Finset.card_univ, Fintype.card_fin]
  · rw [hfib, Finset.sum_image (hinj a).injOn]
    simp only [Equiv.apply_symm_apply]
    unfold tileCharge
    rw [Fin.sum_univ_eq_sum_range (fun j => tcost L k (A.dv F natD ω j) a)]

/-- The maximum of the charges, after (25.2) [eq:G96]: with at most `e^{12T}` tiles it is at most
`C_aT`, `C_a = 16(a + 13)`, outside an event of probability `e^{−(a+1)T}`. -/
theorem charge_max {Ω σ : Type} [MeasurableSpace Ω] [Fintype σ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {BA : Ω → σ → ℝ} {D₁ u aT T : ℝ} (hD : 0 < D₁) (hu : 1 ≤ u)
    (ha : 0 < aT) (hT : 1 ≤ T) (h : TileMoment μ BA D₁ u)
    (hσ : (Fintype.card σ : ℝ) ≤ Real.exp (12 * T)) :
    μ {ω | ∃ a, chargeMax aT * T < BA ω a} ≤ ENNReal.ofReal (Real.exp (-((aT + 1) * T))) := by
  obtain ⟨-, hBm, hS⟩ := h
  have hC : 0 < chargeMax aT * T := by
    unfold chargeMax
    exact mul_pos (by linarith) (by linarith)
  have hone : ∀ a, μ {ω | chargeMax aT * T < BA ω a} ≤
      ENNReal.ofReal (Real.exp (-((aT + 13) * T))) := by
    intro a
    have h1 := hS {a}
    simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton, Finset.card_singleton,
      pow_one] at h1
    have h2 : ∫⁻ ω in {ω | 0 < BA ω a}, ENNReal.ofReal (Real.exp (1 / 16 * BA ω a)) ∂μ ≤ 1 :=
      h1.trans (ENNReal.ofReal_le_one.2
        (Real.rpow_le_one_of_one_le_of_nonpos hu (neg_nonpos.2 hD.le)))
    have h3 := (mul_meas_ge_le_lintegral₀ (μ := μ.restrict {ω | 0 < BA ω a})
      (f := fun ω => ENNReal.ofReal (Real.exp (1 / 16 * BA ω a)))
      (Real.measurable_exp.comp ((hBm a).const_mul _)).ennreal_ofReal.aemeasurable
      (ENNReal.ofReal (Real.exp ((aT + 13) * T)))).trans h2
    have h4 : μ {ω | chargeMax aT * T < BA ω a} ≤ μ.restrict {ω | 0 < BA ω a}
        {ω | ENNReal.ofReal (Real.exp ((aT + 13) * T)) ≤
          ENNReal.ofReal (Real.exp (1 / 16 * BA ω a))} := by
      refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_restrict_apply _ _)
      have hω' : chargeMax aT * T < BA ω a := hω
      refine ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_), hC.trans hω'⟩
      unfold chargeMax at hω'
      linarith
    refine h4.trans ?_
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ENNReal.le_inv_iff_mul_le,
      mul_comm]
    exact h3
  rw [Set.ofPred_exists]
  refine (measure_iUnion_fintype_le μ _).trans ((Finset.sum_le_sum fun a _ => hone a).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hσ (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (le_of_eq (by ring))

end AndersonEdge
