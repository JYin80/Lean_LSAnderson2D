module

public import Anderson2D.Unif.UniformEst

/-!
# The comparison hypothesis along the legs

The comparison bound of the legs at every return reached before the joint stop, on the
returns where the incoming trace has the uniform estimates: the one-step comparison at a return
is the deterministic step of the return on the cyclic relabelling of its grid, with jump error
`C·2r·γ`, and the error sum over the returns is at most `C·2·Σ r_i·γ`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

/-- (6.14) is monotone in its error: `e ≤ e'` and (6.14) with error `e` up to node `k` give
(6.14) with error `e'` up to node `k`. -/
theorem uniform_compareHyp_mono {l : ℕ} [NeZero l] (Tr : Spatial.Track l) {e e' : ℝ} {k : ℕ}
    (he : e ≤ e') (h : Tr.CompareHyp e k) : Tr.CompareHyp e' k :=
  fun t ht htk w z hw hz =>
    (h t ht htk w z hw hz).trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))

/-- The return times of §18.2 grow: with `T₁ > 0` and `R_*T_i ≤ T_{i+1}`, `R_* ≥ 2`, for
`1 ≤ i < J`, one has `T₁ ≤ T_b` and `2T_a ≤ T_b` for `1 ≤ a < b ≤ J`. -/
private theorem ucmp_grow (T : ℕ → ℝ) (J : ℕ) (Rs : ℝ) (hRs : 2 ≤ Rs) (h1 : 0 < T 1)
    (hstep : ∀ i, 1 ≤ i → i < J → Rs * T i ≤ T (i + 1)) :
    (∀ b, 1 ≤ b → b ≤ J → T 1 ≤ T b) ∧ (∀ a b, 1 ≤ a → a + 1 ≤ b → b ≤ J → 2 * T a ≤ T b) := by
  have hA : ∀ b, 1 ≤ b → b ≤ J → T 1 ≤ T b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b hb ih =>
      intro hbJ
      have h := hstep b hb (by omega)
      have h' := ih (by omega)
      have h0 : 0 ≤ T b := by linarith
      have := mul_le_mul_of_nonneg_right hRs h0
      linarith
  refine ⟨hA, fun a b ha hab hbJ => ?_⟩
  induction b, hab using Nat.le_induction with
  | base =>
    have h := hstep a ha (by omega)
    have h0 : 0 ≤ T a := by have := hA a ha (by omega); linarith
    have := mul_le_mul_of_nonneg_right hRs h0
    linarith
  | succ b hb ih =>
    have h := hstep b (by omega) (by omega)
    have h' := ih (by omega)
    have h0 : 0 ≤ T b := by have := hA b (by omega) (by omega); linarith
    have := mul_le_mul_of_nonneg_right hRs h0
    linarith

/-- The scalar rows of the step at a return of time `t` (§18.2 [re:uniform]), with `𝔪 = 1/γ`,
`log 𝔪 ≤ t_w`, `C₁(1 + t_w) ≤ t ≤ p/100`, `L ≥ 2` and `C₁ ≥ max(4000·max(c_K, 1), C_log,
4 log κ₊)`: `C_log log(e𝔪) ≤ t`, `κ₊ℓ_t ≤ e^t`, the charge inequality with `K = 𝔪^{max(c_K,1)}`,
and `ℓ_t ≤ L`, where `ℓ_t = 𝔪e^{t/2}`. -/
private theorem ucmp_rows (l : ℕ) [NeZero l] (γ tw t C1 Clog κp cK τ αret : ℝ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (htw : Real.log (1 / γ) ≤ tw)
    (hC1 : max (4000 * max cK 1) (max Clog (4 * Real.log κp)) ≤ C1) (ht : C1 * (1 + tw) ≤ t)
    (htp : t ≤ pVol l / 100) (hl : 2 ≤ (l : ℝ)) (hκp : 4 ≤ κp) (hτ : 0 < τ)
    (hτb : τ ≤ 1 / 40000) (hα : 0 < αret) (hατ : αret ≤ τ / 10 ^ 5) :
    Clog * Real.log (Real.exp 1 * (1 / γ)) ≤ t ∧ κp * Spatial.ellAt (1 / γ) t ≤ Real.exp t ∧
    Real.exp (-(1 / 200 * t)) * ((1 / γ) ^ max cK 1 + ((1 / γ) ^ max cK 1) ^ 2 *
          Real.exp (5 * τ * t)) ^ 2 *
        ((1 / γ) ^ max cK 1 * Real.exp (αret * t) + Real.exp (-(1 / 200 * t))) ≤ 1 ∧
    Spatial.ellAt (1 / γ) t ≤ l := by
  have ha : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  have ha0 : 0 < 1 / γ := by positivity
  have hL0 : 0 ≤ Real.log (1 / γ) := Real.log_nonneg ha
  have htw0 : 0 ≤ tw := hL0.trans htw
  have hc1 : (1 : ℝ) ≤ max cK 1 := le_max_right _ _
  have hCa : 4000 * max cK 1 ≤ C1 := (le_max_left _ _).trans hC1
  have hCb : Clog ≤ C1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hC1
  have hCc : 4 * Real.log κp ≤ C1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hC1
  have hC4000 : 4000 ≤ C1 := by linarith
  have hC0 : 0 ≤ C1 := by linarith
  have hexp : C1 * (1 + tw) = C1 + C1 * tw := by ring
  have hCtw : C1 * Real.log (1 / γ) ≤ C1 * tw := mul_le_mul_of_nonneg_left htw hC0
  have hCtw0 : 0 ≤ C1 * tw := mul_nonneg hC0 htw0
  have htC : C1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hLt : C1 * Real.log (1 / γ) ≤ t := by linarith
  have hcLt : 4000 * max cK 1 * Real.log (1 / γ) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_right hCa hL0) hLt
  have hL4000 : 4000 * Real.log (1 / γ) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_right hC4000 hL0) hLt
  have hexpL : Real.exp (Real.log (1 / γ)) = 1 / γ := Real.exp_log ha0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.log_mul (Real.exp_pos 1).ne' ha0.ne', Real.log_exp]
    have h1 : Clog * (1 + Real.log (1 / γ)) ≤ C1 * (1 + Real.log (1 / γ)) :=
      mul_le_mul_of_nonneg_right hCb (by linarith)
    have h2 : C1 * (1 + Real.log (1 / γ)) ≤ C1 * (1 + tw) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · unfold Spatial.ellAt
    have hκ0 : (0 : ℝ) < κp := by linarith
    rw [← Real.exp_log hκ0, ← hexpL, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  · set K := (1 / γ) ^ max cK 1 with hK
    have hKe : K = Real.exp (max cK 1 * Real.log (1 / γ)) := by
      rw [hK, Real.rpow_def_of_pos ha0, mul_comm]
    have hK1 : 1 ≤ K := Real.one_le_rpow ha (by linarith)
    set e1 := Real.exp (-(1 / 200 * t)) with he1d
    set e5 := Real.exp (5 * τ * t) with he5d
    set eα := Real.exp (αret * t) with heαd
    have he1 : e1 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he5 : 1 ≤ e5 := Real.one_le_exp (by positivity)
    have heα : 1 ≤ eα := Real.one_le_exp (by positivity)
    have hK2 : K ≤ K ^ 2 * e5 := by
      have h1 : K * 1 ≤ K * K := mul_le_mul_of_nonneg_left hK1 (by linarith)
      have h2 : K * K * 1 ≤ K * K * e5 := mul_le_mul_of_nonneg_left he5 (by positivity)
      rw [sq]
      linarith
    have hA : K + K ^ 2 * e5 ≤ 2 * (K ^ 2 * e5) := by linarith
    have hKα : 1 ≤ K * eα := one_le_mul_of_one_le_of_one_le hK1 heα
    have hB : K * eα + e1 ≤ 2 * (K * eα) := by linarith
    have hs1 : e1 * (K + K ^ 2 * e5) ^ 2 * (K * eα + e1) ≤
        e1 * (2 * (K ^ 2 * e5)) ^ 2 * (2 * (K * eα)) := by
      have hK0 : 0 ≤ K := by linarith
      have hp1 : 0 ≤ K + K ^ 2 * e5 := by positivity
      have hp2 : 0 ≤ K * eα + e1 := by positivity
      gcongr
    have hpow : ∀ (k : ℕ) (x : ℝ), Real.exp ((k : ℝ) * x) = Real.exp x ^ k :=
      fun k x => Real.exp_natCast_mul k x
    have hid : e1 * (2 * (K ^ 2 * e5)) ^ 2 * (2 * (K * eα)) =
        8 * Real.exp (-(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
          ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, hpow, hpow, hKe]
      ring
    have hτt : τ * t ≤ 1 / 40000 * t := mul_le_mul_of_nonneg_right hτb ht0
    have hαt : αret * t ≤ 1 / 40000 * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht0
    have hX : -(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
        ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t ≤ -3 := by
      push_cast
      linarith
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h := Real.exp_one_gt_d9
      have e : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← hpow]
        norm_num
      have h27 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [e]
      norm_num at h27
      linarith
    have hfin : 8 * Real.exp (-(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
        ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t) ≤ 1 := by
      have h2 : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; norm_num
      have h3 : 0 < Real.exp (-3) := Real.exp_pos _
      calc 8 * Real.exp (-(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
            ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t) ≤ 8 * Real.exp (-3) := by
            gcongr
        _ ≤ Real.exp 3 * Real.exp (-3) := mul_le_mul_of_nonneg_right he3 h3.le
        _ = 1 := h2
    exact (hs1.trans_eq hid).trans hfin
  · unfold Spatial.ellAt
    have hl0 : (0 : ℝ) < l := by linarith
    rw [← hexpL, ← Real.exp_add, ← Real.exp_log hl0]
    apply Real.exp_le_exp.2
    have hp : pVol l = 1 + 2 * Real.log l := by
      unfold pVol
      rw [Real.log_pow]
      push_cast
      ring
    have hlog2 : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) hl
    have := Real.log_two_gt_d9
    rw [hp] at htp
    linarith

/-- §18.2 [re:uniform], the comparison along the legs: off a set of conditional probability
`V^{−(D−1)}`, at every return `i` reached before the joint stop such that the incoming traces of
the earlier returns have the uniform estimates, the leg track on the grids of the returns has
the comparison hypothesis with error `e₀`, for `c_p`, `δ_j`, `a₀` small in terms of `e₀`. -/
theorem uniform_compare_legs' (q : ℝ) (hq : 0 < q ∧ q < 1)
    (aH κm κp ρ₀ cK D Cm ym b B : ℝ) (K : ℕ → ℝ) (hD : 0 < D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) (hb : 0 < b ∧ b ≤ B)
    (hym : 1 ≤ ym) :
    ∀ m' : ℕ, 600 ≤ m' → ∀ (Hn : ℝ) (S : ℕ → ℝ), 0 < Hn → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ τ : ℝ, 0 < τ → τ ≤ min (1 / 40000) (1 / (1000 * ((m' : ℝ) + 15))) →
    ∀ αret : ℝ, 0 < αret → αret ≤ τ / 10 ^ 5 →
    ∃ C1₀ : ℝ, ∀ gp : GuardPar, gp.q = q → 1 ≤ gp.J → 1 ≤ gp.Ac → ∀ C1 Rs : ℝ, C1₀ ≤ C1 → 2 ≤ Rs →
    ∀ An : ℝ, 0 < An → ∀ e₀ : ℝ, 0 < e₀ →
    ∃ cp δj a0 : ℝ, 0 < cp ∧ 0 < δj ∧ 0 < a0 ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
      (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs))
      (qin εi Kf : ℝ) (low : Finset ℕ),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) →
      (∀ i c, Measurable[gridPast (R.ret i)] fun ω => R.comp i c ω) →
      (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) → T 0 = tw → C1 * (1 + tw) ≤ T 1 →
      (∀ i, 1 ≤ i → i < R.J → Rs * T i ≤ T (i + 1)) → Real.log (1 / (R.leg 0).γ) ≤ tw →
      T R.J ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
      pVol l * (R.leg 0).γ ≤ cp →
      (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ ≤ δj →
      (∀ i, ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0) →
      (∀ i c ω, c < R.nc i →
        OrdComp (R.comp i c ω) (R.supp i c ω) (rk i) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ i c c' ω, c < R.nc i → c' < R.nc i → c ≠ c' →
        Separated (R.supp i c ω) (R.supp i c' ω) (T (i + 1))) →
      (∀ i c ω, c < R.nc i → (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
        (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T (i + 1)))
          (Real.exp (-(2 * τ * T (i + 1)))))) →
      (∀ i, (cg i).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T i))) →
      MeasurableSet[gridPast (R.ret 0)] A → 0 ∈ low ∧ 60 ∈ low →
      (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
          low K ∧ ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
      CondFail l (gridMeasure P) A {ω | ∃ i ∈ Finset.Icc 1 R.J, R.ret i - R.ret 0 ≤ R.uStop ω ∧
        (∀ i', 1 ≤ i' → i' < i →
          UnifGood (R.datAt ω (i' - 1) (R.ret i')) (cg i') (R.nc (i' - 1))
            (fun c => R.comp (i' - 1) c ω) αret (T i') gp.q Hn An (4 * m') (m' + 10) S m ρ₀
            (1 / 4)) ∧
        ¬ (R.legTrack (uniform_legGrid R cg κm κp) ω).CompareHyp e₀ (R.ret i - R.ret 0)}
        (D - 1) := by
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  have hρ₁ : 0 < min ρ₀ κm ∧ min ρ₀ κm ≤ κm := ⟨lt_min hρ.1 hκ0, min_le_right _ _⟩
  obtain ⟨-, -, hRS⟩ := uniform_return_step κm κp (min ρ₀ κm) ym (max Cm 0) cK
    ⟨hκ0, hκ14, hκp⟩ hρ₁ hym (le_max_right _ _)
  intro m' hm' Hn S hHn hSm hS1 τ hτ hτb αret hα hατ
  obtain ⟨Clog, -, hAn⟩ := hRS m' S (by omega) hSm hS1 q Hn τ αret hq.1.le hq.2 hHn hτ
    hτb hα (by have : τ / 10 ^ 5 ≤ τ / 100 := by linarith
               linarith)
  refine ⟨max (4000 * max cK 1) (max Clog (4 * Real.log κp)), fun gp hgq hJ hAc C1 Rs hC1 hRs An
    hAn' e₀ he₀ => ?_⟩
  subst hgq
  have hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac := ⟨hq.1, hq.2, hJ, hAc⟩
  obtain ⟨C, s, m₀, hC, hs, hStep⟩ := hAn An hAn'
  obtain ⟨η₀, Λ₀, CM, m₀', Cs, CMd, cvol, hη₀, hΛ₀, hCM, hCs, hCMd, hcvol, AF0, hCmp⟩ :=
    uniform_compare gp hgp aH κm κp (min ρ₀ κm) (max Cm 0) b B 1 D (2 * C) K
      ⟨hκ0, hκ14, hκp⟩ hρ₁ (le_max_right _ _) hb one_pos hD
  -- the smallness constants
  set u : ℝ := min (1 / 2) (min (min ρ₀ κm) (min cvol (min (1 / (|m₀| + 1))
    (min (1 / (|m₀'| + 1)) (min (1 / (16 * Cs)) (min (η₀ / (4 * CMd)) (e₀ / (3 * CM)))))))) with hu
  have hu0 : 0 < u := by
    refine lt_min (by norm_num) (lt_min hρ₁.1 (lt_min hcvol (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
  set δj : ℝ := min (1 / (16 * Cs)) (min (Λ₀ / (2 * C)) (e₀ / (6 * (C * CM)))) with hδjd
  have hδj0 : 0 < δj := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set a0 : ℝ := min (s / 2) ((1 - gp.q) / (4 * C)) with ha0d
  have ha00 : 0 < a0 := lt_min (by positivity) (div_pos (by linarith [hgp.2.1]) (by positivity))
  refine ⟨u ^ 2, δj, a0, by positivity, hδj0, ha00, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hCmp AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ R Ng tw T rk cg G0 m A qin εi Kf low hR hH hcomp hHop hT hT0 hT1 hstep
    hlog hTJ hγl hcp hδj ha0 hord hsep hacc hcg hAm hlow hent
  -- the empty entrance event
  rcases Set.eq_empty_or_nonempty A with hA0 | ⟨ω₀, hω₀⟩
  · subst hA0
    unfold CondFail
    simp
  obtain ⟨-, -, ⟨hmC, hymm, -⟩, -⟩ := (hent ω₀ hω₀).1
  have hmC' : ‖m‖ ≤ max Cm 0 := hmC.trans (le_max_left _ _)
  have hent' : ∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf (max Cm 0) ym m ρ₀
      (1 / 8) b B κm κp G0 low K ∧ ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8 := by
    intro ω hω
    obtain ⟨⟨h1, h2, ⟨h3, h4, h5⟩, h6⟩, h7⟩ := hent ω hω
    exact ⟨⟨h1, h2, ⟨h3.trans (le_max_left _ _), h4, h5⟩, h6⟩, h7⟩
  have hret : StrictMono R.ret := hR.1
  obtain ⟨-, hBase, -, -, ⟨hγ0, hγ1, -⟩, -, -⟩ := hH 0
  set γ := (R.leg 0).γ with hγd
  -- the sizes
  have hp : pVol l = 1 + 2 * Real.log l := by
    unfold pVol
    rw [Real.log_pow]
    push_cast
    ring
  have hl1 : (1 : ℝ) ≤ l := by
    have := NeZero.ne l
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hp1 : 1 ≤ pVol l := by
    rw [hp]
    have := Real.log_nonneg hl1
    linarith
  have hu12 : u ≤ 1 / 2 := min_le_left _ _
  have hu2 : u ^ 2 ≤ u := by
    rw [sq]
    calc u * u ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu0.le
      _ = u := mul_one u
  have hpγ : pVol l * γ ≤ u := hcp.trans hu2
  have hsq : Real.sqrt (pVol l * γ) ≤ u := by
    have := Real.sqrt_le_sqrt hcp
    rwa [Real.sqrt_sq hu0.le] at this
  have hγp : γ ≤ pVol l * γ := le_mul_of_one_le_left hγ0.le hp1
  have hsqγ : Real.sqrt γ ≤ Real.sqrt (pVol l * γ) := Real.sqrt_le_sqrt hγp
  have hγu : γ ≤ u := hγp.trans hpγ
  have hinv : ∀ x : ℝ, 0 < x → γ ≤ 1 / x → x ≤ 1 / γ := fun x hx h => by
    rw [le_div_iff₀ hγ0]
    rw [le_div_iff₀ hx] at h
    linarith
  have hm₀ : m₀ ≤ 1 / γ := by
    have h : γ ≤ 1 / (|m₀| + 1) := hγu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have := hinv _ (by positivity) h
    linarith [le_abs_self m₀]
  have hm₀' : m₀' ≤ 1 / γ := by
    have h : γ ≤ 1 / (|m₀'| + 1) := hγu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have := hinv _ (by positivity) h
    linarith [le_abs_self m₀']
  have hγh : γ ≤ 1 / 2 := hγu.trans (min_le_left _ _)
  have h2γ : 2 ≤ 1 / γ := hinv 2 (by norm_num) hγh
  have hργ : 1 ≤ min ρ₀ κm * (1 / γ) := by
    have h : γ ≤ min ρ₀ κm := hγu.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [mul_one_div, le_div_iff₀ hγ0]
    linarith
  have hvolc : pVol l ≤ cvol / γ := by
    have h : pVol l * γ ≤ cvol := hpγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    rwa [le_div_iff₀ hγ0]
  have hvol1 : pVol l ≤ 1 / γ := by
    rw [le_div_iff₀ hγ0]
    linarith
  have hl2 : (2 : ℝ) ≤ l := h2γ.trans hγl
  have hCsu : u ≤ 1 / (16 * Cs) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))))
  have hCMdu : u ≤ η₀ / (4 * CMd) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))))
  have hCMu : u ≤ e₀ / (3 * CM) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))))
  -- the times
  have hL0 : 0 ≤ Real.log (1 / γ) := Real.log_nonneg (by linarith)
  have htw0 : 0 ≤ tw := hL0.trans hlog
  have hC4000 : 4000 ≤ C1 := by
    have : (4000 : ℝ) ≤ 4000 * max cK 1 := by
      have := le_max_right cK 1
      linarith
    exact this.trans ((le_max_left _ _).trans hC1)
  have hT1C : C1 ≤ T 1 := by
    have : 0 ≤ C1 * tw := mul_nonneg (by linarith) htw0
    have e : C1 * (1 + tw) = C1 + C1 * tw := by ring
    linarith
  have hT1pos : 0 < T 1 := by linarith
  obtain ⟨hTA, hTB⟩ := ucmp_grow T R.J Rs hRs hT1pos hstep
  have hTle : ∀ a, 1 ≤ a → a ≤ R.J → T 1 ≤ T a ∧ T a ≤ T R.J := by
    intro a ha haJ
    refine ⟨hTA a ha haJ, ?_⟩
    rcases lt_or_eq_of_le haJ with hlt | heq
    · have h := hTB a R.J ha hlt le_rfl
      have := hTA a ha haJ
      linarith
    · rw [heq]
  have hJl : (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 := by
    have h := uniform_returns_le l C1 Rs tw T R.J (by linarith) htw0 hT1 hRs hstep hTJ
    have hl' : (l : ℝ) ≤ (l : ℝ) ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_left (by linarith) hl1
    linarith
  have hlogJ : Real.log (1 / γ) ≤ gridTime (R.leg 0).g (R.ret R.J) := by
    rw [← hT R.J]
    rcases Nat.eq_zero_or_pos R.J with hJ0 | hJ0
    · rw [hJ0, hT0]
      exact hlog
    · have h := (hTle R.J hJ0 le_rfl).1
      have : 1 * (1 + tw) ≤ C1 * (1 + tw) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
  have hTJ' : gridTime (R.leg 0).g (R.ret R.J) ≤ pVol l / 100 := by
    rw [← hT R.J]
    exact hTJ
  -- the errors of the returns
  set Λ : ℝ := 2 * C * ((∑ i ∈ Finset.range R.J, (rk i : ℝ)) * γ) with hΛd
  have hsum0 : 0 ≤ (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * γ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hγ0.le
  have hΛ0 : 0 ≤ Λ := by positivity
  have hδ1 : (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * γ ≤ 1 / (16 * Cs) := hδj.trans (min_le_left _ _)
  have hδ2 : (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * γ ≤ Λ₀ / (2 * C) :=
    hδj.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * γ ≤ e₀ / (6 * (C * CM)) :=
    hδj.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΛ : Λ ≤ Λ₀ := by
    calc Λ ≤ 2 * C * (Λ₀ / (2 * C)) := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      _ = Λ₀ := by field_simp
  have hCsrow : Cs * (Real.sqrt (pVol l * γ) + (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * γ) ≤
      1 / 8 := by
    calc Cs * (Real.sqrt (pVol l * γ) + (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * γ) ≤
          Cs * (1 / (16 * Cs) + 1 / (16 * Cs)) := by gcongr; exact hsq.trans hCsu
      _ = 1 / 8 := by field_simp; norm_num
  have hCMdrow : CMd * (Real.sqrt (pVol l * γ) + Real.sqrt γ) ≤ η₀ / 2 := by
    calc CMd * (Real.sqrt (pVol l * γ) + Real.sqrt γ) ≤
          CMd * (η₀ / (4 * CMd) + η₀ / (4 * CMd)) := by
          gcongr
          · exact hsq.trans hCMdu
          · exact hsqγ.trans (hsq.trans hCMdu)
      _ = η₀ / 2 := by field_simp; ring
  have herow : CM * (Real.sqrt (pVol l * γ) + pVol l * γ + Λ) ≤ e₀ := by
    have hΛe : Λ ≤ 2 * C * (e₀ / (6 * (C * CM))) := mul_le_mul_of_nonneg_left hδ3 (by positivity)
    calc CM * (Real.sqrt (pVol l * γ) + pVol l * γ + Λ) ≤
          CM * (e₀ / (3 * CM) + e₀ / (3 * CM) + 2 * C * (e₀ / (6 * (C * CM)))) := by
          gcongr
          · exact hsq.trans hCMu
          · exact hpγ.trans hCMu
      _ = e₀ := by field_simp; ring
  set lam : ℕ → ℝ := fun j => C * (2 * (rk (R.legIdx (R.ret 0 + j) - 1) : ℝ) * γ) with hlamd
  have hlam : ∀ j, 0 ≤ lam j := fun j => by simp only [hlamd]; positivity
  have hlamj : ∀ i < R.J, lam (R.ret (i + 1) - R.ret 0) = C * (2 * (rk i : ℝ) * γ) := by
    intro i hi
    simp only [hlamd]
    rw [(uniform_legIdx_ret R hret hi).1, Nat.add_sub_cancel]
  have hsum : ∑ j ∈ (Finset.range R.J).image (fun i => R.ret (i + 1) - R.ret 0), lam j ≤ Λ := by
    rw [Finset.sum_image]
    · rw [Finset.sum_congr rfl fun i hi => hlamj i (Finset.mem_range.1 hi), hΛd, Finset.sum_mul,
        Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      ring
    · intro a _ b _ hab
      have ha' : R.ret 0 ≤ R.ret (a + 1) := hret.monotone (Nat.zero_le _)
      have hb' : R.ret 0 ≤ R.ret (b + 1) := hret.monotone (Nat.zero_le _)
      have : R.ret (a + 1) = R.ret (b + 1) := by simp only at hab; omega
      have := hret.injective this
      omega
  have hk : ∀ i, R.ret 0 + (R.ret i - R.ret 0) = R.ret i := fun i =>
    Nat.add_sub_cancel' (hret.monotone (Nat.zero_le _))
  have hGr : ∀ i < R.J, (uniform_legGrid R cg κm κp (R.ret (i + 1) - R.ret 0)).Comparable κm κp
      (Spatial.ellAt (1 / γ) (gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)))) := by
    intro i hi
    unfold uniform_legGrid
    rw [(uniform_legIdx_ret R hret hi).1, hk, ← hT (i + 1)]
    obtain ⟨e₁, e₂, heq, hc, -⟩ := uniform_cycGrid_spec (cg (i + 1)) κm κp _ (hcg (i + 1))
    rw [heq]
    exact hc
  have hgap : ∀ i i', i < R.J → i' < R.J → i < i' →
      1 ≤ gridTime (R.leg 0).g (R.ret 0 + (R.ret (i' + 1) - R.ret 0)) -
        gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)) := by
    intro i i' hi hi' hii'
    rw [hk, hk, ← hT, ← hT]
    have h1 := hTB (i + 1) (i' + 1) (by omega) (by omega) (by omega)
    have h2 := (hTle (i + 1) (by omega) (by omega)).1
    linarith
  -- the forbidden returns
  set Bd : ℕ → Set (GridSpace (Site l) n Ωs) := fun i =>
    {ω | R.ret i - R.ret 0 ≤ R.uStop ω}ᶜ ∪ {ω | R.ret i - R.ret 0 ≤ R.uStop ω ∧
      ¬ UnifGood (R.datAt ω (i - 1) (R.ret i)) (cg i) (R.nc (i - 1)) (fun c => R.comp (i - 1) c ω)
        αret (T i) gp.q Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4)} with hBdd
  have hBd : ∀ i, 1 ≤ i → MeasurableSet[gridPast (R.ret i)] (Bd i) := fun i _ =>
    (uniform_reach_meas R hR gp aH Ng N0 AF D hH i).compl.union
      (uniform_bad_meas R hR gp aH Ng N0 AF D hH hcomp (cg i) αret (T i) gp.q Hn An (4 * m')
        (m' + 10) S m ρ₀ (1 / 4) i)
  -- the deterministic step at a return off the forbidden set
  have hRJ : ∀ ω, ∀ i < R.J, ω ∉ Bd (i + 1) →
      EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0) - 1))
        (R.ret 0 + (R.ret (i + 1) - R.ret 0))) m (min ρ₀ κm) (1 / 4) →
      (uniform_legGrid R cg κm κp (R.ret (i + 1) - R.ret 0)).ReturnHyp
        ((R.legTrack (uniform_legGrid R cg κm κp) ω).pre (R.ret (i + 1) - R.ret 0))
        ((R.legTrack (uniform_legGrid R cg κm κp) ω).dat (R.ret (i + 1) - R.ret 0))
        (lam (R.ret (i + 1) - R.ret 0)) ∧
      ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), min ρ₀ κm * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
        Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
          (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ 2 * C * ((rk i : ℝ) * γ) * Rr := by
    intro ω i hi hB hE
    have hreach : R.ret (i + 1) - R.ret 0 ≤ R.uStop ω := by
      by_contra h
      exact hB (Or.inl h)
    have hUG : UnifGood (R.datAt ω (i + 1 - 1) (R.ret (i + 1))) (cg (i + 1)) (R.nc (i + 1 - 1))
        (fun c => R.comp (i + 1 - 1) c ω) αret (T (i + 1)) gp.q Hn An (4 * m') (m' + 10) S m ρ₀
        (1 / 4) := by
      by_contra h
      exact hB (Or.inr ⟨hreach, h⟩)
    simp only [Nat.add_sub_cancel] at hUG
    obtain ⟨e1, e2⟩ := uniform_datAt_ret R hR i ω
    rw [← hT (i + 1)] at e1 e2
    rw [(uniform_legIdx_ret R hret hi).2, hk, e1] at hE
    rw [e1] at hUG
    have hTi := hTle (i + 1) (by omega) (by omega)
    obtain ⟨hrClog, hrκ, hrch, hrℓ⟩ := ucmp_rows l γ tw (T (i + 1)) C1 Clog κp cK τ αret hγ0 hγ1
      hlog hC1 (hT1.trans hTi.1) (hTi.2.trans hTJ) hl2 hκp hτ (hτb.trans (min_le_left _ _)) hα
      hατ
    have hρℓ : 1 ≤ min ρ₀ κm * Spatial.ellAt (1 / γ) (T (i + 1)) := by
      unfold Spatial.ellAt
      have h1 : 1 ≤ Real.exp (T (i + 1) / 2) := Real.one_le_exp (by linarith)
      have h0 : 0 ≤ min ρ₀ κm * (1 / γ) := by linarith
      calc (1 : ℝ) ≤ min ρ₀ κm * (1 / γ) * 1 := by linarith
        _ ≤ min ρ₀ κm * (1 / γ) * Real.exp (T (i + 1) / 2) := mul_le_mul_of_nonneg_left h1 h0
        _ = _ := by ring
    have hai := ha0 i
    have hrγ : (rk i : ℝ) * γ ≤ a0 := by linarith
    have hrs : 2 * (rk i : ℝ) * γ ≤ s := by
      have : a0 ≤ s / 2 := min_le_left _ _
      linarith
    have hrq : 2 * (C * (2 * (rk i : ℝ) * γ)) ≤ 1 - gp.q := by
      have h1 : a0 ≤ (1 - gp.q) / (4 * C) := min_le_right _ _
      have h2 : 4 * C * ((rk i : ℝ) * γ) ≤ 4 * C * ((1 - gp.q) / (4 * C)) :=
        mul_le_mul_of_nonneg_left (hrγ.trans h1) (by positivity)
      have h3 : 4 * C * ((1 - gp.q) / (4 * C)) = 1 - gp.q := by field_simp
      linarith
    have hst := hStep l ((R.leg i).H0 ω) (R.leg 0).E γ (T (i + 1))
      ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 (cg (i + 1)) (R.nc i) (rk i)
      (fun c => R.comp i c ω) (fun c => R.supp i c ω) (fun c => R.acc i c ω) m ρ₀
      ((hH i).2.2.2.1 ω).1 hγ0 hγ1 hm₀ hrClog (hTi.2.trans hTJ) hvol1 hrs hrq hrκ hrch hρℓ hrℓ
      (hHop i ω) (fun c hc => hord i c ω hc) (fun c c' hc hc' hne => hsep i c c' ω hc hc' hne)
      (fun c hc => by rw [← e1]; exact hacc i c ω hc) (hcg (i + 1)) hymm hmC' hUG hE
    refine ⟨?_, fun x₀ y₀ Rr hRr => ?_⟩
    · rw [hlamj i hi]
      refine uniform_legTrack_ret R hR cg κm κp _ hi ω ?_
      rw [← hT (i + 1)]
      exact hst.1
    · rw [e1, e2]
      rw [e1] at hRr
      refine le_trans (hst.2 x₀ y₀ Rr hRr) (le_of_eq ?_)
      ring
  have hC := hN0 l n Ωs P R Ng Λ (uniform_legGrid R cg κm κp) lam rk m Bd A tw qin εi Kf ym ρ₀ G0
    low hR hH hm₀' hvolc hJl hl2 hΛ0 hΛ hCsrow hCMdrow hργ h2γ hlogJ hTJ' hlam hsum hGr hgap hBd
    hRJ hAm hym hlow hent'
  refine uniform_condFail_mono l (gridMeasure P) hC ?_
  rintro ω - ⟨i, hi, hreach, hUGs, hnot⟩
  refine ⟨i, hi, hreach, fun i' hi'1 hi'i => ?_,
    fun hCH => hnot (uniform_compareHyp_mono _ herow hCH)⟩
  have hr' : R.ret i' - R.ret 0 ≤ R.uStop ω :=
    le_trans (Nat.sub_le_sub_right (hret.monotone hi'i.le) _) hreach
  rintro (h | ⟨-, h⟩)
  · exact h hr'
  · exact h (hUGs i' hi'1 hi'i)

/-- §18.2 [re:uniform], the comparison along the legs: off a set of conditional probability
`V^{−(D−1)}`, at every return `i` reached before the joint stop such that the incoming traces of
the earlier returns have the uniform estimates, the leg track on the grids of the returns has
the comparison hypothesis with error `e₀`, for `c_p`, `δ_j`, `a₀` small in terms of `e₀`. -/
theorem uniform_compare_legs (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH κm κp ρ₀ cK D Cm ym b B : ℝ) (K : ℕ → ℝ) (hD : 0 < D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) (hb : 0 < b ∧ b ≤ B)
    (hym : 1 ≤ ym) :
    ∀ m' : ℕ, 600 ≤ m' → ∀ (Hn : ℝ) (S : ℕ → ℝ), 0 < Hn → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ τ : ℝ, 0 < τ → τ ≤ min (1 / 40000) (1 / (1000 * ((m' : ℝ) + 15))) →
    ∀ αret : ℝ, 0 < αret → αret ≤ τ / 10 ^ 5 →
    ∃ C1₀ : ℝ, ∀ C1 Rs : ℝ, C1₀ ≤ C1 → 2 ≤ Rs →
    ∀ An : ℝ, 0 < An → ∀ e₀ : ℝ, 0 < e₀ →
    ∃ cp δj a0 : ℝ, 0 < cp ∧ 0 < δj ∧ 0 < a0 ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
      (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs))
      (qin εi Kf : ℝ) (low : Finset ℕ),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) →
      (∀ i c, Measurable[gridPast (R.ret i)] fun ω => R.comp i c ω) →
      (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) → T 0 = tw → C1 * (1 + tw) ≤ T 1 →
      (∀ i, 1 ≤ i → i < R.J → Rs * T i ≤ T (i + 1)) → Real.log (1 / (R.leg 0).γ) ≤ tw →
      T R.J ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
      pVol l * (R.leg 0).γ ≤ cp →
      (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ ≤ δj →
      (∀ i, ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0) →
      (∀ i c ω, c < R.nc i →
        OrdComp (R.comp i c ω) (R.supp i c ω) (rk i) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ i c c' ω, c < R.nc i → c' < R.nc i → c ≠ c' →
        Separated (R.supp i c ω) (R.supp i c' ω) (T (i + 1))) →
      (∀ i c ω, c < R.nc i → (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
        (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T (i + 1)))
          (Real.exp (-(2 * τ * T (i + 1)))))) →
      (∀ i, (cg i).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T i))) →
      MeasurableSet[gridPast (R.ret 0)] A → 0 ∈ low ∧ 60 ∈ low →
      (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
          low K ∧ ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
      CondFail l (gridMeasure P) A {ω | ∃ i ∈ Finset.Icc 1 R.J, R.ret i - R.ret 0 ≤ R.uStop ω ∧
        (∀ i', 1 ≤ i' → i' < i →
          UnifGood (R.datAt ω (i' - 1) (R.ret i')) (cg i') (R.nc (i' - 1))
            (fun c => R.comp (i' - 1) c ω) αret (T i') gp.q Hn An (4 * m') (m' + 10) S m ρ₀
            (1 / 4)) ∧
        ¬ (R.legTrack (uniform_legGrid R cg κm κp) ω).CompareHyp e₀ (R.ret i - R.ret 0)}
        (D - 1) := by
  intro m' hm' Hn S a1 a2 a3 τ a4 a5 α a6 a7
  obtain ⟨C, H⟩ := uniform_compare_legs' gp.q ⟨hgp.1, hgp.2.1⟩ aH κm κp ρ₀ cK D Cm ym b B K hD hκ hρ
    hb hym m' hm' Hn S a1 a2 a3 τ a4 a5 α a6 a7
  exact ⟨C, H gp rfl hgp.2.2.1 hgp.2.2.2⟩

end Anderson2D.Unif
