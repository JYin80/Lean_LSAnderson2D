module

public import AndersonEdge.Response.Ordinary
public import AndersonEdge.Restart.Record

/-!
# The constants along the schedule

§43.1 [sub:joint-1], steps 1 and 2: the low data of the legs are fixed from the first leg to the
last one, then the high orders from the last leg to the first one, then the high constants.
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-- The constants of one leg of the schedule that come before the empirical errors, in the order of
§34.1 [sub:response-1]. -/
structure LegCore where
  /-- The low data at the start. -/
  c : LegLow
  /-- The low constants of the output. -/
  O : LegOut
  /-- The high order. -/
  k : ℕ
  /-- The high constant at the start. -/
  Ck : ℝ
  /-- The common stop. -/
  S : LegStop
  /-- The high constant of the output. -/
  Ch : ℝ

/-- All constants of one leg of the schedule: the empirical errors and what depends on them come
last. -/
structure LegPar extends LegCore where
  /-- The empirical error at the start. -/
  e : ℝ
  /-- The increase of the empirical error that the leg may cause. -/
  eM : ℝ
  /-- The constant `C_D` of the deviations. -/
  CD : ℝ
  /-- The smallness of the sizes. -/
  ε : ℝ
  /-- The bound of `c_*` that the leg asks for. -/
  c₁ : ℝ
  /-- The threshold of the exponent of the grid. -/
  AF0 : ℝ
  /-- The threshold of the parameter of the grid. -/
  N0 : ℝ → ℝ

/-- The leg with the constants `x`: the gap `1/16` at the start and `1/8` along the leg, and the
estimate of §34.1 [sub:response-1] with the failure `e^{−DT}` for every `c_* ≤ c₁`. -/
structure LegPar.Ok (x : LegPar) (CJ D : ℝ) : Prop where
  /-- The low data are admissible. -/
  low : x.c.Ok
  /-- The gap at the start. -/
  gap : x.c.qin ≤ 1 / 16
  /-- The output constants are admissible. -/
  out : x.O.Holds
  /-- The stop has the gap `1/8` and the high order. -/
  stop : x.S.gp.q = 1 / 8 ∧ x.S.k = x.k ∧ x.S.Ok x.c.low ∧ 600 ≤ x.k
  /-- The constants are positive. -/
  pos : 0 < x.CD ∧ 0 < x.ε ∧ 0 < x.c₁ ∧ 0 < x.eM
  /-- The empirical error at the start is below half of the smallness that the leg asks for. -/
  emp : 0 < x.e ∧ x.e ≤ x.ε / 2
  /-- The estimate of the leg. -/
  law : ∀ AF : ℝ, x.AF0 ≤ AF → ∀ cs : ℝ, 0 < cs → cs ≤ x.c₁ →
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (r X : ℝ),
      L.gp = x.S.gp → L.Adm x.c x.ε (x.N0 AF) AF D → L.FromRest r X → L.Starts x.c x.k x.Ck →
      cs * L.uSize ≤ pVol l → pVol l ≤ CJ * (cs * L.uSize) →
      gridMeasure P (L.A ∩ {ω | ∃ j ≤ L.nT, ¬ RespGood x.c x.O x.S (1 / 8) x.Ch x.CD x.eM L ω j}) ≤
        ENNReal.ofReal (Real.exp (-(D * (cs * L.uSize)))) * gridMeasure P L.A

/-- The loss of the constants at the change after a leg: at most `1/32` of the gap and half of the
form constant. -/
def legLoss (O : LegOut) : ℝ := min (1 / 32) (O.bf / 2)

/-- The low data of the next leg: the output at the gap `1/32`, with the loss of the change at the
node, §§35, 42.3 [sub:restoration-3]. -/
def legNext (c : LegLow) (O : LegOut) : LegLow := (nextLow c O (1 / 32)).marked (legLoss O)

/-- The low data of the next leg are admissible with the gap `1/16` again. -/
theorem legNext_ok {c : LegLow} (hc : c.Ok) {O : LegOut} (hO : O.Holds) :
    (legNext c O).Ok ∧ (legNext c O).qin ≤ 1 / 16 := by
  have h1 : (nextLow c O (1 / 32)).Ok := nextLow_ok hc hO (by norm_num)
  have h2 : legLoss O ≤ 1 / 32 := min_le_left _ _
  have h3 : legLoss O ≤ O.bf / 2 := min_le_right _ _
  have h4 : 0 ≤ legLoss O := le_min (by norm_num) (by linarith [hO.form.1])
  have h5 : (nextLow c O (1 / 32)).qin = 1 / 32 := rfl
  have h6 : (nextLow c O (1 / 32)).b = O.bf := rfl
  refine ⟨LegLow.marked_ok h1 h4 (by rw [h5]; linarith) (by rw [h6]; linarith [hO.form.1]), ?_⟩
  have h7 : (legNext c O).qin = (nextLow c O (1 / 32)).qin + legLoss O := rfl
  rw [h7, h5]; linarith

/-- The leg of §34.1 [sub:response-1] at the gaps `1/16` and `1/8`, with the smallest order first
and the failure power fixed. The tolerance `eM` of the empirical error comes after the high
constants. -/
theorem leg_rule (CJ D : ℝ) (hCJ : 1 ≤ CJ) (hD : 0 < D) (c : LegLow) (hc : c.Ok)
    (hq : c.qin ≤ 1 / 16) : ∃ O : LegOut, O.Holds ∧ ∀ kmin : ℕ, ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧
    ∀ Ck : ℝ, ∃ (S : LegStop) (Ch : ℝ), S.gp.q = 1 / 8 ∧ S.k = k ∧ S.Ok c.low ∧
    ∀ eM : ℝ, ∃ CD ε c₁ : ℝ, ∃ (AF0 : ℝ) (N0 : ℝ → ℝ), 0 < eM →
    0 < CD ∧ 0 < ε ∧ 0 < c₁ ∧ ∀ AF : ℝ, AF0 ≤ AF →
    ∀ cs : ℝ, 0 < cs → cs ≤ c₁ →
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (r X : ℝ),
      L.gp = S.gp → L.Adm c ε (N0 AF) AF D → L.FromRest r X → L.Starts c k Ck →
      cs * L.uSize ≤ pVol l → pVol l ≤ CJ * (cs * L.uSize) →
      gridMeasure P (L.A ∩ {ω | ∃ j ≤ L.nT, ¬ RespGood c O S (1 / 8) Ch CD eM L ω j}) ≤
        ENNReal.ofReal (Real.exp (-(D * (cs * L.uSize)))) * gridMeasure P L.A := by
  classical
  obtain ⟨O, hO, h⟩ := resp_leg c hc (1 / 8) ⟨by linarith, by norm_num⟩
  refine ⟨O, hO, fun kmin => ?_⟩
  obtain ⟨k, h1, h2, -, h4⟩ := h kmin
  refine ⟨k, h1, h2, fun Ck => ?_⟩
  obtain ⟨S, Ch, h5, h6, h7, h8⟩ := h4 Ck
  refine ⟨S, Ch, h5, h6, h7, fun eM => ?_⟩
  by_cases he : 0 < eM
  swap
  · exact ⟨0, 0, 0, 0, 0, fun h => absurd h he⟩
  obtain ⟨CD, ε, c₁, h9, h10, h11, AF0, h12⟩ := h8 CJ D eM hCJ hD he
  choose N0 hN0 using h12
  exact ⟨CD, ε, c₁, AF0, fun AF => if h : AF0 ≤ AF then N0 AF h else 0, fun _ =>
    ⟨h9, h10, h11, fun AF hAF => by simpa only [dite_eq_left hAF] using hN0 AF hAF⟩⟩

end AndersonEdge
