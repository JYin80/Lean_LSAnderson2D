module

public import Anderson2D.Inner.LowOrder
public import Anderson2D.Trans.Host

/-!
# One order of the low constants for the short range

The low data of the start and of the outputs of §34, and the statements about every evolution of
§34 in the order of §33.7.
-/

@[expose] public section

open Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Inner Anderson2D.Native Anderson2D.Sharp

noncomputable section

namespace Anderson2D.Trans

/-- The low data of the start; `κ`, `d₁` stay. -/
def TrnLow.warm (lo : TrnLow) (kt c H : ℝ) : TrnLow :=
  { lo with toLowPar := lo.toLowPar.warm kt c H }

/-- The low data of the output. -/
def TrnLow.out (lo : TrnLow) (kt sl c cx H : ℝ) : TrnLow :=
  { lo with toLowPar := lo.toLowPar.out kt sl c cx H }

/-- The ranges hold for the low data of the start. -/
theorem TrnLow.OK.warm {lo : TrnLow} (h : lo.OK) (kt : ℝ) {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) :
    (lo.warm kt c H).OK := ⟨h.1.warm kt hc hH, h.2⟩

/-- A statement about every evolution of §34. -/
def ForTrn' (lo : TrnLow) (Q : TrnLow → CenPar → ℝ → ℝ → TrnHost → Prop) : Prop :=
  InLow fun kt sl c cx pr e M => ∀ h : TrnHost, h.OK (lo.warm kt c pr.H₂) pr e M →
    Q (lo.out kt sl c cx pr.H₂) pr e M h

/-- Two statements in the new order hold together. -/
theorem ForTrn'.and {lo : TrnLow} {Q Q' : TrnLow → CenPar → ℝ → ℝ → TrnHost → Prop}
    (h : ForTrn' lo Q) (h' : ForTrn' lo Q') :
    ForTrn' lo fun lo pr e M h => Q lo pr e M h ∧ Q' lo pr e M h :=
  (InLow.and h h').mono fun _ _ _ _ _ _ _ H k hk => ⟨H.1 k hk, H.2 k hk⟩

/-- A weaker conclusion holds in the new order. -/
theorem ForTrn'.mono {lo : TrnLow} {Q Q' : TrnLow → CenPar → ℝ → ℝ → TrnHost → Prop}
    (h : ForTrn' lo Q) (hQ : ∀ lo pr e M h, Q lo pr e M h → Q' lo pr e M h) : ForTrn' lo Q' :=
  InLow.mono h fun _ _ _ _ _ _ _ H k hk => hQ _ _ _ _ _ (H k hk)

/-- A statement on the constants alone holds in the new order. -/
theorem ForTrn'.of_order {lo : TrnLow} {Q : CenPar → ℝ → ℝ → Prop} (h : InOrder Q) :
    ForTrn' lo fun _ pr e M _ => Q pr e M :=
  (InLow.of_order h).mono fun _ _ _ _ _ _ _ H _ _ => H

/-- The hypotheses of the evolution and the row `2K_t ≤ C_ent` of the output data. -/
theorem forTrn'_ok (lo : TrnLow) : ForTrn' lo fun lo' pr e M h =>
    (∃ lw : TrnLow, h.OK lw pr e M) ∧ 2 * lo'.Kt ≤ lo'.Cent :=
  inLow_range.mono fun _ _ _ _ _ _ _ H _ hk => ⟨⟨_, hk⟩, H.2.2.1⟩

/-- The input of §§24–28 for §34. -/
def TrnHostStmt' (κ a : ℝ) : Prop :=
  ∃ (lo : TrnLow) (C : ℝ), lo.OK ∧ lo.κ = κ ∧ 1 ≤ C ∧ InLow fun kt _ c _ pr e M =>
    ∀ (o : Obs) (u : ℝ), TrnEnergy κ M u → ObsVol C pr.cv a M u o →
      ∃ h : TrnHost, h.OK (lo.warm kt c pr.H₂) pr e M ∧ h.o = o ∧ h.u = u

end Anderson2D.Trans
