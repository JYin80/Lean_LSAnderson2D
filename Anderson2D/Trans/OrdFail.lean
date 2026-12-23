module

public import Anderson2D.Legs.Keep
public import Anderson2D.Return.Joint
public import Anderson2D.Trans.Host
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.OrdFailBlock
public import Anderson2D.Trans.PathOfFail
public import Anderson2D.Trans.PathSpaces

/-!
# Failures at the ordinary levels

The path spaces keep their floors through the ordinary legs, and prescribed components fail
together with probability (34.7) [trn:joint].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-- The ordinary path spaces keep their floors. -/
theorem trn_ordFloors' (lo : TrnLow) (hlo : lo.OK) (hK : LegKeepStmt) : ForTrn' lo fun lo pr _ M h
    =>
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∩ h.Phys pr M ∧ h.OrdRun lo pr M ω ∧
      ¬ ∀ j, 1 ≤ j → j ≤ lvJ pr M → h.OrdFloor lo pr M j ω} ≤ h.small := by
  exact ord_floors' lo hlo hK

/-- The rows of one block do not read the guard: they hold at the low data of the start. -/
private theorem ordFail_big_warm {lo : TrnLow} {pr : CenPar} {M : ℝ}
    (hb : OrdFailBlock_Row lo pr M) (kt c H : ℝ) : OrdFailBlock_Row (lo.warm kt c H) pr M :=
  { hb with }

/-- (34.7) [trn:joint]. Prescribed tested components all fail at `T_h` with conditional
probability at most `exp(−c z T_hk_h)`, `c = d₁τ/100`. -/
theorem trn_ordFail' (lo : TrnLow) (hlo : lo.OK) : ForTrn' lo fun lo pr _ M h =>
    ∀ j, 1 ≤ j → j ≤ lvJ pr M → ∀ Q : Finset (Finset (TileIndex h.N₁ h.N₂)),
      JointFailureBound h.μ (gridPast (h.R.ret (j - 1)))
        {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ (∀ x, |h.v ω (h.R.ret j) x| ≤ 1) ∧ h.Reach ω j ∧
          RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
            lo.κm j ∧ h.OrdFloor lo pr M j ω ∧
          ∀ P ∈ Q, h.Tst pr M ω j P ∧ ¬ Tests h.R h.rs (lvθ pr M j) ω j P}
        (Real.exp (-(lo.d₁ * pr.τ / 100 * Q.card * lvTk pr M j))) := by
  have hrow := InLow.of_order ((ord_row_order lo hlo).and (ord_big_order lo hlo))
  refine (InLow.and (InLow.and inLow_range hrow)
    (InLow.and (trn_ranks' lo hlo) (trn_native_id' lo hlo))).mono
    fun kt sl c cx pr e M ⟨⟨⟨hkt, _, hc, _, hH₂⟩, hr, hb⟩, hrk, hnat⟩ h ok j hj1 hj Q => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact ord_fail_of_rows (lo := lo.warm kt c pr.H₂) (hlo.warm kt (by linarith) hH₂)
    (ordFailFloor_row_warm hr kt c pr.H₂) (ordFail_big_warm hb kt c pr.H₂) ok
    (fun ω hω m hm hmJ P hP =>
      let H := (hrk h ok ω hω m hm (by omega) P hP).1 hmJ
      ⟨H.1, H.2.1⟩)
    (hnat h ok).2 hj Q

end Anderson2D.Trans
