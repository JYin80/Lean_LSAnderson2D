module

public import Anderson2D.Inner.CompareLegs
public import Anderson2D.Inner.Prob
public import Anderson2D.Inner.Section
public import Anderson2D.Legs.Keep
public import Anderson2D.Legs.Loss
public import Anderson2D.Legs.PathEst
public import Anderson2D.Resp.Sources
public import Anderson2D.Resp.TransferUnif
public import Anderson2D.Trans.DiagTests
public import Anderson2D.Trans.Exterior
public import Anderson2D.Trans.HostAdapter
public import Anderson2D.Trans.LegEntries
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.OrdFail
public import Anderson2D.Trans.OrdRun
public import Anderson2D.Trans.PathFloor
public import Anderson2D.Trans.Prefix
public import Anderson2D.Trans.Response
public import Anderson2D.Trans.Restored
public import Anderson2D.Trans.Rounds
public import Anderson2D.Trans.Rows
public import Anderson2D.Trans.Run

/-!
# The total probability of the rounds

Every round is reached, prepared and passed outside an event of probability at most `V^{−60}`.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.Transmission Anderson2D.PathWarm
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Trans

/-- The statements of §§25–32 used by §34. -/
structure TrnInputs' : Prop where
  /-- The legs keep the Gram floors, §25. -/
  keep : LegKeepStmt
  /-- The loss of a leg in a path space, §25. -/
  loss : LegLossStmt
  /-- The singular directions of the response, §30. -/
  singular : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → RespSingularStmt p D
  /-- The sources of the response, §30. -/
  sources : ∀ q aH D KV K0 K60 K120 : ℝ, 0 < q ∧ q ≤ 1 / 8 → 0 < D →
    RespSourcesStmt' q aH D KV K0 K60 K120
  /-- The root after a restoration, §30.3. -/
  transfer : TransferRootStmt

/-- The closing on one evolution. -/
def TrnCore (lo : TrnLow) (pr : CenPar) (e M : ℝ) (h : TrnHost) : Prop :=
  ∃ Good : Set h.Ω, h.μ Goodᶜ ≤ ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-60 : ℝ)) ∧
    ∀ ω ∈ Good, SharpData (ctNative h.Y h.u (h.v ω (h.R.ret (lvJ pr M + 500)))) (h.Y / h.mass M)
      (pathJ pr.C₁ pr.Rs M) lo.qg lo.Cent lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp h.ms
      (h.cg (lvJ pr M + 500)) pr.k pr.H₃

/-- The six exceptional sets of a round. -/
def roundBad (lo : TrnLow) (pr : CenPar) (e M : ℝ) (h : TrnHost) (s : ℕ) : Set h.Ω :=
  {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ ¬ h.Arr lo pr e M s ω} ∪
  ({ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧ ¬ h.Ent lo pr M s ω} ∪
  ({ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧ h.Ent lo pr M s ω ∧
      ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.ExtS lo pr M s ω S} ∪
  ({ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧ h.Ent lo pr M s ω ∧
      ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.RespS lo pr M s ω S} ∪
  ({ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧ h.Ent lo pr M s ω ∧
      ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.FloorS lo pr M s ω S} ∪
   {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧ h.Pre lo pr M s ω ∧
      ¬ h.PassAt pr M (lvJ pr M + s) ω}))))

/-- Induction over the rounds: a history of the base outside all exceptional sets is good. -/
theorem trn_core_good {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost} {ω : h.Ω}
    (hb : ω ∈ h.Base lo pr M) (hr : ∀ s ∈ Finset.Icc 1 500, ω ∉ roundBad lo pr e M h s) :
    ω ∈ h.Good lo pr e M := by
  refine ⟨hb, fun s h1 h5 => ?_⟩
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    have hp : h.Prev lo pr e M s ω := fun s' h1' hs' => ih s' hs' h1' (by omega)
    have hc := hr s (Finset.mem_Icc.2 ⟨h1, by omega⟩)
    simp only [roundBad, Set.mem_union, not_or] at hc
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    have a := not_not.1 fun hn => c1 ⟨hb, hp, hn⟩
    have en := not_not.1 fun hn => c2 ⟨hb, hp, a, hn⟩
    have pre : h.Pre lo pr M s ω := ⟨en, fun S hS =>
      ⟨not_not.1 fun hn => c3 ⟨hb, hp, a, en, S, hS, hn⟩,
        not_not.1 fun hn => c4 ⟨hb, hp, a, en, S, hS, hn⟩,
        not_not.1 fun hn => c5 ⟨hb, hp, a, en, S, hS, hn⟩⟩⟩
    exact ⟨a, pre, not_not.1 fun hn => c6 ⟨hb, hp, a, pre, hn⟩⟩

/-- The volume of the torus is at least the number `3006` of exceptional events. -/
private theorem core_volume {L : ℕ} [NeZero L] {M : ℝ} (hT : 1 ≤ lastTime M)
    (hV : 100 * lastTime M ≤ pVol L) : (3006 : ℝ) ≤ (L : ℝ) ^ 2 := by
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : 0 < L := Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have h2 : (99 : ℝ) ≤ Real.log ((L : ℝ) ^ 2) := by
    unfold pVol at hV; linarith
  have h3 : Real.exp 99 ≤ (L : ℝ) ^ 2 := (Real.le_log_iff_exp_le hL0).1 h2
  have h4 : (3006 : ℝ) ≤ Real.exp 99 := by
    have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (3006 : ℝ) ≤ 2 ^ 99 := by norm_num
      _ ≤ Real.exp 1 ^ 99 := pow_le_pow_left₀ (by norm_num) h5 99
      _ = Real.exp 99 := by rw [← Real.exp_natCast_mul]; norm_num
  exact h4.trans h3

/-- The two premises of the induction over the rounds hold outside an event of probability at most
`V^{−60}`, §34. -/
private theorem core_prob (lo : TrnLow) (hlo : lo.OK) (hin : TrnInputs') :
    ForTrn' lo fun lo pr e M h =>
      h.μ {ω | ¬ (ω ∈ h.Base lo pr M ∧ ∀ s ∈ Finset.Icc 1 500, ω ∉ roundBad lo pr e M h s)} ≤
        ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-60 : ℝ)) := by
  have hC := inner_compareStmt'
  have hM : ForTrn' lo fun _ _ _ M _ => 1 ≤ lastTime M :=
    ForTrn'.of_order (InOrder.of_eventually ((lastTime_large 0).mono fun _ h => h.2.2.1))
  refine (((forTrn'_ok lo).and hM).and ((trn_native_id' lo hlo).and ((trn_cutoff' lo hlo).and
    ((trn_ordRun' lo hlo hin.transfer hC).and ((trn_ordFloors' lo hlo hin.keep).and
    ((trn_prefix' lo hlo).and ((trn_arrive' lo hlo hin.transfer hC hin.sources).and
    ((trn_entries' lo hlo hin.transfer).and ((trn_exterior' lo hlo hin.singular).and
    ((trn_response' lo hlo hin.sources).and ((trn_floors' lo hlo hin.keep hin.loss).and
    (trn_tests' lo hlo inner_section)))))))))))).mono ?_
  rintro lo pr e M h ⟨⟨⟨⟨lw, ok⟩, -⟩, hT⟩, ⟨e2, -⟩, e3, e4, e5, e6, r1, r2, r3, r4, r5, r6⟩
  have e1 := ok.warmP
  have hL0 : (0 : ℝ) < (h.L : ℝ) ^ 2 := by
    have : 0 < h.L := Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hV : (3006 : ℝ) ≤ (h.L : ℝ) ^ 2 := core_volume hT ok.vol.2
  have hs : 3006 * h.small ≤ ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-60 : ℝ)) := by
    unfold CenHost.small
    rw [show (3006 : ENNReal) = ENNReal.ofReal 3006 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (-60 : ℝ) = 1 + -61 by norm_num, Real.rpow_add hL0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hL0.le _)
  have U : ∀ {A B : Set h.Ω} {a b : ENNReal}, h.μ A ≤ a → h.μ B ≤ b → h.μ (A ∪ B) ≤ a + b :=
    fun ha hb => (measure_union_le _ _).trans (add_le_add ha hb)
  have hround : h.μ (⋃ s ∈ Finset.Icc 1 500, roundBad lo pr e M h s) ≤ 3000 * h.small := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hc : ∀ s ∈ Finset.Icc 1 500, h.μ (roundBad lo pr e M h s) ≤ 6 * h.small := fun s hs => by
      obtain ⟨h1, h5⟩ := Finset.mem_Icc.1 hs
      refine (U (r1 s h1 h5) (U (r2 s h1 h5) (U (r3 s h1 h5) (U (r4 s h1 h5) (U (r5 s h1 h5)
        (r6 s h1 h5)))))).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum hc).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_assoc]
    norm_num
  have hU := U (U e1 (U e2 (U e3 (U e4 (U e5 e6))))) hround
  refine (measure_mono ?_).trans (hU.trans ((le_of_eq (by ring)).trans hs))
  intro ω hω
  by_contra hc
  simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hc
  obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, c7⟩ := hc
  have w : ω ∈ h.warm := not_not.1 c1
  have un : ω ∈ h.Untr := not_not.1 c2
  have ph : ω ∈ h.Phys pr M := not_not.1 c3
  have run := not_not.1 fun hn => c4 ⟨w, hn⟩
  have fl := not_not.1 fun hn => c5 ⟨w, ⟨un, ph⟩, run, hn⟩
  have pf := not_not.1 fun hn => c6 ⟨w, ⟨un, ph⟩, run, fl, hn⟩
  exact hω ⟨⟨w, ⟨un, ph⟩, run, fl, pf⟩, fun s hs => c7 s hs⟩

/-- total probability at most `V^{−60}`: six exceptional events before the rounds and six at
each of the 500 rounds, each of probability at most `V^{−61}`. -/
theorem trn_core' (lo : TrnLow) (hlo : lo.OK) (hin : TrnInputs') : ForTrn' lo TrnCore := by
  refine ((core_prob lo hlo hin).and (trn_restored' lo hlo hin.transfer)).mono ?_
  rintro lo pr e M h ⟨hp, hd⟩
  refine ⟨h.Good lo pr e M, (measure_mono ?_).trans hp, hd⟩
  intro ω hω H
  exact hω (trn_core_good H.1 H.2)

end Anderson2D.Trans

end

end
