module

public import Anderson2D.Inner.CompareLegs
public import Anderson2D.Inner.GuardMargin
public import Anderson2D.Inner.GuardStart
public import Anderson2D.Inner.RunUnif
public import Anderson2D.Resp.TransferUnif
public import Anderson2D.Trans.OrdFailMeas
public import Anderson2D.Trans.OrdLegs
public import Anderson2D.Trans.RoundLegs

/-!
# First contact along a run with tested returns

The legs of a run stay in the margin guard and keep the stopped estimates at every return, when the
changes at the returns satisfy the bounds (10.9)–(10.12).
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

/-! ### The data at the returns -/

/-- The data of the estimates at the end of each leg `p` of a run: `nc p` changes `cmp p c` with
supports `sup p c`, whose spaces carry the source bounds (10.8); `num p` families of clusters, the
family `f` with `cl p f` pieces `S p f c` at the scale `sc p f`, for the source bounds of §30.4;
and the event `Q i` required at the return `i`. -/
structure RoundCore_Fam (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) where
  /-- The number of changes. -/
  nc : ℕ → ℕ
  /-- The changes. -/
  cmp : ℕ → ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ
  /-- Their supports. -/
  sup : ℕ → ℕ → GridSpace (Site l) n Ωs → Finset (Site l)
  /-- The number of families of clusters. -/
  num : ℕ → ℕ
  /-- The scale of a family. -/
  sc : ℕ → ℕ → ℝ
  /-- The number of pieces of a family. -/
  cl : ℕ → ℕ → ℕ
  /-- The pieces of a family. -/
  S : (p f : ℕ) → Fin (cl p f) → GridSpace (Site l) n Ωs → Finset (Site l)
  /-- The event at a return. -/
  Q : ℕ → Set (GridSpace (Site l) n Ωs)

/-- The estimates at the incoming trace of the return `i`: the common event of §18.2 [re:uniform]
on the spaces of the changes, (9.2) with error `1/4` at `min(ρ₀, κ₋)`, (10.8) on the single sites,
and the source bounds of §30.4 on every family of clusters. -/
def RoundCore_Good {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    (R : LegRun l n Ωs) (F : RoundCore_Fam l n Ωs)
    (cg : ℕ → Spatial.CellGrid l) (T : ℕ → ℝ) (αret cs Hn An : ℝ) (m' : ℕ) (S : ℕ → ℝ) (m : ℂ)
    (ρ₀ κm : ℝ) (i : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  UnifGood (R.datAt ω (i - 1) (R.ret i)) (cg i) (F.nc (i - 1)) (fun c => F.cmp (i - 1) c ω) αret
      (T i) (1 / 8) Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4) ∧
    EmpErr (R.datAt ω (i - 1) (R.ret i)) m (min ρ₀ κm) (1 / 4) ∧
    (∀ x, SourceBoundOn (R.datAt ω (i - 1) (R.ret i)) (srcSpace (0 : Matrix (Site l) (Site l) ℂ) x)
      (Real.exp (-(T i / 200))) (m' + 10) S) ∧
    ∀ f < F.num (i - 1), RoundLegs_Src (R.datAt ω (i - 1) (R.ret i)) (fun c => F.S (i - 1) f c ω)
      (R.leg 0).γ cs (F.sc (i - 1) f) (T i) (m' + 10) S

/-- The conclusions (10.9)–(10.12) at the return `i + 1`, with the charge `2 rk`, positive fields
before and after it, and the entry bound `log max(2, |ν| + 1/y, |G|) ≤ g_{i+1}` after it. -/
def RoundCore_Jump {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    (R : LegRun l n Ωs) (cg : ℕ → Spatial.CellGrid l)
    (T gc : ℕ → ℝ) (rk : ℕ → ℕ) (k : ℕ) (Ct ρ₁ τ : ℝ) (Dc : ℕ → ℝ) (Ak : ℝ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  (∀ a, 0 < (R.datAt ω i (R.ret (i + 1))).y a) ∧
    (∀ a, 0 < (R.datAt ω (i + 1) (R.ret (i + 1))).y a) ∧
    LogCapLe (R.datAt ω (i + 1) (R.ret (i + 1))) (gc (i + 1)) ∧
    TransferConcl (cg (i + 1)) (R.datAt ω i (R.ret (i + 1))) (R.datAt ω (i + 1) (R.ret (i + 1))) k
      Ct (2 * (rk i : ℝ) * (R.leg 0).γ) ρ₁ τ (T (i + 1)) Dc Ak (1 / 10 ^ 12)

section Aux

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The source bounds of the clusters are a measurable event. -/
private theorem roundCore_src_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (hq : 0 < gp.q ∧ gp.q < 1) (aH Ng N0 AF D : ℝ)
    (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) {i k : ℕ} (hik : R.ret i ≤ k) {M : ℕ}
    (Sc : Fin M → GridSpace (Site l) n Ωs → Finset (Site l)) (hS : ∀ c, SetMeas (R.ret i) (Sc c))
    (γ cs a T : ℝ) (m₀ : ℕ) (S : ℕ → ℝ) :
    MeasurableSet[gridPast k] {ω | RoundLegs_Src (R.datAt ω i k) (fun c => Sc c ω) γ cs a T m₀ S}
    := by
  have hG := ord_datG_meas R hR gp aH Ng N0 AF D hH hik
  have hν := uniform_datAt_meas R hR gp aH Ng N0 AF D hH hik
  obtain ⟨r, hr⟩ : ∃ r, r = R.leg i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = k - R.ret i := ⟨_, rfl⟩
  have hkj : r.k₀ + j = k := by rw [hr, hR.2.1 i, hj, Nat.add_sub_cancel' hik]
  have hSk : ∀ c, SetMeas k (Sc c) := fun c U => gridPast_mono hik _ (hS c U)
  have hU : ∀ U : Finset (Site l), MeasurableSet[gridPast k]
      {ω | Finset.univ.biUnion (fun c => Sc c ω) = U} := by
    intro U
    have e : {ω | Finset.univ.biUnion (fun c => Sc c ω) = U} =
        ⋃ W : {W : Fin M → Finset (Site l) // Finset.univ.biUnion W = U},
          ⋂ c, {ω | Sc c ω = W.val c} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨fun c => Sc c ω, h⟩, fun c => rfl⟩, fun ⟨W, hW⟩ => by
        rw [← W.property]
        exact Finset.biUnion_congr rfl fun c _ => hW c⟩
    rw [e]
    exact MeasurableSet.iUnion fun W => MeasurableSet.iInter fun c => hSk c _
  have hP : Measurable[gridPast k] fun ω => projOn (Finset.univ.biUnion fun c => Sc c ω) := by
    intro B _
    have e : (fun ω => projOn (Finset.univ.biUnion fun c => Sc c ω)) ⁻¹' B =
        ⋃ U : {U : Finset (Site l) // projOn U ∈ B},
          {ω | Finset.univ.biUnion (fun c => Sc c ω) = U.val} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨U, hU⟩ => by rw [hU]; exact U.property⟩
    rw [e]
    exact MeasurableSet.iUnion fun U => hU _
  have h1 : ∀ x, MeasurableSet[gridPast k] {ω | SourceBoundOn (R.datAt ω i k)
      (srcSpace (projOn (Finset.univ.biUnion fun c => Sc c ω)) x) (Real.exp (-(cs * a * T))) m₀ S}
      := by
    intro x
    have := @uniform_srcBound_meas l _ (GridSpace (Site l) n Ωs) (gridPast k)
      (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (R.datAt ω i k).G) (fun ω => (R.datAt ω i k).ν) hG
      hν _ hP x (Real.exp (-(cs * a * T))) m₀ S
    subst hr hj
    exact this
  have h2 : ∀ c, MeasurableSet[gridPast k] {ω | SingLe (R.datAt ω i k) (Sc c ω) ⌊a / γ⌋₊
      (Real.exp (-(10 * cs * a * T)))} := by
    intro c
    have h := (resp_adapted (hH i) hq j (S := Sc c) (by
      rw [← hr, hkj]
      exact hSk c) ⌊a / γ⌋₊ (Real.exp (-(10 * cs * a * T))) 0).1
    rw [← hr, hkj, hr, hj] at h
    exact h
  unfold RoundLegs_Src
  rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  exact (MeasurableSet.iInter h1).inter (MeasurableSet.iInter h2)

/-- The estimates at the return `i ≥ 1` are an event of the past at `ret i`. -/
private theorem roundCore_good_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (hq : 0 < gp.q ∧ gp.q < 1) (aH Ng N0 AF D : ℝ)
    (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (F : RoundCore_Fam l n Ωs)
    (cg : ℕ → Spatial.CellGrid l) (T : ℕ → ℝ)
    (αret cs Hn An : ℝ) (m' : ℕ) (S : ℕ → ℝ) (m : ℂ) (ρ₀ κm : ℝ) {i : ℕ}
    (hcm : ∀ c, Measurable[gridPast (R.ret (i - 1))] fun ω => F.cmp (i - 1) c ω)
    (hS : ∀ f < F.num (i - 1), ∀ c, SetMeas (R.ret (i - 1)) (F.S (i - 1) f c)) :
    MeasurableSet[gridPast (R.ret i)]
      {ω | RoundCore_Good R F cg T αret cs Hn An m' S m ρ₀ κm i ω} := by
  have hle : R.ret (i - 1) ≤ R.ret i := hR.1.monotone (Nat.sub_le i 1)
  have hG := ord_datG_meas R hR gp aH Ng N0 AF D hH hle
  have hν := uniform_datAt_meas R hR gp aH Ng N0 AF D hH hle
  have hΔ : ∀ c, Measurable[gridPast (R.ret i)] fun ω => F.cmp (i - 1) c ω := fun c =>
    (hcm c).mono (gridPast_mono hle) le_rfl
  obtain ⟨r, hr⟩ : ∃ r, r = R.leg (i - 1) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = R.ret i - R.ret (i - 1) := ⟨_, rfl⟩
  have hU := @uniform_unifGood_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
    (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (R.datAt ω (i - 1) (R.ret i)).G)
    (fun ω => (R.datAt ω (i - 1) (R.ret i)).ν) hG hν
    (fun c ω => F.cmp (i - 1) c ω) hΔ (cg i) (F.nc (i - 1)) αret (T i) (1 / 8) Hn An (4 * m')
    (m' + 10) S m ρ₀ (1 / 4)
  have hE := @uniform_empErr_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
    (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (R.datAt ω (i - 1) (R.ret i)).G)
    (fun ω => (R.datAt ω (i - 1) (R.ret i)).ν) hν m (min ρ₀ κm) (1 / 4)
  have hS0 : ∀ x, MeasurableSet[gridPast (R.ret i)] {ω | SourceBoundOn (R.datAt ω (i - 1) (R.ret i))
      (srcSpace (0 : Matrix (Site l) (Site l) ℂ) x) (Real.exp (-(T i / 200))) (m' + 10) S} := by
    intro x
    have := @uniform_srcBound_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
      (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (R.datAt ω (i - 1) (R.ret i)).G)
      (fun ω => (R.datAt ω (i - 1) (R.ret i)).ν) hG hν
      (fun _ => 0) measurable_const x (Real.exp (-(T i / 200))) (m' + 10) S
    subst hr hj
    exact this
  have hC : MeasurableSet[gridPast (R.ret i)] {ω | ∀ f < F.num (i - 1),
      RoundLegs_Src (R.datAt ω (i - 1) (R.ret i)) (fun c => F.S (i - 1) f c ω)
        (R.leg 0).γ cs (F.sc (i - 1) f) (T i) (m' + 10) S} := by
    have e : {ω | ∀ f < F.num (i - 1),
        RoundLegs_Src (R.datAt ω (i - 1) (R.ret i)) (fun c => F.S (i - 1) f c ω)
          (R.leg 0).γ cs (F.sc (i - 1) f) (T i) (m' + 10) S} = ⋂ f ∈ Finset.range (F.num (i - 1)),
        {ω | RoundLegs_Src (R.datAt ω (i - 1) (R.ret i)) (fun c => F.S (i - 1) f c ω)
          (R.leg 0).γ cs (F.sc (i - 1) f) (T i) (m' + 10) S} := by
      ext ω
      simp
    rw [e]
    exact Finset.measurableSet_biInter _ fun f hf => roundCore_src_meas R hR gp hq aH Ng N0 AF D hH
      hle _ (hS f (Finset.mem_range.1 hf)) _ _ _ _ _ _
  subst hr hj
  unfold RoundCore_Good
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
  exact hU.inter (hE.inter ((MeasurableSet.iInter hS0).inter hC))

/-- **The first leg alone.** A coherent run has a coherent run with no return and no change which
has the same first leg and the same nodes. -/
private theorem roundCore_restart (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) :
    ∃ R' : LegRun l n Ωs, R'.OK ∧ R'.J = 0 ∧ R'.ret = R.ret ∧ R'.leg 0 = R.leg 0 ∧
      (∀ i, RunHyps (R'.leg i) gp aH Ng N0 AF D) ∧ (∀ i, (R'.leg i).H0 = (R.leg 0).H0) ∧
      ∀ i, R'.nc i = 0 := by
  classical
  have hret : StrictMono R.ret := hR.1
  have hk0 : ∀ i, (R.leg i).k₀ = R.ret i := hR.2.1
  obtain ⟨z, hz0, hzs⟩ : ∃ z : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ,
      z 0 = (R.leg 0).z₀ ∧ ∀ i, z (i + 1) = fun ω =>
        (({ R.leg 0 with k₀ := R.ret i, z₀ := z i } : Run l n Ωs).st ω
          (R.ret (i + 1) - R.ret i)).2 :=
    ⟨fun i => Nat.rec (R.leg 0).z₀ (fun i zi ω =>
      (({ R.leg 0 with k₀ := R.ret i, z₀ := zi } : Run l n Ωs).st ω (R.ret (i + 1) - R.ret i)).2) i,
      rfl, fun _ => rfl⟩
  obtain ⟨leg, hlegd⟩ : ∃ leg : ℕ → Run l n Ωs,
      leg = fun i => { R.leg 0 with k₀ := R.ret i, z₀ := z i } := ⟨_, rfl⟩
  have hγ : 0 < (R.leg 0).γ := (hH 0).2.2.2.2.1.1
  have hleg0 : leg 0 = R.leg 0 := by
    rw [hlegd]
    change ({ R.leg 0 with k₀ := R.ret 0, z₀ := z 0 } : Run l n Ωs) = R.leg 0
    rw [hz0, ← hk0]
  have hBase : ∀ i, (leg i).BaseOK := by
    intro i
    rw [hlegd]
    refine ⟨?_, fun ω => (hH 0).2.1.2 ω⟩
    have h := (hH 0).2.1.1
    rw [hk0] at h
    exact h.mono (gridPast_mono (hret.monotone (Nat.zero_le _))) le_rfl
  have hzm : ∀ i, Measurable[gridPast (R.ret i)] (z i) := by
    intro i
    induction i with
    | zero =>
      have h := (hH 0).2.2.1
      rw [hk0] at h
      rw [hz0]
      exact h
    | succ i ih =>
      have hB := hBase i
      rw [hlegd] at hB
      have h := ordLegs_state_adapted ({ R.leg 0 with k₀ := R.ret i, z₀ := z i } : Run l n Ωs) hγ
        hB ih (R.ret (i + 1) - R.ret i)
      have h2 : R.ret i ≤ R.ret (i + 1) := hret.monotone (Nat.le_succ i)
      change Measurable[gridPast (R.ret i + (R.ret (i + 1) - R.ret i))] _ at h
      rw [Nat.add_sub_cancel' h2] at h
      rw [hzs]
      exact h
  refine ⟨⟨0, R.ret, leg, fun _ => 0, fun _ _ _ => 0, fun _ _ _ => ∅, fun _ _ _ => False⟩,
    ⟨hret, fun i => by rw [hlegd], fun i => by rw [hlegd]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun i c => ⟨measurable_const, ?_⟩, fun i ω => ?_, fun i ω => ?_⟩, rfl, rfl, hleg0,
    fun i => ?_, fun i => by rw [hlegd], fun _ => rfl⟩
  · exact @MeasurableSet.const _ (gridPast (R.ret (i + 1))) False
  · simp [LegRun.Δacc, hlegd]
  · change (leg (i + 1)).z₀ ω = ((leg i).st ω (R.ret (i + 1) - R.ret i)).2
    rw [hlegd]
    change z (i + 1) ω = _
    rw [hzs]
  · obtain ⟨g1, -, -, g4, g5, g6, g7⟩ := hH 0
    refine ⟨?_, hBase i, ?_, fun ω => ?_, ?_, ?_, ?_⟩
    all_goals rw [hlegd]
    exacts [g1, hzm i, g4 ω, g5, g6, g7]

/-- The start bounds (10.26) at a state `(Z, t)` of a real symmetric `H₀ + diag Z` with `𝔪 = 1/γ`:
from `|ν_x| + 1/y_x ≤ e^{i_e}` with `y > 0`, the entries satisfy
`log max(2, |ν| + 1/y, |G|) ≤ i_e + t + log 𝔪 + log 2`, and the envelope of the field holds at
`i_e`. -/
theorem roundCore_startCap (H0 : Matrix (Site l) (Site l) ℂ) (E γ t ie : ℝ) (Z : Site l → ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hie : 0 ≤ ie) (ht : 0 ≤ t + Real.log (1 / γ))
    (hy : ∀ a, 0 < (stateData' H0 E γ (Z, t)).y a)
    (hΛ : ∀ a, ‖(stateData' H0 E γ (Z, t)).ν a‖ + 1 / (stateData' H0 E γ (Z, t)).y a ≤
      Real.exp ie) :
    LogCapLe (stateData' H0 E γ (Z, t)) (ie + t + Real.log (1 / γ) + Real.log 2) ∧
      EnvLe (stateData' H0 E γ (Z, t)) ie 0 ∧
      ∀ x, max ‖(stateData' H0 E γ (Z, t)).ν x‖ (1 / (stateData' H0 E γ (Z, t)).y x) ≤
        Real.exp ie := by
  set d := stateData' H0 E γ (Z, t) with hd
  have hRS : RealSym (respHam' H0 Z) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hyl : ∀ a, Real.exp (-ie) ≤ (d.ν a).im := fun a => by
    have h1 : 1 / d.y a ≤ Real.exp ie := by linarith [hΛ a, norm_nonneg (d.ν a)]
    rw [Real.exp_neg, ← one_div]
    rwa [one_div_le (hy a) (Real.exp_pos _)] at h1
  obtain ⟨-, hop⟩ := pencil_inv_le (E := E) hRS hβ (Real.exp_pos (-ie)) hyl
  have hGe : ∀ x' z, ‖d.G x' z‖ ≤ Real.exp (ie + t + Real.log (1 / γ)) := by
    intro x' z
    have h1 := runHypCaps_entry_le (by positivity) hop x' z
    have e : 1 / (d.β * Real.exp (-ie)) = Real.exp (ie + t + Real.log (1 / γ)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
      change 1 / (remVar γ t * Real.exp (-ie)) = _
      rw [remVar, Real.exp_neg, Real.exp_neg]
      field_simp
    rw [← e]
    exact h1
  have hE1 : Real.exp ie ≤ Real.exp (ie + t + Real.log (1 / γ)) :=
    Real.exp_le_exp.2 (by linarith)
  have hE2 : 1 ≤ Real.exp (ie + t + Real.log (1 / γ)) := Real.one_le_exp (by linarith)
  refine ⟨fun x x' z => ?_, fun x => ⟨max_le ?_ ?_, max_le ?_ ?_⟩, fun x => max_le ?_ ?_⟩
  · rw [Real.exp_add _ (Real.log 2), Real.exp_log (by norm_num)]
    refine max_le (by linarith) (max_le ?_ ?_)
    · linarith [hΛ x]
    · linarith [hGe x' z]
  · have h1 : d.y x ≤ ‖d.ν x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    linarith [hΛ x, (one_div_pos.2 (hy x)).le]
  · linarith [hΛ x, norm_nonneg (d.ν x)]
  · rw [add_zero]
    linarith [hΛ x, (one_div_pos.2 (hy x)).le]
  · rw [add_zero]
    exact Real.one_le_exp hie
  · linarith [hΛ x, (one_div_pos.2 (hy x)).le]
  · linarith [hΛ x, norm_nonneg (d.ν x)]

/-- *The start of a later leg* (§9.2.4 [sc-B19-12] with §10.2.4 [sc-B20-4]): the conclusions
(10.9)–(10.12) at the return that starts a leg give the premises of the leg, at the envelope
`e^{7τT}`, with `i_c = (2 + 7τ)T + log 2` and `i_e = 7τT`. -/
private theorem roundCore_start (C₀ : ℝ) (hC₀ : 5 < C₀) (k : ℕ) (hk : 600 ≤ k)
    (δk δn lamOp Ak : ℝ) (hδk : 0 < δk ∧ δk ≤ 1) (hδn : 0 < δn ∧ δn ≤ 1)
    (hl : 0 < lamOp ∧ lamOp ≤ 1) (hAk : 0 < Ak) :
    ∃ Cin₀ Ap₀ : ℝ, 0 ≤ Cin₀ ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (cg : Spatial.CellGrid l) (d : RespData l)
      (Dc : ℕ → ℝ) (C ρ ρ₀ τ T Cinit A0 Ap lamA env Cin H120p : ℝ) (Hc Hp : ℕ → ℝ)
      (ω : GridSpace (Site l) n Ωs),
      RealSym (r.H0 ω) → 0 < r.γ → r.γ ≤ 1 → r.t 0 = T → Real.log (1 / r.γ) ≤ T → 0 ≤ τ →
      (∀ a, 0 < (r.dat ω 0).y a) →
      TransferConcl cg d (r.dat ω 0) k C ρ ρ₀ τ T Dc Ak (1 / 10 ^ 12) →
      2 ≤ Cinit → 1 ≤ A0 → Ap₀ ≤ Ap → 0 ≤ lamA → Cin₀ ≤ Cin →
      (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j ∧ 0 ≤ Function.update Hp 120 H120p j ∧
        16 * (Dc (j / 2) + 1) ^ 4 ≤ Hc j + Function.update Hp 120 H120p j) →
      δk ^ (4 * k) * (4 * (Dc k + 1) ^ 4) ≤ 1 / 10 ^ 12 → Real.exp (7 * τ * T) ≤ env →
      LegStart (r.dat ω 0) r.γ T k δk δn Cinit A0 Ap lamA lamOp C₀ Hc Hp H120p Cin env
        ((2 + 7 * τ) * T + Real.log 2) (7 * τ * T) := by
  obtain ⟨Cin₀, Ap₀, hCin₀, hRE⟩ := restart_entry C₀ hC₀ k hk δk δn lamOp Ak hδk hδn hl hAk
  refine ⟨Cin₀, Ap₀, hCin₀, ?_⟩
  intro l _ n Ωs _ r cg d Dc C ρ ρ₀ τ T Cinit A0 Ap lamA env Cin H120p Hc Hp ω hRS hγ hγ1 ht hlog hτ
    hy hcon hCi hA0 hAp hlamA hCin hH hR9 henv
  have hm1 : 1 ≤ 1 / r.γ := by rw [le_div_iff₀ hγ, one_mul]; exact hγ1
  have hL0 := Real.log_nonneg hm1
  have hT0 : 0 ≤ T := hL0.trans hlog
  have hh : 0 < (r.dat ω 0).h := ordLegs_dat_h r hγ ω 0
  have hmass : ∀ a, 0 < (r.dat ω 0).mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hfl := hcon.2.2.2.2.2.1
  have hie : 0 ≤ 7 * τ * T := by positivity
  have e : r.dat ω 0 = stateData' (r.H0 ω) r.E r.γ ((r.st ω 0).2, T) := by
    rw [Run.dat, ht]
  have hsc := roundCore_startCap (r.H0 ω) r.E r.γ T (7 * τ * T) (r.st ω 0).2 hRS hγ hie
    (by linarith only [hT0, hL0]) (by rw [← e]; exact hy) (by rw [← e]; exact hfl)
  rw [← e] at hsc
  obtain ⟨hcap, henvle, hmax⟩ := hsc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun G _ _ => hRE l cg G d _ Dc C ρ ρ₀ τ T Cinit A0 Ap lamA env Cin Hc
    (Function.update Hp 120 H120p) hcon hT0 hCi hA0 hAp hlamA hCin hh hmass hH hR9
    (fun a => (hfl a).trans henv), hlog, ?_, fun x x' z => (hcap x x' z).trans
      (Real.exp_le_exp.2 ?_), henvle, hmax⟩
  · linarith only [hlog, hlog2, hie, hT0]
  · linarith only [hlog]

/-- *The union.* If each leg `p < J` fails on `A` with probability at most
`((V² + V + 7)V^{−D} + V^{−88})P(A)`, five global events fail on `A` with conditional probability
`V^{−D}`, `J + 1 ≤ L`, `L ≥ 4` and `D ≥ 91`, then the union fails on `A` with conditional
probability `V^{−80}`, `V = L²`. -/
private theorem roundCore_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : ℕ)
    (hl : (4 : ℝ) ≤ l) (D : ℝ) (hD : 91 ≤ D) (J : ℕ) (hJ : (J : ℝ) + 1 ≤ l) (A : Set Ω)
    (B G : ℕ → Set Ω)
    (hB : ∀ p < J, μ (A ∩ B p) ≤
      ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 7) * ((l : ℝ) ^ 2) ^ (-D) +
        ((l : ℝ) ^ 2) ^ (-88 : ℝ)) * μ A)
    (hG : ∀ i < (5 : ℕ), CondFail l μ A (G i) D) :
    CondFail l μ A {ω | (∃ p < J, ω ∈ B p) ∨ ∃ i < (5 : ℕ), ω ∈ G i} 80 := by
  classical
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV16 : 16 ≤ V := by rw [hV]; nlinarith
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hpow : ∀ x : ℝ, 0 ≤ V ^ x := fun x => Real.rpow_nonneg hV0.le x
  have hleg : ∀ p < J, CondFail l μ A (B p) 87 := by
    intro p hp
    unfold CondFail
    have hc : (V ^ 2 + V + 7) * V ^ (-D) + V ^ (-88 : ℝ) ≤ V ^ (-87 : ℝ) := by
      have e : V ^ (-87 : ℝ) = V * V ^ (-88 : ℝ) := by
        rw [show (-87 : ℝ) = 1 + -88 by norm_num, Real.rpow_add hV0, Real.rpow_one]
      have e2 : V ^ (-88 : ℝ) = V ^ 3 * V ^ (-91 : ℝ) := by
        rw [show (-88 : ℝ) = 3 + -91 by norm_num, Real.rpow_add hV0]
        norm_cast
      have h1 : V ^ (-D) ≤ V ^ (-91 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      have h2 : (V ^ 2 + V + 7) * V ^ (-D) ≤ V ^ 3 * V ^ (-91 : ℝ) :=
        mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hV16 (sq_nonneg V)]) h1 (hpow _)
          (by positivity)
      rw [← e2] at h2
      rw [e]
      nlinarith [hpow (-88)]
    exact (hB p hp).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)
  set C : ℕ → Set Ω := fun k => if k < J then B k else G (k - J) with hC
  have hU := uniform_condFail_biUnion l μ A C (Finset.range (J + 5)) 87 80
    (fun k hk => by
      have hk5 : k < J + 5 := Finset.mem_range.1 hk
      simp only [hC]
      split_ifs with c0
      · exact hleg k c0
      · have h := hG (k - J) (by omega)
        unfold CondFail at h ⊢
        refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)) (by
      rw [Finset.card_range]
      have hJV : ((J + 5 : ℕ) : ℝ) ≤ V ^ (7 : ℝ) := by
        have h2' : V ^ (2 : ℝ) ≤ V ^ (7 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
        rw [Real.rpow_two] at h2'
        have hJ5 : (J : ℝ) + 5 ≤ V ^ 2 := by
          have h1 : (J : ℝ) + 5 ≤ V := by rw [hV]; nlinarith
          exact h1.trans (by nlinarith)
        push_cast
        linarith
      have e : V ^ (-(80 : ℝ)) = V ^ (7 : ℝ) * V ^ (-(87 : ℝ)) := by
        rw [← Real.rpow_add hV0]
        norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_right hJV (hpow _))
  refine uniform_condFail_mono l μ hU fun ω hωA hω => ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_range]
  rcases hω with ⟨p, hp, h⟩ | ⟨i, hi, h⟩
  · exact ⟨p, by omega, by simp only [hC, hp, ite_true]; exact h⟩
  · refine ⟨J + i, by omega, ?_⟩
    simp only [hC, show ¬ J + i < J by omega, ite_false, Nat.add_sub_cancel_left]
    exact h

set_option maxHeartbeats 1000000 in
-- the constants of the run and of the exit of one leg are chosen in one declaration
/-- *First contact on the legs* (§18.2 [re:uniform] with the exit bound of one leg, §9.2.4
[sc-B19-12]) for a run whose returns satisfy (10.9)–(10.12) on given events: on the warm entrance,
with node `0` of leg `0` in the margin guard, outside conditional probability `V^{−80}`, on every
history in the events `Q i`, `1 ≤ i < J`, every node of every leg `p < J`, both ends included, is
alive in the margin guard of the guard `(1/8, c, H, K_V, c)`, and at every return `1 ≤ i ≤ J` the
incoming trace has the estimates `RoundCore_Good` and the form bounds (9.1). -/
theorem roundCore_legs (aH κm κp ρ₀ cK D qin εi Kf Cm ym b B : ℝ) (low : Finset ℕ)
    (K Cjt : ℕ → ℝ) (hCjt : ∀ j, 0 < Cjt j) (hD : 91 ≤ D) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) (hqin : 0 ≤ qin ∧ qin ≤ 1 / 32) (hb : 0 < b ∧ b ≤ B)
    (hlow : 0 ∈ low ∧ 60 ∈ low) (hym : 1 ≤ ym)
    (hRS : ∀ KV K0 K60 K120 : ℝ, RespSourcesStmt' (1 / 8) aH D KV K0 K60 K120) :
    ∃ bo Bo : ℝ, 0 < bo ∧ bo ≤ Bo ∧
    ∃ KV₀ : ℝ, ∀ KV : ℝ, KV₀ ≤ KV → ∃ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) ∧
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ cJ : ℝ, c₀ ≤ cJ →
    ∃ k₀ : ℕ, ∀ m' : ℕ, k₀ ≤ m' → 600 ≤ m' →
    ∃ (Hn : ℝ) (S : ℕ → ℝ), 0 < Hn ∧ Monotone S ∧ (∀ j, 1 ≤ S j) ∧
      (∀ j : ℕ, j ≤ 30 → S j = 2 * Slo j) ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ min (1 / 40000) (1 / (1000 * ((m' : ℝ) + 15))) →
    ∀ αret : ℝ, 0 < αret → αret ≤ τ / 10 ^ 5 →
    ∃ C1 : ℝ, 834 ≤ C1 ∧ ∃ Rs : ℝ, 2 ≤ Rs ∧ ∀ Ck : ℝ, ∃ An : ℝ, 0 < An ∧
    ∀ Ak Ct : ℝ, 0 < Ak → 0 < Ct → ∃ Hlow : ℝ, 1 ≤ Hlow ∧
    ∀ Ac : ℝ, Hlow ≤ Ac → ∃ cp δj a0 a1 cs η Ca amax : ℝ, 0 < cp ∧ 0 < δj ∧ 0 < a0 ∧
      0 < a1 ∧ 0 < cs ∧ cs ≤ 1 ∧ 0 < η ∧ 1 ≤ Ca ∧ 0 < amax ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (F : RoundCore_Fam l n Ωs) (Ng tw : ℝ) (T gc : ℕ → ℝ) (rk : ℕ → ℕ)
      (cg : ℕ → Spatial.CellGrid l) (G0 : Spatial.CellGrid l) (m : ℂ)
      (A : Set (GridSpace (Site l) n Ωs)), R.OK → R.ret R.J < n →
      (∀ i, RunHyps (R.leg i) ⟨1 / 8, cJ, Ac, KV, cJ⟩ aH Ng N0 AF D) →
      (∀ p < R.J, ∀ c, Measurable[gridPast (R.ret p)] fun ω => F.cmp p c ω) →
      (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) → T 0 = tw → C1 * (1 + tw) ≤ T 1 →
      (∀ i, 1 ≤ i → i < R.J → Rs * T i ≤ T (i + 1)) → Real.log (1 / (R.leg 0).γ) ≤ tw →
      gc 0 = T 0 → (∀ p, 1 ≤ p → p < R.J → Real.log (1 / (R.leg 0).γ) ≤ gc p ∧
        gc p ≤ (2 + 7 * τ) * T p + Real.log 2) →
      T R.J ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
      pVol l * (R.leg 0).γ ≤ cp →
      (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ ≤ δj →
      (∀ i, ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0) →
      (∀ p < R.J, ∀ c ω, c < F.nc p →
        OrdComp (F.cmp p c ω) (F.sup p c ω) (rk p) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ p < R.J, ∀ c c' ω, c < F.nc p → c' < F.nc p → c ≠ c' →
        Separated (F.sup p c ω) (F.sup p c' ω) (T (p + 1))) →
      (∀ i, (cg i).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T i))) →
      (∀ i, MeasurableSet[gridPast (R.ret i)] (F.Q i)) →
      (∀ p < R.J, ∀ f < F.num p, ∀ c, SetMeas (R.ret p) (F.S p f c)) →
      (∀ p < R.J, (F.num p : ℝ) * ((l : ℝ) ^ 2) ^ (-D) ≤ ((l : ℝ) ^ 2) ^ (-88 : ℝ)) →
      (∀ p < R.J, ∀ f < F.num p, Ca * Real.sqrt (R.leg 0).γ ≤ F.sc p f ∧ F.sc p f ≤ amax ∧
        Ca ≤ F.sc p f ^ 2 * T (p + 1) ∧
        Ca * (1 + T p) ≤ T (p + 1) ∧
        Ca * (1 + gc p + Real.sqrt (1 + T (p + 1)) + T (p + 1) * Real.sqrt (R.leg 0).γ +
          Real.log (2 + T (p + 1))) ≤ F.sc p f * T (p + 1) ∧
        (F.cl p f : ℝ) * F.sc p f ≤ a1 ∧ (F.cl p f : ℝ) ≤ (l : ℝ) ^ 2) →
      (∀ p < R.J, ∀ f < F.num p, ∀ ω ∈ A,
        ClusterOK (R.leg 0).γ (T (p + 1)) (F.sc p f) η fun c => F.S p f c ω) →
      MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
          low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' Ck G0 ∧
        ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
      (∀ ω ∈ A, ordLegs_In R ω 0 0) →
      (∀ ω ∈ A, ∀ i, i + 1 < R.J → ω ∈ F.Q (i + 1) →
        RoundCore_Good R F cg T αret cs Hn An m' S m ρ₀ κm (i + 1) ω →
        RoundCore_Jump R cg T gc rk m' Ct (min ρ₀ κm) τ
          (fun j => Cjt j * (1 + S j) ^ (2 * j + 6)) Ak ω i) →
      ∃ bad : Set (GridSpace (Site l) n Ωs), CondFail l (gridMeasure P) A bad 80 ∧
        ∀ ω ∈ A, ω ∉ bad → (∀ i, 1 ≤ i → i < R.J → ω ∈ F.Q i) →
          (∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p, ordLegs_In R ω p j) ∧
          ∀ i, 1 ≤ i → i ≤ R.J → RoundCore_Good R F cg T αret cs Hn An m' S m ρ₀ κm i ω ∧
            OpNormLe (analyticQ (R.datAt ω (i - 1) (R.ret i)).G (R.datAt ω (i - 1) (R.ret i)).β)
              (3 / 32) ∧ FormBounds (R.datAt ω (i - 1) (R.ret i)) (cg i) bo Bo := by
  classical
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  have hκ' : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp := ⟨hκ0, hκ14, hκp⟩
  have hD0 : 0 < D := by linarith only [hD]
  set ρ₁ := min ρ₀ κm with hρ₁d
  have hρ₁0 : 0 < ρ₁ := lt_min hρ.1 hκ0
  have hρ₁κ : ρ₁ ≤ κm := min_le_right _ _
  have hρ₁h : ρ₁ ≤ 1 / 2 := (min_le_left _ _).trans hρ.2
  set Cmp := max Cm 0 with hCmp
  have hCmp0 : 0 ≤ Cmp := le_max_right _ _
  have hq : (0 : ℝ) < 1 / 8 ∧ (1 : ℝ) / 8 < 1 := by norm_num
  have hqin8 : 0 ≤ qin ∧ qin < 1 / 8 := ⟨hqin.1, by linarith only [hqin.2]⟩
  -- the comparisons at the nodes of a track
  have hmlo : 0 < 9 / 32 * ρ₁ ^ 2 ∧ 9 / 32 * ρ₁ ^ 2 ≤ 2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2 := by
    refine ⟨by positivity, ?_⟩
    have h1 : ρ₁ ^ 2 ≤ 1 := by nlinarith
    have h2 : (1 : ℝ) ≤ (Cmp + 1) ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ (2 * κp + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul h2 h3 zero_le_one (by positivity)]
  obtain ⟨mlo', mhi', b', B', hmlo', hmm', hb'0, hbB', Cε, hCε, hNC⟩ := legs_nodeComp κm κp
    (9 / 32 * ρ₁ ^ 2) (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0) (K 60) 1 hκ' hmlo hb
    one_pos
  choose! RsF e0F η0F Λ0F hRsF he0F hη0F hΛ0F hNCF using hNC
  obtain ⟨Rst, hRstd⟩ : ∃ Rst : ℝ → ℝ, Rst = fun w => max (RsF w) 1 := ⟨_, rfl⟩
  have hRst1 : ∀ w, 1 ≤ Rst w := fun w => by rw [hRstd]; exact le_max_right _ _
  -- the entries at the returns and the failure bound of one leg
  obtain ⟨Cinit, hCinit, hCinit2, CjE, hCjE, E1⟩ := uniform_legEntries' (1 / 8) hq aH κm κp ρ₀ cK D
    qin εi Kf Cm ym b B low K (by linarith only [hD]) hκ' hρ hqin8 hb hlow hym 6 (by norm_num)
  -- the column constants of the entrance and of the returns
  obtain ⟨Cj, hCjd⟩ : ∃ Cj : ℕ → ℝ, Cj = fun j => max (CjE j) (Cjt j) := ⟨_, rfl⟩
  have hCj : ∀ j, 0 < Cj j := fun j => by rw [hCjd]; exact lt_max_of_lt_left (hCjE j)
  have hC4 : ∀ (Cv : ℕ → ℝ), (∀ j, 0 < Cv j ∧ Cv j ≤ Cj j) → ∀ (j e : ℕ) (x : ℝ), 0 ≤ x →
      (Cv j * x ^ e + 1) ^ 4 ≤ (Cj j * x ^ e + 1) ^ 4 := fun Cv h j e x hx =>
    pow_le_pow_left₀ (add_nonneg (mul_nonneg (h j).1.le (pow_nonneg hx _)) zero_le_one)
      (by linarith only [mul_le_mul_of_nonneg_right (h j).2 (pow_nonneg hx e)]) 4
  have hCvE : ∀ j, 0 < CjE j ∧ CjE j ≤ Cj j := fun j =>
    ⟨hCjE j, by rw [hCjd]; exact le_max_left _ _⟩
  have hCvt : ∀ j, 0 < Cjt j ∧ Cjt j ≤ Cj j := fun j =>
    ⟨hCjt j, by rw [hCjd]; exact le_max_right _ _⟩
  obtain ⟨Hc, hHc, Dj, E2⟩ := roundLegs_good (1 / 8) hq aH κm κp cK D mlo' mhi' b' B'
    Cinit 6 Cε Rst hD0 hRS hκ' ⟨hmlo', hmm'⟩ ⟨hb'0, hbB'⟩ hCinit (by norm_num) hCε hRst1
  have hHc0 : 0 < Hc 0 := hHc 0 (by simp)
  -- the exit of one leg
  set mhie : ℝ := max mhi' (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) with hmhie
  have hmhie0 : 0 ≤ mhie := le_trans (by positivity) (le_max_right _ _)
  obtain ⟨He, hHe, De, KVe, LE⟩ := leg_exit aH D κm κp mlo' mhie b' B' Cinit 6 Cε Rst hD0 hκ'
    ⟨hmlo', hmm'.trans (le_max_left _ _)⟩ ⟨hb'0, hbB'⟩ hCinit (by norm_num) hCε hRst1
  have hHe0 : 0 < He 0 := hHe 0 (by simp)
  refine ⟨b', B', hb'0, hbB', max KVe (144 * mhie), fun KV hKV => ?_⟩
  have hKVe : KVe ≤ KV := (le_max_left _ _).trans hKV
  have hKVm : 144 * mhie ≤ KV := (le_max_right _ _).trans hKV
  obtain ⟨Slo, hSlo, E2⟩ := E2 KV
  refine ⟨Slo, hSlo, ?_⟩
  -- `H⁺` on `{0, 60}` for the return step and for the exit
  have hHp : ∀ (Hcv : ℕ → ℝ) (Dv : ℕ → ℝ → ℝ), 0 < Hcv 0 →
      ∃ Hp : ℕ → ℝ, (∀ j ∈ ({0, 60} : Finset ℕ), 4 * max (K j) 0 ≤ Hp j) ∧
        (∀ j ∈ ({0, 60} : Finset ℕ),
          16 * (Cj (j / 2) * (1 + 2 * Slo (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤ Hp j) ∧
        max (Dv 60 (Hcv 0 + Hp 0)) 0 * Hp 0 / Hcv 0 ≤ Hp 60 := by
    intro Hcv Dv hHcv
    obtain ⟨Hp0, hHp0d⟩ : ∃ Hp0 : ℝ, Hp0 = max (max (4 * max (K 0) 0)
        (16 * (Cj 0 * (1 + 2 * Slo 0) ^ (2 * 0 + 6) + 1) ^ 4)) 1 := ⟨_, rfl⟩
    obtain ⟨Hp60, hHp60d⟩ : ∃ Hp60 : ℝ, Hp60 = max (max (4 * max (K 60) 0)
        (16 * (Cj 30 * (1 + 2 * Slo 30) ^ (2 * 30 + 6) + 1) ^ 4))
        (max (Dv 60 (Hcv 0 + Hp0)) 0 * Hp0 / Hcv 0) := ⟨_, rfl⟩
    have e0 : (fun j : ℕ => if j = 0 then Hp0 else Hp60) 0 = Hp0 := by simp
    have e60 : (fun j : ℕ => if j = 0 then Hp0 else Hp60) 60 = Hp60 := by simp
    refine ⟨fun j => if j = 0 then Hp0 else Hp60, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rw [e0, hHp0d]; exact (le_max_left _ _).trans (le_max_left _ _)
      · rw [e60, hHp60d]; exact (le_max_left _ _).trans (le_max_left _ _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rw [e0, show (0 : ℕ) / 2 = 0 by norm_num, hHp0d]
        exact (le_max_right _ _).trans (le_max_left _ _)
      · rw [e60, show (60 : ℕ) / 2 = 30 by norm_num, hHp60d]
        exact (le_max_right _ _).trans (le_max_left _ _)
    · rw [e0, e60, hHp60d]; exact le_max_right _ _
  obtain ⟨Hp, hHpK, hHpM, hHp60D⟩ := hHp Hc Dj hHc0
  obtain ⟨Hq, hHqK, hHqM, hHq60D⟩ := hHp He De hHe0
  have hHp0 : ∀ j ∈ ({0, 60} : Finset ℕ), 0 ≤ Hp j := fun j hj =>
    (mul_nonneg (by norm_num) (le_max_right _ _)).trans (hHpK j hj)
  have hHq0 : ∀ j ∈ ({0, 60} : Finset ℕ), 0 ≤ Hq j := fun j hj =>
    (mul_nonneg (by norm_num) (le_max_right _ _)).trans (hHqK j hj)
  obtain ⟨ce, hce1, LE⟩ := LE KV hKVe Hq hHq0
  set Se : ℝ := max 1 (He 0 + Hq 0 + (He 60 + Hq 60)) with hSe
  have hSe1 : 1 ≤ Se := le_max_left _ _
  have hSeH : He 0 + Hq 0 + (He 60 + Hq 60) ≤ Se := le_max_right _ _
  set cin : ℝ := 2 * (2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) * Real.sqrt (KV / 2 * (2 * Se)))
    with hcin
  refine ⟨max (max ce 1) (max (8 * Se) cin), (le_max_right _ _).trans (le_max_left _ _),
    fun cJ hcJ => ?_⟩
  have hcJce : ce ≤ cJ := ((le_max_left _ _).trans (le_max_left _ _)).trans hcJ
  have hcJ1 : 1 ≤ cJ := ((le_max_right _ _).trans (le_max_left _ _)).trans hcJ
  have hcJS : 8 * Se ≤ cJ := ((le_max_left _ _).trans (le_max_right _ _)).trans hcJ
  have hcJin : cin ≤ cJ := ((le_max_right _ _).trans (le_max_right _ _)).trans hcJ
  obtain ⟨kr, E2⟩ := E2 Hp hHp0 cJ cJ hcJ1
  obtain ⟨ke, LE⟩ := LE cJ hcJce
  refine ⟨max kr ke, fun m' hmk hm' => ?_⟩
  obtain ⟨δn, hδn0, hδn1, Hn, S, hHn, hSm, hS1, hS30, Cκ, hCκ, E2⟩ :=
    E2 m' ((le_max_left _ _).trans hmk) hm'
  obtain ⟨δne, hδne0, hδne1, LE⟩ := LE m' ((le_max_right _ _).trans hmk) hm'
  refine ⟨Hn, S, hHn, hSm, hS1, hS30, ?_⟩
  intro τ hτ0 hτ1 αret hα0 hα1
  have hτ4 : τ ≤ 1 / 40000 := hτ1.trans (min_le_left _ _)
  obtain ⟨ηsrc, hηsrc⟩ : ∃ ηsrc : ℝ, ηsrc = 1 / (401 * (Cκ + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < ηsrc := by rw [hηsrc]; positivity
  have hηC : (Cκ + 1) * ηsrc < 1 / 400 := by
    have hC : Cκ + 1 ≠ 0 := by positivity
    have e : (Cκ + 1) * (1 / (401 * (Cκ + 1))) = 1 / 401 := by field_simp
    rw [hηsrc, e]
    norm_num
  obtain ⟨C1E, hC1E, E1⟩ := E1 m' Hn S hm' hHn hSm hS1 τ hτ0 hτ1 αret hα0 hα1
  -- `C₁` and `R_*`
  obtain ⟨C1, hC1d⟩ : ∃ C1 : ℝ, C1 = max (max (max 834 C1E) (400 * Cκ))
      (max (max ((3 + 100 * Cinit) / ηsrc) (70 * (4 + max εi 0 + Real.log (2 * max Kf 1)) / αret))
        (max εi 0 + 1)) := ⟨_, rfl⟩
  have hC1a : 834 ≤ C1 := by
    rw [hC1d]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC1b : C1E ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC1κ : 400 * Cκ ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hC1e : (3 + 100 * Cinit) / ηsrc ≤ C1 := by
    rw [hC1d]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC1f : 70 * (4 + max εi 0 + Real.log (2 * max Kf 1)) / αret ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC1h : max εi 0 + 1 ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Rs, hRsd⟩ : ∃ Rs : ℝ, Rs = max (max 2 ((4 + 100 * Cinit) / ηsrc)) (141 / αret) :=
    ⟨_, rfl⟩
  have hRs2 : 2 ≤ Rs := by rw [hRsd]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hRsη : (4 + 100 * Cinit) / ηsrc ≤ Rs := by
    rw [hRsd]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hRsα : 141 / αret ≤ Rs := by rw [hRsd]; exact le_max_right _ _
  refine ⟨C1, hC1a, Rs, hRs2, fun Ck => ?_⟩
  have hCkp0 : 0 ≤ max Ck 0 := le_max_right _ _
  have E1 := E1 (max Ck 0) hCkp0
  have E2 := E2 αret hα0 ηsrc hη0 hηC
  -- `H₁₂₀⁺`, `W`, `δ_k` for the return step and for the exit
  have h120 : ∀ (Hcv Hpv : ℕ → ℝ) (Dv : ℕ → ℝ → ℝ), 0 < Hcv 0 →
      ∃ H120 : ℝ, 0 ≤ H120 ∧ 4 * (max (K 0) 0 + max Ck 0) ≤ H120 ∧
        max (Dv 120 (Hcv 0 + Hpv 0)) 0 * Hpv 0 / Hcv 0 ≤ H120 ∧
        16 * (Cj 60 * (1 + S 60) ^ (2 * 60 + 6) + 1) ^ 4 ≤ H120 := by
    intro Hcv Hpv Dv _
    refine ⟨max (max (4 * (max (K 0) 0 + max Ck 0))
      (16 * (Cj 60 * (1 + S 60) ^ (2 * 60 + 6) + 1) ^ 4))
      (max (max (Dv 120 (Hcv 0 + Hpv 0)) 0 * Hpv 0 / Hcv 0) 0),
      (le_max_right _ _).trans (le_max_right _ _), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  obtain ⟨H120p, hH0, hHK, hH120D, hH120M⟩ := h120 Hc Hp Dj hHc0
  obtain ⟨H120e, hH0e, hHKe, hH120De, hH120Me⟩ := h120 He Hq De hHe0
  obtain ⟨W, hW1, hWpos, δk0, hδk0, E2⟩ := E2 H120p hH0
  obtain ⟨We, hWe1, hWepos, δk0e, hδk0e, LE⟩ := LE H120e hH0e
  obtain ⟨Q4, hQ4⟩ : ∃ Q4 : ℝ, Q4 = 4 * (Cj m' * (1 + S m') ^ (2 * m' + 6) + 1) ^ 4 := ⟨_, rfl⟩
  have hQ40 : 0 ≤ Q4 := by rw [hQ4]; positivity
  have hδ : ∀ d0 : ℝ, 0 < d0 → ∃ δk : ℝ, 0 < δk ∧ δk ≤ d0 ∧ δk ≤ 1 ∧
      δk ^ (4 * m') * max Ck 0 ≤ 1 / 10 ^ 12 ∧
      δk ^ (4 * m') * (4 * (Cj m' * (1 + S m') ^ (2 * m' + 6) + 1) ^ 4) ≤ 1 / 10 ^ 12 := by
    intro d0 hd0
    obtain ⟨δk, hδkd⟩ : ∃ δk : ℝ, δk = min (min d0 1) (1 / (10 ^ 12 * (max Ck 0 + Q4 + 1))) :=
      ⟨_, rfl⟩
    have hδk : 0 < δk := by rw [hδkd]; exact lt_min (lt_min hd0 one_pos) (by positivity)
    have hδk1 : δk ≤ 1 := by rw [hδkd]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hδkX : δk ≤ 1 / (10 ^ 12 * (max Ck 0 + Q4 + 1)) := by rw [hδkd]; exact min_le_right _ _
    refine ⟨δk, hδk, by rw [hδkd]; exact (min_le_left _ _).trans (min_le_left _ _), hδk1,
      ordLegs_row_pow hδk hδk1 hδkX hCkp0 (le_add_of_nonneg_right hQ40) (by omega), ?_⟩
    rw [← hQ4]
    exact ordLegs_row_pow hδk hδk1 hδkX hQ40 (le_add_of_nonneg_left hCkp0) (by omega)
  obtain ⟨δk, hδk, hδkle, hδk1, hδkC, hδkD⟩ := hδ δk0 hδk0
  obtain ⟨δke, hδke, hδkele, hδke1, hδkCe, hδkDe⟩ := hδ δk0e hδk0e
  obtain ⟨lamOp, D1, lamA, hlo0, hlo1, hlA, hlAD, A0, hA0, An, hAn, E2⟩ := E2 δk hδk hδkle
  obtain ⟨lamOpe, D1e, lamAe, hloe0, hloe1, hlAe, hlADe, A0e, hA0e, LE⟩ := LE δke hδke hδkele
  refine ⟨An, hAn, fun Ak Ct hAk hCt => ?_⟩
  obtain ⟨_, _, -, -, E1⟩ := E1 An hAn
  have hmarg : ∀ (Hcv Hpv : ℕ → ℝ) (H120 : ℝ), (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hcv j) →
      (∀ j ∈ ({0, 60} : Finset ℕ),
        16 * (Cj (j / 2) * (1 + 2 * Slo (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤ Hpv j) →
      16 * (Cj 60 * (1 + S 60) ^ (2 * 60 + 6) + 1) ^ 4 ≤ H120 →
      ∀ j ∈ ({0, 60, 120} : Finset ℕ),
        16 * (Cj (j / 2) * (1 + S (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤
          Hcv j + Function.update Hpv 120 H120 j := by
    intro Hcv Hpv H120 hHcv hM h120M j hj
    have hj' := hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [Function.update_of_ne (by norm_num), show (0 : ℕ) / 2 = 0 by norm_num,
        hS30 0 (by norm_num)]
      have h := hM 0 (by simp)
      rw [show (0 : ℕ) / 2 = 0 by norm_num] at h
      exact h.trans (le_add_of_nonneg_left (hHcv 0 hj').le)
    · rw [Function.update_of_ne (by norm_num), show (60 : ℕ) / 2 = 30 by norm_num,
        hS30 30 (by norm_num)]
      have h := hM 60 (by simp)
      rw [show (60 : ℕ) / 2 = 30 by norm_num] at h
      exact h.trans (le_add_of_nonneg_left (hHcv 60 hj').le)
    · rw [Function.update_self, show (120 : ℕ) / 2 = 60 by norm_num]
      exact h120M.trans (le_add_of_nonneg_left (hHcv 120 hj').le)
  have hS0 : ∀ j, 0 ≤ 1 + S j := fun j => by linarith only [hS1 j]
  have hmargv : ∀ (Cv : ℕ → ℝ), (∀ j, 0 < Cv j ∧ Cv j ≤ Cj j) → ∀ Hcv Hpv : ℕ → ℝ,
      (∀ j ∈ ({0, 60, 120} : Finset ℕ),
        16 * (Cj (j / 2) * (1 + S (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤ Hcv j + Hpv j) →
      ∀ j ∈ ({0, 60, 120} : Finset ℕ),
        16 * (Cv (j / 2) * (1 + S (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤ Hcv j + Hpv j :=
    fun Cv hCv Hcv Hpv h j hj => (mul_le_mul_of_nonneg_left (hC4 Cv hCv _ _ _ (hS0 _))
      (by norm_num)).trans (h j hj)
  have hδv : ∀ (Cv : ℕ → ℝ), (∀ j, 0 < Cv j ∧ Cv j ≤ Cj j) → ∀ δ : ℝ, 0 < δ →
      δ ^ (4 * m') * (4 * (Cj m' * (1 + S m') ^ (2 * m' + 6) + 1) ^ 4) ≤ 1 / 10 ^ 12 →
      δ ^ (4 * m') * (4 * (Cv m' * (1 + S m') ^ (2 * m' + 6) + 1) ^ 4) ≤ 1 / 10 ^ 12 :=
    fun Cv hCv δ hδ0 h => (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hC4 Cv hCv _ _ _ (hS0 _)) (by norm_num)) (pow_nonneg hδ0.le _)).trans h
  have hmr := hmarg Hc Hp H120p hHc hHpM hH120M
  have hme := hmarg He Hq H120e hHe hHqM hH120Me
  obtain ⟨Cin₀', Ap₀', E1r⟩ := E1 Hc Hp H120p δk δn lamOp hHc hHpK hHK
    (hmargv CjE hCvE Hc _ hmr) hδk hδk1 hδn0 hδn1 hlo0 hlo1 hδkC (hδv CjE hCvE δk hδk hδkD)
  obtain ⟨Cin₁', Ap₁', E1e⟩ := E1 He Hq H120e δke δne lamOpe hHe hHqK hHKe
    (hmargv CjE hCvE He _ hme) hδke hδke1 hδne0 hδne1 hloe0 hloe1 hδkCe
    (hδv CjE hCvE δke hδke hδkDe)
  -- the starts of the later legs
  obtain ⟨Cinr, Aprr, hCinr, RSr⟩ := roundCore_start 6 (by norm_num) m' hm' δk δn lamOp Ak
    ⟨hδk, hδk1⟩ ⟨hδn0, hδn1⟩ ⟨hlo0, hlo1⟩ hAk
  obtain ⟨Cine, Apee, hCine, RSe⟩ := roundCore_start 6 (by norm_num) m' hm' δke δne lamOpe Ak
    ⟨hδke, hδke1⟩ ⟨hδne0, hδne1⟩ ⟨hloe0, hloe1⟩ hAk
  obtain ⟨Cin₀, hCin₀⟩ : ∃ Cin₀ : ℝ, Cin₀ = max Cin₀' Cinr := ⟨_, rfl⟩
  obtain ⟨Cin₁, hCin₁⟩ : ∃ Cin₁ : ℝ, Cin₁ = max Cin₁' Cine := ⟨_, rfl⟩
  obtain ⟨Ap₀, hAp₀⟩ : ∃ Ap₀ : ℝ, Ap₀ = max Ap₀' Aprr := ⟨_, rfl⟩
  obtain ⟨Ap₁, hAp₁⟩ : ∃ Ap₁ : ℝ, Ap₁ = max Ap₁' Apee := ⟨_, rfl⟩
  have hHu : ∀ (Hpv : ℕ → ℝ) (H120 : ℝ), (∀ j ∈ ({0, 60} : Finset ℕ), 0 ≤ Hpv j) → 0 ≤ H120 →
      ∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 ≤ Function.update Hpv 120 H120 j := by
    intro Hpv H120 h1 h2 j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [Function.update_of_ne (by norm_num)]
      exact h1 0 (by simp)
    · rw [Function.update_of_ne (by norm_num)]
      exact h1 60 (by simp)
    · rwa [Function.update_self]
  obtain ⟨Ap0, E2⟩ := E2 Cin₀
  obtain ⟨Ap2, LE⟩ := LE Cin₁
  obtain ⟨Apr, hApr⟩ : ∃ Apr : ℝ, Apr = max Ap₀ Ap0 := ⟨_, rfl⟩
  obtain ⟨Ape, hApe⟩ : ∃ Ape : ℝ, Ape = max (max Ap₁ Ap2) 0 := ⟨_, rfl⟩
  have hApe0 : 0 ≤ Ape := by rw [hApe]; exact le_max_right _ _
  have hApe1 : Ap₁ ≤ Ape := by rw [hApe]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hApe2 : Ap2 ≤ Ape := by rw [hApe]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hApr0 : Ap₀' ≤ Apr := by
    rw [hApr, hAp₀]
    exact (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨cpE1, aE1, hcpE1, haE1, E1r⟩ :=
    E1r Cin₀ A0 Apr lamA (by rw [hCin₀]; exact le_max_left _ _) hA0
      hApr0 hlA.le
  obtain ⟨cpE3, aE3, hcpE3, haE3, E1e⟩ := E1e Cin₁ A0e Ape lamAe
    (by rw [hCin₁]; exact le_max_left _ _) hA0e ((le_max_left _ _).trans (hAp₁ ▸ hApe1)) hlAe.le
  have hAprr : Aprr ≤ Apr := by
    rw [hApr, hAp₀]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hApee : Apee ≤ Ape := (le_max_right _ _).trans (hAp₁ ▸ hApe1)
  have E2 := E2 Apr (by rw [hApr]; exact le_max_right _ _)
  refine ⟨max 1 (A0e + Ape + 1), le_max_left _ _, fun Ac hAc => ?_⟩
  have hAc1 : 1 ≤ Ac := (le_max_left _ _).trans hAc
  have hAcA : A0e + Ape + 1 ≤ Ac := (le_max_right _ _).trans hAc
  obtain ⟨gp, hgpd⟩ : ∃ gp : GuardPar, gp = ⟨1 / 8, cJ, Ac, KV, cJ⟩ := ⟨_, rfl⟩
  have hgpq : gp.q = 1 / 8 := by rw [hgpd]
  have hgpJ : gp.J = cJ := by rw [hgpd]
  have hgp' : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac := by
    rw [hgpd]
    exact ⟨hq.1, hq.2, hcJ1, hAc1⟩
  obtain ⟨a1, cs, η, Ca, amax, CXc, ha1, hcs, hcs1, hη, hCa, hamax, hCXc, cpE2, aE2, hcpE2, haE2,
      E2⟩ :=
    E2 gp hgpq hgpJ (by rw [hgpd]) (by rw [hgpd]) (by rw [hgpd]; exact hAc1)
  obtain ⟨cve, hcve, AFe, LE⟩ := LE Ape hApe2 Ac hAcA
  -- the tolerances of the node comparisons over the accuracies of both legs
  obtain ⟨Wa, hWa⟩ : ∃ Wa : Finset ℝ, Wa = W ∪ We := ⟨_, rfl⟩
  have hWa1 : (1 : ℝ) ∈ Wa := by rw [hWa]; exact Finset.mem_union_left _ hW1
  have hWapos : ∀ w ∈ Wa, 0 < w := fun w hw => by
    rw [hWa] at hw
    rcases Finset.mem_union.1 hw with h | h
    · exact hWpos w h
    · exact hWepos w h
  have hWne : Wa.Nonempty := ⟨1, hWa1⟩
  obtain ⟨e₀, he₀d⟩ : ∃ e₀ : ℝ, e₀ = Wa.inf' hWne e0F := ⟨_, rfl⟩
  obtain ⟨η₀, hη₀d⟩ : ∃ η₀ : ℝ, η₀ = Wa.inf' hWne η0F := ⟨_, rfl⟩
  obtain ⟨Λ₀, hΛ₀d⟩ : ∃ Λ₀ : ℝ, Λ₀ = Wa.inf' hWne Λ0F := ⟨_, rfl⟩
  have he₀ : 0 < e₀ := by rw [he₀d, Finset.lt_inf'_iff]; exact fun w hw => he0F w (hWapos w hw)
  have hη₀ : 0 < η₀ := by rw [hη₀d, Finset.lt_inf'_iff]; exact fun w hw => hη0F w (hWapos w hw)
  have hΛ₀ : 0 < Λ₀ := by rw [hΛ₀d, Finset.lt_inf'_iff]; exact fun w hw => hΛ0F w (hWapos w hw)
  have he₀w : ∀ w ∈ Wa, e₀ ≤ e0F w := fun w hw => by rw [he₀d]; exact Finset.inf'_le _ hw
  have hη₀w : ∀ w ∈ Wa, η₀ ≤ η0F w := fun w hw => by rw [hη₀d]; exact Finset.inf'_le _ hw
  have hΛ₀w : ∀ w ∈ Wa, Λ₀ ≤ Λ0F w := fun w hw => by rw [hΛ₀d]; exact Finset.inf'_le _ hw
  -- the stopped comparison along the legs
  obtain ⟨ηc, Λc, CM, mc, hηc, hΛc, hCM, AFs, SC⟩ := legs_stoppedCompare'' gp hgp' aH κm κp
    (9 / 32 * ρ₁ ^ 2) (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0) (K 60) 1 D hκ' hmlo hb
    one_pos hD0
  obtain ⟨ηt, hηt⟩ : ∃ ηt : ℝ, ηt = min η₀ ηc := ⟨_, rfl⟩
  have hηt0 : 0 < ηt := by rw [hηt]; exact lt_min hη₀ hηc
  have hηtη : ηt ≤ η₀ := by rw [hηt]; exact min_le_left _ _
  have hηtc : ηt ≤ ηc := by rw [hηt]; exact min_le_right _ _
  -- the coefficient of the rows of the clusters
  obtain ⟨cic, hcic⟩ : ∃ cic : ℝ, cic = 4 + max εi 0 + Real.log (2 * max Kf 1) := ⟨_, rfl⟩
  have hKf2 : 0 ≤ Real.log (2 * max Kf 1) :=
    Real.log_nonneg (by linarith only [le_max_right Kf 1])
  have hcic0 : 4 ≤ cic := by
    rw [hcic]
    linarith only [hKf2, le_max_right εi 0]
  obtain ⟨Cb, hCbd⟩ : ∃ Cb : ℝ, Cb = max Ca ((4 + 100 * Cinit + 35 * (1 + cic) + CXc) / η) :=
    ⟨_, rfl⟩
  have hCbη : 4 + 100 * Cinit + 35 * (1 + cic) + CXc ≤ η * Cb := by
    have h := (div_le_iff₀ hη).1 (show _ ≤ Cb from hCbd ▸ le_max_right _ _)
    linarith only [h]
  have hCab : Ca ≤ Cb := hCbd ▸ le_max_left _ _
  obtain ⟨CsM, hCsM, cvol, hcvol, AFM, MR⟩ := masses_returns' gp hgp' aH D ρ₁ (2 * Ct) hD0
    ⟨hρ₁0, hρ₁h⟩
  obtain ⟨CMd, hCMd, AFD, MD⟩ := legs_massDrift gp hgp' aH D hD0
  obtain ⟨CsG, CG, hCsG, hCG, GLn⟩ := legs_gapLine gp hgp' aH D 1 (2 * Ct) hD0 one_pos
    (by positivity)
  obtain ⟨AFG, GLn⟩ := GLn qin hqin.1 (by rw [hgpq]; exact hqin8.2)
  obtain ⟨AFO, OS⟩ := uniform_oneStep_leg (1 / 8) ⟨hq.1.le, hq.2⟩ aH
  obtain ⟨CX, hCX, cvol2, hcvol2, EN⟩ := restart_envelope' (1 / 8) cJ KV cJ hq hcJ1 aH D hD0
  obtain ⟨AFN, EN⟩ := EN gp hgpq hgpJ (by rw [hgpd]) (by rw [hgpd])
  -- the volume, jump and rank coefficients
  have hsmall : ∃ u : ℝ, 0 < u ∧ u ≤ 1 / 2 ∧ u ≤ ρ₁ ∧ u ≤ cvol ∧ u ≤ cvol2 ∧ u ≤ cve ∧
      u ≤ 1 / (|mc| + 1) ∧ u ≤ 1 / (16 * CsM) ∧ u ≤ ηt / (4 * CMd) ∧
      u ≤ 1 / (48 * (CsG * cJ + 1)) ∧ u ≤ 1 / (48 * (CG + 1)) ∧ u ≤ e₀ / (4 * CM) ∧
      u ≤ 1 / max Kf 1 ∧ u ≤ 1 / (CX + 1) ^ 2 := by
    have hfin : ∀ s : List ℝ, (∀ x ∈ s, 0 < x) → ∃ u : ℝ, 0 < u ∧ ∀ x ∈ s, u ≤ x := by
      intro s
      induction s with
      | nil => exact fun _ => ⟨1, one_pos, by simp⟩
      | cons a t ih =>
        intro h
        obtain ⟨u, hu, hut⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        refine ⟨min a u, lt_min (h a (List.mem_cons_self ..)) hu, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hut x hx)
    have hcJ0 : 0 < cJ := lt_of_lt_of_le one_pos hcJ1
    obtain ⟨u, hu, h⟩ := hfin [1 / 2, ρ₁, cvol, cvol2, cve, 1 / (|mc| + 1),
      1 / (16 * CsM), ηt / (4 * CMd), 1 / (48 * (CsG * cJ + 1)), 1 / (48 * (CG + 1)),
      e₀ / (4 * CM), 1 / max Kf 1, 1 / (CX + 1) ^ 2] (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl
        all_goals positivity)
    refine ⟨u, hu, h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
      h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
      h _ (by simp), h _ (by simp)⟩
  obtain ⟨u, hu0, hu2, huρ, huv, huv2, huve, humc, huM, huD, huG1, huG2, huC, huK, huX⟩ :=
    hsmall
  obtain ⟨cp, hcpd⟩ : ∃ cp : ℝ, cp = min (min (min cpE1 cpE2) cpE3)
      (min (u ^ 2) (Real.exp (-(2048 * CX ^ 2 + 100)))) := ⟨_, rfl⟩
  obtain ⟨δj, hδjd⟩ : ∃ δj : ℝ, δj = min (min (1 / (16 * CsM)) (Λ₀ / (2 * Ct)))
      (min (min (Λc / (2 * Ct)) (e₀ / (8 * Ct * CM))) (1 / (48 * (2 * Ct + 1)))) := ⟨_, rfl⟩
  obtain ⟨a0, ha0d⟩ : ∃ a0 : ℝ, a0 = min (min aE1 aE2) aE3 := ⟨_, rfl⟩
  have hcp : 0 < cp := by
    rw [hcpd]
    exact lt_min (lt_min (lt_min hcpE1 hcpE2) hcpE3) (lt_min (by positivity) (Real.exp_pos _))
  have hδj : 0 < δj := by
    rw [hδjd]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have ha0 : 0 < a0 := by
    rw [ha0d]
    exact lt_min (lt_min haE1 haE2) haE3
  refine ⟨cp, δj, a0, a1, cs, η, Cb, min amax 1, hcp, hδj, ha0, ha1, hcs, hcs1, hη, hCa.trans hCab,
    lt_min hamax one_pos, ?_⟩
  have hcp1 : cp ≤ cpE1 := by
    rw [hcpd]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcp2 : cp ≤ cpE2 := by
    rw [hcpd]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcp3 : cp ≤ cpE3 := by rw [hcpd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hcpu : cp ≤ u ^ 2 := by rw [hcpd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcpx : cp ≤ Real.exp (-(2048 * CX ^ 2 + 100)) := by
    rw [hcpd]; exact (min_le_right _ _).trans (min_le_right _ _)
  have ha1 : a0 ≤ aE1 := by rw [ha0d]; exact (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : a0 ≤ aE2 := by rw [ha0d]; exact (min_le_left _ _).trans (min_le_right _ _)
  have ha3 : a0 ≤ aE3 := by rw [ha0d]; exact min_le_right _ _
  have E1r := E1r cp a0 hcp hcp1 ha0 ha1 gp hgpq C1 Rs hC1b (by linarith only [hRs2])
  have E1e := E1e cp a0 hcp hcp3 ha0 ha3 gp hgpq C1 Rs hC1b (by linarith only [hRs2])
  obtain ⟨AFE2, E2⟩ := E2 cp a0 hcp hcp2 ha0 ha2
  -- the field threshold and the size threshold
  refine ⟨max (max (max (max AFE2 AFe) (max AFs AFM)) (max (max AFD AFG) (max AFO AFN))) 0,
    fun AF hAF => ?_⟩
  simp only [max_le_iff] at hAF
  obtain ⟨⟨⟨⟨hAE2, hAEe⟩, hAFs, hAFM⟩, ⟨hAFD, hAFG⟩, hAFO, hAFN⟩, hAF0⟩ := hAF
  obtain ⟨NE2, E2⟩ := E2 AF hAE2
  obtain ⟨Ne, LE⟩ := LE AF hAEe
  obtain ⟨Ns, SC⟩ := SC AF hAFs
  obtain ⟨NM, MR⟩ := MR AF hAFM
  obtain ⟨ND, MD⟩ := MD AF hAFD
  obtain ⟨NG, GLn⟩ := GLn AF hAFG
  obtain ⟨NO, OS⟩ := OS AF hAFO
  obtain ⟨NN, EN⟩ := EN AF hAFN
  refine ⟨max (max (max NE2 Ne) (max Ns NM)) (max (max (max ND NG) (max NO NN))
    (max 5 (4 / ηt))), ?_⟩
  intro l _ n Ωs _ P _ R Fm Ng tw T gc rk cg G0 m A hR hn hH hcomp hHop hT hT0 hT1 hRsT hlog hgc0
    hgc hTJ hγl
    hcpγ hδjγ ha0γ hord hsep hcg hQm hSm' hnum hsc hclu hAm hent hstart hjump
  rw [← hgpd] at hH
  have hret : StrictMono R.ret := hR.1
  obtain ⟨-, hBase0, -, -, hsz, -, -⟩ := hH 0
  obtain ⟨hγ0, hγ1, -, hN0Ng, hlN, -, -, hx, -⟩ := hsz
  simp only [max_le_iff] at hN0Ng
  obtain ⟨⟨⟨hNE2, hNe⟩, hNs, hNM⟩, ⟨⟨hND, hNG⟩, hNO, hNN⟩, hN5, hNη⟩ := hN0Ng
  have hmono : ∀ N', N' ≤ Ng → ∀ i, RunHyps (R.leg i) gp aH Ng N' AF D := fun N' h i => by
    obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, -, s5⟩, h6, h7⟩ := hH i
    exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, h, s5⟩, h6, h7⟩
  -- the scalar rows
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hp1 : 1 ≤ pVol l := by
    unfold pVol
    linarith only [Real.log_nonneg hV1]
  have hpγ : pVol l * (R.leg 0).γ ≤ u ^ 2 := hcpγ.trans hcpu
  have hγp : (R.leg 0).γ ≤ pVol l * (R.leg 0).γ := le_mul_of_one_le_left hγ0.le hp1
  have hsqp : Real.sqrt (pVol l * (R.leg 0).γ) ≤ u := Real.sqrt_le_iff.2 ⟨hu0.le, hpγ⟩
  have hpγu : pVol l * (R.leg 0).γ ≤ u :=
    hpγ.trans (by nlinarith only [hu0, hu2])
  have hγu : (R.leg 0).γ ≤ u := hγp.trans hpγu
  have hsqγ : Real.sqrt (R.leg 0).γ ≤ Real.sqrt (pVol l * (R.leg 0).γ) := Real.sqrt_le_sqrt hγp
  have h2γ : 2 ≤ 1 / (R.leg 0).γ := by
    rw [le_div_iff₀ hγ0]
    linarith only [hγu, hu2]
  have hργ : 1 ≤ ρ₁ * (1 / (R.leg 0).γ) := by
    rw [mul_one_div, le_div_iff₀ hγ0]
    linarith only [hγu, huρ]
  have hvol : ∀ c, u ≤ c → pVol l ≤ c / (R.leg 0).γ := fun c hc => by
    rw [le_div_iff₀ hγ0]
    exact hpγu.trans hc
  have hl2 : (2 : ℝ) ≤ l := h2γ.trans hγl
  have habs : ∀ x : ℝ, u ≤ 1 / (|x| + 1) → x ≤ 1 / (R.leg 0).γ := fun x hx => by
    have h1 := hγu.trans hx
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hγ0]
    nlinarith only [h1, hγ0, le_abs_self x]
  have hmc : mc ≤ 1 / (R.leg 0).γ := habs _ humc
  have hKfγ : max Kf 1 ≤ 1 / (R.leg 0).γ := by
    have h1 := hγu.trans huK
    rw [le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_right _ _))] at h1
    rw [le_div_iff₀ hγ0]
    linarith only [h1]
  have hγX : (R.leg 0).γ ≤ 1 / (CX + 1) ^ 2 := hγu.trans huX
  have hXl : Real.exp (2048 * CX ^ 2 + 100) ≤ l := by
    have h1 : (R.leg 0).γ ≤ Real.exp (-(2048 * CX ^ 2 + 100)) := hγp.trans (hcpγ.trans hcpx)
    refine le_trans ?_ hγl
    rw [le_div_iff₀ hγ0]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hl4 : (4 : ℝ) ≤ l := by
    have := Real.add_one_le_exp (2048 * CX ^ 2 + 100)
    linarith only [this, hXl, sq_nonneg CX]
  have hPbig : 2048 * CX ^ 2 + 100 ≤ pVol l := by
    have h1 : 2048 * CX ^ 2 + 100 ≤ Real.log l :=
      (Real.le_log_iff_exp_le (by linarith only [hl4])).2 hXl
    have h2 : pVol l = 1 + 2 * Real.log l := by
      unfold pVol
      rw [Real.log_pow]
      push_cast
      ring
    linarith only [h1, h2, Real.log_nonneg hl1]
  have hP100 : 100 ≤ pVol l := le_trans (by nlinarith only [sq_nonneg CX]) hPbig
  -- the times
  have hL0 : 0 ≤ Real.log (1 / (R.leg 0).γ) := Real.log_nonneg (by linarith only [h2γ])
  have htw0 : 0 ≤ tw := hL0.trans hlog
  have hC10 : 0 ≤ C1 := by linarith only [hC1a]
  have htwT : 1 + tw ≤ T 1 := by nlinarith only [hT1, hC1a, htw0]
  have hT1C : C1 ≤ T 1 := (le_mul_of_one_le_right hC10 (by linarith only [htw0])).trans hT1
  have hT1pos : 0 < T 1 := by linarith only [hT1C, hC1a]
  obtain ⟨hTA, hTB⟩ := ordLegs_grow T R.J Rs hRs2 hT1pos hRsT
  have hTle : ∀ a, 1 ≤ a → a ≤ R.J → T 1 ≤ T a ∧ T a ≤ T R.J := by
    intro a ha haJ
    refine ⟨hTA a ha haJ, ?_⟩
    rcases lt_or_eq_of_le haJ with hlt | heq
    · have h := hTB a R.J ha hlt le_rfl
      have := hTA a ha haJ
      linarith only [h, this, hT1pos]
    · rw [heq]
  have hJl : (R.J : ℝ) + 1 ≤ l :=
    uniform_returns_le l C1 Rs tw T R.J (by linarith only [hC1a]) htw0 hT1 hRs2 hRsT hTJ
  have hJl2 : (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 := hJl.trans (by nlinarith only [hl1])
  have hTmono : ∀ i j, i ≤ j → T i ≤ T j := fun i j h => by
    rw [hT i, hT j]
    exact chain_time_mono _ (hret.monotone h)
  have hT0le : ∀ i, tw ≤ T i := fun i => hT0 ▸ hTmono 0 i (Nat.zero_le _)
  have hTnn : ∀ i, 0 ≤ T i := fun i => htw0.trans (hT0le i)
  have hlogJ : Real.log (1 / (R.leg 0).γ) ≤ gridTime (R.leg 0).g (R.ret R.J) := by
    rw [← hT]
    exact hlog.trans (hT0le _)
  have hTJ' : gridTime (R.leg 0).g (R.ret R.J) ≤ pVol l / 100 := by
    rw [← hT]
    exact hTJ
  have hk : ∀ i, R.ret 0 + (R.ret i - R.ret 0) = R.ret i := fun i =>
    Nat.add_sub_cancel' (hret.monotone (Nat.zero_le _))
  have hgap1 : ∀ i, i < R.J → 1 ≤ T (i + 1) - T i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hT0]
      exact by linarith only [htwT]
    · have h1 := hRsT i hi0 hi
      have h2 := (hTle i hi0 hi.le).1
      have : 2 * T i ≤ Rs * T i := mul_le_mul_of_nonneg_right hRs2 (by linarith only [h2, hT1pos])
      linarith only [h1, h2, this, hT1C, hC1a]
  -- the entrance
  have hent' : ∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cmp ym m ρ₀
      (1 / 8) b B κm κp G0 low K ∧ ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8 := by
    intro ω hω
    obtain ⟨⟨h1, h2, ⟨h3, h4, h5⟩, h6⟩, -, h7⟩ := hent ω hω
    exact ⟨⟨h1, h2, ⟨h3.trans (le_max_left _ _), h4, h5⟩, h6⟩, h7⟩
  have hentE : ∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B
      κm κp G0 low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' (max Ck 0) G0 ∧
      ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8 := by
    intro ω hω
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hent ω hω
    have hh : 0 < (R.datAt ω 0 (R.ret 0)).h := ordLegs_dat_h (R.leg 0) hγ0 ω _
    exact ⟨h1, ⟨h2.trans (le_max_left _ _), continuationTheoremSteps_cellWeighted_mono h3
      (le_max_left _ _) fun a => mul_nonneg hh.le (sq_nonneg _)⟩, h4⟩
  have hℓ1 : ∀ i, 1 ≤ Spatial.ellAt (1 / (R.leg 0).γ) (T i) := fun i =>
    i9_ell_one hγ0 hγ1 (hTnn i)
  -- the entrance of the first leg
  obtain ⟨R0, hR0, hR0J, hR0ret, hR00, hR0H, hR0B, hR0nc⟩ :=
    roundCore_restart R hR gp aH Ng _ AF D hH
  have hR0d : ∀ ω, R0.datAt ω 0 (R0.ret 0) = R.datAt ω 0 (R.ret 0) := fun ω => by
    unfold LegRun.datAt
    rw [hR00, hR0ret]
  have hno : ∀ {i c : ℕ}, ¬ c < R0.nc i := fun {i c} => by rw [hR0nc]; exact Nat.not_lt_zero c
  have hT0J : T R0.J ≤ pVol l / 100 := by
    rw [hR0J, hT0]
    exact (hT0le _).trans hTJ
  have hE1x := fun (rk' : ℕ → ℕ) => E1r AF _ l n Ωs R0 Ng tw T rk' cg G0 m A hR0 hR0H
    (fun i ω => by rw [hR0B, hR00]; exact hHop 0 ω)
    (fun i => by rw [hR00, hR0ret]; exact hT i) hT0 hT1
    (fun i hi hi' => absurd hi' (by rw [hR0J]; omega)) (by rw [hR00]; exact hlog) hT0J
    (by rw [hR00]; exact hγl) (by rw [hR00]; exact hcpγ)
  have hE1y := fun (rk' : ℕ → ℕ) => E1e AF _ l n Ωs R0 Ng tw T rk' cg G0 m A hR0 hR0H
    (fun i ω => by rw [hR0B, hR00]; exact hHop 0 ω)
    (fun i => by rw [hR00, hR0ret]; exact hT i) hT0 hT1
    (fun i hi hi' => absurd hi' (by rw [hR0J]; omega)) (by rw [hR00]; exact hlog) hT0J
    (by rw [hR00]; exact hγl) (by rw [hR00]; exact hcpγ)
  obtain ⟨hE1a, -⟩ := hE1x rk (fun i => by rw [hR00]; exact ha0γ i) (fun i c ω h => absurd h hno)
    (fun i c c' ω h => absurd h hno) (fun i c ω h => absurd h hno)
    (fun i => by rw [hR00]; exact hcg i) (fun ω hω => by rw [hR0d]; exact hentE ω hω)
  obtain ⟨hE1c, -⟩ := hE1y rk (fun i => by rw [hR00]; exact ha0γ i) (fun i c ω h => absurd h hno)
    (fun i c c' ω h => absurd h hno) (fun i c ω h => absurd h hno)
    (fun i => by rw [hR00]; exact hcg i) (fun ω hω => by rw [hR0d]; exact hentE ω hω)
  rw [hR00] at hE1a hE1c
  -- the events `G_j`: the warm entrance and the common event at the return `j + 1 ≤ J`
  have hRGm : ∀ i, 1 ≤ i → MeasurableSet[gridPast (R.ret i)]
      {ω | i ≤ R.J → RoundCore_Good R Fm cg T αret cs Hn An m' S m ρ₀ κm i ω ∧ ω ∈ Fm.Q i} := by
    intro i hi
    by_cases hiJ : i ≤ R.J
    · simp only [hiJ, true_implies]
      rw [Set.ofPred_and]
      exact (roundCore_good_meas R hR gp ⟨by rw [hgpq]; norm_num, by rw [hgpq]; norm_num⟩ aH Ng _
        AF D hH Fm cg T αret cs Hn An m' S m ρ₀ κm (hcomp (i - 1) (by omega))
        (hSm' (i - 1) (by omega))).inter (hQm i)
    · simp only [hiJ, false_implies, Set.ofPred_true]
      exact @MeasurableSet.univ _ (gridPast (R.ret i))
  obtain ⟨Gj, hGjd⟩ : ∃ Gj : ℕ → Set (GridSpace (Site l) n Ωs), Gj = fun i =>
      if i + 1 < R.J then A ∩ {ω | i + 1 ≤ R.J →
        RoundCore_Good R Fm cg T αret cs Hn An m' S m ρ₀ κm (i + 1) ω ∧ ω ∈ Fm.Q (i + 1)} else ∅ :=
    ⟨_, rfl⟩
  have hGjm : ∀ i, MeasurableSet[gridPast (R.ret (i + 1))] (Gj i) := by
    intro i
    rw [hGjd]
    dsimp only
    split_ifs
    · exact (gridPast_mono (hret.monotone (Nat.zero_le _)) _ hAm).inter
        (hRGm (i + 1) (Nat.succ_pos i))
    · exact @MeasurableSet.empty _ (gridPast (R.ret (i + 1)))
  have hGjmem : ∀ i ω, ω ∈ Gj i ↔
      i + 1 < R.J ∧ ω ∈ A ∧ RoundCore_Good R Fm cg T αret cs Hn An m' S m ρ₀ κm (i + 1) ω ∧
        ω ∈ Fm.Q (i + 1) := by
    intro i ω
    rw [hGjd]
    dsimp only
    split_ifs with h
    · simp only [h, h.le, true_and, true_implies, Set.mem_inter_iff, Set.mem_ofPred_eq]
    · simp only [h, false_and, Set.mem_empty_iff_false]
  have hLT : ∀ i ω, ω ∈ Gj i →
      OpNormLe (R.legQ ω (i + 1) (R.ret (i + 1)) - R.legQ ω i (R.ret (i + 1)))
        (2 * Ct * ((rk i : ℝ) * (R.leg 0).γ)) ∧
      ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₁ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
        Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
          (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ 2 * Ct * ((rk i : ℝ) * (R.leg 0).γ) * Rr := by
    intro i ω hω
    obtain ⟨hi, hωA, hRG, hQi⟩ := (hGjmem i ω).1 hω
    obtain ⟨-, -, -, -, -, -, hQ, -, -, hν, -⟩ := hjump ω hωA i hi hQi hRG
    have e : Ct * (2 * (rk i : ℝ) * (R.leg 0).γ) = 2 * Ct * ((rk i : ℝ) * (R.leg 0).γ) := by
      ring
    rw [e] at hQ hν
    exact ⟨hQ, hν⟩
  obtain ⟨Gr, hGrd⟩ : ∃ Gr : ℕ → Spatial.CellGrid l, Gr = fun j => cg (R.legIdx (R.ret 0 + j)) :=
    ⟨_, rfl⟩
  -- the global failure events: (18.4), (6.1), line 2 of (6.23), the draws
  have hMRr := MR l n Ωs P R Ng (1 / 8) m rk Gj A hR (hmono NM hNM) (hvol cvol huv) hGjm
    (fun i ω hω => (hLT i ω hω).2) hAm (fun ω hω => (hent ω hω).2.2)
  have hMDr := MD l n Ωs P R Ng Gr A hR (hmono ND hND) hJl2 hAm
  have hgapt : ∀ i < R.J, 1 ≤ (R.leg (i + 1)).t 0 - (R.leg i).t 0 := by
    intro i hi
    rw [ordLegs_leg_t R hR, ordLegs_leg_t R hR]
    simp only [Nat.add_zero]
    rw [← hT, ← hT]
    exact hgap1 i hi
  have hGLr := GLn l n Ωs P R Ng rk Gj A hR (hmono NG hNG) hJl2 hgapt hGjm
    (fun i ω hω => (hLT i ω hω).1) hAm (fun ω hω => (hent ω hω).1.1)
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hG5 : CondFail l (gridMeasure P) A
      {ω | ∃ j < n - R.ret 0, ¬ ∀ y, |drawAt ω (R.ret 0 + j) y| ≤ (R.leg 0).x} D := by
    have hDr := continuationTheoremSteps_future P (R.ret 0) (n - R.ret 0) hNg1
      (le_max_of_le_left (by linarith only [hD0]) : (0 : ℝ) ≤ max (D + 2) (AF + 4)) hx A hAm
    unfold CondFail
    refine hDr.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    calc Ng ^ (-(max (D + 2) (AF + 4) + 2)) ≤ Ng ^ (-D) :=
          Real.rpow_le_rpow_of_exponent_le hNg1
            (by linarith only [le_max_left (D + 2) (AF + 4)])
      _ ≤ ((l : ℝ) ^ 2) ^ (-D) :=
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos hV1) hlN (by linarith only [hD0])
  -- the forbidden returns
  obtain ⟨Bd, hBdd⟩ : ∃ Bd : ℕ → Set (GridSpace (Site l) n Ωs), Bd = fun i =>
      if i < R.J then {ω | i ≤ R.J → RoundCore_Good R Fm cg T αret cs Hn An m' S m ρ₀ κm i ω ∧
        ω ∈ Fm.Q i}ᶜ else Set.univ :=
    ⟨_, rfl⟩
  have hBdm : ∀ i, 1 ≤ i → MeasurableSet[gridPast (R.ret i)] (Bd i) := fun i hi => by
    rw [hBdd]
    dsimp only
    split_ifs
    · exact (hRGm i hi).compl
    · exact @MeasurableSet.univ _ (gridPast (R.ret i))
  have hBdn : ∀ i ω, ω ∉ Bd i → i < R.J ∧ RoundCore_Good R Fm cg T αret cs Hn An m' S m ρ₀ κm i ω ∧
      ω ∈ Fm.Q i := by
    intro i ω h
    rw [hBdd] at h
    dsimp only at h
    split_ifs at h with hi
    · exact ⟨hi, not_not.1 h hi.le⟩
    · exact absurd (Set.mem_univ ω) h
  -- the rates of (18.4), the tolerance of (6.1) and the one-step size
  have hsum0 : 0 ≤ (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hγ0.le
  have hδjM : δj ≤ 1 / (16 * CsM) := by
    rw [hδjd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδjΛ : δj ≤ Λ₀ / (2 * Ct) := by
    rw [hδjd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδjc : δj ≤ Λc / (2 * Ct) := by
    rw [hδjd]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδje : δj ≤ e₀ / (8 * Ct * CM) := by
    rw [hδjd]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδjg : δj ≤ 1 / (48 * (2 * Ct + 1)) := by
    rw [hδjd]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hrateM : ∀ i' ≤ R.J, 1 / 8 + CsM * (Real.sqrt (pVol l * (R.leg 0).γ) +
      (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) * (R.leg 0).γ) ≤ 1 / 4 := by
    intro i' hi'
    have hs : (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) ≤ ∑ i'' ∈ Finset.range R.J, (rk i'' : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hi')
        fun _ _ _ => Nat.cast_nonneg _
    have h1 : (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) * (R.leg 0).γ ≤ 1 / (16 * CsM) :=
      (mul_le_mul_of_nonneg_right hs hγ0.le).trans (hδjγ.trans hδjM)
    have h3 : CsM * (Real.sqrt (pVol l * (R.leg 0).γ) +
        (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) * (R.leg 0).γ) ≤
        CsM * (1 / (16 * CsM) + 1 / (16 * CsM)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hsqp.trans huM) h1) hCsM.le
    have h4 : CsM * (1 / (16 * CsM) + 1 / (16 * CsM)) = 1 / 8 := by field_simp; norm_num
    linarith only [h3, h4]
  have hηd : CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ) ≤ ηt / 2 := by
    have h3 : CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ) ≤
        CMd * (ηt / (4 * CMd) + ηt / (4 * CMd)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hsqp.trans huD) (hsqγ.trans (hsqp.trans huD)))
        hCMd.le
    have h4 : CMd * (ηt / (4 * CMd) + ηt / (4 * CMd)) = ηt / 2 := by field_simp; ring
    linarith only [h3, h4]
  have hNg5 : 5 ≤ Ng := hN5
  have hNg0 : 0 < Ng := by linarith only [hNg5]
  have hε0 : 0 ≤ Ng ^ (-(17 : ℝ)) := Real.rpow_nonneg hNg0.le _
  have hεinv : Ng ^ (-(17 : ℝ)) ≤ Ng⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hNg1 (by norm_num)
  have hinv5 : Ng⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hNg5
  have hinvη : Ng⁻¹ ≤ ηt / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hNg0]
    have := (div_le_iff₀ hηt0).1 hNη
    linarith only [this]
  have hε3 : 3 * Ng ^ (-(17 : ℝ)) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this, hεinv, hinv5]
  have hε2 : 2 * Ng ^ (-(17 : ℝ)) ≤ ηt / 2 := by linarith only [hεinv, hinvη]
  -- the errors `λ` of the returns and their sum `Λ`
  obtain ⟨lam, hlamd⟩ : ∃ lam : ℕ → ℝ, lam = fun j =>
      Ct * (2 * (rk (R.legIdx (R.ret 0 + j) - 1) : ℝ) * (R.leg 0).γ) := ⟨_, rfl⟩
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    rw [hlamd]
    exact mul_nonneg hCt.le (mul_nonneg (by positivity) hγ0.le)
  have hlamj : ∀ i < R.J, lam (R.ret (i + 1) - R.ret 0) =
      Ct * (2 * (rk i : ℝ) * (R.leg 0).γ) := by
    intro i hi
    rw [hlamd]
    dsimp only
    rw [(uniform_legIdx_ret R hret hi).1, Nat.add_sub_cancel]
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = 2 * Ct * ((∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ) :=
    ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛd]; exact mul_nonneg (by positivity) hsum0
  have hΛle : ∀ L : ℝ, δj ≤ L / (2 * Ct) → Λ ≤ L := fun L hL => by
    rw [hΛd]
    calc 2 * Ct * ((∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ) ≤
          2 * Ct * (L / (2 * Ct)) :=
          mul_le_mul_of_nonneg_left (hδjγ.trans hL) (by positivity)
      _ = L := by field_simp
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
  have hGr : ∀ i < R.J, (Gr (R.ret (i + 1) - R.ret 0)).Comparable κm κp
      (Spatial.ellAt (1 / (R.leg 0).γ)
        (gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)))) := by
    intro i hi
    rw [hGrd]
    dsimp only
    rw [(uniform_legIdx_ret R hret hi).1, hk, ← hT (i + 1)]
    exact hcg (i + 1)
  have hgapR : ∀ i i', i < R.J → i' < R.J → i < i' →
      1 ≤ gridTime (R.leg 0).g (R.ret 0 + (R.ret (i' + 1) - R.ret 0)) -
        gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)) := by
    intro i i' hi hi' hii'
    rw [hk, hk, ← hT, ← hT]
    have h1 := hTB (i + 1) (i' + 1) (by omega) (by omega) (by omega)
    have h2 := (hTle (i + 1) (by omega) (by omega)).1
    linarith only [h1, h2, hT1C, hC1a]
  -- the basic data, (6.1) and (6.2) of the stopped tracks on the warm entrance
  have hroot := uniform_entrance_root R A tw qin εi Kf Cmp ym m ρ₀ (1 / 8) b B κm κp G0 low K
    (fun ω hω => (hent' ω hω).1)
  have hstop : ∀ ω ∈ A, ∀ k, R.ret 0 + k ≤ R.ret R.J → (∀ j < k, R.ActAt ω j) →
      (∀ j < k, uniform_band R m ρ₁ (ηt / 2) j ω) →
      (∀ i, 1 ≤ i → R.ret i - R.ret 0 < k → ω ∉ Bd i) →
      (trackStopAt (R.legTrack Gr ω) k).BasicHyp (1 / (R.leg 0).γ)
          κm κp (9 / 32 * ρ₁ ^ 2) (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0) (K 60) k ∧
        (trackStopAt (R.legTrack Gr ω) k).MassDrift ηt k ∧
        (trackStopAt (R.legTrack Gr ω) k).Returns (1 / (R.leg 0).γ)
          κm κp 1 Λ lam k := by
    intro ω hω k hkJ hact hband hfree
    obtain ⟨⟨-, -, ⟨hmC, hymm, -⟩, -⟩, -⟩ := hent' ω hω
    obtain ⟨hcons, -⟩ := R.legTrack_consistent Gr gp aH Ng _ AF D hR
      (hH 0) hAF0 ω
    have hstep := fun j hj => OS l n Ωs R gp Ng D Gr ω j hR
      (hmono NO hNO) hgpq hj
    have hRH : ∀ i < R.J, ω ∉ Bd (i + 1) →
        EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0) - 1))
          (R.ret 0 + (R.ret (i + 1) - R.ret 0))) m ρ₁ (1 / 4) →
        (Gr (R.ret (i + 1) - R.ret 0)).ReturnHyp
          ((R.legTrack Gr ω).pre (R.ret (i + 1) - R.ret 0))
          ((R.legTrack Gr ω).dat (R.ret (i + 1) - R.ret 0))
          (lam (R.ret (i + 1) - R.ret 0)) := by
      intro i hi hB _
      obtain ⟨hi', hRG, hQi⟩ := hBdn _ _ hB
      obtain ⟨hys', hys, -, hcon⟩ := hjump ω hω i hi' hQi hRG
      have hβ : ∀ p k, 0 < (R.datAt ω p k).β := fun p k => by
        change 0 < remVar (R.leg p).γ _
        rw [(hR.2.2.1 p).2.1]
        exact mul_pos hγ0 (Real.exp_pos _)
      have h := (transfer_returnHyp _ _ _ _ _ _ _ _ _ _ _ _ hcon
        (by change 0 < 1 / (R.leg i).γ; rw [(hR.2.2.1 i).2.1]; positivity) (hβ _ _) hys' hys
        (by change 1 / (R.leg (i + 1)).γ = 1 / (R.leg i).γ
            rw [(hR.2.2.1 i).2.1, (hR.2.2.1 (i + 1)).2.1])
        (by
          obtain ⟨e1, e2⟩ := uniform_datAt_ret R hR i ω
          rw [e1, e2]
          rfl) (by positivity)).1
      rw [hlamj i hi, hGrd]
      dsimp only [LegRun.legTrack]
      rw [(uniform_legIdx_ret R hret hi).1, (uniform_legIdx_ret R hret hi).2, hk]
      exact h
    have hB := uniform_stop_basic R hR hγ0 Gr ω k m ρ₁ (ηt / 2)
      (Ng ^ (-(17 : ℝ))) tw qin εi Kf Cmp ym ρ₀ b B κm κp G0 low K hκ' ⟨hρ₁0, hρ₁κ⟩ hym hργ h2γ
      hlogJ hTJ' hl2 hε3 hkJ hact hband hstep (hent' ω hω) (hroot ω hω) (hBase0.2 ω) hlow
    refine ⟨hB, ?_, ?_⟩
    · have h := uniform_stop_drift R Gr ω k m ρ₁ (ηt / 2)
        (Ng ^ (-(17 : ℝ))) hε0 hε2 hcons hact hband hstep
      rwa [show 2 * (ηt / 2) = ηt by ring] at h
    · exact uniform_stop_returns R hret Gr ω k m ρ₁ (ηt / 2) κm κp 1
        Λ lam Bd hlam hsum hGr hgapR hfree hband hRH (hB.1 k le_rfl).2.1
  -- the stopped comparison (6.14) along the legs at the fed index `τ°`
  obtain ⟨hτm, hτn, hτJ1, hτcap, hτact, hτband, hτfree⟩ :=
    uniform_tauCirc_feeds R gp aH Ng _ AF D hR hH
      ((hret.monotone (Nat.zero_le _)).trans hn.le) Bd hBdm m ρ₁ (ηt / 2)
  have hτJ : ∀ ω, R.ret 0 + uniform_tauCirc R Bd m ρ₁ (ηt / 2) ω ≤ R.ret R.J := fun ω => by
    have h1 := hτcap ω
    have h2 := min_le_left (R.ret R.J) n
    have h3 : R.ret 0 ≤ R.ret R.J := hret.monotone (Nat.zero_le _)
    omega
  have hfed : ∀ ω ∈ A, _ := fun ω hω => hstop ω hω _ (hτJ ω) (hτact ω) (hτband ω)
    (fun i hi hlt => hτfree ω i hi hlt)
  have hSC := SC l n Ωs P R Ng ηt Λ Gr (fun j _ => lam j)
    (uniform_tauCirc R Bd m ρ₁ (ηt / 2)) A hR (hmono Ns hNs) hmc hηt0.le hηtc hΛ0
    (hΛle Λc hδjc) hτm hτn hτJ1 hτact (fun _ => measurable_const) hAm
    (fun ω hω => (hfed ω hω).1) (fun ω hω => (hfed ω hω).2.1) (fun ω hω => (hfed ω hω).2.2)
  have hrate : CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ) ≤ e₀ := by
    have h1 : Real.sqrt (pVol l * (R.leg 0).γ) ≤ e₀ / (4 * CM) := hsqp.trans huC
    have h2 : pVol l * (R.leg 0).γ ≤ e₀ / (4 * CM) := hpγu.trans huC
    have h3 : Λ ≤ e₀ / (4 * CM) := by
      refine hΛle _ (hδje.trans_eq ?_)
      field_simp
      ring
    have h4 : CM * (e₀ / (4 * CM)) = e₀ / 4 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hCM.le
    simp only [mul_add, h4] at h5 ⊢
    linarith only [h5, he₀]
  -- the legs: the entrance `A_p` of leg `p`, its start set `E_p` and its tracked bounds
  obtain ⟨Ap, hApd⟩ : ∃ Ap : ℕ → Set (GridSpace (Site l) n Ωs), Ap = fun p =>
      A ∩ ({ω | R.ret p - R.ret 0 ≤ R.uStop ω} ∩
        ⋂ i ∈ Finset.Icc 1 p, {ω | i ≤ R.J →
          RoundCore_Good R Fm cg T αret cs Hn An m' S m ρ₀ κm i ω ∧ ω ∈ Fm.Q i}) :=
    ⟨_, rfl⟩
  have hApA : ∀ p, Ap p ⊆ A := fun p ω hω => by rw [hApd] at hω; exact hω.1
  have hApmem : ∀ p ω, ω ∈ Ap p ↔ ω ∈ A ∧ R.ret p - R.ret 0 ≤ R.uStop ω ∧
      ∀ i ∈ Finset.Icc 1 p, i ≤ R.J → RoundCore_Good R Fm cg T αret cs Hn An m' S m ρ₀ κm i ω ∧
        ω ∈ Fm.Q i := by
    intro p ω
    rw [hApd]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  have hApm : ∀ p, MeasurableSet[gridPast (R.ret p)] (Ap p) := by
    intro p
    rw [hApd]
    exact (gridPast_mono (hret.monotone (Nat.zero_le _)) _ hAm).inter
      ((uniform_reach_meas R hR gp aH Ng _ AF D hH p).inter
        (@Finset.measurableSet_biInter _ _ (gridPast (R.ret p)) _ _ fun i hi =>
          gridPast_mono (hret.monotone (Finset.mem_Icc.1 hi).2) _
            (hRGm i (Finset.mem_Icc.1 hi).1)))
  obtain ⟨Ep, hEpd⟩ : ∃ Ep : ℕ → Set (GridSpace (Site l) n Ωs), Ep = fun p =>
      Ap p ∩ {ω | ((R.leg p).st ω 0).1 = true ∧
        ((R.leg p).st ω 0).2 ∈ (R.leg p).guard ω ((R.leg p).k₀ + 0)} := ⟨_, rfl⟩
  have hEpm : ∀ p, MeasurableSet[gridPast ((R.leg p).k₀ + 0)] (Ep p) := by
    intro p
    have h := unifLegGood_aliveGuard_meas (R.leg p) gp aH Ng _ AF D (hH p) 0
    have hA' : MeasurableSet[gridPast ((R.leg p).k₀ + 0)] (Ap p) := by
      rw [hR.2.1 p, Nat.add_zero]
      exact hApm p
    rw [hEpd]
    exact hA'.inter h
  obtain ⟨Trk, hTrkd⟩ : ∃ Trk : ℕ → ℕ → GridSpace (Site l) n Ωs → Prop, Trk = fun p j ω =>
      ∀ G : Spatial.CellGrid l,
      G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
      LegComp ((R.leg p).dat ω j) (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) G κm κp
        mlo' mhi' b' B' Cε Rst Wa := ⟨_, rfl⟩
  have hTrkM : ∀ p j, MeasurableSet[gridPast (R.ret p + j)] {ω | Trk p j ω} := by
    intro p j
    rw [hTrkd]
    exact ordLegs_trk_meas R hR gp aH Ng _ AF D hH p j _ κm κp mlo' mhi' b' B' Cε Rst Wa
  obtain ⟨iec, hiec⟩ : ∃ iec : ℕ → ℝ, iec = fun p =>
      if p = 0 then max εi 0 * tw + Real.log (max Kf 1) else 7 * τ * T p := ⟨_, rfl⟩
  obtain ⟨env, henv⟩ : ∃ env : ℕ → ℕ → ℝ, env = fun p j =>
      2 * Real.exp (iec p + CX * (Real.sqrt (1 + ((R.leg p).t j - (R.leg p).t 0)) +
          ((R.leg p).t j - (R.leg p).t 0) * Real.sqrt (R.leg p).γ) +
        CX * (1 + Real.log (2 + ((R.leg p).t j - (R.leg p).t 0)))) := ⟨_, rfl⟩
  have hγl0 : ∀ p, (R.leg p).γ = (R.leg 0).γ := fun p => (hR.2.2.1 p).2.1
  have htp : ∀ p j, (R.leg p).t j = gridTime (R.leg 0).g (R.ret p + j) := fun p j =>
    ordLegs_leg_t R hR p j
  have htp0 : ∀ p, (R.leg p).t 0 = T p := fun p => by rw [htp, Nat.add_zero, ← hT]
  have htpm : ∀ p j, (R.leg p).t 0 ≤ (R.leg p).t j := fun p j => by
    rw [htp, htp]
    exact chain_time_mono _ (by omega)
  have htpJ : ∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p, (R.leg p).t j ≤ pVol l / 100 := by
    intro p hp j hj
    have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
    have hpJ : R.ret (p + 1) ≤ R.ret R.J := hret.monotone hp
    rw [htp]
    exact (chain_time_mono _ (by omega : R.ret p + j ≤ R.ret R.J)).trans hTJ'
  -- the first envelope of leg `p` is at least `2e^{i_e}`, and the envelopes are at most `L²/4`
  have henv0 : ∀ p, 2 * Real.exp (iec p) ≤ env p 0 := by
    intro p
    rw [henv]
    dsimp only
    rw [sub_self, add_zero, zero_mul, add_zero, add_zero, Real.sqrt_one, mul_one]
    have h2 : 0 ≤ CX * (1 + Real.log 2) :=
      mul_nonneg hCX.le (by linarith only [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)])
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [h2, hCX])) two_pos.le
  have hie : ∀ p < R.J, iec p ≤ pVol l / 50 := by
    intro p hp
    have hJ0 : 1 ≤ R.J := by omega
    have hT1J : T 1 ≤ pVol l / 100 := (hTle 1 le_rfl hJ0).2.trans hTJ
    rw [hiec]
    dsimp only
    split_ifs with h
    · have h1 : max εi 0 * tw ≤ T 1 := by
        refine le_trans ?_ hT1
        exact mul_le_mul (by linarith only [hC1h]) (by linarith only) htw0 hC10
      have h2 : Real.log (max Kf 1) ≤ tw :=
        (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hKfγ).trans hlog
      linarith only [h1, h2, hT1J, htwT]
    · have h1 : T p ≤ pVol l / 100 :=
        (hTle p (Nat.pos_of_ne_zero h) hp.le).2.trans hTJ
      have h2 := mul_le_mul_of_nonneg_right hτ4 (hTnn p)
      linarith only [h1, h2, hTnn p, hP100]
  have henvl : ∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p, env p j ≤ (l : ℝ) ^ 2 / 4 := by
    intro p hp j hj
    have hΔ0 : 0 ≤ (R.leg p).t j - (R.leg p).t 0 := sub_nonneg.2 (htpm p j)
    have hΔ : (R.leg p).t j - (R.leg p).t 0 ≤ pVol l / 100 := by
      have h1 := htpJ p hp j hj
      have h2 : 0 ≤ (R.leg p).t 0 := by rw [htp0]; exact hTnn p
      linarith only [h1, h2]
    have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos hV1
    have e : Real.exp (pVol l - 1) = (l : ℝ) ^ 2 := by
      unfold pVol
      rw [add_sub_cancel_left, Real.exp_log hl0]
    rw [henv]
    dsimp only
    rw [← e, hγl0]
    exact ordLegs_env_row hCX hPbig hΔ0 hΔ hγX (hie p hp)
  -- the start of leg `p` for the step of the return and for the exit
  have hstartj : ∀ p, 1 ≤ p → p < R.J → ∀ ω ∈ Ap p, ∃ d : RespData l,
      (∀ a, 0 < ((R.leg p).dat ω 0).y a) ∧ LogCapLe ((R.leg p).dat ω 0) (gc p) ∧
        TransferConcl (cg p) d ((R.leg p).dat ω 0) m' Ct
        (2 * (rk (p - 1) : ℝ) * (R.leg 0).γ) ρ₁ τ (T p)
        (fun j => Cjt j * (1 + S j) ^ (2 * j + 6)) Ak (1 / 10 ^ 12) := by
    intro p hp0 hp ω hω
    obtain ⟨hωA, -, hRG⟩ := (hApmem p ω).1 hω
    obtain ⟨h1, h2⟩ := hRG p (Finset.mem_Icc.2 ⟨hp0, le_rfl⟩) hp.le
    obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
    have h := hjump ω hωA i hp h2 h1
    have e : R.datAt ω (i + 1) (R.ret (i + 1)) = (R.leg (i + 1)).dat ω 0 := by
      unfold LegRun.datAt
      rw [Nat.sub_self]
    unfold RoundCore_Jump at h
    rw [e] at h
    exact ⟨_, h.2⟩
  have hstart1 : ∀ p, 1 ≤ p → p < R.J → ∀ ω ∈ Ap p, ∀ v : ℝ, Real.exp (7 * τ * T p) ≤ v →
      LegStart ((R.leg p).dat ω 0) (R.leg 0).γ (T p) m' δk δn Cinit A0 Apr lamA lamOp 6 Hc Hp
        H120p Cin₀ v ((2 + 7 * τ) * T p + Real.log 2) (7 * τ * T p) := by
    intro p hp0 hp ω hω v hv
    obtain ⟨d, hy, -, hcon⟩ := hstartj p hp0 hp ω hω
    have h := RSr l n Ωs (R.leg p) (cg p) d _ Ct _ ρ₁ τ (T p) Cinit A0 Apr lamA v Cin₀ H120p Hc Hp
      ω ((hH p).2.1.2 ω) (by rw [hγl0]; exact hγ0) (by rw [hγl0]; exact hγ1) (htp0 p)
      (by rw [hγl0]; exact hlog.trans (hT0le p)) hτ0.le hy hcon hCinit hA0 hAprr hlA.le
      (by rw [hCin₀]; exact le_max_right _ _)
      (fun j hj => ⟨hHc j hj, hHu Hp H120p hHp0 hH0 j hj, hmargv Cjt hCvt Hc _ hmr j hj⟩)
      (hδv Cjt hCvt δk hδk hδkD) hv
    rwa [hγl0] at h
  have hstartr : ∀ p < R.J, ∀ ω ∈ Ap p, ∃ env' : ℝ,
      LegStart ((R.leg p).dat ω 0) (R.leg 0).γ (T p) m' δk δn Cinit A0 Apr lamA lamOp 6 Hc Hp
        H120p Cin₀ env'
        (if p = 0 then (2 + max εi 0) * tw + Real.log (2 * max Kf 1)
          else (2 + 7 * τ) * T p + Real.log 2)
        (if p = 0 then max εi 0 * tw + Real.log (max Kf 1) else 7 * τ * T p) ∧
      env' = if p = 0 then Kf * Real.exp (εi * tw) else Real.exp (7 * τ * T p) := by
    intro p hp ω hω
    obtain ⟨hωA, -, hRG⟩ := (hApmem p ω).1 hω
    refine ⟨_, ?_, rfl⟩
    by_cases h0 : p = 0
    · subst h0
      simp only [ite_true]
      rw [hT0]
      exact hE1a ω hωA _ le_rfl
    · simp only [ite_eq_right h0]
      have hp0 : 1 ≤ p := Nat.pos_of_ne_zero h0
      exact hstart1 p hp0 hp ω hω _ le_rfl
  have hstarte : ∀ p, 1 ≤ p → p < R.J → ∀ ω ∈ Ap p, ∀ v : ℝ, Real.exp (7 * τ * T p) ≤ v →
      LegStart ((R.leg p).dat ω 0) (R.leg 0).γ (T p) m' δke δne Cinit A0e Ape lamAe lamOpe 6 He
        Hq H120e Cin₁ v ((2 + 7 * τ) * T p + Real.log 2) (iec p) := by
    intro p hp0 hp ω hω v hv
    obtain ⟨d, hy, -, hcon⟩ := hstartj p hp0 hp ω hω
    have h := RSe l n Ωs (R.leg p) (cg p) d _ Ct _ ρ₁ τ (T p) Cinit A0e Ape lamAe v Cin₁ H120e He
      Hq ω ((hH p).2.1.2 ω) (by rw [hγl0]; exact hγ0) (by rw [hγl0]; exact hγ1) (htp0 p)
      (by rw [hγl0]; exact hlog.trans (hT0le p)) hτ0.le hy hcon hCinit hA0e hApee hlAe.le
      (by rw [hCin₁]; exact le_max_right _ _)
      (fun j hj => ⟨hHe j hj, hHu Hq H120e hHq0 hH0e j hj, hmargv Cjt hCvt He _ hme j hj⟩)
      (hδv Cjt hCvt δke hδke hδkDe) hv
    rw [hγl0] at h
    have e : iec p = 7 * τ * T p := by
      rw [hiec]
      exact ite_eq_right (by omega)
    rw [e]
    exact h
  have hstartx : ∀ p < R.J, ∀ ω ∈ Ap p, ∀ v : ℝ, 2 * Real.exp (iec p) ≤ v →
      ∃ ic : ℝ, LegStart ((R.leg p).dat ω 0) (R.leg 0).γ (T p) m' δke δne Cinit A0e Ape lamAe
        lamOpe 6 He Hq H120e Cin₁ v ic (iec p) := by
    intro p hp ω hω v hv
    have hv' : Real.exp (iec p) ≤ v := le_trans (by linarith only [Real.exp_pos (iec p)]) hv
    by_cases h0 : p = 0
    · subst h0
      have hωA := hApA 0 hω
      have e : iec 0 = max εi 0 * tw + Real.log (max Kf 1) := by
        rw [hiec]
        exact ite_eq_left rfl
      have hK0 : (0 : ℝ) < max Kf 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hKf : Kf * Real.exp (εi * tw) ≤ Real.exp (iec 0) := by
        rw [e, Real.exp_add, Real.exp_log hK0, mul_comm (Real.exp _)]
        exact mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) htw0))
          (Real.exp_pos _).le hK0.le
      refine ⟨?ic, ?start⟩
      case start =>
        rw [hT0, e]
        exact hE1c ω hωA v (hKf.trans hv')
    · have hp0 : 1 ≤ p := Nat.pos_of_ne_zero h0
      have e : iec p = 7 * τ * T p := by
        rw [hiec]
        exact ite_eq_right h0
      exact ⟨_, hstarte p hp0 hp ω hω v (e ▸ hv')⟩
  -- the estimates at the end of leg `p`
  have hLeg : ∀ p < R.J, ∃ Fl : Set (GridSpace (Site l) n Ωs), gridMeasure P (Ap p ∩ Fl) ≤
      ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) * ((l : ℝ) ^ 2) ^ (-D) +
        ((l : ℝ) ^ 2) ^ (-88 : ℝ)) * gridMeasure P (Ap p) ∧
      ∀ ω ∈ Ap p, ω ∉ Fl → (∀ j ≤ R.ret (p + 1) - R.ret p, ordLegs_AG R ω p j) →
        (∀ j ≤ R.ret (p + 1) - R.ret p, Trk p j ω) →
        RoundLegs_Good (R.datAt ω p (R.ret (p + 1))) (cg (p + 1)) (T (p + 1)) αret Hn An m' S
          (Fm.nc p) (fun c => Fm.cmp p c ω) ∧
        ∀ f < Fm.num p, RoundLegs_Src (R.datAt ω p (R.ret (p + 1))) (fun c => Fm.S p f c ω)
          (R.leg 0).γ cs (Fm.sc p f) (T (p + 1)) (m' + 10) S := by
    intro p hp
    have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
    have hpJ : R.ret (p + 1) ≤ R.ret R.J := hret.monotone hp
    have hk0 : (R.leg p).k₀ = R.ret p := hR.2.1 p
    have hTp := hTle (p + 1) (by omega) (by omega)
    have hTp1 : T (p + 1) ≤ pVol l / 100 := hTp.2.trans hTJ
    have hDj : ∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) (T p) s →
        Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) (T p) s := by
      intro j hj s hlt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · refine ordLegs_row_ceil (hHc 0 (by simp)) (hHc 60 (by simp)) ?_ hlt
        rw [Function.update_of_ne (by norm_num)]
        exact hHp60D
      · refine ordLegs_row_ceil (hHc 0 (by simp)) (hHc 120 (by simp)) ?_ hlt
        rw [Function.update_self]
        exact hH120D
    -- the start of the leg and its rows
    obtain ⟨env', ic, ie, hst, r1, r2, r3, r4, hicb, hgp0⟩ : ∃ env' ic ie : ℝ,
        (∀ ω ∈ Ap p, LegStart ((R.leg p).dat ω 0) (R.leg 0).γ (T p) m' δk δn Cinit A0 Apr lamA
          lamOp 6 Hc Hp H120p Cin₀ env' ic ie) ∧
        (3 + 100 * Cinit) * T p + 1 ≤ ηsrc * T (p + 1) ∧ 400 * Cκ ≤ T (p + 1) ∧
        ie ≤ 100 * Cinit * T p ∧ 35 * (1 + ic) ≤ αret * T (p + 1) / 2 ∧
        ic ≤ cic * (1 + gc p) ∧ 0 ≤ gc p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · -- leg `0` starts at the warm entrance
        have hKf0 : Real.log (max Kf 1) ≤ tw :=
          (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hKfγ).trans hlog
        obtain ⟨r1, r2, r3, r4⟩ := ordLegs_rows_zero htw0 hT1 (by linarith only [hC1a]) hη0 hα0
          hC1e hC1κ hC1f hCinit2 hKf0 (le_max_right _ _) (le_max_right _ _)
        refine ⟨Kf * Real.exp (εi * tw), (2 + max εi 0) * tw + Real.log (2 * max Kf 1),
          max εi 0 * tw + Real.log (max Kf 1), fun ω hω => ?_, ?_, r2, ?_, r4, ?_⟩
        · rw [hT0]
          exact hE1a ω (hApA 0 hω) _ le_rfl
        · rw [hT0]; exact r1
        · rw [hT0]; exact r3
        · rw [hgc0, hT0, hcic]
          have := mul_nonneg hKf2 htw0
          exact ⟨by nlinarith only [this, htw0, le_max_right εi 0, hKf2], htw0⟩
      · obtain ⟨r1, r2, r3⟩ := ordLegs_rows_succ (hC1a.trans (hT1C.trans (hTle p hp0 hp.le).1))
          (hRsT p hp0 hp) hη0 hα0 hτ0 hτ4 hRsη hRsα hCinit
        obtain ⟨g1, g2⟩ := hgc p hp0 hp
        have g0 : 0 ≤ gc p := (Real.log_nonneg ((one_le_div hγ0).2 hγ1)).trans g1
        refine ⟨Real.exp (7 * τ * T p), gc p, 7 * τ * T p, fun ω hω => ?_, r1,
          hC1κ.trans (hT1C.trans hTp.1), r2, ?_, ?_, g0⟩
        · obtain ⟨a1, a2, -, -, a5, a6⟩ := hstart1 p hp0 hp ω hω _ le_rfl
          obtain ⟨-, -, hcap, -⟩ := hstartj p hp0 hp ω hω
          exact ⟨a1, a2, g1, hcap, a5, a6⟩
        · linarith only [r3, g2]
        · have h1 := mul_le_mul_of_nonneg_right hcic0 (show 0 ≤ 1 + gc p by linarith only [g0])
          linarith only [h1, g0]
    obtain ⟨Rec, hRec1, hRec2, hRec3⟩ := E2 l n Ωs P (R.leg p) Ng (T p) (T (p + 1))
      (R.ret (p + 1) - R.ret p) (rk p) (Fm.nc p) (cg (p + 1)) (Fm.cmp p) (Fm.sup p) env' ic ie
      (Trk p) (Ap p) (hmono NE2 hNE2 p) (by omega) (by rw [hk0]; omega) (htp0 p)
      (by rw [htp, Nat.add_sub_cancel' hpp.le, ← hT]) (by rw [hk0]; exact hcomp p hp) hTp1
      (by rw [hγl0]; exact hγl) (by rw [hγl0]; exact hcpγ) (by rw [hγl0]; exact ha0γ p)
      (by rw [hγl0]; exact hord p hp) (hsep p hp) (by rw [hγl0]; exact hcg (p + 1)) r1 r2 r3 r4 hDj
      (by rw [hk0]; exact hApm p) (by rw [hγl0]; exact hst) (by rw [hk0]; exact hTrkM p)
      (by
        intro ω j h G hG
        rw [hTrkd] at h
        rw [hγl0] at hG ⊢
        have h' := h G hG
        exact ⟨h'.1, fun w hw => h'.2 w (by rw [hWa]; exact Finset.mem_union_left _ hw)⟩)
    have hedat : ∀ ω, (R.leg p).dat ω (R.ret (p + 1) - R.ret p) = R.datAt ω p (R.ret (p + 1)) :=
      fun ω => rfl
    have hcl : ∀ f, ∃ bad : Set (GridSpace (Site l) n Ωs), f < Fm.num p →
        CondFail l (gridMeasure P) (Ap p) bad D ∧ ∀ ω ∈ Ap p, ω ∉ Rec → ω ∉ bad →
          (∀ j ≤ R.ret (p + 1) - R.ret p, ordLegs_AG R ω p j) →
          (∀ j ≤ R.ret (p + 1) - R.ret p, Trk p j ω) →
          RoundLegs_Src (R.datAt ω p (R.ret (p + 1))) (fun c => Fm.S p f c ω)
            (R.leg 0).γ cs (Fm.sc p f) (T (p + 1)) (m' + 10) S := by
      intro f
      by_cases hf : f < Fm.num p
      swap
      · exact ⟨∅, fun h => absurd h hf⟩
      obtain ⟨s1, s2, s3, s3', s4, s5, s6⟩ := hsc p hp f hf
      have hsqγ0 : 0 ≤ Real.sqrt (R.leg 0).γ := Real.sqrt_nonneg _
      have hsa : 0 ≤ Fm.sc p f :=
        (mul_nonneg (zero_le_one.trans (hCa.trans hCab)) hsqγ0).trans s1
      obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Real.sqrt (1 + T (p + 1)) +
        T (p + 1) * Real.sqrt (R.leg 0).γ + Real.log (2 + T (p + 1)) := ⟨_, rfl⟩
      have hY0 : 0 ≤ Y := by
        rw [hY]
        have h1 := Real.sqrt_nonneg (1 + T (p + 1))
        have h2 := mul_nonneg (hTnn (p + 1)) hsqγ0
        have h3 := Real.log_nonneg (show 1 ≤ 2 + T (p + 1) by linarith only [hTnn (p + 1)])
        linarith only [h1, h2, h3]
      have s4' : Cb * (1 + gc p + Y) ≤ Fm.sc p f * T (p + 1) := by
        refine le_trans (le_of_eq ?_) s4
        rw [hY]
        ring
      have hX0 : 0 ≤ 1 + gc p + Y := by linarith only [hgp0, hY0]
      have h5 : (4 + 100 * Cinit + 35 * (1 + cic) + CXc) * (1 + gc p + Y) ≤
          η * Fm.sc p f * T (p + 1) := by
        have h1 := mul_le_mul_of_nonneg_right hCbη hX0
        have h2 := mul_le_mul_of_nonneg_left s4' hη.le
        linarith only [h1, h2]
      have hC0 : 0 ≤ Cinit := by linarith only [hCinit]
      have h6 : (4 + 100 * Cinit + 35 * (1 + cic) + CXc) * (1 + T p) ≤ η * T (p + 1) := by
        have h1 := mul_le_mul_of_nonneg_right hCbη (show 0 ≤ 1 + T p by linarith only [hTnn p])
        have h2 := mul_le_mul_of_nonneg_left s3' hη.le
        linarith only [h1, h2]
      have q1 : 0 ≤ Cinit * T p := mul_nonneg hC0 (hTnn p)
      have q2 : 0 ≤ cic * T p := mul_nonneg (by linarith only [hcic0]) (hTnn p)
      have q3 : 0 ≤ CXc * T p := mul_nonneg hCXc.le (hTnn p)
      have t1 : 0 ≤ Cinit * gc p := mul_nonneg hC0 hgp0
      have t2 : 0 ≤ Cinit * Y := mul_nonneg hC0 hY0
      have t3 : 0 ≤ cic * gc p := mul_nonneg (by linarith only [hcic0]) hgp0
      have t4 : 0 ≤ cic * Y := mul_nonneg (by linarith only [hcic0]) hY0
      have t5 : 0 ≤ CXc * gc p := mul_nonneg hCXc.le hgp0
      obtain ⟨bad, hb1, hb2⟩ := hRec3 (Fm.sc p f) (Fm.cl p f) (Fm.S p f)
        (by
          rw [hγl0]
          exact (mul_le_mul_of_nonneg_right hCab hsqγ0).trans s1)
        (s2.trans (min_le_left _ _)) (hCab.trans s3)
        (by linarith only [h6, q1, q2, q3, hTnn p, hC0, hcic0, hCXc])
        (by
          rw [hγl0, ← hY]
          linarith only [h5, hicb, t1, t2, t3, t4, t5, hgp0, hY0, hC0, hcic0, hCXc])
        s5 s6 (by rw [hk0]; exact hSm' p hp f hf)
        (fun ω hω => by rw [hγl0]; exact hclu p hp f hf ω (hApA p hω))
      refine ⟨bad, fun _ => ⟨hb1, fun ω hω h1 h2 h3 h4 => ?_⟩⟩
      have h := hb2 ω hω h1 h2 (fun j hj => by rw [hk0]; exact h3 j hj) h4
      rw [hγl0] at h
      exact h
    choose bad hbad using hcl
    refine ⟨Rec ∪ ⋃ f ∈ Finset.range (Fm.num p), bad f, ?_, fun ω hω hnot hag htr => ?_⟩
    · have hx0 : 0 ≤ ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_nonneg (sq_nonneg _) _
      rw [Set.inter_union_distrib_left, ENNReal.ofReal_add (by positivity)
        (Real.rpow_nonneg (sq_nonneg _) _), add_mul]
      refine (measure_union_le _ _).trans (add_le_add hRec1 ?_)
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun f hf =>
        (hbad f (Finset.mem_range.1 hf)).1).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hnum p hp)
    · have h1 : ω ∉ Rec := fun h => hnot (Or.inl h)
      have h2 : ∀ f < Fm.num p, ω ∉ bad f := fun f hf h =>
        hnot (Or.inr (Set.mem_iUnion₂.2 ⟨f, Finset.mem_range.2 hf, h⟩))
      exact ⟨hRec2 ω hω h1 (fun j hj => by rw [hk0]; exact hag j hj) htr,
        fun f hf => (hbad f hf).2 ω hω h1 (h2 f hf) hag htr⟩
  choose! Fl hFl1 hFl2 using hLeg
  -- the exit of leg `p`
  obtain ⟨Te, hTed⟩ : ∃ Te : ℕ → ℕ → GridSpace (Site l) n Ωs → Prop, Te = fun p j ω =>
      (((R.leg p).st ω j).1 = true →
        OpNormLe (analyticQ ((R.leg p).dat ω j).G ((R.leg p).dat ω j).β) (3 / 32) ∧
          ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp
              (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
            ∀ I, G'.cellMass ((R.leg p).dat ω j).mass I ≤ mhie) ∧
      (((R.leg p).st ω j).1 = true →
        ((R.leg p).st ω j).2 ∈ (R.leg p).guard ω (R.ret p + j) →
        Trk p j ω ∧
          ∀ a, ‖((R.leg p).dat ω j).ν a‖ + 1 / ((R.leg p).dat ω j).y a ≤ env p j) := ⟨_, rfl⟩
  obtain ⟨Ex, hExd⟩ : ∃ Ex : ℕ → Set (GridSpace (Site l) n Ωs), Ex = fun p =>
      {ω | ∃ j ≤ R.ret (p + 1) - R.ret p, (∀ i ≤ j, Te p i ω) ∧ ¬ (((R.leg p).st ω j).1 = true ∧
        ((R.leg p).st ω j).2 ∈ innerGuard (R.leg p) ω ((R.leg p).k₀ + j))} := ⟨_, rfl⟩
  have hEx : ∀ p < R.J, gridMeasure P (Ep p ∩ Ex p) ≤
      ENNReal.ofReal (2 * ((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P (Ep p) := by
    intro p hp
    have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
    have hpJ : R.ret (p + 1) ≤ R.ret R.J := hret.monotone hp
    have hk0 : (R.leg p).k₀ = R.ret p := hR.2.1 p
    have hℓj : ∀ j, 1 ≤ Spatial.ellAt (1 / (R.leg p).γ) ((R.leg p).t j) := fun j => by
      rw [hγl0]
      exact i9_ell_one hγ0 hγ1 (chain_time_nonneg _ _)
    choose Gs hGs using fun j => highImprove_grid l _ (hℓj j)
    have hDj : ∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * He 0 < ceilH (He 0) (Hq 0) (T p) s →
        De j (He 0 + Hq 0) ≤ ceilH (He j) (Function.update Hq 120 H120e j) (T p) s := by
      intro j hj s hlt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · refine ordLegs_row_ceil (hHe 0 (by simp)) (hHe 60 (by simp)) ?_ hlt
        rw [Function.update_of_ne (by norm_num)]
        exact hHq60D
      · refine ordLegs_row_ceil (hHe 0 (by simp)) (hHe 120 (by simp)) ?_ hlt
        rw [Function.update_self]
        exact hH120De
    have h := LE l n Ωs P (R.leg p) Ng (T p) (R.ret (p + 1) - R.ret p) Gs (env p) (Te p) (Ep p)
      (by rw [← hgpd]; exact hmono Ne hNe p) (by rw [hγl0]; exact hvol cve huve)
      (by rw [hk0]; omega) (htpJ p hp _ le_rfl) (by rw [hγl0]; exact hγl) (htp0 p)
      (by rw [hγl0]; exact hlog.trans (hT0le p)) hGs hDj (henvl p hp)
      (by
        have h := hEpm p
        rwa [Nat.add_zero] at h)
      (fun j => by
        rw [hk0, hTed]
        exact ordLegs_exit_meas R hR gp aH Ng _ AF D hH p j κm κp _ mhie (env p j) (Trk p j)
          (hTrkM p j))
      (fun ω hω => by
        rw [hEpd] at hω
        obtain ⟨hωA, -, hg⟩ := hω
        rw [Nat.add_zero] at hg
        obtain ⟨ic, hst⟩ := hstartx p hp ω hωA (env p 0) (henv0 p)
        refine ⟨hg, hst.1 (Gs 0) ?_ (hGs 0).2⟩
        have h := (hGs 0).1
        rwa [hγl0, htp0] at h)
      (fun ω j hj hTe hal => by
        rw [hTed] at hTe
        obtain ⟨h1, h2⟩ := hTe
        refine ⟨(h1 hal).1, fun G' hG' => (h1 hal).2 G' (by rwa [hγl0] at hG'), fun hg => ?_⟩
        rw [hk0] at hg
        obtain ⟨hT', hF⟩ := h2 hal hg
        rw [hTrkd] at hT'
        have hG := (hGs j).1
        rw [hγl0] at hG
        have h' := hT' (Gs j) hG
        rw [hγl0]
        refine ⟨⟨fun G' hG' => ?_, fun w hw => h'.2 w (by
          rw [hWa]; exact Finset.mem_union_right _ hw)⟩, hF⟩
        exact ⟨fun I => ⟨((h'.1 G' hG').1 I).1,
          ((h'.1 G' hG').1 I).2.trans (le_max_left _ _)⟩, (h'.1 G' hG').2⟩)
    rw [hExd]
    exact h
  -- the envelope of leg `p`
  obtain ⟨σ, hσd⟩ : ∃ σ : ℕ → GridSpace (Site l) n Ωs → ℕ, σ = fun p ω =>
      firstBad (fun j ω => ¬ (((R.leg p).st ω j).1 = true ∧
        ((R.leg p).st ω j).2 ∈ (R.leg p).guard ω ((R.leg p).k₀ + j)))
        (R.ret (p + 1) - R.ret p + 1) ω := ⟨_, rfl⟩
  obtain ⟨Ev, hEvd⟩ : ∃ Ev : ℕ → Set (GridSpace (Site l) n Ωs), Ev = fun p =>
      {ω | ∃ j, 0 ≤ j ∧ j < σ p ω ∧ ¬ EnvLe ((R.leg p).dat ω j)
        (iec p + CX * (Real.sqrt (1 + ((R.leg p).t j - (R.leg p).t 0)) +
          ((R.leg p).t j - (R.leg p).t 0) * Real.sqrt (R.leg p).γ))
        (CX * (1 + Real.log (2 + ((R.leg p).t j - (R.leg p).t 0))))} := ⟨_, rfl⟩
  have hEv : ∀ p < R.J, CondFail l (gridMeasure P) (Ep p) (Ev p) D := by
    intro p hp
    have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
    have hpJ : R.ret (p + 1) ≤ R.ret R.J := hret.monotone hp
    have hk0 : (R.leg p).k₀ = R.ret p := hR.2.1 p
    have hstop' : (R.leg p).IsStop (σ p) := by
      rw [hσd]
      refine ⟨fun j => firstBad_measurable gridPast gridPast_mono _ _ (R.leg p).k₀
        (fun j' => (unifLegGood_aliveGuard_meas (R.leg p) gp aH Ng _ AF D (hH p) j').compl) j,
        fun ω => ?_⟩
      have := firstBad_le (fun j ω => ¬ (((R.leg p).st ω j).1 = true ∧
        ((R.leg p).st ω j).2 ∈ (R.leg p).guard ω ((R.leg p).k₀ + j)))
        (R.ret (p + 1) - R.ret p + 1) ω
      dsimp only
      omega
    have halive : (R.leg p).AliveBefore (σ p) := by
      intro ω j hj
      rw [hσd] at hj
      by_contra hc
      refine absurd ((firstBad_le_iff _ _ ω j).2 (Or.inr ⟨j, le_rfl, ?_, hc⟩)) (not_le.2 hj)
      exact (hj.trans_le (firstBad_le _ _ _)).le
    rw [hEvd]
    refine EN l n Ωs P (R.leg p) Ng (σ p) 0 (iec p) (Ep p) (hmono NN hNN p)
      (by rw [hγl0]; exact hvol cvol2 huv2) hstop' halive (hEpm p) fun ω hω => ?_
    rw [hEpd] at hω
    obtain ⟨hωA, hg⟩ := hω
    refine ⟨?_, ?_⟩
    · rw [hσd]
      refine Nat.lt_of_succ_le (ordLegs_le_firstBad _ (K := 1) (by omega) fun v hv => ?_)
      obtain rfl : v = 0 := by omega
      exact not_not.2 hg
    · obtain ⟨ic, hst⟩ := hstartx p hp ω hωA (env p 0) (henv0 p)
      exact hst.2.2.2.2.2
  -- the bad event
  obtain ⟨BL, hBL⟩ : ∃ BL : ℕ → Set (GridSpace (Site l) n Ωs), BL = fun p =>
      (Ap p ∩ Fl p) ∪ (Ep p ∩ Ex p) ∪ (Ep p ∩ Ev p) := ⟨_, rfl⟩
  obtain ⟨BG, hBG⟩ : ∃ BG : ℕ → Set (GridSpace (Site l) n Ωs), BG =
    fun i => if i = 0 then {ω | ¬ (R.legTrack Gr ω).CompareHyp
        (CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ))
        (uniform_tauCirc R Bd m ρ₁ (ηt / 2) ω)}
      else if i = 1 then {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
        (∀ i' < i, ω ∈ Gj i') ∧ R.AliveTo ω i j ∧
        ¬ EmpErr (R.datAt ω i j) m ρ₁ (1 / 8 + CsM * (Real.sqrt (pVol l * (R.leg 0).γ) +
          (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ))}
      else if i = 2 then {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
        R.AliveTo ω i j ∧ ¬ (R.legTrack Gr ω).MassDrift
          (CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ)) (j - R.ret 0)}
      else if i = 3 then {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
        (∀ i' < i, ω ∈ Gj i') ∧ R.AliveTo ω i j ∧
        ¬ OpNormLe (R.legQ ω i j)
          (Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0))) * qin +
            (1 - Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0)))) *
              (gp.q ^ 2 + CsG * gp.J * Real.sqrt (R.leg 0).γ) +
            CG * Real.sqrt (pVol l * (R.leg 0).γ) +
            (2 * Ct) * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ)}
      else {ω | ∃ j < n - R.ret 0, ¬ ∀ y, |drawAt ω (R.ret 0 + j) y| ≤ (R.leg 0).x} := ⟨_, rfl⟩
  refine ⟨{ω | (∃ p < R.J, ω ∈ BL p) ∨ ∃ i < (5 : ℕ), ω ∈ BG i},
    roundCore_union (gridMeasure P) l hl4 D hD R.J hJl A BL BG (fun p hp => ?_) (fun i hi => ?_),
    fun ω hωA hbad hQω => ?_⟩
  · -- the measure of the failures of one leg
    rw [hBL]
    dsimp only
    have hEpA : Ep p ⊆ Ap p := by
      rw [hEpd]
      exact Set.inter_subset_left
    have h1 : gridMeasure P (A ∩ (Ap p ∩ Fl p)) ≤
        ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) * ((l : ℝ) ^ 2) ^ (-D) +
          ((l : ℝ) ^ 2) ^ (-88 : ℝ)) * gridMeasure P A :=
      (measure_mono Set.inter_subset_right).trans ((hFl1 p hp).trans
        (mul_le_mul_right (measure_mono (hApA p)) _))
    have h2 : gridMeasure P (A ∩ (Ep p ∩ Ex p)) ≤
        ENNReal.ofReal (2 * ((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P A :=
      (measure_mono Set.inter_subset_right).trans ((hEx p hp).trans
        (mul_le_mul_right (measure_mono (hEpA.trans (hApA p))) _))
    have h3 : gridMeasure P (A ∩ (Ep p ∩ Ev p)) ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P A :=
      (measure_mono Set.inter_subset_right).trans ((hEv p hp).trans
        (mul_le_mul_right (measure_mono (hEpA.trans (hApA p))) _))
    rw [Set.inter_union_distrib_left, Set.inter_union_distrib_left]
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add h1 h2)) h3).trans_eq ?_)
    have hx0 : 0 ≤ ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_nonneg (sq_nonneg _) _
    have hx1 : 0 ≤ ((l : ℝ) ^ 2) ^ (-88 : ℝ) := Real.rpow_nonneg (sq_nonneg _) _
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  · -- the five global events
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rw [hBG]
    rcases hi' with rfl | rfl | rfl | rfl | rfl
    · exact hSC
    · exact hMRr
    · exact hMDr
    · exact hGLr
    · exact hG5
  · -- the cover
    have hnB : ∀ p < R.J, ω ∉ BL p := fun p hp h => hbad (Or.inl ⟨p, hp, h⟩)
    have hnG : ∀ i < (5 : ℕ), ω ∉ BG i := fun i hi h => hbad (Or.inr ⟨i, hi, h⟩)
    rw [hBL] at hnB
    rw [hBG] at hnG
    dsimp only at hnB
    have hn0 := hnG 0 (by norm_num)
    have hn1 := hnG 1 (by norm_num)
    have hn2 := hnG 2 (by norm_num)
    have hn3 := hnG 3 (by norm_num)
    have hn4 := hnG 4 (by norm_num)
    simp only [ite_true, show (1 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 0 by norm_num,
      show (2 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 1 by norm_num,
      show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num, ite_false]
      at hn0 hn1 hn2 hn3 hn4
    obtain ⟨⟨-, -, ⟨hmC, hymm, -⟩, -⟩, hpt⟩ := hent' ω hωA
    have hm1 : 1 ≤ m.im := hym.trans hymm
    have hdraw : ∀ k, R.ret 0 ≤ k → k < n → ∀ y, |drawAt ω k y| ≤ (R.leg 0).x := by
      intro k h1 h2 y
      by_contra h
      refine hn4 ⟨k - R.ret 0, by omega, fun H => h ?_⟩
      have := H y
      rwa [Nat.add_sub_cancel' h1] at this
    have hsub : ∀ p < R.J, ∀ k, ordLegs_In R ω p k → ordLegs_AG R ω p k := by
      intro p _ k h
      have hbase := (hH p).2.1
      have hγp : 0 < (R.leg p).γ := by rw [hγl0]; exact hγ0
      have hgpp : (R.leg p).gp = gp := (hH p).1
      refine ⟨h.1, innerGuard_subset (R.leg p) hbase.2 hγp ?_ ?_ ?_ ?_ ?_ ω _ h.2⟩
      · rw [hgpp, hgpq]; norm_num
      · rw [hgpp, hgpJ]; linarith only [hcJ1]
      · rw [hgpp, hgpd]; exact hAc1
      · rw [hgpp, hgpd]; change 0 ≤ KV; linarith only [hKVm, hmhie0]
      · rw [hgpp, hgpd]; change 0 ≤ cJ; linarith only [hcJ1]
    have hband0 : uniform_band R m ρ₁ (ηt / 2) 0 ω := by
      have h1 : R.ret 0 < R.ret 1 := hret Nat.zero_lt_one
      have hE : EmpErr (R.datAt ω 0 (R.ret 0)) m ρ₁ (1 / 4) :=
        i9_empErr_mono (uniform_empErr_of_pointwise _ m ρ₁ (1 / 8) (by norm_num) hpt)
          (by norm_num)
      refine ⟨?_, ?_, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
      · rw [ordLegs_legIdx_zero R (show R.ret 0 + 0 < R.ret 1 by omega)]
        exact hE
      · rw [ordLegs_legIdx_zero R (show R.ret 0 + 0 - 1 < R.ret 1 by omega)]
        exact hE
    have hMR' : ¬ ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧ (∀ i' < i, ω ∈ Gj i') ∧
        R.AliveTo ω i j ∧ ¬ EmpErr (R.datAt ω i j) m ρ₁ (1 / 4) := by
      rintro ⟨i, hi, j, h1, h2, h3, h4, h5⟩
      exact hn1 ⟨i, hi, j, h1, h2, h3, h4, fun h => h5 (i9_empErr_mono h (hrateM i hi))⟩
    have hGL' : ¬ ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧ (∀ i' < i, ω ∈ Gj i') ∧
        R.AliveTo ω i j ∧ ¬ OpNormLe (R.legQ ω i j) (3 / 32) := by
      rintro ⟨i, hi, j, h1, h2, h3, h4, h5⟩
      refine hn3 ⟨i, hi, j, h1, h2, h3, h4, fun h => h5 ?_⟩
      set e := Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0))) with he
      have hΔ : 0 ≤ gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0) :=
        sub_nonneg.2 (chain_time_mono _ ((hret.monotone (Nat.zero_le _)).trans h1))
      have he0 : 0 < e := Real.exp_pos _
      have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hΔ])
      have hs : (∑ i' ∈ Finset.range i, (rk i' : ℝ)) ≤ ∑ i' ∈ Finset.range R.J, (rk i' : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hi)
          fun _ _ _ => Nat.cast_nonneg _
      have hs0 : 0 ≤ ∑ i' ∈ Finset.range i, (rk i' : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hd : 2 * Ct * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ ≤ 1 / 48 := by
        have h6 : (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ ≤
            1 / 16 / (3 * (2 * Ct + 1)) := by
          refine ((mul_le_mul_of_nonneg_right hs hγ0.le).trans (hδjγ.trans hδjg)).trans_eq ?_
          field_simp
          ring
        have h7 := ordLegs_frac (by positivity : (0 : ℝ) ≤ 2 * Ct) (by norm_num : (0 : ℝ) ≤ 1 / 16)
          h6
        rw [← mul_assoc] at h7
        linarith only [h7]
      have hd0 : 0 ≤ 2 * Ct * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ :=
        mul_nonneg (mul_nonneg (by positivity) hs0) hγ0.le
      have ha : CsG * gp.J * Real.sqrt (R.leg 0).γ ≤ 1 / 48 := by
        have h6 : Real.sqrt (R.leg 0).γ ≤ 1 / 16 / (3 * (CsG * cJ + 1)) := by
          refine (hsqγ.trans (hsqp.trans huG1)).trans_eq ?_
          field_simp
          ring
        have h7 := ordLegs_frac (mul_nonneg hCsG.le (by linarith only [hcJ1] : (0 : ℝ) ≤ cJ))
          (by norm_num : (0 : ℝ) ≤ 1 / 16) h6
        rw [hgpJ]
        linarith only [h7]
      have ha0' : 0 ≤ CsG * gp.J * Real.sqrt (R.leg 0).γ :=
        mul_nonneg (mul_nonneg hCsG.le (by rw [hgpJ]; linarith only [hcJ1]))
          (Real.sqrt_nonneg _)
      have hc : CG * Real.sqrt (pVol l * (R.leg 0).γ) ≤ 1 / 48 := by
        have h6 : Real.sqrt (pVol l * (R.leg 0).γ) ≤ 1 / 16 / (3 * (CG + 1)) := by
          refine (hsqp.trans huG2).trans_eq ?_
          field_simp
          ring
        have h7 := ordLegs_frac hCG.le (by norm_num : (0 : ℝ) ≤ 1 / 16) h6
        linarith only [h7]
      have hc0 : 0 ≤ CG * Real.sqrt (pVol l * (R.leg 0).γ) :=
        mul_nonneg hCG.le (Real.sqrt_nonneg _)
      have hq2 : gp.q ^ 2 = 1 / 64 := by rw [hgpq]; norm_num
      have h8 : e * qin ≤ e * (1 / 32) := mul_le_mul_of_nonneg_left hqin.2 he0.le
      have h9 : (1 - e) * (gp.q ^ 2 + CsG * gp.J * Real.sqrt (R.leg 0).γ) ≤
          (1 - e) * (7 / 192) :=
        mul_le_mul_of_nonneg_left (by linarith only [hq2, ha]) (by linarith only [he1])
      have h10 : 0 ≤ (1 - e) * (gp.q ^ 2 + CsG * gp.J * Real.sqrt (R.leg 0).γ) :=
        mul_nonneg (by linarith only [he1]) (add_nonneg (sq_nonneg _) ha0')
      have h11 : 0 ≤ e * qin := mul_nonneg he0.le hqin.1
      refine ordLegs_opNormLe_mono ?_ ?_ h
      · linarith only [h10, h11, hc0, hd0]
      · linarith only [h8, h9, hc, hd, he0]
    have hCH : (R.legTrack Gr ω).CompareHyp e₀
        (uniform_tauCirc R Bd m ρ₁ (ηt / 2) ω) :=
      ordLegs_compare_mono _ (not_not.1 hn0) hrate le_rfl
    obtain ⟨hcons, hsn⟩ := R.legTrack_consistent Gr gp aH Ng _ AF D hR
      (hH 0) hAF0 ω
    obtain ⟨F, hFd⟩ : ∃ F : ℕ → ℕ → Prop, F = fun p j =>
        OpNormLe (R.legQ ω p (R.ret p + j)) (3 / 32) ∧
        EmpErr (R.datAt ω p (R.ret p + j)) m ρ₁ (1 / 4) ∧
        ((j < R.ret (p + 1) - R.ret p → ordLegs_AG R ω p j) → Trk p j ω) ∧
        ∀ q < p, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k := ⟨_, rfl⟩
    obtain ⟨Gg, hGgd⟩ : ∃ Gg : ℕ → Prop, Gg = fun i =>
        RoundCore_Good R Fm cg T αret cs Hn An m' S m ρ₀ κm i ω := ⟨_, rfl⟩
    have hFnode : ∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p,
        (∀ q < p, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k) →
        (∀ k < j, ordLegs_AG R ω p k) → ((R.leg p).st ω j).1 = true →
        (∀ i' < p, Gg (i' + 1)) → F p j := by
      intro p hp j hj hfull hpart hal hG
      rw [hGgd] at hG
      rw [hFd]
      dsimp only
      rw [hTrkd]
      suffices h : _ ∧ _ ∧ _ from ⟨h.1, h.2.1, h.2.2, hfull⟩
      refine ordLegs_node κm κp (9 / 32 * ρ₁ ^ 2) (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) b B
        (K 0) (K 60) mlo' mhi' b' B' Cε ηt Λ e₀ Wa hWa1 RsF e0F η0F Λ0F Rst
        ⟨by linarith only [hκ14], by linarith only [hκp]⟩
        (fun w hw => hNCF w (hWapos w hw) l)
        (fun w hw => by rw [hRstd]; exact max_eq_left (hRsF w (hWapos w hw))) hηt0.le
        (fun w hw => hηtη.trans (hη₀w w hw)) hΛ0
        (fun w hw => (hΛle Λ₀ hδjΛ).trans (hΛ₀w w hw)) he₀.le he₀w R hR hγ0 hn
        Gr lam hlam Bd Gj ω m ρ₁
        (CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ)) hdraw hcons hsn
        (hstop ω hωA) hband0 hηd hMR' hn2 hGL' hCH p hp j hj hfull hpart hal
        (fun i' hi' => (hGjmem i' ω).2 ⟨by omega, hωA, hG i' hi',
          hQω _ (by omega) (by omega)⟩) (fun i hi1 hip hB => ?_)
      rw [hBdd] at hB
      dsimp only at hB
      rw [ite_eq_left (show i < R.J by omega)] at hB
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact hB fun _ => ⟨hG i' (by omega), hQω _ (by omega) (by omega)⟩
    have hRGIcc : ∀ p < R.J, (∀ i' < p, Gg (i' + 1)) → ∀ i ∈ Finset.Icc 1 p, i ≤ R.J →
        RoundCore_Good R Fm cg T αret cs Hn An m' S m ρ₀ κm i ω ∧ ω ∈ Fm.Q i := by
      intro p hp h i hi _
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hGgd] at h
      exact ⟨h i' (by omega), hQω _ h1 (by omega)⟩
    -- the estimates at the end of a leg in the guard
    have hend : ∀ p < R.J, (∀ q < p + 1, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k) →
        (∀ i' < p, Gg (i' + 1)) → Gg (p + 1) ∧
          OpNormLe (analyticQ (R.datAt ω p (R.ret (p + 1))).G (R.datAt ω p (R.ret (p + 1))).β)
            (3 / 32) ∧ FormBounds (R.datAt ω p (R.ret (p + 1))) (cg (p + 1)) b' B' := by
      intro p hp hfull hG
      have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
      have hpJ : R.ret (p + 1) ≤ R.ret R.J := hret.monotone hp
      have hreachp : R.ret p - R.ret 0 ≤ R.uStop ω :=
        ordLegs_reach R hR ω hp.le (by omega) (fun q hq => hfull q (by omega)) hdraw
      have hωAp : ω ∈ Ap p := (hApmem p ω).2 ⟨hωA, hreachp, hRGIcc p hp hG⟩
      have hag := hfull p (Nat.lt_succ_self p)
      have hF' : ∀ j ≤ R.ret (p + 1) - R.ret p, F p j := fun j hj =>
        hFnode p hp j hj (fun q hq => hfull q (by omega)) (fun k hk => hag k (by omega))
          (hag j hj).1 hG
      have hTr : ∀ j ≤ R.ret (p + 1) - R.ret p, Trk p j ω := fun j hj => by
        have h := hF' j hj
        rw [hFd] at h
        exact h.2.2.1 fun _ => hag j hj
      have hnFl : ω ∉ Fl p := fun h => hnB p hp (Or.inl (Or.inl ⟨hωAp, h⟩))
      obtain ⟨⟨g1, g2, g3, g4, g5, g6⟩, g7⟩ := hFl2 p hp ω hωAp hnFl hag hTr
      have hlast := hF' _ le_rfl
      rw [hFd] at hlast
      obtain ⟨hQ, hE, -⟩ := hlast
      have e : R.ret p + (R.ret (p + 1) - R.ret p) = R.ret (p + 1) := by omega
      rw [e] at hQ hE
      have hℓ0 : 0 ≤ ellOf (R.datAt ω p (R.ret (p + 1))) := by unfold ellOf; positivity
      refine ⟨?_, hQ, ?_⟩
      · rw [hGgd]
        dsimp only [RoundCore_Good]
        rw [Nat.add_sub_cancel]
        exact ⟨⟨g1, ⟨ordLegs_opNormLe_mono (by norm_num) (by norm_num) hQ, g2, g3, g4⟩,
          uniform_empErr_mono (min_le_left ρ₀ κm) le_rfl hℓ0 hE, g5⟩, hE, g6, g7⟩
      · have h := hTr _ le_rfl
        rw [hTrkd] at h
        have htl : (R.leg p).t (R.ret (p + 1) - R.ret p) = T (p + 1) := by rw [htp, e, ← hT]
        rw [htl] at h
        obtain ⟨G, hG1, -⟩ := highImprove_grid l (Spatial.ellAt (1 / (R.leg 0).γ) (T (p + 1)))
          (i9_ell_one hγ0 hγ1 (hTnn (p + 1)))
        exact ((h G hG1).1 (cg (p + 1)) (hcg (p + 1))).2
    have hcells : ∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p,
        EmpErr (R.datAt ω p (R.ret p + j)) m ρ₁ (1 / 4) →
        0 < ((R.leg p).dat ω j).h →
        ∀ G' : Spatial.CellGrid l,
          G'.Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
          ∀ I, G'.cellMass ((R.leg p).dat ω j).mass I ≤ mhie := by
      intro p hp j hj hE hh G' hG' I
      have hdat : (R.leg p).dat ω j = R.datAt ω p (R.ret p + j) := by
        unfold LegRun.datAt
        rw [Nat.add_sub_cancel_left]
      have hℓe : ellOf ((R.leg p).dat ω j) =
          Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) := by
        rw [hdat, uniform_ellOf_datAt R hR hγ0 (Nat.le_add_right _ _), htp]
      have hsn0 : 0 ≤ (R.leg p).t j := by rw [htp]; exact chain_time_nonneg _ _
      have hℓ1' : 1 ≤ ρ₁ * ellOf ((R.leg p).dat ω j) := by
        rw [hℓe]
        refine hργ.trans (mul_le_mul_of_nonneg_left ?_ hρ₁0.le)
        unfold Spatial.ellAt
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith only [hsn0]))
      have hℓl : ellOf ((R.leg p).dat ω j) ≤ l := by
        rw [hℓe]
        refine uniform_window l _ (T R.J) _ (by positivity) (hlog.trans (hT0le _)) hTJ hl2 ?_
        have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
        have hpJ : R.ret (p + 1) ≤ R.ret R.J := hret.monotone hp
        rw [htp, hT]
        exact chain_time_mono _ (by omega)
      rw [← hℓe] at hG'
      rw [← hdat] at hE
      have h := (uniform_cellMass_bounds ((R.leg p).dat ω j) m ρ₁ (1 / 4) 1 Cmp κm κp G' hh hρ₁0
        hρ₁κ (by linarith only [hκ14, hκp]) (by linarith only [hρ₁h]) hℓ1' hℓl hG' hE
        (by norm_num) hm1 (by norm_num) hmC I).2
      refine h.trans (le_trans ?_ (le_max_right _ _))
      have h1 : (Cmp + 1 / 4) ^ 2 ≤ (Cmp + 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hCmp0]) (by linarith only) 2
      have h2 : (κp + 1) ^ 2 ≤ (2 * κp + 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hκp]) (by linarith only [hκp]) 2
      have h3 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      have h4 : 0 ≤ (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2 := by positivity
      linarith only [h3, h4]
    have hIn : ∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p, ordLegs_In R ω p j := by
      refine ordLegs_cover R hR ω hn hdraw hsub (hstart ω hωA)
        (fun i => (∀ j ≤ R.ret (i - 1 + 1) - R.ret (i - 1), ordLegs_AG R ω (i - 1) j) → Gg i) F
        (fun p hp j hj h1 h2 h3 h4 => hFnode p hp j hj h1 h2 h3 fun i' hi' =>
          h4 i' hi' (by rw [Nat.add_sub_cancel]; exact h1 i' hi')) ?_ ?_ ?_
      · -- the global step at the end of leg `p`
        intro p hp hreach hG hnodes hlast hag
        rw [Nat.add_sub_cancel] at hag
        have hfull : ∀ q < p, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k := by
          rw [hFd] at hlast
          exact hlast.2.2.2
        refine (hend p hp (fun q hq => ?_) fun i' hi' => hG i' hi' (by
          rw [Nat.add_sub_cancel]
          exact hfull i' hi')).1
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | h
        · exact hfull q h
        · rw [h]
          exact hag
      · -- the entry of leg `p + 1` at its first node
        intro p hp hreach hG hF0
        have hpp : R.ret (p + 1) < R.ret (p + 1 + 1) := hret (Nat.lt_succ_self _)
        rw [hFd] at hF0
        obtain ⟨hQ, hE, -, hfull⟩ := hF0
        have hωAp : ω ∈ Ap (p + 1) := (hApmem _ ω).2 ⟨hωA, hreach, hRGIcc _ hp fun i' hi' =>
          hG i' hi' (by rw [Nat.add_sub_cancel]; exact hfull i' hi')⟩
        have hγp : 0 < (R.leg (p + 1)).γ := by rw [hγl0]; exact hγ0
        have hdat : (R.leg (p + 1)).dat ω 0 = R.datAt ω (p + 1) (R.ret (p + 1) + 0) := by
          unfold LegRun.datAt
          rw [Nat.add_sub_cancel_left]
        have hal0 : ((R.leg (p + 1)).st ω 0).1 = true := by
          unfold Run.st
          rfl
        have hh : 0 < ((R.leg (p + 1)).dat ω 0).h := ordLegs_dat_h _ hγp ω 0
        obtain ⟨ic, hst⟩ := hstartx (p + 1) hp ω hωAp (env (p + 1) 0) (henv0 _)
        have hG0 := highImprove_grid l (Spatial.ellAt (1 / (R.leg 0).γ) (T (p + 1))) (hℓ1 _)
        obtain ⟨G, hGc, hGr'⟩ := hG0
        have hent0 := hst.1 G hGc hGr'
        have htests := ordLegs_tests (k := m') (s := T (p + 1)) (i := T (p + 1))
          (by linarith only [hA0e]) hApe0 hlAe.le le_rfl (hHq0 0 (by simp)) (hHq0 60 (by simp))
          (fun a => ordLegs_mass_nonneg _ _ hγp _ a) hent0.1
        obtain ⟨hJ, hGN⟩ := htests
        have htl : (R.leg (p + 1)).t 0 = T (p + 1) := htp0 _
        have hfield : ∀ a, ‖((R.leg (p + 1)).dat ω 0).ν a‖ +
            1 / ((R.leg (p + 1)).dat ω 0).y a ≤ (l : ℝ) ^ 2 / 2 := by
          intro a
          have h1 := hst.2.2.2.2.2 a
          have h2 := henv0 (p + 1)
          have h3 := henvl (p + 1) hp 0 (Nat.zero_le _)
          have h4 := (le_max_left _ _).trans h1
          have h5 := (le_max_right _ _).trans h1
          linarith only [h2, h3, h4, h5, sq_nonneg (l : ℝ)]
        have hhinv : (1 / (R.leg (p + 1)).γ) ^ 2 * Real.exp ((R.leg (p + 1)).t 0) ≤
            (l : ℝ) ^ 2 / 2 := by
          rw [hγl0, htl]
          have h1 : 1 / (R.leg 0).γ ≤ Real.exp (T (p + 1)) := by
            have h2 := hlog.trans (hT0le (p + 1))
            exact (Real.log_le_iff_le_exp (by positivity)).1 h2
          have h3 : (1 / (R.leg 0).γ) ^ 2 * Real.exp (T (p + 1)) ≤ Real.exp (3 * T (p + 1)) := by
            have h4 := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) h1 2) (Real.exp_pos (T (p + 1))).le
            refine h4.trans_eq ?_
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
            ring_nf
          have h5 : T (p + 1) ≤ pVol l / 100 := (hTle (p + 1) (by omega) (by omega)).2.trans hTJ
          have h6 : Real.exp (3 * T (p + 1)) ≤ Real.exp (pVol l - 2) :=
            Real.exp_le_exp.2 (by linarith only [h5, hP100])
          have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos hV1
          have e : Real.exp (pVol l - 1) = (l : ℝ) ^ 2 := by
            unfold pVol
            rw [add_sub_cancel_left, Real.exp_log hl0]
          have h7 : Real.exp (pVol l - 1) = Real.exp (pVol l - 2) * Real.exp 1 := by
            rw [← Real.exp_add]
            ring_nf
          have h8 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ)
            linarith only [this]
          have h9 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (pVol l - 2)).le
          linarith only [h3, h6, e, h7, h9]
        have hdom : (((R.leg (p + 1)).st ω 0).2, (R.leg (p + 1)).t 0) ∈
            rootDomain' ((R.leg (p + 1)).H0 ω) (R.leg (p + 1)).E (R.leg (p + 1)).γ := by
          have hE' : EmpErr ((R.leg (p + 1)).dat ω 0) m ρ₁ (1 / 4) := by rw [hdat]; exact hE
          have hℓl : ρ₁ * ellOf ((R.leg (p + 1)).dat ω 0) ≤ l := by
            have h1 : ellOf ((R.leg (p + 1)).dat ω 0) ≤ l := by
              rw [hdat, uniform_ellOf_datAt R hR hγ0 (Nat.le_add_right _ _), Nat.add_zero, ← hT]
              refine uniform_window l _ (T R.J) _ (by positivity) (hlog.trans (hT0le _)) hTJ hl2 ?_
              exact (hTle (p + 1) (by omega) (by omega)).2
            have h2 : 0 ≤ ellOf ((R.leg (p + 1)).dat ω 0) := by unfold ellOf; positivity
            exact (mul_le_of_le_one_left h2 (by linarith only [hρ₁h])).trans h1
          exact ordLegs_root _ _ _ _ hm1 hℓl hE'
        have hgpx : (R.leg (p + 1)).gp = ⟨1 / 8, cJ, Ac, KV, cJ⟩ := by
          rw [← hgpd]
          exact (hH (p + 1)).1
        unfold ordLegs_In
        rw [← hR.2.1 (p + 1)]
        refine ⟨hal0, ordLegs_inner (R.leg (p + 1)) ω 0 G (A := A0e + Ape) (mhi := mhie)
          (S := Se) (e := 0) hgpx hγp (by rw [hγl0]; exact hγ1) ((hH (p + 1)).2.1.2 ω) hdom
          ?_ hmhie0 (by rw [hγl0, htl]; exact hGc) ?_ hKVm
          (hJ.trans (by linarith only [hSeH, hSe1])) (by linarith only [hSe1]) hcJS ?_
          (by rw [add_zero]; exact hGN) zero_le_one (by linarith only [hA0e, hApe0])
          (by linarith only [hAcA]) hfield hhinv⟩
        · rw [hdat]
          exact hQ
        · exact hcells (p + 1) hp 0 (Nat.zero_le _) hE hh G
            (ordLegs_comparable_mono G (zero_le_one.trans (by
              rw [htl]; exact hℓ1 _)) (by linarith only [hκ14]) (by linarith only [hκp])
              (by rw [htl]; exact hGc))
        · rw [← hcin]
          exact hcJin
      · -- the exit of leg `p`
        intro p hp hreach hG hin0 j hj hpart hal hF
        have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
        have hk0 : (R.leg p).k₀ = R.ret p := hR.2.1 p
        have hfull : ∀ q < p, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k := by
          have h := hF 0 (Nat.zero_le _)
          rw [hFd] at h
          exact h.2.2.2
        have hωAp : ω ∈ Ap p := (hApmem p ω).2 ⟨hωA, hreach, hRGIcc p hp fun i' hi' =>
          hG i' hi' (by rw [Nat.add_sub_cancel]; exact hfull i' hi')⟩
        have hAG0 := hsub p hp 0 hin0
        have hωEp : ω ∈ Ep p := by
          rw [hEpd]
          refine ⟨hωAp, hAG0.1, ?_⟩
          rw [hk0]
          exact hAG0.2
        have hTe : ∀ i ≤ j, Te p i ω := by
          intro i hi
          rw [hTed]
          have hγp : 0 < (R.leg p).γ := by rw [hγl0]; exact hγ0
          have hh : 0 < ((R.leg p).dat ω i).h := ordLegs_dat_h _ hγp ω i
          have hFi := hF i hi
          rw [hFd] at hFi
          obtain ⟨hQ, hE, hTr, -⟩ := hFi
          have hdat : (R.leg p).dat ω i = R.datAt ω p (R.ret p + i) := by
            unfold LegRun.datAt
            rw [Nat.add_sub_cancel_left]
          refine ⟨fun _ => ⟨by rw [hdat]; exact hQ, hcells p hp i (hi.trans hj) hE hh⟩,
            fun hali hgd => ⟨hTr fun _ => ⟨hali, hgd⟩, fun a => ?_⟩⟩
          have hiσ : i < σ p ω := by
            rw [hσd]
            refine Nat.lt_of_succ_le (ordLegs_le_firstBad _ (K := i + 1) (by omega) fun v hv => ?_)
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with h | h
            · have h' := hpart v (h.trans_le hi)
              exact not_not.2 ⟨h'.1, by rw [hk0]; exact h'.2⟩
            · rw [h]
              exact not_not.2 ⟨hali, by rw [hk0]; exact hgd⟩
          have hEnv : EnvLe ((R.leg p).dat ω i)
              (iec p + CX * (Real.sqrt (1 + ((R.leg p).t i - (R.leg p).t 0)) +
                ((R.leg p).t i - (R.leg p).t 0) * Real.sqrt (R.leg p).γ))
              (CX * (1 + Real.log (2 + ((R.leg p).t i - (R.leg p).t 0)))) := by
            by_contra hc
            refine hnB p hp (Or.inr ⟨hωEp, ?_⟩)
            rw [hEvd]
            exact ⟨i, Nat.zero_le _, hiσ, hc⟩
          have hΔ0 : 0 ≤ (R.leg p).t i - (R.leg p).t 0 := sub_nonneg.2 (htpm p i)
          have hc0 : 0 ≤ CX * (1 + Real.log (2 + ((R.leg p).t i - (R.leg p).t 0))) :=
            mul_nonneg hCX.le (by
              have := Real.log_nonneg (show 1 ≤ 2 + ((R.leg p).t i - (R.leg p).t 0) by
                linarith only [hΔ0])
              linarith only [this])
          have h1 := (le_max_left _ _).trans (hEnv a).2
          have h2 := (le_max_right _ _).trans (hEnv a).1
          have h3 := Real.exp_le_exp.2 (le_add_of_nonneg_right hc0 :
            iec p + CX * (Real.sqrt (1 + ((R.leg p).t i - (R.leg p).t 0)) +
                ((R.leg p).t i - (R.leg p).t 0) * Real.sqrt (R.leg p).γ) ≤
              iec p + CX * (Real.sqrt (1 + ((R.leg p).t i - (R.leg p).t 0)) +
                ((R.leg p).t i - (R.leg p).t 0) * Real.sqrt (R.leg p).γ) +
                CX * (1 + Real.log (2 + ((R.leg p).t i - (R.leg p).t 0))))
          rw [henv]
          dsimp only
          linarith only [h1, h2, h3]
        by_contra hno
        refine hnB p hp (Or.inl (Or.inr ⟨hωEp, ?_⟩))
        rw [hExd]
        refine ⟨j, hj, hTe, fun h => hno ⟨h.1, ?_⟩⟩
        have h2 := h.2
        rwa [hk0] at h2
    have hAGall : ∀ p < R.J, ∀ k ≤ R.ret (p + 1) - R.ret p, ordLegs_AG R ω p k :=
      fun p hp k hk => hsub p hp k (hIn p hp k hk)
    have hGall : ∀ p < R.J, Gg (p + 1) := by
      intro p
      induction p using Nat.strong_induction_on with
      | ind p ih =>
        intro hp
        exact (hend p hp (fun q hq => hAGall q (by omega)) fun i' hi' => ih i' hi' (by omega)).1
    refine ⟨hIn, fun i hi1 hiJ => ?_⟩
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    have h := hend p hiJ (fun q hq => hAGall q (by omega)) fun i' hi' => hGall i' (by omega)
    rw [hGgd] at h
    exact h

end Aux

end Anderson2D.Trans

end

end
