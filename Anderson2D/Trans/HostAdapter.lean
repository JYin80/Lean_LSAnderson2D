module

public import Anderson2D.Inner.HostClock
public import Anderson2D.Inner.HostResid
public import Anderson2D.Trans.HostPaths
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.Run

/-!
# The evolution of the short range from the warm host

Proposition 20 [low:M:warm] gives one evolution of §34 with every hypothesis at once.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open Anderson2D.Assign Anderson2D.ShortPath
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### The fields of the evolution from the warm data -/

section Fields

/-- The evolution of §34 of a run: the evolution of the warm data with the nodes of the free
increments. -/
def hostAdapter_host (P : Pre) (pr : CenPar) (R : LegRun P.L P.n (Sd P.n)) : TrnHost :=
  { P.toCen pr R with kf := P.kf }

/-- The levels of §34. -/
def hostAdapter_lev (pr : CenPar) (M : ℝ) : Lev :=
  ⟨lvT pr M, lvU pr M, (Real.log M)⁻¹ ^ 2, lvJ pr M, lvJ pr M + 499, fun j => min j (lvJ pr M),
    lvθ pr M⟩

/-- What the warm stage, the clock and the choice of the constants give for one evolution of
§34. -/
structure HostAdapter_Facts (P : Pre) (lo : TrnLow) (pr : CenPar) (M : ℝ) : Prop where
  /-- The facts common to §§33 and 34. -/
  core : P.Facts lo.toLowPar pr M
  /-- The levels are those of §34. -/
  lev : P.lv = hostAdapter_lev pr M
  /-- The numbers of Proposition 20 [low:M:warm], `a_cap = 1/H₃`, and `M^{.00014} ≥ 32Λ`. -/
  nums : P.Hact = actCost M ∧ P.pu = dPow M (16 / 1000000) ∧ P.pd = dPow M (-(18 / 100000)) ∧
    P.bmax = M / 2 * dPow M (-(105 / 10000)) ∧ 0 ≤ P.rate ∧ P.rate ≤ Real.exp (-Real.log M) ∧
    P.acap = 1 / pr.H₃
  /-- (23.1) [sharp:volumes]. -/
  side : P.L = hostSide P.o M
  /-- The energy lies in the range of §34. -/
  energy : TrnEnergy lo.κ M P.u
  /-- `p ≤ c_vol K` and `100MD^{−.0001} ≤ p`. -/
  vol : pVol P.L ≤ pr.cv * P.F.K ∧ 100 * lastTime M ≤ pVol P.L
  /-- The free root. -/
  root : ∃ (l₀ : ℕ) (_ : NeZero l₀), M ^ 4 ≤ (l₀ : ℝ) ∧ FreeRoot l₀ P.u (1 / P.F.𝔪) P.F.m
  /-- The volumes and the height of the root. -/
  range : TrnRange (lo.Cq + 1) M P.F.K (pVol P.L) ∧ lo.cq ≤ P.Y ∧ P.Y ≤ lo.Cq * Real.log M ∧
    lo.cq * height M P.u ≤ P.Y ∧ P.Y ≤ lo.Cq * height M P.u
  /-- The start of the run. -/
  start : Real.log M ≤ gridTime P.g (P.ret 0) ∧ gridTime P.g (P.ret 0) ≤ 61 * Real.log M
  /-- The return times `T_1, …, T_H, t_1, …, t_500`. -/
  nodes : (∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → gridTime P.g (P.ret j) = lvT pr M j) ∧
    P.ret (lvJ pr M + 500) < P.n
  /-- The 501 free increments. -/
  free : P.ret 0 ≤ P.kf 0 ∧ (∀ i : ℕ, i ≤ 500 → P.kf i < P.kf (i + 1)) ∧ P.kf 501 ≤ P.ret 1 ∧
    remVar (1 / P.F.K) (gridTime P.g (P.kf 0)) - remVar (1 / P.F.K) (gridTime P.g (P.kf 1)) =
      (M ^ (-(2 * lo.D₂ + 130))) ^ 2 ∧
    ∀ s, 1 ≤ s → s ≤ 500 → remVar (1 / P.F.K) (gridTime P.g (P.kf s)) -
      remVar (1 / P.F.K) (gridTime P.g (P.kf (s + 1))) =
        Real.exp (-(40 * roundRtest pr.c₃ pr.C₁ pr.Rs M s))
  /-- The sources at the lengths `k_1, …, k_H, k_*`. -/
  paths : (∀ j, 1 ≤ j → j ≤ lvJ pr M → P.PathLev pr.H₁ (3 / 4 * lo.d₁)
      (pathLen (cPath pr) pr.C₁ pr.Rs M j) (lvU pr M j)) ∧
    P.PathLev pr.H₁ (3 / 4 * lo.d₁) (termLen M) (termU M)
  /-- The start is late: `59Λ ≤ i_w`. -/
  startLate : 59 * Real.log M ≤ gridTime P.g (P.ret 0)
  /-- Every supertile holds a site. -/
  onto : Function.Surjective P.tile

variable {P : Pre} {lo : TrnLow} {pr : CenPar} {M : ℝ}

/-- The two prices of (28.6) [low:M:6] and the residual bounds, on the good set. -/
private theorem hostAdapter_resid (hT : HostAdapter_Facts P lo pr M) {ω : P.Ω} (hω : ω ∈ P.good) :
    TrnResid lo.D₂ M P.F.K P.tile (P.gd ω).marked (P.rs ω) := by
  refine ⟨hT.core.resid_ok ω, fun A hA => ?_⟩
  obtain ⟨-, -, -, b5, -⟩ := hT.core.blocks ω hω
  obtain ⟨-, n1, n2, n3, -⟩ := hT.nums
  have h := b5 A hA
  rw [n1, n2, n3] at h
  have e : (P.rs ω).lr A = blk P.tile (P.Dm ω) A := by
    classical
    simp only [Pre.rs, blockResid, blk, hA, ite_false]
  rw [e]
  exact h

/-- (28.2) [low:M:2] with the factor `e^{−Λ|S|}`. -/
private theorem hostAdapter_moment (hT : HostAdapter_Facts P lo pr M)
    (S : Finset (TileIndex P.q P.q)) (hS : S.Nonempty) :
    ∫⁻ ω in {ω | ∀ A ∈ S, 0 < P.B ω A},
      ENNReal.ofReal (Real.exp (lo.a₁ * ∑ A ∈ S, P.B ω A)) ∂(gridMeasure (sdLaw P.n)) ≤
        ENNReal.ofReal (Real.exp (-(Real.log M * S.card))) := by
  refine (hT.core.moment S hS).trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨-, -, -, -, h0, h1, -⟩ := hT.nums
  calc _ ≤ Real.exp (-Real.log M) ^ S.card := pow_le_pow_left₀ h0 h1 _
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Every hypothesis on one evolution of §34 at once. -/
private theorem hostAdapter_ok (hT : HostAdapter_Facts P lo pr M) (e : ℝ) :
    ∃ h : TrnHost, h.OK lo pr e M ∧ h.o = P.o ∧ h.u = P.u := by
  have hF := hT.core
  obtain ⟨hk, hN, hret, hr0⟩ := hF.joins
  have hbase : P.r₀.BaseOK := by
    refine ⟨hF.H₀_meas, fun ω => ?_⟩
    change RealSym (P.H₀ ω)
    by_cases hω : ω ∈ P.good
    · simp only [Pre.H₀, hω, ite_true]
      exact (hF.host ω hω.1 _).1
    · simp only [Pre.H₀, hω, ite_false]
      exact P.shift_sym _ _
  obtain ⟨R, hR, h0, hRr, hc⟩ := trn_build P.r₀ P.ret hret rfl hbase hF.z₀_meas P.lv.Jt
    P.lv.θ P.rs hF.warmData (fun ω A => (hF.resid_ok ω A).2.1) P.gd
    (fun _ => rfl) fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hKm : ∀ M', M' = M → trialMassOf P.o M' / P.Y = P.F.K := by
    rintro _ rfl; rw [← hF.frame.2.1]; rfl
  have hKe : (hostAdapter_host P pr R).K M = P.F.K := hKm M rfl
  have hms : (hostAdapter_host P pr R).mass M = P.F.𝔪 := hF.frame.2.1.symm
  have htN : ∀ j, tN R j = gridTime P.g (P.ret j) := fun j => by rw [tN, h0, hRr]; rfl
  have hg0 : (R.leg 0).g = P.g := by rw [h0]; rfl
  have hgd : (hostAdapter_host P pr R).gdT pr M = P.gd := by
    funext ω
    simp only [TrnHost.gdT, Pre.gd, hT.lev]
    simp only [hostAdapter_host, Pre.toCen, hT.lev]
    rfl
  have hpc : ∀ (ω : P.Ω) {kk : ℕ} (p : Fin kk → Site P.L),
      (hostAdapter_host P pr R).pathCost pr M ω p = P.pathSum ω p := fun ω kk p => by
    unfold TrnHost.pathCost Pre.pathSum
    rw [hgd]
    rfl
  refine ⟨hostAdapter_host P pr R, ?_, rfl, rfl⟩
  exact
  { side := hT.side
    energy := hT.energy
    vol := by rw [hKe]; exact hT.vol
    root := by rw [hms]; exact hT.root
    range := by rw [hKe]; exact hT.range
    coh := hR
    hyps := hF.hyps R hR h0 hRr hc
    scale := by
      rw [hKe]
      change (R.leg 0).E = 0 ∧ (R.leg 0).γ = 1 / P.F.K
      rw [h0]; exact ⟨rfl, rfl⟩
    hop := fun i ω => by rw [hKe]; exact (hF.legs_all R hR h0 hRr hc i ω).2
    start := by
      change Real.log M ≤ tN R 0 ∧ tN R 0 ≤ _
      rw [htN]; exact hT.start
    nodes := by
      change (∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → tN R j = _) ∧ R.ret (lvJ pr M + 500) < P.n
      simp only [htN, hRr]; exact hT.nodes
    comp := by
      unfold TrnHost.CompT
      rw [hgd]
      have h := hc
      rw [show P.lv.θ = lvθ pr M by rw [hT.lev]; rfl,
        show P.lv.Jt = lvJ pr M + 499 by rw [hT.lev]; rfl] at h
      exact h
    warmData := by
      change WarmData (R.ret 0) _ ∧ Measurable[gridPast (R.ret 0)] _ ∧
        MeasurableSet[gridPast (R.ret 0)] _
      rw [hRr]; exact ⟨hF.warmData, hF.v₀_meas, hF.good_meas⟩
    first := fun A A' => by
      have h1 : P.lv.st 1 ≤ 1 := by rw [hT.lev]; exact min_le_left _ _
      constructor
      · change (P.gr 11 (P.lv.st 1)).Adj A A' ↔ _
        simp only [Pre.gr, h1, ite_true]
        exact Iff.rfl
      · change (P.gr 10 1).Adj A A' ↔ _
        simp only [Pre.gr, le_refl, ite_true]
        exact Iff.rfl
    edges := by
      have hst : ∀ j, P.lv.st j = min j (lvJ pr M) := fun j => by rw [hT.lev]; rfl
      have hlT : ∀ j, P.lv.T j = lvT pr M j := fun j => by rw [hT.lev]; rfl
      refine ⟨fun j hj hjJ A A' => ?_, fun j hj => ?_, fun j hj A A' => ?_⟩
      · have hj' : ¬ j ≤ 1 := by omega
        change (P.gr 11 (P.lv.st j)).Adj A A' ↔ A ≠ A' ∧ P.Near (Real.exp (11 * lvT pr M j)) A A'
        rw [hst, min_eq_left hjJ]
        simp only [Pre.gr, hj', ite_false, hlT]
        exact Iff.rfl
      · change P.gr 11 (P.lv.st j) = P.gr 11 (P.lv.st (lvJ pr M))
        rw [hst, hst, min_eq_right hj.le, min_self]
      · have hj' : ¬ j ≤ 1 := by omega
        change (P.gr 10 j).Adj A A' ↔ A ≠ A' ∧ P.Near (Real.exp (10 * lvT pr M j)) A A'
        simp only [Pre.gr, hj', ite_false, hlT]
        exact Iff.rfl
    tiles := hF.tiles
    count := by
      obtain ⟨-, h1, -, h2, h3, h4⟩ := hF.super
      have h5 : P.q ≤ P.L := by
        rw [h3, Host.tileCount]
        exact (Nat.div_le_self _ _).trans h1
      change (P.q : ℝ) * P.q ≤ (P.L : ℝ) ^ 2
      have h6 : (P.q : ℝ) ≤ P.L := by exact_mod_cast h5
      nlinarith [Nat.cast_nonneg (α := ℝ) P.q]
    resid := fun ω hω => by rw [hKe, hgd]; exact hostAdapter_resid hT hω
    cost := by
      refine ⟨fun ω A => hF.B_nonneg ω A, fun ω hω A => ?_⟩
      have h := hF.cost_good hω A
      obtain ⟨n1, -, -, -, -, -, n2⟩ := hT.nums
      rw [n1, n2] at h
      rw [hKe]
      exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩
    native := fun ω _ => by
      change ctNative P.Y P.u (P.v₀ ω) = respHam' ((R.leg 0).H0 ω) ((R.leg 0).z₀ ω) + _
      rw [h0]
      exact hF.native ω _ fun A => GraphData.graphs_mem_out_zero _ _
    law := by
      rw [hms]
      have h500 : lvT pr M (lvJ pr M + 500) = pathJ pr.C₁ pr.Rs M := by
        unfold lvT pathJ
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      refine hF.law (i := P.ret (lvJ pr M + 500)) (hret.monotone (Nat.zero_le _)) hT.nodes.2.le
        ((hT.nodes.1 _ (by omega) le_rfl).trans h500) _ fun ω x => ?_
      change P.v₀ ω x + (gridX (R.leg 0).g (R.leg 0).γ (R.ret (lvJ pr M + 500)) ω x -
        gridX (R.leg 0).g (R.leg 0).γ (R.ret 0) ω x) / P.Y = _
      rw [h0, hRr]; rfl
    moment := hostAdapter_moment hT
    paths := by
      have h1 : R.ret 0 = P.ret 0 := by rw [hRr]
      have h2 := fun kk U => hF.paths_glue R h0 (H₁ := pr.H₁) (dm := 3 / 4 * lo.d₁) (kk := kk)
        (U := U)
      rw [← h1] at h2
      simp only [← hpc] at h2
      exact ⟨fun j h1 h3 => h2 _ _ (hT.paths.1 j h1 h3), h2 _ _ hT.paths.2⟩
    entrance := fun ω hω => by
      obtain ⟨ν, -, h1, h2, h3, h4, h5⟩ := hF.start_state R h0 hω
      change (hostAdapter_host P pr R).LowAt lo.toLowPar (1 / 4) pr.cv (tN R 0) P.G0
          (R.datAt ω 0 (R.ret 0)) ∧
        EntranceHigh (R.datAt ω 0 (R.ret 0)) pr.k pr.H₁ P.G0 ∧
        (∀ x, ‖(R.datAt ω 0 (R.ret 0)).ν x - P.F.m / (P.Y : ℂ)‖ ≤ pr.cv) ∧
        LowC11 pr.H₁ (R.datAt ω 0 (R.ret 0))
      rw [h1, htN]
      exact ⟨h2 R, h3, h4, h5⟩
    warmP := hF.warmP
    cells := fun j => by
      rw [hKe]
      change (gridOf P.L _).Comparable _ _ (Spatial.ellAt _ (tN R j)) ∧ _
      rw [htN]; exact gridOf_ok P.L (hF.ell_one _) hF.consts.2.2.2.1 hF.consts.2.2.2.2.1
    sched := ⟨fun _ => rfl, fun i j => by
      rw [hKe]
      change (gridOf P.L _).Comparable _ _ (Spatial.ellAt _ (gridTime (R.leg 0).g (R.ret i + j)))
      rw [hg0, hRr]
      exact (gridOf_ok P.L (hF.ell_one _) hF.consts.2.2.2.1 hF.consts.2.2.2.2.1).1⟩
    free := by
      rw [hKe]
      change R.ret 0 ≤ P.kf 0 ∧ _ ∧ P.kf 501 ≤ R.ret 1 ∧
        remVar _ (gridTime (R.leg 0).g (P.kf 0)) - remVar _ (gridTime (R.leg 0).g (P.kf 1)) = _ ∧
        ∀ s, 1 ≤ s → s ≤ 500 → remVar _ (gridTime (R.leg 0).g (P.kf s)) -
          remVar _ (gridTime (R.leg 0).g (P.kf (s + 1))) = _
      rw [hg0, hRr]; exact hT.free
    startLate := by
      change 59 * Real.log M ≤ tN R 0
      rw [htN]; exact hT.startLate
    onto := hT.onto }

end Fields

/-! ### The state at the start -/

section Entrance

variable {l : ℕ} [NeZero l]

/-- At a positive root the form of `ℒ` is the pair energy. -/
private theorem hostAdapter_lap_pair (d : RespData l)
    (hM : (Spatial.SpatialData.ofResp d).IsMarkov) (f : Site l → ℝ) :
    lapForm d f = Host.pairEnergy (Spatial.SpatialData.ofResp d) Finset.univ f := by
  unfold lapForm
  obtain ⟨hc, hDs, -, hrow⟩ := hM
  simp only [Spatial.SpatialData.ofResp] at hc hDs hrow
  have hT : ∀ a b, d.T0 a b = d.mass a * d.D a b * d.mass b := by
    intro a b
    have ha := (hc a).ne'
    have hb := (hc b).ne'
    simp only [RespData.T0, RespData.D]
    field_simp
  have hDsym : ∀ a b, d.D a b = d.D b a := fun a b => by
    have := congrFun (congrFun hDs b) a
    simpa [Matrix.transpose_apply] using this
  have hrow' : ∀ a, ∑ b, d.D a b * d.mass b = 1 := fun a => by simpa using hrow a
  have hcol : ∀ b, ∑ a, d.mass a * d.D a b * d.mass b = d.mass b := fun b => by
    rw [← Finset.sum_mul]
    have : ∑ a, d.mass a * d.D a b = 1 := by
      rw [← hrow' b]
      exact Finset.sum_congr rfl fun a _ => by rw [hDsym]; ring
    rw [this, one_mul]
  have hrw : ∀ a, ∑ b, d.mass a * d.D a b * d.mass b = d.mass a := fun a => by
    have : ∑ b, d.mass a * d.D a b * d.mass b = d.mass a * ∑ b, d.D a b * d.mass b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hrow' a, mul_one]
  have hL : f ⬝ᵥ (d.Lap *ᵥ f) = (∑ a, d.mass a * f a ^ 2) -
      ∑ a, ∑ b, d.mass a * d.D a b * d.mass b * f a * f b := by
    simp only [RespData.Lap, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct]
      exact Finset.sum_congr rfl fun a _ => by rw [mulVec_diagonal]; ring
    · simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hT]; ring
  have e1 : ∑ a, ∑ b, d.mass a * (d.D a b * d.mass b) * (f a - f b) ^ 2 =
      (∑ a, d.mass a * f a ^ 2) + (∑ b, d.mass b * f b ^ 2) -
        2 * ∑ a, ∑ b, d.mass a * d.D a b * d.mass b * f a * f b := by
    have : ∀ a b, d.mass a * (d.D a b * d.mass b) * (f a - f b) ^ 2 =
        d.mass a * d.D a b * d.mass b * f a ^ 2 + d.mass a * d.D a b * d.mass b * f b ^ 2 -
          2 * (d.mass a * d.D a b * d.mass b * f a * f b) := fun a b => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hrw a]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, hcol b]
  rw [hL]
  simp only [Host.pairEnergy, Spatial.SpatialData.P, Spatial.SpatialData.ofResp, of_apply]
  rw [e1]
  ring

/-- A cell of a grid whose arcs have length at most `ℓ` is a rectangle with sides at most `ℓ`. -/
private theorem hostAdapter_cell (G : Spatial.CellGrid l) {ℓ κm : ℝ} (hG : G.Comparable κm 1 ℓ)
    (I : Fin G.k₁ × Fin G.k₂) : ∃ (s : Site l) (w₁ w₂ : ℕ), 1 ≤ w₁ ∧ 1 ≤ w₂ ∧ (w₁ : ℝ) ≤ ℓ ∧
      (w₂ : ℝ) ≤ ℓ ∧ Anderson2D.Probe.cellSet G I = Host.rect s w₁ w₂ := by
  obtain ⟨a, n₁, h1, -, h2, -, h3⟩ := hG.1 I.1
  obtain ⟨b, n₂, h4, -, h5, -, h6⟩ := hG.2 I.2
  rw [one_mul] at h3 h6
  refine ⟨(a, b), n₁, n₂, h1, h4, h3, h6, ?_⟩
  ext x
  simp only [Anderson2D.Probe.cellSet, Host.rect, Finset.mem_filter, Finset.mem_univ, true_and,
    Spatial.CellGrid.cell, Prod.ext_iff, h2, h5]

/-- The two distances to a set of sites. -/
private theorem hostAdapter_rhoSet (d : RespData l) (S : Finset (Site l)) (x : Site l) :
    Anderson2D.Probe.rhoSet d S x = Host.setDist S x * Real.sqrt d.h := by
  unfold Anderson2D.Probe.rhoSet Host.setDist
  split_ifs with hS
  · rw [← Finset.inf'_eq_csInf_image S hS,
      Finset.apply_inf'_eq_inf'_comp hS (fun t => t * Real.sqrt d.h)
      (fun a b => min_mul_of_nonneg a b (Real.sqrt_nonneg _))]
    rfl
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS]
    simp

/-- The weighted mixed bounds on rectangles give those on the cells of a grid. -/
private theorem hostAdapter_cellWeighted (d : RespData l) (hh : 0 < d.h) {𝔅 𝔙 : Finset ℕ}
    {Cb Cv : ℕ → ℝ} (hS : Host.SpatialBounds d 𝔅 𝔙 Cb Cv) {v : ℕ} (hv : v ∈ 𝔙)
    (G : Spatial.CellGrid l) {κm : ℝ} (hG : G.Comparable κm 1 (1 / Real.sqrt d.h)) {C : ℝ}
    (hc : ∀ a, 0 < d.mass a) (hC : Cv v ≤ C) : CellWeighted d v C G := by
  intro S hSd I x
  obtain ⟨s, w₁, w₂, h1, h2, h3, h4, h5⟩ := hostAdapter_cell G hG I
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  rw [le_div_iff₀ hs] at h3 h4
  obtain ⟨h6, h7⟩ := (hS.2 v hv).2 s w₁ w₂ h1 h2 h3 h4
  have h8 : Evol.MixLe d.mass (Host.weighted d v (Host.rect s w₁ w₂) S) (Cv v) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hSd
    rcases hSd with rfl | rfl
    · exact h6
    · exact h7
  have h9 := h8 (restrictTo (Anderson2D.Probe.cellSet G I) x)
  have e : Host.weighted d v (Host.rect s w₁ w₂) S *ᵥ
      restrictTo (Anderson2D.Probe.cellSet G I) x = fun y =>
        ((1 + Anderson2D.Probe.rhoSet d (Anderson2D.Probe.cellSet G I) y) ^ v : ℝ) *
          (S *ᵥ restrictTo (Anderson2D.Probe.cellSet G I) x) y := by
    funext y
    rw [h5, hostAdapter_rhoSet]
    simp only [Host.weighted, mulVec, dotProduct, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold restrictTo
    split_ifs <;> ring
  rw [e] at h9
  refine h9.trans (mul_le_mul_of_nonneg_right hC ?_)
  unfold wNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- (9.2) from a uniform bound of the field. -/
private theorem hostAdapter_emp (d : RespData l) {w : ℂ} {ρ₀ ε e : ℝ} (hε : 0 ≤ ε) (he : ε ≤ e)
    (h : ∀ x, ‖d.ν x - w‖ ≤ ε) : EmpErr d w ρ₀ e := by
  intro x₀ y₀ R _
  have hcard : ((sqrW x₀ y₀ R).card : ℝ) ≤ (R : ℝ) ^ 2 := by
    have h1 : sqrW x₀ y₀ R ⊆ (Finset.univ.filter fun a : ZMod l => (a - x₀).val < R) ×ˢ
        (Finset.univ.filter fun a : ZMod l => (a - y₀).val < R) := by
      intro a ha
      simpa [sqrW] using ha
    have h2 : ∀ b : ZMod l, (Finset.univ.filter fun a : ZMod l => (a - b).val < R).card ≤ R := by
      intro b
      have h3 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun a : ZMod l =>
        (a - b).val < R) (t := Finset.range R) (fun a => (a - b).val)
        (fun a ha => by simpa using ha) (fun a _ a' _ e => by
          have := ZMod.val_injective l e
          exact sub_left_injective this)
      simpa using h3
    have h3 := (Finset.card_le_card h1).trans_eq (Finset.card_product _ _)
    have h4 := h3.trans (Nat.mul_le_mul (h2 x₀) (h2 y₀))
    have h5 : ((sqrW x₀ y₀ R).card : ℝ) ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at h5
    nlinarith
  have he0 : 0 ≤ e := hε.trans he
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ a ∈ sqrW x₀ y₀ R, ‖d.ν a - w‖ ^ 2 ≤ ∑ _a ∈ sqrW x₀ y₀ R, e ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ((h a).trans he) 2
    _ = (sqrW x₀ y₀ R).card * e ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R : ℝ) ^ 2 * e ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = _ := by ring

/-- The bounds of `entrance` at the root of the host. -/
private theorem hostAdapter_entrance {K β ε cv s : ℝ} {H : Matrix (Site l) (Site l) ℂ}
    {ν : Site l → ℂ} {w : ℂ} (hH : RealSym H) (hβ : 0 < β) (hKβ : 1 ≤ K / β)
    (hν : IsPositiveRoot H 0 β ν) (hw : w.im = 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 32)
    (hεc : ε ≤ cv / 4) (hνw : ∀ x, ‖ν x - w‖ ≤ ε)
    (hgap : AnalyticGap (analyticQ (Host.green H β ν) β) ε) {G : Spatial.CellGrid l}
    (hG : G.Comparable (1 / 3) 1 (Real.sqrt (K / β))) {am ap Cν Cent b B κm κp ρ₀ H₁ : ℝ}
    (hform : Host.FormEquiv (Spatial.SpatialData.ofResp (Host.resp K β H ν)) G am ap)
    (hCν : ‖w‖ ≤ Cν) (hlog : Real.log (Cν + 3) ≤ Cent) (hCent : 0 ≤ Cent) (hs : 0 ≤ s)
    (hJ0 : 4 * (Host.resp K β H ν).J 0 ≤ Cent) (hJ60 : 4 * (Host.resp K β H ν).J 60 ≤ Cent)
    (hb : 4 * b ≤ am) (hB : 4 * ap ≤ B) (hκm : κm ≤ 1 / 3) (hκp : 1 ≤ κp)
    {k Mo : ℕ} {Cb Cv : ℕ → ℝ} (hk : 2 * k ≤ Mo)
    (hS : Host.SpatialBounds (Host.resp K β H ν) (Finset.range (Mo + 1)) (Finset.range (Mo + 1))
      Cb Cv) (hCb : Cb (2 * k) ≤ H₁) (hCv : Cv k ≤ H₁) :
    EntranceLow (Host.resp K β H ν) s (1 / 4 * (1 / 8)) Cent (Real.exp Cent) Cν 1 w ρ₀ (1 / 4 * cv)
      (b / (1 / 4)) (1 / 4 * B) κm κp G {0, 60} (fun _ => 1 / 4 * Cent) ∧
    EntranceHigh (Host.resp K β H ν) k H₁ G ∧ ∀ x, ‖(Host.resp K β H ν).ν x - w‖ ≤ cv := by
  have hK : 0 < K := by
    have := (le_div_iff₀ hβ).1 hKβ
    linarith
  have hM := Host.resp_isMarkov hH hK hβ hν
  obtain ⟨d, hd⟩ : ∃ d, d = Host.resp K β H ν := ⟨_, rfl⟩
  have hdh : d.h = β / K := by rw [hd]; rfl
  have hdν : d.ν = ν := by rw [hd]; rfl
  have hdG : d.G = Host.green H β ν := by rw [hd]; rfl
  have hdβ : d.β = β := by rw [hd]; rfl
  rw [← hd] at hform hJ0 hJ60 hS hM ⊢
  have hh : 0 < d.h := by rw [hdh]; exact div_pos hβ hK
  have hell : Real.sqrt (K / β) = 1 / Real.sqrt d.h := by
    rw [hdh, one_div, ← Real.sqrt_inv, inv_div]
  rw [hell] at hG
  have him : ∀ x, 31 / 32 ≤ (ν x).im := fun x => by
    have h1 := (Complex.abs_im_le_norm (ν x - w)).trans (hνw x)
    rw [Complex.sub_im, hw, abs_le] at h1
    linarith [h1.1]
  have hℓ0 : 0 ≤ 1 / Real.sqrt d.h := by positivity
  have hGc : G.Comparable κm κp (ellOf d) := by
    have h1 : ∀ {k : ℕ} (cz : ZMod l → Fin k), Spatial.ArcComparable cz (1 / 3) 1
        (1 / Real.sqrt d.h) → Spatial.ArcComparable cz κm κp (ellOf d) := by
      intro k cz h i
      obtain ⟨a, len, a1, a2, a3, a4, a5⟩ := h i
      refine ⟨a, len, a1, a2, a3, a4.imp_left fun h => le_trans ?_ h, a5.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right hκm hℓ0
      · exact mul_le_mul_of_nonneg_right hκp hℓ0
    exact ⟨h1 _ hG.1, h1 _ hG.2⟩
  have hform0 : ∀ f, 0 ≤ G.form d.mass f := fun f => by
    unfold Spatial.CellGrid.form
    refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hM.1 a).le (sq_nonneg _))
      (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  refine ⟨⟨?_, fun a => ⟨?_, ?_⟩, ⟨hCν, hw.ge, ?_⟩, hGc, fun f => ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [hdG, hdβ]
    refine (hgap x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact pow_le_pow_left₀ hε (by linarith) 2
  · change 0 < (d.ν a).im
    rw [hdν]; linarith [him a]
  · change ‖d.ν a‖ + 1 / (d.ν a).im ≤ _
    rw [hdν]
    have h1 : ‖ν a‖ ≤ Cν + 1 / 32 := by
      have := norm_le_norm_add_norm_sub' (ν a) w
      linarith [hνw a]
    have h2 : 1 / (ν a).im ≤ 32 / 31 := by
      rw [div_le_iff₀ (by linarith [him a])]
      linarith [him a]
    have h3 : 0 < Cν + 3 := by linarith [norm_nonneg w]
    have h4 : Cν + 3 ≤ Real.exp Cent := (Real.log_le_iff_le_exp h3).1 hlog
    have h5 : 1 ≤ Real.exp (Cent * s) := Real.one_le_exp (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos Cent).le
    linarith
  · refine hostAdapter_emp d hε (by linarith) fun x => ?_
    rw [hdν]; exact hνw x
  · rw [hostAdapter_lap_pair d hM]
    obtain ⟨h1, h2⟩ := hform f
    change am * G.form d.mass f ≤ _ at h1
    change _ ≤ ap * G.form d.mass f at h2
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (hform0 f)) h1,
      h2.trans (mul_le_mul_of_nonneg_right ?_ (hform0 f))⟩ <;> linarith
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> linarith
  · exact (hS.1 _ (Finset.mem_range.2 (by omega))).trans hCb
  · exact hostAdapter_cellWeighted d hh hS (Finset.mem_range.2 (by omega)) G hG (fun a => hM.1 a)
      hCv
  · intro x
    rw [hdν]
    linarith [hνw x]

/-- The passive bound with a larger constant. -/
private theorem hostAdapter_c11 {K β C C' : ℝ} {H : Matrix (Site l) (Site l) ℂ}
    {ν : Site l → ℂ} (hK : 1 ≤ K) (hβ : 0 ≤ β) (hν : ∀ x, 0 ≤ (ν x).im) (hC : C ≤ C')
    (h : LowC11 C (Host.resp K β H ν)) : LowC11 C' (Host.resp K β H ν) := by
  obtain ⟨P, h1, h2, h3⟩ := h
  refine ⟨P, h1, h2, fun x => (h3 x).trans ?_⟩
  have h4 : 0 ≤ Real.log K := Real.log_nonneg hK
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC h4) hβ) (hν x)

/-- Warm sources on paths with a larger constant. -/
private theorem hostAdapter_warmPaths {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {kw : ℕ} {d : GridSpace (Site L) n Ωs → RespData L}
    {C C' Y dm : ℝ} {kk : ℕ} {Bud : Set (GridSpace (Site L) n Ωs)}
    {Elig : (Fin kk → Site L) → Set (GridSpace (Site L) n Ωs)} (hC : 0 ≤ C) (hC' : C ≤ C')
    (hY : 0 ≤ Y) (h : WarmPaths kw d C Y dm kk Bud Elig) :
    WarmPaths kw d C' Y dm kk Bud Elig := by
  intro p hp
  obtain ⟨h1, q, h2, h3⟩ := h p hp
  refine ⟨h1, q, h2, fun ω hω => ?_⟩
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7⟩ := h3 ω hω
  refine ⟨⟨a1, a2, a3, a4, fun v => (a5 v).trans ?_, a6⟩, fun v => (a7 v).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC hC' 2) hY
  · exact mul_le_mul_of_nonneg_right hC' (sq_nonneg _)

/-- The premises of the host at order `M_o` contain those at a smaller order and a larger
accuracy. -/
private theorem hostAdapter_hostWarm {L k np : ℕ} [NeZero L] [NeZero np] {Z K β δ δ' CP am ap : ℝ}
    {w : ℂ} {Mo Mo' : ℕ} {Cb Cv : ℕ → ℝ} {H : Matrix (Site L) (Site L) ℂ}
    {Hp : Tl k → Matrix (Site np) (Site np) ℂ} (hM : Mo' ≤ Mo) (hδ : δ ≤ δ')
    (h : HostWarm L k np Z K β w δ CP Mo Cb Cv am ap H Hp) :
    HostWarm L k np Z K β w δ' CP Mo' Cb Cv am ap H Hp := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨a1, a2, a3, fun a => ?_, a5⟩
  obtain ⟨b1, b2, b3, ν, b4, b5, b6, b7, b8⟩ := a4 a
  have hr : Finset.range (Mo' + 1) ⊆ Finset.range (Mo + 1) := Finset.range_mono (by omega)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (b5 0)
  refine ⟨b1, b2, b3, ν, b4, fun x => (b5 x).trans hδ, fun v => (b6 v).trans ?_,
    fun 𝔅 𝔙 h1 h2 => b7 𝔅 𝔙 (h1.trans hr) (h2.trans hr), b8⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0 hδ 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Entrance

/-! ### The divisions of the torus -/

section Tiles

/-- Every tile of an axis holds a coordinate. -/
private theorem hostAdapter_tileOf {L k : ℕ} [NeZero L] (hk : 1 ≤ k) (hkL : k ≤ L) {i : ℕ}
    (hi : i < k) : ∃ t : ZMod L, Host.tileOf L k t = i := by
  have hL : 0 < L := by omega
  have h1 : i * L / k < L := by
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm L k]
    exact Nat.mul_lt_mul_of_pos_right hi hL
  refine ⟨((i * L / k : ℕ) : ZMod L), ?_⟩
  unfold Host.tileOf
  rw [ZMod.val_natCast_of_lt h1]
  have h2 := Nat.div_add_mod (i * L) k
  have h3 := Nat.mod_lt (i * L) (by omega : 0 < k)
  have h4 : k * (i * L / k + 1) = k * (i * L / k) + k := by ring
  rw [h4]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · omega
  · rw [Nat.add_mul, one_mul]
    omega

/-- Every supertile holds a site. -/
private theorem hostAdapter_onto (P : Pre) (hk : P.k ≤ P.L) (hq : P.q ≤ P.k) :
    Function.Surjective P.tile := by
  have hq1 : 1 ≤ P.q := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hk1 : 1 ≤ P.k := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have key : ∀ a : ZMod P.q, ∃ t : ZMod P.L,
      ((Host.tileOf P.k P.q ((Host.tileOf P.L P.k t : ℕ) : ZMod P.k) : ℕ) : ZMod P.q) = a := by
    intro a
    obtain ⟨j, hj⟩ := hostAdapter_tileOf hq1 hq (ZMod.val_lt a)
    obtain ⟨t, ht⟩ := hostAdapter_tileOf hk1 hk (ZMod.val_lt j)
    refine ⟨t, ?_⟩
    rw [ht, ZMod.natCast_zmod_val, hj, ZMod.natCast_zmod_val]
  intro A
  obtain ⟨x, hx⟩ := key A.1
  obtain ⟨y, hy⟩ := key A.2
  exact ⟨(x, y), Prod.ext hx hy⟩

end Tiles

/-! ### The numbers of one evolution -/

section Numbers

/-- `D^x = M^{x/10^4}`. -/
private theorem hostAdapter_dPow {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- `(D^1)^x = D^x`. -/
private theorem hostAdapter_base (M x : ℝ) : dPow M 1 ^ x = dPow M x := by
  unfold dPow
  rw [Real.rpow_one]

/-- A multiple of `Λ` is at most a positive power of `M`. -/
private theorem hostAdapter_log (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ M : ℝ in atTop, c * Real.log M ≤ M ^ r := by
  have hK : (0 : ℝ) < |c| + 1 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg h1
  have hpow : 0 ≤ M ^ r := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hΛ, Real.norm_of_nonneg hpow, one_div, inv_mul_eq_div,
    le_div_iff₀ hK] at hM
  have := mul_le_mul_of_nonneg_left (le_abs_self c) hΛ
  nlinarith

/-- The divisions of the torus at `L ≥ e^{11MD^{−.0001}}`: at least `100` supertiles and `4` tiles
on an axis, and an even primary square with side between `M^{32}` and `M^{B₀+1}`. -/
private theorem hostAdapter_sizes (B₀ : ℝ) (hB : 4000 < B₀) : ∀ᶠ M : ℝ in atTop,
    ∀ L : ℕ, Real.exp (11 * lastTime M) ≤ (L : ℝ) → ∀ k q np : ℕ,
      k = Host.tileCount L (Host.tileTarget M B₀) → q = Host.tileCount k ⌈Real.log M ^ 2⌉₊ →
      np = 6 * Host.tileLen L k → 100 ≤ q ∧ q ≤ k ∧ 4 ≤ k ∧ k ≤ L ∧ Even np ∧
        M ^ 32 ≤ (np : ℝ) ∧ (np : ℝ) ≤ M ^ (B₀ + 1) ∧ M ≤ L ∧ M ^ (102 : ℕ) ≤ (L : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop (200 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    hostAdapter_log 2 (r := 1 / 2) (by norm_num),
    hostAdapter_log (B₀ + 3) (r := 1 + -(1 / 10000) / 10000) (by norm_num)]
    with M hM hΛ hΛ2 hlast L hL k q np hk hq hnp
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hlt : lastTime M = M ^ (1 + -(1 / 10000) / 10000 : ℝ) := by
    rw [lastTime, hostAdapter_dPow hM0.le, Real.rpow_add hM0, Real.rpow_one]
  rw [← hlt] at hlast
  have hLB : M ^ (B₀ + 3) ≤ (L : ℝ) := by
    refine le_trans ?_ hL
    rw [Real.rpow_def_of_pos hM0]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ lastTime M := by
      refine le_trans ?_ hlast
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  -- the two target sizes
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = Host.tileTarget M B₀ := ⟨_, rfl⟩
  obtain ⟨mt, hmt⟩ : ∃ mt, mt = ⌈Real.log M ^ 2⌉₊ := ⟨_, rfl⟩
  have hX : 1 ≤ M ^ B₀ := Real.one_le_rpow hM1 (by linarith)
  have hN1 : M ^ B₀ ≤ (N₀ : ℝ) := by rw [hN₀]; exact Nat.le_ceil _
  have hN2 : (N₀ : ℝ) ≤ 2 * M ^ B₀ := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ M ^ B₀)).le
    rw [hN₀, Host.tileTarget]
    linarith
  have hN0 : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ N₀ := hX.trans hN1
    exact_mod_cast this
  have hm0 : 1 ≤ mt := by
    rw [hmt]
    exact Nat.one_le_ceil_iff.2 (by positivity)
  have hm2 : (mt : ℝ) ≤ M := by
    have h1 := (Nat.ceil_lt_add_one (sq_nonneg (Real.log M))).le
    rw [← hmt] at h1
    have h2 : (2 * Real.log M) ^ 2 ≤ (M ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hΛ2 2
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hM0.le] at h2
    nlinarith
  rw [← hN₀] at hk
  rw [← hmt] at hq
  have h100 : 100 * mt * N₀ ≤ L := by
    have h1 : (100 * mt * N₀ : ℝ) ≤ L := by
      refine le_trans ?_ hLB
      calc (100 * mt * N₀ : ℝ) ≤ 100 * M * (2 * M ^ B₀) := by gcongr
        _ = 200 * M * M ^ B₀ := by ring
        _ ≤ M * M * M ^ B₀ := by gcongr
        _ = M ^ (B₀ + 2) := by
          rw [Real.rpow_add hM0, Real.rpow_two]; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    exact_mod_cast h1
  have hkm : 100 * mt ≤ k := by
    rw [hk, Host.tileCount, Nat.le_div_iff_mul_le (by omega)]
    exact h100
  have hq100 : 100 ≤ q := by
    rw [hq, Host.tileCount, Nat.le_div_iff_mul_le (by omega)]
    exact hkm
  have hk4 : 4 ≤ k := by omega
  obtain ⟨b1, b2, b3, b4⟩ := Host.tileLen_bounds hN0 hk hk4
  have hnp1 : (6 * N₀ : ℝ) ≤ np := by
    rw [hnp]; exact_mod_cast Nat.mul_le_mul_left 6 b1
  have hnp2 : (np : ℝ) ≤ 15 / 2 * N₀ := by
    have h1 : (4 * Host.tileLen L k : ℝ) ≤ 5 * N₀ := by exact_mod_cast b4.le
    rw [hnp]
    push_cast
    linarith
  refine ⟨hq100, ?_, hk4, b3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq]; exact Nat.div_le_self _ _
  · rw [hnp]; exact ⟨3 * Host.tileLen L k, by ring⟩
  · have h1 : M ^ (32 : ℕ) ≤ M ^ B₀ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by push_cast; linarith)
    linarith
  · rw [Real.rpow_add hM0, Real.rpow_one]
    have h1 : M ^ B₀ * 15 ≤ M ^ B₀ * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · refine le_trans ?_ hLB
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  · have h1 : M ^ (51 : ℕ) ≤ (L : ℝ) := by
      refine le_trans ?_ hLB
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by push_cast; linarith)
    calc M ^ (102 : ℕ) = (M ^ (51 : ℕ)) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2

/-- The scales of the base `D` and of the trial mass. -/
private theorem hostAdapter_scales (Cq : ℝ) (hCq : 0 < Cq) : ∀ᶠ M : ℝ in atTop,
    25 ≤ M ∧ 1 ≤ Real.log M ∧ 0 < dPow M 1 ∧ dPow M 1 ≤ M ∧ dPow M 1 ^ (10000 : ℝ) = M ∧
    HaT M (dPow M 1) = actCost M ∧ M ^ (0.00014 : ℝ) = actCost M ∧
    32 * Real.log M ≤ M ^ (0.00014 : ℝ) ∧ 62 * Real.log M ≤ M ∧
    dPow M (16 / 1000000) ≤ M ∧ dPow M 1 ^ bjExp ≤ M ^ (1 / 2 : ℝ) ∧
    ∀ 𝔪 Y : ℝ, M / 2 ≤ 𝔪 → 0 < Y → Y ≤ Cq * Real.log M →
      59 * Real.log M ≤ 60 * Real.log 𝔪 - Real.log Y := by
  filter_upwards [eventually_ge_atTop (25 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    hostAdapter_log 32 (r := 0.00014) (by norm_num), hostAdapter_log 62 (r := 1) one_pos,
    hostAdapter_log (Real.exp 60 * Cq) (r := 1) one_pos] with M hM hΛ h32 h62 hC
  rw [Real.rpow_one] at h62 hC
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hlow : ∀ {x : ℝ}, x ≤ 1 → M ^ x ≤ M := fun {x} hx =>
    (Real.rpow_le_rpow_of_exponent_le hM1 hx).trans_eq (Real.rpow_one M)
  have hA : M ^ (0.00014 : ℝ) = actCost M := by
    rw [actCost, hostAdapter_dPow hM0.le]; norm_num
  refine ⟨hM, hΛ, ?_, ?_, ?_, hA, hA, h32, h62, ?_, ?_, fun 𝔪 Y h1 h2 h3 => ?_⟩
  · rw [hostAdapter_dPow hM0.le]; positivity
  · rw [hostAdapter_dPow hM0.le]; exact hlow (by norm_num)
  · rw [hostAdapter_dPow hM0.le, ← Real.rpow_mul hM0.le]; norm_num
  · rw [hostAdapter_dPow hM0.le]; exact hlow (by norm_num)
  · rw [hostAdapter_dPow hM0.le, ← Real.rpow_mul hM0.le]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by unfold bjExp; norm_num)
  · have h4 : Real.log Y ≤ Real.log M - 60 := by
      have h5 := Real.log_le_log h2 h3
      have h6 := Real.log_le_log (by positivity) hC
      rw [mul_assoc, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h6
      linarith
    have h5 : Real.log M - 1 ≤ Real.log 𝔪 := by
      have h6 := Real.log_le_log (by positivity) h1
      rw [Real.log_div hM0.ne' two_ne_zero] at h6
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
      linarith
    linarith

/-- The level times of §34, the number of levels, and the sum of the free variances. -/
private theorem hostAdapter_levels (pr : CenPar) (hC : 62 ≤ pr.C₁) (hR : 1 < pr.Rs)
    (hc₃ : 0 < pr.c₃) : ∀ᶠ M : ℝ in atTop,
    62 * Real.log M ≤ lvT pr M 1 ∧
    (∀ j, 1 ≤ j → j < lvJ pr M + 500 → lvT pr M j < lvT pr M (j + 1)) ∧
    lvT pr M (lvJ pr M + 500) < 100 * lastTime M ∧ (lvJ pr M : ℝ) + 1 ≤ M ∧
    (M ^ (-(2 * 202 + 130) : ℝ)) ^ 2 + ∑ s ∈ Finset.range 500,
      Real.exp (-(40 * roundRtest pr.c₃ pr.C₁ pr.Rs M (s + 1))) ≤ M ^ (-(63 : ℝ)) := by
  have hC0 : 0 < pr.C₁ := by linarith
  have hlR : 0 < Real.log pr.Rs := Real.log_pos hR
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [path_schedule_eventually (cp := 1) one_pos hC0 hR hc₃,
    eventually_ge_atTop (1000 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    hostAdapter_log (1 / Real.log pr.Rs) hr, hostAdapter_log (70 * 50 / pr.c₃) hr,
    (tendsto_rpow_atTop (show (0 : ℝ) < 99 / 10 ^ 8 by norm_num)).eventually_ge_atTop pr.Rs]
    with M hs hM hΛ hH hcM hRM
  obtain ⟨hH2, -, -, hJ, hrt, -⟩ := hs
  have hM0 : 0 < M := by linarith
  have hM1 : 1 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hT1 : lvT pr M 1 = pr.C₁ * Real.log M := by
    unfold lvT lvJ
    rw [ite_eq_left (by omega)]
    simp [levelTime]
  have hd1 : ∀ x : ℝ, 0 < dPow M x := fun x => by
    rw [hostAdapter_dPow hM0.le]; positivity
  have hdm : ∀ {x y : ℝ}, x < y → dPow M x < dPow M y := fun {x y} h => by
    rw [hostAdapter_dPow hM0.le, hostAdapter_dPow hM0.le]
    exact Real.rpow_lt_rpow_of_exponent_lt hM1 (by linarith)
  have hl0 : ∀ j, 0 < levelTime pr.C₁ pr.Rs M j := fun j => by
    unfold levelTime; positivity
  have hd0 : dPow M 0 = 1 := by rw [hostAdapter_dPow hM0.le]; simp
  -- after the last ordinary level
  have hround : ∀ s : ℕ, lvT pr M (lvJ pr M + s) =
      levelTime pr.C₁ pr.Rs M (pathH pr.C₁ pr.Rs M) * dPow M (6 / 100000 * s) := by
    intro s
    unfold lvT
    rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [ite_eq_left (by omega)]
      simp [hd0, lvJ]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, roundTime]
  refine ⟨?_, fun j h1 h2 => ?_, ?_, ?_, ?_⟩
  · rw [hT1]; exact mul_le_mul_of_nonneg_right hC hΛ0.le
  · rcases Nat.lt_or_ge j (lvJ pr M) with h | h
    · unfold lvT
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      unfold levelTime
      exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hR (by omega)) (mul_pos hC0 hΛ0)
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hround, add_assoc, hround]
      exact mul_lt_mul_of_pos_left (hdm (by push_cast; linarith)) (hl0 _)
  · have h1 : lvT pr M (lvJ pr M + 500) = pathJ pr.C₁ pr.Rs M := by
      unfold lvT pathJ
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [h1]
    refine hJ.trans_le ?_
    have h2 : dPow M (-(1 / 100)) * M ^ (99 / 10 ^ 8 : ℝ) = dPow M (-(1 / 10000)) := by
      rw [hostAdapter_dPow hM0.le, hostAdapter_dPow hM0.le, ← Real.rpow_add hM0]
      norm_num
    unfold lastTime
    rw [← h2]
    have h3 : pr.Rs * (M * dPow M (-(1 / 100))) ≤
        M ^ (99 / 10 ^ 8 : ℝ) * (M * dPow M (-(1 / 100))) :=
      mul_le_mul_of_nonneg_right hRM (mul_pos hM0 (hd1 _)).le
    have h4 : 0 ≤ M ^ (99 / 10 ^ 8 : ℝ) * (M * dPow M (-(1 / 100))) :=
      mul_nonneg (Real.rpow_nonneg hM0.le _) (mul_pos hM0 (hd1 _)).le
    linarith
  · -- the number of levels
    obtain ⟨-, -, h3⟩ := firstLevel_spec (C₁ := pr.C₁) (R := pr.Rs) (M := M)
      (θ := M * dPow M (-(4 / 100))) (mul_pos hC0 hΛ0) hR
    obtain ⟨i, hi⟩ : ∃ i, pathH pr.C₁ pr.Rs M = i + 2 := ⟨_, (Nat.sub_add_cancel hH2).symm⟩
    have h4 := h3 (i + 1) (by omega) (by change _ < pathH pr.C₁ pr.Rs M; omega)
    have h5 : dPow M (-(4 / 100)) ≤ 1 := by rw [← hd0]; exact (hdm (by norm_num)).le
    have h6 : pr.Rs ^ i ≤ M := by
      have h7 : pr.C₁ * Real.log M * pr.Rs ^ i < M * 1 := by
        refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h5 hM0.le)
        simpa [levelTime] using h4
      have h8 : 1 ≤ pr.C₁ * Real.log M := by nlinarith
      have h9 := le_mul_of_one_le_left (pow_pos (by linarith : 0 < pr.Rs) i).le h8
      linarith
    have h7 : (i : ℝ) * Real.log pr.Rs ≤ Real.log M := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by linarith) i) h6
    have h8 : (i : ℝ) ≤ M ^ (1 / 2 : ℝ) := by
      refine le_trans ?_ hH
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hlR]
      exact h7
    have h9 : M ^ (1 / 2 : ℝ) ≤ M / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]
      nlinarith
    have h10 : (lvJ pr M : ℝ) = i + 2 := by
      unfold lvJ
      rw [hi]; push_cast; ring
    rw [h10]
    linarith
  · -- the free variances
    have hterm : ∀ s ∈ Finset.range 500, Real.exp (-(40 * roundRtest pr.c₃ pr.C₁ pr.Rs M (s + 1))) ≤
        M ^ (-(65 : ℝ)) := by
      intro s hs
      have h1 := (hrt (s + 1) (by omega) (by have := Finset.mem_range.1 hs; omega)).2
      rw [Real.rpow_def_of_pos hM0]
      refine Real.exp_le_exp.2 ?_
      have h2 : M ^ (1 / 2 : ℝ) / 2 ≤ (termLen M : ℝ) := by
        have h3 : M ^ (1 / 2 : ℝ) ≤ M * dPow M (-(5 / 100)) := by
          rw [hostAdapter_dPow hM0.le]
          nth_rewrite 2 [← Real.rpow_one M]
          rw [← Real.rpow_add hM0]
          exact Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num)
        have h4 := Nat.lt_floor_add_one (M * dPow M (-(5 / 100)))
        have h5 : 2 ≤ M ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.le_sqrt_of_sq_le (by linarith)
        unfold termLen
        linarith
      have h3 : 1 ≤ dPow M (1002 / 100000) := by rw [← hd0]; exact (hdm (by norm_num)).le
      have h4 : pr.c₃ / 1000 * (M ^ (1 / 2 : ℝ) / 2) ≤
          roundRtest pr.c₃ pr.C₁ pr.Rs M (s + 1) := by
        refine le_trans ?_ h1
        refine mul_le_mul ?_ h2 (by positivity) (by positivity)
        exact le_mul_of_one_le_right (by positivity) h3
      have h5 : 70 * 50 * Real.log M ≤ pr.c₃ * M ^ (1 / 2 : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc₃] at hcM
        linarith
      linarith
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : (M ^ (-(2 * 202 + 130) : ℝ)) ^ 2 ≤ M ^ (-(65 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hM0.le]
      exact Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num)
    have h3 : M ^ (-(63 : ℝ)) = M ^ (-(65 : ℝ)) * M ^ 2 := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM0]; norm_num
    have h4 : 0 < M ^ (-(65 : ℝ)) := Real.rpow_pos_of_pos hM0 _
    rw [h3]
    have h5 : (501 : ℝ) ≤ M ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 h4.le
    push_cast at h1
    linarith

/-- The rows of the powers of `M` from the bounds of the frame. -/
private theorem hostAdapter_powers {M K β σ X : ℝ} (hM : 25 ≤ M) (hK : M ^ (9 / 10 : ℝ) ≤ K)
    (hβ : 0 < β / K) (hβ1 : 1 / Real.sqrt (β / K) ≤ M ^ 32) (hσ : 0 < σ)
    (hX : X ≤ M ^ (1 / 2 : ℝ)) (hσβ : σ ^ 2 ≤ X * β) :
    M ^ (-(64 : ℝ)) ≤ (K ^ (-(0.02 : ℝ)) * β / σ) ^ 2 ∧ M ^ (102 : ℕ) ≤ K ^ (2 * (202 : ℝ)) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hK0 : 0 < K := (Real.rpow_pos_of_pos hM0 _).trans_le hK
  have hβ0 : 0 < β := by
    have := mul_pos hβ hK0
    rwa [div_mul_cancel₀ _ hK0.ne'] at this
  constructor
  · have h1 : M ^ (-(64 : ℝ)) * K ≤ β := by
      have hs := Real.sqrt_pos.2 hβ
      rw [div_le_iff₀ hs] at hβ1
      have h2 : 1 ≤ M ^ 64 * (β / K) := by
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ (M ^ 32 * Real.sqrt (β / K)) ^ 2 := pow_le_pow_left₀ zero_le_one hβ1 2
          _ = M ^ 64 * (Real.sqrt (β / K)) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hβ.le]
      rw [← mul_div_assoc, le_div_iff₀ hK0, one_mul] at h2
      have h3 : M ^ (-(64 : ℝ)) * M ^ 64 = 1 := by
        rw [← Real.rpow_natCast M 64, ← Real.rpow_add hM0]; norm_num
      calc M ^ (-(64 : ℝ)) * K ≤ M ^ (-(64 : ℝ)) * (M ^ 64 * β) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hM0.le _)
        _ = β := by rw [← mul_assoc, h3, one_mul]
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h2 : X ≤ K ^ (-(0.02 : ℝ) * 2) * K := by
      nth_rewrite 2 [← Real.rpow_one K]
      rw [← Real.rpow_add hK0]
      refine hX.trans ?_
      calc M ^ (1 / 2 : ℝ) ≤ M ^ (9 / 10 * (-(0.02 : ℝ) * 2 + 1)) :=
            Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        _ = (M ^ (9 / 10 : ℝ)) ^ (-(0.02 : ℝ) * 2 + 1) := Real.rpow_mul hM0.le _ _
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hK (by norm_num)
    have h3 : (K ^ (-(0.02 : ℝ)) * β) ^ 2 = K ^ (-(0.02 : ℝ) * 2) * β * β := by
      rw [mul_pow, ← Real.rpow_mul_natCast hK0.le]; push_cast; ring
    rw [h3]
    have h4 : 0 < K ^ (-(0.02 : ℝ) * 2) := Real.rpow_pos_of_pos hK0 _
    have h5 : 0 < M ^ (-(64 : ℝ)) := Real.rpow_pos_of_pos hM0 _
    calc M ^ (-(64 : ℝ)) * σ ^ 2 ≤ M ^ (-(64 : ℝ)) * (K ^ (-(0.02 : ℝ) * 2) * K * β) := by
          refine mul_le_mul_of_nonneg_left (hσβ.trans ?_) h5.le
          exact mul_le_mul_of_nonneg_right h2 hβ0.le
      _ = K ^ (-(0.02 : ℝ) * 2) * (M ^ (-(64 : ℝ)) * K) * β := by ring
      _ ≤ _ := by gcongr
  · calc M ^ (102 : ℕ) = M ^ (102 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ M ^ (9 / 10 * (2 * (202 : ℝ))) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      _ = (M ^ (9 / 10 : ℝ)) ^ (2 * (202 : ℝ)) := Real.rpow_mul hM0.le _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hK (by norm_num)

/-- The bad set: `q²ϱe^{−a_capK/16} ≤ V^{−61}` when `62p ≤ a_capK/16`. -/
private theorem hostAdapter_small {L q : ℕ} [NeZero L] {ϱ X : ℝ} (hq : q ≤ L) (hϱ0 : 0 ≤ ϱ)
    (hϱ : ϱ ≤ 1) (hX : 62 * pVol L ≤ X / 16) :
    (q : ℝ) ^ 2 * ϱ * Real.exp (-X / 16) ≤ ((L : ℝ) ^ 2) ^ (-61 : ℝ) := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hV : 1 ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL
  have hV0 : 0 < (L : ℝ) ^ 2 := by linarith
  have h1 : (q : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hq) 2
  have h2 : (q : ℝ) ^ 2 * ϱ ≤ (L : ℝ) ^ 2 * 1 := mul_le_mul h1 hϱ hϱ0 hV0.le
  have h3 : Real.exp (-X / 16) ≤ ((L : ℝ) ^ 2) ^ (-62 : ℝ) := by
    rw [Real.rpow_def_of_pos hV0]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_nonneg hV
    unfold pVol at hX
    linarith
  calc _ ≤ (L : ℝ) ^ 2 * 1 * ((L : ℝ) ^ 2) ^ (-62 : ℝ) :=
        mul_le_mul h2 h3 (Real.exp_pos _).le (by linarith)
    _ = _ := by
        rw [mul_one]
        nth_rewrite 1 [← Real.rpow_one ((L : ℝ) ^ 2)]
        rw [← Real.rpow_add hV0]; norm_num

end Numbers

/-! ### The frame and the constants -/

section Constants

/-- The parameter `P` of (23.1) [sharp:volumes] is nonnegative. -/
private theorem hostAdapter_volP {b₀ a M u : ℝ} {o : Obs} (hM : 0 < M) (hb : 0 < b₀)
    (h : ObsAt b₀ a M u o) : 0 ≤ volP o M := by
  cases o with
  | spectral b E =>
    exact mul_nonneg (hb.le.trans h.1)
      (div_nonneg hM.le (zero_le_one.trans (one_le_height M E)))
  | transmission =>
    change 0 ≤ Transmission.transP M
    rw [Transmission.transP_eq_rpow hM]
    exact Real.rpow_nonneg hM.le _

/-- The observation of §34 at the volume coefficient `c_vol = Cb`, as an observation at `b₀ =
c_vol/C`. -/
private theorem hostAdapter_obs {C cv a M u : ℝ} {o : Obs} (hC : 1 ≤ C) (hcv : cv ≤ 1)
    (hM : 0 < M) (h : ObsVol C cv a M u o) :
    ObsAt (cv / C) (max a 0) M u o ∧ volCoef C cv o = cv := by
  have hC0 : 0 < C := by linarith
  cases o with
  | spectral b E =>
    obtain ⟨h1, h2⟩ := h
    have hb : b = cv / C := by rw [eq_div_iff hC0.ne', mul_comm]; exact h1
    refine ⟨⟨hb.ge, ?_, h2.trans ?_⟩, h1⟩
    · rw [hb, div_le_one hC0]; exact hcv.trans hC
    · refine div_le_div_of_nonneg_right ?_ ?_
      · linarith [le_max_left a 0]
      · exact div_nonneg hM.le (zero_le_one.trans (one_le_height M E))
  | transmission => exact ⟨trivial, rfl⟩

/-- The frame and the constants of §34 in the order of §33.7. -/
private theorem hostAdapter_facts (κ a : ℝ) (hκ : 0 < κ ∧ κ < 4) (hW : HostPaths κ) :
    ∃ (lo : TrnLow) (C : ℝ), lo.OK ∧ lo.κ = κ ∧ 1 ≤ C ∧ InLow fun kt _ c _ pr _ M =>
      ∀ (o : Obs) (u : ℝ), TrnEnergy κ M u → ObsVol C pr.cv a M u o →
        ∃ P : Pre, HostAdapter_Facts P (lo.warm kt c pr.H₂) pr M ∧ P.o = o ∧ P.u = u := by
  -- the constants before the number of moments
  obtain ⟨CP, d₁, am, ap, Cb, Cv, -, hd0, hd1, ham, hamp, hP⟩ := hW
  obtain ⟨Cb₁, Cv₁, am₁, ap₁, ha1, ha2, hR60⟩ := hostWarm_root 60 le_rfl Cb Cv am ap ⟨ham, hamp⟩
  obtain ⟨cq, Cq₀, hcq, hcC, hroot⟩ := trn_root κ hκ
  obtain ⟨C, hC1, hclock⟩ := trn_clock κ hκ cq Cq₀ hcq hcC (max a 0) (le_max_right _ _)
  obtain ⟨cY, Cν, -, -, hwin⟩ := winOK_transition κ hκ
  obtain ⟨lo₀, hlo₀⟩ := inner_low
  obtain ⟨Cw, hCw⟩ : ∃ Cw, Cw = max (max (4 * Cb₁ 0) (4 * Cb₁ 60)) (max (Real.log (Cν + 3)) 2) :=
    ⟨_, rfl⟩
  have w1 : 4 * Cb₁ 0 ≤ Cw := hCw ▸ (le_max_left _ _).trans (le_max_left _ _)
  have w2 : 4 * Cb₁ 60 ≤ Cw := hCw ▸ (le_max_right _ _).trans (le_max_left _ _)
  have w3 : Real.log (Cν + 3) ≤ Cw := hCw ▸ (le_max_left _ _).trans (le_max_right _ _)
  have w4 : 2 ≤ Cw := hCw ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cq, hCq⟩ : ∃ Cq, Cq = max (max Cq₀ C) (max (1 / cq) 1) := ⟨_, rfl⟩
  have q1 : Cq₀ ≤ Cq := hCq ▸ (le_max_left _ _).trans (le_max_left _ _)
  have q2 : C ≤ Cq := hCq ▸ (le_max_right _ _).trans (le_max_left _ _)
  have q3 : 1 / cq ≤ Cq := hCq ▸ (le_max_left _ _).trans (le_max_right _ _)
  have q4 : 1 ≤ Cq := hCq ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hCq0 : 0 < Cq := by linarith
  refine ⟨{ toLowPar := { lo₀ with
              aH := 1, κm := 1 / 4, κp := 4, ρ₀ := 1 / 16, qg := 1 / 8, Cent := Cw, Cm := Cν
              b := am₁ / 4, B := 4 * ap₁, cq := cq, Cq := Cq, a₁ := 1 / 16, D₂ := 202
              Kt := 1, CX := 1, Sl := 1 }
            κ := κ, d₁ := d₁ }, C, ⟨?_, hκ.1, hκ.2, hd0, hd1⟩, rfl, hC1, ?_⟩
  · obtain ⟨b1, b2, b3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, b20, -, -, -, -, b25⟩ :=
      hlo₀
    refine ⟨b1, b2, b3, by norm_num, le_rfl, le_rfl, by norm_num, le_rfl, by norm_num, le_rfl,
      ?_, ?_, ?_, hcq, hcC.trans q1, q4, ?_, by norm_num, by norm_num, b20, le_rfl, le_rfl, le_rfl,
      ?_, b25⟩
    · change 0 ≤ Cw; linarith
    · change 0 < am₁ / 4; linarith
    · change 16 * (am₁ / 4) ≤ 4 * ap₁; linarith
    · change 1 ≤ cq * Cq
      rw [div_le_iff₀ hcq] at q3; linarith
    · change 2 * 1 ≤ Cw; linarith
  refine Eventually.of_forall fun kt => Eventually.of_forall fun _ => Eventually.of_forall fun c =>
    Eventually.of_forall fun _ => ?_
  unfold InOrder
  refine Eventually.of_forall fun k₀ => ?_
  -- the order of the moments
  obtain ⟨Mo, hMo⟩ : ∃ Mo, Mo = max 60 (2 * k₀) := ⟨_, rfl⟩
  have o1 : 60 ≤ Mo := hMo ▸ le_max_left _ _
  have o2 : 2 * k₀ ≤ Mo := hMo ▸ le_max_right _ _
  obtain ⟨C27, C', hC27, hC', hP⟩ := hP Mo o1
  obtain ⟨Cb₂, Cv₂, am₂, ap₂, -, -, hRo⟩ := hostWarm_root Mo o1 Cb Cv am ap ⟨ham, hamp⟩
  filter_upwards [eventually_ge_atTop (max (max C27 C') (max (Cb₂ (2 * k₀)) (Cv₂ k₀)))] with H₁ hH₁
  simp only [max_le_iff] at hH₁
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hH₁
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  refine Eventually.of_forall fun α => Eventually.of_forall fun H₂ =>
    Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_gt_atTop (1000 : ℝ)] with C₁ hC₁
  have hB : 4000 < 30 * C₁ := by linarith
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Rs hRs
  obtain ⟨C₀, hC₀, hfam⟩ := pathFam_ok (τ / 800) C₁ Rs (by positivity) (by linarith) hRs
  refine Eventually.of_forall fun c₂ => ?_
  filter_upwards [self_mem_nhdsWithin] with c₃ (hc₃ : 0 < c₃)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₃ hH₃ e _
  have hH₃0 : 0 < H₃ := by linarith
  -- the volume coefficient, the accuracy and the grid
  filter_upwards [Ioc_mem_nhdsGT (lt_min one_pos (by positivity : (0 : ℝ) < 1 / (992 * H₃)))]
    with cv ⟨hcv0, hcv⟩
  have hcv1 : cv ≤ 1 := hcv.trans (min_le_left _ _)
  have hcv2 : cv ≤ 1 / (992 * H₃) := hcv.trans (min_le_right _ _)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (cv / 4) (1 / 32) := ⟨_, rfl⟩
  have e1 : 0 < ε := hε ▸ lt_min (by linarith) (by norm_num)
  have e2 : ε ≤ cv / 4 := hε ▸ min_le_left _ _
  have e3 : ε ≤ 1 / 32 := hε ▸ min_le_right _ _
  obtain ⟨δ₁, hδ₁, M₁, -, hr1⟩ := hR60 (30 * C₁) hB ε e1 (by linarith)
  obtain ⟨δ₂, hδ₂, M₂, -, hr2⟩ := hRo (30 * C₁) hB ε e1 (by linarith)
  obtain ⟨L₀s, hP⟩ := hP (30 * C₁) 19 (1 / H₃) C₀ hB le_rfl hC₀ (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  obtain ⟨Ag, M₃, hP⟩ := hP (max L₀s 1) (le_max_left _ _)
  refine Eventually.of_forall fun AF => Eventually.of_forall fun N0 => ?_
  obtain ⟨M₄, hclk⟩ := clock_nodes cq Cq (max L₀s 1) Ag N0 AF (88 + lo₀.CF + 3) hcq
    (hcC.trans q1) (lt_max_of_lt_right one_pos)
  obtain ⟨M₅, -, hwin⟩ := hwin 19 (30 * C₁) (max L₀s 1) 1 (le_max_right _ _)
  obtain ⟨M₆, htiles⟩ := tiles_of C₁ hB
  obtain ⟨M₇, hcosts⟩ := costs_out 1 one_pos
  obtain ⟨pr, hpr⟩ : ∃ pr : CenPar,
    pr = ⟨k₀, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ := ⟨_, rfl⟩
  have hlev := hostAdapter_levels pr (by rw [hpr]; change 62 ≤ C₁; linarith)
    (by rw [hpr]; exact hRs) (by rw [hpr]; exact hc₃)
  filter_upwards [eventually_ge_atTop M₁, eventually_ge_atTop M₂, eventually_ge_atTop M₃,
    eventually_ge_atTop M₄, eventually_ge_atTop M₅, eventually_ge_atTop M₆, eventually_ge_atTop M₇,
    hroot, hclock (cv / C) cv (by positivity) hcv0, hostAdapter_sizes (30 * C₁) hB,
    hostAdapter_scales Cq hCq0, hlev, trialMassOf_bounds, hfam]
    with M hM₁ hM₂ hM₃ hM₄ hM₅ hM₆ hM₇ hroot hclock hsizes hscales hlev hmass hfam o u hu ho
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ := hscales
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  -- the side of the torus
  obtain ⟨hobs, hcoef⟩ := hostAdapter_obs hC1 hcv1 hM0 ho
  obtain ⟨hm1, hm2⟩ := hmass o (hostAdapter_volP hM0 (by positivity) hobs)
  have hh := one_le_height M u
  obtain ⟨-, -, -, hL, -⟩ := hclock o u (cq * height M u) hu hobs
    (le_mul_of_one_le_right hcq.le hh) le_rfl (mul_le_mul_of_nonneg_right hcC (by linarith))
  obtain ⟨L, hLdef⟩ : ∃ L, L = hostSide o M := ⟨_, rfl⟩
  rw [← hLdef] at hL
  have iL : NeZero L := ⟨by
    rintro rfl
    have := (Real.exp_pos (11 * lastTime M)).trans_le hL
    simp at this⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Host.tileCount L (Host.tileTarget M (30 * C₁)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Host.tileCount k ⌈Real.log M ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨np, hnp⟩ : ∃ np, np = 6 * Host.tileLen L k := ⟨_, rfl⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := hsizes L hL k q np hk hq hnp
  have ik : NeZero k := ⟨by omega⟩
  have iq : NeZero q := ⟨by omega⟩
  have inp : NeZero np := ⟨by
    rintro rfl
    have : 0 < M ^ 32 := by positivity
    simp only [Nat.cast_zero] at t6
    linarith⟩
  -- the root
  obtain ⟨m, hm, y1, y2, y3, y4⟩ := hroot u hu (trialMassOf o M) hm1 hm2 np
    ((pow_le_pow_right₀ hM1 (by norm_num)).trans t6)
  obtain ⟨c1, c2, c3, -, -, -⟩ := hclock o u m.im hu hobs y1 y3 y4
  obtain ⟨𝔪, h𝔪⟩ : ∃ 𝔪, 𝔪 = trialMassOf o M := ⟨_, rfl⟩
  have hlogV : logVol o M = pVol L := by
    unfold pVol logVol hostVol
    rw [hLdef]; push_cast; rfl
  rw [hcoef] at c2
  rw [hlogV, ← h𝔪] at c1 c2
  rw [hlogV] at c3
  rw [← h𝔪] at hm1 hm2 hm
  have hY0 : 0 < m.im := hcq.trans_le y1
  have h𝔪0 : 0 < 𝔪 := by linarith
  -- the clock
  obtain ⟨l1, l2, l3, l4, l5⟩ := hlev
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ i, w i = if i = 0 then (M ^ (-(2 * 202 + 130) : ℝ)) ^ 2
      else Real.exp (-(40 * roundRtest pr.c₃ pr.C₁ pr.Rs M i)) := ⟨_, fun _ => rfl⟩
  have hw0 : w 0 = (M ^ (-(2 * 202 + 130) : ℝ)) ^ 2 := by rw [hw, ite_eq_left rfl]
  have hws : ∀ s, 1 ≤ s → w s = Real.exp (-(40 * roundRtest pr.c₃ pr.C₁ pr.Rs M s)) := by
    intro s hs
    rw [hw, ite_eq_right (by omega)]
  obtain ⟨n, gF, g, N, kj, ret, kf, x, Ng, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13,
      d14, d15⟩ := hclk M hM₄ 𝔪 m.im L np hm1 hm2 y1
    (y2.trans (mul_le_mul_of_nonneg_right q1 (by linarith))) t8 (lvJ pr M + 500) (lvT pr M)
    (by omega) l1 l2 (l3.trans_le c3) 501 w (fun i _ => by
      rw [hw]
      split_ifs
      · exact pow_pos (Real.rpow_pos_of_pos hM0 _) 2
      · exact Real.exp_pos _) (by
      rw [Finset.sum_range_succ', hw0, add_comm]
      refine le_trans (le_of_eq ?_) l5
      exact congrArg _ (Finset.sum_congr rfl fun s _ => hws (s + 1) (by omega)))
  -- the frame
  obtain ⟨F, hF⟩ : ∃ F : Fr n, F = ⟨u, 𝔪, dPow M 1, 19, m, gF, N, kj⟩ := ⟨_, rfl⟩
  have hFE : F.E = u := by rw [hF]
  have hFm : F.m = m := by rw [hF]
  have hF𝔪 : F.𝔪 = 𝔪 := by rw [hF]
  have hF𝔟 : F.𝔟 = dPow M 1 := by rw [hF]
  have hFN : F.N = N := by rw [hF]
  have hFk : F.k = kj := by rw [hF]
  have hFg : F.g = gF := by rw [hF]
  have hFa : F.aρ = 19 := by rw [hF]
  clear hF
  subst hFE hFm hF𝔪 hFN hFk hFg
  have hAt : F.At (TsWindow κ) 19 (30 * C₁) (max L₀s 1) Ag M np := by
    refine ⟨hm2, by linarith, by rw [hF𝔟]; exact s3, by rw [hF𝔟]; linarith, ?_, hFa, t5, t6, t7,
      ⟨?_, hu.2⟩, hm, d1, ?_⟩
    · rw [hF𝔟, s5]; exact hm2
    · refine le_trans (le_of_eq ?_) hu.1
      rw [hF𝔟, hostAdapter_base]
      norm_num
    · rw [hF𝔟]; exact d2
  obtain ⟨hFok, hsig, -, hYM, hCν, hN61, -, hNw⟩ := hwin M hM₅ Ag F np hAt
  obtain ⟨-, -, -, -, hkm, hkn, -, hσβ⟩ := hFok
  have hYc : (F.m.im : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
  have hwim : (F.m / (F.m.im : ℂ)).im = 1 := by
    rw [Complex.div_ofReal_im, div_self hY0.ne']
  have hnear : F.Near F.m.im (F.m / (F.m.im : ℂ)) := by
    refine ⟨hwim, ?_, ?_⟩
    · rw [sub_self, abs_zero]; exact Real.rpow_nonneg h𝔪0.le _
    · rw [sub_self, norm_zero]; exact Real.rpow_nonneg h𝔪0.le _
  obtain ⟨-, -, k1, k2, k3, k4, k5, k6⟩ := hNw _ _ hnear
  have hwn : ‖F.m / (F.m.im : ℂ)‖ ≤ Cν := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY0.le, div_le_iff₀ hY0]
    exact hCν
  have hK1 : 1 ≤ F.K := (Real.one_le_rpow hM1 (by norm_num)).trans k1
  have hK0 : 0 < F.K := by linarith
  -- the warm host with the paths of all lengths
  obtain ⟨hf1, hf2⟩ := hfam F.𝔪 hm1
  obtain ⟨kr, hkr⟩ : ∃ kr : Option (Fin (lvJ pr M)) → ℕ, kr = fun r =>
    r.elim (termLen M) fun i => pathLen (τ / 800) C₁ Rs M (i + 1) := ⟨_, rfl⟩
  obtain ⟨Ur, hUr⟩ : ∃ Ur : Option (Fin (lvJ pr M)) → ℝ, Ur = fun r =>
    r.elim (termU M) fun i => pathU (τ / 800) C₁ Rs M (i + 1) := ⟨_, rfl⟩
  have hpok : ∀ r, PathOK C₀ M F.𝔪 F.𝔟 (kr r) (Ur r) := by
    rw [hF𝔟, hkr, hUr]
    rintro (_ | i)
    · exact hf2
    · refine hf1 (i + 1) (by omega) ?_
      have := i.isLt
      simp only [lvJ, hpr] at this
      omega
  obtain ⟨I, iI, la, lev, kk, pS, W, Wx, δ', As, Aw, hδ', hasg, hwarm, hpaths⟩ :=
    hP M hM₃ n F L k np hk t3 hnp hAt F.m.im (F.m / (F.m.im : ℂ)) hnear (Sd n) (sdLaw n)
      (sdLaw_rich F hkm hkn) (Option (Fin (lvJ pr M))) kr Ur
      (by rw [Fintype.card_option, Fintype.card_fin]; push_cast; exact l4) hpok
  subst hpr
  have p1 : F.𝔟 ^ (-(0.00018 : ℝ)) = dPow M (-(18 / 100000)) := by
    rw [hF𝔟, hostAdapter_base]; norm_num
  have p2 : F.𝔟 ^ (0.000016 : ℝ) = dPow M (16 / 1000000) := by
    rw [hF𝔟, hostAdapter_base]; norm_num
  have p3 : F.𝔟 ^ (-(0.0105 : ℝ)) = dPow M (-(105 / 10000)) := by
    rw [hF𝔟, hostAdapter_base]; norm_num
  have p4 : HaT M F.𝔟 = actCost M := by rw [hF𝔟]; exact s6
  rw [p4] at hasg
  rw [p4, p1, p2, p3] at hwarm
  simp only [p4] at hpaths
  obtain ⟨G0, hG0, -⟩ := Host.grid_cyclic_exists (l := L) (Real.sqrt (F.K / F.bo F.m.im))
    (Real.one_le_sqrt.2 k5)
  obtain ⟨P, hPd⟩ : ∃ P : Pre, P =
      { o := o, u := F.E, L := L, n := n, k := k, np := np, q := q, F := F, I := I, la := la
        As := As, Aw := Aw, acap := 1 / H₃, gp := ⟨lo₀.gp.q, c, H₂, kt, c⟩, g := g, x := x
        ret := ret, kf := kf, Hact := actCost M, pu := dPow M (16 / 1000000)
        pd := dPow M (-(18 / 100000)), bmax := M / 2 * dPow M (-(105 / 10000))
        rate := Real.exp (-actCost M / 32)
        lv := hostAdapter_lev ⟨k₀, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ M
        G0 := G0 } := ⟨_, rfl⟩
  have htl := htiles M hM₆ P (by rw [hPd]; exact hk) (by rw [hPd]; exact hq) (by rw [hPd]; exact t1)
    (by rw [hPd]; exact hN61)
  have hpl : ∀ r, P.PathLev H₁ (3 / 4 * d₁) (kr r) (Ur r) := by
    subst hPd
    refine fun r => ⟨(hpok r).1, fun mk => ?_⟩
    obtain ⟨ν, hν, h⟩ := hpaths mk
    obtain ⟨Elig, h1, h2⟩ := h r
    exact ⟨ν, hν, Elig, h1, hostAdapter_warmPaths (by linarith) g2 hY0.le h2⟩
  have honto : Function.Surjective P.tile :=
    hostAdapter_onto P (by rw [hPd]; exact t4) (by rw [hPd]; exact t2)
  refine ⟨P, ?_, by rw [hPd], by rw [hPd]⟩
  subst hPd
  obtain ⟨hsup, htl⟩ := htl
  have hacK : 0 ≤ 1 / H₃ * F.K := by positivity
  have hcost := (hcosts M hM₇ n F (1 / H₃) (2 ^ 21) hacK hN61 L k np (Site L ⊕ Site np) I (Sd n)
    (sdLaw n) la lev W Wx As Aw q hsup).2 (by rw [s7]; exact hasg)
  rw [s7] at hcost s8
  have hrate : Real.exp (-actCost M / 32) ≤ Real.exp (-Real.log M) :=
    Real.exp_le_exp.2 (by linarith)
  have hvol : pVol L ≤ cv * F.K := c2
  have hKinv : 1 / F.K = F.m.im / F.𝔪 := one_div_div _ _
  have hstart : gridTime g (ret 0) = 60 * Real.log F.𝔪 - Real.log F.m.im := by
    have h1 := d5 _ le_rfl
    rw [d4, d2.2.2.2.1, ← d4] at h1
    linarith
  have hYC : F.m.im ≤ Cq * Real.log M :=
    y2.trans (mul_le_mul_of_nonneg_right q1 (by linarith))
  -- the state at the start, for every mask
  have hlow : ∀ ω ∈ Aw, ∀ mk, ∃ ν : Site L → ℂ,
      IsPositiveRoot ((As mk).host F.m.im F ω) 0 (F.bo F.m.im) ν ∧
      AnalyticGap (analyticQ (Host.green ((As mk).host F.m.im F ω) (F.bo F.m.im) ν)
        (F.bo F.m.im)) ε ∧
      (let d := Host.resp F.K (F.bo F.m.im) ((As mk).host F.m.im F ω) ν
      EntranceLow d (gridTime g (ret 0)) (1 / 4 * (1 / 8)) Cw (Real.exp Cw) Cν 1
        (F.m / (F.m.im : ℂ)) (1 / 16) (1 / 4 * cv) (am₁ / 4 / (1 / 4)) (1 / 4 * (4 * ap₁)) (1 / 4) 4
        G0 {0, 60} (fun _ => 1 / 4 * Cw) ∧
      EntranceHigh d k₀ H₁ G0 ∧ (∀ x, ‖d.ν x - F.m / (F.m.im : ℂ)‖ ≤ cv) ∧ LowC11 H₁ d) := by
    intro ω hω mk
    have hH := hwarm.host ω hω mk
    have hs := hH.1
    have hβi : (F.bo F.m.im)⁻¹ ≤ M ^ 100 := k4.trans (pow_le_pow_right₀ hM1 (by norm_num))
    obtain ⟨ν, v1, v2, v3, v4, v5⟩ := hr1 M hM₁ L k hk t3 np hnp _ _ CP _ k3 hβi k5 k6 hwim _ _
      (hostAdapter_hostWarm o1 (hδ'.trans (min_le_left _ _)) hH)
    obtain ⟨ν₂, u1, -, -, u4, -⟩ := hr2 M hM₂ L k hk t3 np hnp _ _ CP _ k3 hβi k5 k6 hwim _ _
      (hostAdapter_hostWarm le_rfl (hδ'.trans (min_le_right _ _)) hH)
    obtain ⟨ν₃, -, hν₃, -⟩ := hwarm.trans mk
    obtain ⟨z1, -, z3⟩ := hν₃ ω hω
    have hq01 : 0 ≤ ε ∧ ε < 1 := ⟨e1.le, by linarith⟩
    have r1 : ν₂ = ν := positiveRoot_unique hs.1 hs.2 k3 hq01 v1 v3 u1
    have r2 : ν₃ ω = ν := positiveRoot_unique hs.1 hs.2 k3 hq01 v1 v3 z1
    rw [r1] at u4
    rw [r2] at z3
    have hent := hostAdapter_entrance (s := gridTime g (ret 0)) (Cν := Cν) (Cent := Cw)
      (b := am₁ / 4) (B := 4 * ap₁) (κm := 1 / 4) (κp := 4) (ρ₀ := 1 / 16) (H₁ := H₁) (cv := cv)
      (k := k₀) hs k3 k5 v1 hwim e1.le e3 e2 v2 v3 hG0 (v5 G0 hG0) hwn w3 (by linarith)
      (by linarith) ((mul_le_mul_of_nonneg_left (v4.1 0 (by simp)) (by norm_num)).trans w1)
      ((mul_le_mul_of_nonneg_left (v4.1 60 (by simp)) (by norm_num)).trans w2)
      (by linarith) le_rfl (by norm_num) (by norm_num) o2 u4 g3 g4
    refine ⟨ν, v1, v3, hent.1, hent.2.1, hent.2.2, ?_⟩
    exact hostAdapter_c11 (hK1 : 1 ≤ F.Ko F.m.im) k3.le (fun x => (v1.2.2 x).le) g1 z3
  refine ⟨⟨⟨rfl, h𝔪, h𝔪0, hY0, hK1⟩, ⟨hF𝔟, s1⟩, ⟨?_, t9⟩, ⟨?_, ?_, ?_, ?_, s10⟩, ⟨?_, hYM, ?_, ?_⟩,
    ⟨rfl, rfl, rfl, le_rfl, le_rfl, le_rfl⟩, ⟨hkm, hkn, d3, d4⟩, ⟨d5, ?_⟩, ⟨⟨Ng, ?_⟩, d11⟩,
    ⟨t3, t4, hnp, hsup⟩, htl, ⟨_, _, _, _, hasg⟩, ?_, hwarm.resid, hwarm.site, hcost, ?_, ?_⟩,
    rfl, ⟨rfl, rfl, rfl, rfl, (Real.exp_pos _).le, hrate, rfl⟩, hLdef, hu, ⟨hvol, c3⟩,
    ⟨np, inp, ?_, hm⟩, ⟨⟨c1.1, ?_, ?_, c1.2.2.2.1, ?_⟩, y1, hYC, y3, ?_⟩, ⟨d6, d7⟩, ⟨d8, d9⟩,
    ⟨d12, fun i hi => d13 i (by omega), d14, ?_, fun s hs1 hs2 => ?_⟩, ⟨fun j hj1 hj2 => ?_, ?_⟩,
    ?_, honto⟩
  · exact hu.2.trans (by linarith [hκ.1])
  · change 0 ≤ actCost M
    rw [← s7]; exact Real.rpow_nonneg hM0.le _
  · change 0 ≤ dPow M _
    rw [hostAdapter_dPow hM0.le]; exact Real.rpow_nonneg hM0.le _
  · change 0 < dPow M _
    rw [hostAdapter_dPow hM0.le]; exact Real.rpow_pos_of_pos hM0 _
  · change dPow M _ ≤ dPow M _
    rw [hostAdapter_dPow hM0.le, hostAdapter_dPow hM0.le]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  · obtain ⟨h1, h2, -, h4, -⟩ := hsig 0 (Nat.zero_le _)
    exact (hostAdapter_powers s1 k1 h2 h4 h1 (by rw [hF𝔟]; exact s11) (hσβ 0 (Nat.zero_le _))).2
  · change (F.N : ℝ) + 2 ≤ M
    linarith
  · intro j hj
    obtain ⟨h1, h2, -, h4, -⟩ := hsig j hj
    exact ⟨h1, (hostAdapter_powers s1 k1 h2 h4 h1 (by rw [hF𝔟]; exact s11) (hσβ j hj)).1⟩
  · change gridTime F.g (ret 0) = _
    rw [d4]; exact d2.2.2.2.1
  · change GridSizes L (1 / F.K) g Ng x N0 AF _
    rw [hKinv]; exact d10
  · intro ω hω mk
    have h := hwarm.host ω hω mk
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · refine hostAdapter_small (t2.trans t4) (Real.exp_pos _).le ?_ ?_
    · exact hrate.trans (Real.exp_le_one_iff.2 (by linarith))
    · change 62 * pVol L ≤ 1 / H₃ * F.K / 16
      have h1 := hvol.trans (mul_le_mul_of_nonneg_right hcv2 hK0.le)
      have h2 : 1 / H₃ * F.K / 16 = 62 * (1 / (992 * H₃) * F.K) := by
        field_simp; norm_num
      rw [h2]
      linarith
  · intro ω hω mk
    obtain ⟨ν, v1, v2, v3, v4, v5, v6⟩ := hlow ω hω.1 mk
    exact ⟨ν, ε, ⟨e1.le, by linarith⟩, v1, v2, fun _ => v3, v4, v5, v6⟩
  · exact (pow_le_pow_right₀ hM1 (by norm_num)).trans t6
  · exact c1.2.1.trans (mul_le_mul_of_nonneg_right (by change C ≤ Cq + 1; linarith) hK0.le)
  · exact c1.2.2.1.trans (mul_le_mul_of_nonneg_right (by change C ≤ Cq + 1; linarith) hM0.le)
  · exact c1.2.2.2.2.trans (mul_le_mul_of_nonneg_right (by change C ≤ Cq + 1; linarith) hM0.le)
  · exact y4.trans (mul_le_mul_of_nonneg_right q1 (by linarith))
  · change remVar (1 / F.K) _ - remVar (1 / F.K) _ = _
    rw [hKinv, d15 0 (by norm_num), hw0]
    rfl
  · change remVar (1 / F.K) _ - remVar (1 / F.K) _ = _
    rw [hKinv, d15 s (by omega), hws s hs1]
  · have h := hpl (some ⟨j - 1, by omega⟩)
    rw [hkr, hUr] at h
    simp only [Option.elim_some, Nat.sub_add_cancel hj1] at h
    unfold lvU
    rw [ite_eq_left hj2]
    exact h
  · have h := hpl none
    rw [hkr, hUr] at h
    exact h
  · change 59 * Real.log M ≤ gridTime g (ret 0)
    rw [hstart]
    exact s12 _ _ hm1 hY0 hYC

end Constants

/-- The adapter: the sources on the paths of the warm host give the evolution of §34. -/
theorem trn_host_stmt (κ a : ℝ) (hκ : 0 < κ ∧ κ < 4) (hW : WarmPathsIn κ) : TrnHostStmt' κ a := by
  obtain ⟨lo, C, h1, h2, h3, h4⟩ := hostAdapter_facts κ a hκ (hostPaths_of κ hκ hW)
  refine ⟨lo, C, h1, h2, h3, h4.mono fun kt sl c cx pr e M h o u hu ho => ?_⟩
  obtain ⟨P, hP, rfl, rfl⟩ := h o u hu ho
  exact hostAdapter_ok hP e

/-- The evolution of §34 exists for both observations and every energy of the range. -/
theorem trn_host_stmt_holds (κ a : ℝ) (hκ : 0 < κ ∧ κ < 4) : TrnHostStmt' κ a :=
  trn_host_stmt κ a hκ (warmPathsIn κ hκ)

end Anderson2D.Trans
