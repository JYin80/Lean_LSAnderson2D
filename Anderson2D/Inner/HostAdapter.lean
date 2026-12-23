module

public import Anderson2D.HostWarm.Pot
public import Anderson2D.HostWarm.Stmts
public import Anderson2D.Inner.Host
public import Anderson2D.Inner.HostClock
public import Anderson2D.Inner.HostDiag
public import Anderson2D.Inner.HostResid
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.Run

/-!
# The central evolution from the warm host

The host statement of §27 gives one central evolution with every hypothesis at once, §33.2–§33.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.PathWarm Anderson2D.Stage
open Anderson2D.Assign
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-- The input of the adapter from §27: the lists on the warm host at every order, with constants
that precede the order. -/
def WarmIn : Prop := ∃ (CP am ap : ℝ) (Cb Cv : ℕ → ℝ), 0 < CP ∧ 0 < am ∧ am ≤ ap ∧
  ∀ Mo : ℕ, 60 ≤ Mo → HostLists' Mo CP am ap Cb Cv

/-- The lists on the warm host at every order, from the warm host of §27. -/
theorem warmIn : WarmIn := by
  exact host_lists'

/-! ### The fields of one central evolution -/

/-- Sums over equivalent conditions agree. -/
private theorem hostAdapter_sum {α : Type*} [Fintype α] {p q : α → Prop} {_ : DecidablePred p}
    {_ : DecidablePred q} (h : ∀ a, p a ↔ q a) (f : α → ℝ) :
    ∑ a ∈ Finset.univ.filter p, f a = ∑ a ∈ Finset.univ.filter q, f a :=
  Finset.sum_congr (Finset.ext fun a => by simp [h a]) fun _ _ => rfl

namespace Pre

variable (P : Pre)

/-- The levels of §33: the run times of the returns, the thresholds of (33.2) [low:I:2], the ratio
`(log M)⁻²`, no level after the last ordinary one, and one exponent of the tests. -/
def hostAdapter_lev (pr : CenPar) (M : ℝ) : Lev :=
  { T := fun j => gridTime P.g (P.ret j)
    U := cenU (pr.τ / 200) pr.C₁ pr.Rs M
    dl := (Real.log M)⁻¹ ^ 2
    J := pr.J M
    Jt := pr.J M
    st := fun j => j
    θ := fun _ => pr.τ }

/-- The lists of one level on the hosts of all masks: the sources of one level of
Definition 11 [pa:lists]. -/
def HostAdapter_LevList (pr : CenPar) (M : ℝ) (nn : ℕ) (U : ℝ) : Prop :=
  0 < nn ∧
  ∀ mk : Finset (Tl P.k), ∃ ν : P.Ω → Site P.L → ℂ,
    (∀ ω ∈ P.Aw, IsPositiveRoot ((P.As mk).host P.Y P.F ω) 0 (P.F.bo P.Y) (ν ω)) ∧
    ∃ Elig : List (ℤ × ℤ) → Set P.Ω,
      (∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
        IsListFrom root nn (stepM M (excessVar P.o M)) (listBlock M) D →
        ∃ a : Tl P.k, (∀ s, Host.NearTile P.L P.k (ix a) (Host.tileLen P.L P.k / 4)
          (listSite P.L D s)) ∧ Elig D = {ω | (P.As mk).Bu P.F natD P.Hact mk ω a ≤ U}) ∧
      WarmLists (P.F.k P.F.N)
        (fun ω => Host.resp (P.F.Ko P.Y) (P.F.bo P.Y) ((P.As mk).host P.Y P.F ω) (ν ω))
        pr.H₁ P.Y nn (stepM M (excessVar P.o M)) (listBlock M) P.Aw Elig

/-- What the warm stage, the clock and the choice of the constants give for one central evolution:
the facts common to both ranges, and those of §33. -/
structure HostAdapter_Facts (lo : LowPar) (pr : CenPar) (M : ℝ) : Prop where
  /-- The facts common to both ranges. -/
  facts : P.Facts lo pr M
  /-- Every cost is charged, and the levels are those of §33. -/
  lev : P.Hact = 0 ∧ P.lv = P.hostAdapter_lev pr M
  /-- The rate of (33.3) [low:I:3]. -/
  rate : P.rate = M ^ (-pr.D₁)
  /-- (33.1) [low:I:1]. -/
  side : P.L = hostSide P.o M
  /-- The energy is central. -/
  energy : CenEnergy M P.u
  /-- `p ≤ c_vol K`. -/
  vol : pVol P.L ≤ pr.cv * P.F.K ∧ 100 * lastTime M ≤ pVol P.L
  /-- The free root on a comparison square. -/
  root : ∃ (l₀ : ℕ) (_ : NeZero l₀), M ^ 4 ≤ (l₀ : ℝ) ∧ FreeRoot l₀ P.u (1 / P.F.𝔪) P.F.m
  /-- The volumes and the height of the root. -/
  range : CenRange (lo.Cq + 1) M P.F.K (pVol P.L) ∧ lo.cq * Real.log M ≤ P.Y ∧
    P.Y ≤ lo.Cq * Real.log M ∧ lo.cq * height M P.u ≤ P.Y ∧ P.Y ≤ lo.Cq * height M P.u
  /-- `59Λ ≤ i_w ≤ 61Λ`. -/
  start : 59 * Real.log M ≤ gridTime P.g (P.ret 0) ∧
    gridTime P.g (P.ret 0) ≤ 61 * Real.log M
  /-- The ordinary times and the last time. -/
  nodes : (∀ j, 1 ≤ j → j ≤ pr.J M → gridTime P.g (P.ret j) = levelTime pr.C₁ pr.Rs M j) ∧
    gridTime P.g (P.ret (pr.J M + 1)) = lastTime M ∧ P.ret (pr.J M + 1) < P.n
  /-- The two free increments. -/
  free : P.ret 0 ≤ P.kf 0 ∧ P.kf 0 < P.kf 1 ∧ P.kf 1 < P.kf 2 ∧ P.kf 2 ≤ P.ret 1 ∧
    remVar (1 / P.F.K) (gridTime P.g (P.kf 0)) - remVar (1 / P.F.K) (gridTime P.g (P.kf 1)) =
      (M ^ (-(2 * lo.D₂ + 130))) ^ 2 ∧
    remVar (1 / P.F.K) (gridTime P.g (P.kf 1)) - remVar (1 / P.F.K) (gridTime P.g (P.kf 2)) =
      Real.exp (-(40 * cenR pr.c₃ M))
  /-- The lists of the ordinary levels and of the last family. -/
  lists : (∀ j, 1 ≤ j → j ≤ pr.J M →
      P.HostAdapter_LevList pr M (listCount (pr.τ / 200) pr.C₁ pr.Rs M j)
      (cenU (pr.τ / 200) pr.C₁ pr.Rs M j)) ∧
    P.HostAdapter_LevList pr M (lastCount M) (M * dPow M (-(35 / 100000)))
  /-- (25.10) [low:A:10] for the native potential at the start. -/
  diag : ∀ R, (P.toCen pr R).NatDiag pr M

end Pre

namespace Pre.HostAdapter_Facts

variable {P : Pre} {lo : LowPar} {pr : CenPar} {M : ℝ}

/-- The graph data of the evolution are those of the choices of the adapter. -/
theorem hostAdapter_gd (hC : P.HostAdapter_Facts lo pr M) (R : LegRun P.L P.n (Sd P.n)) :
    (P.toCen pr R).gd pr M = P.gd := by
  funext ω
  have h1 : ∀ v : Lev, v = P.hostAdapter_lev pr M →
      ({ B := P.B ω
         Gs := fun j => P.gr 11 (v.st j)
         Ga := P.gr 10
         U := v.U
         δ := v.dl
         J := v.J
         Jt := v.Jt } : GraphData (TileIndex P.q P.q)) =
      { B := P.B ω
        Gs := fun j => P.gr 11 (v.st j)
        Ga := P.gr 10
        U := cenU (pr.τ / 200) pr.C₁ pr.Rs M
        δ := (Real.log M)⁻¹ ^ 2
        J := pr.J M } := by
    rintro _ rfl; rfl
  exact (h1 _ hC.lev.2).symm

/-- The window cost of a list is the window cost of its sites. -/
theorem hostAdapter_winCost (hC : P.HostAdapter_Facts lo pr M) (R : LegRun P.L P.n (Sd P.n))
    (ω : P.Ω) (D : List (ℤ × ℤ)) : (P.toCen pr R).winCost pr M ω D =
      P.pathSum ω (listSite P.L D) := by
  have hS : ∀ A : TileIndex P.q P.q, (∃ x ∈ listSet P.L D, indexDist (P.tile x) A ≤ 1) ↔
      ∃ i, indexDist (P.tile (listSite P.L D i)) A ≤ 1 := by
    intro A
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_toFinset.1 hz)
      exact ⟨i, by rw [listSite, hi]; exact h⟩
    · rintro ⟨i, h⟩
      exact ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.2 (List.get_mem D i)), h⟩
  unfold CenHost.winCost Pre.pathSum
  rw [hC.hostAdapter_gd R]
  exact hostAdapter_sum (fun A => and_congr_right fun _ => hS A) _

/-- The gluing of the sources of the masks for one level: the lists of the level in the host,
eligible under the window cost of (33.5) [inner:loss]. -/
theorem hostAdapter_glue (hC : P.HostAdapter_Facts lo pr M) (R : LegRun P.L P.n (Sd P.n))
    (h0 : R.leg 0 = P.r₀) {nn : ℕ} {U : ℝ} (h : P.HostAdapter_LevList pr M nn U) :
    WarmLists (P.ret 0) (fun ω => R.datAt ω 0 (R.ret 0)) pr.H₁ P.Y nn (stepM M (excessVar P.o M))
      (listBlock M) P.good fun D => {ω | (P.toCen pr R).winCost pr M ω D ≤ U} := by
  classical
  have hF := hC.facts
  obtain ⟨hn, h⟩ := h
  choose ν hν Elig hE hW using h
  rw [← hF.joins.2.2.2] at hW
  have hm := hF.marked_meas
  refine ⟨hF.good_meas, fun root D hD => ⟨?_, ?_⟩⟩
  · simp only [hC.hostAdapter_winCost]
    have h1 := hF.pathSum_meas (listSite P.L D)
    let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
    exact measurableSet_le h1 measurable_const
  · choose q hqm hq using fun mk => ((hW mk).2 root D hD).2
    refine ⟨fun ω => q (P.mask ω) ω, ?_, fun ω hω => ?_⟩
    · let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
      exact choice_meas (fun ω => (P.gd ω).marked) hm
        (fun S ω => q (smask P.k P.q (S.image P.tl)) ω) fun S => hqm _
    · obtain ⟨hg, hU⟩ := hω
      obtain ⟨a, ha, hEa⟩ := hE (P.mask ω) root D hD
      have hne : 0 < D.length := by
        rw [List.length_pos_iff]
        obtain ⟨σ, step, ray, sel, qs, lo', hi, -, -, h2, h3, rfl⟩ := hD
        have h4 : sel.Nonempty := by
          rw [← Finset.card_pos]; omega
        obtain ⟨j, hj⟩ := h4
        intro h5
        rw [listSites, List.flatMap_eq_nil_iff] at h5
        have h6 := h5 j (by simpa using hj)
        rw [List.map_eq_nil_iff] at h6
        have h7 := congrArg List.length h6
        simp at h7
      have hU' : P.pathSum ω (listSite P.L D) ≤ U := by rw [← hC.hostAdapter_winCost R]; exact hU
      have h1 := hq (P.mask ω) ω ⟨hg.1, by
        rw [hEa]
        exact (hF.Bu_le_pathSum hg hne _ ha).trans hU'⟩
      obtain ⟨ν₀, h2, h3, -⟩ := hF.start_state R h0 hg
      have h4 := h2 _ (hν (P.mask ω) ω hg.1)
      simp only [h4] at h1
      change WarmEnd (R.datAt ω 0 (R.ret 0)) _ _ _ _ _
      rw [h3]
      exact h1

/-- Every supertile holds a site. -/
theorem hostAdapter_surj (hC : P.HostAdapter_Facts lo pr M) : Function.Surjective P.tile := by
  obtain ⟨hk4, hkL, -, -, hqm, -⟩ := hC.facts.super
  have hq : 1 ≤ P.q := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hk1 : 1 ≤ P.k := by omega
  have hqk : P.q ≤ P.k := by rw [hqm]; exact Nat.div_le_self _ _
  -- the map to the tile of an axis is onto
  have key : ∀ {L k : ℕ} [NeZero L], 1 ≤ k → k ≤ L → ∀ i < k,
      ∃ t : ZMod L, Host.tileOf L k t = i := by
    intro L k _ hk hkL i hi
    have hL : 0 < L := by omega
    -- the first site of the tile
    refine ⟨((i * L / k : ℕ) : ZMod L), ?_⟩
    have h1 : i * L / k < L := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc i * L < k * L := Nat.mul_lt_mul_of_pos_right hi hL
        _ = L * k := Nat.mul_comm _ _
    obtain ⟨T, hT⟩ : ∃ T, T = i * L / k := ⟨_, rfl⟩
    rw [Host.tileOf, ZMod.val_natCast_of_lt h1, ← hT]
    have h2 : k * T ≤ i * L := by rw [hT]; exact Nat.mul_div_le _ _
    have h3 : i * L < k * (T + 1) := by
      rw [hT, Nat.mul_comm k, ← Nat.div_lt_iff_lt_mul (by omega)]
      exact Nat.lt_succ_self _
    have h4 : k * (T + 1) = k * T + k := by ring
    refine Nat.div_eq_of_lt_le ?_ ?_
    · omega
    · have h5 : (i + 1) * L = i * L + L := by ring
      omega
  rintro ⟨A₁, A₂⟩
  have hax : ∀ A : ZMod P.q, ∃ x : ZMod P.L,
      ((Host.tileOf P.k P.q ((Host.tileOf P.L P.k x : ℕ) : ZMod P.k) : ℕ) : ZMod P.q) = A := by
    intro A
    obtain ⟨t, ht⟩ := key hq hqk A.val (ZMod.val_lt A)
    obtain ⟨x, hx⟩ := key hk1 hkL t.val (ZMod.val_lt t)
    exact ⟨x, by rw [hx, ZMod.natCast_zmod_val, ht, ZMod.natCast_zmod_val]⟩
  obtain ⟨x, hx⟩ := hax A₁
  obtain ⟨y, hy⟩ := hax A₂
  exact ⟨(x, y), Prod.ext hx hy⟩

/-- **Every hypothesis on one central evolution at once**, for every accuracy `e`. -/
theorem hostAdapter_ok (hC : P.HostAdapter_Facts lo pr M) (e : ℝ) :
    ∃ h : CenHost, h.OK lo pr e M ∧ h.o = P.o ∧ h.u = P.u := by
  have hF := hC.facts
  obtain ⟨hk, hN, hret, hr0⟩ := hF.joins
  have hbase : P.r₀.BaseOK := by
    refine ⟨hF.H₀_meas, fun ω => ?_⟩
    change RealSym (P.H₀ ω)
    by_cases hω : ω ∈ P.good
    · simp only [Pre.H₀, hω, ite_true]
      exact (hF.host ω hω.1 _).1
    · simp only [Pre.H₀, hω, ite_false]
      exact P.shift_sym _ _
  have hgJ : ∀ ω, (P.gd ω).J = pr.J M := fun ω => by
    change P.lv.J = _
    rw [hC.lev.2]; rfl
  obtain ⟨R, hR, h0, hRr, hc⟩ := inner_build P.r₀ P.ret hret rfl hbase hF.z₀_meas (pr.J M)
    pr.τ P.rs hF.warmData (fun ω A => (hF.resid_ok ω A).2.1) P.gd
    (fun _ => rfl) fun ω _ => ⟨rfl, rfl, rfl, rfl, hgJ ω⟩
  have hcg : Trans.CompGen R P.rs P.gd P.lv.θ P.lv.Jt := by
    rw [hC.lev.2]; exact hc
  have hKm : ∀ M', M' = M → trialMassOf P.o M' / P.Y = P.F.K := by
    rintro _ rfl; rw [← hF.frame.2.1]; rfl
  have hKe : (P.toCen pr R).K M = P.F.K := hKm M rfl
  have hms : (P.toCen pr R).mass M = P.F.𝔪 := hF.frame.2.1.symm
  have htN : ∀ j, tN R j = gridTime P.g (P.ret j) := fun j => by rw [tN, h0, hRr]; rfl
  have hg0 : (R.leg 0).g = P.g := by rw [h0]; rfl
  have hst : ∀ j, P.lv.st j = j := fun j => by rw [hC.lev.2]; rfl
  have hT : ∀ j, P.lv.T j = tN R j := fun j => by rw [htN, hC.lev.2]; rfl
  have hM0 : 0 < M := by linarith [hF.base.2]
  have hstart := hC.start
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg (by linarith [hF.base.2])
  refine ⟨P.toCen pr R, ?_, rfl, rfl⟩
  exact
  { side := hC.side
    energy := hC.energy
    vol := by rw [hKe]; exact hC.vol
    root := by rw [hms]; exact hC.root
    range := by rw [hKe]; exact hC.range
    coh := hR
    hyps := hF.hyps R hR h0 hRr hcg
    scale := by
      rw [hKe]
      change (R.leg 0).E = 0 ∧ (R.leg 0).γ = 1 / P.F.K
      rw [h0]; exact ⟨rfl, rfl⟩
    hop := fun i ω => by rw [hKe]; exact (hF.legs_all R hR h0 hRr hcg i ω).2
    start := by
      change Real.log M ≤ tN R 0 ∧ tN R 0 ≤ _
      rw [htN]; exact ⟨by linarith, hstart.2⟩
    nodes := by
      change (∀ j, 1 ≤ j → j ≤ pr.J M → tN R j = _) ∧ tN R (pr.J M + 1) = _ ∧
        R.ret (pr.J M + 1) < P.n
      simp only [htN, hRr]; exact hC.nodes
    comp := by rw [hC.hostAdapter_gd R]; exact hc
    warmData := by
      change WarmData (R.ret 0) _ ∧ Measurable[gridPast (R.ret 0)] _ ∧
        MeasurableSet[gridPast (R.ret 0)] _
      rw [hRr]; exact ⟨hF.warmData, hF.v₀_meas, hF.good_meas⟩
    first := fun A A' => by
      change ((P.gr 11 (P.lv.st 1)).Adj A A' ↔ _) ∧ ((P.gr 10 1).Adj A A' ↔ _)
      rw [hst]
      exact ⟨Iff.rfl, Iff.rfl⟩
    edges := fun j hj A A' => by
      have hj' : ¬ j ≤ 1 := by omega
      change ((P.gr 11 (P.lv.st j)).Adj A A' ↔ A ≠ A' ∧ P.Near (Real.exp (11 * tN R j)) A A') ∧
        ((P.gr 10 j).Adj A A' ↔ A ≠ A' ∧ P.Near (Real.exp (10 * tN R j)) A A')
      rw [hst, ← hT]
      simp only [Pre.gr, hj', ite_false]
      exact ⟨Iff.rfl, Iff.rfl⟩
    tiles := hF.tiles
    count := by
      obtain ⟨-, h1, -, h2, h3, h4⟩ := hF.super
      have h5 : P.q ≤ P.L := by
        rw [h3, Host.tileCount]
        exact (Nat.div_le_self _ _).trans h1
      change (P.q : ℝ) * P.q ≤ (P.L : ℝ) ^ 2
      have h6 : (P.q : ℝ) ≤ P.L := by exact_mod_cast h5
      nlinarith [Nat.cast_nonneg (α := ℝ) P.q]
    resid := fun ω => by rw [hKe, hC.hostAdapter_gd R]; exact hF.resid_ok ω
    native := fun ω => by
      change ctNative P.Y P.u (P.v₀ ω) = respHam' ((R.leg 0).H0 ω) ((R.leg 0).z₀ ω) + _
      rw [h0]
      exact hF.native ω _ fun A => GraphData.graphs_mem_out_zero _ _
    law := by
      rw [hms]
      refine hF.law (i := P.ret (pr.J M + 1)) (hret.monotone (Nat.zero_le _)) hC.nodes.2.2.le
        hC.nodes.2.1 _ fun ω x => ?_
      change P.v₀ ω x + (gridX (R.leg 0).g (R.leg 0).γ (R.ret (pr.J M + 1)) ω x -
        gridX (R.leg 0).g (R.leg 0).γ (R.ret 0) ω x) / P.Y = _
      rw [h0, hRr]; rfl
    moment := fun S hS => by
      have h1 := hF.moment S hS
      refine h1.trans (le_of_eq ?_)
      congr 1
      rw [hC.rate, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le, Real.rpow_def_of_pos hM0]
      have h2 : ∀ c : ℝ, Real.log M * (-pr.D₁ * c) = -(pr.D₁ * Real.log M * c) := fun c => by ring
      exact congrArg Real.exp (h2 _)
    lists := by
      change (∀ j, 1 ≤ j → j ≤ pr.J M → WarmLists (R.ret 0) (fun ω => R.datAt ω 0 (R.ret 0))
        pr.H₁ P.Y _ _ _ P.good _) ∧ WarmLists (R.ret 0) (fun ω => R.datAt ω 0 (R.ret 0))
        pr.H₁ P.Y _ _ _ P.good _
      have h1 : R.ret 0 = P.ret 0 := by rw [hRr]
      have h2 := fun nn U => hC.hostAdapter_glue R h0 (nn := nn) (U := U)
      rw [← h1] at h2
      exact ⟨fun j h1 h3 => h2 _ _ (hC.lists.1 j h1 h3), h2 _ _ hC.lists.2⟩
    entrance := fun ω hω => by
      obtain ⟨ν, -, h1, h2, h3, h4, h5⟩ := hF.start_state R h0 hω
      change (P.toCen pr R).LowAt lo (1 / 4) pr.cv (tN R 0) P.G0 (R.datAt ω 0 (R.ret 0)) ∧
        EntranceHigh (R.datAt ω 0 (R.ret 0)) pr.k pr.H₁ P.G0 ∧
        (∀ x, ‖(R.datAt ω 0 (R.ret 0)).ν x - P.F.m / (P.Y : ℂ)‖ ≤ pr.cv) ∧
        LowC11 pr.H₁ (R.datAt ω 0 (R.ret 0))
      rw [h1, htN]
      exact ⟨h2 R, h3, h4, h5⟩
    warmP := hF.warmP
    cells := fun j => by
      rw [hKe]
      change (gridOf P.L (Spatial.ellAt P.F.K (gridTime P.g (P.ret j)))).Comparable _ _
        (Spatial.ellAt _ (tN R j)) ∧ _
      rw [htN]; exact gridOf_ok P.L (hF.ell_one _) hF.consts.2.2.2.1 hF.consts.2.2.2.2.1
    sched := ⟨fun _ => rfl, fun i j => by
      rw [hKe]
      change (gridOf P.L (Spatial.ellAt P.F.K (gridTime P.g (P.ret i + j)))).Comparable _ _
        (Spatial.ellAt _ (gridTime (R.leg 0).g (R.ret i + j)))
      rw [hg0, hRr]
      exact (gridOf_ok P.L (hF.ell_one _) hF.consts.2.2.2.1 hF.consts.2.2.2.2.1).1⟩
    free := by
      rw [hKe]
      change R.ret 0 ≤ P.kf 0 ∧ _ ∧ _ ∧ P.kf 2 ≤ R.ret 1 ∧
        remVar _ (gridTime (R.leg 0).g (P.kf 0)) - remVar _ (gridTime (R.leg 0).g (P.kf 1)) = _ ∧
        remVar _ (gridTime (R.leg 0).g (P.kf 1)) - remVar _ (gridTime (R.leg 0).g (P.kf 2)) = _
      rw [hg0, hRr]; exact hC.free
    startLate := by
      change _ ≤ tN R 0
      rw [htN]; exact hstart.1
    onto := hC.hostAdapter_surj
    natDiag := hC.diag R }

end Pre.HostAdapter_Facts

/-! ### The low data of the warm host -/

section Low

variable {l : ℕ} [NeZero l]

/-- At a positive solution the form of `ℒ` is the pair energy of (17.3) [as:form]. -/
private theorem hostAdapter_lap (d : RespData l) (hM : (Spatial.SpatialData.ofResp d).IsMarkov)
    (f : Site l → ℝ) :
    f ⬝ᵥ (d.Lap *ᵥ f) = Host.pairEnergy (Spatial.SpatialData.ofResp d) Finset.univ f := by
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

/-- A square of side `R` has at most `R²` sites. -/
private theorem hostAdapter_card (x₀ y₀ : ZMod l) (R : ℕ) :
    ((sqrW x₀ y₀ R).card : ℝ) ≤ (R : ℝ) ^ 2 := by
  have h : (sqrW x₀ y₀ R).card ≤ (Finset.range R ×ˢ Finset.range R).card := by
    refine Finset.card_le_card_of_injOn (fun a => ((a.1 - x₀).val, (a.2 - y₀).val)) ?_ ?_
    · intro a ha
      simp only [sqrW, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ha
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (sub_left_inj.1 (ZMod.val_injective l hab.1))
        (sub_left_inj.1 (ZMod.val_injective l hab.2))
  rw [Finset.card_product, Finset.card_range] at h
  have h' : ((sqrW x₀ y₀ R).card : ℝ) ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast h
  rw [sq]
  push_cast at h'
  exact h'

/-- The weighted bounds of the rectangles of sides at most `ℓ` in the
form of (9.3), for the cells of a grid comparable `(1/3, 1)` to `ℓ`. -/
private theorem hostAdapter_cells {d : RespData l} (hh : 0 < d.h) (hc : ∀ a, 0 < d.mass a)
    {G : Spatial.CellGrid l} (hG : G.Comparable (1 / 3) 1 (ellOf d)) {k Mo : ℕ} (hk : k ≤ Mo)
    {Cb Cv : ℕ → ℝ} (hS : Host.SpatialBounds d (Finset.range (Mo + 1))
      (Finset.range (Mo + 1)) Cb Cv)
    {C : ℝ} (hC : Cv k ≤ C) : CellWeighted d k C G := by
  obtain ⟨-, hS⟩ := hS
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  intro S hSS I x
  obtain ⟨a, la, ha0, hal, ha, -, ha1⟩ := hG.1 I.1
  obtain ⟨b, lb, hb0, hbl, hb, -, hb1⟩ := hG.2 I.2
  have hw : ∀ {w : ℕ}, (w : ℝ) ≤ 1 * ellOf d → (w : ℝ) * Real.sqrt d.h ≤ 1 := fun {w} h => by
    rw [one_mul, ellOf, le_div_iff₀ hs] at h; exact h
  have hcell : cellSet G I = Host.rect (a, b) la lb := by
    ext z
    rw [cellSet, Host.rect, Finset.mem_filter, Finset.mem_filter, ← ha, ← hb]
    exact and_congr_right fun _ => Prod.ext_iff
  obtain ⟨-, h2⟩ := hS k (Finset.mem_range.2 (by omega))
  obtain ⟨h3, h4⟩ := h2 (a, b) la lb ha0 hb0 (hw ha1) (hw hb1)
  have h5 : Evol.MixLe d.mass (Host.weighted d k (Host.rect (a, b) la lb) S) (Cv k) := by
    rcases hSS with rfl | rfl
    · exact h3
    · exact h4
  have hne : (cellSet G I).Nonempty := by
    rw [hcell]
    refine ⟨(a, b), ?_⟩
    simp only [Host.rect, Finset.mem_filter, Finset.mem_univ, true_and, sub_self, ZMod.val_zero]
    exact ⟨ha0, hb0⟩
  have hrho : ∀ z, Probe.rhoSet d (cellSet G I) z =
      Host.setDist (cellSet G I) z * Real.sqrt d.h := by
    intro z
    unfold Probe.rhoSet Host.setDist
    rw [dite_eq_left hne, ← Finset.inf'_eq_csInf_image _ hne,
      Finset.apply_inf'_eq_inf'_comp hne (fun t => t * Real.sqrt d.h)
      (fun a b => min_mul_of_nonneg a b (Real.sqrt_nonneg _))]
    rfl
  have h6 := h5 (restrictTo (cellSet G I) x)
  rw [← hcell] at h6
  have e : ∀ y, (Host.weighted d k (cellSet G I) S *ᵥ restrictTo (cellSet G I) x) y =
      ((1 + Probe.rhoSet d (cellSet G I) y) ^ k : ℝ) * (S *ᵥ restrictTo (cellSet G I) x) y := by
    intro y
    rw [hrho]
    unfold Host.weighted
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    congr 3
    funext z
    rw [Matrix.mulVec_diagonal]
    unfold restrictTo
    split_ifs <;> simp
  have h7 : 0 ≤ wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) := by
    unfold wNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  refine le_trans (le_of_eq ?_) (h6.trans (mul_le_mul_of_nonneg_right hC h7))
  congr 1
  funext y
  exact (e y).symm

/-- The data of (23.4) [re:data] and the high moments at the start, from the output of the
warm host. -/
private theorem hostAdapter_low {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {K β : ℝ}
    (hK : 1 ≤ K) (hβ : 0 < β) {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) {w : ℂ}
    (hw : w.im = 1) {Cν ε e : ℝ} (hwn : ‖w‖ ≤ Cν) (hε : 0 < ε) (hε1 : ε ≤ 1 / 32) (hεe : 4 * ε ≤ e)
    (hn : ∀ x, ‖ν x - w‖ ≤ ε) (hgap : AnalyticGap (analyticQ (Host.green H β ν) β) ε)
    {Cb Cv Cb' Cv' : ℕ → ℝ} {am ap : ℝ} {k Mo : ℕ}
    (h1 : Host.SpatialBounds (Host.resp K β H ν) (Finset.range (60 + 1)) (Finset.range (60 + 1))
      Cb Cv)
    (h2 : Host.SpatialBounds (Host.resp K β H ν) (Finset.range (Mo + 1)) (Finset.range (Mo + 1))
      Cb' Cv') {G : Spatial.CellGrid l} (hG : G.Comparable (1 / 3) 1 (Real.sqrt (K / β)))
    (h3 : Host.FormEquiv (Spatial.SpatialData.ofResp (Host.resp K β H ν)) G am ap)
    {Cw H₁ s : ℝ} (hs : 0 ≤ s) (c0 : 0 ≤ Cw) (c1 : 4 * Cb 0 ≤ Cw) (c2 : 4 * Cb 60 ≤ Cw)
    (c3 : Real.log (Cν + 3) ≤ Cw) (hk : 2 * k ≤ Mo) (c4 : Cb' (2 * k) ≤ H₁) (c5 : Cv' k ≤ H₁) :
    EntranceLow (Host.resp K β H ν) s (1 / 4 * (1 / 8)) Cw (Real.exp Cw) Cν 1 w (1 / 16)
      (1 / 4 * e) (am / 4 / (1 / 4)) (1 / 4 * (4 * ap)) (1 / 4) 4 G {0, 60} (fun _ => 1 / 4 * Cw) ∧
    EntranceHigh (Host.resp K β H ν) k H₁ G := by
  have hK0 : 0 < K := by linarith
  have hM := Host.resp_isMarkov hH hK0 hβ hν
  have hh : (Host.resp K β H ν).h = β / K := rfl
  have hell : ellOf (Host.resp K β H ν) = Real.sqrt (K / β) := by
    rw [ellOf, hh, one_div, ← Real.sqrt_inv, inv_div]
  have hh0 : 0 < (Host.resp K β H ν).h := by rw [hh]; positivity
  have hell0 : 0 ≤ Real.sqrt (K / β) := Real.sqrt_nonneg _
  have hC0 : 0 ≤ Cν := (norm_nonneg _).trans hwn
  refine ⟨⟨fun x => ?_, fun a => ⟨hν.2.2 a, ?_⟩, ⟨hwn, hw.ge, fun x₀ y₀ R _ => ?_⟩, ?_, fun f => ?_,
    fun j hj => ?_⟩, h2.1 _ (Finset.mem_range.2 (by omega)) |>.trans c4,
    hostAdapter_cells hh0 hM.1 (by rw [hell]; exact hG) (by omega) h2 c5⟩
  · exact (hgap x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hε.le (by linarith) 2) (by positivity))
  · -- the field
    change ‖ν a‖ + 1 / (ν a).im ≤ _
    have e1 : |(ν a).im - w.im| ≤ ε := by
      have := (Complex.abs_im_le_norm (ν a - w)).trans (hn a)
      rwa [Complex.sub_im] at this
    rw [hw] at e1
    have e2 := (abs_le.1 e1).1
    have e3 : 1 / (ν a).im ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have e4 : ‖ν a‖ ≤ Cν + 1 / 32 := by
      calc ‖ν a‖ = ‖w + (ν a - w)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hwn ((hn a).trans hε1))
    have e5 : Cν + 3 ≤ Real.exp Cw := (Real.log_le_iff_le_exp (by linarith)).1 c3
    have e6 : 1 ≤ Real.exp (Cw * s) := Real.one_le_exp (by positivity)
    nlinarith [Real.exp_pos Cw]
  · -- the empirical error
    have e1 : ∑ a ∈ sqrW x₀ y₀ R, ‖(Host.resp K β H ν).ν a - w‖ ^ 2 ≤ (ε * R) ^ 2 := by
      calc _ ≤ ∑ a ∈ sqrW x₀ y₀ R, ε ^ 2 :=
            Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hn a) 2
        _ = (sqrW x₀ y₀ R).card * ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (R : ℝ) ^ 2 * ε ^ 2 :=
            mul_le_mul_of_nonneg_right (hostAdapter_card _ _ _) (by positivity)
        _ = _ := by ring
    refine (Real.sqrt_le_sqrt e1).trans ?_
    rw [Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · rw [hell]
    have key : ∀ {n : ℕ} {cz : ZMod l → Fin n},
        Spatial.ArcComparable cz (1 / 3) 1 (Real.sqrt (K / β)) →
        Spatial.ArcComparable cz (1 / 4) 4 (Real.sqrt (K / β)) := by
      intro n cz h i
      obtain ⟨a, len, b1, b2, b3, b4, b5⟩ := h i
      exact ⟨a, len, b1, b2, b3, b4.imp_left fun h => by linarith, by linarith⟩
    exact ⟨key hG.1, key hG.2⟩
  · rw [lapForm, hostAdapter_lap _ hM f]
    have := h3 f
    constructor
    · refine le_trans (le_of_eq ?_) this.1
      rw [show am / 4 / (1 / 4) = am by ring]; rfl
    · refine this.2.trans (le_of_eq ?_)
      rw [show 1 / 4 * (4 * ap) = ap by ring]; rfl
  · have h4 := h1.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact (h4 0 (by simp)).trans (by linarith)
    · exact (h4 60 (by simp)).trans (by linarith)

/-- (27.11) [low:C:11] with a larger constant. -/
private theorem hostAdapter_c11 {d : RespData l} {C C' : ℝ} (hC : C ≤ C') (hm : 1 ≤ d.m)
    (hβ : 0 ≤ d.β) (hy : ∀ x, 0 ≤ d.y x) (h : LowC11 C d) : LowC11 C' d := by
  obtain ⟨P, h1, h2, h3⟩ := h
  refine ⟨P, h1, h2, fun x => (h3 x).trans ?_⟩
  have := Real.log_nonneg hm
  gcongr
  exact hy x

end Low

/-! ### Sizes for large `M` -/

section Sizes

/-- `D^x = M^{x/10^4}`. -/
private theorem hostAdapter_dPow {M : ℝ} (hM : 0 < M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring

/-- A multiple of `log M` against a power of `D`. -/
private theorem hostAdapter_log (c : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ M in atTop, c * Real.log M ≤ dPow M x := by
  have h := (isLittleO_log_rpow_atTop (show 0 < x / 10000 by positivity)).bound
    (c := (|c| + 1)⁻¹) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M h1 hM
  have hl := Real.log_nonneg hM
  rw [hostAdapter_dPow (by linarith)]
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) hl]

/-- A constant against a power of `D`. -/
private theorem hostAdapter_const (c : ℝ) {x : ℝ} (hx : 0 < x) : ∀ᶠ M in atTop, c ≤ dPow M x := by
  filter_upwards [hostAdapter_log |c| hx, Real.tendsto_log_atTop.eventually_ge_atTop 1] with M h h1
  nlinarith [le_abs_self c, abs_nonneg c]

/-- The sizes of the levels of §33 and of the last family in the window of Definition 11
[pa:lists], and the number of levels. -/
private theorem hostAdapter_rows {τ C₁ Rs : ℝ} (hτ : 0 < τ) (hC₁ : 1 < C₁) (hRs : 1 < Rs) :
    ∀ᶠ M in atTop, ∀ 𝔪 η : ℝ, 0 ≤ η → η ≤ M⁻¹ → 𝔪 = (M⁻¹ + η)⁻¹ →
      (∀ j, 1 ≤ j → j ≤ cenJ C₁ Rs M →
        LevOK (τ * C₁ / 4000) M 𝔪 (dPow M 1) (listCount (τ / 200) C₁ Rs M j) (stepM M η)
          (listBlock M) (cenU (τ / 200) C₁ Rs M j)) ∧
      LevOK (τ * C₁ / 4000) M 𝔪 (dPow M 1) (lastCount M) (stepM M η) (listBlock M)
        (M * dPow M (-(35 / 100000))) ∧
      (cenJ C₁ Rs M : ℝ) + 2 ≤ M := by
  have hτ' : 0 < τ / 200 := by positivity
  have hC0 : 0 < C₁ := by linarith
  have hlR := Real.log_pos hRs
  filter_upwards [cen_schedule_eventually hτ' hC0 hRs, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4000 / (τ * C₁)),
    hostAdapter_const (τ * Rs / 1000) (x := 1 / 1000000) (by norm_num),
    hostAdapter_const 2 (x := 5 / 100000) (by norm_num),
    hostAdapter_const 2 (x := 191 / 1000000) (by norm_num),
    hostAdapter_const 2 (x := 9 / 100000) (by norm_num),
    hostAdapter_const 2 (x := 10000 - 155 / 100000) (by norm_num),
    hostAdapter_log (τ * C₁ / 2000) (x := 10000 - 155 / 100000) (by norm_num),
    hostAdapter_log (4 * (3 + 1 / Real.log Rs)) (x := 10000) (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hostAdapter_const 2 (x := 5000) (by norm_num)]
    with M hs hM1 hL1 e1 e2 e3 e4 e5 e6 e7 hL2 e8 𝔪 η hη0 hη1 h𝔪
  obtain ⟨-, sJ, s1, -, -, -, sk, -, sl, -⟩ := hs
  have hM0 : 0 < M := by linarith
  have hD : ∀ x, 0 < dPow M x := fun x => by
    rw [hostAdapter_dPow hM0]; exact Real.rpow_pos_of_pos hM0 _
  have hadd : ∀ x y, dPow M (x + y) = dPow M x * dPow M y := fun x y => by
    rw [hostAdapter_dPow hM0, hostAdapter_dPow hM0, hostAdapter_dPow hM0, ← Real.rpow_add hM0]
    congr 1; ring
  have hmono : ∀ {x y}, x ≤ y → dPow M x ≤ dPow M y := fun {x y} h => by
    rw [hostAdapter_dPow hM0, hostAdapter_dPow hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM1.le (by linarith)
  have hMD : dPow M 10000 = M := by rw [hostAdapter_dPow hM0]; norm_num
  have hb : ∀ x, dPow M 1 ^ x = dPow M x := fun x => by
    rw [hostAdapter_dPow hM0, hostAdapter_dPow hM0, ← Real.rpow_mul hM0.le]
    congr 1; ring
  have hm := Regrade.massM_bounds hM1.le hη0 hη1
  have hmass : Regrade.massM M η = 𝔪 := by rw [h𝔪]; rfl
  rw [hmass] at hm
  have hm0 : 0 < 𝔪 := by linarith
  -- the block
  obtain ⟨H, hH⟩ : ∃ H, H = listBlock M := ⟨_, rfl⟩
  have hH1 : (H : ℝ) ≤ dPow M (135 / 100000) := by rw [hH]; exact Nat.floor_le (hD _).le
  have hH2 : dPow M (13 / 10000) ≤ H := by
    have h1 : dPow M (135 / 100000) < H + 1 := by rw [hH]; exact Nat.lt_floor_add_one _
    have h2 : dPow M (135 / 100000) = dPow M (13 / 10000) * dPow M (5 / 100000) := by
      rw [← hadd]; norm_num
    have h3 : 1 ≤ dPow M (13 / 10000) := by
      have := hmono (show (0 : ℝ) ≤ 13 / 10000 by norm_num)
      rwa [hostAdapter_dPow hM0 0, zero_div, Real.rpow_zero] at this
    nlinarith
  have hH0 : (0 : ℝ) < H := (hD _).trans_le hH2
  have hstep : ((stepM M η : ℕ) : ℝ) ≤ H * Real.log 𝔪 := by
    unfold stepM
    rw [hmass, ← hH]
    by_cases h : 0 ≤ (H : ℝ) * Real.log 𝔪
    · exact Nat.floor_le h
    · exfalso
      apply h
      have h2 : 1 ≤ 𝔪 := by
        have h3 : (2 : ℝ) ≤ M := by
          have := hmono (show (5000 : ℝ) ≤ 10000 by norm_num)
          rw [hMD] at this; linarith
        linarith
      exact mul_nonneg hH0.le (Real.log_nonneg h2)
  have hwin : ∀ {n : ℕ}, 1 ≤ n → (n : ℝ) * H ≤ M / 2 * dPow M (-(9 / 1000000)) →
      ListWin 0.0013 9e-6 𝔪 (dPow M 1) n (stepM M η) H (n * H) := by
    intro n hn h
    refine ⟨hn, ?_, hstep, ?_⟩
    · rw [hb]; norm_num at hH2 ⊢; exact hH2
    · rw [hb]
      push_cast
      refine h.trans ?_
      rw [show (-9e-6 : ℝ) = -(9 / 1000000) by norm_num]
      exact mul_le_mul_of_nonneg_right hm.1 (hD _).le
  have hT0 : ∀ j, C₁ * Real.log M ≤ levelTime C₁ Rs M j := fun j => by
    unfold levelTime
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hRs.le)
  rw [← hH]
  refine ⟨fun j hj1 hjJ => ⟨?_, hwin ?_ ?_, ?_⟩, ⟨?_, hwin ?_ ?_, ?_⟩, ?_⟩
  · -- the count
    have h1 : τ / 200 * levelTime C₁ Rs M j / 10 < listCount (τ / 200) C₁ Rs M j + 1 :=
      Nat.lt_floor_add_one _
    have h2 := mul_le_mul_of_nonneg_left (hT0 j) hτ'.le
    have h3 : 4000 ≤ τ * C₁ * Real.log M := by
      rw [div_le_iff₀ (by positivity)] at hL1; linarith
    linarith
  · refine s1.trans (Nat.floor_mono ?_)
    have h2 : levelTime C₁ Rs M 1 ≤ levelTime C₁ Rs M j := by
      have := hT0 j
      simpa [levelTime] using this
    have := mul_le_mul_of_nonneg_left h2 hτ'.le
    linarith
  · have h2 : levelTime C₁ Rs M j ≤ levelTime C₁ Rs M (cenJ C₁ Rs M) := by
      unfold levelTime
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hRs.le (by omega)) (by positivity)
    have h3 : (listCount (τ / 200) C₁ Rs M j : ℝ) ≤ listCount (τ / 200) C₁ Rs M (cenJ C₁ Rs M) := by
      have h4 := mul_le_mul_of_nonneg_left h2 hτ'.le
      exact_mod_cast (Nat.floor_mono (by linarith) :
        listCount (τ / 200) C₁ Rs M j ≤ listCount (τ / 200) C₁ Rs M (cenJ C₁ Rs M))
    unfold listLen at sk
    rw [← hH] at sk
    push_cast at sk
    have h5 : dPow M (-(9 / 1000000)) = dPow M (-(1 / 100000)) * dPow M (1 / 1000000) := by
      rw [← hadd]; norm_num
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left e1
      (mul_nonneg (by linarith : 0 ≤ M / 2) (hD (-(1 / 100000))).le)
    have h7 := mul_le_mul_of_nonneg_right h3 hH0.le
    nlinarith
  · unfold cenU listLen
    rw [hb, ← hH, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    split_ifs
    · exact hmono (by norm_num)
    · exact le_of_eq (by norm_num)
  · have h1 : M * dPow M (-(155 / 100000)) = dPow M (10000 - 155 / 100000) := by
      rw [sub_eq_add_neg, hadd, hMD]
    rw [h1] at sl
    linarith
  · have h1 : M * dPow M (-(155 / 100000)) = dPow M (10000 - 155 / 100000) := by
      rw [sub_eq_add_neg, hadd, hMD]
    rw [h1] at sl
    have : (1 : ℝ) ≤ lastCount M := by linarith
    exact_mod_cast this
  · have h1 : (lastCount M : ℝ) ≤ M * dPow M (-(2 / 10000)) / H := by
      rw [hH]; exact Nat.floor_le (by have := hD (-(2 / 10000)); positivity)
    rw [le_div_iff₀ hH0] at h1
    refine h1.trans ?_
    have h5 : dPow M (-(9 / 1000000)) = dPow M (-(2 / 10000)) * dPow M (191 / 1000000) := by
      rw [← hadd]; norm_num
    rw [h5]
    have := mul_le_mul_of_nonneg_left e3 (mul_pos hM0 (hD (-(2 / 10000)))).le
    linarith
  · have h1 : M * dPow M (-(2 / 10000)) / H < lastCount M + 1 := by
      rw [hH]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hH0] at h1
    rw [hb]
    push_cast
    have h2 : dPow M (-(35 / 100000)) = dPow M (-0.00006) * dPow M (-(29 / 100000)) := by
      rw [← hadd]; norm_num
    have h3 : dPow M (-(2 / 10000)) = dPow M (-(29 / 100000)) * dPow M (9 / 100000) := by
      rw [← hadd]; norm_num
    have h4 : dPow M (135 / 100000) ≤ M * dPow M (-(29 / 100000)) := by
      have h := hmono (show (135 / 100000 : ℝ) ≤ 10000 + -(29 / 100000) by norm_num)
      rwa [hadd, hMD] at h
    have h5 := mul_le_mul_of_nonneg_left e4 (mul_pos hM0 (hD (-(29 / 100000)))).le
    rw [h2]
    rw [h3] at h1
    have h6 : M * dPow M (-(29 / 100000)) ≤ lastCount M * H := by linarith
    calc _ = dPow M (-0.00006) * (M * dPow M (-(29 / 100000))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (hD _).le
  · rw [hMD] at e7
    have h1 : (4 * (3 + 1 / Real.log Rs)) * Real.log M =
      12 * Real.log M + 4 * (Real.log M / Real.log Rs) := by ring
    have h2 : 0 ≤ Real.log M / Real.log Rs := by positivity
    linarith

/-- The sizes of the host, of its tiles, of the primary squares and of the supertiles at a side at
least `e^{11T}`. -/
private theorem hostAdapter_sizes {B₀ : ℝ} (hB : 4000 < B₀) : ∀ᶠ M in atTop, ∀ L : ℕ,
    Real.exp (11 * lastTime M) ≤ (L : ℝ) → ∀ k q np : ℕ,
    k = Host.tileCount L (Host.tileTarget M B₀) → q = Host.tileCount k ⌈Real.log M ^ 2⌉₊ →
    np = 6 * Host.tileLen L k →
    4 ≤ k ∧ k ≤ L ∧ 100 ≤ q ∧ q ≤ k ∧ M ^ (102 : ℕ) ≤ (L : ℝ) ^ 2 ∧ M ≤ L ∧
      M ^ (32 : ℕ) ≤ (np : ℝ) ∧ (np : ℝ) ≤ M ^ (B₀ + 1) := by
  filter_upwards [hostAdapter_log (B₀ + 2) (x := 5000) (by norm_num), eventually_ge_atTop (900 : ℝ),
    hostAdapter_log 1 (x := 5000) (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with M h1 hM h2 hΛ L hL k q np hk hq hnp
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hT : dPow M 5000 ≤ lastTime M := by
    unfold lastTime
    rw [hostAdapter_dPow hM0, hostAdapter_dPow hM0]
    nth_rewrite 2 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hL2 : M ^ (B₀ + 2) ≤ L := by
    refine le_trans ?_ hL
    rw [Real.rpow_def_of_pos hM0]
    have h3 : 0 ≤ dPow M 5000 := by
      rw [hostAdapter_dPow hM0]; exact Real.rpow_nonneg hM0.le _
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨X, hX⟩ : ∃ X, X = M ^ B₀ := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact Real.one_le_rpow hM1 (by linarith)
  have hXM : M ^ (B₀ + 2) = X * M ^ 2 := by
    rw [Real.rpow_add hM0, ← hX]; norm_num
  have hXp : ∀ a : ℕ, (a : ℝ) ≤ 4000 → M ^ a ≤ X := fun a ha => by
    rw [hX, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  obtain ⟨T, hTd⟩ : ∃ T, T = Host.tileTarget M B₀ := ⟨_, rfl⟩
  have hT1 : X ≤ T := by rw [hTd, hX]; exact Nat.le_ceil _
  have hT2 : (T : ℝ) ≤ 2 * X := by
    have : (T : ℝ) < X + 1 := by
      rw [hTd, hX]; exact Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le _)
    linarith
  have hT0 : 0 < T := by
    have : (0 : ℝ) < T := by linarith
    exact_mod_cast this
  obtain ⟨mt, hmt⟩ : ∃ mt, mt = ⌈Real.log M ^ 2⌉₊ := ⟨_, rfl⟩
  have hsq : dPow M 5000 ^ 2 = M := by
    rw [hostAdapter_dPow hM0, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have hmt2 : (mt : ℝ) ≤ 2 * M := by
    have h3 : (mt : ℝ) < Real.log M ^ 2 + 1 := by
      rw [hmt]; exact Nat.ceil_lt_add_one (sq_nonneg _)
    have h4 : Real.log M ^ 2 ≤ dPow M 5000 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [hsq] at h4
    linarith
  have hmt0 : 0 < mt := by
    rw [hmt]; exact Nat.ceil_pos.2 (by positivity)
  have hk1 : 100 * mt ≤ k := by
    rw [hk, ← hTd, Host.tileCount, Nat.le_div_iff_mul_le hT0]
    have h5 : (100 * mt * T : ℝ) ≤ L := by
      calc (100 * mt * T : ℝ) ≤ 100 * (2 * M) * (2 * X) := by gcongr
        _ = X * (400 * M) := by ring
        _ ≤ X * M ^ 2 := by gcongr; nlinarith
        _ ≤ L := by rw [← hXM]; exact hL2
    exact_mod_cast h5
  have hq1 : 100 ≤ q := by
    rw [hq, ← hmt, Host.tileCount, Nat.le_div_iff_mul_le hmt0]; exact hk1
  have hk4 : 4 ≤ k := by omega
  obtain ⟨a1, a2, a3, a4⟩ := Host.tileLen_bounds (N₀ := T) hT0 (by rw [hTd]; exact hk) hk4
  have hq2 : q ≤ k := by rw [hq]; exact Nat.div_le_self _ _
  have hXL : X ≤ L := by
    refine le_trans ?_ hL2
    rw [hXM]; nlinarith [one_le_pow₀ (n := 2) hM1]
  have b1 : (T : ℝ) ≤ Host.tileLen L k := by exact_mod_cast a1
  have b2 : (4 : ℝ) * Host.tileLen L k ≤ 5 * T := by exact_mod_cast a4.le
  have hnp' : (np : ℝ) = 6 * Host.tileLen L k := by rw [hnp]; push_cast; ring
  refine ⟨hk4, a3, hq1, hq2, ?_, ?_, ?_, ?_⟩
  · calc M ^ 102 = (M ^ 51) ^ 2 := by ring
      _ ≤ (L : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ((hXp 51 (by norm_num)).trans hXL) 2
  · have := hXp 1 (by norm_num)
    rw [pow_one] at this; linarith
  · have := hXp 32 (by norm_num)
    linarith
  · rw [Real.rpow_add hM0, Real.rpow_one, ← hX, hnp']
    nlinarith

end Sizes

/-! ### One evolution from the warm host -/

/-- The premises of the entrance weaken in the accuracy and in the order. -/
private theorem hostAdapter_warm {L k np : ℕ} [NeZero L] [NeZero np] {Z K β : ℝ} {w : ℂ}
    {δ δ' CP : ℝ} {Mo Mo' : ℕ} {Cb Cv : ℕ → ℝ} {am ap : ℝ} {H : Matrix (Site L) (Site L) ℂ}
    {Hp : Tl k → Matrix (Site np) (Site np) ℂ} (hδ : δ' ≤ δ) (hMo : Mo' ≤ Mo)
    (h : HostWarm L k np Z K β w δ' CP Mo Cb Cv am ap H Hp) :
    HostWarm L k np Z K β w δ CP Mo' Cb Cv am ap H Hp := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨a1, a2, a3, fun a => ?_, a5⟩
  obtain ⟨b1, b2, b3, ν, b4, b5, b6, b7, b8, b9⟩ := a4 a
  have hδ0 : 0 ≤ δ' := (norm_nonneg _).trans (b5 0)
  have hs : Finset.range (Mo' + 1) ⊆ Finset.range (Mo + 1) :=
    Finset.range_subset_range.2 (by omega)
  exact ⟨b1, b2, b3, ν, b4, fun x => (b5 x).trans hδ, fun v => (b6 v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0 hδ 2) (by positivity)),
    fun 𝔅 𝔙 h1 h2 => b7 𝔅 𝔙 (h1.trans hs) (h2.trans hs), b8, b9⟩

/-- The sources of a list with a larger constant. -/
private theorem hostAdapter_lists {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {kw : ℕ} {d : GridSpace (Site l) n Ωs → RespData l}
    {C C' Y : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') (hY : 0 ≤ Y) {nn h H : ℕ}
    {Bud : Set (GridSpace (Site l) n Ωs)} {Elig : List (ℤ × ℤ) → Set (GridSpace (Site l) n Ωs)}
    (hW : WarmLists kw d C Y nn h H Bud Elig) : WarmLists kw d C' Y nn h H Bud Elig := by
  refine ⟨hW.1, fun root D hD => ?_⟩
  obtain ⟨h1, q, h2, h3⟩ := hW.2 root D hD
  refine ⟨h1, q, h2, fun ω hω => ?_⟩
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7⟩ := h3 ω hω
  refine ⟨⟨a1, a2, a3, a4, fun v => (a5 v).trans ?_, a6⟩, fun v => (a7 v).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC hCC 2) hY
  · exact mul_le_mul_of_nonneg_right hCC (sq_nonneg _)

/-- The adapter: the lists on the warm host give the central evolution. -/
theorem host_stmt (a : ℝ) (hW : WarmIn) : HostStmt' a := by
  obtain ⟨CP, am, ap, Cb, Cv, -, ham, hamp, hW⟩ := hW
  obtain ⟨Cb1, Cv1, am1, ap1, ham1, hamp1, hR1⟩ :=
    hostWarm_root 60 le_rfl Cb Cv am ap ⟨ham, hamp⟩
  obtain ⟨cY, Cν, -, hCν, hWin⟩ := winOK_central
  obtain ⟨cq, Cq0, hcq, hcqC, hroot⟩ := inner_root
  obtain ⟨C, hC, hclock⟩ := inner_clock cq Cq0 hcq hcqC (max a 0) (le_max_right _ _)
  obtain ⟨lo0, hlo0⟩ := inner_low
  -- the low constants
  obtain ⟨Cw, hCw⟩ : ∃ Cw, Cw = max (max (4 * Cb1 0) (4 * Cb1 60)) (max (Real.log (Cν + 3)) 2) :=
    ⟨_, rfl⟩
  have w1 : 4 * Cb1 0 ≤ Cw := by rw [hCw]; exact (le_max_left _ _).trans (le_max_left _ _)
  have w2 : 4 * Cb1 60 ≤ Cw := by rw [hCw]; exact (le_max_right _ _).trans (le_max_left _ _)
  have w3 : Real.log (Cν + 3) ≤ Cw := by
    rw [hCw]; exact (le_max_left _ _).trans (le_max_right _ _)
  have w4 : 2 ≤ Cw := by rw [hCw]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cq, hCq⟩ : ∃ Cq, Cq = max (max Cq0 C) (1 / cq) := ⟨_, rfl⟩
  have q1 : Cq0 ≤ Cq := by rw [hCq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have q2 : C ≤ Cq := by rw [hCq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have q3 : 1 / cq ≤ Cq := by rw [hCq]; exact le_max_right _ _
  have q4 : 1 ≤ cq * Cq := by
    rw [div_le_iff₀ hcq] at q3; linarith
  obtain ⟨lo, hlo⟩ : ∃ lo : LowPar, lo =
      { gp := lo0.gp, aH := 1, κm := 1 / 4, κp := 4, ρ₀ := 1 / 16, qg := 1 / 8, Cent := Cw,
        Cm := Cν, b := am1 / 4, B := 4 * ap1, cq := cq, Cq := Cq, a₁ := 1 / 16, D₂ := 202,
        CF := lo0.CF, Kt := 1, CX := 1, Sl := 1 } := ⟨_, rfl⟩
  have hOK : lo.OK := by
    obtain ⟨o1, o2, o3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o4, -, -, -, -, o5⟩ := hlo0
    subst hlo
    exact ⟨o1, o2, o3, by norm_num, le_rfl, le_rfl, by norm_num, le_rfl, by norm_num, le_rfl,
      (by linarith : (0 : ℝ) ≤ Cw), (by linarith : 0 < am1 / 4),
      (by linarith : 16 * (am1 / 4) ≤ 4 * ap1), hcq, hcqC.trans q1, hC.trans q2, q4,
      by norm_num, by norm_num, o4, le_rfl, le_rfl, le_rfl, (by linarith : 2 * (1 : ℝ) ≤ Cw), o5⟩
  refine ⟨lo, C, hOK, hC, ?_⟩
  unfold InLow
  refine Eventually.of_forall fun kt => Eventually.of_forall fun _ => Eventually.of_forall fun c =>
    Eventually.of_forall fun _ => ?_
  unfold InOrder
  -- the constants of the run
  filter_upwards with k
  obtain ⟨Mo, hMo⟩ : ∃ Mo, Mo = max 60 (2 * k) := ⟨_, rfl⟩
  have hMo1 : 60 ≤ Mo := by omega
  have hMo2 : 2 * k ≤ Mo := by omega
  obtain ⟨C27, C', h27, hC', hL⟩ := hW Mo hMo1
  obtain ⟨Cb2, Cv2, am2, ap2, -, -, hR2⟩ := hostWarm_root Mo hMo1 Cb Cv am ap ⟨ham, hamp⟩
  filter_upwards [eventually_ge_atTop C27, eventually_ge_atTop C',
    eventually_ge_atTop (Cb2 (2 * k)), eventually_ge_atTop (Cv2 k)] with H₁ t1 t2 t3 t4
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  filter_upwards with α
  filter_upwards with H₂
  filter_upwards with Hs
  filter_upwards [eventually_ge_atTop (900 : ℝ)] with C₁ hC₁
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D₁ hD₁
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with Rs hRs
  filter_upwards with c₂
  filter_upwards [self_mem_nhdsWithin] with c₃ (hc₃ : 0 < c₃)
  filter_upwards with H₃ e _
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 992 by norm_num)] with cv ⟨hcv0, hcv1⟩
  filter_upwards with AF
  filter_upwards with N0
  obtain ⟨pr, hpr⟩ : ∃ pr : CenPar, pr =
    ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ := ⟨_, rfl⟩
  rw [← hpr]
  -- the constants of the warm host
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = 30 * C₁ := ⟨_, rfl⟩
  have hB : 4000 < B₀ := by rw [hB₀]; linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (cv / 4) (1 / 32) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 32 := by rw [hε]; exact min_le_right _ _
  have hε2 : 4 * ε ≤ cv := by
    have := min_le_left (cv / 4) (1 / 32 : ℝ)
    rw [← hε] at this; linarith
  obtain ⟨δ1, hδ1, m1, -, hR1⟩ := hR1 B₀ hB ε hε0 (by linarith)
  obtain ⟨δ2, hδ2, m2, -, hR2⟩ := hR2 B₀ hB ε hε0 (by linarith)
  obtain ⟨L₀s, hL⟩ := hL B₀ 19 1 D₁ (τ * C₁ / 4000) hB le_rfl hD₁ (by positivity) (min δ1 δ2)
    (lt_min hδ1 hδ2)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀, L₀ = max L₀s 1 := ⟨_, rfl⟩
  have hL₀1 : 1 ≤ L₀ := by rw [hL₀]; exact le_max_right _ _
  obtain ⟨Ag, m3, hL⟩ := hL L₀ (by rw [hL₀]; exact le_max_left _ _)
  obtain ⟨m4, -, hWin⟩ := hWin 19 B₀ L₀ 1 hL₀1
  have hck : lo.cq = cq ∧ lo.Cq = Cq ∧ lo.D₂ = 202 := by subst hlo; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨m5, hclk⟩ := clock_exist (lo.warm kt c H₂)
    (by change 0 < lo.cq ∧ lo.cq ≤ lo.Cq ∧ 10 ≤ lo.D₂
        rw [hck.1, hck.2.1, hck.2.2]; exact ⟨hcq, hcqC.trans q1, by norm_num⟩) pr
    (by subst hpr; exact ⟨by change 62 ≤ C₁; linarith, hRs, hc₃⟩) L₀ Ag (by linarith)
  obtain ⟨m6, htl⟩ := tiles_of C₁ (by linarith)
  obtain ⟨m7, hco⟩ := costs_out D₁ hD₁
  have hb0 : 0 < cv / C := by positivity
  filter_upwards [eventually_ge_atTop (max (max m1 m2) (max m3 m4)),
    eventually_ge_atTop (max (max m5 m6) (max m7 25)), hroot, hclock (cv / C) cv hb0 hcv0,
    hostAdapter_rows hτ (by linarith : 1 < C₁) (by linarith : 1 < Rs), hostAdapter_sizes hB,
    natDiag_of_pot hτ (by linarith : 2 ≤ C₁) (by linarith : 1 < Rs), excessVar_le_rpow 1 hb0,
    Real.tendsto_log_atTop.eventually_ge_atTop (120 * Real.log 2 + 1),
    hostAdapter_log Cq0 (x := 1) one_pos,
    hostAdapter_log 100 (x := 10000) (by norm_num),
    hostAdapter_log 1 (x := 1) one_pos]
    with M hM1 hM2 hroot hclock hrows hsz hdiag hexc hΛ n1 n2 n3 o u hu ho
  have hM1a : m1 ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM1
  have hM1b : m2 ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM1
  have hM1c : m3 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM1
  have hM1d : m4 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM1
  have hM2a : m5 ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM2
  have hM2b : m6 ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM2
  have hM2c : m7 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM2
  have hM25 : 25 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM2
  clear hM1 hM2
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΛ1 : 1 ≤ Real.log M := by linarith
  have hb : ∀ x, dPow M 1 ^ x = dPow M x := fun x => by
    rw [hostAdapter_dPow hM0, hostAdapter_dPow hM0, ← Real.rpow_mul hM0.le]
    congr 1; ring
  have hmono : ∀ {x y : ℝ}, x ≤ y → dPow M x ≤ dPow M y := fun {x y} h => by
    rw [hostAdapter_dPow hM0, hostAdapter_dPow hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hMD : dPow M 10000 = M := by rw [hostAdapter_dPow hM0]; norm_num
  have hD0 : ∀ x, 0 < dPow M x := fun x => by
    rw [hostAdapter_dPow hM0]; exact Real.rpow_pos_of_pos hM0 _
  -- the observation
  have hobs : ObsAt (cv / C) (max a 0) M u o := by
    cases o with
    | transmission => trivial
    | spectral b E =>
      obtain ⟨h1, h2⟩ := ho
      have h3 : b = cv / C := by rw [eq_div_iff (by linarith)]; linarith
      refine ⟨h3.ge, ?_, h2.trans ?_⟩
      · rw [h3, div_le_one (by linarith)]; linarith
      · have h4 : 0 ≤ scale M E := div_nonneg hM0.le
          (add_nonneg zero_le_one (le_max_right _ _))
        refine div_le_div_of_nonneg_right ?_ h4
        linarith [le_max_left a 0]
  have hvc : volCoef C cv o = cv := by
    cases o with
    | transmission => rfl
    | spectral b E => exact ho.1
  have hη1 : excessVar o M ≤ M⁻¹ := by
    have h := hexc o (by
      cases o with
      | transmission => trivial
      | spectral b E => exact hobs.1)
    rwa [Real.rpow_neg_one] at h
  have hη0 : 0 ≤ excessVar o M := by
    cases o with
    | transmission => exact (Real.exp_pos _).le
    | spectral b E => exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨𝔪, h𝔪⟩ : ∃ 𝔪, 𝔪 = trialMassOf o M := ⟨_, rfl⟩
  obtain ⟨hm1, hm2⟩ : M / 2 ≤ 𝔪 ∧ 𝔪 ≤ M := by
    rw [h𝔪]; exact Regrade.massM_bounds hM1 hη0 hη1
  have hm0 : 0 < 𝔪 := by linarith
  -- the sides
  obtain ⟨L, hL0⟩ : ∃ L, L = hostSide o M := ⟨_, rfl⟩
  have iL : NeZero L := ⟨by have := (hostSide_props o hM0).1; omega⟩
  have hLbig : Real.exp (11 * lastTime M) ≤ (L : ℝ) := by
    rw [hL0]
    exact (hclock o u (cq * Real.log M) hu hobs le_rfl
      (mul_le_mul_of_nonneg_right hcqC (by linarith))).2.2.2.1
  obtain ⟨kk, hkk⟩ : ∃ kk, kk = Host.tileCount L (Host.tileTarget M B₀) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Host.tileCount kk ⌈Real.log M ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨np, hnp⟩ : ∃ np, np = 6 * Host.tileLen L kk := ⟨_, rfl⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hsz L hLbig kk q np hkk hq hnp
  have ik : NeZero kk := ⟨by omega⟩
  have iq : NeZero q := ⟨by omega⟩
  have ip : NeZero np := ⟨by
    rintro h0
    rw [h0, Nat.cast_zero] at s7
    exact absurd s7 (not_le.2 (by positivity))⟩
  have hnp4 : M ^ 4 ≤ (np : ℝ) := (pow_le_pow_right₀ hM1 (by norm_num)).trans s7
  -- the free root
  obtain ⟨m, r1, r2, r3, r4, r5⟩ := hroot u hu 𝔪 hm1 hm2 np hnp4
  have hY0 : 0 < m.im := (mul_pos hcq (by linarith)).trans_le r2
  obtain ⟨v1, v2, v3, -, -, -⟩ := hclock o u m.im hu hobs r2 r3
  have hpV : logVol o M = pVol L := by
    rw [logVol, hostVol, pVol, hL0]; push_cast; rfl
  rw [hpV, ← h𝔪] at v1 v2
  rw [hpV] at v3
  rw [hvc] at v2
  -- the clocks
  obtain ⟨n, gF, g, N, kj, ret, k₁, k₂, k₃, x, Ng, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    g12, g13, g14, g15, g16, g17, g18⟩ := hclk M hM2a 𝔪 m.im L np hm1 hm2
      (by change lo.cq * _ ≤ _; rw [hck.1]; exact r2)
      (by change _ ≤ lo.Cq * _; rw [hck.2.1]
          exact r3.trans (mul_le_mul_of_nonneg_right q1 (by linarith))) s6 v3
  -- the frame
  obtain ⟨F, hF⟩ : ∃ F : Fr n, F = ⟨u, 𝔪, dPow M 1, 19, m, gF, N, kj⟩ := ⟨_, rfl⟩
  have hAt : F.At winC 19 B₀ L₀ Ag M np := by
    subst hF
    refine ⟨hm2, by change M ≤ 2 * 𝔪; linarith, hD0 1, ?_, ?_, rfl,
      ⟨3 * Host.tileLen L kk, by omega⟩, s7, s8, ?_, r1, g1, g2⟩
    · change dPow M 1 ≤ 2 * 𝔪
      have := hmono (show (1 : ℝ) ≤ 10000 by norm_num)
      rw [hMD] at this; linarith
    · change 𝔪 ≤ dPow M 1 ^ (10000 : ℝ)
      rw [hb, hMD]; exact hm2
    · change |u| ≤ 3 * dPow M 1 ^ (-(0.003 : ℝ))
      rw [hb]
      refine hu.trans (le_of_eq ?_)
      norm_num
  have hY : F.m.im = m.im := by rw [hF]
  have hNear : F.Near F.m.im (F.m / (F.m.im : ℂ)) := by
    have h𝔪F : 0 ≤ F.𝔪 := by rw [hF]; exact hm0.le
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.div_ofReal_im, div_self (by rw [hY]; exact hY0.ne')]
    · rw [sub_self, abs_zero]; exact Real.rpow_nonneg h𝔪F _
    · rw [sub_self, norm_zero]; exact Real.rpow_nonneg h𝔪F _
  obtain ⟨y1, y2, -, y4, y5, y6, -, y8⟩ := hWin M hM1d Ag F np hAt
  obtain ⟨-, -, z3, z4, z5, z6, z7, z8⟩ := y8 _ _ hNear
  have hkj : StrictMono F.k := y1.2.2.2.2.1
  have hkN : F.k F.N ≤ n := y1.2.2.2.2.2.1
  -- the lists
  obtain ⟨hrow1, hrow2, hrow3⟩ := hrows 𝔪 (excessVar o M) hη0 hη1 h𝔪
  obtain ⟨J, hJ⟩ : ∃ J, J = cenJ C₁ Rs M := ⟨_, rfl⟩
  obtain ⟨I, iI, la, lev, kkI, pS, Wh, Wx, δ', As, Aw, l1, hpot, hasg, hwarm, hlist⟩ :=
    hL M hM1c n F L kk np hkk s1 hnp hAt _ _ hNear (Sd n) (sdLaw n) (sdLaw_rich F hkj hkN)
      (Option (Fin J))
      (fun r => r.elim (lastCount M) fun j => listCount (τ / 200) C₁ Rs M (j.val + 1))
      (fun _ => stepM M (excessVar o M)) (fun _ => listBlock M)
      (fun r => r.elim (M * dPow M (-(35 / 100000))) fun j => cenU (τ / 200) C₁ Rs M (j.val + 1))
      (by rw [Fintype.card_option, Fintype.card_fin, hJ]; push_cast; linarith)
      (by
        have h1 : F.𝔪 = 𝔪 := by rw [hF]
        have h2 : F.𝔟 = dPow M 1 := by rw [hF]
        rw [h1, h2]
        rintro (_ | j)
        · exact hrow2
        · exact hrow1 (j.val + 1) (by omega) (by have := j.isLt; omega))
  -- the first grid
  obtain ⟨G0, hG0, -⟩ := Host.grid_cyclic_exists (l := L)
    (Real.sqrt (F.Ko F.m.im / F.bo F.m.im)) (Real.one_le_sqrt.2 z7)
  -- the choices
  let P : Pre :=
    { o := o, u := u, L := L, n := n, k := kk, np := np, q := q, F := F, I := I, la := la
      As := As, Aw := Aw, acap := 1, gp := (lo.warm kt c H₂).gp, g := g, x := x, ret := ret
      kf := fun i => if i = 0 then k₁ else if i = 1 then k₂ else k₃
      Hact := 0, pu := F.𝔟 ^ (0.000016 : ℝ), pd := F.𝔟 ^ (0.000016 : ℝ), bmax := M ^ 2
      rate := M ^ (-D₁)
      lv :=
        { T := fun j => gridTime g (ret j)
          U := cenU (τ / 200) C₁ Rs M
          dl := (Real.log M)⁻¹ ^ 2
          J := pr.J M
          Jt := pr.J M
          st := fun j => j
          θ := fun _ => τ }
      G0 := G0 }
  suffices hP : P.HostAdapter_Facts (lo.warm kt c H₂) pr M from
    hP.hostAdapter_ok e
  have p1 : pr.k = k ∧ pr.H₁ = H₁ ∧ pr.τ = τ ∧ pr.C₁ = C₁ ∧ pr.D₁ = D₁ ∧ pr.Rs = Rs ∧ pr.c₃ = c₃ ∧
      pr.cv = cv ∧ pr.J M = cenJ C₁ Rs M := by
    rw [hpr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨pk, pH, pτ, pC, pD, pR, pc, pv, pJ⟩ := p1
  have hKe : F.K = 𝔪 / m.im := by rw [hF]; rfl
  have hKo : F.Ko F.m.im = F.K := rfl
  have hK9 : M ^ (9 / 10 : ℝ) ≤ F.K := z3
  have hK1 : 1 ≤ F.K := (Real.one_le_rpow hM1 (by norm_num)).trans hK9
  have hK0 : 0 < F.K := by linarith
  have hγ : 1 / F.K = m.im / 𝔪 := by rw [hKe, one_div_div]
  have h𝔟 : ∀ x, F.𝔟 ^ x = dPow M x := fun x => by rw [hF]; exact hb x
  have hq100 : (F.N : ℝ) + 2 ≤ M := by rw [hMD] at n2; linarith
  obtain ⟨u1, u2⟩ := htl M hM2b P (by rw [← hB₀]; exact hkk) hq s3 y6
  obtain ⟨w5, w6⟩ := (hco M hM2c n F 1 (2 ^ 19 * (2 * D₁ + 34) * Real.log M) (by linarith) y6
    L kk np (Site L ⊕ Site np) I (Sd n) (sdLaw n) la lev Wh Wx As Aw q u1).1 hasg
  have hlogY : Real.log m.im ≤ Real.log M / 10000 := by
    have h1 : m.im ≤ M ^ ((1 : ℝ) / 10000) := by
      rw [← hostAdapter_dPow hM0]; exact r3.trans n1
    refine (Real.log_le_log hY0 h1).trans (le_of_eq ?_)
    rw [Real.log_rpow hM0]; ring
  have hstart : 59 * Real.log M ≤ gridTime g (ret 0) := by
    have h1 : gridTime gF (ret 0) = 60 * Real.log 𝔪 := by rw [g4]; exact g2.2.2.2.1
    have h2 := g5 (ret 0) le_rfl
    have h3 : Real.log M - Real.log 2 ≤ Real.log 𝔪 := by
      rw [← Real.log_div hM0.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) hm1
    linarith
  have hfacts : P.Facts (lo.warm kt c H₂) pr M := by
    refine
    { frame := ?_
      base := ?_
      size := ⟨?_, s5⟩
      price := ⟨le_rfl, ?_, ?_, ?_, ?_⟩
      powers := ⟨?_, y4, hq100, fun j hj => ⟨(y2 j hj).1, ?_⟩⟩
      consts := ?_
      joins := ⟨hkj, hkN, g3, ?_⟩
      clock := ?_
      grid := ⟨⟨Ng, ?_⟩, g12⟩
      super := ⟨s1, s2, hnp, u1⟩
      tiles := fun A A' => by rw [pC]; exact u2 A A'
      asg := ⟨_, lev, Wh, Wx, hasg⟩
      host := fun ω hω mk => ?_
      resid := hwarm.resid
      site := hwarm.site
      costs := ⟨w5, w6⟩
      small := ?_
      low := fun ω hω mk => ?_ }
    · -- the frame
      refine ⟨?_, ?_, ?_, ?_, hK1⟩
      · change F.E = u; rw [hF]
      · change F.𝔪 = trialMassOf o M; rw [hF]; exact h𝔪
      · change 0 < F.𝔪; rw [hF]; exact hm0
      · change 0 < F.m.im; rw [hY]; exact hY0
    · refine ⟨?_, hM25⟩
      change F.𝔟 = _; rw [hF]
    · change |u| ≤ 4
      have h1 := hmono (show (-(3 / 1000) : ℝ) ≤ 0 by norm_num)
      rw [hostAdapter_dPow hM0 0, zero_div, Real.rpow_zero] at h1
      have h2 : |u| ≤ 3 * dPow M (-(3 / 1000)) := hu
      linarith
    · change 0 ≤ F.𝔟 ^ (0.000016 : ℝ); rw [h𝔟]; exact (hD0 _).le
    · change 0 < F.𝔟 ^ (0.000016 : ℝ); rw [h𝔟]; exact hD0 _
    · change F.𝔟 ^ (0.000016 : ℝ) ≤ _; rw [h𝔟]; exact hmono (by norm_num)
    · change F.𝔟 ^ (0.000016 : ℝ) ≤ _; rw [h𝔟]
      exact (hmono (by norm_num)).trans hMD.le
    · change M ^ (102 : ℕ) ≤ F.K ^ (2 * lo.D₂)
      rw [hck.2.2, ← Real.rpow_natCast]
      refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hK9 (by norm_num))
      rw [← Real.rpow_mul hM0.le]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    · -- the clip level against the scale of a stage
      change M ^ (-(64 : ℝ)) ≤ (F.clp j / F.sig j) ^ 2
      obtain ⟨c1, c2, c3, c4, -⟩ := y2 j hj
      have c5 : F.sig j ^ 2 ≤ F.𝔟 ^ Stage.bjExp * F.bet j := y1.2.2.2.2.2.2.2 j hj
      have hβ : 0 < F.bet j := by
        have := mul_pos c2 hK0
        rwa [div_mul_cancel₀ _ hK0.ne'] at this
      have c6 : F.K * M ^ (-(64 : ℝ)) ≤ F.bet j := by
        have h1 := pow_le_pow_left₀ (by positivity) c4 2
        rw [div_pow, one_pow, Real.sq_sqrt c2.le, div_le_iff₀ c2] at h1
        have h2 : (M ^ 32) ^ 2 * M ^ (-(64 : ℝ)) = 1 := by
          rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hM0]; norm_num
        have h3 : 0 < M ^ (-(64 : ℝ)) := Real.rpow_pos_of_pos hM0 _
        have h4 := mul_le_mul_of_nonneg_right h1 h3.le
        have h5 : (M ^ 32) ^ 2 * (F.bet j / F.K) * M ^ (-(64 : ℝ)) = F.bet j / F.K := by
          rw [mul_right_comm, h2, one_mul]
        rw [h5, one_mul, le_div_iff₀ hK0] at h4
        linarith
      have c7 : dPow M Stage.bjExp ≤ F.K ^ (0.96 : ℝ) := by
        refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hK9 (by norm_num))
        rw [← Real.rpow_mul hM0.le, hostAdapter_dPow hM0]
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num [Stage.bjExp])
      rw [h𝔟] at c5
      have c8 : F.clp j ^ 2 = F.K ^ (-(0.04 : ℝ)) * F.bet j ^ 2 := by
        unfold Fr.clp
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
        norm_num
      have c9 : F.K ^ (0.96 : ℝ) = F.K ^ (-(0.04 : ℝ)) * F.K := by
        nth_rewrite 3 [← Real.rpow_one F.K]
        rw [← Real.rpow_add hK0]; norm_num
      rw [div_pow, le_div_iff₀ (pow_pos c1 2), c8]
      have h0 : 0 < F.K ^ (-(0.04 : ℝ)) := Real.rpow_pos_of_pos hK0 _
      have h3 : 0 < M ^ (-(64 : ℝ)) := Real.rpow_pos_of_pos hM0 _
      calc M ^ (-(64 : ℝ)) * F.sig j ^ 2 ≤ M ^ (-(64 : ℝ)) * (dPow M Stage.bjExp * F.bet j) :=
            mul_le_mul_of_nonneg_left c5 h3.le
        _ ≤ M ^ (-(64 : ℝ)) * (F.K ^ (0.96 : ℝ) * F.bet j) := by gcongr
        _ = F.K ^ (-(0.04 : ℝ)) * F.bet j * (F.K * M ^ (-(64 : ℝ))) := by rw [c9]; ring
        _ ≤ F.K ^ (-(0.04 : ℝ)) * F.bet j * F.bet j := by gcongr
        _ = _ := by ring
    · subst hlo
      exact ⟨rfl, rfl, rfl, le_rfl, le_rfl, le_rfl⟩
    · change ret 0 = F.k F.N; rw [hF]; exact g4
    · constructor
      · intro i hi
        change gridTime F.g i = gridTime g i + Real.log F.m.im
        rw [hF]; exact g5 i hi
      · change gridTime F.g (ret 0) = 60 * Real.log F.𝔪
        rw [hF, g4]; exact g2.2.2.2.1
    · change GridSizes L (1 / F.K) g Ng x pr.N0 pr.AF _
      rw [hγ]; exact g11
    · obtain ⟨a1, a2, a3, -⟩ := hwarm.host ω hω mk
      exact ⟨a1, a2, a3⟩
    · -- the budget
      change (q : ℝ) ^ 2 * M ^ (-D₁) * Real.exp (-(1 * F.K) / 16) ≤ ((L : ℝ) ^ 2) ^ (-61 : ℝ)
      have hL1 : (1 : ℝ) ≤ L := hM1.trans s6
      have hV : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
      have h1 : (q : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
        have : (q : ℝ) ≤ L := by exact_mod_cast s4.trans s2
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      have h2 : M ^ (-D₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
      have h3 : Real.exp (-(1 * F.K) / 16) ≤ ((L : ℝ) ^ 2) ^ (-62 : ℝ) := by
        rw [Real.rpow_def_of_pos hV]
        refine Real.exp_le_exp.2 ?_
        have h4 : 1 + Real.log ((L : ℝ) ^ 2) ≤ cv * F.K := by rw [hKe]; exact v2
        have h5 : cv * F.K ≤ 1 / 992 * F.K := mul_le_mul_of_nonneg_right hcv1 hK0.le
        linarith
      calc _ ≤ (L : ℝ) ^ 2 * 1 * ((L : ℝ) ^ 2) ^ (-62 : ℝ) := by gcongr
        _ = ((L : ℝ) ^ 2) ^ (1 + -62 : ℝ) := by rw [Real.rpow_add hV, Real.rpow_one, mul_one]
        _ = _ := by norm_num
    · -- the entrance
      change ω ∈ Aw ∧ _ at hω
      have hw := hwarm.host ω hω.1 mk
      have hsym := hw.1
      obtain ⟨ν, e1, e2, e3, e4, e5⟩ := hR1 M hM1a L kk hkk s1 np hnp _ _ CP _ z5
        (z6.trans (pow_le_pow_right₀ hM1 (by norm_num))) z7 z8 hNear.1 _ _
        (hostAdapter_warm (l1.trans (min_le_left _ _)) hMo1 hw)
      obtain ⟨ν2, f1, -, -, f4, -⟩ := hR2 M hM1b L kk hkk s1 np hnp _ _ CP _ z5
        (z6.trans (pow_le_pow_right₀ hM1 (by norm_num))) z7 z8 hNear.1 _ _
        (hostAdapter_warm (l1.trans (min_le_right _ _)) le_rfl hw)
      obtain ⟨ν3, -, h3, -⟩ := hwarm.trans mk
      obtain ⟨h31, -, h33⟩ := h3 ω hω.1
      have huniq := fun ν' h => positiveRoot_unique hsym.1 hsym.2 z5 ⟨hε0.le, by linarith⟩ e1 e3
        (ν' := ν') h
      rw [huniq _ f1] at f4
      rw [huniq _ h31] at h33
      have hms : ‖F.m / (F.m.im : ℂ)‖ ≤ Cν := by
        have h0 : 0 < F.m.im := by rw [hY]; exact hY0
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_le_iff₀ h0]
        exact y5
      have hs0 : 0 ≤ gridTime g (ret 0) := by linarith
      obtain ⟨a1, a2⟩ := hostAdapter_low hsym hK1 z5 e1 hNear.1 hms hε0 hε1 hε2 e2 e3 e4 f4 hG0
        (e5 G0 hG0) hs0 (by linarith) w1 w2 w3 hMo2 t3 t4
      refine ⟨ν, ε, ⟨hε0.le, by linarith⟩, e1, e3, fun R => ?_, ?_, fun x => ?_, ?_⟩
      · unfold CenHost.LowAt
        rw [pv]
        subst hlo
        exact a1
      · rw [pk, pH]; exact a2
      · rw [pv]; exact (e2 x).trans (by linarith)
      · rw [pH]
        exact hostAdapter_c11 t1 hK1 z5.le (fun x => (e1.2.2 x).le) h33
  have hlev : ∀ (r : Option (Fin J)),
      0 < r.elim (lastCount M) (fun j => listCount (τ / 200) C₁ Rs M (j.val + 1)) →
        P.HostAdapter_LevList pr M
          (r.elim (lastCount M) fun j => listCount (τ / 200) C₁ Rs M (j.val + 1))
        (r.elim (M * dPow M (-(35 / 100000))) fun j => cenU (τ / 200) C₁ Rs M (j.val + 1)) := by
    intro r hr
    refine ⟨hr, fun mk => ?_⟩
    obtain ⟨ν, h1, h2⟩ := hlist mk
    obtain ⟨Elig, h3, h4⟩ := h2 r
    refine ⟨ν, h1, Elig, h3, ?_⟩
    rw [pH]
    exact hostAdapter_lists (by linarith) t2 (by change 0 ≤ F.m.im; rw [hY]; exact hY0.le) h4
  refine
  { facts := hfacts
    lev := ⟨rfl, ?_⟩
    rate := by rw [pD]
    side := hL0
    energy := hu
    vol := ⟨?_, v3⟩
    root := ⟨np, ip, hnp4, ?_⟩
    range := ?_
    start := ⟨hstart, g7⟩
    nodes := ⟨?_, ?_, ?_⟩
    free := ?_
    lists := ⟨fun j hj1 hj2 => ?_, ?_⟩
    diag := fun R => hdiag P _ pr R pτ pC pR hfacts rfl hpot y6 hη0 hη1 }
  · unfold Pre.hostAdapter_lev
    rw [pτ, pC, pR]
  · change pVol L ≤ pr.cv * F.K
    rw [pv, hKe]; exact v2
  · change FreeRoot np u (1 / F.𝔪) F.m
    rw [hF]; exact r1
  · change CenRange (lo.Cq + 1) M F.K (pVol L) ∧ lo.cq * Real.log M ≤ F.m.im ∧
      F.m.im ≤ lo.Cq * Real.log M ∧ lo.cq * height M u ≤ F.m.im ∧ F.m.im ≤ lo.Cq * height M u
    rw [hck.1, hck.2.1, hY, hKe]
    obtain ⟨b1, b2, b3, b4, b5⟩ := v1
    have h1 : 0 ≤ 𝔪 / m.im := by positivity
    have h2 : 0 ≤ M / Real.log M := by positivity
    have h3 : 0 ≤ height M u := add_nonneg zero_le_one (le_max_right _ _)
    refine ⟨⟨b1, b2.trans (mul_le_mul_of_nonneg_right (by linarith) h1),
      b3.trans (mul_le_mul_of_nonneg_right (by linarith) h2), b4,
      b5.trans (mul_le_mul_of_nonneg_right (by linarith) h2)⟩, r2,
      r3.trans (mul_le_mul_of_nonneg_right q1 (by linarith)), r4,
      r5.trans (mul_le_mul_of_nonneg_right q1 h3)⟩
  · intro j h1 h2; exact g8 j h1 h2
  · exact g9
  · exact g10
  · change ret 0 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ k₃ ≤ ret 1 ∧
      remVar (1 / F.K) (gridTime g k₁) - remVar (1 / F.K) (gridTime g k₂) = _ ∧
      remVar (1 / F.K) (gridTime g k₂) - remVar (1 / F.K) (gridTime g k₃) = _
    rw [hγ]; exact ⟨g13, g14, g15, g16, g17, g18⟩
  · rw [pJ, ← hJ] at hj2
    rw [pτ, pC, pR]
    have h1 := hlev (some ⟨j - 1, by omega⟩)
    simp only [Option.elim_some, show j - 1 + 1 = j by omega] at h1
    exact h1 (hrow1 j hj1 (by omega)).2.1.1
  · exact hlev none hrow2.2.1.1

/-- The central evolution exists for both observations and every central energy. -/
theorem host_stmt_holds (a : ℝ) : HostStmt' a := by
  exact host_stmt a warmIn

end Anderson2D.Inner
