module

public import Anderson2D.Trans.LegReturns
public import Anderson2D.Trans.LegRounds
public import Anderson2D.Trans.OrdFailFloor
public import Anderson2D.Trans.PathSpaces
public import Anderson2D.Trans.Rows

/-!
# The starts of the legs

The state after a return, the premises of the leg recovery there, and the measurable event on which
a leg starts, §34.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm
open Anderson2D.Probe
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### The states at a return -/

section Host

variable {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost}

/-- The state at the end of leg `i`, inside the guard: the root and the resolvent of the reference
matrix there, and its scales. -/
theorem legStarts_end (ok : h.OK lo pr e M) (hK : 0 < h.K M) {ω : h.Ω} {i : ℕ}
    (hg : ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 ∈
      (h.R.leg i).guard ω ((h.R.leg i).k₀ + (h.R.ret (i + 1) - h.R.ret i))) :
    RealSym (h.Href ω i (h.R.ret (i + 1))) ∧
      IsPositiveRoot (h.Href ω i (h.R.ret (i + 1))) 0 (h.dR ω (i + 1)).β (h.dR ω (i + 1)).ν ∧
      (h.dR ω (i + 1)).G = (fieldPencil (h.Href ω i (h.R.ret (i + 1))) 0 (h.dR ω (i + 1)).β
        (h.dR ω (i + 1)).ν)⁻¹ ∧ (h.dR ω (i + 1)).m = h.K M ∧
      (h.dR ω (i + 1)).β = remVar (1 / h.K M) (tN h.R (i + 1)) ∧
      ellOf (h.dR ω (i + 1)) = Spatial.ellAt (h.K M) (tN h.R (i + 1)) := by
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hsym : RealSym ((h.R.leg i).H0 ω) := (hH i).2.1.2 ω
  have hγ0 : (0 : ℝ) < 1 / h.K M := one_div_pos.2 hK
  have hd := ord_dR ok ω i
  have hret : h.R.ret i < h.R.ret (i + 1) := ok.coh.1 (Nat.lt_succ_self _)
  have hmem := hg.1
  rw [(ok.coh.2.2.1 i).1, ok.scale.1, (ok.coh.2.2.1 i).2.1, ok.scale.2, (ok.coh.2.2.1 i).2.2.2.1,
    ok.coh.2.1 i, Nat.add_sub_cancel' hret.le] at hmem
  obtain ⟨-, -, h3, h4, -⟩ := dynGenR_state _ 0 _ _ _ hsym hγ0 hmem
  have hs : RealSym (h.Href ω i (h.R.ret (i + 1))) := by
    refine ⟨hsym.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _)), fun x z => ?_⟩
    rw [show h.Href ω i (h.R.ret (i + 1)) = respHam' _ _ from rfl, respHam', Matrix.add_apply,
      Complex.add_im, hsym.2, zero_add, diagonal_apply]
    split_ifs <;> simp
  rw [hd]
  refine ⟨hs, h3, h4, one_div_one_div _, rfl, ?_⟩
  exact (legPlateau_ellOf _ _ _ hγ0 _).trans (by rw [one_div_one_div])

/-- The state after the return `i + 1`, inside the guard, is the restored state at a positive root.
-/
theorem legStarts_next (ok : h.OK lo pr e M) (hK : 0 < h.K M) {ω : h.Ω} {i : ℕ}
    (hg : ((h.R.leg (i + 1)).st ω 0).2 ∈ (h.R.leg (i + 1)).guard ω ((h.R.leg (i + 1)).k₀ + 0)) :
    (∃ ν' : Site h.L → ℂ, IsPositiveRoot (h.Href ω i (h.R.ret (i + 1)) + h.R.Δacc i ω) 0
        (h.dR ω (i + 1)).β ν' ∧
      (h.R.leg (i + 1)).dat ω 0 = restored (h.Href ω i (h.R.ret (i + 1))) (h.R.Δacc i ω) 0
        (h.dR ω (i + 1)) ν') ∧
    (h.R.Δacc i ω = 0 → (h.R.leg (i + 1)).dat ω 0 = h.dR ω (i + 1)) := by
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hsame := ok.coh.2.2.1
  have hsym1 : RealSym ((h.R.leg (i + 1)).H0 ω) := (hH (i + 1)).2.1.2 ω
  have hγ0 : (0 : ℝ) < 1 / h.K M := one_div_pos.2 hK
  have hnext := ok.coh.2.2.2.2.1 i ω
  have hZ : ((h.R.leg (i + 1)).st ω 0).2 = ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 :=
    ok.coh.2.2.2.2.2 i ω
  have hd := ord_dR ok ω i
  have hmem := hg.1
  rw [(hsame (i + 1)).1, ok.scale.1, (hsame (i + 1)).2.1, ok.scale.2, (hsame (i + 1)).2.2.2.1,
    ok.coh.2.1 (i + 1), Nat.add_zero, hnext, hZ] at hmem
  obtain ⟨-, -, h3, h4, -⟩ := dynGenR_state _ 0 _ _ _ (hnext ▸ hsym1) hγ0 hmem
  have hresp : ∀ Z, respHam' ((h.R.leg i).H0 ω + h.R.Δacc i ω) Z =
      respHam' ((h.R.leg i).H0 ω) Z + h.R.Δacc i ω := fun Z => by unfold respHam'; abel
  have hH' : h.Href ω i (h.R.ret (i + 1)) = respHam' ((h.R.leg i).H0 ω)
    ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 := rfl
  rw [hresp, ← hH'] at h3 h4
  have hds : (h.R.leg (i + 1)).dat ω 0 = stateData' ((h.R.leg i).H0 ω + h.R.Δacc i ω) 0
      (1 / h.K M) (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2, tN h.R (i + 1)) := by
    unfold Run.dat Run.t
    rw [hnext, (hsame (i + 1)).1, ok.scale.1, (hsame (i + 1)).2.1, ok.scale.2, hZ,
      (hsame (i + 1)).2.2.2.1, ok.coh.2.1 (i + 1), Nat.add_zero]
    rfl
  rw [hd]
  refine ⟨⟨_, h3, hds.trans ?_⟩, fun h0 => by rw [hds, h0, add_zero]⟩
  unfold restored
  change (⟨_, _, _, _⟩ : RespData h.L) = _
  congr 1

end Host

/-! ### The premises of the leg recovery after a return -/

/-- The entrance of a later leg from the conclusions (10.9)–(10.12) at the return, with the low
ceilings read off the state. -/
theorem legStarts_entry (k : ℕ) (hk : 600 ≤ k) (δk δn lamOp Ak : ℝ) (hδk : 0 < δk ∧ δk ≤ 1)
    (hδn : 0 < δn ∧ δn ≤ 1) (hl : 0 < lamOp ∧ lamOp ≤ 1) (hAk : 0 < Ak) :
    ∃ Cin₀ Ap₀ : ℝ, 0 ≤ Cin₀ ∧
    ∀ (l : ℕ) [NeZero l] (cg G : Spatial.CellGrid l) (d ds : RespData l) (Dc : ℕ → ℝ)
      (C ρ ρ₀ τ T A0 Ap lamA env Cin : ℝ) (Hc Hp : ℕ → ℝ),
      TransferConcl cg d ds k C ρ ρ₀ τ T Dc Ak (1 / 10 ^ 12) →
      0 ≤ T → 1 ≤ A0 → Ap₀ ≤ Ap → 0 ≤ lamA → Cin₀ ≤ Cin →
      0 < ds.h → (∀ a, 0 < ds.mass a) →
      (∀ j ∈ ({0, 60, 120} : Finset ℕ), 4 * ds.J j ≤ Hc j + Hp j) →
      δk ^ (4 * k) * (4 * (Dc k + 1) ^ 4) ≤ 1 / 10 ^ 12 →
      (∀ a, ‖ds.ν a‖ + 1 / ds.y a ≤ env) →
      LegEntry (legSched k δk δn 2 T A0 Ap lamA lamOp) ds T G 6 Hc Hp env Cin k := by
  obtain ⟨Cin₀, Ap₀, h0, H⟩ := restart_entry 6 (by norm_num) k hk δk δn lamOp Ak hδk hδn hl hAk
  refine ⟨Cin₀, Ap₀, h0, ?_⟩
  intro l _ cg G d ds Dc C ρ ρ₀ τ T A0 Ap lamA env Cin Hc Hp hTC hT hA0 hAp hlA hCin hh hc hJ hδ
    henv
  obtain ⟨⟨-, a2⟩, -, a4⟩ := H l cg G d ds Dc C ρ ρ₀ τ T 2 A0 Ap lamA env Cin (fun _ => 1)
    (fun j => 16 * (Dc (j / 2) + 1) ^ 4) hTC hT le_rfl hA0 hAp hlA hCin hh hc
    (fun j _ => ⟨one_pos, by positivity, by linarith⟩) hδ henv
  have hce : ∀ j ∈ ({0, 60, 120} : Finset ℕ), ds.J j ≤ ceilH (Hc j) (Hp j) T T / 4 := fun j hj => by
    have := hJ j hj
    simp only [ceilH, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  exact ⟨⟨fun j hj => by linarith [hce j hj, detect_J_nonneg ds hc j], a2⟩, hce, a4⟩

/-! ### The event of a start -/

section Start

variable {l : ℕ} [NeZero l]

/-- The state at the start of a leg: inside the guard, with the entry logarithm `i'`, the envelope
`e^{i_e}` and the premises of the leg recovery on every grid of rectangles. -/
def legStarts_start {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (sc : Schedule) (Hc Hp : ℕ → ℝ) (env Cin i i' ie : ℝ) (k : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | (r.st ω 0).2 ∈ r.guard ω (r.k₀ + 0) ∧ LogCapLe (r.dat ω 0) i' ∧
    (∀ x, max ‖(r.dat ω 0).ν x‖ (1 / (r.dat ω 0).y x) ≤ Real.exp ie) ∧
    ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) i) →
      (∀ I, IsRect (cellSet G I)) → LegEntry sc (r.dat ω 0) i G 6 Hc Hp env Cin k}

/-- A weighted cell bound `4/3 → 4` at a measurable family of states is a measurable event. -/
private theorem legStarts_cell_meas {Ω : Type*} [MeasurableSpace Ω] (m₀ β₀ : ℝ)
    {G : Ω → Matrix (Site l) (Site l) ℂ} {ν : Ω → Site l → ℂ} (hν : Measurable ν)
    {T : Ω → Matrix (Site l) (Site l) ℂ} (hT : Measurable T) (w : Site l → ℝ) (C : ℝ)
    (U : Finset (Site l)) : MeasurableSet {ω | ∀ x : Site l → ℂ,
      wNorm 4 (uniform_dat m₀ β₀ G ν ω).mass (fun y => (w y : ℂ) * (T ω *ᵥ restrictTo U x) y) ≤
        C * wNorm (4 / 3) (uniform_dat m₀ β₀ G ν ω).mass (restrictTo U x)} := by
  have hc := uniform_mass_meas m₀ β₀ (G := G) hν
  have hr := uniform_restrict_cont U
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ G ν ω).mass a :=
    fun a => (measurable_pi_apply a).comp hc
  refine uniform_meas_forall _ _ (fun x => ?_) (fun x => ?_) (fun ω => ?_) (fun ω => ?_) <;>
    unfold wNorm
  · fun_prop
  · fun_prop
  · fun_prop (disch := positivity)
  · fun_prop (disch := positivity)

/-- The incoming cell bounds at a measurable family of states are a measurable event. -/
private theorem legStarts_init_meas {Ω : Type*} [MeasurableSpace Ω] (m₀ β₀ : ℝ)
    {G : Ω → Matrix (Site l) (Site l) ℂ} {ν : Ω → Site l → ℂ} (hG : Measurable G)
    (hν : Measurable ν) (sc : Schedule) (i Cin : ℝ) (cg : Spatial.CellGrid l) :
    MeasurableSet {ω | InitCells sc (uniform_dat m₀ β₀ G ν ω) i cg Cin} := by
  have hC := uniform_C_meas m₀ β₀ hG hν
  have hrho : ∀ ω U y, rhoSet (uniform_dat m₀ β₀ G ν ω) U y =
      rhoSet (⟨m₀, β₀, 0, 0⟩ : RespData l) U y := fun ω U y => rfl
  have key : ∀ T : Ω → Matrix (Site l) (Site l) ℂ, Measurable T →
      MeasurableSet {ω | ∀ (I : Fin cg.k₁ × Fin cg.k₂) (x : Site l → ℂ),
        wNorm 4 (uniform_dat m₀ β₀ G ν ω).mass (T ω *ᵥ restrictTo (cellSet cg I) x) ≤
          Cin * wNorm (4 / 3) (uniform_dat m₀ β₀ G ν ω).mass (restrictTo (cellSet cg I) x) ∧
        ∀ m ∈ sc.orders, wNorm 4 (uniform_dat m₀ β₀ G ν ω).mass
          (fun y => ((sc.dw m i * rhoSet (uniform_dat m₀ β₀ G ν ω) (cellSet cg I) y) ^ m : ℝ) *
            (T ω *ᵥ restrictTo (cellSet cg I) x) y) ≤
          Cin * wNorm (4 / 3) (uniform_dat m₀ β₀ G ν ω).mass (restrictTo (cellSet cg I) x)} := by
    intro T hT
    simp only [hrho, forall_and, Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.iInter fun I => ?_).inter (MeasurableSet.iInter fun I => ?_)
    · have h1 := legStarts_cell_meas (G := G) m₀ β₀ hν hT (fun _ => 1) Cin (cellSet cg I)
      simp only [Complex.ofReal_one, one_mul, Set.ofPred_forall] at h1
      exact h1
    · have h1 := MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ : m ∈ sc.orders =>
        legStarts_cell_meas (G := G) m₀ β₀ hν hT (fun y => (sc.dw m i *
          rhoSet (⟨m₀, β₀, 0, 0⟩ : RespData l) (cellSet cg I) y) ^ m) Cin (cellSet cg I)
      refine h1.congr ?_
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun H x m hm => H m hm x, fun H m hm x => H x m hm⟩
  refine ((key _ hC).inter (key _ (uniform_conjT_meas hC))).congr ?_
  ext ω
  simp only [InitCells, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

/-- The event of a start is an event of the past at the first node of the leg. -/
theorem legStarts_start_meas {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ) (hR : RunHyps r gp aH Ng N0 AF D)
    (sc : Schedule) (Hc Hp : ℕ → ℝ) (env Cin i i' ie : ℝ) (k : ℕ) (hi : r.t 0 = i) :
    MeasurableSet[gridPast r.k₀] (legStarts_start r sc Hc Hp env Cin i i' ie k) := by
  classical
  have hG := legCompare_datG_meas r gp aH Ng N0 AF D hR 0
  have hν := uniform_datν_meas r gp aH Ng N0 AF D hR 0
  have hal := unifLegGood_aliveGuard_meas r gp aH Ng N0 AF D hR 0
  have hnode := fun G => (legPlateau_nodeMeas r sc G 6 i {0, 60, 120} Hc Hp env hR.2.2.2.2.1.1
    hR.2.1 hR.2.2.1 0).compl
  have := legCompare_cellGrid_countable (l := l)
  obtain ⟨dG, hdG⟩ : ∃ dG, dG = fun ω => (r.dat ω 0).G := ⟨_, rfl⟩
  obtain ⟨dν, hdν⟩ : ∃ dν, dν = fun ω => (r.dat ω 0).ν := ⟨_, rfl⟩
  have hd : ∀ ω, r.dat ω 0 = uniform_dat (1 / r.γ) (remVar r.γ (r.t 0)) dG dν ω := fun ω => by
    rw [hdG, hdν]; rfl
  rw [← hdG, Nat.add_zero] at hG
  rw [← hdν, Nat.add_zero] at hν
  simp only [hi, Nat.add_zero] at hnode hal
  unfold legStarts_start
  simp only [Nat.add_zero]
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast r.k₀
  have hJ := fun j => uniform_J_meas (1 / r.γ) (remVar r.γ (r.t 0)) hG hν j
  have h1 := uniform_logCap_meas (1 / r.γ) (remVar r.γ (r.t 0)) hG hν i'
  have h2 : MeasurableSet {ω | ∀ j ∈ ({0, 60, 120} : Finset ℕ),
      (r.dat ω 0).J j ≤ ceilH (Hc j) (Hp j) i i / 4} := by
    simp only [Set.ofPred_forall, hd]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (hJ j) measurable_const
  have h3 : MeasurableSet {ω | ∀ mm ∈ ({k, 4 * k} : Finset ℕ),
      sc.dw mm i ^ (4 * mm) * (r.dat ω 0).J (2 * mm) ≤ 1 / 10 ^ 12} := by
    simp only [Set.ofPred_forall, hd]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le ((hJ _).const_mul _) measurable_const
  have h4 : MeasurableSet {ω | ∀ x, max ‖(r.dat ω 0).ν x‖ (1 / (r.dat ω 0).y x) ≤
      Real.exp ie} := by
    simp only [Set.ofPred_forall, hd]
    refine MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
    change Measurable fun ω => max ‖dν ω x‖ (1 / (dν ω x).im)
    fun_prop
  have h5 := fun G => legStarts_init_meas (1 / r.γ) (remVar r.γ (r.t 0)) hG hν sc i Cin G
  simp only [← hd] at h1 h5
  refine ((hal.inter h1).inter (h4.inter (MeasurableSet.iInter fun G => MeasurableSet.iInter fun
    _ : G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) i) => MeasurableSet.iInter fun
    _ : ∀ I, IsRect (cellSet G I) => (hnode G).inter (h2.inter (h3.inter (h5 G)))))).congr ?_
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not,
    LegEntry]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a.2, b, c, fun G g1 g2 => ⟨(d G g1 g2).1.2, (d G g1 g2).2⟩⟩,
    fun ⟨a, b, c, d⟩ => ⟨⟨⟨rfl, a⟩, b⟩, c, fun G g1 g2 => ⟨⟨a, (d G g1 g2).1⟩, (d G g1 g2).2⟩⟩⟩

end Start

/-! ### The start of the run -/

/-- The premises of the recovery on the leg from the warm entrance, for a run alone: the entrance of
the legs of §18.2 [re:uniform] without components. -/
theorem legStarts_zero (q : ℝ) (hq : 0 < q ∧ q < 1)
    (aH κm κp ρ₀ cK D qin εi Kf Cm b B : ℝ) (K : ℕ → ℝ) (hD : 80 ≤ D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) (hqin : 0 ≤ qin ∧ qin < q)
    (hb : 0 < b ∧ b ≤ B) :
    ∃ Cinit X : ℝ, 2 ≤ Cinit ∧ ∀ k : ℕ, 600 ≤ k → ∃ C1 : ℝ, ∀ Ck : ℝ, 0 ≤ Ck →
    ∃ X' δk0 : ℝ, 0 < δk0 ∧ ∀ (Hc Hp : ℕ → ℝ) (H120p δk δn lamOp : ℝ),
      (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) → (∀ j ∈ ({0, 60} : Finset ℕ), X ≤ Hp j) →
      X' ≤ H120p → 0 < δk → δk ≤ δk0 → 0 < δn → δn ≤ 1 → 0 < lamOp → lamOp ≤ 1 →
    ∃ Cin₀ Ap₀ : ℝ, ∀ Cin A0 Ap lamA : ℝ, Cin₀ ≤ Cin → 1 ≤ A0 → Ap₀ ≤ Ap → 0 ≤ lamA →
    ∃ cp : ℝ, 0 < cp ∧ ∀ gp : GuardPar, gp.q = q → ∀ (AF N0 : ℝ) (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng tw : ℝ)
      (ret : ℕ → ℕ) (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs)),
      StrictMono ret → r.k₀ = ret 0 → RunHyps r gp aH Ng N0 AF D →
      (∀ ω, HopRange (r.H0 ω) ((1 / r.γ) ^ cK)) → gridTime r.g (ret 0) = tw →
      C1 * (1 + tw) ≤ gridTime r.g (ret 1) → Real.log (1 / r.γ) ≤ tw →
      gridTime r.g (ret 1) ≤ pVol l / 100 → 1 / r.γ ≤ l → pVol l * r.γ ≤ cp →
      (∀ ω ∈ A, EntranceLow (r.dat ω 0) tw qin εi Kf Cm 1 m ρ₀ (1 / 8) b B κm κp G0 {0, 60} K ∧
        EntranceHigh (r.dat ω 0) k Ck G0 ∧ ∀ a, ‖(r.dat ω 0).ν a - m‖ ≤ 1 / 8) →
      ∀ ω ∈ A, ∀ env : ℝ, Kf * Real.exp (εi * tw) ≤ env →
        LegStart (r.dat ω 0) r.γ tw k δk δn Cinit A0 Ap lamA lamOp 6 Hc Hp H120p Cin env
          ((2 + max εi 0) * tw + Real.log (2 * max Kf 1))
          (max εi 0 * tw + Real.log (max Kf 1)) := by
  obtain ⟨Cinit, hC2, -, Cj, hCj, H⟩ := uniform_legEntries' q hq aH κm κp ρ₀ cK D qin εi Kf Cm 1 b B
    {0, 60} K hD hκ hρ hqin hb (by simp) le_rfl 6 (by norm_num)
  obtain ⟨Dc, hDc⟩ : ∃ Dc : ℕ → ℝ, Dc = fun j => 16 * (Cj j * (1 + 1) ^ (2 * j + 6) + 1) ^ 4 :=
    ⟨_, rfl⟩
  refine ⟨Cinit, max (4 * max (K 0) 0) (4 * max (K 60) 0) + max (Dc 0) (Dc 30), hC2,
    fun k hk => ?_⟩
  have hDc0 : ∀ j, 0 ≤ Dc j := fun j => by rw [hDc]; positivity
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  obtain ⟨C1, -, H⟩ := H k 1 (fun _ => 1) hk one_pos monotone_const (fun _ => le_rfl) τ hτ0 hτ.le
    (τ / 10 ^ 5) (by positivity) le_rfl
  refine ⟨C1, fun Ck hCk => ?_⟩
  obtain ⟨Ak, C, -, -, H⟩ := H Ck hCk 1 one_pos
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 1 + Ck + 4 * (Cj k * (1 + 1) ^ (2 * k + 6) + 1) ^ 4 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by
    rw [hY]
    have : 0 ≤ 4 * (Cj k * (1 + 1) ^ (2 * k + 6) + 1) ^ 4 := by positivity
    linarith
  refine ⟨4 * (max (K 0) 0 + Ck) + Dc 60, 1 / (10 ^ 12 * Y), by positivity, ?_⟩
  intro Hc Hp H120p δk δn lamOp hHc hHp hH120 hδk hδk1 hδn hδn1 hl hl1
  have hδY : δk * Y ≤ 1 / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right hδk1 (by linarith : 0 ≤ Y)
    rwa [show 1 / (10 ^ 12 * Y) * Y = 1 / 10 ^ 12 by field_simp] at this
  have hδ1 : δk ≤ 1 := by nlinarith
  have hδp : ∀ Z, 0 ≤ Z → Z ≤ Y → δk ^ (4 * k) * Z ≤ 1 / 10 ^ 12 := fun Z hZ hZY =>
    (mul_le_mul (pow_le_of_le_one hδk.le hδ1 (by omega)) hZY hZ hδk.le).trans hδY
  have hp0 := hHp 0 (by simp)
  have hp60 := hHp 60 (by simp)
  have b1 := le_max_left (4 * max (K 0) 0) (4 * max (K 60) 0)
  have b2 := le_max_right (4 * max (K 0) 0) (4 * max (K 60) 0)
  have b3 := le_max_left (Dc 0) (Dc 30)
  have b4 := le_max_right (Dc 0) (Dc 30)
  have b5 := le_max_right (K 0) 0
  have b6 := le_max_right (K 60) 0
  obtain ⟨Cin₀, Ap₀, H⟩ := H Hc Hp H120p δk δn lamOp hHc
    (fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> linarith [hDc0 0])
    (by linarith [hDc0 60])
    (fun j hj => by
      have h1 := hHc j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      change (16 : ℝ) * (Cj (j / 2) * (1 + 1) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤ _
      have h2 : (16 : ℝ) * (Cj (j / 2) * (1 + 1) ^ (2 * (j / 2) + 6) + 1) ^ 4 = Dc (j / 2) := by
        rw [hDc]
      rw [h2]
      rcases hj with rfl | rfl | rfl
      · rw [Function.update_of_ne (by norm_num)]
        change Dc 0 ≤ _
        linarith
      · rw [Function.update_of_ne (by norm_num)]
        change Dc 30 ≤ _
        linarith
      · rw [Function.update_self]
        change Dc 60 ≤ _
        linarith)
    hδk hδ1 hδn hδn1 hl hl1 (hδp _ hCk (by
      rw [hY]
      have : 0 ≤ 4 * (Cj k * (1 + 1) ^ (2 * k + 6) + 1) ^ 4 := by positivity
      linarith))
    (hδp _ (by positivity) (by rw [hY]; linarith))
  refine ⟨Cin₀, Ap₀, fun Cin A0 Ap lamA hCin hA0 hAp hlA => ?_⟩
  obtain ⟨cp, a0, hcp, ha0, H⟩ := H Cin A0 Ap lamA hCin hA0 hAp hlA
  refine ⟨min cp a0, lt_min hcp ha0, ?_⟩
  intro gp hgp AF N0 l _ n Ωs _ r Ng tw ret G0 m A hret hk0 hR hHop ht0 hC1 hlog hT1 hγl hv hent
  obtain ⟨hγ, hγ1, -⟩ := id hR.2.2.2.2.1
  obtain ⟨lg, hlg⟩ : ∃ lg : ℕ → Run l n Ωs, lg = fun i => Nat.rec r (fun i q =>
      { r with k₀ := ret (i + 1), z₀ := fun ω => (q.st ω (ret (i + 1) - ret i)).2 }) i := ⟨_, rfl⟩
  have hlg0 : lg 0 = r := by subst hlg; rfl
  have hlgs : ∀ i, lg (i + 1) =
      { r with k₀ := ret (i + 1), z₀ := fun ω => ((lg i).st ω (ret (i + 1) - ret i)).2 } :=
    fun i => by subst hlg; rfl
  have hk : ∀ i, (lg i).k₀ = ret i := fun i => by
    cases i with
    | zero => exact (congrArg Run.k₀ hlg0).trans hk0
    | succ i => rw [hlgs]
  have hsame : ∀ i, (lg i).E = r.E ∧ (lg i).γ = r.γ ∧ (lg i).gp = r.gp ∧ (lg i).g = r.g ∧
      (lg i).x = r.x ∧ (lg i).H0 = r.H0 := fun i => by
    cases i with
    | zero => rw [hlg0]; simp
    | succ i => rw [hlgs]; simp
  have hle : ∀ i, r.k₀ ≤ ret i := fun i => by rw [hk0]; exact hret.monotone (Nat.zero_le i)
  have hRi : ∀ i, RunHyps (lg i) gp aH Ng N0 AF D := fun i => by
    induction i with
    | zero => rw [hlg0]; exact hR
    | succ i ih =>
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := id hR
      have h1 := (legPlateau_st (lg i) (fun k => stopRun_guard_measurable (lg i).E (lg i).γ
        ih.2.2.2.2.1.1 _ _ _ _ _ _ 40 (lg i).g k) ih.2.1 ih.2.2.1 (ret (i + 1) - ret i)).1
      rw [hk i, Nat.add_sub_cancel' (hret (Nat.lt_succ_self i)).le] at h1
      rw [hlgs]
      exact ⟨a1, ⟨a2.1.mono (gridPast_mono (hle _)) le_rfl, a2.2⟩, h1, a4, a5, a6, a7⟩
  obtain ⟨R, hRd⟩ : ∃ R : LegRun l n Ωs, R = ⟨1, ret, lg, fun _ => 0, fun _ _ _ => 0,
    fun _ _ _ => ∅, fun _ _ _ => False⟩ := ⟨_, rfl⟩
  have e1 : R.leg = lg := by rw [hRd]
  have e2 : R.ret = ret := by rw [hRd]
  have e3 : R.nc = fun _ => 0 := by rw [hRd]
  have hOK : R.OK := by
    rw [hRd]
    refine ⟨hret, hk, fun i => ?_, fun i c => ⟨measurable_const, by simp⟩, fun i ω => ?_,
      fun i ω => ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hsame i
      obtain ⟨g1, g2, g3, g4, g5, -⟩ := hsame 0
      exact ⟨h1.trans g1.symm, h2.trans g2.symm, h3.trans g3.symm, h4.trans g4.symm,
        h5.trans g5.symm⟩
    · change (lg (i + 1)).H0 ω = (lg i).H0 ω + _
      rw [(hsame _).2.2.2.2.2, (hsame i).2.2.2.2.2]
      simp [LegRun.Δacc]
    · change (lg (i + 1)).z₀ ω = _
      rw [hlgs]
  have hTg : ∀ i, 1 ≤ Spatial.ellAt (1 / r.γ) (gridTime r.g (ret i)) := fun i =>
    i9_ell_one hγ hγ1 (chain_time_nonneg r.g _)
  choose cg hcg using fun i => highImprove_grid l _ (hTg i)
  have hp1 : 1 ≤ pVol l := by
    unfold pVol
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    linarith [Real.log_nonneg (one_le_pow₀ (n := 2) hl1)]
  have hdat : ∀ ω, R.datAt ω 0 (R.ret 0) = r.dat ω 0 := fun ω => by
    simp [LegRun.datAt, e1, hlg0]
  have hH := (H cp a0 hcp le_rfl ha0 le_rfl gp hgp C1 1 le_rfl le_rfl AF N0 l n Ωs R Ng tw
    (fun i => gridTime r.g (ret i)) (fun _ => 0) cg G0 m A hOK (fun i => by rw [e1]; exact hRi i)
    (fun i ω => by rw [e1, (hsame i).2.2.2.2.2, hlg0]; exact hHop ω)
    (fun i => by rw [e1, hlg0, e2]) ht0 hC1
    (fun i h1 h2 => by rw [hRd] at h2; change i < 1 at h2; omega)
    (by rw [e1, hlg0]; exact hlog) (by rw [hRd]; exact hT1) (by rw [e1, hlg0]; exact hγl)
    (by rw [e1, hlg0]; exact hv.trans (min_le_left _ _))
    (fun i => by
      rw [e1, hlg0, Nat.cast_zero, zero_add, one_mul]
      exact (le_mul_of_one_le_left hγ.le hp1).trans (hv.trans (min_le_right _ _)))
    (fun i c ω h1 => absurd (e3 ▸ h1) (Nat.not_lt_zero _))
    (fun i c c' ω h1 => absurd (e3 ▸ h1) (Nat.not_lt_zero _))
    (fun i c ω h1 => absurd (e3 ▸ h1) (Nat.not_lt_zero _))
    (fun i => by
      rw [e1, hlg0]
      exact i9_comp_mono _ (by linarith [hTg i]) (by linarith) (by linarith) (hcg i).1)
    (fun ω hω => by rw [hdat]; exact hent ω hω)).1
  intro ω hω env henv
  have := hH ω hω env henv
  rw [e1, hlg0] at this
  exact this

/-! ### The start after a return -/

/-- The start of the leg after a return at which the premises (10.9)–(10.12) hold: the premises of
the leg recovery, the locality (32.4) [growth:jump] and the comparison (6.2) of the traces. -/
theorem legStarts_pack (hE : TransferRootStmt) (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) (ρ₁ q Cpol : ℝ) (hρ : 0 < ρ₁) (hq : 0 ≤ q) (hq1 : q ≤ 1 / 8)
    (hCp : 0 < Cpol) : ∃ Xl : ℝ → ℝ, ∀ k : ℕ, 600 ≤ k → ∀ S : ℕ → ℝ, Monotone S →
      (∀ j, 1 ≤ S j) → ∀ Hn An : ℝ, 0 < Hn → 0 < An →
    ∃ C₀ C s m₀ X δk0 : ℝ, 1 ≤ C₀ ∧ 0 < C ∧ 0 < s ∧ 0 < δk0 ∧ ∀ δk δn lamOp : ℝ,
      0 < δk → δk ≤ δk0 → 0 < δn → δn ≤ 1 → 0 < lamOp → lamOp ≤ 1 → ∃ Cin₀ Ap₀ : ℝ,
    ∀ b τ α : ℝ, 0 < b → b ≤ 1 / 200 → 0 < τ →
      τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
    ∀ (lo : TrnLow) (pr : CenPar) (e M : ℝ) (h : TrnHost), h.OK lo pr e M →
    ∀ (ω : h.Ω) (i : ℕ) (cg : Spatial.CellGrid h.L)
      (Δc : _ → Matrix (Site h.L) (Site h.L) ℂ) (Sc : _ → Finset (Site h.L))
      (T κ i' env A0 Ap lamA Cin : ℝ) (Hc Hp : ℕ → ℝ), T = tN h.R (i + 1) →
      ((h.R.leg (i + 1)).st ω 0).2 ∈ (h.R.leg (i + 1)).guard ω ((h.R.leg (i + 1)).k₀ + 0) →
      m₀ ≤ h.K M → 1 ≤ h.K M → C₀ * Real.log (Real.exp 1 * h.K M) ≤ α * T →
      T ≤ pVol h.L / 100 → pVol h.L ≤ h.K M →
      TransferHyp (h.Href ω i (h.R.ret (i + 1))) 0 (h.dR ω (i + 1)) cg
        (h.R.Δacc i ω) Δc Sc κm κp clo chi k S q Hn An b τ α T ((h.dR ω (i + 1)).m ^ Cpol) κ →
      (∀ t : ZMod h.L, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod h.L, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ h.R.Δacc i ω = 0)) → κ / h.K M ≤ s →
      (∀ j ∈ ({0, 60} : Finset ℕ), Xl (S 30) ≤ Hc j + Hp j) →
      X ≤ Hc 120 + Hp 120 → 22 * τ * T ≤ i' → Real.exp (7 * τ * T) ≤ env →
      1 ≤ A0 → Ap₀ ≤ Ap → 0 ≤ lamA → Cin₀ ≤ Cin →
      ω ∈ legStarts_start (h.R.leg (i + 1)) (legSched k δk δn 2 T A0 Ap lamA lamOp) Hc Hp env Cin T
          i' (7 * τ * T) k ∧
        JumpLocal (h.dR ω (i + 1)) ((h.R.leg (i + 1)).dat ω 0) (h.R.Δacc i ω) T ∧
        legCompare_jump cg ρ₁ (C * (κ / h.K M)) (h.dR ω (i + 1))
          ((h.R.leg (i + 1)).dat ω 0) := by
  obtain ⟨Cj, hCj, H⟩ := legJump_all hE κm κp clo chi hκ hc
  refine ⟨fun t => 16 * (Cj 0 * (1 + t) ^ 6 + 1) ^ 4 + 16 * (Cj 30 * (1 + t) ^ 66 + 1) ^ 4,
    fun k hk S hS hS1 Hn An hHn hAn => ?_⟩
  obtain ⟨C₀, hC₀, H⟩ := H k S (by omega) hS hS1 ρ₁ q Hn Cpol hρ hq hq1 hHn hCp
  obtain ⟨Ak, C, s, m₀, hAk, hC, hs, H⟩ := H An hAn
  obtain ⟨Dc, hDc⟩ : ∃ Dc : ℕ → ℝ, Dc = fun j => Cj j * (1 + S j) ^ (2 * j + 6) := ⟨_, rfl⟩
  rw [← hDc] at H
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 1 + 4 * (Dc k + 1) ^ 4 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by
    rw [hY]
    have : 0 ≤ 4 * (Dc k + 1) ^ 4 := by positivity
    linarith
  refine ⟨C₀, C, s, m₀, 16 * (Dc 60 + 1) ^ 4, 1 / (10 ^ 12 * Y), hC₀, hC, hs, by positivity, ?_⟩
  intro δk δn lamOp hδk hδk1 hδn hδn1 hl hl1
  have hδY : δk * Y ≤ 1 / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right hδk1 (by linarith : 0 ≤ Y)
    rwa [show 1 / (10 ^ 12 * Y) * Y = 1 / 10 ^ 12 by field_simp] at this
  have hδ1 : δk ≤ 1 := by nlinarith
  have hδrow : δk ^ (4 * k) * (4 * (Dc k + 1) ^ 4) ≤ 1 / 10 ^ 12 :=
    (mul_le_mul (pow_le_of_le_one hδk.le hδ1 (by omega)) (by rw [hY]; linarith) (by positivity)
      hδk.le).trans hδY
  obtain ⟨Cin₀, Ap₀, -, E⟩ := legStarts_entry k hk δk δn lamOp Ak ⟨hδk, hδ1⟩ ⟨hδn, hδn1⟩
    ⟨hl, hl1⟩ hAk
  refine ⟨Cin₀, Ap₀, ?_⟩
  intro b τ α hb hb1 hτ hτb hα hατ lo pr e M h ok ω i cg Δc Sc T κ i' env A0 Ap lamA Cin Hc Hp hT hg
    hm₀ hK1 hlog hTv hv hTH hcx hcy hκ0 hκs hJ hX hi' henv hA0 hAp hlA hCin
  have hK : 0 < h.K M := by linarith
  have hm : (h.dR ω (i + 1)).m = h.K M := by rw [ord_dR ok]; exact one_div_one_div _
  obtain ⟨⟨ν', hν', hds⟩, -⟩ := legStarts_next ok hK hg
  obtain ⟨c1, c2, c3, c4⟩ := H b τ α hb hb1 hτ hτb hα hατ h.L _ _ 0 _ _ Δc Sc T κ
    (by rwa [hm]) (by rwa [hm]) (by rwa [hm]) hTv (by rwa [hm]) hTH hcx hcy hκ0 (by rwa [hm]) ν' hν'
  rw [← hds] at c1 c2 c3 c4
  rw [hm] at c4
  obtain ⟨Ng, hR⟩ := ok.hyps
  obtain ⟨hy, hcp, hh, -⟩ := unifLegGood_guard_pos (h.R.leg (i + 1)) (hR (i + 1)).2.1
    (hR (i + 1)).2.2.2.2.1.1 ω 0 hg
  have hT0 : 0 ≤ T := by rw [hT]; exact chain_time_nonneg _ _
  have hfield := c1.2.2.2.2.2.1
  refine ⟨⟨hg, fun x x' z => (c2 x x' z).trans (Real.exp_le_exp.2 hi'), fun x => ?_,
    fun G _ _ => ?_⟩, c3, c4⟩
  · have h1 := hfield x
    have h2 := norm_nonneg (((h.R.leg (i + 1)).dat ω 0).ν x)
    have h3 : 0 ≤ 1 / ((h.R.leg (i + 1)).dat ω 0).y x := (one_div_pos.2 (hy x)).le
    exact max_le (by linarith) (by linarith)
  · refine E h.L _ G _ _ Dc C _ ρ₁ τ T A0 Ap lamA env Cin Hc Hp c1 hT0 hA0 hAp hlA hCin hh hcp
      (fun j hj => ?_) hδrow fun a => (hfield a).trans henv
    have h60 := fun j hj => c1.2.2.2.2.2.2.2.2.1 j hj
    have h00 := h60 0 (by omega)
    have h30 := h60 30 (by omega)
    have h60 := h60 60 (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · have h1 : 4 * (Dc 0 + 1) ^ 4 ≤ 4 * (Cj 0 * (1 + S 30) ^ 6 + 1) ^ 4 := by
        have h2 := hS (show 0 ≤ 30 by norm_num)
        have h3 := hS1 0
        have h4 := (hCj 0).le
        rw [hDc]
        dsimp only
        gcongr
      have h2 : 0 ≤ 16 * (Cj 30 * (1 + S 30) ^ 66 + 1) ^ 4 := by positivity
      have h4 := h00.trans h1
      have h5 := hJ 0 (by simp)
      beta_reduce at h5
      generalize (Cj 30 * (1 + S 30) ^ 66 + 1) ^ 4 = z at h2 h5
      generalize (Cj 0 * (1 + S 30) ^ 6 + 1) ^ 4 = w at h4 h5
      linarith
    · have h2 : 0 ≤ 16 * (Cj 0 * (1 + S 30) ^ 6 + 1) ^ 4 := by positivity
      have h3 : ((h.R.leg (i + 1)).dat ω 0).J 60 ≤ 4 * (Cj 30 * (1 + S 30) ^ 66 + 1) ^ 4 := by
        rw [hDc] at h30
        exact h30
      have h4 := hJ 60 (by simp)
      beta_reduce at h4
      generalize (Cj 30 * (1 + S 30) ^ 66 + 1) ^ 4 = z at h3 h4
      generalize (Cj 0 * (1 + S 30) ^ 6 + 1) ^ 4 = w at h2 h4
      linarith
    · linarith

/-- `J_j ≤ J_0 + J_n` for `j ≤ n` at positive masses. -/
private theorem legStarts_J_le {l : ℕ} [NeZero l] (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    {j n : ℕ} (hjn : j ≤ n) : d.J j ≤ d.J 0 + d.J n := by
  refine ciSup_le fun a => ?_
  refine le_trans ?_ (add_le_add (rootCorrect_J_le d 0 a) (rootCorrect_J_le d n a))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hρ := detect_rho_nonneg d a b
  have hp : d.rho a b ^ (2 * j) ≤ d.rho a b ^ (2 * 0) + d.rho a b ^ (2 * n) := by
    rw [Nat.mul_zero, pow_zero]
    rcases le_total (d.rho a b) 1 with h | h
    · linarith [pow_le_one₀ hρ h (n := 2 * j), pow_nonneg hρ (2 * n)]
    · linarith [pow_le_pow_right₀ h (by omega : 2 * j ≤ 2 * n)]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (hc b).le) (sq_nonneg (d.D a b))
  linarith

/-- (9.3) holds at a lower order and with a larger constant. -/
private theorem legStarts_cell_mono {l : ℕ} [NeZero l] (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    {k n : ℕ} (hkn : k ≤ n) {A A' : ℝ} (hA : A ≤ A') {G : Spatial.CellGrid l}
    (h : CellWeighted d n A G) : CellWeighted d k A' G := by
  intro S hS I x
  refine le_trans (transferSquares_w4_mono _ hc _ _ fun a => ?_) ((h S hS I x).trans
    (mul_le_mul_of_nonneg_right hA (detect_wNorm_nonneg _ _ hc _)))
  have hr : 0 ≤ rhoSet d (cellSet G I) a := detect_rhoSet_nonneg d _ a
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hkn) (norm_nonneg _)

/-- The start of the leg after a return without a passing component, from the high bounds of order
`4k` at the return. -/
theorem legStarts_same (κm κp Ck : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hCk : 0 ≤ Ck) (k : ℕ)
    (hk : 600 ≤ k) : ∃ δk0 : ℝ, 0 < δk0 ∧ ∀ δk δn lamOp : ℝ,
      0 < δk → δk ≤ δk0 → 0 < δn → δn ≤ 1 → 0 < lamOp → ∃ Cin₀ Ap₀ : ℝ,
    ∀ (lo : TrnLow) (pr : CenPar) (e M : ℝ) (h : TrnHost), h.OK lo pr e M →
    ∀ (ω : h.Ω) (i : ℕ) (cg : Spatial.CellGrid h.L) (T t i' ie env A0 Ap lamA Cin ρ₁ c : ℝ)
      (Hc Hp : ℕ → ℝ), T = tN h.R (i + 1) →
      ((h.R.leg (i + 1)).st ω 0).2 ∈ (h.R.leg (i + 1)).guard ω ((h.R.leg (i + 1)).k₀ + 0) →
      0 < h.K M → h.R.Δacc i ω = 0 → cg.Comparable κm κp (ellOf (h.dR ω (i + 1))) →
      (h.dR ω (i + 1)).J 0 + (h.dR ω (i + 1)).J (2 * (4 * k)) ≤ Ck →
      CellWeighted (h.dR ω (i + 1)) (4 * k) Ck cg → LogCapLe (h.dR ω (i + 1)) t →
      (∀ j ∈ ({0, 60, 120} : Finset ℕ),
        4 * ((h.R.leg (i + 1)).dat ω 0).J j ≤ Hc j + Hp j) →
      t ≤ i' → t ≤ ie → Real.exp t ≤ env → Real.exp (-T) * Ck ≤ 1 / 10 ^ 12 → 0 ≤ c →
      1 ≤ A0 → Ap₀ ≤ Ap → Cin₀ ≤ Cin →
      ω ∈ legStarts_start (h.R.leg (i + 1)) (legSched k δk δn 2 T A0 Ap lamA lamOp) Hc Hp env Cin T
          i' ie k ∧
        JumpLocal (h.dR ω (i + 1)) ((h.R.leg (i + 1)).dat ω 0) (h.R.Δacc i ω) T ∧
        legCompare_jump cg ρ₁ c (h.dR ω (i + 1)) ((h.R.leg (i + 1)).dat ω 0) := by
  refine ⟨1 / (10 ^ 12 * (1 + Ck)), by positivity, fun δk δn lamOp hδk hδk1 hδn hδn1 hl => ?_⟩
  obtain ⟨Cin₀, Ap₀, -, H⟩ := legRounds_same κm κp Ck δk δn lamOp hκ k hk hδk ⟨hδn, hδn1⟩ hl
  refine ⟨Cin₀, Ap₀, ?_⟩
  intro lo pr e M h ok ω i cg T t i' ie env A0 Ap lamA Cin ρ₁ c Hc Hp hT hg hK hΔ hcg hJ8 hcw hlog
    hJ hti hte henv hTC hc0 hA0 hAp hCin
  obtain ⟨Ng, hR⟩ := ok.hyps
  obtain ⟨hy, hcp, hh, -⟩ := unifLegGood_guard_pos (h.R.leg (i + 1)) (hR (i + 1)).2.1
    (hR (i + 1)).2.2.2.2.1.1 ω 0 hg
  have hds := (legStarts_next ok hK hg).2 hΔ
  rw [hds] at hy hcp hh hJ ⊢
  have hell : ellOf (h.dR ω (i + 1)) = Spatial.ellAt (1 / (h.R.leg (i + 1)).γ) T := by
    rw [ord_dR ok, legPlateau_ellOf _ _ _ (one_div_pos.2 hK), (ok.coh.2.2.1 _).2.1, ok.scale.2, hT]
  have hJn := fun j => detect_J_nonneg (h.dR ω (i + 1)) hcp j
  have hT0 : 0 ≤ T := by rw [hT]; exact chain_time_nonneg _ _
  have hδY : δk * (1 + Ck) ≤ 1 / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right hδk1 (by linarith : 0 ≤ 1 + Ck)
    rwa [show 1 / (10 ^ 12 * (1 + Ck)) * (1 + Ck) = 1 / 10 ^ 12 by field_simp] at this
  have hδ1 : δk ≤ 1 := by nlinarith
  have hpow : ∀ x n, 0 ≤ x → x ≤ 1 → n ≠ 0 → ∀ m, m ≤ 4 * k → x ^ n * (h.dR ω (i + 1)).J (2 * m) ≤
      x * Ck := fun x n hx hx1 hn m hm => mul_le_mul (pow_le_of_le_one hx hx1 hn)
    ((legStarts_J_le _ hcp (by omega)).trans hJ8) (hJn _) hx
  have hdn : 0 ≤ dWeight δn 2 T T ∧ dWeight δn 2 T T ≤ Real.exp (-T) :=
    ⟨le_min hδn.le (Real.exp_pos _).le, (min_le_right _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have hfield : ∀ x, ‖(h.dR ω (i + 1)).ν x‖ + 1 / (h.dR ω (i + 1)).y x ≤ Real.exp t := fun x =>
    (le_max_left _ _).trans ((le_max_right _ _).trans (hlog x x x))
  refine ⟨⟨hg, ?_, ?_, ?_⟩, fun Un _ x => ?_, ?_⟩
  · rw [hds]
    exact fun x x' z => (hlog x x' z).trans (Real.exp_le_exp.2 hti)
  · rw [hds]
    intro x
    have h2 := norm_nonneg ((h.dR ω (i + 1)).ν x)
    have h3 : 0 ≤ 1 / (h.dR ω (i + 1)).y x := (one_div_pos.2 (hy x)).le
    have h4 := Real.exp_le_exp.2 hte
    exact max_le (by linarith [hfield x]) (by linarith [hfield x])
  · rw [hds]
    intro G hG hrect
    refine H h.L _ cg G T A0 Ap lamA env Cin Hc Hp hh hcp hA0 hAp hCin hcg (by rwa [hell]) hrect
      ⟨(legStarts_J_le _ hcp (by omega)).trans hJ8, legStarts_cell_mono _ hcp (by omega) le_rfl hcw⟩
      ⟨(legStarts_J_le _ hcp le_rfl).trans hJ8, hcw⟩ hJ
      ((hpow δk _ hδk.le hδ1 (by omega) k (by omega)).trans (by nlinarith))
      ((hpow _ _ hdn.1 ((min_le_left _ _).trans hδn1) (by omega) (4 * k) le_rfl).trans
        ((mul_le_mul_of_nonneg_right hdn.2 hCk).trans hTC)) fun a => (hfield a).trans henv
  · rw [sub_self, Matrix.zero_mul, Matrix.zero_mulVec]
    simpa using mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg ‖x a‖)
  · obtain ⟨a1, a2⟩ := (leg_returnHyp_self cg (Spatial.SpatialData.ofResp (h.dR ω (i + 1))) hcp).1
    refine ⟨⟨fun I => (a1 I).trans hc0, fun f => (a2 f).trans ?_⟩, fun x₀ y₀ Rr _ => ?_⟩
    · rw [zero_mul]
      exact mul_nonneg hc0 (afterJump_form_nonneg cg _ f fun a => (hcp a).le)
    · simp only [sub_self, norm_zero]
      simpa using mul_nonneg hc0 (Nat.cast_nonneg Rr)

/-- (34.13) [trn:logs] on the leg from the warm entrance: outside conditional probability
`V^{−(D−2)}` the entry logarithm keeps the bound of the leg from the starting logarithm of the
entrance. -/
theorem legStarts_zeroLog (q c KV : ℝ) (hq : 0 < q ∧ q < 1) (hc : 1 ≤ c)
    (aH κm κp ρ₀ cK D qin εi Kf Cm b B mlo mhi b' B' Cε : ℝ) (Rst : ℝ → ℝ) (hD : 80 ≤ D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) (hqin : 0 ≤ qin ∧ qin < q)
    (hb : 0 < b ∧ b ≤ B) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb' : 0 < b' ∧ b' ≤ B') (hCε : 0 < Cε)
    (hRst : ∀ w, 1 ≤ Rst w) (Kj : ℕ → ℝ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 600 ≤ k → ∃ C1 : ℝ, ∀ Ck : ℝ, 0 ≤ Ck →
    ∃ W : Finset ℝ, 1 ∈ W ∧ (∀ w ∈ W, 0 < w) ∧ ∀ gp : GuardPar, gp.q = q → gp.J = c →
      gp.KV = KV → gp.K40 = c → 1 ≤ gp.Ac →
    ∃ C cvol : ℝ, 0 < C ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng tw : ℝ)
      (ret : ℕ → ℕ) (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs)),
      (32 : ℝ) ≤ l → StrictMono ret → r.k₀ = ret 0 → RunHyps r gp aH Ng N0 AF D →
      (∀ ω, HopRange (r.H0 ω) ((1 / r.γ) ^ cK)) → gridTime r.g (ret 0) = tw → ret 1 < n →
      C1 * (1 + tw) ≤ gridTime r.g (ret 1) → Real.log (1 / r.γ) ≤ tw →
      gridTime r.g (ret 1) ≤ pVol l / 100 → 1 / r.γ ≤ l → pVol l * r.γ ≤ cvol →
      Kf * Real.exp (εi * tw) ≤ (l : ℝ) ^ 2 → MeasurableSet[gridPast r.k₀] A →
      (∀ ω ∈ A, EntranceLow (r.dat ω 0) tw qin εi Kf Cm 1 m ρ₀ (1 / 8) b B κm κp G0 {0, 60} Kj ∧
        EntranceHigh (r.dat ω 0) k Ck G0 ∧ ∀ a, ‖(r.dat ω 0).ν a - m‖ ≤ 1 / 8) →
      CondFail l (gridMeasure P) A {ω | (∀ j ≤ ret 1 - ret 0, ((r.st ω j).1 = true ∧
          (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
          legCompare_trkAt r κm κp mlo mhi b' B' Cε Rst W j ω) ∧
        ¬ ∀ j ≤ ret 1 - ret 0, LogCapLe (r.dat ω j) (legReturns_log C
          ((2 + max εi 0) * tw + Real.log (2 * max Kf 1)) (r.t j - tw) r.γ)} (D - 2) := by
  classical
  obtain ⟨Cinit, X, hC2, Z⟩ := legStarts_zero q hq aH κm κp ρ₀ cK D qin εi Kf Cm b B Kj hD hκ hρ
    hqin hb
  obtain ⟨Hc, hHc, Dj, F⟩ := legReturns_first aH D κm κp mlo mhi b' B' Cinit Cε Rst (by linarith)
    hκ hm hb' hC2 hCε hRst
  obtain ⟨X0, hX0⟩ : ∃ X0 : ℝ, X0 = max X 1 := ⟨_, rfl⟩
  have hX01 : 1 ≤ X0 := hX0 ▸ le_max_right _ _
  have hX0X : X ≤ X0 := hX0 ▸ le_max_left _ _
  obtain ⟨Hp, hHp0, hHp60⟩ : ∃ Hp : ℕ → ℝ, Hp 0 = X0 ∧
      Hp 60 = max X0 (max (Dj 60 (Hc 0 + X0)) 0 * X0 / Hc 0) :=
    ⟨fun j => if j = 0 then X0 else max X0 (max (Dj 60 (Hc 0 + X0)) 0 * X0 / Hc 0), by simp,
        by simp⟩
  have hHp : ∀ j ∈ ({0, 60} : Finset ℕ), X0 ≤ Hp j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [hHp0]
    · rw [hHp60]; exact le_max_left _ _
  obtain ⟨k₀, F⟩ := F Hp (fun j hj => by linarith [hHp j hj]) q c KV c hq.1 hq.2 hc
  refine ⟨k₀, fun k hk hk6 => ?_⟩
  obtain ⟨δn, hδn, hδn1, F⟩ := F k hk hk6
  obtain ⟨C1, Z⟩ := Z k hk6
  refine ⟨C1, fun Ck hCk => ?_⟩
  obtain ⟨X', δz, hδz, Z⟩ := Z Ck hCk
  obtain ⟨Hx, hHx⟩ : ∃ Hx, Hx = max (max X' 0) (max (Dj 120 (Hc 0 + X0)) 0 * X0 / Hc 0) := ⟨_, rfl⟩
  have hHx' : X' ≤ Hx := hHx ▸ (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨W, hW1, hW, δf, hδf, F⟩ := F Hx (hHx ▸ (le_max_right _ _).trans (le_max_left _ _))
  refine ⟨W, hW1, hW, fun gp h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨lamOp, lamA, hl, hl1, hlA, A0, hA0, F⟩ := F (min δz δf) (lt_min hδz hδf)
      (min_le_right _ _)
  obtain ⟨Cin, Ap₀, Z⟩ := Z Hc Hp Hx (min δz δf) δn lamOp hHc (fun j hj => hX0X.trans (hHp j hj))
      hHx'
    (lt_min hδz hδf) (min_le_left _ _) hδn hδn1 hl hl1
  obtain ⟨Ap1, hAp1, F⟩ := F Cin
  obtain ⟨cp, hcp, Z⟩ := Z Cin A0 (max Ap₀ Ap1) lamA le_rfl hA0 (le_max_left _ _) hlA.le
  obtain ⟨C, cvol, hC, hcv, AF0, F⟩ := F (max Ap₀ Ap1) (le_max_right _ _) gp h1 h2 h3 h4 h5
  refine ⟨C, min cvol cp, hC, lt_min hcv hcp, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, F⟩ := F AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng tw ret G0 m A hl32 hret hk0 hR hhop htw hrn hC1 hlog hT1 hKl hvol henv
      hA
    hent
  obtain ⟨-, hbase, -, -, ⟨hγ, hγ1, -⟩, -⟩ := id hR
  have hZ := Z gp h1 AF N0 l n Ωs r Ng tw ret G0 m A hret hk0 hR hhop htw hC1 hlog hT1 hKl
    (hvol.trans (min_le_right _ _)) hent
  have ht0 : r.t 0 = tw := by
    unfold Run.t
    rw [Nat.add_zero, hk0, htw]
  choose Gs hGs using fun j => highImprove_grid l _
    (i9_ell_one hγ hγ1 (chain_time_nonneg r.g (r.k₀ + j)))
  have hlt := hret (show 0 < 1 by norm_num)
  obtain ⟨τ, hτ, hτQ, hτle⟩ := legReturns_stop r (fun j ω => ((r.st ω j).1 = true ∧
      (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
      legCompare_trkAt r κm κp mlo mhi b' B' Cε Rst W j ω) (fun j =>
    (unifLegGood_aliveGuard_meas r _ aH Ng _ AF D hR j).inter
      (legCompare_trkAt_meas r _ aH Ng _ AF D hR j κm κp mlo mhi b' B' Cε Rst _)) (ret 1 - ret 0)
    (by omega)
  have hceil : ∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) tw s →
      Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 Hx j) tw s := by
    intro j hj s hs
    rw [hHp0] at hs ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [Function.update_of_ne (by norm_num), hHp60]
      exact legReturns_ceil (hHc 0 (by simp)) (by linarith) (hHc 60 (by simp)).le (le_max_right _ _)
        _ _ hs
    · rw [Function.update_self]
      exact legReturns_ceil (hHc 0 (by simp)) (by linarith) (hHc 120 (by simp)).le
        (hHx ▸ le_max_right _ _) _ _ hs
  refine legReturns_condFail_sub (A' := A ∩ {ω | 0 < τ ω}) (F l n Ωs P r Ng tw
    ((2 + max εi 0) * tw + Real.log (2 * max Kf 1)) τ Gs _ (by nlinarith) hR ?_ hτ
        (fun ω j hj => (hτQ ω j hj).1) ht0 hlog ?_ hGs hceil
    (hA.inter (unifLegGood_lt_meas r hτ 0)) (fun ω hω => ?_)
    fun ω _ j hj => (hτQ ω j hj).2) Set.inter_subset_left fun ω hω hbad => ?_
  · rw [le_div_iff₀ hγ]
    exact hvol.trans (min_le_left _ _)
  · have h0 : 0 ≤ tw := by rw [← htw]; exact chain_time_nonneg _ _
    have h1 : 0 ≤ Real.log (2 * max Kf 1) := Real.log_nonneg (by linarith [le_max_right Kf 1])
    nlinarith [le_max_right εi 0]
  · obtain ⟨z1, -, -, z4, -⟩ := hZ ω hω.1 _ henv
    exact ⟨hω.2, z4, z1 (Gs 0) (by rw [← ht0]; exact (hGs 0).1) (hGs 0).2⟩
  · obtain ⟨g1, g2⟩ := hbad
    push Not at g2
    obtain ⟨j, hj, hj'⟩ := g2
    have h2 := hτle ω j (fun j' hj2 => g1 j' (hj2.trans hj)) hj
    exact ⟨⟨hω, by change 0 < τ ω; omega⟩, j, h2, fun H => hj' H.2⟩

/-! ### The premises of the transfer -/

section Round

variable {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost}

/-- The scales at a return `i + 1` with `C₁ log M ≤ T`: `log M ≤ T/44000`, the side of the cells and
`ℓ_T ≤ L`. -/
theorem legStarts_scale (hlo : lo.OK) (hr : OrdFailFloor_Row lo pr M) (ok : h.OK lo pr e M) {T : ℝ}
    (hT : pr.C₁ * Real.log M ≤ T) (hTl : T ≤ lastTime M) :
    1 ≤ M ∧ M ^ (3 / 4 : ℝ) ≤ h.K M ∧ h.K M ≤ M ^ (5 / 4 : ℝ) ∧ 1 ≤ h.K M ∧
      0 ≤ Real.log (h.K M) ∧ Real.log (h.K M) ≤ 5 / 4 * Real.log M ∧
      4000 * (lo.D₂ + 1) * Real.log M ≤ T ∧ T ≤ pVol h.L / 100 ∧
      1 ≤ min lo.ρ₀ lo.κm * Spatial.ellAt (h.K M) T ∧ Spatial.ellAt (h.K M) T ≤ h.L ∧
      lo.κp * Spatial.ellAt (h.K M) T ≤ Real.exp T := by
  obtain ⟨⟨-, -, -, hκm, -, hκp, hρ, -, -, -, -, -, -, -, -, hCq, -, -, hD₂, -⟩, -⟩ := hlo
  obtain ⟨-, -, -, -, -, -, -, hC₁, -, -, -, h8, hlog, -, hκpM, hρM, -⟩ := id hr
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨hK34, hKM, -⟩ := ord_K ok hr hCq
  have hK1 : 1 ≤ h.K M := (Real.one_le_rpow hM1 (by norm_num)).trans hK34
  have hK0 : 0 < h.K M := by linarith
  have hlK : Real.log (h.K M) ≤ 5 / 4 * Real.log M := by
    rw [← Real.log_rpow hM0]
    exact Real.log_le_log hK0 hKM
  have hC : 4000 * (lo.D₂ + 1) * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right hC₁ (by linarith)).trans hT
  have hT4 : 44000 * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hC
  have hvol : 100 * lastTime M ≤ pVol h.L := ok.vol.2
  have hell : Spatial.ellAt (h.K M) T = Real.exp (Real.log (h.K M) + T / 2) := by
    rw [Real.exp_add, Real.exp_log hK0]; rfl
  have hρ₁ : 0 < min lo.ρ₀ lo.κm := lt_min hρ hκm
  refine ⟨hM1, hK34, hKM, hK1, Real.log_nonneg hK1, hlK, hC, by linarith, ?_, ?_, ?_⟩
  · rw [mul_comm]
    refine (div_le_iff₀ hρ₁).1
        (hρM.trans ((Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans
      (hK34.trans ?_)))
    exact le_mul_of_one_le_right hK0.le (Real.one_le_exp (by linarith))
  · have hL : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    have hp : pVol h.L = 1 + 2 * Real.log h.L := by
      unfold pVol
      rw [Real.log_pow]
      norm_num
    rw [hell, ← Real.le_log_iff_exp_le hL]
    linarith
  · have h1 : lo.κp ≤ Real.exp (3 / 4 * Real.log M) := by
      rwa [mul_comm, ← Real.rpow_def_of_pos hM0]
    rw [hell]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

/-- §34.3 at a round before the last: the change is zero, or the premises (10.9)–(10.12) of the
transfer hold on the grid at the scale of the round with the charge `2mn + 1`. -/
theorem legStarts_round (hlo : lo.OK) (hr : OrdFailFloor_Row lo pr M) (ok : h.OK lo pr e M)
    {ω : h.Ω} (hω : ω ∈ h.warm) {s i m : ℕ} {Hn An C₀ sm m₀ T : ℝ} (hH : 1 ≤ lvJ pr M) (h1 : 1 ≤ s)
    (h5 : s < 500) (hi : i + 1 = lvJ pr M + s) (hT : T = tN h.R (i + 1))
    (hTC : pr.C₁ * Real.log M ≤ T) (hTl : T ≤ lastTime M) (hH₃ : 1 ≤ pr.H₃)
    (hH₃K : 4 * pr.H₃ ≤ h.K M) (hm : m = ⌊pr.H₃ * mPrev M s⌋₊)
    (hrow : 0 < pr.c₂ * roundA M s ∧ pr.c₂ * roundA M s ≤ 1 / 200 ∧ 0 < pr.c₃ * roundA M s ∧
      pr.c₃ * roundA M s ≤ min (pr.c₂ * roundA M s / 200) (1 / (1000 * ((pr.k : ℝ) + 15))) ∧
      1 ≤ ⌊roundA M s * h.K M⌋₊ ∧ m₀ ≤ h.K M ∧
      C₀ * Real.log (Real.exp 1 * h.K M) ≤ pr.c₃ * roundA M s / 100 * T ∧
      Real.log m ≤ pr.c₂ * roundA M s / 8 * T ∧ (2 * m * ⌊roundA M s * h.K M⌋₊ + 1 : ℝ) / h.K M ≤
          sm)
    (hKp : 4 * Real.log (4 * h.K M ^ (2 * lo.D₂ + 4)) ≤ pr.c₃ * roundA M s * T) {t : ℝ}
    (hlog : LogCapLe (h.dR ω (i + 1)) t) (ht : t + 1 ≤ pr.c₃ * roundA M s / 100 * T)
    (hg : ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 ∈
      (h.R.leg i).guard ω ((h.R.leg i).k₀ + (h.R.ret (i + 1) - h.R.ret i)))
    (hU : h.UnifS lo pr M s ω) (hpass : h.PassAt pr M (i + 1) ω)
    (hresp : ∀ S, h.Tst pr M ω (i + 1) S → h.RespS lo pr M s ω S)
    (hcand : ∀ S, h.Tst pr M ω (i + 1) S → h.TrnCand pr M ω s S)
    (hJ : (h.dR ω (i + 1)).J 0 + (h.dR ω (i + 1)).J (2 * (4 * pr.k)) ≤ Hn)
    (hcw : CellWeighted (h.dR ω (i + 1)) (4 * pr.k) An (gridOf h.L (Spatial.ellAt (h.K M) T))) :
    h.R.Δacc i ω = 0 ∨ ∃ Δc Sc, TransferHyp (h.Href ω i (h.R.ret (i + 1))) 0 (h.dR ω (i + 1))
      (gridOf h.L (Spatial.ellAt (h.K M) T)) (h.R.Δacc i ω) Δc Sc lo.κm lo.κp
      ((1 - 1 / 4) ^ 2 * lo.ρ₀ ^ 2) ((max lo.Cm 0 + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) pr.k
      (srcOf lo.Sl pr.Hs) lo.gp.q Hn An (pr.c₂ * roundA M s) (pr.c₃ * roundA M s)
      (pr.c₃ * roundA M s / 100) T ((h.dR ω (i + 1)).m ^ (2 * lo.D₂ + 4))
      (2 * m * ⌊roundA M s * h.K M⌋₊ + 1) := by
  classical
  obtain ⟨⟨-, -, -, hκm, hκm4, hκp, hρ, hρ1, -, -, -, -, -, hcq, -, -, -, -, hD₂, -⟩, -⟩ := id hlo
  obtain ⟨hM1, hK34, hKM, hK1, hlK0, hlK, hC₁T, hTv, hρℓ, hℓl, hdiam⟩ :=
    legStarts_scale hlo hr ok hTC hTl
  have hK0 : 0 < h.K M := by linarith
  have hM0 : 0 < M := by linarith
  have hT4 : 44000 * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hr.hlog])).trans hC₁T
  have hΛ := hr.hlog
  obtain ⟨r1, r2, r3, r4, r5, -, -, r8, -⟩ := hrow
  by_cases hne : ∃ S, h.Tst pr M ω (i + 1) S
  swap
  · left
    rw [legRounds_acc ok hω (by omega) hpass]
    have : legRounds_light h pr M ω (i + 1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun A _ ⟨P, hP, _⟩ => hne ⟨P, hP⟩
    rw [this]
    exact Finset.sum_empty
  right
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := legStarts_end ok hK0 hg
  rw [← hT] at e5 e6
  have hG := gridOf_ok h.L (ℓ := Spatial.ellAt (h.K M) T) (κm := lo.κm) (κp := lo.κp)
    (hK1.trans (le_mul_of_one_le_right hK0.le (Real.one_le_exp (by linarith)))) hκm4 hκp
  have hG4 := gridOf_ok h.L (ℓ := Spatial.ellAt (h.K M) T) (κm := 1 / 4) (κp := lo.κp)
    (hK1.trans (le_mul_of_one_le_right hK0.le (Real.one_le_exp (by linarith)))) le_rfl hκp
  have hP : ∀ x : ℝ, 0 ≤ x → M ^ (3 / 4 * x) ≤ h.K M ^ x := fun x hx => by
    rw [Real.rpow_mul hM0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hK34 hx
  have hDK : M ^ lo.D₂ ≤ h.K M ^ (2 * lo.D₂) :=
    (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)).trans (hP _ (by linarith))
  have hp2 : h.K M ^ (2 * lo.D₂) ≤ h.K M ^ (2 * lo.D₂ + 4) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have hp3 : (3 * M ^ lo.D₂ + h.K M ^ (0.02 : ℝ) * dPow M (1 / 320000)) * (pr.H₃ * pVol h.L) ≤
      h.K M ^ (2 * lo.D₂ + 4) := by
    have a1 : h.K M ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ h.K M ^ (2 * lo.D₂) := by
      rw [two_mul, Real.rpow_add hK0]
      refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)) (le_trans ?_
        (hP _ (by linarith))) (Real.rpow_nonneg (Real.rpow_nonneg hM0.le _) _)
        (Real.rpow_nonneg hK0.le _)
      unfold dPow Transmission.transD
      rw [← Real.rpow_mul hM0.le]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have hv : pVol h.L ≤ h.K M := ok.vol.1.trans (mul_le_of_le_one_left hK0.le hr.hcv')
    have hv0 : 0 ≤ pVol h.L := by linarith [ok.range.1.2.2.2.1]
    have hKD : 0 ≤ h.K M ^ (2 * lo.D₂) := Real.rpow_nonneg hK0.le _
    calc _ ≤ (4 * h.K M ^ (2 * lo.D₂)) * (pr.H₃ * h.K M) := by gcongr; linarith
      _ = h.K M ^ (2 * lo.D₂) * (4 * pr.H₃ * h.K M) := by ring
      _ ≤ h.K M ^ (2 * lo.D₂) * h.K M ^ (4 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hKD
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc _ ≤ h.K M * h.K M := mul_le_mul_of_nonneg_right (by exact_mod_cast hH₃K) hK0.le
            _ = h.K M ^ 2 := (sq _).symm
            _ ≤ _ := pow_le_pow_right₀ hK1 (by norm_num)
      _ = _ := (Real.rpow_add hK0 _ _).symm
  have hgeo : 2 * Real.exp (4 * T) + lo.κp * Spatial.ellAt (h.K M) T ≤ Real.exp (10 * T) := by
    have a1 : Real.exp T ≤ Real.exp (4 * T) := Real.exp_le_exp.2 (by linarith)
    have a2 : (3 : ℝ) ≤ Real.exp (6 * T) := by linarith [Real.add_one_le_exp (6 * T)]
    calc _ ≤ 3 * Real.exp (4 * T) := by linarith
      _ ≤ Real.exp (6 * T) * Real.exp (4 * T) :=
          mul_le_mul_of_nonneg_right a2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hTr : T = roundTime pr.C₁ pr.Rs M s := by
    rw [hT, ok.nodes.1 _ (by omega) (by omega)]
    unfold lvT
    rw [ite_eq_right (by omega), show i + 1 - lvJ pr M = s by omega]
  have hYc : h.ms.im = 1 := by
    unfold CenHost.ms
    rw [Complex.div_ofReal_im]
    exact div_self (hcq.trans_le ok.range.2.1).ne'
  have hh : 0 < (h.dR ω (i + 1)).h := by
    change 0 < (h.dR ω (i + 1)).β / (h.dR ω (i + 1)).m
    rw [e4, e5]
    unfold remVar
    positivity
  unfold TrnHost.UnifS UnifGood at hU
  rw [← hi] at hU
  have hρ4 : lo.ρ₀ ≤ 1 / 4 := by linarith
  have hmass := fun I => uniform_cellMass_bounds (h.dR ω (i + 1)) h.ms lo.ρ₀ (1 / 4) 1 (max lo.Cm 0)
    (1 / 4) lo.κp _ hh hρ hρ4 (by linarith) (by linarith) (by
      rw [e6]
      exact hρℓ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (mul_pos hK0 (Real.exp_pos _)).le))
    (by rw [e6]; exact hℓl) (by rw [e6]; exact hG4.1) hU.2.2.1 (by norm_num) hYc.ge (by norm_num)
    ((ok.entrance ω hω).1.2.2.1.1.trans (le_max_left _ _)) I
  have hpre : PreReturn (h.dR ω (i + 1)) (gridOf h.L (Spatial.ellAt (h.K M) T)) lo.gp.q
      (Real.exp (pr.c₃ * roundA M s / 100 * T)) Hn An (4 * pr.k) := ⟨hU.2.1.1, fun x x' z => by
    have h2 := max_le_iff.1 (max_le_iff.1 (hlog x x' z)).2
    have h3 : 2 * Real.exp t ≤ Real.exp (t + 1) := by
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)])
          (Real.exp_pos _).le
    linarith [Real.exp_le_exp.2 ht], hJ, hcw⟩
  obtain ⟨Δc, Sc, H⟩ := legRounds_hyp ok hω hH h1 h5 r5 hi hTr (by linarith) hK1 hM1 (hDK.trans hp2)
    hp2 hp3 hgeo hpass hresp hcand hne rfl e1 e2 e3 e4 e5 (by rw [e6]; exact hG.1) e6 hmass hpre
  rw [← hm] at H
  have H' := transferHyp_of_resp (mul_pos (by norm_num) (pow_pos hρ 2)) H (by rwa [e4])
    (by rw [e4]; exact Real.one_le_rpow hK1 (by linarith)) (by linarith) r1 r2 r3
    (r4.trans (min_le_left _ _)) (by linarith) le_rfl (by rwa [e4]) r8
  refine ⟨Δc, Sc, ?_⟩
  convert H' using 1
  rw [e4]

/-- §34.2 at an ordinary return, with any ceilings `S` of the sources: the estimates of the run give
the premises of the transfer (10.9)–(10.12) for the accepted components. -/
theorem legStarts_ordHyp (hlo : lo.OK) (hr : OrdFailFloor_Row lo pr M) (ok : h.OK lo pr e M)
    {ω : h.Ω} (hω : ω ∈ h.warm)
    (hrk : ∀ m, 1 ≤ m → m ≤ lvJ pr M → ∀ P, h.Tst pr M ω m P →
      (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M m ∧
        (h.rs ω).D P = (h.rs ω).Δ P)
    {i : ℕ} (hiJ : i + 1 ≤ lvJ pr M) {S : ℕ → ℝ}
    (hRet : RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k S h.ms lo.ρ₀ lo.κm (i + 1)) :
    ∃ Δc Sc, TransferHyp (h.Href ω i (h.R.ret (i + 1))) 0 (h.dR ω (i + 1)) (h.cg (i + 1))
        (h.R.Δacc i ω) Δc Sc lo.κm lo.κp (ordFailFloor_clo lo) (ordFailFloor_chi lo) pr.k S lo.gp.q
        pr.H₂ pr.H₂ (1 / 200) pr.τ pr.α (tN h.R (i + 1)) ((h.dR ω (i + 1)).m ^ (2 * lo.D₂))
        (2 * (⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ : ℝ)) ∧
      (1 ≤ (2 * (⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ : ℝ)) ∨
        (2 * (⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ : ℝ) = 0 ∧ h.R.Δacc i ω = 0)) := by
  have hm : 1 ≤ i + 1 := by omega
  obtain ⟨⟨-, -, -, hκm, hκm4, hκp, hρ, -, -, -, -, -, -, hcq, -, hCq, -, -, hD₂, -⟩, -⟩ := id hlo
  obtain ⟨hTge, hTle⟩ := ord_time_bd ok hr (by linarith) hm hiJ
  obtain ⟨hM1, hK34, hKM, hK1, hlK0, hlK, hC₁T, hTv, hρℓ, hℓl, hdiam⟩ := legStarts_scale hlo hr ok
      hTge
    hTle
  obtain ⟨-, -, hτ, hτ', hα, hα', -, -, -, -, -, h8, hlog, -⟩ := id hr
  have hK0 : 0 < h.K M := by linarith
  rw [show h.Href ω i (h.R.ret (i + 1)) = respHam' ((h.R.leg i).H0 ω)
    ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 from rfl]
  have hd := ord_dR ok ω i
  set T := tN h.R (i + 1) with hTdef
  have hT4 : 44000 * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hC₁T
  set H0 := (h.R.leg i).H0 ω with hH0def
  set Z := ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 with hZdef
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hγ1 : 1 / h.K M ≤ 1 := by rw [div_le_one hK0]; exact hK1
  have hγinv : 1 / (1 / h.K M) = h.K M := one_div_one_div _
  set P := h.K M ^ (2 * lo.D₂) with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hK1 (by linarith)
  have hPu : P = Real.exp (2 * lo.D₂ * Real.log (h.K M)) := by
    rw [hPdef, Real.rpow_def_of_pos hK0]; ring_nf
  have hch : Real.exp (-(1 / 200 * T)) * (P + P ^ 2 * Real.exp (5 * pr.τ * T)) ^ 2 *
      (P * Real.exp (pr.α * T) + Real.exp (-(1 / 200 * T))) ≤ 1 := by
    obtain ⟨u, hu⟩ : ∃ u, u = 2 * lo.D₂ * Real.log (h.K M) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hu1 : 1600 * u ≤ T := by
      have := mul_le_mul_of_nonneg_left hlK (show 0 ≤ 3200 * lo.D₂ by linarith)
      rw [hu]
      nlinarith
    have hτT : 0 ≤ pr.τ * T := mul_nonneg hτ.le (by linarith)
    have hαT : 0 ≤ pr.α * T := mul_nonneg hα.le (by linarith)
    have h1 : pr.τ * T ≤ 1 / 40000 * T :=
      mul_le_mul_of_nonneg_right (hτ'.trans (min_le_left _ _)) (by linarith)
    have h2 : pr.α * T ≤ 1 / 40000 * T := mul_le_mul_of_nonneg_right
      (hα'.trans ((div_le_self hτ.le (by norm_num)).trans (hτ'.trans (min_le_left _ _))))
          (by linarith)
    have a1 : P + P ^ 2 * Real.exp (5 * pr.τ * T) ≤ 2 * Real.exp (2 * u + 5 * (pr.τ * T)) := by
      rw [hPu, ← hu, ← Real.exp_natCast_mul, ← Real.exp_add, two_mul (Real.exp _)]
      exact add_le_add (Real.exp_le_exp.2 (by linarith))
          (Real.exp_le_exp.2 (by push_cast; linarith))
    have a2 : P * Real.exp (pr.α * T) + Real.exp (-(1 / 200 * T)) ≤
        2 * Real.exp (u + pr.α * T) := by
      rw [hPu, ← hu, ← Real.exp_add, two_mul (Real.exp _)]
      exact add_le_add le_rfl (Real.exp_le_exp.2 (by linarith))
    calc _ ≤ Real.exp (-(1 / 200 * T)) * (2 * Real.exp (2 * u + 5 * (pr.τ * T))) ^ 2 *
          (2 * Real.exp (u + pr.α * T)) := mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) a1 2) (Real.exp_pos _).le) a2 (by positivity)
            (by positivity)
      _ = 8 * Real.exp (-(1 / 200 * T) + 2 * (2 * u + 5 * (pr.τ * T)) + (u + pr.α * T)) := by
          generalize 2 * u + 5 * (pr.τ * T) = b
          generalize u + pr.α * T = c
          rw [Real.exp_add, Real.exp_add, two_mul b, Real.exp_add b b]; ring
      _ ≤ 8 * Real.exp (-7) := by gcongr; linarith
      _ ≤ 1 := by
          have := Real.add_one_le_exp (7 : ℝ)
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          linarith
  have hcomp := ok.comp.2.2 (i + 1) hm (by omega)
  simp only [Nat.add_sub_cancel] at hcomp
  obtain ⟨hnc, hcP⟩ := hcomp
  have hindex : ∀ c < h.R.nc i, ∃ Q : Finset (TileIndex h.N₁ h.N₂),
      (Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) Q : ℕ) = c := fun c hc =>
    ⟨(Fintype.equivFin _).symm ⟨c, hnc ▸ hc⟩, by rw [Equiv.apply_symm_apply]⟩
  have hKpol : M ^ (lo.D₂ + 2) ≤ P := by
    refine (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : lo.D₂ + 2 ≤
      3 / 4 * (2 * lo.D₂))).trans ?_
    rw [Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hK34 (by linarith)
  set r := ⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ with hrdef
  have hOC : ∀ c < h.R.nc i, OrdComp (h.R.comp i c ω) (h.R.supp i c ω) r P := by
    intro c hc
    obtain ⟨Q, hQ⟩ := hindex c hc
    obtain ⟨c1, c2, -⟩ := hcP Q ω
    rw [← hQ, c1, c2]
    split_ifs with he
    · have he' := (ord_tst_iff hiJ).2 he
      obtain ⟨⟨o1, o2, t, o3, o4, o5⟩, ⟨o6, o7⟩, o8⟩ := ord_comp ok hr hω hiJ he'
          (hrk _ hm hiJ Q he')
      exact ⟨⟨o1, o2, t, o3, o4, o5.trans hKpol⟩, ⟨fun x z h => o6 x z (hKpol.trans_lt h),
        fun x => (o7 x).trans hKpol⟩, o8⟩
    · have hP0 : 0 ≤ P := by linarith
      exact ⟨⟨fun _ _ _ => rfl, ⟨isHermitian_zero, fun _ _ => rfl⟩, 0, le_rfl,
        by simpa using legRounds_op_norm (0 : Matrix (Site h.L) (Site h.L) ℂ), by simpa using hP0⟩,
        ⟨fun _ _ _ => rfl, fun x => by simpa using hP0⟩, by simp⟩
  have hsepc : ∀ c c', c < h.R.nc i → c' < h.R.nc i → c ≠ c' →
      Separated (h.R.supp i c ω) (h.R.supp i c' ω) T := by
    intro c c' hc hc' hne
    obtain ⟨Q, rfl⟩ := hindex c hc
    obtain ⟨Q', rfl⟩ := hindex c' hc'
    obtain ⟨-, c2, -⟩ := hcP Q ω
    obtain ⟨-, c2', -⟩ := hcP Q' ω
    rw [c2, c2']
    split_ifs with he he'
    · exact ord_sep ok hr (by linarith) hω hm hiJ ((ord_tst_iff hiJ).2 he)
        ((ord_tst_iff hiJ).2 he') fun hc => hne (by rw [hc])
    all_goals first
      | exact fun x hx => absurd hx (Finset.notMem_empty x)
      | exact fun x _ z hz => absurd hz (Finset.notMem_empty z)
  have hd' : h.R.datAt ω i (h.R.ret (i + 1)) = stateData' H0 0 (1 / h.K M) (Z, T) := hd
  have hacc : ∀ c < h.R.nc i, (h.R.acc i c ω ↔ ∀ x, InverseTests
      (stateData' H0 0 (1 / h.K M) (Z, T)) (h.R.comp i c ω)
      (h.R.supp i c ω) x (Real.exp (5 * pr.τ * T)) (Real.exp (-(2 * pr.τ * T)))) := by
    intro c hc
    obtain ⟨Q, rfl⟩ := hindex c hc
    obtain ⟨-, -, c3⟩ := hcP Q ω
    rwa [hd', show lvθ pr M (i + 1) = pr.τ from ite_eq_left hiJ] at c3
  have hymm : (1 : ℝ) ≤ h.ms.im := by
    unfold CenHost.ms
    rw [Complex.div_ofReal_im]
    exact le_of_eq (div_self (hcq.trans_le ok.range.2.1).ne').symm
  unfold RetGood at hRet
  simp only [Nat.add_sub_cancel, hd'] at hRet
  obtain ⟨hUG, hEmp, hsrc⟩ := hRet
  have hmax : max (2 * lo.D₂) 1 = 2 * lo.D₂ := max_eq_left (by linarith)
  obtain ⟨-, ⟨Δc, Sc, hTH⟩, hκ2⟩ := uniform_transferHyp lo.κm lo.κp (min lo.ρ₀ lo.κm) 1
    (max lo.Cm 0) (2 * lo.D₂) ⟨hκm, hκm4, hκp⟩ ⟨lt_min hρ hκm, min_le_right _ _⟩ le_rfl
    (le_max_right _ _) pr.k S lo.gp.q pr.H₂ pr.H₂ pr.τ pr.α hτ hα
    (hα'.trans (div_le_div_of_nonneg_left hτ.le (by norm_num) (by norm_num))) h.L H0 0 (1 / h.K M)
    T Z (h.cg (i + 1)) (h.R.nc i) r (fun c => h.R.comp i c ω) (fun c => h.R.supp i c ω)
    (fun c => h.R.acc i c ω) h.ms lo.ρ₀ ((hH i).2.1.2 ω) (one_div_pos.2 hK0) hγ1 (by linarith)
    (by rwa [hγinv]) (by rw [hγinv, hmax]; exact hch) (by rwa [hγinv]) (by rwa [hγinv])
    (by rw [hγinv]; exact ok.hop i ω) (fun c hc => by rw [hγinv]; exact hOC c hc) hsepc hacc
    (by rw [hγinv]; exact (ok.cells (i + 1)).1) hymm
    ((ok.entrance ω hω).1.2.2.1.1.trans (le_max_left _ _)) hUG hEmp hsrc
  rw [hmax] at hTH
  have hΔsum : ∀ (inst : DecidablePred fun c => h.R.acc i c ω),
      (∑ c ∈ @Finset.filter ℕ (fun c => h.R.acc i c ω) inst (Finset.range (h.R.nc i)),
        h.R.comp i c ω) = h.R.Δacc i ω := fun inst => by
    unfold LegRun.Δacc
    congr
  rw [hΔsum] at hTH hκ2
  rw [hd]
  exact ⟨Δc, Sc, hTH, hκ2⟩

end Round

/-- The scales of the legs `1, …, H + 499`: the ratios of the times, their range, and the rows that
absorb the constants of the entry logarithm. -/
theorem legStarts_rows (pr : CenPar) {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hC₁ : 1 < pr.C₁)
    (hRs : 204 ≤ pr.Rs) : ∀ᶠ M in atTop, ∀ K p : ℝ, TrnRange B M K p → 2 ≤ lvJ pr M ∧
      (∀ i, 1 ≤ i → i ≤ lvJ pr M + 499 → pr.C₁ * Real.log M ≤ lvT pr M i ∧
        204 * lvT pr M i ≤ lvT pr M (i + 1) ∧ lvT pr M (i + 1) ≤ lastTime M ∧
        C * (√(1 + lvT pr M (i + 1)) + lvT pr M (i + 1) * √(1 / K) +
          Real.log (2 + lvT pr M (i + 1))) ≤ lvT pr M i) ∧
      C * (√(1 + pr.C₁ * Real.log M) + pr.C₁ * Real.log M * √(1 / K) +
        Real.log (2 + pr.C₁ * Real.log M)) ≤ Real.log M := by
  have key : ∀ K x y : ℝ, 0 < K → 0 ≤ x → 0 ≤ y → 64 * C ^ 2 * (1 + x) ≤ y ^ 2 →
      2 * C * x ≤ y * √K → C * (√(1 + x) + x * √(1 / K) + Real.log (2 + x)) ≤ y := by
    intro K x y hK hx hy h1 h2
    have h3 : 8 * C * √(1 + x) ≤ y := by
      refine le_of_sq_le_sq ?_ hy
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    have h4 : Real.log (2 + x) ≤ 3 * √(1 + x) := by
      have a1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show 0 < 2 + x by linarith))
      rw [Real.log_sqrt (by linarith)] at a1
      have a2 : √(2 + x) ≤ 3 / 2 * √(1 + x) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      linarith
    have h5 : 2 * C * (x * √(1 / K)) ≤ y := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, ← mul_assoc, mul_one_div,
        div_le_iff₀ (Real.sqrt_pos.2 hK)]
      exact h2
    nlinarith
  have hlog := Real.tendsto_log_atTop
  have hpw := fun (a c : ℝ) (ha : 0 < a) => (tendsto_rpow_atTop ha).eventually_ge_atTop c
  filter_upwards [trn_rows (C₁ := pr.C₁) (Rs := pr.Rs) (c₃ := 1) (d₁ := 1) (B := B)
      (δ := 1 / 204) hC₁ (by linarith) one_pos one_pos hB (by norm_num),
    path_schedule_eventually (cp := 1) (C₁ := pr.C₁) (R := pr.Rs) (c₃ := 1) one_pos (by linarith)
      (by linarith) one_pos, eventually_ge_atTop (1 : ℝ),
    hlog.eventually_ge_atTop (64 * C ^ 2 * (1 + pr.C₁ + pr.Rs)),
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (one_div_pos.2 (by linarith : 0 < B)), hpw (1 / 2) ((2 * C * (pr.C₁ + pr.Rs)) ^ 2)
          (by norm_num),
    hpw (4 / 5) (128 * C ^ 2) (by norm_num), hpw (3 / 20) (2 * C) (by norm_num)]
    with M m1 m2 hM1 hΛZ hΛB hKZ m3 m4 K p hr
  obtain ⟨hΛ, hK1, -⟩ := id hr
  have hM0 : 0 < M := by linarith
  have hP := fun a => Real.rpow_pos_of_pos hM0 a
  have hKM : M ^ (1 / 2 : ℝ) ≤ K := by
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (hP _).le, one_div, inv_mul_eq_div,
      le_div_iff₀ (by linarith)] at hΛB
    rw [div_le_iff₀ (by linarith)] at hK1
    have h1 : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
      rw [← Real.rpow_add hM0]; norm_num
    have hK0 : 0 < K := by
      by_contra hc
      have : B * K * Real.log M ≤ 0 := by
        nlinarith [mul_pos (by linarith : 0 < B) (by linarith : 0 < Real.log M)]
      linarith
    refine le_of_mul_le_mul_left ?_ (hP (1 / 2))
    nlinarith
  have hK0 : 0 < K := (hP _).trans_le hKM
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hrat : ∀ ρ y, 0 ≤ ρ → ρ ≤ pr.C₁ + pr.Rs → Real.log M ≤ y →
      C * (√(1 + ρ * y) + ρ * y * √(1 / K) + Real.log (2 + ρ * y)) ≤ y := by
    intro ρ y h0 h1 h2
    have h3 : 2 * C * ρ ≤ √K := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ (hKZ.trans hKM))
      gcongr
    refine key K _ y hK0 (mul_nonneg h0 (by linarith)) (by linarith) ?_ (by nlinarith)
    have h4 : 64 * C ^ 2 * (1 + ρ) ≤ y := 
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hΛZ.trans h2)
    nlinarith [mul_nonneg (by positivity : 0 ≤ 64 * C ^ 2) (by linarith : 0 ≤ y - 1)]
  have hge : ∀ i, pr.C₁ * Real.log M ≤ levelTime pr.C₁ pr.Rs M i := fun i =>
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have hH2 : 2 ≤ lvJ pr M := m2.1
  have hspec := (firstLevel_spec (θ := M * dPow M (-(4 / 100))) (M := M) (C₁ := pr.C₁) (R := pr.Rs)
    (by positivity) (by linarith)).2.1
  have hTH : M ^ (9 / 10 : ℝ) ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) := by
    refine le_trans ?_ hspec
    unfold dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le]
    nth_rw 2 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hlast : lastTime M ≤ M := mul_le_of_le_one_right hM0.le
    (Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hM1 (by norm_num)) (by norm_num))
  have hr0 : roundTime pr.C₁ pr.Rs M 0 = levelTime pr.C₁ pr.Rs M (lvJ pr M) := by
    unfold roundTime dPow lvJ
    simp
  refine ⟨hH2, fun i hi hi' => ?_, hrat pr.C₁ (Real.log M) (by linarith) (by linarith) le_rfl⟩
  rcases Nat.lt_or_ge i (lvJ pr M) with h | h
  · have e1 : lvT pr M i = levelTime pr.C₁ pr.Rs M i := ite_eq_left h.le
    have e2 : lvT pr M (i + 1) = pr.Rs * levelTime pr.C₁ pr.Rs M i := by
      rw [show lvT pr M (i + 1) = levelTime pr.C₁ pr.Rs M (i + 1) from ite_eq_left h]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      unfold levelTime
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    have h0 : Real.log M ≤ levelTime pr.C₁ pr.Rs M i := le_trans (by nlinarith) (hge i)
    obtain ⟨-, -, -, -, -, -, t1, t2, -⟩ := m1 K p hr 1 le_rfl (by norm_num)
    have t3 : pr.Rs * levelTime pr.C₁ pr.Rs M i ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) := by
      rw [← e2, show lvT pr M (i + 1) = levelTime pr.C₁ pr.Rs M (i + 1) from ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
    simp only [Nat.sub_self, hr0] at t1
    have t4 : 0 ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) := (hP _).le.trans hTH
    rw [e1, e2]
    exact ⟨hge i, by nlinarith, by linarith, hrat _ _ (by linarith) (by linarith) h0⟩
  · obtain ⟨s, rfl⟩ : ∃ s, i = lvJ pr M + s := ⟨i - lvJ pr M, by omega⟩
    obtain ⟨t0, -, -, -, -, -, t1, t2, -⟩ := m1 K p hr (s + 1) (by omega) (by omega)
    have e1 : lvT pr M (lvJ pr M + s) = roundTime pr.C₁ pr.Rs M s := by
      unfold lvT
      split_ifs with h
      · obtain rfl : s = 0 := by omega
        exact hr0.symm
      · rw [Nat.add_sub_cancel_left]
    have e2 : lvT pr M (lvJ pr M + s + 1) = roundTime pr.C₁ pr.Rs M (s + 1) := by
      unfold lvT
      rw [ite_eq_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left]
    have hy : levelTime pr.C₁ pr.Rs M (lvJ pr M) ≤ roundTime pr.C₁ pr.Rs M s :=
      le_mul_of_one_le_right ((hP _).le.trans hTH) (Real.one_le_rpow
        (Real.one_le_rpow hM1 (by norm_num)) (by positivity))
    rw [Nat.add_sub_cancel] at t1
    rw [e1, e2]
    have hx := t2.trans hlast
    have hy9 := hTH.trans hy
    refine ⟨(hge _).trans hy, by linarith, t2, key K _ _ hK0 t0.le ((hP _).le.trans hy9) ?_ ?_⟩
    · have a1 : (M ^ (9 / 10 : ℝ)) ^ 2 = M ^ (4 / 5 : ℝ) * M := by
        nth_rw 3 [← Real.rpow_one M]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]; norm_num
      calc _ ≤ 128 * C ^ 2 * M := by nlinarith
        _ ≤ (M ^ (9 / 10 : ℝ)) ^ 2 := by rw [a1]; gcongr
        _ ≤ _ := pow_le_pow_left₀ (hP _).le hy9 2
    · have a2 : M ^ (1 / 4 : ℝ) ≤ √K := by
        refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hKM)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
      calc _ ≤ M ^ (3 / 20 : ℝ) * M := mul_le_mul m4 hx t0.le (hP _).le
        _ = M ^ (9 / 10 : ℝ) * M ^ (1 / 4 : ℝ) := by
          nth_rw 2 [← Real.rpow_one M]
          rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]; norm_num
        _ ≤ _ := mul_le_mul hy9 a2 (hP _).le ((hP _).le.trans hy9)

end Anderson2D.Trans
