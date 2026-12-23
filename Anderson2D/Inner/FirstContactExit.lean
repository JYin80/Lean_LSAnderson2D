module

public import Anderson2D.Inner.FirstContactNode
public import Anderson2D.Unif.NodeComp
public import Anderson2D.Unif.UnifLegEntries

/-!
# The exit of a leg from the guard

The legs of §18.2 [re:uniform] stay in the guard with a margin while the estimates at the earlier
returns hold, §33.7.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Unif Anderson2D.Probe

noncomputable section

namespace Anderson2D.Inner

/-- Leg `p` of a multi-leg run stays in the guard with a margin: every node from its start to its
end node, both included, is alive and lies in the margin guard. -/
def first_Stay {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    (R : LegRun l n Ωs) (p : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  ∀ j ≤ R.ret (p + 1) - R.ret p, ((R.leg p).st ω j).1 = true ∧
    ((R.leg p).st ω j).2 ∈ innerGuard (R.leg p) ω (R.ret p + j)

open scoped Classical in
/-- §33.7 on one run, from the inputs fixed before the run: outside conditional probability
`V^{−76}` on the warm entrance, no leg `p < J` reached before the joint stop leaves the margin
guard while the earlier legs stay in it and the estimates of §18.2 [re:uniform] hold at the returns
`1, …, p`. The inputs are the node comparisons of §6.1.3, the entries of the legs at the returns,
the exit bound of one leg, the field envelope (10.26), the comparison along the legs at one stop,
the step at a return, (18.4) [re:masses], (6.1), line 2 of (6.23) and the one-step bound. -/
theorem first_exitRun (gp : GuardPar) (c H KV : ℝ) (hgp : gp = ⟨1 / 8, c, H, KV, c⟩)
    (hc1 : 1 ≤ c)
    (aH κm κp ρ₀ cK D qin εi Kf Cm ym b B : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) (hD : 81 ≤ D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2)
    (hqin : 0 ≤ qin ∧ qin ≤ 1 / 32) (hlow : 0 ∈ low ∧ 60 ∈ low) (hym : 1 ≤ ym) (Cmp : ℝ)
    (hCm : Cm ≤ Cmp) (mlo' mhi' mhi b' B' Cε : ℝ) (hmhi' : mhi' ≤ mhi)
    (hmhi : (Cmp + 1 / 4) ^ 2 * (κp + 1) ^ 2 ≤ mhi) (hKV : 144 * mhi ≤ KV)
    (W : Finset ℝ) (hW1 : (1 : ℝ) ∈ W)
    (hWpos : ∀ w ∈ W, 0 < w) (RsF e0F η0F Λ0F Rst : ℝ → ℝ) (hRsF : ∀ w, 0 < w → 1 ≤ RsF w)
    (hRstd : Rst = fun w => max (RsF w) 1)
    (hNCF : ∀ w : ℝ, 0 < w → ∀ (l : ℕ) [NeZero l] (T : Spatial.Track l) (m η Λ e : ℝ)
      (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → (∀ j < k, T.s j < T.s (j + 1)) → (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp (9 / 32 * (min ρ₀ κm) ^ 2) (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) b B
        (K 0) (K 60) k → 0 ≤ η → η ≤ η0F w → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ0F w → T.Returns m κm κp 1 Λ lam k → 0 ≤ e → e ≤ e0F w →
      T.CompareHyp e k →
      ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G : Spatial.CellGrid l,
          G.Comparable κm κp (ellOf d) →
          LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w})
    (Cinit : ℝ) (Cj : ℕ → ℝ)
    (Hc : ℕ → ℝ) (hHc : ∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) (Dj : ℕ → ℝ → ℝ)
    (Hp0 Hp60 : ℝ) (Hp : ℕ → ℝ) (hHpv0 : Hp 0 = Hp0) (hHpv60 : Hp 60 = Hp60) (hHp0 : 0 ≤ Hp0)
    (hHp60 : 0 ≤ Hp60)
    (hHp60D : max (Dj 60 (Hc 0 + Hp0)) 0 * Hp0 / Hc 0 ≤ Hp60)
    (hSc : 8 * max 1 (Hc 0 + Hp 0 + (Hc 60 + Hp 60)) ≤ c)
    (hSc2 : 2 * (2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) *
      Real.sqrt (KV / 2 * (2 * max 1 (Hc 0 + Hp 0 + (Hc 60 + Hp 60))))) ≤ c)
    (m' : ℕ) (δn Hn : ℝ)
    (S : ℕ → ℝ) (τ αret : ℝ) (hτ0 : 0 < τ) (hτ4 : τ ≤ 1 / 40000) (hα0 : 0 < αret)
    (hα1 : αret ≤ τ / 10 ^ 5) (C1 Rs Clog CX : ℝ) (hC1a : 834 ≤ C1) (hCX : 0 < CX)
    (hC1X : 100 * (CX + 1) ^ 2 ≤ C1) (hC1f : 100 * (max εi 0 + Real.log (max Kf 1)) ≤ C1)
    (hC1g : max (4000 * max cK 1) (max Clog (4 * Real.log κp)) ≤ C1) (hRs2 : 2 ≤ Rs)
    (Ck H120p δk lamOp lamA A0 An Ap Ak Ce Cin : ℝ)
    (hH120D : max (Dj 120 (Hc 0 + Hp0)) 0 * Hp0 / Hc 0 ≤ H120p) (hA0 : 1 ≤ A0) (hAp : 0 ≤ Ap)
    (hlamA : 0 ≤ lamA) (hAH : A0 + Ap + 1 ≤ H) (hCe : 0 < Ce)
    (e₀ η₀ Λ₀ : ℝ) (he₀ : 0 < e₀) (hη₀ : 0 < η₀) (hΛ₀ : 0 < Λ₀) (he₀w : ∀ w ∈ W, e₀ ≤ e0F w)
    (hη₀w : ∀ w ∈ W, η₀ ≤ η0F w) (hΛ₀w : ∀ w ∈ W, Λ₀ ≤ Λ0F w) (Crs srs m₀rs : ℝ)
    (hCrs : 0 < Crs)
    (hStep :
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ T : ℝ) (Z : Site l → ℝ)
        (cg : Spatial.CellGrid l) (N r : ℕ) (Δ : ℕ → Matrix (Site l) (Site l) ℂ)
        (F : ℕ → Finset (Site l)) (acc : ℕ → Prop) (m : ℂ) (ρb : ℝ),
        RealSym H0 → 0 < γ → γ ≤ 1 → m₀rs ≤ 1 / γ →
        Clog * Real.log (Real.exp 1 * (1 / γ)) ≤ T → T ≤ pVol l / 100 → pVol l ≤ 1 / γ →
        2 * (r : ℝ) * γ ≤ srs → 2 * (Crs * (2 * (r : ℝ) * γ)) ≤ 1 - gp.q →
        κp * Spatial.ellAt (1 / γ) T ≤ Real.exp T →
        Real.exp (-(1 / 200 * T)) * ((1 / γ) ^ max cK 1 + ((1 / γ) ^ max cK 1) ^ 2 *
            Real.exp (5 * τ * T)) ^ 2 *
          ((1 / γ) ^ max cK 1 * Real.exp (αret * T) + Real.exp (-(1 / 200 * T))) ≤ 1 →
        1 ≤ (min ρ₀ κm) * Spatial.ellAt (1 / γ) T → Spatial.ellAt (1 / γ) T ≤ l →
        HopRange H0 ((1 / γ) ^ cK) →
        (∀ c < N, OrdComp (Δ c) (F c) r ((1 / γ) ^ cK)) →
        (∀ c c', c < N → c' < N → c ≠ c' → Separated (F c) (F c') T) →
        (∀ c < N, (acc c ↔ ∀ x, InverseTests (stateData' H0 E γ (Z, T)) (Δ c) (F c) x
          (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))))) →
        cg.Comparable κm κp (Spatial.ellAt (1 / γ) T) → ym ≤ m.im → ‖m‖ ≤ Cmp →
        UnifGood (stateData' H0 E γ (Z, T)) cg N Δ αret T gp.q Hn An (4 * m') (m' + 10) S m ρb
          (1 / 4) →
        EmpErr (stateData' H0 E γ (Z, T)) m (min ρ₀ κm) (1 / 4) →
        (uniform_cycGrid cg κm κp (Spatial.ellAt (1 / γ) T)).ReturnHyp
            (Spatial.SpatialData.ofResp (stateData' H0 E γ (Z, T)))
            (Spatial.SpatialData.ofResp
              (stateData' (H0 + ∑ c ∈ (Finset.range N).filter acc, Δ c) E γ (Z, T)))
            (Crs * (2 * (r : ℝ) * γ)) ∧
          ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), (min ρ₀ κm) * ellOf (stateData' H0 E γ (Z, T)) ≤ Rr →
            Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr,
              ‖(stateData' (H0 + ∑ c ∈ (Finset.range N).filter acc, Δ c) E γ (Z, T)).ν a -
                (stateData' H0 E γ (Z, T)).ν a‖ ^ 2) ≤ Crs * (2 * (r : ℝ) * γ) * Rr)
    (CsM cvol cvM cvX cvE CMd CsG CG CM m₀c m₀ : ℝ) (hCsM : 0 < CsM) (hCMd : 0 < CMd)
    (hCsG : 0 < CsG) (hCG : 0 < CG) (hCM : 0 < CM) (hm₀rs : m₀rs ≤ m₀) (hm₀c : m₀c ≤ m₀)
    (hcvM : cvol ≤ cvM) (hcvX : cvol ≤ cvX) (hcvE : cvol ≤ cvE)
    (gap u cp δj a0 : ℝ) (hgapd : gap = 1 / 16)
    (hud : u = min (min (min (1 / 2) (min ρ₀ κm)) (min cvol (1 / (|m₀| + 1))))
      (min (min (1 / (16 * CsM)) (η₀ / (4 * CMd)))
        (min (gap / (3 * (CsG * gp.J + 1))) (gap / (3 * (CG + 1))))))
    (hu0 : 0 < u) (hcpu : cp ≤ u ^ 2) (hcpK : cp ≤ 1 / max Kf 1)
    (hcpe : cp ≤ (e₀ / (3 * CM)) ^ 2) (hcp1 : cp ≤ 1 / 32)
    (hδjM : δj ≤ 1 / (16 * CsM)) (hδjΛ : δj ≤ Λ₀ / (2 * Crs))
    (hδje : δj ≤ e₀ / (3 * CM) / (2 * Crs))
    (hδjg : δj ≤ gap / (3 * (2 * Ce + 1))) (ha0s : a0 ≤ srs / 2)
    (ha0q : a0 ≤ (1 - gp.q) / (4 * Crs)) (AF NX NE NC NM ND NG NO N0 : ℝ) (hAF0 : 0 ≤ AF)
    (hNX : NX ≤ N0) (hNE : NE ≤ N0) (hNC : NC ≤ N0) (hNM : NM ≤ N0) (hND : ND ≤ N0)
    (hNG : NG ≤ N0)
    (hNO : NO ≤ N0) (hN5 : 5 ≤ N0) (hNη : 4 / η₀ ≤ N0)
    (E1 :
      ∀ AF N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (R : LegRun l n Ωs)
        (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
        (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs)),
        R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) →
        (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK)) →
        (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) → T 0 = tw → C1 * (1 + tw) ≤ T 1 →
        (∀ i, 1 ≤ i → i < R.J → Rs * T i ≤ T (i + 1)) → Real.log (1 / (R.leg 0).γ) ≤ tw →
        T R.J ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
        pVol l * (R.leg 0).γ ≤ cp →
        (∀ i, ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0) →
        (∀ i c ω, c < R.nc i →
          OrdComp (R.comp i c ω) (R.supp i c ω) (rk i) ((1 / (R.leg 0).γ) ^ cK)) →
        (∀ i c c' ω, c < R.nc i → c' < R.nc i → c ≠ c' →
          Separated (R.supp i c ω) (R.supp i c' ω) (T (i + 1))) →
        (∀ i c ω, c < R.nc i → (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
          (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T (i + 1)))
            (Real.exp (-(2 * τ * T (i + 1)))))) →
        (∀ i, (cg i).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T i))) →
        (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
            low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' (max Ck 0) G0 ∧
          ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
        (∀ ω ∈ A, ∀ env : ℝ, Kf * Real.exp (εi * tw) ≤ env →
          LegStart ((R.leg 0).dat ω 0) (R.leg 0).γ tw m' δk δn Cinit A0 Ap lamA lamOp 6 Hc Hp
            H120p Cin env ((2 + max εi 0) * tw + Real.log (2 * max Kf 1))
            (max εi 0 * tw + Real.log (max Kf 1))) ∧
        ∀ ω ∈ A, ∀ i ∈ Finset.Icc 1 R.J, RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i →
          LegTransfer (R.datAt ω (i - 1) (R.ret i)) ((R.leg i).dat ω 0) κm κp m' Ce
              (2 * (rk (i - 1) : ℝ) * (R.leg 0).γ) (min ρ₀ κm) τ (T i)
              (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ∧
            ∀ env : ℝ, Real.exp (7 * τ * T i) ≤ env →
              LegStart ((R.leg i).dat ω 0) (R.leg 0).γ (T i) m' δk δn Cinit A0 Ap lamA lamOp 6 Hc
                Hp H120p Cin env ((2 + 7 * τ) * T i + Real.log 2) (7 * τ * T i))
    (LE :
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng i : ℝ)
        (N : ℕ) (Gs : ℕ → Spatial.CellGrid l) (env : ℕ → ℝ)
        (Trk : ℕ → GridSpace (Site l) n Ωs → Prop) (A : Set (GridSpace (Site l) n Ωs)),
        RunHyps r gp aH Ng NX AF D → pVol l ≤ cvX / r.γ → r.k₀ + N ≤ n →
        r.t N ≤ pVol l / 100 → 1 / r.γ ≤ l → r.t 0 = i → Real.log (1 / r.γ) ≤ i →
        (∀ j, (Gs j).Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) (r.t j)) ∧
          ∀ I, IsRect (cellSet (Gs j) I)) →
        (∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) i s →
          Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) i s) →
        (∀ j ≤ N, env j ≤ (l : ℝ) ^ 2 / 4) → MeasurableSet[gridPast r.k₀] A →
        (∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Trk j ω}) →
        (∀ ω ∈ A, (r.st ω 0).2 ∈ r.guard ω r.k₀ ∧
          NodeTests (legSched m' δk δn Cinit i A0 Ap lamA lamOp) (r.dat ω 0) i i (Gs 0) 6
            {0, 60, 120} Hc (Function.update Hp 120 H120p) (env 0) ∧
          (∀ j ∈ ({0, 60, 120} : Finset ℕ),
            (r.dat ω 0).J j ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) i i / 4) ∧
          (∀ mm ∈ ({m', 4 * m'} : Finset ℕ),
            (legSched m' δk δn Cinit i A0 Ap lamA lamOp).dw mm i ^ (4 * mm) *
              (r.dat ω 0).J (2 * mm) ≤ 1 / 10 ^ 12) ∧
          InitCells (legSched m' δk δn Cinit i A0 Ap lamA lamOp) (r.dat ω 0) i (Gs 0) Cin) →
        (∀ ω, ∀ j ≤ N, Trk j ω → (r.st ω j).1 = true →
          OpNormLe (analyticQ (r.dat ω j).G (r.dat ω j).β) (3 / 32) ∧
          (∀ G' : Spatial.CellGrid l,
            G'.Comparable κm κp (Spatial.ellAt (1 / r.γ) (r.t j)) →
            ∀ I, G'.cellMass (r.dat ω j).mass I ≤ mhi) ∧
          ((r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
            LegComp (r.dat ω j) (Spatial.ellAt (1 / r.γ) (r.t j)) (Gs j) κm κp mlo' mhi b' B' Cε Rst
              W ∧ ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ env j)) →
        gridMeasure P (A ∩ {ω | ∃ j ≤ N, (∀ i ≤ j, Trk i ω) ∧
          ¬ ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ innerGuard r ω (r.k₀ + j))}) ≤
          ENNReal.ofReal (2 * ((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P A)
    (EV :
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
        (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ) (i' : ℝ) (A : Set (GridSpace (Site l) n Ωs)),
        RunHyps r gp aH Ng NE AF D → pVol l ≤ cvE / r.γ → r.IsStop τ → r.AliveBefore τ →
        MeasurableSet[gridPast (r.k₀ + j')] A →
        (∀ ω ∈ A, j' < τ ω ∧
          ∀ x, max ‖(r.dat ω j').ν x‖ (1 / (r.dat ω j').y x) ≤ Real.exp i') →
        CondFail l (gridMeasure P) A {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧
          ¬ EnvLe (r.dat ω j)
            (i' + CX * (Real.sqrt (1 + (r.t j - r.t j')) + (r.t j - r.t j') * Real.sqrt r.γ))
            (CX * (1 + Real.log (2 + (r.t j - r.t j'))))} D)
    (SC :
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
        (Ng η Λ : ℝ) (Gr : ℕ → Spatial.CellGrid l) (lam : ℕ → GridSpace (Site l) n Ωs → ℝ)
        (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
        R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng NC AF D) → m₀c ≤ 1 / (R.leg 0).γ →
        0 ≤ η → η ≤ η₀ → 0 ≤ Λ → Λ ≤ Λ₀ →
        (∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | τ ω ≤ j}) → (∀ ω, R.ret 0 + τ ω ≤ n) →
        (∀ ω, R.ret 0 + τ ω ≤ R.ret (R.J + 1)) →
        (∀ ω j, j < τ ω → R.ActAt ω j) →
        (∀ j, Measurable[gridPast (R.ret 0 + j)] (lam j)) →
        MeasurableSet[gridPast (R.ret 0)] A →
        (∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).BasicHyp
          (1 / (R.leg 0).γ) κm κp (9 / 32 * (min ρ₀ κm) ^ 2)
          (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0) (K 60) (τ ω)) →
        (∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).MassDrift η (τ ω)) →
        (∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).Returns
          (1 / (R.leg 0).γ) κm κp 1 Λ (fun j => lam j ω) (τ ω)) →
        CondFail l (gridMeasure P) A {ω | ¬ (R.legTrack Gr ω).CompareHyp
          (CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ)) (τ ω)} D)
    (MR :
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
        (Ng e₀ : ℝ) (m : ℂ) (rk : ℕ → ℕ) (Gj : ℕ → Set (GridSpace (Site l) n Ωs))
        (A : Set (GridSpace (Site l) n Ωs)),
        R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng NM AF D) → pVol l ≤ cvM / (R.leg 0).γ →
        (∀ i, MeasurableSet[gridPast (R.ret (i + 1))] (Gj i)) →
        (∀ i, ∀ ω ∈ Gj i, ∀ (x₀ y₀ : ZMod l) (Rr : ℕ),
          (min ρ₀ κm) * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
          Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
            (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ (2 * Ce) * ((rk i : ℝ) * (R.leg 0).γ) * Rr) →
        MeasurableSet[gridPast (R.ret 0)] A →
        (∀ ω ∈ A, ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ e₀) →
        CondFail l (gridMeasure P) A {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
          (∀ i' < i, ω ∈ Gj i') ∧ R.AliveTo ω i j ∧
          ¬ EmpErr (R.datAt ω i j) m (min ρ₀ κm) (e₀ + CsM * (Real.sqrt (pVol l * (R.leg 0).γ) +
            (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ))} D)
    (MD :
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
        (Ng : ℝ) (Gr : ℕ → Spatial.CellGrid l) (A : Set (GridSpace (Site l) n Ωs)),
        R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng ND AF D) → (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 →
        MeasurableSet[gridPast (R.ret 0)] A →
        CondFail l (gridMeasure P) A {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
          R.AliveTo ω i j ∧ ¬ (R.legTrack Gr ω).MassDrift
            (CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ)) (j - R.ret 0)} D)
    (GLn :
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
        (Ng : ℝ) (rk : ℕ → ℕ) (Gj : ℕ → Set (GridSpace (Site l) n Ωs))
        (A : Set (GridSpace (Site l) n Ωs)),
        R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng NG AF D) → (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 →
        (∀ i < R.J, 1 ≤ (R.leg (i + 1)).t 0 - (R.leg i).t 0) →
        (∀ i, MeasurableSet[gridPast (R.ret (i + 1))] (Gj i)) →
        (∀ i, ∀ ω ∈ Gj i, OpNormLe (R.legQ ω (i + 1) (R.ret (i + 1)) - R.legQ ω i (R.ret (i + 1)))
          ((2 * Ce) * ((rk i : ℝ) * (R.leg 0).γ))) →
        MeasurableSet[gridPast (R.ret 0)] A →
        (∀ ω ∈ A, OpNormLe (R.legQ ω 0 (R.ret 0)) qin) →
        CondFail l (gridMeasure P) A {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
          (∀ i' < i, ω ∈ Gj i') ∧ R.AliveTo ω i j ∧
          ¬ OpNormLe (R.legQ ω i j)
            (Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0))) * qin +
              (1 - Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0)))) *
                (gp.q ^ 2 + CsG * gp.J * Real.sqrt (R.leg 0).γ) +
              CG * Real.sqrt (pVol l * (R.leg 0).γ) +
              (2 * Ce) * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ)} D)
    (OS :
      ∀ (l : ℕ) [NeZero l] (n : ℕ)
        (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (R : LegRun l n Ωs)
        (gp' : GuardPar) (Ng D : ℝ) (Gr : ℕ → Spatial.CellGrid l) (ω : GridSpace (Site l) n Ωs)
        (j : ℕ),
        R.OK → (∀ i, RunHyps (R.leg i) gp' aH Ng NO AF D) → gp'.q = gp.q → R.ActAt ω j →
        0 ≤ (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ∧
        (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ Ng ^ (-(17 : ℝ)) ∧
        (∀ a, |Real.log (((R.legTrack Gr ω).pre (j + 1)).c a / ((R.legTrack Gr ω).dat j).c a) +
          ((R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j)| ≤ 2 * Ng ^ (-(17 : ℝ))) ∧
        ((R.legTrack Gr ω).dat j).IsMarkov ∧ ((R.legTrack Gr ω).pre (j + 1)).IsMarkov)
    (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
    (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
    (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs))
    (hR : R.OK) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D)
    (hcomp : ∀ i c, Measurable[gridPast (R.ret i)] fun ω => R.comp i c ω)
    (hHop : ∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK))
    (hT : ∀ i, T i = gridTime (R.leg 0).g (R.ret i)) (hT0 : T 0 = tw)
    (hT1 : C1 * (1 + tw) ≤ T 1) (hRsT : ∀ i, 1 ≤ i → i < R.J → Rs * T i ≤ T (i + 1))
    (hlog : Real.log (1 / (R.leg 0).γ) ≤ tw) (hTJ : T R.J ≤ pVol l / 100)
    (hγl : 1 / (R.leg 0).γ ≤ l) (hcpγ : pVol l * (R.leg 0).γ ≤ cp)
    (hδjγ : (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ ≤ δj)
    (ha0γ : ∀ i, ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0)
    (hord : ∀ i c ω, c < R.nc i →
      OrdComp (R.comp i c ω) (R.supp i c ω) (rk i) ((1 / (R.leg 0).γ) ^ cK))
    (hsep : ∀ i c c' ω, c < R.nc i → c' < R.nc i → c ≠ c' →
      Separated (R.supp i c ω) (R.supp i c' ω) (T (i + 1)))
    (hacc : ∀ i c ω, c < R.nc i → (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
      (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T (i + 1)))
        (Real.exp (-(2 * τ * T (i + 1))))))
    (hcg : ∀ i, (cg i).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T i)))
    (hJn : R.ret R.J < n) (hAm : MeasurableSet[gridPast (R.ret 0)] A)
    (hent : ∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp
        G0 low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' Ck G0 ∧
      ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) :
    CondFail l (gridMeasure P) A {ω | ∃ p < R.J, R.ret p - R.ret 0 ≤ R.uStop ω ∧
      (∀ p' < p, first_Stay R p' ω) ∧
      (∀ i ∈ Finset.Icc 1 p, RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i) ∧
      ¬ first_Stay R p ω} 76 := by
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  have hret : StrictMono R.ret := hR.1
  obtain ⟨-, hBase, -, -, ⟨hγ0, hγ1, -, hN0Ng, -⟩, -, -⟩ := hH 0
  have hNm : ∀ {N : ℝ}, N ≤ N0 → ∀ i, RunHyps (R.leg i) gp aH Ng N AF D := fun h i =>
    first_runHyps_mono (hH i) h
  have hq8 : gp.q = 1 / 8 := by rw [hgp]
  have hq1 : gp.q < 1 := by rw [hq8]; norm_num
  have hJ1 : 1 ≤ gp.J := by rw [hgp]; exact hc1
  have hgap0 : 0 < gap := by rw [hgapd]; norm_num
  have hρ₁0 : 0 < min ρ₀ κm := lt_min hρ.1 hκ0
  have hρ₁κ : min ρ₀ κm ≤ κm := min_le_right _ _
  obtain ⟨hp1, hγh, h2γ, hργ, hm₀, hvolc₀, hvol1, hl2, hKfγ, hsqγ, hpγu, hsq, huM, huD, huG1,
    huG2⟩ := first_scal l hγ0 hcpγ hcpu hcpK hud hu0 hγl
  have hvolc : ∀ {x : ℝ}, cvol ≤ x → pVol l ≤ x / (R.leg 0).γ := fun h =>
    hvolc₀.trans (div_le_div_of_nonneg_right h hγ0.le)
  -- the times
  have hL0 : 0 ≤ Real.log (1 / (R.leg 0).γ) := Real.log_nonneg (by linarith only [h2γ])
  have htw0 : 0 ≤ tw := hL0.trans hlog
  have hC10 : 0 ≤ C1 := by linarith only [hC1a]
  have htwT : 1 + tw ≤ T 1 := by nlinarith only [hT1, hC1a, htw0]
  have hT1C : C1 ≤ T 1 := (le_mul_of_one_le_right hC10 (by linarith only [htw0])).trans hT1
  have hT1pos : 0 < T 1 := by linarith only [hT1C, hC1a]
  obtain ⟨hTA, hTB⟩ := first_grow T R.J Rs hRs2 hT1pos hRsT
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
  have hl1 : (1 : ℝ) ≤ l := by linarith only [hJl, (Nat.cast_nonneg R.J : (0 : ℝ) ≤ R.J)]
  have hJl2 : (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 := hJl.trans (by nlinarith only [hl1])
  have hlogJ : Real.log (1 / (R.leg 0).γ) ≤ gridTime (R.leg 0).g (R.ret R.J) := by
    rw [← hT R.J]
    rcases Nat.eq_zero_or_pos R.J with hJ0 | hJ0
    · rw [hJ0, hT0]
      exact hlog
    · have h := (hTle R.J hJ0 le_rfl).1
      linarith only [h, hlog, htwT]
  have hTJ' : gridTime (R.leg 0).g (R.ret R.J) ≤ pVol l / 100 := by
    rw [← hT R.J]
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
  have hγl0 : ∀ i, (R.leg i).γ = (R.leg 0).γ := fun i => (hR.2.2.1 i).2.1
  have hent' : ∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cmp ym m ρ₀
      (1 / 8) b B κm κp G0 low K ∧ ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8 := by
    intro ω hω
    obtain ⟨⟨h1, h2, ⟨h3, h4, h5⟩, h6⟩, -, h7⟩ := hent ω hω
    exact ⟨⟨h1, h2, ⟨h3.trans hCm, h4, h5⟩, h6⟩, h7⟩
  have hentE : ∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B
      κm κp G0 low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' (max Ck 0) G0 ∧
      ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8 := by
    intro ω hω
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hent ω hω
    have hh : 0 < (R.datAt ω 0 (R.ret 0)).h := first_dat_h (R.leg 0) hγ0 ω _
    exact ⟨h1, ⟨h2.trans (le_max_left _ _), continuationTheoremSteps_cellWeighted_mono h3
      (le_max_left _ _) fun a => mul_nonneg hh.le (sq_nonneg _)⟩, h4⟩
  -- `uniform_legEntries` on this run
  obtain ⟨hE1a, hE1b⟩ := E1 AF N0 l n Ωs R Ng tw T rk cg G0 m A hR hH hHop hT hT0 hT1 hRsT hlog
    hTJ hγl hcpγ ha0γ hord hsep hacc hcg hentE
  -- the events `G_j`: the warm entrance and the common event at the return `j + 1 ≤ J`
  obtain ⟨Gj, hGjd⟩ : ∃ Gj : ℕ → Set (GridSpace (Site l) n Ωs), Gj = fun i =>
      if i < R.J then A ∩ {ω | RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm (i + 1)} else ∅ :=
    ⟨_, rfl⟩
  have hGjm : ∀ i, MeasurableSet[gridPast (R.ret (i + 1))] (Gj i) := by
    intro i
    rw [hGjd]
    dsimp only
    split_ifs
    · exact (gridPast_mono (hret.monotone (Nat.zero_le _)) _ hAm).inter
        (first_retGood_meas R hR gp aH Ng N0 AF D hH hcomp cg T αret gp.q Hn An m' S m ρ₀ κm
          (i + 1))
    · exact @MeasurableSet.empty _ (gridPast (R.ret (i + 1)))
  have hGjmem : ∀ i ω, ω ∈ Gj i ↔
      i < R.J ∧ ω ∈ A ∧ RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm (i + 1) := by
    intro i ω
    rw [hGjd]
    dsimp only
    split_ifs with h
    · simp only [h, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq]
    · simp only [h, false_and, Set.mem_empty_iff_false]
  -- the jumps at the returns, from the transfers of `uniform_legEntries`
  have hLT : ∀ i ω, ω ∈ Gj i →
      OpNormLe (R.legQ ω (i + 1) (R.ret (i + 1)) - R.legQ ω i (R.ret (i + 1)))
        (2 * Ce * ((rk i : ℝ) * (R.leg 0).γ)) ∧
      ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), min ρ₀ κm * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
        Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
          (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ 2 * Ce * ((rk i : ℝ) * (R.leg 0).γ) * Rr := by
    intro i ω hω
    obtain ⟨hi, hωA, hRG⟩ := (hGjmem i ω).1 hω
    obtain ⟨cg', -, -, -, -, hQ, -, -, hν, -⟩ :=
      (hE1b ω hωA (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hRG).1
    have hds : (R.leg (i + 1)).dat ω 0 = R.datAt ω (i + 1) (R.ret (i + 1)) := by
      unfold LegRun.datAt
      rw [Nat.sub_self]
    simp only [Nat.add_sub_cancel] at hQ hν
    rw [hds] at hQ hν
    have e : Ce * (2 * (rk i : ℝ) * (R.leg 0).γ) = 2 * Ce * ((rk i : ℝ) * (R.leg 0).γ) := by
      ring
    rw [e] at hQ hν
    exact ⟨hQ, hν⟩
  -- the global failure events: (18.4), (6.1), line 2 of (6.23)
  have hMRr := MR l n Ωs P R Ng (1 / 8) m rk Gj A hR (hNm hNM) (hvolc hcvM) hGjm
    (fun i ω hω => (hLT i ω hω).2) hAm (fun ω hω => (hent ω hω).2.2)
  have hMDr := MD l n Ωs P R Ng (uniform_legGrid R cg κm κp) A hR (hNm hND) hJl2 hAm
  have hgapt : ∀ i < R.J, 1 ≤ (R.leg (i + 1)).t 0 - (R.leg i).t 0 := by
    intro i hi
    rw [first_leg_t R hR, first_leg_t R hR]
    simp only [Nat.add_zero]
    rw [← hT, ← hT]
    exact hgap1 i hi
  have hGLr := GLn l n Ωs P R Ng rk Gj A hR (hNm hNG) hJl2 hgapt hGjm (fun i ω hω => (hLT i ω hω).1)
    hAm (fun ω hω => (hent ω hω).1.1)
  -- the legs: the entrance `A′_p` of leg `p` and its track predicate
  obtain ⟨Ae, hApd⟩ : ∃ Ae : ℕ → Set (GridSpace (Site l) n Ωs), Ae = fun p =>
      A ∩ ({ω | R.ret p - R.ret 0 ≤ R.uStop ω} ∩
        ⋂ i ∈ Finset.Icc 1 p, {ω | RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i}) :=
    ⟨_, rfl⟩
  have hApA : ∀ p, Ae p ⊆ A := fun p ω hω => by rw [hApd] at hω; exact hω.1
  have hApmem : ∀ p ω, ω ∈ Ae p ↔ ω ∈ A ∧ R.ret p - R.ret 0 ≤ R.uStop ω ∧
      ∀ i ∈ Finset.Icc 1 p, RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i := by
    intro p ω
    rw [hApd]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  have hApm : ∀ p, MeasurableSet[gridPast (R.ret p)] (Ae p) := by
    intro p
    rw [hApd]
    exact (gridPast_mono (hret.monotone (Nat.zero_le _)) _ hAm).inter
      ((uniform_reach_meas R hR gp aH Ng N0 AF D hH p).inter
        (@Finset.measurableSet_biInter _ _ (gridPast (R.ret p)) _ _ fun i hi =>
          gridPast_mono (hret.monotone (Finset.mem_Icc.1 hi).2) _
            (first_retGood_meas R hR gp aH Ng N0 AF D hH hcomp cg T αret gp.q Hn An m' S m ρ₀
              κm i)))
  -- the rates of (18.4), the tolerance of (6.1) and the one-step size `ε = N_g^{−17}`
  have hsum0 : 0 ≤ (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hγ0.le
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
      mul_le_mul_of_nonneg_left (add_le_add (hsq.trans huM) h1) hCsM.le
    have h4 : CsM * (1 / (16 * CsM) + 1 / (16 * CsM)) = 1 / 8 := by field_simp; norm_num
    linarith only [h3, h4]
  have hηd : CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ) ≤ η₀ / 2 := by
    have h3 : CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ) ≤
        CMd * (η₀ / (4 * CMd) + η₀ / (4 * CMd)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hsq.trans huD) (hsqγ.trans (hsq.trans huD)))
        hCMd.le
    have h4 : CMd * (η₀ / (4 * CMd) + η₀ / (4 * CMd)) = η₀ / 2 := by field_simp; ring
    linarith only [h3, h4]
  have hNg5 : 5 ≤ Ng := hN5.trans hN0Ng
  have hNgη : 4 / η₀ ≤ Ng := hNη.trans hN0Ng
  have hNg0 : 0 < Ng := by linarith only [hNg5]
  have hε0 : 0 ≤ Ng ^ (-(17 : ℝ)) := Real.rpow_nonneg hNg0.le _
  have hεinv : Ng ^ (-(17 : ℝ)) ≤ Ng⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hNg5]) (by norm_num)
  have hinv5 : Ng⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hNg5
  have hinvη : Ng⁻¹ ≤ η₀ / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hNg0]
    have := (div_le_iff₀ hη₀).1 hNgη
    linarith only [this]
  have hε3 : 3 * Ng ^ (-(17 : ℝ)) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this, hεinv, hinv5]
  have hε2 : 2 * Ng ^ (-(17 : ℝ)) ≤ η₀ / 2 := by linarith only [hεinv, hinvη]
  -- the errors `λ` of the returns and their sum `Λ ≤ Λ₀`
  obtain ⟨lam, hlamd⟩ : ∃ lam : ℕ → ℝ, lam = fun j =>
      Crs * (2 * (rk (R.legIdx (R.ret 0 + j) - 1) : ℝ) * (R.leg 0).γ) := ⟨_, rfl⟩
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    rw [hlamd]
    exact mul_nonneg hCrs.le (mul_nonneg (by positivity) hγ0.le)
  have hlamj : ∀ i < R.J, lam (R.ret (i + 1) - R.ret 0) =
      Crs * (2 * (rk i : ℝ) * (R.leg 0).γ) := by
    intro i hi
    rw [hlamd]
    dsimp only
    rw [(uniform_legIdx_ret R hret hi).1, Nat.add_sub_cancel]
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = 2 * Crs * ((∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ) :=
    ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛd]; exact mul_nonneg (by positivity) hsum0
  have hΛ : Λ ≤ Λ₀ := by
    rw [hΛd]
    calc 2 * Crs * ((∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ) ≤
          2 * Crs * (Λ₀ / (2 * Crs)) :=
          mul_le_mul_of_nonneg_left (hδjγ.trans hδjΛ) (by positivity)
      _ = Λ₀ := by field_simp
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
  have hGr : ∀ i < R.J, (uniform_legGrid R cg κm κp (R.ret (i + 1) - R.ret 0)).Comparable κm κp
      (Spatial.ellAt (1 / (R.leg 0).γ)
        (gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)))) := by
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
    linarith only [h1, h2, hT1C, hC1a]
  have hΛe : Λ ≤ e₀ / (3 * CM) := by
    rw [hΛd]
    calc 2 * Crs * ((∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ) ≤
          2 * Crs * (e₀ / (3 * CM) / (2 * Crs)) :=
          mul_le_mul_of_nonneg_left (hδjγ.trans hδje) (by positivity)
      _ = e₀ / (3 * CM) := by field_simp
  -- scalar rows of the gap line
  have hJ0 : 0 ≤ gp.J := by linarith only [hJ1]
  have hg48 : gap / 3 ≤ 1 / 48 := by rw [hgapd]; norm_num
  have hga : CsG * gp.J * Real.sqrt (R.leg 0).γ ≤ 1 / 48 :=
    (first_frac (mul_nonneg hCsG.le hJ0) hgap0.le (hsqγ.trans (hsq.trans huG1))).trans hg48
  have hgc : CG * Real.sqrt (pVol l * (R.leg 0).γ) ≤ 1 / 48 :=
    (first_frac hCG.le hgap0.le (hsq.trans huG2)).trans hg48
  have hgd : 2 * Ce * (∑ i' ∈ Finset.range R.J, (rk i' : ℝ)) * (R.leg 0).γ ≤ 1 / 48 := by
    have h := first_frac (by positivity : (0 : ℝ) ≤ 2 * Ce) hgap0.le (hδjγ.trans hδjg)
    rw [← mul_assoc] at h
    exact h.trans hg48
  -- the times of the legs and the start exponents of the envelope
  have hTp : ∀ p < R.J, 0 ≤ T p ∧ T p ≤ pVol l / 100 ∧ T (p + 1) ≤ pVol l / 100 := by
    intro p hp
    have h1 := (hTle (p + 1) (by omega) (by omega))
    have h2 := hgap1 p hp
    refine ⟨?_, by linarith only [h1.2, h2, hTJ], h1.2.trans hTJ⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · rw [hT0]; exact htw0
    · linarith only [(hTle p hp0 hp.le).1, hT1pos]
  have hCp : 0 < R.J → 100 * C1 ≤ pVol l := fun hJ0 => by
    have h1 := (hTle R.J hJ0 le_rfl).1
    linarith only [h1, hT1C, hTJ]
  have hlogKf : 0 ≤ Real.log (max Kf 1) := Real.log_nonneg (le_max_right _ _)
  have hεp : 0 ≤ max εi 0 := le_max_right _ _
  obtain ⟨ie, hied⟩ : ∃ ie : ℕ → ℝ, ie = fun p =>
      if p = 0 then max εi 0 * tw + Real.log (max Kf 1) else 7 * τ * T p := ⟨_, rfl⟩
  have hie : ∀ p < R.J, ie p ≤ pVol l / 100 := by
    intro p hp
    rw [hied]
    dsimp only
    split_ifs with h0
    · have h1 := (hTle 1 le_rfl (by omega)).2.trans hTJ
      nlinarith only [h1, hT1, hC1f, htw0, hlogKf, hεp]
    · nlinarith only [(hTp p hp).1, (hTp p hp).2.1, hτ4, hτ0]
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hienv : ∀ p < R.J, Real.exp (ie p) ≤ (l : ℝ) ^ 2 / 4 := by
    intro p hp
    have h1 := hie p hp
    have h2 := hCp (by omega)
    rw [← Real.exp_log (show 0 < (l : ℝ) ^ 2 / 4 by positivity)]
    apply Real.exp_le_exp.2
    rw [Real.log_div hV0.ne' (by norm_num), show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul two_ne_zero two_ne_zero]
    have h3 : pVol l = 1 + Real.log ((l : ℝ) ^ 2) := rfl
    have := Real.log_two_lt_d9
    linarith only [h1, h2, h3, this, hC1a]
  have hLS : ∀ p < R.J, ∀ ω ∈ Ae p, ∃ ic, LegStart ((R.leg p).dat ω 0) (R.leg 0).γ (T p) m' δk δn
      Cinit A0 Ap lamA lamOp 6 Hc Hp H120p Cin ((l : ℝ) ^ 2 / 4) ic (ie p) := by
    intro p hp ω hω
    obtain ⟨hωA, -, hRG⟩ := (hApmem p ω).1 hω
    have h1 := hienv p hp
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · refine ⟨(2 + max εi 0) * tw + Real.log (2 * max Kf 1), ?_⟩
      have e : ie 0 = max εi 0 * tw + Real.log (max Kf 1) := by rw [hied]; simp
      rw [e] at h1 ⊢
      rw [hT0]
      refine hE1a ω hωA _ (le_trans ?_ h1)
      rw [Real.exp_add, Real.exp_log (by positivity), mul_comm (Real.exp _)]
      exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (le_max_left _ _) htw0)) (Real.exp_pos _).le (by positivity)
    · refine ⟨(2 + 7 * τ) * T p + Real.log 2, ?_⟩
      have e : ie p = 7 * τ * T p := by rw [hied]; simp [hp0.ne']
      rw [e] at h1 ⊢
      exact (hE1b ω hωA p (Finset.mem_Icc.2 ⟨hp0, hp.le⟩)
        (hRG p (Finset.mem_Icc.2 ⟨hp0, le_rfl⟩))).2 _ h1
  -- the sizes at a leg, the guard and the margin guard
  have hγp : ∀ p {x : ℝ}, cvol ≤ x → pVol l ≤ x / (R.leg p).γ := fun p x hx => by
    rw [hγl0 p]; exact hvolc hx
  have hℓl : ∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p,
      (R.leg p).t j ≤ pVol l / 100 ∧ 0 ≤ (R.leg p).t j - (R.leg p).t 0 ∧
        Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) ≤ l := by
    intro p hp j hj
    have h1 := hTle R.J (by omega) le_rfl
    have h2 : (R.leg p).t j ≤ T R.J := by
      rw [first_leg_t R hR, hT R.J]
      have := hret (Nat.lt_add_one p)
      have := hret.monotone (show p + 1 ≤ R.J by omega)
      exact chain_time_mono _ (by omega)
    have h3 := (first_retRows l (R.leg 0).γ tw (T R.J) C1 Clog κp cK τ αret hγ0 hγ1 hlog
      hC1g (hT1.trans h1.1) hTJ hl2 hκp hτ0 hτ4 hα0 hα1).2.2.2
    refine ⟨h2.trans hTJ, sub_nonneg.2 (chain_time_mono _ (by omega)), le_trans ?_ h3⟩
    unfold Spatial.ellAt
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [h2])) (by positivity)
  have hgpi : ∀ p, (R.leg p).gp = ⟨1 / 8, c, H, KV, c⟩ := fun p => (hH p).1.trans hgp
  have hmhi0 : 0 ≤ mhi := (by positivity : (0 : ℝ) ≤ (Cmp + 1 / 4) ^ 2 * (κp + 1) ^ 2).trans hmhi
  have hGsub : ∀ p ω k', innerGuard (R.leg p) ω k' ⊆ (R.leg p).guard ω k' := fun p ω k' =>
    innerGuard_subset (R.leg p) (hH p).2.1.2 (by rw [hγl0 p]; exact hγ0)
      (by rw [hgpi]; norm_num) (by rw [hgpi]; change 0 ≤ c; linarith only [hc1])
      (by rw [hgpi]; change 1 ≤ H; linarith only [hAH, hA0, hAp])
      (by rw [hgpi]; change 0 ≤ KV; linarith only [hKV, hmhi0])
      (by rw [hgpi]; change 0 ≤ c; linarith only [hc1]) ω k'
  -- the events of the legs: the tracked bounds, the exit and the envelope
  obtain ⟨Trk, hTrkd⟩ : ∃ Trk : ℕ → ℕ → GridSpace (Site l) n Ωs → Prop,
      Trk = first_Trk R κm κp mlo' mhi b' B' Cε ((l : ℝ) ^ 2 / 4) Rst W := ⟨_, rfl⟩
  obtain ⟨Gd, hGdd⟩ : ∃ Gd : ℕ → ℕ → GridSpace (Site l) n Ωs → Prop, Gd = fun p j ω =>
      ((R.leg p).st ω j).1 = true ∧
        ((R.leg p).st ω j).2 ∈ (R.leg p).guard ω ((R.leg p).k₀ + j) := ⟨_, rfl⟩
  obtain ⟨Xp, hXpd⟩ : ∃ Xp : ℕ → Set (GridSpace (Site l) n Ωs), Xp = fun p =>
      {ω | ∃ j ≤ R.ret (p + 1) - R.ret p, (∀ i ≤ j, Trk p i ω) ∧
        ¬ (((R.leg p).st ω j).1 = true ∧
          ((R.leg p).st ω j).2 ∈ innerGuard (R.leg p) ω ((R.leg p).k₀ + j))} := ⟨_, rfl⟩
  obtain ⟨τe, hτed⟩ : ∃ τe : ℕ → GridSpace (Site l) n Ωs → ℕ, τe = fun p =>
      firstBad (fun j ω => ¬ Gd p j ω) (R.ret (p + 1) - R.ret p + 1) := ⟨_, rfl⟩
  obtain ⟨En, hEnd⟩ : ∃ En : ℕ → Set (GridSpace (Site l) n Ωs), En = fun p =>
      {ω | ∃ j, 0 ≤ j ∧ j < τe p ω ∧ ¬ EnvLe ((R.leg p).dat ω j)
        (ie p + CX * (Real.sqrt (1 + ((R.leg p).t j - (R.leg p).t 0)) +
          ((R.leg p).t j - (R.leg p).t 0) * Real.sqrt (R.leg p).γ))
        (CX * (1 + Real.log (2 + ((R.leg p).t j - (R.leg p).t 0))))} := ⟨_, rfl⟩
  obtain ⟨As, hAsd⟩ : ∃ As : ℕ → Set (GridSpace (Site l) n Ωs), As = fun p =>
      Ae p ∩ {ω | Gd p 0 ω} := ⟨_, rfl⟩
  have hGdm : ∀ p j, MeasurableSet[gridPast ((R.leg p).k₀ + j)] {ω | Gd p j ω} := fun p j => by
    rw [hGdd]
    exact unifLegGood_aliveGuard_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  have hAsm : ∀ p, MeasurableSet[gridPast (R.ret p)] (As p) := fun p => by
    rw [hAsd]
    have h := hGdm p 0
    rw [hR.2.1 p, Nat.add_zero] at h
    exact (hApm p).inter h
  have hτelt : ∀ p ω j, j < τe p ω → Gd p j ω := by
    intro p ω j hj
    by_contra hc'
    have h1 : τe p ω ≤ R.ret (p + 1) - R.ret p + 1 := by rw [hτed]; exact firstBad_le _ _ _
    refine absurd ?_ (not_le.2 hj)
    rw [hτed]
    exact (firstBad_le_iff _ _ ω j).2 (Or.inr ⟨j, le_rfl, by omega, hc'⟩)
  have hltτe : ∀ p ω j, j ≤ R.ret (p + 1) - R.ret p → (∀ i ≤ j, Gd p i ω) → j < τe p ω := by
    intro p ω j hj h
    by_contra hc'
    rw [hτed] at hc'
    rcases (firstBad_le_iff _ _ ω j).1 (not_lt.1 hc') with h1 | ⟨i, hi, -, hb'⟩
    · omega
    · exact hb' (h i hi)
  -- the exit bound of each leg
  have hXb : ∀ p < R.J, gridMeasure P (As p ∩ Xp p) ≤
      ENNReal.ofReal (2 * ((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P (As p) := by
    intro p hp
    have ht0 : (R.leg p).t 0 = T p := by rw [first_leg_t R hR, hT p, Nat.add_zero]
    have hℓ1 : ∀ j, 1 ≤ Spatial.ellAt (1 / (R.leg p).γ) ((R.leg p).t j) := fun j =>
      i9_ell_one (by rw [hγl0 p]; exact hγ0) (by rw [hγl0 p]; exact hγ1) (chain_time_nonneg _ _)
    choose Gs hGs using fun j => highImprove_grid l _ (hℓ1 j)
    have hpp := hret (Nat.lt_add_one p)
    have hpJ := hret.monotone (show p + 1 ≤ R.J by omega)
    have hDj : ∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) (T p) s →
        Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) (T p) s := by
      intro j hj s hlt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · refine first_row_ceil (hHc 0 (by simp)) (hHc 60 (by simp)) ?_ hlt
        rw [Function.update_of_ne (by norm_num), hHpv60, hHpv0]
        exact hHp60D
      · refine first_row_ceil (hHc 0 (by simp)) (hHc 120 (by simp)) ?_ hlt
        rw [Function.update_self, hHpv0]
        exact hH120D
    have h := LE l n Ωs P (R.leg p) Ng (T p) (R.ret (p + 1) - R.ret p) Gs
      (fun _ => (l : ℝ) ^ 2 / 4) (Trk p) (As p) (hNm hNX p) (hγp p hcvX)
      (by rw [hR.2.1 p]; omega) (hℓl p hp _ le_rfl).1 (by rw [hγl0 p]; exact hγl) ht0
      (by
        obtain h | ⟨ω, hω⟩ := Set.eq_empty_or_nonempty (Ae p)
        · rw [hγl0 p]
          rcases Nat.eq_zero_or_pos p with rfl | hp0
          · rw [hT0]; exact hlog
          · linarith only [(hTle p hp0 hp.le).1, htwT, hlog]
        · rw [hγl0 p]
          exact (hLS p hp ω hω).choose_spec.2.1)
      hGs hDj (fun _ _ => le_rfl) (by rw [hR.2.1 p]; exact hAsm p)
      (fun j => by
        rw [hR.2.1 p, hTrkd]
        exact first_Trk_meas R hR gp aH Ng N0 AF D hH κm κp mlo' mhi b' B' Cε _ Rst W p j)
      (fun ω hω => by
        rw [hAsd] at hω
        obtain ⟨hω1, hω2⟩ := hω
        rw [hGdd] at hω2
        obtain ⟨ic, hL, -⟩ := hLS p hp ω hω1
        have h1 := hGs 0
        rw [hγl0 p, ht0] at h1
        exact ⟨hω2.2, hL (Gs 0) h1.1 h1.2⟩)
      (fun ω j _ hT' hal => by
        rw [hTrkd] at hT'
        obtain ⟨h1, h2, h3⟩ := hT'
        rw [hγl0 p]
        refine ⟨h1, h2, fun hg => ?_⟩
        obtain ⟨h4, h5⟩ := h3 ⟨hal, hg⟩
        have h6 := (hGs j).1
        rw [hγl0 p] at h6
        exact ⟨h4 (Gs j) h6, h5⟩)
    rw [hXpd]
    exact h
  -- the envelope of each leg
  have hEb : ∀ p < R.J, CondFail l (gridMeasure P) (As p) (En p) D := by
    intro p hp
    have hpp := hret (Nat.lt_add_one p)
    have hpJ := hret.monotone (show p + 1 ≤ R.J by omega)
    have h := EV l n Ωs P (R.leg p) Ng (τe p) 0 (ie p) (As p) (hNm hNE p) (hγp p hcvE)
      ⟨fun j => by
        rw [hτed]
        exact firstBad_measurable gridPast gridPast_mono _ _ (R.leg p).k₀
          (fun j' => (hGdm p j').compl) j, fun ω => by
        have h1 : τe p ω ≤ R.ret (p + 1) - R.ret p + 1 := by rw [hτed]; exact firstBad_le _ _ _
        rw [hR.2.1 p]
        omega⟩
      (fun ω j hj => by
        have h1 := hτelt p ω j hj
        rw [hGdd] at h1
        exact h1) (by rw [hR.2.1 p, Nat.add_zero]; exact hAsm p)
      (fun ω hω => by
        rw [hAsd] at hω
        obtain ⟨hω1, hω2⟩ := hω
        obtain ⟨ic, hL⟩ := hLS p hp ω hω1
        refine ⟨hltτe p ω 0 (Nat.zero_le _) fun i hi => ?_, hL.2.2.2.2.2⟩
        rw [Nat.le_zero.1 hi]
        exact hω2)
    rw [hEnd]
    exact h
  have hLb : ∀ p < R.J, gridMeasure P (As p ∩ (Xp p ∪ En p)) ≤
      ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) * ((l : ℝ) ^ 2) ^ (-D)) *
        gridMeasure P (As p) := by
    intro p hp
    have h1 := hXb p hp
    have h2 := hEb p hp
    unfold CondFail at h2
    have h0 : 0 ≤ ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_nonneg hV0.le _
    rw [Set.inter_union_distrib_left]
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) h0]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    nlinarith only [h0, hV0, mul_nonneg hV0.le h0, mul_nonneg (sq_nonneg ((l : ℝ) ^ 2)) h0]
  -- the forbidden returns, and the comparison at the stop `τ°`
  obtain ⟨Gr, hGrd⟩ : ∃ Gr : ℕ → Spatial.CellGrid l, Gr = uniform_legGrid R cg κm κp := ⟨_, rfl⟩
  rw [← hGrd] at hMDr
  obtain ⟨Bd, hBdd⟩ : ∃ Bd : ℕ → Set (GridSpace (Site l) n Ωs), Bd = fun i =>
      {ω | ¬ RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i} := ⟨_, rfl⟩
  have hBdm : ∀ i, 1 ≤ i → MeasurableSet[gridPast (R.ret i)] (Bd i) := fun i _ => by
    rw [hBdd]
    exact (first_retGood_meas R hR gp aH Ng N0 AF D hH hcomp cg T αret gp.q Hn An m' S m ρ₀
      κm i).compl
  have h0n : R.ret 0 ≤ n := (hret.monotone (Nat.zero_le R.J)).trans hJn.le
  have hcons := fun ω => R.legTrack_consistent Gr gp aH Ng N0 AF D hR (hH 0) hAF0 ω
  have hOS := fun ω j hj => OS l n Ωs R gp Ng D Gr ω j hR (hNm hNO) rfl hj
  have hroot := uniform_entrance_root R A tw qin εi Kf Cmp ym m ρ₀ (1 / 8) b B κm κp G0 low K
    (fun ω hω => (hent' ω hω).1)
  have hGr' : ∀ i < R.J, (Gr (R.ret (i + 1) - R.ret 0)).Comparable κm κp
      (Spatial.ellAt (1 / (R.leg 0).γ)
        (gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)))) := by
    rw [hGrd]; exact hGr
  have hRH : ∀ ω ∈ A, ∀ i < R.J, ω ∉ Bd (i + 1) →
      EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0) - 1))
        (R.ret 0 + (R.ret (i + 1) - R.ret 0))) m (min ρ₀ κm) (1 / 4) →
      (Gr (R.ret (i + 1) - R.ret 0)).ReturnHyp
        ((R.legTrack Gr ω).pre (R.ret (i + 1) - R.ret 0))
        ((R.legTrack Gr ω).dat (R.ret (i + 1) - R.ret 0))
        (lam (R.ret (i + 1) - R.ret 0)) := by
    intro ω hωA i hi hB hE
    obtain ⟨⟨-, -, ⟨hmC, hymm, -⟩, -⟩, -⟩ := hent' ω hωA
    have hUG : UnifGood (R.datAt ω i (R.ret (i + 1))) (cg (i + 1)) (R.nc i)
        (fun c => R.comp i c ω) αret (T (i + 1)) gp.q Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4) := by
      rw [hBdd] at hB
      have h := (not_not.1 hB).1
      simpa only [Nat.add_sub_cancel] using h
    rw [(uniform_legIdx_ret R hret hi).2, hk] at hE
    rw [hlamj i hi, hGrd]
    have hTi := hTle (i + 1) (by omega) (by omega)
    exact first_retStep gp κm κp (min ρ₀ κm) cK ym Cmp τ αret Hn An Clog Crs srs m₀rs C1 tw
      a0 m' S hStep R hR cg T rk m ρ₀ ω i hi ((hH i).2.2.2.1 ω).1 hγ0 hγ1 (hm₀rs.trans hm₀) hvol1
      hl2 hργ hlog hC1g hκp hτ0 hτ4 hα0 hα1 hCrs hq1 ha0s ha0q hymm hmC hT (hT1.trans hTi.1)
      (hTi.2.trans hTJ) (ha0γ i) (hHop i ω) (fun c hc => hord i c ω hc)
      (fun c c' hc hc' hne => hsep i c c' ω hc hc' hne) (fun c hc => hacc i c ω hc)
      (hcg (i + 1)) hUG hE
  obtain ⟨hτm, hτn, hτJ1, hτcap, hτact, hτband, hτfree⟩ :=
    uniform_tauCirc_feeds R gp aH Ng N0 AF D hR hH h0n Bd hBdm m (min ρ₀ κm) (η₀ / 2)
  have hτk : ∀ ω, R.ret 0 + uniform_tauCirc R Bd m (min ρ₀ κm) (η₀ / 2) ω ≤ R.ret R.J := fun ω => by
    have h1 := hτcap ω
    have h2 : min (R.ret R.J) n ≤ R.ret R.J := min_le_left _ _
    have h3 : R.ret 0 ≤ min (R.ret R.J) n := le_min (hret.monotone (Nat.zero_le _)) h0n
    omega
  have hτbasic : ∀ ω ∈ A, _ := fun ω hω =>
    uniform_stop_basic R hR hγ0 Gr ω (uniform_tauCirc R Bd m (min ρ₀ κm) (η₀ / 2) ω) m (min ρ₀ κm)
      (η₀ / 2) (Ng ^ (-(17 : ℝ))) tw qin εi Kf Cmp ym ρ₀ b B κm κp G0
      low K ⟨hκ0, hκ14, hκp⟩ ⟨hρ₁0, hρ₁κ⟩ hym hργ h2γ hlogJ hTJ' hl2 hε3 (hτk ω)
      (fun j hj => hτact ω j hj) (fun j hj => hτband ω j hj) (hOS ω) (hent' ω hω) (hroot ω hω)
      (hBase.2 ω) hlow
  have hSCr := SC l n Ωs P R Ng η₀ Λ Gr (fun j _ => lam j)
    (uniform_tauCirc R Bd m (min ρ₀ κm) (η₀ / 2)) A hR (hNm hNC) (hm₀c.trans hm₀) hη₀.le le_rfl hΛ0
    hΛ hτm hτn hτJ1 hτact (fun j => measurable_const) hAm hτbasic
    (fun ω _ => by
      have h := uniform_stop_drift R Gr ω (uniform_tauCirc R Bd m (min ρ₀ κm) (η₀ / 2) ω) m
        (min ρ₀ κm) (η₀ / 2) (Ng ^ (-(17 : ℝ))) hε0 hε2 (hcons ω).1
        (fun j hj => hτact ω j hj) (fun j hj => hτband ω j hj) (hOS ω)
      rwa [show 2 * (η₀ / 2) = η₀ by ring] at h)
    (fun ω hω => by
      have hM := ((hτbasic ω hω).1 _ le_rfl).2
      exact uniform_stop_returns R hret Gr ω _ m (min ρ₀ κm) (η₀ / 2) κm κp 1 Λ lam Bd hlam hsum
        hGr' hgap (fun i hi hlt => hτfree ω i hi hlt) (fun j hj => hτband ω j hj)
        (hRH ω hω) hM.1)
  have hrate : CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ) ≤ e₀ := by
    have h0 : 0 ≤ e₀ / (3 * CM) := by positivity
    have h1 : Real.sqrt (pVol l * (R.leg 0).γ) ≤ e₀ / (3 * CM) := by
      have := Real.sqrt_le_sqrt (hcpγ.trans hcpe)
      rwa [Real.sqrt_sq h0] at this
    have h2 : pVol l * (R.leg 0).γ ≤ Real.sqrt (pVol l * (R.leg 0).γ) := by
      have h3 : 0 ≤ pVol l * (R.leg 0).γ := mul_nonneg (by linarith only [hp1]) hγ0.le
      apply Real.le_sqrt_of_sq_le
      nlinarith only [h3, hpγu, hcpγ, hcp1]
    calc _ ≤ CM * (e₀ / (3 * CM) + e₀ / (3 * CM) + e₀ / (3 * CM)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1, h2, hΛe]) hCM.le
      _ = e₀ := by field_simp; ring
  -- the draws above the truncation level
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hlN, -, -, hxc, -⟩, -, -⟩ := hH 0
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hFut := continuationTheoremSteps_future P (R.ret 0) (R.ret R.J - R.ret 0) (hV1.trans hlN)
    (le_max_of_le_left (by linarith only [hD])) hxc A hAm
  have hG1 : CondFail l (gridMeasure P) A
      ({ω | ¬ (R.legTrack Gr ω).CompareHyp
        (CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ))
        (uniform_tauCirc R Bd m (min ρ₀ κm) (η₀ / 2) ω)} ∪
      {ω | ∃ k < R.ret R.J - R.ret 0, ¬ ∀ y, |drawAt ω (R.ret 0 + k) y| ≤ (R.leg 0).x})
      (D - 1) := by
    have h0 : 0 ≤ ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_nonneg hV0.le _
    have h3 : Ng ^ (-(max (D + 2) (AF + 4) + 2)) ≤ ((l : ℝ) ^ 2) ^ (-D) :=
      (Real.rpow_le_rpow_of_exponent_le (hV1.trans hlN)
        (by linarith only [le_max_left (D + 2) (AF + 4)])).trans
        (Real.rpow_le_rpow_of_nonpos hV0 hlN (by linarith only [hD]))
    unfold CondFail at hSCr ⊢
    rw [Set.inter_union_distrib_left]
    refine (measure_union_le _ _).trans ((add_le_add hSCr
      (hFut.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h3) _))).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add h0 h0]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [show -(D - 1) = 1 + -D by ring, Real.rpow_add hV0, Real.rpow_one]
    have : 2 ≤ (l : ℝ) ^ 2 := by nlinarith only [hl2]
    nlinarith only [this, h0]
  -- every bad point lies in the failure of one leg or in a global failure event
  refine first_union (gridMeasure P) l hl2 D hD R.J hJl A As (fun p => Xp p ∪ En p) _ _ _ _ _
    (fun p => by rw [hAsd]; exact Set.inter_subset_left.trans (hApA p)) hLb hG1 hMRr hMDr hGLr ?_
  rintro ω hωA ⟨p, hp, hreach, hst, hRG, hnot⟩
  refine or_iff_not_imp_right.2 fun hG => ?_
  simp only [not_or, Set.mem_union] at hG
  obtain ⟨⟨hn1, hnd⟩, hn2, hn3, hn4⟩ := hG
  have hpp := hret (Nat.lt_add_one p)
  have hpJ := hret.monotone (show p + 1 ≤ R.J by omega)
  have h0p := hret.monotone (Nat.zero_le p)
  have hdr : ∀ k, R.ret 0 ≤ k → k < R.ret R.J → ∀ y, |drawAt ω k y| ≤ (R.leg 0).x := by
    intro k h1 h2
    by_contra hc'
    refine hnd ⟨k - R.ret 0, by omega, ?_⟩
    rw [Nat.add_sub_cancel' h1]
    exact hc'
  have hCHe : (R.legTrack Gr ω).CompareHyp e₀ (uniform_tauCirc R Bd m (min ρ₀ κm) (η₀ / 2) ω) :=
    uniform_compareHyp_mono _ hrate (not_not.1 hn1)
  obtain ⟨⟨-, -, ⟨hmC, hymm, -⟩, -⟩, hpt⟩ := hent' ω hωA
  have hGjω : ∀ i' < p, ω ∈ Gj i' := fun i' hi' =>
    (hGjmem i' ω).2 ⟨by omega, hωA, hRG (i' + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)⟩
  -- the legs are alive up to an alive node of leg `p`
  have hal : ∀ j, ((R.leg p).st ω j).1 = true → R.AliveTo ω p (R.ret p + j) := fun j hj =>
    first_aliveTo R hR ω (fun p' hp' => by
      obtain ⟨h1, h2⟩ := hst p' hp' _ le_rfl
      exact ⟨h1, hGsub p' ω _ h2⟩) (fun p' hp' => hdr _ (hret.monotone (Nat.zero_le _))
        (lt_of_le_of_lt (hret.monotone (show p' + 1 ≤ p by omega)) (hret (by omega)))) hj
  have hstepa : ∀ j < R.ret (p + 1) - R.ret p, Gd p j ω → ((R.leg p).st ω (j + 1)).1 = true := by
    intro j hj h
    rw [hGdd] at h
    refine first_step (R.leg p) ω h fun y => ?_
    rw [(hR.2.2.1 p).2.2.2.2, hR.2.1 p]
    exact hdr _ (by omega) (by omega) y
  -- the comparison data at a reached node of leg `p`
  have hband0 : uniform_band R m (min ρ₀ κm) (η₀ / 2) 0 ω := by
    have h1 : R.ret 0 < R.ret 1 := hret Nat.zero_lt_one
    have hE : EmpErr (R.datAt ω 0 (R.ret 0)) m (min ρ₀ κm) (1 / 4) :=
      i9_empErr_mono (uniform_empErr_of_pointwise _ m (min ρ₀ κm) (1 / 8) (by norm_num) hpt)
        (by norm_num)
    refine ⟨?_, ?_, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
    · rw [first_legIdx_zero R (show R.ret 0 + 0 < R.ret 1 by omega)]
      exact hE
    · rw [first_legIdx_zero R (show R.ret 0 + 0 - 1 < R.ret 1 by omega)]
      exact hE
  have hfree : ∀ i', 1 ≤ i' → i' ≤ p → ω ∉ Bd i' := fun i' h1 h2 hB => by
    rw [hBdd] at hB
    exact hB (hRG i' (Finset.mem_Icc.2 ⟨h1, h2⟩))
  have hltp : ∀ {i k₁ : ℕ}, R.ret 0 + k₁ ≤ R.ret (p + 1) → R.ret i < R.ret 0 + k₁ → i ≤ p := by
    intro i k₁ h1 h2
    have := hret.lt_iff_lt.1 (lt_of_lt_of_le h2 h1)
    omega
  have hcmp : ∀ k₁, R.ret 0 + k₁ ≤ R.ret (p + 1) → R.AliveTo ω p (R.ret 0 + k₁) → k₁ ≤ R.uStop ω ∧
      ((∀ k ≤ k₁, (trackStopAt (R.legTrack Gr ω) k).BasicHyp
        (1 / (R.leg 0).γ) κm κp (9 / 32 * (min ρ₀ κm) ^ 2) (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) b
        B
        (K 0) (K 60) k) ∧
      (∀ k ≤ k₁, (trackStopAt (R.legTrack Gr ω) k).MassDrift η₀ k) ∧
      (∀ k ≤ k₁, (trackStopAt (R.legTrack Gr ω) k).Returns (1 / (R.leg 0).γ) κm κp 1 Λ lam k)) ∧
      (R.legTrack Gr ω).CompareHyp e₀ k₁ := by
    intro k₁ hk₁ hal₁
    have hU := first_le_uStop R hret ω hp.le hk₁ (by omega) hal₁
    have hact : ∀ j < k₁, R.ActAt ω j := fun j hj =>
      ((uniform_tauFlat_feeds R gp aH Ng N0 AF D hR hH).2 h0n).2.2.2.1 ω j
        (lt_of_lt_of_le (hj.trans_le hU) ((leg_tauFlat_feeds R gp aH Ng N0 AF D hR hH h0n
          (fun ω => firstBad (fun j ω => ¬ R.ActAt ω j) (min (R.ret (R.J + 1)) n - R.ret 0) ω)
          R.uStop (uniform_tauFlat R) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2.2.2.2.2 ω))
    have hband := first_band R hret Gr m (min ρ₀ κm) (η₀ / 2)
      (CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ))
      (fun i => 1 / 8 + CsM * (Real.sqrt (pVol l * (R.leg 0).γ) +
        (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ)) Gj ω k₁ (hk₁.trans hpJ) hU
      (fun i' h => hGjω i' (by have := hltp hk₁ h; omega)) hband0 hrateM hηd hn2 hn3
    refine ⟨hU, first_stopHyps R hR hγ0 Gr ω m (min ρ₀ κm) η₀ (Ng ^ (-(17 : ℝ))) tw qin εi
      Kf Cmp ym ρ₀ b B κm κp Λ G0 low K lam Bd p hp k₁ hk₁ ⟨hκ0, hκ14, hκp⟩ ⟨hρ₁0, hρ₁κ⟩ hym hργ
      h2γ hlogJ hTJ' hl2 hε0 hε3 hε2 hact hband (hOS ω) (hent' ω hωA) (hroot ω hωA) (hBase.2 ω)
      hlow (hcons ω).1 hlam hsum hGr' hgap hfree (hRH ω hωA), ?_⟩
    have hle := first_le_tauCirc R gp aH Ng N0 AF D hR hH h0n Bd m (min ρ₀ κm) (η₀ / 2) ω hU
      (le_min (hk₁.trans hpJ) (by omega)) (fun i hi h => hfree i hi (hltp hk₁ h)) hband
    exact fun t h1 h2 => hCHe t h1 (h2.trans hle)
  -- the bounds at an alive node of leg `p`
  have hB0 := fun j (hj : j ≤ R.ret (p + 1) - R.ret p) (ha : ((R.leg p).st ω j).1 = true) =>
    first_nodeBounds R hR ω p j hp hj (hal j ha) m (min ρ₀ κm) κm κp Cmp qin gp.q
      (CsG * gp.J * Real.sqrt (R.leg 0).γ) (CG * Real.sqrt (pVol l * (R.leg 0).γ)) (2 * Ce) rk
      (fun i => 1 / 8 + CsM * (Real.sqrt (pVol l * (R.leg 0).γ) +
        (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ)) Gj hγ0 hGjω (hrateM p hp.le) hn2 hn4
      hqin.1 hqin.2 hq8 (mul_nonneg (mul_nonneg hCsG.le hJ0) (Real.sqrt_nonneg _)) hga
      (mul_nonneg hCG.le (Real.sqrt_nonneg _)) hgc (by positivity) hgd ⟨hκ0, hκ14, hκp⟩
      ⟨hρ₁0, hρ₁κ⟩ hργ (hym.trans hymm) hmC (hℓl p hp j hj).2.2
  have hRst : ∀ w ∈ W, Rst w = RsF w := fun w hw => by
    rw [hRstd]; exact max_eq_left (hRsF w (hWpos w hw))
  -- node `0` is alive and in the margin guard
  have hst0 : ((R.leg p).st ω 0).1 = true := rfl
  have hℓe : ∀ j, ellOf ((R.leg p).dat ω j) = Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) :=
    fun j => by
      rw [← hγl0 p]
      exact Spatial.empiricalLineRun_ellOf ((R.leg p).H0 ω) (R.leg p).E
        (by rw [hγl0 p]; exact hγ0) _
  have hω1 : ω ∈ Ae p := (hApmem p ω).2 ⟨hωA, hreach, hRG⟩
  have ht0 : (R.leg p).t 0 = T p := by rw [first_leg_t R hR, hT p, Nat.add_zero]
  have hl32 : (32 : ℝ) ≤ l := by
    have h1 : 1 ≤ (R.leg 0).γ * l := by
      have := (div_le_iff₀ hγ0).1 hγl
      linarith only [this]
    have h2 : (R.leg 0).γ ≤ 1 / 32 := by nlinarith only [hcpγ, hcp1, hp1, hγ0]
    nlinarith only [h1, h2, hl2]
  have hin0 : ((R.leg p).st ω 0).2 ∈ innerGuard (R.leg p) ω ((R.leg p).k₀ + 0) := by
    obtain ⟨hE, hgap', hmass⟩ := hB0 0 (Nat.zero_le _) hst0
    obtain ⟨ic, hL⟩ := hLS p hp ω hω1
    have hℓ0 := (hℓl p hp 0 (Nat.zero_le _)).2.2
    refine first_startIn (κm := κm) (κp := κp) (R.leg p) ω (hgpi p)
        (by rw [hγl0 p]; exact hγ0)
      (by rw [hγl0 p]; exact hγ1) ((hH p).2.2.2.1 ω).1
      (first_root (hym.trans hymm) ?_ hE) hgap' hmhi0 ⟨by linarith only [hκ14], by
        linarith only [hκp]⟩ (fun G hG I => ?_) hKV (by rw [hγl0 p]; exact hL) ht0 hA0 hAp hlamA
      (by rw [hHpv0]; exact hHp0) (by rw [hHpv60]; exact hHp60) hSc hSc2 hAH
      (by linarith only [hV0]) hl32 (hTp p hp).2.1
    · change min ρ₀ κm * ellOf ((R.leg p).dat ω 0) ≤ l
      rw [hℓe 0]
      have h1 : 0 ≤ Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t 0) := by
        unfold Spatial.ellAt; positivity
      nlinarith only [h1, hℓ0, hρ₁κ, hκ14]
    · rw [hγl0 p] at hG
      exact (hmass G hG I).trans hmhi
  have hGd0 : Gd p 0 ω := by rw [hGdd]; exact ⟨hst0, hGsub p ω _ hin0⟩
  have hωs : ω ∈ As p := by rw [hAsd]; exact ⟨hω1, hGd0⟩
  refine ⟨p, hp, hωs, ?_⟩
  by_cases hEω : ω ∈ En p
  · exact Or.inr hEω
  refine Or.inl ?_
  -- the tracked bounds at an alive node after guarded nodes
  have hTr : ∀ j ≤ R.ret (p + 1) - R.ret p, ((R.leg p).st ω j).1 = true →
      (∀ i < j, Gd p i ω) → Trk p j ω := by
    intro j hj ha hprev
    obtain ⟨-, hgap', hmass⟩ := hB0 j hj ha
    rw [hTrkd]
    refine ⟨hgap', fun G hG I => (hmass G hG I).trans hmhi, fun hg => ?_⟩
    have hgj : Gd p j ω := by rw [hGdd]; exact hg
    have hall : ∀ i ≤ j, Gd p i ω := fun i hi => by
      rcases hi.eq_or_lt with rfl | h
      · exact hgj
      · exact hprev i h
    constructor
    · intro G hG
      refine first_legComp_mono hmhi' ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have hk : R.ret 0 + (R.ret p - R.ret 0 + 1) = R.ret p + 1 := by omega
        have ha1 : R.AliveTo ω p (R.ret 0 + (R.ret p - R.ret 0 + 1)) := by
          rw [hk]; exact hal 1 (hstepa 0 (by omega) hgj)
        obtain ⟨hU, ⟨h1, h2, h3⟩, h4⟩ := hcmp (R.ret p - R.ret 0 + 1) (by omega) ha1
        exact first_trk κm κp _ _ b B (K 0) (K 60) mlo' mhi' b' B' Cε η₀ Λ e₀ W hW1 RsF e0F
          η0F Λ0F Rst ⟨hκ0, hκ14, hκp⟩ (fun w hw => hNCF w (hWpos w hw) l) hRst hη₀.le hη₀w hΛ0
          (fun w hw => hΛ.trans (hΛ₀w w hw)) he₀.le he₀w R hR hγ0 Gr lam hlam ω p hp _ (by omega)
          hU (hcons ω).1 (hcons ω).2 h1 h2 h3 h4 0 (by omega) G hG
      · have hk : R.ret p + j = R.ret 0 + (R.ret p - R.ret 0 + j) := by omega
        obtain ⟨hU, ⟨h1, h2, h3⟩, h4⟩ := hcmp (R.ret p - R.ret 0 + j) (by omega)
          (by rw [← hk]; exact hal j ha)
        exact first_trkEnd κm κp _ _ b B (K 0) (K 60) mlo' mhi' b' B' Cε η₀ Λ e₀ W hW1 RsF
          e0F η0F Λ0F Rst ⟨hκ0, hκ14, hκp⟩ (fun w hw => hNCF w (hWpos w hw) l) hRst hη₀.le hη₀w hΛ0
          (fun w hw => hΛ.trans (hΛ₀w w hw)) he₀.le he₀w R hR hγ0 Gr lam ω p hp _ (by omega)
          (by omega) (hcons ω).1 (hcons ω).2 (h1 _ le_rfl) (h2 _ le_rfl) (h3 _ le_rfl) h4 j hj0 hk
          G hG
    · have hv := hℓl p hp j hj
      have hv0 : (R.leg p).t j - (R.leg p).t 0 ≤ pVol l / 100 := by
        have := (hTp p hp).1
        rw [← ht0] at this
        linarith only [this, hv.1]
      refine first_envRow hCX.le hl2 (hie p hp) hv.2.1 hv0 (γ := (R.leg p).γ)
        (by rw [hγl0 p]; linarith only [hcpγ, hcp1]) ?_ ?_
      · have := hCp (by omega)
        nlinarith only [this, hC1X]
      · by_contra hc'
        refine hEω ?_
        rw [hEnd]
        exact ⟨j, Nat.zero_le _, hltτe p ω j hj hall, hc'⟩
  -- the first node outside the margin guard
  have hex : ∃ j, j ≤ R.ret (p + 1) - R.ret p ∧ ¬ (((R.leg p).st ω j).1 = true ∧
      ((R.leg p).st ω j).2 ∈ innerGuard (R.leg p) ω (R.ret p + j)) := by
    by_contra hc'
    refine hnot fun j hj => ?_
    by_contra h
    exact hc' ⟨j, hj, h⟩
  classical
  obtain ⟨hjl, hjn⟩ := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, Gd p i ω := fun i hi => by
    have h1 := Nat.find_min hex hi
    rw [not_and, not_not] at h1
    obtain ⟨h2, h3⟩ := h1 (by omega)
    rw [hGdd]
    refine ⟨h2, ?_⟩
    rw [hR.2.1 p]
    exact hGsub p ω _ h3
  have halive : ∀ i ≤ Nat.find hex, ((R.leg p).st ω i).1 = true := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hst0
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact hstepa i' (by omega) (hmin i' (by omega))
  rw [hXpd]
  refine ⟨Nat.find hex, hjl, fun i hi => hTr i (hi.trans hjl) (halive i hi)
    fun i' hi' => hmin i' (by omega), ?_⟩
  rw [hR.2.1 p]
  exact hjn

set_option maxHeartbeats 1000000 in
-- the constants chain of the exit bounds is elaborated in one declaration
/-- §33.7 on every multi-leg run at the guard `(1/8, c, H, K_V, c)`: with the constants in the order
`K_V, c, m′, τ, α_ret, C₁, R_*, H, c_p, δ_j, a₀, A_F, N₀`, outside conditional probability `V^{−76}`
on the warm entrance, no leg `p < J` reached before the joint stop leaves the margin guard while the
earlier legs stay in it and the estimates of §18.2 [re:uniform] hold at the returns `1, …, p`. -/
theorem first_exit
    (aH κm κp ρ₀ cK D qin εi Kf Cm ym b B : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) (hD : 81 ≤ D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2)
    (hqin : 0 ≤ qin ∧ qin ≤ 1 / 32)
    (hb : 0 < b ∧ b ≤ B) (hlow : 0 ∈ low ∧ 60 ∈ low) (hym : 1 ≤ ym) :
    ∃ KV₀ : ℝ, ∀ KV : ℝ, KV₀ ≤ KV → ∀ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) →
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∃ k₀ : ℕ, ∀ m' : ℕ, k₀ ≤ m' → 600 ≤ m' →
    ∀ (Hn : ℝ) (S : ℕ → ℝ), 0 < Hn → Monotone S → (∀ j, 1 ≤ S j) →
      (∀ j : ℕ, j ≤ 30 → S j = 2 * Slo j) →
    ∀ τ : ℝ, 0 < τ → τ ≤ min (1 / 40000) (1 / (1000 * ((m' : ℝ) + 15))) →
    ∀ αret : ℝ, 0 < αret → αret ≤ τ / 10 ^ 5 →
    ∃ C1 Rs : ℝ, ∀ Ck An : ℝ, 0 < An → ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
    ∃ cp δj a0 : ℝ, 0 < cp ∧ 0 < δj ∧ 0 < a0 ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
      (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) ⟨1 / 8, c, H, KV, c⟩ aH Ng N0 AF D) →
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
      R.ret R.J < n → MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
          low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' Ck G0 ∧
        ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
      CondFail l (gridMeasure P) A {ω | ∃ p < R.J, R.ret p - R.ret 0 ≤ R.uStop ω ∧
        (∀ p' < p, first_Stay R p' ω) ∧
        (∀ i ∈ Finset.Icc 1 p, RetGood R ω cg T αret (1 / 8) Hn An m' S m ρ₀ κm i) ∧
        ¬ first_Stay R p ω} 76 := by
  classical
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  have hκ' : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp := ⟨hκ0, hκ14, hκp⟩
  have hD0 : 0 < D := by linarith
  set ρ₁ := min ρ₀ κm with hρ₁d
  have hρ₁0 : 0 < ρ₁ := lt_min hρ.1 hκ0
  have hρ₁κ : ρ₁ ≤ κm := min_le_right _ _
  have hρ₁h : ρ₁ ≤ 1 / 2 := (min_le_left _ _).trans hρ.2
  set Cmp := max Cm 0 with hCmp
  have hCmp0 : 0 ≤ Cmp := le_max_right _ _
  -- the comparisons at the nodes of a track (`legs_nodeComp`, `d₀ = 1`)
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
  have hq : (0 : ℝ) < 1 / 8 ∧ (1 : ℝ) / 8 < 1 := by norm_num
  obtain ⟨Cinit, hCinit, -, Cj, hCj, E1⟩ := uniform_legEntries' (1 / 8) hq aH κm κp ρ₀ cK D
    qin εi Kf Cm ym b B low K (by linarith) hκ' hρ ⟨hqin.1, by linarith [hqin.2]⟩ hb hlow hym 6
    (by norm_num)
  obtain ⟨mhi, hmhid⟩ : ∃ mhi : ℝ, mhi = max mhi' ((Cmp + 1 / 4) ^ 2 * (κp + 1) ^ 2) := ⟨_, rfl⟩
  have hmhi' : mhi' ≤ mhi := by rw [hmhid]; exact le_max_left _ _
  have hmhi : (Cmp + 1 / 4) ^ 2 * (κp + 1) ^ 2 ≤ mhi := by rw [hmhid]; exact le_max_right _ _
  obtain ⟨Hc, hHc, Dj, KV₀, E2⟩ := leg_exit aH D κm κp mlo' mhi b' B' Cinit 6 Cε Rst hD0 hκ'
    ⟨hmlo', hmm'.trans hmhi'⟩ ⟨hb'0, hbB'⟩ hCinit (by norm_num) hCε hRst1
  have hHc0 : 0 < Hc 0 := hHc 0 (by simp)
  refine ⟨max KV₀ (144 * mhi), fun KV hKV Slo hSlo => ?_⟩
  obtain ⟨Hp0, hHp0d⟩ : ∃ Hp0 : ℝ, Hp0 = max (max (4 * max (K 0) 0)
      (16 * (Cj 0 * (1 + 2 * Slo 0) ^ (2 * 0 + 6) + 1) ^ 4)) 1 := ⟨_, rfl⟩
  obtain ⟨Hp60, hHp60d⟩ : ∃ Hp60 : ℝ, Hp60 = max (max (4 * max (K 60) 0)
      (16 * (Cj 30 * (1 + 2 * Slo 30) ^ (2 * 30 + 6) + 1) ^ 4))
      (max (Dj 60 (Hc 0 + Hp0)) 0 * Hp0 / Hc 0) := ⟨_, rfl⟩
  have hHp0p : 0 < Hp0 := by rw [hHp0d]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hHp60D : max (Dj 60 (Hc 0 + Hp0)) 0 * Hp0 / Hc 0 ≤ Hp60 := by
    rw [hHp60d]; exact le_max_right _ _
  have hHp60p : 0 ≤ Hp60 :=
    (div_nonneg (mul_nonneg (le_max_right _ _) hHp0p.le) hHc0.le).trans hHp60D
  obtain ⟨Hp, hHpd⟩ : ∃ Hp : ℕ → ℝ, Hp = fun j => if j = 0 then Hp0 else Hp60 := ⟨_, rfl⟩
  have hHpv0 : Hp 0 = Hp0 := by rw [hHpd]; simp
  have hHpv60 : Hp 60 = Hp60 := by rw [hHpd]; simp
  have hHpK : ∀ j ∈ ({0, 60} : Finset ℕ), 4 * max (K j) 0 ≤ Hp j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [hHpv0, hHp0d]; exact (le_max_left _ _).trans (le_max_left _ _)
    · rw [hHpv60, hHp60d]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hHp0 : ∀ j ∈ ({0, 60} : Finset ℕ), 0 ≤ Hp j := fun j hj =>
    (mul_nonneg (by norm_num) (le_max_right _ _)).trans (hHpK j hj)
  have hHpM : ∀ j ∈ ({0, 60} : Finset ℕ),
      16 * (Cj (j / 2) * (1 + 2 * Slo (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤ Hc j + Hp j := by
    intro j hj
    have hHcj : 0 < Hc j := hHc j (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [hHpv0, show (0 : ℕ) / 2 = 0 by norm_num]
      have h : 16 * (Cj 0 * (1 + 2 * Slo 0) ^ (2 * 0 + 6) + 1) ^ 4 ≤ Hp0 := by
        rw [hHp0d]; exact (le_max_right _ _).trans (le_max_left _ _)
      exact h.trans (le_add_of_nonneg_left hHcj.le)
    · rw [hHpv60, show (60 : ℕ) / 2 = 30 by norm_num]
      have h : 16 * (Cj 30 * (1 + 2 * Slo 30) ^ (2 * 30 + 6) + 1) ^ 4 ≤ Hp60 := by
        rw [hHp60d]; exact (le_max_right _ _).trans (le_max_left _ _)
      exact h.trans (le_add_of_nonneg_left hHcj.le)
  obtain ⟨c₁, hc₁, E2⟩ := E2 KV ((le_max_left _ _).trans hKV) Hp hHp0
  obtain ⟨Z, hZd⟩ : ∃ Z : ℝ, Z = max 1 (Hc 0 + Hp 0 + (Hc 60 + Hp 60)) := ⟨_, rfl⟩
  refine ⟨max c₁ (max (8 * Z) (2 * (2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) *
    Real.sqrt (KV / 2 * (2 * Z))))), le_max_of_le_left hc₁, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := (le_max_of_le_left hc₁).trans hc
  have hSc : 8 * Z ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hSc2 := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  rw [hZd] at hSc hSc2
  obtain ⟨k₀, E2⟩ := E2 c ((le_max_left _ _).trans hc)
  refine ⟨k₀, fun m' hmk hm' Hn S hHn hSm hS1 hS30 τ hτ0 hτ1 αret hα0 hα1 => ?_⟩
  obtain ⟨δn, hδn0, hδn1, E2⟩ := E2 m' hmk hm'
  have hτ4 : τ ≤ 1 / 40000 := hτ1.trans (min_le_left _ _)
  have hαt : αret ≤ τ / 100 := hα1.trans (by linarith)
  obtain ⟨C1E, hC1E, E1⟩ := E1 m' Hn S hm' hHn hSm hS1 τ hτ0 hτ1 αret hα0 hα1
  obtain ⟨-, -, hRS⟩ := uniform_return_step κm κp ρ₁ ym Cmp cK hκ' ⟨hρ₁0, hρ₁κ⟩ hym hCmp0
  obtain ⟨Clog, -, hAnRS⟩ := hRS m' S (by omega) hSm hS1 (1 / 8) Hn τ αret hq.1.le hq.2 hHn hτ0 hτ1
    hα0 hαt
  obtain ⟨CX, hCX, cvE, hcvE, EV⟩ := restart_envelope' (1 / 8) c KV c hq hc1 aH D hD0
  -- `C₁` and `R_*`
  obtain ⟨C1, hC1d⟩ : ∃ C1 : ℝ, C1 = max (max 834 C1E) (max (max (100 * (CX + 1) ^ 2)
      (100 * (max εi 0 + Real.log (max Kf 1))))
        (max (4000 * max cK 1) (max Clog (4 * Real.log κp)))) := ⟨_, rfl⟩
  have hC1a : 834 ≤ C1 := by rw [hC1d]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hC1b : C1E ≤ C1 := by rw [hC1d]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hC1X : 100 * (CX + 1) ^ 2 ≤ C1 := by
    rw [hC1d]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC1f : 100 * (max εi 0 + Real.log (max Kf 1)) ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC1g : max (4000 * max cK 1) (max Clog (4 * Real.log κp)) ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C1, 2, fun Ck An hAn => ?_⟩
  have hCkp0 : 0 ≤ max Ck 0 := le_max_right _ _
  obtain ⟨Ak, Ce, hAk, hCe, E1⟩ := E1 (max Ck 0) hCkp0 An hAn
  obtain ⟨H120p, hH120d⟩ : ∃ H120p : ℝ, H120p = max (max (4 * (max (K 0) 0 + max Ck 0))
      (16 * (Cj 60 * (1 + S 60) ^ (2 * 60 + 6) + 1) ^ 4))
      (max (max (Dj 120 (Hc 0 + Hp0)) 0 * Hp0 / Hc 0) 0) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H120p := by rw [hH120d]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hHK : 4 * (max (K 0) 0 + max Ck 0) ≤ H120p := by
    rw [hH120d]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hH120D : max (Dj 120 (Hc 0 + Hp0)) 0 * Hp0 / Hc 0 ≤ H120p := by
    rw [hH120d]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hH120M : 16 * (Cj 60 * (1 + S 60) ^ (2 * 60 + 6) + 1) ^ 4 ≤ H120p := by
    rw [hH120d]; exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨W, hW1, hWpos, δk0, hδk0, E2⟩ := E2 H120p hH0
  obtain ⟨Q4, hQ4⟩ : ∃ Q4 : ℝ, Q4 = 4 * (Cj m' * (1 + S m') ^ (2 * m' + 6) + 1) ^ 4 := ⟨_, rfl⟩
  have hQ40 : 0 ≤ Q4 := by rw [hQ4]; positivity
  obtain ⟨δk, hδkd⟩ : ∃ δk : ℝ, δk = min (min δk0 1) (1 / (10 ^ 12 * (max Ck 0 + Q4 + 1))) :=
    ⟨_, rfl⟩
  have hδk : 0 < δk := by rw [hδkd]; exact lt_min (lt_min hδk0 one_pos) (by positivity)
  have hδkle : δk ≤ δk0 := by rw [hδkd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδk1 : δk ≤ 1 := by rw [hδkd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδkX : δk ≤ 1 / (10 ^ 12 * (max Ck 0 + Q4 + 1)) := by rw [hδkd]; exact min_le_right _ _
  have hδkC : δk ^ (4 * m') * max Ck 0 ≤ 1 / 10 ^ 12 :=
    first_row_pow hδk hδk1 hδkX hCkp0 (le_add_of_nonneg_right hQ40) (by omega)
  have hδkD : δk ^ (4 * m') * (4 * (Cj m' * (1 + S m') ^ (2 * m' + 6) + 1) ^ 4) ≤
      1 / 10 ^ 12 := by
    rw [← hQ4]
    exact first_row_pow hδk hδk1 hδkX hQ40 (le_add_of_nonneg_left hCkp0) (by omega)
  obtain ⟨lamOp, D1, lamA, hlo0, hlo1, hlA, hlAD, A0, hA0, E2⟩ := E2 δk hδk hδkle
  have hmarg : ∀ j ∈ ({0, 60, 120} : Finset ℕ),
      16 * (Cj (j / 2) * (1 + S (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤
        Hc j + Function.update Hp 120 H120p j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [Function.update_of_ne (by norm_num), show (0 : ℕ) / 2 = 0 by norm_num,
        hS30 0 (by norm_num)]
      simpa using hHpM 0 (by simp)
    · rw [Function.update_of_ne (by norm_num), show (60 : ℕ) / 2 = 30 by norm_num,
        hS30 30 (by norm_num)]
      simpa using hHpM 60 (by simp)
    · rw [Function.update_self, show (120 : ℕ) / 2 = 60 by norm_num]
      exact hH120M.trans (le_add_of_nonneg_left (hHc 120 (by simp)).le)
  obtain ⟨Cin₀, Ap₀, E1⟩ := E1 Hc Hp H120p δk δn lamOp hHc hHpK hHK hmarg hδk hδk1 hδn0 hδn1
    hlo0 hlo1 hδkC hδkD
  obtain ⟨Ap0, E2⟩ := E2 Cin₀
  obtain ⟨Ap, hApd⟩ : ∃ Ap : ℝ, Ap = max (max Ap₀ Ap0) 0 := ⟨_, rfl⟩
  have hAp : 0 ≤ Ap := by rw [hApd]; exact le_max_right _ _
  have hAp1 : Ap₀ ≤ Ap := by rw [hApd]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hAp2 : Ap0 ≤ Ap := by rw [hApd]; exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨cpE1, aE1, hcpE1, haE1, E1⟩ := E1 Cin₀ A0 Ap lamA le_rfl hA0 hAp1 hlA.le
  refine ⟨A0 + Ap + 1, fun H hH => ?_⟩
  obtain ⟨cvX, hcvX, AFX, E2⟩ := E2 Ap hAp2 H hH
  obtain ⟨gp, hgp⟩ : ∃ gp : GuardPar, gp = ⟨1 / 8, c, H, KV, c⟩ := ⟨_, rfl⟩
  have hgq : gp.q = 1 / 8 := by rw [hgp]
  have hgp' : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac := by
    rw [hgp]
    exact ⟨by norm_num, by norm_num, hc1, by change 1 ≤ H; linarith⟩
  obtain ⟨AFV, EV⟩ := EV gp hgq (by rw [hgp]) (by rw [hgp]) (by rw [hgp])
  -- the comparison at one stop; the step at a return
  obtain ⟨ηc, Λc, CM, m₀c, hηc, hΛc, hCM, AFC, SC⟩ := legs_stoppedCompare'' gp hgp' aH κm κp
    (9 / 32 * ρ₁ ^ 2) (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0) (K 60) 1 D hκ' hmlo hb
    one_pos hD0
  obtain ⟨Crs, srs, m₀rs, hCrs, hsrs, hStep⟩ := hAnRS An hAn
  -- the tolerances of the comparisons over the accuracies `w ∈ W`
  have hWne : W.Nonempty := ⟨1, hW1⟩
  obtain ⟨e₀, he₀d⟩ : ∃ e₀ : ℝ, e₀ = W.inf' hWne e0F := ⟨_, rfl⟩
  obtain ⟨η₀, hη₀d⟩ : ∃ η₀ : ℝ, η₀ = min ηc (W.inf' hWne η0F) := ⟨_, rfl⟩
  obtain ⟨Λ₀, hΛ₀d⟩ : ∃ Λ₀ : ℝ, Λ₀ = min Λc (W.inf' hWne Λ0F) := ⟨_, rfl⟩
  have he₀ : 0 < e₀ := by rw [he₀d, Finset.lt_inf'_iff]; exact fun w hw => he0F w (hWpos w hw)
  have hη₀ : 0 < η₀ := by
    rw [hη₀d]
    refine lt_min hηc ?_
    rw [Finset.lt_inf'_iff]; exact fun w hw => hη0F w (hWpos w hw)
  have hΛ₀ : 0 < Λ₀ := by
    rw [hΛ₀d]
    refine lt_min hΛc ?_
    rw [Finset.lt_inf'_iff]; exact fun w hw => hΛ0F w (hWpos w hw)
  have he₀w : ∀ w ∈ W, e₀ ≤ e0F w := fun w hw => by rw [he₀d]; exact Finset.inf'_le _ hw
  have hη₀w : ∀ w ∈ W, η₀ ≤ η0F w := fun w hw => by
    rw [hη₀d]; exact (min_le_right _ _).trans (Finset.inf'_le _ hw)
  have hΛ₀w : ∀ w ∈ W, Λ₀ ≤ Λ0F w := fun w hw => by
    rw [hΛ₀d]; exact (min_le_right _ _).trans (Finset.inf'_le _ hw)
  have hη₀c : η₀ ≤ ηc := by rw [hη₀d]; exact min_le_left _ _
  have hΛ₀c : Λ₀ ≤ Λc := by rw [hΛ₀d]; exact min_le_left _ _
  -- (18.4), (6.1) and line 2 of (6.23) along the legs, with jumps `2C·r_iγ`; one step
  obtain ⟨CsM, hCsM, cvM, hcvM, AFM, MR⟩ := masses_returns' gp hgp' aH D ρ₁ (2 * Ce) hD0
    ⟨hρ₁0, hρ₁h⟩
  obtain ⟨CMd, hCMd, AFD, MD⟩ := legs_massDrift gp hgp' aH D hD0
  obtain ⟨CsG, CG, hCsG, hCG, GLn⟩ := legs_gapLine gp hgp' aH D 1 (2 * Ce) hD0 one_pos
    (by positivity)
  obtain ⟨AFG, GLn⟩ := GLn qin hqin.1 (by rw [hgq]; linarith [hqin.2])
  obtain ⟨AFO, OS⟩ := uniform_oneStep_leg gp.q ⟨hgp'.1.le, hgp'.2.1⟩ aH
  -- the volume, jump and rank coefficients
  obtain ⟨gap, hgapd⟩ : ∃ gap : ℝ, gap = 1 / 16 := ⟨_, rfl⟩
  have hgap0 : 0 < gap := by rw [hgapd]; norm_num
  obtain ⟨cvol, hcvd⟩ : ∃ cvol : ℝ, cvol = min cvM (min cvX cvE) := ⟨_, rfl⟩
  have hcvol : 0 < cvol := by rw [hcvd]; exact lt_min hcvM (lt_min hcvX hcvE)
  have hJ0 : 0 < gp.J := lt_of_lt_of_le one_pos hgp'.2.2.1
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = min (min (min (1 / 2) ρ₁)
      (min cvol (1 / (|max m₀rs m₀c| + 1))))
      (min (min (1 / (16 * CsM)) (η₀ / (4 * CMd)))
        (min (gap / (3 * (CsG * gp.J + 1))) (gap / (3 * (CG + 1))))) := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hud]
    exact lt_min (lt_min (lt_min (by norm_num) hρ₁0) (lt_min hcvol (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (by positivity) (by positivity)))
  obtain ⟨cp, hcpd⟩ : ∃ cp : ℝ, cp = min (min cpE1 (1 / max Kf 1))
      (min (u ^ 2) (min ((e₀ / (3 * CM)) ^ 2) (1 / 32))) := ⟨_, rfl⟩
  obtain ⟨δj, hδjd⟩ : ∃ δj : ℝ, δj = min (min (e₀ / (3 * CM) / (2 * Crs)) (1 / (16 * CsM)))
      (min (Λ₀ / (2 * Crs)) (gap / (3 * (2 * Ce + 1)))) := ⟨_, rfl⟩
  obtain ⟨a0, ha0d⟩ : ∃ a0 : ℝ, a0 = min aE1 (min (srs / 2) ((1 - gp.q) / (4 * Crs))) := ⟨_, rfl⟩
  have hcp : 0 < cp := by
    rw [hcpd]
    exact lt_min (lt_min hcpE1 (by positivity)) (lt_min (by positivity)
      (lt_min (by positivity) (by norm_num)))
  have hδj : 0 < δj := by
    rw [hδjd]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have ha0 : 0 < a0 := by
    rw [ha0d]
    exact lt_min haE1 (lt_min (by positivity) (div_pos (by linarith [hgp'.2.1]) (by positivity)))
  refine ⟨cp, δj, a0, hcp, hδj, ha0, ?_⟩
  have hcpE : cp ≤ cpE1 := by rw [hcpd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have haE : a0 ≤ aE1 := by rw [ha0d]; exact min_le_left _ _
  have E1 := E1 cp a0 hcp hcpE ha0 haE gp hgq C1 2 hC1b (by norm_num)
  -- the field threshold `A_F⁰` and the size threshold `N₀`
  refine ⟨max (max (max AFX AFV) (max AFM AFD)) (max (max AFG AFO) (max AFC 0)),
    fun AF hAF => ?_⟩
  have hAF1 : max (max AFX AFV) (max AFM AFD) ≤ AF := (le_max_left _ _).trans hAF
  have hAF2 : max (max AFG AFO) (max AFC 0) ≤ AF := (le_max_right _ _).trans hAF
  obtain ⟨NX, E2⟩ := E2 AF ((le_max_left _ _).trans ((le_max_left _ _).trans hAF1))
  obtain ⟨NE, EV⟩ := EV AF ((le_max_right _ _).trans ((le_max_left _ _).trans hAF1))
  obtain ⟨NM, MR⟩ := MR AF ((le_max_left _ _).trans ((le_max_right _ _).trans hAF1))
  obtain ⟨ND, MD⟩ := MD AF ((le_max_right _ _).trans ((le_max_right _ _).trans hAF1))
  obtain ⟨NG, GLn⟩ := GLn AF ((le_max_left _ _).trans ((le_max_left _ _).trans hAF2))
  obtain ⟨NO, OS⟩ := OS AF ((le_max_right _ _).trans ((le_max_left _ _).trans hAF2))
  obtain ⟨NC, SC⟩ := SC AF ((le_max_left _ _).trans ((le_max_right _ _).trans hAF2))
  rw [← hgp] at E2 ⊢
  refine ⟨max (max (max NX NE) (max NM ND)) (max (max NG NO) (max NC (max 5 (4 / η₀)))), ?_⟩
  intro l _ n Ωs _ P _ R Ng tw T rk cg G0 m A hR hHH hcomp hHop hT hT0 hT1 hRsT hlog hTJ hγl hcpγ
    hδjγ ha0γ hord hsep hacc hcg hJn hAm hent
  have hcpu : cp ≤ u ^ 2 := by rw [hcpd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcpK : cp ≤ 1 / max Kf 1 := by rw [hcpd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hcpe : cp ≤ (e₀ / (3 * CM)) ^ 2 := by
    rw [hcpd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcp1 : cp ≤ 1 / 32 := by
    rw [hcpd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδje : δj ≤ e₀ / (3 * CM) / (2 * Crs) := by
    rw [hδjd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδjM : δj ≤ 1 / (16 * CsM) := by
    rw [hδjd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδjΛ : δj ≤ Λ₀ / (2 * Crs) := by
    rw [hδjd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδjg : δj ≤ gap / (3 * (2 * Ce + 1)) := by
    rw [hδjd]; exact (min_le_right _ _).trans (min_le_right _ _)
  have ha0s : a0 ≤ srs / 2 := by
    rw [ha0d]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ha0q : a0 ≤ (1 - gp.q) / (4 * Crs) := by
    rw [ha0d]; exact (min_le_right _ _).trans (min_le_right _ _)
  rw [← hgq] at hStep ⊢
  exact first_exitRun gp c H KV hgp hc1 aH κm κp ρ₀ cK D qin εi Kf Cm ym b B low K hD hκ' hρ
    hqin hlow hym Cmp (le_max_left _ _) mlo' mhi' mhi b' B' Cε hmhi' hmhi
    ((le_max_right _ _).trans hKV) W hW1 hWpos RsF e0F η0F Λ0F Rst hRsF hRstd hNCF
    Cinit Cj Hc hHc Dj Hp0 Hp60 Hp hHpv0 hHpv60 hHp0p.le hHp60p hHp60D hSc hSc2 m' δn Hn S τ αret
    hτ0 hτ4 hα0 hα1 C1 2 Clog CX hC1a hCX hC1X hC1f hC1g le_rfl Ck H120p δk lamOp
    lamA A0 An Ap Ak Ce Cin₀ hH120D hA0 hAp hlA.le hH hCe e₀ η₀ Λ₀ he₀ hη₀ hΛ₀ he₀w hη₀w hΛ₀w Crs
    srs m₀rs hCrs hStep CsM cvol cvM cvX cvE CMd CsG CG CM m₀c (max m₀rs m₀c) hCsM hCMd hCsG hCG hCM
    (le_max_left _ _) (le_max_right _ _) (by rw [hcvd]; exact min_le_left _ _)
    (by rw [hcvd]; exact (min_le_right _ _).trans (min_le_left _ _))
    (by rw [hcvd]; exact (min_le_right _ _).trans (min_le_right _ _)) gap u cp δj a0 hgapd hud hu0
    hcpu hcpK hcpe hcp1 hδjM hδjΛ hδje hδjg ha0s ha0q AF NX NE NC NM ND NG NO _
    ((le_max_right _ _).trans ((le_max_right _ _).trans hAF2))
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))))
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))))
    E1 E2 EV
    (fun l _ n Ωs _ P _ R Ng η Λ Gr lam τ A a1 a2 a3 a4 a5 a6 a7 =>
      SC l n Ωs P R Ng η Λ Gr lam τ A a1 a2 a3 a4 (a5.trans hη₀c) a6 (a7.trans hΛ₀c))
    MR MD GLn OS l n Ωs P R Ng tw T rk cg G0 m A hR hHH hcomp hHop hT hT0 hT1 hRsT hlog
    hTJ hγl hcpγ hδjγ ha0γ hord hsep hacc hcg hJn hAm hent

end Anderson2D.Inner
