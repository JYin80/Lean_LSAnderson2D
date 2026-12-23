module

public import Anderson2D.Inner.FirstContactTools
public import Anderson2D.Inner.RunLeg
public import Anderson2D.Unif.NodeComp
public import Anderson2D.Unif.UnifEstimates
public import Anderson2D.Unif.UnifLegEntries
public import Anderson2D.Unif.UnifLegGood

/-!
# The estimates at the reached returns

The estimates of §18.2 [re:uniform] at every large order, outside probability `V^{−76}`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Unif Anderson2D.Probe

noncomputable section

namespace Anderson2D.Inner

section Run

open scoped Classical in
/-- §18.2 [re:uniform] on one run, from the inputs fixed before the run: the node comparisons of
§6.1.3 over the accuracies of `W` (`η₀, Λ₀, e₀` below their thresholds), the entries and
transfers at the returns (in the form of `uniform_legEntries`), the failure bound of one
leg (in the form of `uniform_legGood`), (6.3) with (6.14) along the legs at error `e₀`, the
step at a return, (18.4) [re:masses], (6.1), line 2 of (6.23) and the one-step bound, with
the volume, jump and rank coefficients `c_p, δ_j, a₀` below the thresholds of these inputs.
On the warm entrance, outside conditional probability `V^{−76}`, the common event with (9.2)
at `ρ₁` and the singleton source bounds holds at the incoming trace of every return reached
before the joint stop. -/
theorem first_run (gp : GuardPar) (hq1 : gp.q < 1) (hJ1 : 1 ≤ gp.J)
    (aH κm κp ρ₀ cK D qin εi Kf Cm ym b B : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) (hD : 81 ≤ D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2)
    (hqin : 0 ≤ qin ∧ qin < gp.q) (hlow : 0 ∈ low ∧ 60 ∈ low) (hym : 1 ≤ ym) (Cmp : ℝ)
    (hCm : Cm ≤ Cmp) (mlo' mhi' b' B' Cε : ℝ) (W : Finset ℝ) (hW1 : (1 : ℝ) ∈ W)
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
    (Cinit : ℝ) (hCinit : 2 ≤ Cinit) (hCinit2 : 2 * max εi 0 + 4 ≤ Cinit) (Cj : ℕ → ℝ)
    (Hc : ℕ → ℝ) (hHc : ∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) (Dj : ℕ → ℝ → ℝ)
    (Hp0 Hp60 : ℝ) (Hp : ℕ → ℝ) (hHpv0 : Hp 0 = Hp0) (hHpv60 : Hp 60 = Hp60)
    (hHp60D : max (Dj 60 (Hc 0 + Hp0)) 0 * Hp0 / Hc 0 ≤ Hp60) (m' : ℕ) (δn Hn : ℝ)
    (S : ℕ → ℝ) (Cκ τ αret ηsrc : ℝ) (hτ0 : 0 < τ) (hτ4 : τ ≤ 1 / 40000) (hα0 : 0 < αret)
    (hα1 : αret ≤ τ / 10 ^ 5) (hη0 : 0 < ηsrc) (C1 Rs Clog : ℝ) (hC1a : 834 ≤ C1)
    (hC1κ : 400 * Cκ ≤ C1) (hC1e : (3 + 100 * Cinit) / ηsrc ≤ C1)
    (hC1f : 70 * (4 + max εi 0 + Real.log (2 * max Kf 1)) / αret ≤ C1)
    (hC1g : max (4000 * max cK 1) (max Clog (4 * Real.log κp)) ≤ C1) (hRs2 : 2 ≤ Rs)
    (hRsη : (4 + 100 * Cinit) / ηsrc ≤ Rs) (hRsα : 141 / αret ≤ Rs)
    (Ck H120p δk lamOp lamA A0 An Ap Ak Ce Cin : ℝ)
    (hH120D : max (Dj 120 (Hc 0 + Hp0)) 0 * Hp0 / Hc 0 ≤ H120p) (hCe : 0 < Ce)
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
    (CsM cvol CMd CsG CG : ℝ) (hCsM : 0 < CsM) (hCMd : 0 < CMd) (hCsG : 0 < CsG) (hCG : 0 < CG)
    (gap u cp δj a0 cpL δjL a0L : ℝ) (hgapd : gap = min (gp.q - qin) (gp.q - gp.q ^ 2))
    (hgap0 : 0 < gap)
    (hud : u = min (min (min (1 / 2) (min ρ₀ κm)) (min cvol (1 / (|m₀rs| + 1))))
      (min (min (1 / (16 * CsM)) (η₀ / (4 * CMd)))
        (min (gap / (3 * (CsG * gp.J + 1))) (gap / (3 * (CG + 1))))))
    (hu0 : 0 < u) (hcpu : cp ≤ u ^ 2) (hcpK : cp ≤ 1 / max Kf 1) (hcpL : cp ≤ cpL)
    (hδjL : δj ≤ δjL) (hδjM : δj ≤ 1 / (16 * CsM)) (hδjΛ : δj ≤ Λ₀ / (2 * Crs))
    (hδjg : δj ≤ gap / (3 * (2 * Ce + 1))) (ha0L : a0 ≤ a0L) (ha0s : a0 ≤ srs / 2)
    (ha0q : a0 ≤ (1 - gp.q) / (4 * Crs)) (AF NE2 NL NM ND NG NO N0 : ℝ) (hAF0 : 0 ≤ AF)
    (hNE2 : NE2 ≤ N0) (hNL : NL ≤ N0) (hNM : NM ≤ N0) (hND : ND ≤ N0) (hNG : NG ≤ N0)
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
    (E2 :
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
        (Ng : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l) (m : ℂ) (p : ℕ)
        (env ic ie : ℝ) (Trk : ℕ → GridSpace (Site l) n Ωs → Prop)
        (A' : Set (GridSpace (Site l) n Ωs)),
        R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng NE2 AF D) →
        (∀ c, Measurable[gridPast (R.ret p)] fun ω => R.comp p c ω) →
        (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) → p < R.J →
        T (p + 1) ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
        pVol l * (R.leg 0).γ ≤ cp → ((rk p : ℝ) + 1) * (R.leg 0).γ ≤ a0 →
        (∀ c ω, c < R.nc p →
          OrdComp (R.comp p c ω) (R.supp p c ω) (rk p) ((1 / (R.leg 0).γ) ^ cK)) →
        (∀ c c' ω, c < R.nc p → c' < R.nc p → c ≠ c' →
          Separated (R.supp p c ω) (R.supp p c' ω) (T (p + 1))) →
        (cg (p + 1)).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T (p + 1))) →
        (3 + 100 * Cinit) * T p + 1 ≤ ηsrc * T (p + 1) → 400 * Cκ ≤ T (p + 1) →
        ie ≤ 100 * Cinit * T p → 35 * (1 + ic) ≤ αret * T (p + 1) / 2 →
        (∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) (T p) s →
          Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) (T p) s) →
        MeasurableSet[gridPast (R.ret p)] A' →
        (∀ ω ∈ A', LegStart ((R.leg p).dat ω 0) (R.leg 0).γ (T p) m' δk δn Cinit A0 Ap lamA
          lamOp 6 Hc Hp H120p Cin env ic ie) →
        (∀ j, MeasurableSet[gridPast (R.ret p + j)] {ω | Trk j ω}) →
        (∀ ω j, Trk j ω → ∀ G : Spatial.CellGrid l,
          G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
          LegComp ((R.leg p).dat ω j) (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) G κm κp
            mlo' mhi' b' B' Cε Rst W) →
        MeasurableSet[gridPast (R.ret (p + 1))] (LegBad R cg T αret gp.q Hn An m' S m ρ₀ κm Trk p) ∧
          gridMeasure P (A' ∩ LegBad R cg T αret gp.q Hn An m' S m ρ₀ κm Trk p) ≤
            ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) * ((l : ℝ) ^ 2) ^ (-D)) *
              gridMeasure P A')
    (CL :
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
        (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
        (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs))
        (qin εi Kf : ℝ) (low : Finset ℕ),
        R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng NL AF D) →
        (∀ i c, Measurable[gridPast (R.ret i)] fun ω => R.comp i c ω) →
        (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK)) →
        (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) → T 0 = tw → C1 * (1 + tw) ≤ T 1 →
        (∀ i, 1 ≤ i → i < R.J → Rs * T i ≤ T (i + 1)) → Real.log (1 / (R.leg 0).γ) ≤ tw →
        T R.J ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
        pVol l * (R.leg 0).γ ≤ cpL →
        (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ ≤ δjL →
        (∀ i, ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0L) →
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
          (D - 1))
    (MR :
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
        (Ng e₀ : ℝ) (m : ℂ) (rk : ℕ → ℕ) (Gj : ℕ → Set (GridSpace (Site l) n Ωs))
        (A : Set (GridSpace (Site l) n Ωs)),
        R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng NM AF D) → pVol l ≤ cvol / (R.leg 0).γ →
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
    (hAm : MeasurableSet[gridPast (R.ret 0)] A)
    (hent : ∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp
        G0 low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' Ck G0 ∧
      ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) :
    (∀ i, MeasurableSet[gridPast (R.ret i)] {ω | R.ret i - R.ret 0 ≤ R.uStop ω ∧
      ¬ RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i}) ∧
    CondFail l (gridMeasure P) A {ω | ∃ i ∈ Finset.Icc 1 R.J, R.ret i - R.ret 0 ≤ R.uStop ω ∧
      ¬ RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i} 76 := by
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  have hret : StrictMono R.ret := hR.1
  obtain ⟨-, hBase, -, -, ⟨hγ0, hγ1, -, hN0Ng, -⟩, -, -⟩ := hH 0
  have hHE2 : ∀ i, RunHyps (R.leg i) gp aH Ng NE2 AF D := fun i => first_runHyps_mono (hH i)
      hNE2
  have hHL : ∀ i, RunHyps (R.leg i) gp aH Ng NL AF D := fun i => first_runHyps_mono (hH i)
      hNL
  have hHM : ∀ i, RunHyps (R.leg i) gp aH Ng NM AF D := fun i => first_runHyps_mono (hH i)
      hNM
  have hHD : ∀ i, RunHyps (R.leg i) gp aH Ng ND AF D := fun i => first_runHyps_mono (hH i)
      hND
  have hHG : ∀ i, RunHyps (R.leg i) gp aH Ng NG AF D := fun i => first_runHyps_mono (hH i)
      hNG
  have hHO : ∀ i, RunHyps (R.leg i) gp aH Ng NO AF D := fun i => first_runHyps_mono (hH i)
      hNO
  have hρ₁0 : 0 < min ρ₀ κm := lt_min hρ.1 hκ0
  have hρ₁κ : min ρ₀ κm ≤ κm := min_le_right _ _
  obtain ⟨hp1, hγh, h2γ, hργ, hm₀, hvolc, hvol1, hl2, hKfγ, hsqγ, hpγu, hsq, huM, huD, huG1,
    huG2⟩ := first_scal l hγ0 hcpγ hcpu hcpK hud hu0 hγl
  -- the measurability of the bad events
  refine ⟨fun i => (uniform_reach_meas R hR gp aH Ng N0 AF D hH i).inter
    (first_retGood_meas R hR gp aH Ng N0 AF D hH hcomp cg T αret gp.q Hn An m' S m ρ₀ κm
      i).compl, ?_⟩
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
  -- the global failure events: (6.3) with (6.14), (18.4), (6.1), line 2 of (6.23)
  have hCLr := CL l n Ωs P R Ng tw T rk cg G0 m A qin εi Kf low hR hHL hcomp hHop hT hT0 hT1
    hRsT hlog hTJ hγl (hcpγ.trans hcpL) (hδjγ.trans hδjL) (fun i => (ha0γ i).trans ha0L) hord
    hsep hacc hcg hAm hlow (fun ω hω => ⟨(hent ω hω).1, (hent ω hω).2.2⟩)
  have hMRr := MR l n Ωs P R Ng (1 / 8) m rk Gj A hR hHM hvolc hGjm
    (fun i ω hω => (hLT i ω hω).2) hAm (fun ω hω => (hent ω hω).2.2)
  have hMDr := MD l n Ωs P R Ng (uniform_legGrid R cg κm κp) A hR hHD hJl2 hAm
  have hgapt : ∀ i < R.J, 1 ≤ (R.leg (i + 1)).t 0 - (R.leg i).t 0 := by
    intro i hi
    rw [first_leg_t R hR, first_leg_t R hR]
    simp only [Nat.add_zero]
    rw [← hT, ← hT]
    exact hgap1 i hi
  have hGLr := GLn l n Ωs P R Ng rk Gj A hR hHG hJl2 hgapt hGjm (fun i ω hω => (hLT i ω hω).1)
    hAm (fun ω hω => (hent ω hω).1.1)
  -- the legs: the entrance `A′_p` of leg `p` and its track predicate
  obtain ⟨Ap, hApd⟩ : ∃ Ap : ℕ → Set (GridSpace (Site l) n Ωs), Ap = fun p =>
      A ∩ ({ω | R.ret p - R.ret 0 ≤ R.uStop ω} ∩
        ⋂ i ∈ Finset.Icc 1 p, {ω | RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i}) :=
    ⟨_, rfl⟩
  have hApA : ∀ p, Ap p ⊆ A := fun p ω hω => by rw [hApd] at hω; exact hω.1
  have hApmem : ∀ p ω, ω ∈ Ap p ↔ ω ∈ A ∧ R.ret p - R.ret 0 ≤ R.uStop ω ∧
      ∀ i ∈ Finset.Icc 1 p, RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i := by
    intro p ω
    rw [hApd]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  have hApm : ∀ p, MeasurableSet[gridPast (R.ret p)] (Ap p) := by
    intro p
    rw [hApd]
    exact (gridPast_mono (hret.monotone (Nat.zero_le _)) _ hAm).inter
      ((uniform_reach_meas R hR gp aH Ng N0 AF D hH p).inter
        (@Finset.measurableSet_biInter _ _ (gridPast (R.ret p)) _ _ fun i hi =>
          gridPast_mono (hret.monotone (Finset.mem_Icc.1 hi).2) _
            (first_retGood_meas R hR gp aH Ng N0 AF D hH hcomp cg T αret gp.q Hn An m' S m ρ₀
              κm i)))
  obtain ⟨Trk, hTrkd⟩ : ∃ Trk : ℕ → ℕ → GridSpace (Site l) n Ωs → Prop, Trk = fun p j ω =>
      ∀ G : Spatial.CellGrid l,
        G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
        LegComp ((R.leg p).dat ω j) (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) G κm κp
          mlo' mhi' b' B' Cε Rst W := ⟨_, rfl⟩
  -- the failure bound of each leg, from `uniform_legGood`
  have hLb : ∀ p < R.J, gridMeasure P (Ap p ∩ LegBad R cg T αret gp.q Hn An m' S m ρ₀ κm
      (Trk p) p) ≤ ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) *
        ((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P (Ap p) := by
    intro p hp
    have hTp := hTle (p + 1) (by omega) (by omega)
    have hTp1 : T (p + 1) ≤ pVol l / 100 := hTp.2.trans hTJ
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
    have hTrkM : ∀ j, MeasurableSet[gridPast (R.ret p + j)] {ω | Trk p j ω} := by
      intro j
      rw [hTrkd]
      exact first_trk_meas R hR gp aH Ng N0 AF D hH p j _ κm κp mlo' mhi' b' B' Cε Rst W
    have hTrkC : ∀ ω j, Trk p j ω → ∀ G : Spatial.CellGrid l,
        G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
        LegComp ((R.leg p).dat ω j) (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) G κm κp
          mlo' mhi' b' B' Cε Rst W := by
      intro ω j h
      rw [hTrkd] at h
      exact h
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · -- leg `0` starts at the warm entrance
      have hKf0 : Real.log (max Kf 1) ≤ tw :=
        (Real.log_le_log (by positivity) hKfγ).trans hlog
      obtain ⟨r1, r2, r3, r4⟩ := first_rows_zero htw0 hT1 (by linarith only [hC1a]) hη0 hα0
        hC1e hC1κ hC1f hCinit2 hKf0 (le_max_right _ _) (le_max_right _ _)
      have r1' : (3 + 100 * Cinit) * T 0 + 1 ≤ ηsrc * T (0 + 1) := by rw [hT0]; exact r1
      have r3' : max εi 0 * tw + Real.log (max Kf 1) ≤ 100 * Cinit * T 0 := by
        rw [hT0]; exact r3
      exact (E2 l n Ωs P R Ng T rk cg m 0 (Kf * Real.exp (εi * tw))
        ((2 + max εi 0) * tw + Real.log (2 * max Kf 1)) (max εi 0 * tw + Real.log (max Kf 1))
        (Trk 0) (Ap 0) hR hHE2 (hcomp 0) hT hp hTp1 hγl hcpγ (ha0γ 0) (hord 0) (hsep 0) (hcg 1)
        r1' r2 r3' r4 hDj (hApm 0)
        (fun ω hω => by rw [hT0]; exact hE1a ω ((hApmem 0 ω).1 hω).1 _ le_rfl) hTrkM hTrkC).2
    · -- leg `p ≥ 1` starts at the outgoing state of the return `p`
      obtain ⟨r1, r2, r3⟩ := first_rows_succ (hC1a.trans (hT1C.trans (hTle p hp0 hp.le).1))
        (hRsT p hp0 hp) hη0 hα0 hτ0 hτ4 hRsη hRsα hCinit
      exact (E2 l n Ωs P R Ng T rk cg m p (Real.exp (7 * τ * T p))
        ((2 + 7 * τ) * T p + Real.log 2) (7 * τ * T p) (Trk p) (Ap p) hR hHE2 (hcomp p) hT hp
        hTp1 hγl hcpγ (ha0γ p) (hord p) (hsep p) (hcg (p + 1)) r1 (hC1κ.trans (hT1C.trans hTp.1))
        r2 r3 hDj (hApm p) (fun ω hω => by
          obtain ⟨hωA, -, hRG⟩ := (hApmem p ω).1 hω
          exact ((hE1b ω hωA p (Finset.mem_Icc.2 ⟨hp0, hp.le⟩)
            (hRG p (Finset.mem_Icc.2 ⟨hp0, le_rfl⟩))).2 _ le_rfl)) hTrkM hTrkC).2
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
  -- the forbidden returns: the common event fails at the incoming trace
  obtain ⟨Bd, hBdd⟩ : ∃ Bd : ℕ → Set (GridSpace (Site l) n Ωs), Bd = fun i =>
      {ω | ¬ UnifGood (R.datAt ω (i - 1) (R.ret i)) (cg i) (R.nc (i - 1))
        (fun c => R.comp (i - 1) c ω) αret (T i) gp.q Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4)} :=
    ⟨_, rfl⟩
  -- scalar rows of the gap line
  have hqinq : qin ≤ gp.q - gap := by
    rw [hgapd]
    linarith only [min_le_left (gp.q - qin) (gp.q - gp.q ^ 2)]
  have hq2q : gp.q ^ 2 ≤ gp.q - gap := by
    rw [hgapd]
    linarith only [min_le_right (gp.q - qin) (gp.q - gp.q ^ 2)]
  have hJ0 : 0 ≤ gp.J := by linarith only [hJ1]
  have hga : CsG * gp.J * Real.sqrt (R.leg 0).γ ≤ gap / 3 :=
    first_frac (mul_nonneg hCsG.le hJ0) hgap0.le (hsqγ.trans (hsq.trans huG1))
  have hgc : CG * Real.sqrt (pVol l * (R.leg 0).γ) ≤ gap / 3 :=
    first_frac hCG.le hgap0.le (hsq.trans huG2)
  have hgd : 2 * Ce * (∑ i' ∈ Finset.range R.J, (rk i' : ℝ)) * (R.leg 0).γ ≤ gap / 3 := by
    have h := first_frac (by positivity : (0 : ℝ) ≤ 2 * Ce) hgap0.le (hδjγ.trans hδjg)
    rwa [← mul_assoc] at h
  -- every bad point lies in a leg failure or in a global failure event
  refine first_union (gridMeasure P) l hl2 D hD R.J hJl A Ap
    (fun p => LegBad R cg T αret gp.q Hn An m' S m ρ₀ κm (Trk p) p) _ _ _ _ _ hApA hLb hCLr hMRr
    hMDr hGLr ?_
  rintro ω hωA ⟨i, hi, hreach, hnot⟩
  refine or_iff_not_imp_right.2 fun hG => ?_
  simp only [not_or] at hG
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hG
  -- the first failing return `p + 1`
  have hex : ∃ i, i ∈ Finset.Icc 1 R.J ∧ R.ret i - R.ret 0 ≤ R.uStop ω ∧
      ¬ RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i := ⟨i, hi, hreach, hnot⟩
  obtain ⟨hi₀, hreach₀, hnot₀⟩ := Nat.find_spec hex
  have hmin : ∀ i' < Nat.find hex, ¬ (i' ∈ Finset.Icc 1 R.J ∧ R.ret i' - R.ret 0 ≤ R.uStop ω ∧
      ¬ RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i') := fun i' h => Nat.find_min hex h
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 :=
    ⟨Nat.find hex - 1, by have := (Finset.mem_Icc.1 hi₀).1; omega⟩
  rw [hp] at hi₀ hreach₀ hnot₀ hmin
  have hpJ : p < R.J := by have := (Finset.mem_Icc.1 hi₀).2; omega
  have hRGle : ∀ i' ∈ Finset.Icc 1 p, RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i' := by
    intro i' hi'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi'
    by_contra h
    refine hmin i' (by omega) ⟨Finset.mem_Icc.2 ⟨h1, by omega⟩, ?_, h⟩
    exact (Nat.sub_le_sub_right (hret.monotone (show i' ≤ p + 1 by omega)) _).trans hreach₀
  have hreachp : R.ret p - R.ret 0 ≤ R.uStop ω :=
    (Nat.sub_le_sub_right (hret.monotone (Nat.le_succ p)) _).trans hreach₀
  have hGjω : ∀ i' < p, ω ∈ Gj i' := fun i' hi' =>
    (hGjmem i' ω).2 ⟨by omega, hωA, hRGle (i' + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)⟩
  -- the entrance at `ω`
  obtain ⟨⟨-, -, ⟨hmC, hymm, -⟩, -⟩, hpt⟩ := hent' ω hωA
  have hroot := uniform_entrance_root R A tw qin εi Kf Cmp ym m ρ₀ (1 / 8) b B κm κp G0 low K
    (fun ω hω => (hent' ω hω).1) ω hωA
  -- the leg is active and the band holds before `ret (p + 1)`
  have hU : R.uStop ω ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    unfold LegRun.uStop
    exact firstBad_le _ _ _
  have h01 : R.ret 0 < R.ret (p + 1) := hret (Nat.succ_pos p)
  have h0n : R.ret 0 ≤ n := by
    have := min_le_right (R.ret (R.J + 1)) n
    omega
  have hflat := (uniform_tauFlat_feeds R gp aH Ng N0 AF D hR hH).2 h0n
  have hact : ∀ j < R.ret (p + 1) - R.ret 0, R.ActAt ω j := fun j hj =>
    hflat.2.2.2.1 ω j (lt_of_lt_of_le hj (hflat.2.2.2.2 ω (p + 1) hreach₀))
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
  have hband := first_band R hret (uniform_legGrid R cg κm κp) m (min ρ₀ κm) (η₀ / 2)
    (CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ))
    (fun i => 1 / 8 + CsM * (Real.sqrt (pVol l * (R.leg 0).γ) +
      (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ)) Gj ω (R.ret (p + 1) - R.ret 0)
    (by have := hret.monotone (show p + 1 ≤ R.J by omega); omega) hreach₀
    (fun i' h => hGjω i' (by
      have h1 : R.ret (i' + 1) < R.ret (p + 1) := by omega
      have := hret.lt_iff_lt.1 h1
      omega)) hband0 hrateM hηd hn2 hn3
  -- the returns before `ret (p + 1)` are not forbidden; the step at a return
  have hfree : ∀ i', 1 ≤ i' → i' ≤ p → ω ∉ Bd i' := fun i' h1 h2 hB => by
    rw [hBdd] at hB
    exact hB (hRGle i' (Finset.mem_Icc.2 ⟨h1, h2⟩)).1
  have hRH : ∀ i < R.J, ω ∉ Bd (i + 1) →
      EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0) - 1))
        (R.ret 0 + (R.ret (i + 1) - R.ret 0))) m (min ρ₀ κm) (1 / 4) →
      (uniform_legGrid R cg κm κp (R.ret (i + 1) - R.ret 0)).ReturnHyp
        ((R.legTrack (uniform_legGrid R cg κm κp) ω).pre (R.ret (i + 1) - R.ret 0))
        ((R.legTrack (uniform_legGrid R cg κm κp) ω).dat (R.ret (i + 1) - R.ret 0))
        (lam (R.ret (i + 1) - R.ret 0)) := by
    intro i hi hB hE
    have hUG : UnifGood (R.datAt ω i (R.ret (i + 1))) (cg (i + 1)) (R.nc i)
        (fun c => R.comp i c ω) αret (T (i + 1)) gp.q Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4) := by
      rw [hBdd] at hB
      have h := not_not.1 hB
      simpa only [Nat.add_sub_cancel] using h
    rw [(uniform_legIdx_ret R hret hi).2, hk] at hE
    rw [hlamj i hi]
    have hTi := hTle (i + 1) (by omega) (by omega)
    exact first_retStep gp κm κp (min ρ₀ κm) cK ym Cmp τ αret Hn An Clog Crs srs m₀rs C1 tw
        a0
      m' S hStep R hR cg T rk m ρ₀ ω i hi ((hH i).2.2.2.1 ω).1 hγ0 hγ1 hm₀ hvol1 hl2 hργ hlog
      hC1g hκp hτ0 hτ4 hα0 hα1 hCrs hq1 ha0s ha0q hymm hmC hT (hT1.trans hTi.1)
      (hTi.2.trans hTJ) (ha0γ i) (hHop i ω) (fun c hc => hord i c ω hc)
      (fun c c' hc hc' hne => hsep i c c' ω hc hc' hne) (fun c hc => hacc i c ω hc)
      (hcg (i + 1)) hUG hE
  -- the premises of the node comparisons along leg `p`
  obtain ⟨hcons, hsn⟩ := R.legTrack_consistent (uniform_legGrid R cg κm κp) gp aH Ng N0 AF D hR
    (hH 0) hAF0 ω
  obtain ⟨hBs, hMDs, hRets⟩ := first_stopHyps R hR hγ0 (uniform_legGrid R cg κm κp) ω m
    (min ρ₀ κm) η₀ (Ng ^ (-(17 : ℝ))) tw qin εi Kf Cmp ym ρ₀ b B κm κp Λ G0 low K lam Bd p hpJ
    (R.ret (p + 1) - R.ret 0) (by omega)
    ⟨hκ0, hκ14, hκp⟩ ⟨hρ₁0, hρ₁κ⟩ hym hργ h2γ hlogJ hTJ' hl2 hε0 hε3 hε2 hact hband
    (fun j hj => OS l n Ωs R gp Ng D (uniform_legGrid R cg κm κp) ω j hR hHO rfl hj)
    (hent' ω hωA) hroot (hBase.2 ω) hlow hcons hlam hsum hGr hgap hfree hRH
  have hCH : (R.legTrack (uniform_legGrid R cg κm κp) ω).CompareHyp e₀
      (R.ret (p + 1) - R.ret 0) := by
    by_contra hCH
    exact hn1 ⟨p + 1, hi₀, hreach₀, fun i' h1 h2 =>
      (hRGle i' (Finset.mem_Icc.2 ⟨h1, by omega⟩)).1, hCH⟩
  have htrk := first_trk κm κp (9 / 32 * (min ρ₀ κm) ^ 2)
      (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2)
    b B (K 0) (K 60) mlo' mhi' b' B' Cε η₀ Λ e₀ W hW1 RsF e0F η0F Λ0F Rst ⟨hκ0, hκ14, hκp⟩
    (fun w hw => hNCF w (hWpos w hw) l)
    (fun w hw => by rw [hRstd]; exact max_eq_left (hRsF w (hWpos w hw))) hη₀.le hη₀w hΛ0
    (fun w hw => hΛ.trans (hΛ₀w w hw)) he₀.le he₀w R hR hγ0 (uniform_legGrid R cg κm κp) lam
    hlam ω p hpJ (R.ret (p + 1) - R.ret 0) (by omega) hreach₀ hcons hsn hBs hMDs hRets hCH
  -- the global clauses at `ret (p + 1)`
  have hglob := first_glob R hR ω p hpJ hreach₀ m ρ₀ κm gp.q qin gap
    (CsG * gp.J * Real.sqrt (R.leg 0).γ) (CG * Real.sqrt (pVol l * (R.leg 0).γ)) (2 * Ce) rk
    (fun i => 1 / 8 + CsM * (Real.sqrt (pVol l * (R.leg 0).γ) +
      (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ)) Gj hγ0 hGjω (hrateM p hpJ.le) hn2 hn4
    hqin.1 hqinq hq2q (mul_nonneg (mul_nonneg hCsG.le hJ0) (Real.sqrt_nonneg _)) hga
    (mul_nonneg hCG.le (Real.sqrt_nonneg _)) hgc (by positivity) hgd
  refine ⟨p, hpJ, (hApmem p ω).2 ⟨hωA, hreachp, hRGle⟩, ?_⟩
  show ω ∈ LegBad R cg T αret gp.q Hn An m' S m ρ₀ κm (Trk p) p
  rw [LegBad, Set.mem_ofPred_eq]
  refine ⟨hreach₀, fun j hj => ?_, hglob, hnot₀⟩
  rw [hTrkd]
  exact htrk j (by have := hret.monotone (Nat.zero_le p); omega)

end Run

set_option maxHeartbeats 1000000 in
-- the constants chain of §18.2 [re:uniform] is elaborated in one declaration
/-- §18.2 [re:uniform] for the common event together with (9.2) at `ρ₁ = min(ρ₀, κ₋)` and the
source bounds on the singleton spaces `ℂe_x`, at every large order `m'` of the run: the statement
of `unif_estimates_retGood` with a threshold `k₀` in place of one order. On the warm entrance,
outside conditional probability `V^{−76}`, this event holds at the incoming trace of every return
`1 ≤ i ≤ J` reached before the joint stop of the legs, as an event adapted at `ret i`. -/
theorem first_retGood_all' (q : ℝ) (hq : 0 < q ∧ q < 1)
    (aH κm κp ρ₀ cK D qin εi Kf Cm ym b B : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) (hD : 81 ≤ D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) (hqin : 0 ≤ qin ∧ qin < q)
    (hb : 0 < b ∧ b ≤ B) (hlow : 0 ∈ low ∧ 60 ∈ low) (hym : 1 ≤ ym) :
    ∀ KV : ℝ, ∃ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) ∧ ∀ J K40 : ℝ, 1 ≤ J →
    ∃ k₀ : ℕ, ∀ m' : ℕ, k₀ ≤ m' → 600 ≤ m' →
    ∃ (Hn : ℝ) (S : ℕ → ℝ), 0 < Hn ∧ Monotone S ∧ (∀ j, 1 ≤ S j) ∧
      (∀ j : ℕ, j ≤ 30 → S j = 2 * Slo j) ∧
    ∃ Cκ : ℝ, 0 ≤ Cκ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ min (1 / 40000) (1 / (1000 * ((m' : ℝ) + 15))) →
    ∀ αret : ℝ, 0 < αret → αret ≤ τ / 10 ^ 5 →
    ∀ ηsrc : ℝ, 0 < ηsrc → (Cκ + 1) * ηsrc < 1 / 400 →
    ∃ C1 : ℝ, 25000 < 30 * C1 ∧ ∃ Rs : ℝ, 1 ≤ Rs ∧
    ∀ Ck : ℝ, ∃ An : ℝ, 0 < An ∧
    ∀ gp : GuardPar, gp.q = q → gp.J = J → gp.KV = KV → gp.K40 = K40 → 1 ≤ gp.Ac →
    ∃ cp δj a0 : ℝ, 0 < cp ∧ 0 < δj ∧ 0 < a0 ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
      (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs)),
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
      MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
          low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' Ck G0 ∧
        ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
      (∀ i, MeasurableSet[gridPast (R.ret i)] {ω | R.ret i - R.ret 0 ≤ R.uStop ω ∧
        ¬ RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i}) ∧
      CondFail l (gridMeasure P) A {ω | ∃ i ∈ Finset.Icc 1 R.J, R.ret i - R.ret 0 ≤ R.uStop ω ∧
        ¬ RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i} 76 := by
  classical
  obtain ⟨hq0, hq1⟩ := hq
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
  -- `uniform_legEntries'`: `C_init`, `C_j`
  obtain ⟨Cinit, hCinit, hCinit2, Cj, hCj, E1⟩ := uniform_legEntries' q ⟨hq0, hq1⟩ aH κm κp ρ₀ cK D
    qin εi Kf Cm ym b B low K (by linarith) hκ' hρ hqin hb hlow hym 6 (by norm_num)
  -- `runLeg_good_all'`: `H°`, `D_j`, then `S_lo`
  obtain ⟨Hc, hHc, Dj, E2⟩ := runLeg_good_all' q ⟨hq0, hq1⟩ aH κm κp ρ₀ cK D mlo' mhi' b' B'
    Cinit 6 Cε Rst hD0 hκ' ⟨hmlo', hmm'⟩ ⟨hb'0, hbB'⟩ hCinit (by norm_num) hCε hRst1
  have hHc0 : 0 < Hc 0 := hHc 0 (by simp)
  intro KV
  obtain ⟨Slo, hSlo, E2⟩ := E2 KV
  refine ⟨Slo, hSlo, fun J K40 hJ1 => ?_⟩
  -- `H⁺` on `{0, 60}`: `H₀⁺` first, then `H₆₀⁺ ≥ max(D₆₀(H₀° + H₀⁺), 0)·H₀⁺/H₀°`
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
  -- `m′, δ_n, H_n, S, C_κ` of `runLeg_good_all'`
  obtain ⟨k₀, E2⟩ := E2 Hp hHp0 J K40 hJ1
  refine ⟨k₀, fun m' hmk hm' => ?_⟩
  obtain ⟨δn, hδn0, hδn1, Hn, S, hHn, hSm, hS1, hS30, Cκ, hCκ, E2⟩ := E2 m' hmk hm'
  refine ⟨Hn, S, hHn, hSm, hS1, hS30, Cκ, hCκ, ?_⟩
  intro τ hτ0 hτ1 αret hα0 hα1 ηsrc hη0 hηC
  have hτ4 : τ ≤ 1 / 40000 := hτ1.trans (min_le_left _ _)
  have hαt : αret ≤ τ / 100 := hα1.trans (by linarith)
  -- `C₁⁰` of `uniform_legEntries'`; the comparison along the legs; the step at a return
  obtain ⟨C1E, hC1E, E1⟩ := E1 m' Hn S hm' hHn hSm hS1 τ hτ0 hτ1 αret hα0 hα1
  obtain ⟨C1₀, CL⟩ := uniform_compare_legs' q ⟨hq0, hq1⟩ aH κm κp ρ₀ cK D Cm ym b B K hD0 hκ' hρ
    hb hym m' hm' Hn S hHn hSm hS1 τ hτ0 hτ1 αret hα0 hα1
  obtain ⟨-, -, hRS⟩ := uniform_return_step κm κp ρ₁ ym Cmp cK hκ' ⟨hρ₁0, hρ₁κ⟩ hym hCmp0
  obtain ⟨Clog, -, hAnRS⟩ := hRS m' S (by omega) hSm hS1 q Hn τ αret hq0.le hq1 hHn hτ0 hτ1
    hα0 hαt
  -- `C₁` and `R_*`
  obtain ⟨C1, hC1d⟩ : ∃ C1 : ℝ, C1 = max (max (max 834 C1E) (max C1₀ (400 * Cκ)))
      (max (max ((3 + 100 * Cinit) / ηsrc) (70 * (4 + max εi 0 + Real.log (2 * max Kf 1)) / αret))
        (max (4000 * max cK 1) (max Clog (4 * Real.log κp)))) := ⟨_, rfl⟩
  have hC1a : 834 ≤ C1 := by
    rw [hC1d]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC1b : C1E ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC1c : C1₀ ≤ C1 := by
    rw [hC1d]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hC1κ : 400 * Cκ ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hC1e : (3 + 100 * Cinit) / ηsrc ≤ C1 := by
    rw [hC1d]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC1f : 70 * (4 + max εi 0 + Real.log (2 * max Kf 1)) / αret ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC1g : max (4000 * max cK 1) (max Clog (4 * Real.log κp)) ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Rs, hRsd⟩ : ∃ Rs : ℝ, Rs = max (max 2 ((4 + 100 * Cinit) / ηsrc)) (141 / αret) :=
    ⟨_, rfl⟩
  have hRs2 : 2 ≤ Rs := by rw [hRsd]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hRsη : (4 + 100 * Cinit) / ηsrc ≤ Rs := by
    rw [hRsd]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hRsα : 141 / αret ≤ Rs := by rw [hRsd]; exact le_max_right _ _
  refine ⟨C1, by linarith, Rs, by linarith, ?_⟩
  intro Ck
  have hCkp0 : 0 ≤ max Ck 0 := le_max_right _ _
  have E1 := E1 (max Ck 0) hCkp0
  have E2 := E2 αret hα0 ηsrc hη0 hηC
  -- `H₁₂₀⁺`, then `W`, `δ_k⁰` of `runLeg_good_all'`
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
  -- `λ_op, D₁, λ_A, A∘`, then `A_n` of `runLeg_good_all'`
  obtain ⟨lamOp, D1, lamA, hlo0, hlo1, hlA, hlAD, A0, hA0, An, hAn, E2⟩ := E2 δk hδk hδkle
  refine ⟨An, hAn, fun gp e1 e2 e3 e4 hAc1 => ?_⟩
  obtain ⟨Ak, Ce, hAk, hCe, E1⟩ := E1 An hAn
  -- only the last form of the two families of bounds is kept; then the guard is substituted
  rename' E1 => E1k, E2 => E2k
  repeat clear E1
  repeat clear E2
  subst e1 e2 e3 e4
  rename' E1k => E1, E2k => E2
  have hgp' : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac := ⟨hq0, hq1, hJ1, hAc1⟩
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
  obtain ⟨cpE1, aE1, hcpE1, haE1, E1⟩ :=
    E1 Cin₀ A0 (max Ap₀ Ap0) lamA le_rfl hA0 (le_max_left _ _) hlA.le
  obtain ⟨cpE2, aE2, hcpE2, haE2, E2⟩ := E2 (max Ap₀ Ap0) (le_max_right _ _)
    gp rfl rfl rfl rfl hAc1
  -- the tolerances of the node comparisons over the accuracies `w ∈ W`
  have hWne : W.Nonempty := ⟨1, hW1⟩
  obtain ⟨e₀, he₀d⟩ : ∃ e₀ : ℝ, e₀ = W.inf' hWne e0F := ⟨_, rfl⟩
  obtain ⟨η₀, hη₀d⟩ : ∃ η₀ : ℝ, η₀ = W.inf' hWne η0F := ⟨_, rfl⟩
  obtain ⟨Λ₀, hΛ₀d⟩ : ∃ Λ₀ : ℝ, Λ₀ = W.inf' hWne Λ0F := ⟨_, rfl⟩
  have he₀ : 0 < e₀ := by rw [he₀d, Finset.lt_inf'_iff]; exact fun w hw => he0F w (hWpos w hw)
  have hη₀ : 0 < η₀ := by rw [hη₀d, Finset.lt_inf'_iff]; exact fun w hw => hη0F w (hWpos w hw)
  have hΛ₀ : 0 < Λ₀ := by rw [hΛ₀d, Finset.lt_inf'_iff]; exact fun w hw => hΛ0F w (hWpos w hw)
  have he₀w : ∀ w ∈ W, e₀ ≤ e0F w := fun w hw => by rw [he₀d]; exact Finset.inf'_le _ hw
  have hη₀w : ∀ w ∈ W, η₀ ≤ η0F w := fun w hw => by rw [hη₀d]; exact Finset.inf'_le _ hw
  have hΛ₀w : ∀ w ∈ W, Λ₀ ≤ Λ0F w := fun w hw => by rw [hΛ₀d]; exact Finset.inf'_le _ hw
  -- the comparison along the legs at `e₀`; the step at a return at `A_n`
  obtain ⟨cpL, δjL, a0L, hcpL, hδjL, ha0L, AFL, CL⟩ := CL gp rfl hJ1 hAc1 C1 Rs hC1c hRs2 An hAn
    e₀ he₀
  obtain ⟨Crs, srs, m₀rs, hCrs, hsrs, hStep⟩ := hAnRS An hAn
  -- (18.4), (6.1) and line 2 of (6.23) along the legs, with jumps `2C·r_iγ`; one step
  obtain ⟨CsM, hCsM, cvol, hcvol, AFM, MR⟩ := masses_returns' gp hgp' aH D ρ₁ (2 * Ce) hD0
    ⟨hρ₁0, hρ₁h⟩
  obtain ⟨CMd, hCMd, AFD, MD⟩ := legs_massDrift gp hgp' aH D hD0
  obtain ⟨CsG, CG, hCsG, hCG, GLn⟩ := legs_gapLine gp hgp' aH D 1 (2 * Ce) hD0 one_pos
    (by positivity)
  obtain ⟨AFG, GLn⟩ := GLn qin hqin.1 hqin.2
  obtain ⟨AFO, OS⟩ := uniform_oneStep_leg gp.q ⟨hq0.le, hq1⟩ aH
  -- the volume, jump and rank coefficients
  obtain ⟨gap, hgapd⟩ : ∃ gap : ℝ, gap = min (gp.q - qin) (gp.q - gp.q ^ 2) := ⟨_, rfl⟩
  have hgap0 : 0 < gap := by
    rw [hgapd]
    exact lt_min (by linarith [hqin.2]) (by nlinarith)
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = min (min (min (1 / 2) ρ₁) (min cvol (1 / (|m₀rs| + 1))))
      (min (min (1 / (16 * CsM)) (η₀ / (4 * CMd)))
        (min (gap / (3 * (CsG * gp.J + 1))) (gap / (3 * (CG + 1))))) := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hud]
    exact lt_min (lt_min (lt_min (by norm_num) hρ₁0) (lt_min hcvol (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (by positivity) (by positivity)))
  obtain ⟨cp, hcpd⟩ : ∃ cp : ℝ, cp = min (min (min cpE1 cpE2) (1 / max Kf 1)) (min cpL (u ^ 2)) :=
    ⟨_, rfl⟩
  obtain ⟨δj, hδjd⟩ : ∃ δj : ℝ, δj = min (min δjL (1 / (16 * CsM)))
      (min (Λ₀ / (2 * Crs)) (gap / (3 * (2 * Ce + 1)))) := ⟨_, rfl⟩
  obtain ⟨a0, ha0d⟩ : ∃ a0 : ℝ, a0 = min (min aE1 aE2) (min a0L (min (srs / 2)
      ((1 - gp.q) / (4 * Crs)))) := ⟨_, rfl⟩
  have hcp : 0 < cp := by
    rw [hcpd]
    exact lt_min (lt_min (lt_min hcpE1 hcpE2) (by positivity)) (lt_min hcpL (by positivity))
  have hδj : 0 < δj := by
    rw [hδjd]
    exact lt_min (lt_min hδjL (by positivity)) (lt_min (by positivity) (by positivity))
  have ha0 : 0 < a0 := by
    rw [ha0d]
    exact lt_min (lt_min haE1 haE2) (lt_min ha0L (lt_min (by positivity)
      (div_pos (by linarith) (by positivity))))
  refine ⟨cp, δj, a0, hcp, hδj, ha0, ?_⟩
  have hcp1 : cp ≤ cpE1 := by
    rw [hcpd]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcp2 : cp ≤ cpE2 := by
    rw [hcpd]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha1 : a0 ≤ aE1 := by rw [ha0d]; exact (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : a0 ≤ aE2 := by rw [ha0d]; exact (min_le_left _ _).trans (min_le_right _ _)
  have E1 := E1 cp a0 hcp hcp1 ha0 ha1 gp rfl C1 Rs hC1b (by linarith)
  obtain ⟨AFE2, E2⟩ := E2 cp a0 hcp hcp2 ha0 ha2
  -- the field threshold `A_F⁰` and the size threshold `N₀`
  refine ⟨max (max (max AFE2 AFL) (max AFM AFD)) (max (max AFG AFO) 0), fun AF hAF => ?_⟩
  have hAF1 : max (max AFE2 AFL) (max AFM AFD) ≤ AF := (le_max_left _ _).trans hAF
  have hAF2 : max (max AFG AFO) 0 ≤ AF := (le_max_right _ _).trans hAF
  obtain ⟨NE2, E2⟩ := E2 AF ((le_max_left _ _).trans ((le_max_left _ _).trans hAF1))
  obtain ⟨NL, CL⟩ := CL AF ((le_max_right _ _).trans ((le_max_left _ _).trans hAF1))
  obtain ⟨NM, MR⟩ := MR AF ((le_max_left _ _).trans ((le_max_right _ _).trans hAF1))
  obtain ⟨ND, MD⟩ := MD AF ((le_max_right _ _).trans ((le_max_right _ _).trans hAF1))
  obtain ⟨NG, GLn⟩ := GLn AF ((le_max_left _ _).trans ((le_max_left _ _).trans hAF2))
  obtain ⟨NO, OS⟩ := OS AF ((le_max_right _ _).trans ((le_max_left _ _).trans hAF2))
  refine ⟨max (max (max NE2 NL) (max NM ND)) (max (max NG NO) (max 5 (4 / η₀))), ?_⟩
  intro l _ n Ωs _ P _ R Ng tw T rk cg G0 m A hR hH hcomp hHop hT hT0 hT1 hRsT hlog hTJ hγl hcpγ
    hδjγ ha0γ hord hsep hacc hcg hAm hent
  have hcpu : cp ≤ u ^ 2 := by rw [hcpd]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hcpK : cp ≤ 1 / max Kf 1 := by rw [hcpd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hcpL' : cp ≤ cpL := by rw [hcpd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδjL' : δj ≤ δjL := by rw [hδjd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδjM : δj ≤ 1 / (16 * CsM) := by
    rw [hδjd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδjΛ : δj ≤ Λ₀ / (2 * Crs) := by
    rw [hδjd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδjg : δj ≤ gap / (3 * (2 * Ce + 1)) := by
    rw [hδjd]; exact (min_le_right _ _).trans (min_le_right _ _)
  have ha0L' : a0 ≤ a0L := by rw [ha0d]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ha0s : a0 ≤ srs / 2 := by
    rw [ha0d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha0q : a0 ≤ (1 - gp.q) / (4 * Crs) := by
    rw [ha0d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact first_run gp hq1 hJ1 aH κm κp ρ₀ cK D qin εi Kf Cm ym b B low K hD hκ' hρ hqin hlow
      hym
    Cmp (le_max_left _ _) mlo' mhi' b' B' Cε W hW1 hWpos RsF e0F η0F Λ0F Rst hRsF hRstd hNCF
    Cinit hCinit hCinit2 Cj Hc hHc Dj Hp0 Hp60 Hp hHpv0 hHpv60 hHp60D m' δn Hn S Cκ τ αret ηsrc
    hτ0 hτ4 hα0 hα1 hη0 C1 Rs Clog hC1a hC1κ hC1e hC1f hC1g hRs2 hRsη hRsα Ck H120p δk lamOp
    lamA A0 An (max Ap₀ Ap0) Ak Ce Cin₀ hH120D hCe e₀ η₀ Λ₀ he₀ hη₀ hΛ₀ he₀w hη₀w hΛ₀w Crs srs
    m₀rs hCrs hStep CsM cvol CMd CsG CG hCsM hCMd hCsG hCG gap u cp δj a0 cpL δjL a0L hgapd hgap0
    hud hu0 hcpu hcpK hcpL' hδjL' hδjM hδjΛ hδjg ha0L' ha0s ha0q AF NE2 NL NM ND NG NO _
    ((le_max_right _ _).trans hAF2)
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    E1 E2 CL MR MD GLn OS l n Ωs P R Ng tw T rk cg G0 m A hR hH hcomp hHop hT hT0 hT1 hRsT hlog
    hTJ hγl hcpγ hδjγ ha0γ hord hsep hacc hcg hAm hent

end Anderson2D.Inner
