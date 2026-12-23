module

public import Anderson2D.Inner.CompareLegs
public import Anderson2D.Inner.GuardMargin
public import Anderson2D.Inner.GuardStart
public import Anderson2D.Inner.RunUnif
public import Anderson2D.Resp.TransferUnif
public import Anderson2D.Trans.HostAdapter
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.OrdLegs
public import Anderson2D.Trans.PathSpaces
public import Anderson2D.Trans.Rows
public import Anderson2D.Trans.Run

/-!
# The ordinary returns

Every ordinary return is reached with the stopped estimates.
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

/-! ### The legs of a run stay in the margin guard -/

set_option maxHeartbeats 1000000 in
-- the constants of the run and of the exit of one leg are chosen in one declaration
/-- *First contact on the legs* (§18.2 [re:uniform] with the exit bound of one leg, §9.2.4
[sc-B19-12]): on the warm entrance, with node `0` of leg `0` in the margin guard, outside
conditional probability `V^{−75}` every node of every leg `p < J`, both ends included, is alive in
the margin guard of the guard `(1/8, c, H, K_V, c)`. -/
private theorem ordRun_firstContact (aH κm κp ρ₀ cK D qin εi Kf Cm ym b B : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hD : 80 ≤ D) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2)
    (hqin : 0 ≤ qin ∧ qin ≤ 1 / 32) (hb : 0 < b ∧ b ≤ B) (hlow : 0 ∈ low ∧ 60 ∈ low)
    (hym : 1 ≤ ym) :
    ∃ KV₀ : ℝ, ∀ KV : ℝ, KV₀ ≤ KV → ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ cJ : ℝ, c₀ ≤ cJ →
    ∃ k₀ : ℕ, ∀ m' : ℕ, k₀ ≤ m' → 600 ≤ m' →
    ∀ τ : ℝ, 0 < τ → τ ≤ min (1 / 40000) (1 / (1000 * ((m' : ℝ) + 15))) →
    ∀ αret : ℝ, 0 < αret → αret ≤ τ / 10 ^ 5 →
    ∃ C1 : ℝ, 834 ≤ C1 ∧ ∃ Rs : ℝ, 2 ≤ Rs ∧ ∀ Ck : ℝ, ∃ Hlow : ℝ, 1 ≤ Hlow ∧
    ∀ Ac : ℝ, Hlow ≤ Ac → ∃ cp δj a0 : ℝ, 0 < cp ∧ 0 < δj ∧ 0 < a0 ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (G0 : Spatial.CellGrid l) (m : ℂ)
      (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → R.ret R.J < n →
      (∀ i, RunHyps (R.leg i) ⟨1 / 8, cJ, Ac, KV, cJ⟩ aH Ng N0 AF D) →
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
      MeasurableSet[gridPast (R.ret 0)] A →
      (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
          low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' Ck G0 ∧
        ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
      (∀ ω ∈ A, ordLegs_In R ω 0 0) →
      CondFail l (gridMeasure P) A
        {ω | ¬ ∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p, ordLegs_In R ω p j} 75 := by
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
  obtain ⟨Cinit, hCinit, hCinit2, Cj, hCj, E1⟩ := uniform_legEntries' (1 / 8) hq aH κm κp ρ₀ cK D
    qin εi Kf Cm ym b B low K hD hκ' hρ hqin8 hb hlow hym 6 (by norm_num)
  obtain ⟨Hc, hHc, Dj, E2⟩ := runLeg_good_all' (1 / 8) hq aH κm κp ρ₀ cK D mlo' mhi' b' B'
    Cinit 6 Cε Rst hD0 hκ' ⟨hmlo', hmm'⟩ ⟨hb'0, hbB'⟩ hCinit (by norm_num) hCε hRst1
  have hHc0 : 0 < Hc 0 := hHc 0 (by simp)
  -- the exit of one leg
  set mhie : ℝ := max mhi' (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) with hmhie
  have hmhie0 : 0 ≤ mhie := le_trans (by positivity) (le_max_right _ _)
  obtain ⟨He, hHe, De, KVe, LE⟩ := leg_exit aH D κm κp mlo' mhie b' B' Cinit 6 Cε Rst hD0 hκ'
    ⟨hmlo', hmm'.trans (le_max_left _ _)⟩ ⟨hb'0, hbB'⟩ hCinit (by norm_num) hCε hRst1
  have hHe0 : 0 < He 0 := hHe 0 (by simp)
  refine ⟨max KVe (144 * mhie), fun KV hKV => ?_⟩
  have hKVe : KVe ≤ KV := (le_max_left _ _).trans hKV
  have hKVm : 144 * mhie ≤ KV := (le_max_right _ _).trans hKV
  obtain ⟨Slo, hSlo, E2⟩ := E2 KV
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
  intro τ hτ0 hτ1 αret hα0 hα1
  have hτ4 : τ ≤ 1 / 40000 := hτ1.trans (min_le_left _ _)
  have hαt : αret ≤ τ / 100 := hα1.trans (by linarith only [hτ0])
  obtain ⟨ηsrc, hηsrc⟩ : ∃ ηsrc : ℝ, ηsrc = 1 / (401 * (Cκ + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < ηsrc := by rw [hηsrc]; positivity
  have hηC : (Cκ + 1) * ηsrc < 1 / 400 := by
    have hC : Cκ + 1 ≠ 0 := by positivity
    have e : (Cκ + 1) * (1 / (401 * (Cκ + 1))) = 1 / 401 := by field_simp
    rw [hηsrc, e]
    norm_num
  obtain ⟨C1E, hC1E, E1⟩ := E1 m' Hn S hm' hHn hSm hS1 τ hτ0 hτ1 αret hα0 hα1
  obtain ⟨-, -, hRS⟩ := uniform_return_step κm κp ρ₁ ym Cmp cK hκ' ⟨hρ₁0, hρ₁κ⟩ hym hCmp0
  obtain ⟨Clog, -, hAnRS⟩ := hRS m' S (by omega) hSm hS1 (1 / 8) Hn τ αret (by norm_num)
    (by norm_num) hHn hτ0 hτ1 hα0 hαt
  -- `C₁` and `R_*`
  obtain ⟨C1, hC1d⟩ : ∃ C1 : ℝ, C1 = max (max (max 834 C1E) (400 * Cκ))
      (max (max ((3 + 100 * Cinit) / ηsrc) (70 * (4 + max εi 0 + Real.log (2 * max Kf 1)) / αret))
        (max (max (4000 * max cK 1) (max Clog (4 * Real.log κp))) (max εi 0 + 1))) := ⟨_, rfl⟩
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
  have hC1g : max (4000 * max cK 1) (max Clog (4 * Real.log κp)) ≤ C1 := by
    rw [hC1d]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC1h : max εi 0 + 1 ≤ C1 := by
    rw [hC1d]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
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
  obtain ⟨Ak, Ce, hAk, hCe, E1⟩ := E1 An hAn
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
  obtain ⟨Cin₀, Ap₀, E1r⟩ := E1 Hc Hp H120p δk δn lamOp hHc hHpK hHK
    (hmarg Hc Hp H120p hHc hHpM hH120M) hδk hδk1 hδn0 hδn1 hlo0 hlo1 hδkC hδkD
  obtain ⟨Cin₁, Ap₁, E1e⟩ := E1 He Hq H120e δke δne lamOpe hHe hHqK hHKe
    (hmarg He Hq H120e hHe hHqM hH120Me) hδke hδke1 hδne0 hδne1 hloe0 hloe1 hδkCe hδkDe
  obtain ⟨Ap0, E2⟩ := E2 Cin₀
  obtain ⟨Ap2, LE⟩ := LE Cin₁
  obtain ⟨Apr, hApr⟩ : ∃ Apr : ℝ, Apr = max Ap₀ Ap0 := ⟨_, rfl⟩
  obtain ⟨Ape, hApe⟩ : ∃ Ape : ℝ, Ape = max (max Ap₁ Ap2) 0 := ⟨_, rfl⟩
  have hApe0 : 0 ≤ Ape := by rw [hApe]; exact le_max_right _ _
  have hApe1 : Ap₁ ≤ Ape := by rw [hApe]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hApe2 : Ap2 ≤ Ape := by rw [hApe]; exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨cpE1, aE1, hcpE1, haE1, E1r⟩ :=
    E1r Cin₀ A0 Apr lamA le_rfl hA0 (by rw [hApr]; exact le_max_left _ _) hlA.le
  obtain ⟨cpE3, aE3, hcpE3, haE3, E1e⟩ := E1e Cin₁ A0e Ape lamAe le_rfl hA0e hApe1 hlAe.le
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
  obtain ⟨cpE2, aE2, hcpE2, haE2, E2⟩ :=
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
  -- the step at a return, (18.4), (6.1), line 2 of (6.23), one step, the envelope
  obtain ⟨Crs, srs, m₀rs, hCrs, hsrs, hStep⟩ := hAnRS An hAn
  obtain ⟨CsM, hCsM, cvol, hcvol, AFM, MR⟩ := masses_returns' gp hgp' aH D ρ₁ (2 * Ce) hD0
    ⟨hρ₁0, hρ₁h⟩
  obtain ⟨CMd, hCMd, AFD, MD⟩ := legs_massDrift gp hgp' aH D hD0
  obtain ⟨CsG, CG, hCsG, hCG, GLn⟩ := legs_gapLine gp hgp' aH D 1 (2 * Ce) hD0 one_pos
    (by positivity)
  obtain ⟨AFG, GLn⟩ := GLn qin hqin.1 (by rw [hgpq]; exact hqin8.2)
  obtain ⟨AFO, OS⟩ := uniform_oneStep_leg (1 / 8) ⟨hq.1.le, hq.2⟩ aH
  obtain ⟨CX, hCX, cvol2, hcvol2, EN⟩ := restart_envelope' (1 / 8) cJ KV cJ hq hcJ1 aH D hD0
  obtain ⟨AFN, EN⟩ := EN gp hgpq hgpJ (by rw [hgpd]) (by rw [hgpd])
  -- the volume, jump and rank coefficients
  have hsmall : ∃ u : ℝ, 0 < u ∧ u ≤ 1 / 2 ∧ u ≤ ρ₁ ∧ u ≤ cvol ∧ u ≤ cvol2 ∧ u ≤ cve ∧
      u ≤ 1 / (|m₀rs| + 1) ∧ u ≤ 1 / (|mc| + 1) ∧ u ≤ 1 / (16 * CsM) ∧ u ≤ ηt / (4 * CMd) ∧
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
    obtain ⟨u, hu, h⟩ := hfin [1 / 2, ρ₁, cvol, cvol2, cve, 1 / (|m₀rs| + 1), 1 / (|mc| + 1),
      1 / (16 * CsM), ηt / (4 * CMd), 1 / (48 * (CsG * cJ + 1)), 1 / (48 * (CG + 1)),
      e₀ / (4 * CM), 1 / max Kf 1, 1 / (CX + 1) ^ 2] (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl
        all_goals positivity)
    refine ⟨u, hu, h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
      h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
      h _ (by simp), h _ (by simp), h _ (by simp)⟩
  obtain ⟨u, hu0, hu2, huρ, huv, huv2, huve, hum, humc, huM, huD, huG1, huG2, huC, huK, huX⟩ :=
    hsmall
  obtain ⟨cp, hcpd⟩ : ∃ cp : ℝ, cp = min (min (min cpE1 cpE2) cpE3)
      (min (u ^ 2) (Real.exp (-(2048 * CX ^ 2 + 100)))) := ⟨_, rfl⟩
  obtain ⟨δj, hδjd⟩ : ∃ δj : ℝ, δj = min (min (1 / (16 * CsM)) (Λ₀ / (2 * Crs)))
      (min (min (Λc / (2 * Crs)) (e₀ / (8 * Crs * CM))) (1 / (48 * (2 * Ce + 1)))) := ⟨_, rfl⟩
  obtain ⟨a0, ha0d⟩ : ∃ a0 : ℝ, a0 = min (min aE1 aE2) (min aE3 (min (srs / 2)
      ((1 - 1 / 8) / (4 * Crs)))) := ⟨_, rfl⟩
  have hcp : 0 < cp := by
    rw [hcpd]
    exact lt_min (lt_min (lt_min hcpE1 hcpE2) hcpE3) (lt_min (by positivity) (Real.exp_pos _))
  have hδj : 0 < δj := by
    rw [hδjd]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have ha0 : 0 < a0 := by
    rw [ha0d]
    exact lt_min (lt_min haE1 haE2) (lt_min haE3 (lt_min (by positivity)
      (div_pos (by norm_num) (by positivity))))
  refine ⟨cp, δj, a0, hcp, hδj, ha0, ?_⟩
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
  have ha3 : a0 ≤ aE3 := by rw [ha0d]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ha0s : a0 ≤ srs / 2 := by
    rw [ha0d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha0q : a0 ≤ (1 - 1 / 8) / (4 * Crs) := by
    rw [ha0d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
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
  intro l _ n Ωs _ P _ R Ng tw T rk G0 m A hR hn hH hcomp hHop hT hT0 hT1 hRsT hlog hTJ hγl hcpγ
    hδjγ ha0γ hord hsep hacc hAm hent hstart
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
  have hm₀ : m₀rs ≤ 1 / (R.leg 0).γ := habs _ hum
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
  choose cg hcg0 using fun i => highImprove_grid l (Spatial.ellAt (1 / (R.leg 0).γ) (T i)) (hℓ1 i)
  have hcg : ∀ i, (cg i).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T i)) := fun i =>
    ordLegs_comparable_mono (cg i) (zero_le_one.trans (hℓ1 i)) (by linarith only [hκ14])
      (by linarith only [hκp]) (hcg0 i).1
  obtain ⟨hE1a, hE1b⟩ := E1r AF _ l n Ωs R Ng tw T rk cg G0 m A hR hH hHop hT hT0 hT1 hRsT hlog
    hTJ hγl hcpγ ha0γ hord hsep hacc hcg hentE
  obtain ⟨-, hE1d⟩ := E1e AF _ l n Ωs R Ng tw T rk cg G0 m A hR hH hHop hT hT0 hT1 hRsT hlog
    hTJ hγl hcpγ ha0γ hord hsep hacc hcg hentE
  -- the events `G_j`: the warm entrance and the common event at the return `j + 1 ≤ J`
  have hRGm : ∀ i, 1 ≤ i → MeasurableSet[gridPast (R.ret i)]
      {ω | RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i} := fun i hi =>
    ord_retGood_meas R hR gp aH Ng _ AF D hH cg T αret gp.q Hn An m' S m ρ₀ κm hi
  obtain ⟨Gj, hGjd⟩ : ∃ Gj : ℕ → Set (GridSpace (Site l) n Ωs), Gj = fun i =>
      if i < R.J then A ∩ {ω | RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm (i + 1)} else ∅ :=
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
      i < R.J ∧ ω ∈ A ∧ RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm (i + 1) := by
    intro i ω
    rw [hGjd]
    dsimp only
    split_ifs with h
    · simp only [h, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq]
    · simp only [h, false_and, Set.mem_empty_iff_false]
  have hLT : ∀ i ω, ω ∈ Gj i →
      OpNormLe (R.legQ ω (i + 1) (R.ret (i + 1)) - R.legQ ω i (R.ret (i + 1)))
        (2 * Ce * ((rk i : ℝ) * (R.leg 0).γ)) ∧
      ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₁ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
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
  -- the global failure events: (18.4), (6.1), line 2 of (6.23), the draws
  have hMRr := MR l n Ωs P R Ng (1 / 8) m rk Gj A hR (hmono NM hNM) (hvol cvol huv) hGjm
    (fun i ω hω => (hLT i ω hω).2) hAm (fun ω hω => (hent ω hω).2.2)
  have hMDr := MD l n Ωs P R Ng (uniform_legGrid R cg κm κp) A hR (hmono ND hND) hJl2 hAm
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
      {ω | ¬ UnifGood (R.datAt ω (i - 1) (R.ret i)) (cg i) (R.nc (i - 1))
        (fun c => R.comp (i - 1) c ω) αret (T i) gp.q Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4)} :=
    ⟨_, rfl⟩
  have hBdm : ∀ i, 1 ≤ i → MeasurableSet[gridPast (R.ret i)] (Bd i) := fun i hi => by
    rw [hBdd]
    exact ordLegs_forbidden_meas R hR gp aH Ng _ AF D hH cg T αret gp.q Hn An m' S m ρ₀ hi
  -- the rates of (18.4), the tolerance of (6.1) and the one-step size
  have hsum0 : 0 ≤ (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hγ0.le
  have hδjM : δj ≤ 1 / (16 * CsM) := by
    rw [hδjd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδjΛ : δj ≤ Λ₀ / (2 * Crs) := by
    rw [hδjd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδjc : δj ≤ Λc / (2 * Crs) := by
    rw [hδjd]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδje : δj ≤ e₀ / (8 * Crs * CM) := by
    rw [hδjd]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδjg : δj ≤ 1 / (48 * (2 * Ce + 1)) := by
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
  have hΛle : ∀ L : ℝ, δj ≤ L / (2 * Crs) → Λ ≤ L := fun L hL => by
    rw [hΛd]
    calc 2 * Crs * ((∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ) ≤
          2 * Crs * (L / (2 * Crs)) :=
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
  have hGr : ∀ i < R.J, (uniform_legGrid R cg κm κp (R.ret (i + 1) - R.ret 0)).Comparable κm κp
      (Spatial.ellAt (1 / (R.leg 0).γ)
        (gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)))) := by
    intro i hi
    unfold uniform_legGrid
    rw [(uniform_legIdx_ret R hret hi).1, hk, ← hT (i + 1)]
    obtain ⟨e₁, e₂, heq, hc, -⟩ := uniform_cycGrid_spec (cg (i + 1)) κm κp _ (hcg (i + 1))
    rw [heq]
    exact hc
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
      (trackStopAt (R.legTrack (uniform_legGrid R cg κm κp) ω) k).BasicHyp (1 / (R.leg 0).γ)
          κm κp (9 / 32 * ρ₁ ^ 2) (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0) (K 60) k ∧
        (trackStopAt (R.legTrack (uniform_legGrid R cg κm κp) ω) k).MassDrift ηt k ∧
        (trackStopAt (R.legTrack (uniform_legGrid R cg κm κp) ω) k).Returns (1 / (R.leg 0).γ)
          κm κp 1 Λ lam k := by
    intro ω hω k hkJ hact hband hfree
    obtain ⟨⟨-, -, ⟨hmC, hymm, -⟩, -⟩, -⟩ := hent' ω hω
    obtain ⟨hcons, -⟩ := R.legTrack_consistent (uniform_legGrid R cg κm κp) gp aH Ng _ AF D hR
      (hH 0) hAF0 ω
    have hstep := fun j hj => OS l n Ωs R gp Ng D (uniform_legGrid R cg κm κp) ω j hR
      (hmono NO hNO) hgpq hj
    have hRH : ∀ i < R.J, ω ∉ Bd (i + 1) →
        EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0) - 1))
          (R.ret 0 + (R.ret (i + 1) - R.ret 0))) m ρ₁ (1 / 4) →
        (uniform_legGrid R cg κm κp (R.ret (i + 1) - R.ret 0)).ReturnHyp
          ((R.legTrack (uniform_legGrid R cg κm κp) ω).pre (R.ret (i + 1) - R.ret 0))
          ((R.legTrack (uniform_legGrid R cg κm κp) ω).dat (R.ret (i + 1) - R.ret 0))
          (lam (R.ret (i + 1) - R.ret 0)) := by
      intro i hi hB hE
      have hUG : UnifGood (R.datAt ω i (R.ret (i + 1))) (cg (i + 1)) (R.nc i)
          (fun c => R.comp i c ω) αret (T (i + 1)) gp.q Hn An (4 * m') (m' + 10) S m ρ₀
          (1 / 4) := by
        rw [hBdd] at hB
        have h := not_not.1 hB
        simpa only [Nat.add_sub_cancel] using h
      rw [(uniform_legIdx_ret R hret hi).2, hk] at hE
      rw [hlamj i hi]
      have hTi := hTle (i + 1) (by omega) (by omega)
      refine ordLegs_retStep gp κm κp ρ₁ cK ym Cmp τ αret Hn An Clog Crs srs m₀rs C1 tw a0
        m' S ?_ R hR cg T rk m ρ₀ ω i hi ((hH i).2.2.2.1 ω).1 hγ0 hγ1 hm₀
        (hvol 1 (hu2.trans (by norm_num))) hl2 hργ hlog hC1g hκp hτ0 hτ4 hα0 hα1 hCrs
        (by rw [hgpq]; norm_num) ha0s (by rw [hgpq]; exact ha0q) hymm hmC hT (hT1.trans hTi.1)
        (hTi.2.trans hTJ) (ha0γ i) (hHop i ω) (fun c hc => hord i c ω hc)
        (fun c c' hc hc' hne => hsep i c c' ω hc hc' hne) (fun c hc => hacc i c ω hc)
        (hcg (i + 1)) hUG hE
      rw [hgpq]
      exact hStep
    have hB := uniform_stop_basic R hR hγ0 (uniform_legGrid R cg κm κp) ω k m ρ₁ (ηt / 2)
      (Ng ^ (-(17 : ℝ))) tw qin εi Kf Cmp ym ρ₀ b B κm κp G0 low K hκ' ⟨hρ₁0, hρ₁κ⟩ hym hργ h2γ
      hlogJ hTJ' hl2 hε3 hkJ hact hband hstep (hent' ω hω) (hroot ω hω) (hBase0.2 ω) hlow
    refine ⟨hB, ?_, ?_⟩
    · have h := uniform_stop_drift R (uniform_legGrid R cg κm κp) ω k m ρ₁ (ηt / 2)
        (Ng ^ (-(17 : ℝ))) hε0 hε2 hcons hact hband hstep
      rwa [show 2 * (ηt / 2) = ηt by ring] at h
    · exact uniform_stop_returns R hret (uniform_legGrid R cg κm κp) ω k m ρ₁ (ηt / 2) κm κp 1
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
  have hSC := SC l n Ωs P R Ng ηt Λ (uniform_legGrid R cg κm κp) (fun j _ => lam j)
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
      exact (hE1b ω hωA p (Finset.mem_Icc.2 ⟨hp0, hp.le⟩)
        (hRG p (Finset.mem_Icc.2 ⟨hp0, le_rfl⟩))).2 _ le_rfl
  have hstarte : ∀ p, 1 ≤ p → p < R.J → ∀ ω ∈ Ap p, ∀ v : ℝ, Real.exp (7 * τ * T p) ≤ v →
      LegStart ((R.leg p).dat ω 0) (R.leg 0).γ (T p) m' δke δne Cinit A0e Ape lamAe lamOpe 6 He
        Hq H120e Cin₁ v ((2 + 7 * τ) * T p + Real.log 2) (iec p) := by
    intro p hp0 hp ω hω v hv
    obtain ⟨hωA, -, hRG⟩ := (hApmem p ω).1 hω
    have h := (hE1d ω hωA p (Finset.mem_Icc.2 ⟨hp0, hp.le⟩)
      (hRG p (Finset.mem_Icc.2 ⟨hp0, le_rfl⟩))).2 v hv
    have e : iec p = 7 * τ * T p := by
      rw [hiec]
      exact ite_eq_right (by omega)
    rw [e]
    exact h
  -- the start of leg `0` for the exit
  obtain ⟨hE1c, -⟩ := E1e AF _ l n Ωs R Ng tw T rk cg G0 m A hR hH hHop hT hT0 hT1 hRsT hlog
    hTJ hγl hcpγ ha0γ hord hsep hacc hcg hentE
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
  -- the failure of the return step of leg `p`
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
      · refine ordLegs_row_ceil (hHc 0 (by simp)) (hHc 60 (by simp)) ?_ hlt
        rw [Function.update_of_ne (by norm_num)]
        exact hHp60D
      · refine ordLegs_row_ceil (hHc 0 (by simp)) (hHc 120 (by simp)) ?_ hlt
        rw [Function.update_self]
        exact hH120D
    have hTrkC : ∀ ω j, Trk p j ω → ∀ G : Spatial.CellGrid l,
        G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
        LegComp ((R.leg p).dat ω j) (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) G κm κp
          mlo' mhi' b' B' Cε Rst W := by
      intro ω j h G hG
      rw [hTrkd] at h
      have h' := h G hG
      exact ⟨h'.1, fun w hw => h'.2 w (by rw [hWa]; exact Finset.mem_union_left _ hw)⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · -- leg `0` starts at the warm entrance
      have hKf0 : Real.log (max Kf 1) ≤ tw :=
        (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hKfγ).trans hlog
      obtain ⟨r1, r2, r3, r4⟩ := ordLegs_rows_zero htw0 hT1 (by linarith only [hC1a]) hη0 hα0
        hC1e hC1κ hC1f hCinit2 hKf0 (le_max_right _ _) (le_max_right _ _)
      have r1' : (3 + 100 * Cinit) * T 0 + 1 ≤ ηsrc * T (0 + 1) := by rw [hT0]; exact r1
      have r3' : max εi 0 * tw + Real.log (max Kf 1) ≤ 100 * Cinit * T 0 := by
        rw [hT0]; exact r3
      exact (E2 l n Ωs P R Ng T rk cg m 0 (Kf * Real.exp (εi * tw))
        ((2 + max εi 0) * tw + Real.log (2 * max Kf 1)) (max εi 0 * tw + Real.log (max Kf 1))
        (Trk 0) (Ap 0) hR (hmono NE2 hNE2) (hcomp 0) hT hp hTp1 hγl hcpγ (ha0γ 0) (hord 0)
        (hsep 0) (hcg 1) r1' r2 r3' r4 hDj (hApm 0)
        (fun ω hω => by rw [hT0]; exact hE1a ω (hApA 0 hω) _ le_rfl) (hTrkM 0) hTrkC).2
    · obtain ⟨r1, r2, r3⟩ := ordLegs_rows_succ (hC1a.trans (hT1C.trans (hTle p hp0 hp.le).1))
        (hRsT p hp0 hp) hη0 hα0 hτ0 hτ4 hRsη hRsα hCinit
      exact (E2 l n Ωs P R Ng T rk cg m p (Real.exp (7 * τ * T p))
        ((2 + 7 * τ) * T p + Real.log 2) (7 * τ * T p) (Trk p) (Ap p) hR (hmono NE2 hNE2)
        (hcomp p) hT hp hTp1 hγl hcpγ (ha0γ p) (hord p) (hsep p) (hcg (p + 1)) r1
        (hC1κ.trans (hT1C.trans hTp.1)) r2 r3 hDj (hApm p) (fun ω hω => by
          obtain ⟨hωA, -, hRG⟩ := (hApmem p ω).1 hω
          exact (hE1b ω hωA p (Finset.mem_Icc.2 ⟨hp0, hp.le⟩)
            (hRG p (Finset.mem_Icc.2 ⟨hp0, le_rfl⟩))).2 _ le_rfl) (hTrkM p) hTrkC).2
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
  -- every bad point lies in a leg failure or in a global failure event
  refine ordLegs_union (gridMeasure P) l hl4 D hD R.J hJl A _
    (fun p => (Ap p ∩ LegBad R cg T αret gp.q Hn An m' S m ρ₀ κm (Trk p) p) ∪
      (Ep p ∩ Ex p) ∪ (Ep p ∩ Ev p))
    (fun i => if i = 0 then {ω | ¬ (R.legTrack (uniform_legGrid R cg κm κp) ω).CompareHyp
        (CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ))
        (uniform_tauCirc R Bd m ρ₁ (ηt / 2) ω)}
      else if i = 1 then {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
        (∀ i' < i, ω ∈ Gj i') ∧ R.AliveTo ω i j ∧
        ¬ EmpErr (R.datAt ω i j) m ρ₁ (1 / 8 + CsM * (Real.sqrt (pVol l * (R.leg 0).γ) +
          (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ))}
      else if i = 2 then {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
        R.AliveTo ω i j ∧ ¬ (R.legTrack (uniform_legGrid R cg κm κp) ω).MassDrift
          (CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ)) (j - R.ret 0)}
      else if i = 3 then {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧
        (∀ i' < i, ω ∈ Gj i') ∧ R.AliveTo ω i j ∧
        ¬ OpNormLe (R.legQ ω i j)
          (Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0))) * qin +
            (1 - Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0)))) *
              (gp.q ^ 2 + CsG * gp.J * Real.sqrt (R.leg 0).γ) +
            CG * Real.sqrt (pVol l * (R.leg 0).γ) +
            (2 * Ce) * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ)}
      else {ω | ∃ j < n - R.ret 0, ¬ ∀ y, |drawAt ω (R.ret 0 + j) y| ≤ (R.leg 0).x})
    (fun p hp => ?_) (fun i hi => ?_) (fun ω hωA hbad => ?_)
  · -- the measure of the failures of one leg
    have hEpA : Ep p ⊆ Ap p := by
      rw [hEpd]
      exact Set.inter_subset_left
    have h1 : gridMeasure P (A ∩ (Ap p ∩ LegBad R cg T αret gp.q Hn An m' S m ρ₀ κm (Trk p) p)) ≤
        ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) * ((l : ℝ) ^ 2) ^ (-D)) *
          gridMeasure P A :=
      (measure_mono Set.inter_subset_right).trans ((hLb p hp).trans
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
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  · -- the five global events
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl
    · exact hSC
    · exact hMRr
    · exact hMDr
    · exact hGLr
    · exact hG5
  · -- the cover
    by_contra hcon
    rw [not_or, not_exists, not_exists] at hcon
    obtain ⟨hnB, hnG⟩ := hcon
    have hn0 := fun h => hnG 0 ⟨by norm_num, h⟩
    have hn1 := fun h => hnG 1 ⟨by norm_num, h⟩
    have hn2 := fun h => hnG 2 ⟨by norm_num, h⟩
    have hn3 := fun h => hnG 3 ⟨by norm_num, h⟩
    have hn4 := fun h => hnG 4 ⟨by norm_num, h⟩
    simp only [ite_true, show (1 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 0 by norm_num,
      show (2 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 1 by norm_num,
      show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num, ite_false]
      at hn0 hn1 hn2 hn3 hn4
    refine hbad ?_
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
      have hd : 2 * Ce * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ ≤ 1 / 48 := by
        have h6 : (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ ≤
            1 / 16 / (3 * (2 * Ce + 1)) := by
          refine ((mul_le_mul_of_nonneg_right hs hγ0.le).trans (hδjγ.trans hδjg)).trans_eq ?_
          field_simp
          ring
        have h7 := ordLegs_frac (by positivity : (0 : ℝ) ≤ 2 * Ce) (by norm_num : (0 : ℝ) ≤ 1 / 16)
          h6
        rw [← mul_assoc] at h7
        linarith only [h7]
      have hd0 : 0 ≤ 2 * Ce * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ :=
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
    have hCH : (R.legTrack (uniform_legGrid R cg κm κp) ω).CompareHyp e₀
        (uniform_tauCirc R Bd m ρ₁ (ηt / 2) ω) :=
      ordLegs_compare_mono _ (not_not.1 hn0) hrate le_rfl
    obtain ⟨hcons, hsn⟩ := R.legTrack_consistent (uniform_legGrid R cg κm κp) gp aH Ng _ AF D hR
      (hH 0) hAF0 ω
    obtain ⟨F, hFd⟩ : ∃ F : ℕ → ℕ → Prop, F = fun p j =>
        OpNormLe (R.legQ ω p (R.ret p + j)) (3 / 32) ∧
        EmpErr (R.datAt ω p (R.ret p + j)) m ρ₁ (1 / 4) ∧
        ((j < R.ret (p + 1) - R.ret p → ordLegs_AG R ω p j) → Trk p j ω) := ⟨_, rfl⟩
    have hFnode : ∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p,
        (∀ q < p, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k) →
        (∀ k < j, ordLegs_AG R ω p k) → ((R.leg p).st ω j).1 = true →
        (∀ i' < p, RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm (i' + 1)) → F p j := by
      intro p hp j hj hfull hpart hal hG
      rw [hFd]
      dsimp only
      rw [hTrkd]
      refine ordLegs_node κm κp (9 / 32 * ρ₁ ^ 2) (2 * (Cmp + 1) ^ 2 * (2 * κp + 1) ^ 2) b B
        (K 0) (K 60) mlo' mhi' b' B' Cε ηt Λ e₀ Wa hWa1 RsF e0F η0F Λ0F Rst
        ⟨by linarith only [hκ14], by linarith only [hκp]⟩
        (fun w hw => hNCF w (hWapos w hw) l)
        (fun w hw => by rw [hRstd]; exact max_eq_left (hRsF w (hWapos w hw))) hηt0.le
        (fun w hw => hηtη.trans (hη₀w w hw)) hΛ0
        (fun w hw => (hΛle Λ₀ hδjΛ).trans (hΛ₀w w hw)) he₀.le he₀w R hR hγ0 hn
        (uniform_legGrid R cg κm κp) lam hlam Bd Gj ω m ρ₁
        (CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ)) hdraw hcons hsn
        (hstop ω hωA) hband0 hηd hMR' hn2 hGL' hCH p hp j hj hfull hpart hal
        (fun i' hi' => (hGjmem i' ω).2 ⟨by omega, hωA, hG i' hi'⟩) (fun i hi1 hip hB => ?_)
      rw [hBdd] at hB
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact hB (hG i' (by omega)).1
    have hRGIcc : ∀ p, (∀ i' < p, RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm (i' + 1)) →
        ∀ i ∈ Finset.Icc 1 p, RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i := by
      intro p h i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact h i' (by omega)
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
    refine ordLegs_cover R hR ω hn hdraw hsub (hstart ω hωA)
      (fun i => RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i) F hFnode ?_ ?_ ?_
    · -- the global step at the end of leg `p`
      intro p hp hreach hG hnodes hlast
      by_contra hnot
      have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
      have hreachp : R.ret p - R.ret 0 ≤ R.uStop ω :=
        (Nat.sub_le_sub_right hpp.le _).trans hreach
      have hωAp : ω ∈ Ap p := (hApmem p ω).2 ⟨hωA, hreachp, hRGIcc p hG⟩
      refine hnB p ⟨hp, Or.inl (Or.inl ⟨hωAp, hreach, fun j hj => ?_, ?_, hnot⟩)⟩
      · have h := (hnodes j hj).2
        rw [hFd] at h
        exact h.2.2 fun _ => (hnodes j hj).1
      · rw [hFd] at hlast
        obtain ⟨hQ, hE, -⟩ := hlast
        have e : R.ret p + (R.ret (p + 1) - R.ret p) = R.ret (p + 1) := by omega
        rw [e] at hQ hE
        have hℓ0 : 0 ≤ ellOf (R.datAt ω p (R.ret (p + 1))) := by unfold ellOf; positivity
        refine ⟨?_, ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]
          exact ordLegs_opNormLe_mono (by norm_num) (by rw [hgpq]; norm_num) hQ
        · simpa only [Nat.add_sub_cancel] using
            uniform_empErr_mono (min_le_left ρ₀ κm) le_rfl hℓ0 hE
        · simpa only [Nat.add_sub_cancel] using hE
    · -- the entry of leg `p + 1` at its first node
      intro p hp hreach hG hF0
      have hpp : R.ret (p + 1) < R.ret (p + 1 + 1) := hret (Nat.lt_succ_self _)
      have hωAp : ω ∈ Ap (p + 1) := (hApmem _ ω).2 ⟨hωA, hreach, hRGIcc _ hG⟩
      rw [hFd] at hF0
      obtain ⟨hQ, hE, -⟩ := hF0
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
      have hωAp : ω ∈ Ap p := (hApmem p ω).2 ⟨hωA, hreach, hRGIcc p hG⟩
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
        obtain ⟨hQ, hE, hTr⟩ := hFi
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
          refine hnB p ⟨hp, Or.inr ⟨hωEp, ?_⟩⟩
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
      refine hnB p ⟨hp, Or.inl (Or.inr ⟨hωEp, ?_⟩)⟩
      rw [hExd]
      refine ⟨j, hj, hTe, fun h => hno ⟨h.1, ?_⟩⟩
      have h2 := h.2
      rwa [hk0] at h2

/-! ### The run of the ordinary levels on the whole space -/

section Cut

variable {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A run with another base and start that agree at `ω` has the same states there. -/
private theorem ordRun_st (r : Run L n Ωs)
    (H' : GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (z' : GridSpace (Site L) n Ωs → Site L → ℝ) (ω : GridSpace (Site L) n Ωs)
    (hH : H' ω = r.H0 ω) (hz : z' ω = r.z₀ ω) (j : ℕ) :
    ({ r with H0 := H', z₀ := z' } : Run L n Ωs).st ω j = r.st ω j := by
  have hg : ({ r with H0 := H', z₀ := z' } : Run L n Ωs).guard ω = r.guard ω := by
    unfold Run.guard
    simp only [hH]
  change frozenSeq r.g r.γ (({ r with H0 := H', z₀ := z' } : Run L n Ωs).guard ω) r.x r.k₀ z' ω j =
    frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω j
  rw [hg]
  induction j with
  | zero => simp only [frozenSeq, hz]
  | succ j ih =>
    simp only [frozenSeq]
    rw [ih]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The same for the state data. -/
private theorem ordRun_dat (r : Run L n Ωs)
    (H' : GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (z' : GridSpace (Site L) n Ωs → Site L → ℝ) (ω : GridSpace (Site L) n Ωs)
    (hH : H' ω = r.H0 ω) (hz : z' ω = r.z₀ ω) (j : ℕ) :
    ({ r with H0 := H', z₀ := z' } : Run L n Ωs).dat ω j = r.dat ω j := by
  unfold Run.dat
  rw [ordRun_st r H' z' ω hH hz]
  change stateData' (H' ω) r.E r.γ ((r.st ω j).2, r.t j) = _
  rw [hH]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The same for the margin guard. -/
private theorem ordRun_inner (r : Run L n Ωs)
    (H' : GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (z' : GridSpace (Site L) n Ωs → Site L → ℝ) (ω : GridSpace (Site L) n Ωs)
    (hH : H' ω = r.H0 ω) (k : ℕ) :
    innerGuard ({ r with H0 := H', z₀ := z' } : Run L n Ωs) ω k = innerGuard r ω k := by
  unfold innerGuard
  simp only [hH]

/-- The inverse tests at every site are a measurable event of a measurable family of states, for
the zero change on the empty support. -/
private theorem ordRun_tests_meas {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData L}
    (hG : Measurable fun ω => (d ω).G) (a b : ℝ) :
    MeasurableSet {ω | ∀ y, InverseTests (d ω) (0 : Matrix (Site L) (Site L) ℂ) ∅ y a b} := by
  have hB : Measurable fun ω => gB (d ω) (0 : Matrix (Site L) (Site L) ℂ) := by
    unfold gB
    refine PathWarm.tsEvent_inv_meas (Measurable.of_eval_matrix _ fun i j => ?_)
    simp only [add_zero]
    exact (PathWarm.tsEvent_inv_meas hG).eval_matrix
  have hop : ∀ (M : Ω → Matrix (Site L) (Site L) ℂ), (∀ i j, Measurable fun ω => M ω i j) →
      ∀ t, MeasurableSet {ω | OpNormLe (M ω) t} := by
    intro M hM t
    have hC : IsClosed {N : Site L → Site L → ℂ | OpNormLe (Matrix.of N) t} := by
      have e : {N : Site L → Site L → ℂ | OpNormLe (Matrix.of N) t} =
          ⋂ x : Site L → ℂ, {N | ∑ a, ‖∑ b, N a b * x b‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
        ext N
        simp [OpNormLe, mulVec, dotProduct]
      rw [e]
      exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
    have hM' : Measurable fun ω => (fun i j => M ω i j) :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => hM i j
    exact hM' hC.measurableSet
  have e : {ω | ∀ y, InverseTests (d ω) (0 : Matrix (Site L) (Site L) ℂ) ∅ y a b} =
      ⋂ y, ({ω | OpNormLe (projOn (insert y ∅) * gB (d ω) 0 * projOn (insert y ∅)) a} ∩
        {ω | b ≤ (gB (d ω) 0 y y).im}) := by
    ext ω
    simp only [InverseTests, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [e]
  refine MeasurableSet.iInter fun y => (hop _ (fun i j => ?_) a).inter ?_
  · simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun k' _ =>
      hB.eval_matrix.const_mul _).mul_const _
  · exact measurableSet_le measurable_const (Complex.measurable_im.comp hB.eval_matrix)

/-- **The ordinary levels of a run on the whole space.** A coherent multi-leg run whose components
are good on an event `W` of the start has a coherent run with `H` returns which agrees with it on
`W` up to the return `H`, and has no component outside `W` or after the level `H`. -/
private theorem ordRun_cut (R : LegRun L n Ωs) (hR : R.OK) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (W : Set (GridSpace (Site L) n Ωs))
    (hW : MeasurableSet[gridPast (R.ret 0)] W) (H : ℕ) (kh : ℝ)
    (hk : ∀ i ω, HopRange ((R.leg i).H0 ω) kh) (a b : ℕ → ℝ)
    (hcm : ∀ i < H, ∀ c < R.nc i,
      Measurable[gridPast (R.ret i)] fun ω => W.indicator (R.comp i c) ω)
    (hacc : ∀ i < H, ∀ c < R.nc i, ∀ ω ∈ W, (R.acc i c ω ↔
      ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1))) (R.comp i c ω) (R.supp i c ω) x (a i)
        (b i))) :
    ∃ R' : LegRun L n Ωs, R'.OK ∧ R'.J = H ∧ R'.ret = R.ret ∧ R'.leg 0 = R.leg 0 ∧
      (∀ i, RunHyps (R'.leg i) gp aH Ng N0 AF D) ∧ (∀ i ω, HopRange ((R'.leg i).H0 ω) kh) ∧
      (∀ i, R'.nc i = if i < H then R.nc i else 0) ∧
      (∀ i c ω, ω ∈ W → i < H → c < R.nc i →
        R'.comp i c ω = R.comp i c ω ∧ R'.supp i c ω = R.supp i c ω) ∧
      (∀ i c ω, ω ∉ W → R'.comp i c ω = 0 ∧ R'.supp i c ω = ∅) ∧
      (∀ i c, Measurable[gridPast (R.ret i)] fun ω => R'.comp i c ω) ∧
      (∀ i c ω, c < R'.nc i → (R'.acc i c ω ↔ ∀ x, InverseTests (R'.datAt ω i (R.ret (i + 1)))
        (R'.comp i c ω) (R'.supp i c ω) x (a i) (b i))) ∧
      ∀ ω ∈ W, ∀ i ≤ H, (∀ j, (R'.leg i).st ω j = (R.leg i).st ω j) ∧
        (∀ j, (R'.leg i).dat ω j = (R.leg i).dat ω j) ∧
        ∀ k', innerGuard (R'.leg i) ω k' = innerGuard (R.leg i) ω k' := by
  classical
  have hret : StrictMono R.ret := hR.1
  have hk0 : ∀ i, (R.leg i).k₀ = R.ret i := hR.2.1
  have hmeas0 : ∀ i, MeasurableSet[gridPast (R.ret i)] W := fun i =>
    gridPast_mono (hret.monotone (Nat.zero_le _)) _ hW
  obtain ⟨H', hH'd⟩ : ∃ H' : ℕ → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ,
      H' = fun i ω => if ω ∈ W then (R.leg (min i H)).H0 ω else (R.leg 0).H0 ω := ⟨_, rfl⟩
  obtain ⟨z, hz0, hzs⟩ : ∃ z : ℕ → GridSpace (Site L) n Ωs → Site L → ℝ,
      z 0 = (R.leg 0).z₀ ∧ ∀ i, z (i + 1) = fun ω =>
        (({ R.leg i with H0 := H' i, z₀ := z i } : Run L n Ωs).st ω
          (R.ret (i + 1) - R.ret i)).2 :=
    ⟨fun i => Nat.rec (R.leg 0).z₀ (fun i zi ω =>
      (({ R.leg i with H0 := H' i, z₀ := zi } : Run L n Ωs).st ω (R.ret (i + 1) - R.ret i)).2) i,
      rfl, fun _ => rfl⟩
  obtain ⟨leg, hlegd⟩ : ∃ leg : ℕ → Run L n Ωs,
      leg = fun i => { R.leg i with H0 := H' i, z₀ := z i } := ⟨_, rfl⟩
  have hγ : ∀ i, 0 < (leg i).γ := fun i => by
    rw [hlegd]
    exact (hH i).2.2.2.2.1.1
  have hH'0 : H' 0 = (R.leg 0).H0 := by
    funext ω
    rw [hH'd]
    simp
  have hleg0 : leg 0 = R.leg 0 := by
    rw [hlegd]
    change ({ R.leg 0 with H0 := H' 0, z₀ := z 0 } : Run L n Ωs) = R.leg 0
    rw [hH'0, hz0]
  have hBase : ∀ i, (leg i).BaseOK := by
    intro i
    rw [hlegd]
    refine ⟨?_, fun ω => ?_⟩
    · change Measurable[gridPast (R.leg i).k₀] (H' i)
      rw [hk0, hH'd]
      have h1 : Measurable[gridPast (R.ret i)] (R.leg (min i H)).H0 := by
        have h := (hH (min i H)).2.1.1
        rw [hk0] at h
        exact h.mono (gridPast_mono (hret.monotone (min_le_left _ _))) le_rfl
      have h2 : Measurable[gridPast (R.ret i)] (R.leg 0).H0 := by
        have h := (hH 0).2.1.1
        rw [hk0] at h
        exact h.mono (gridPast_mono (hret.monotone (Nat.zero_le _))) le_rfl
      have h3 := hmeas0 i
      let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (R.ret i)
      exact Measurable.ite h3 h1 h2
    · change RealSym (H' i ω)
      rw [hH'd]
      dsimp only
      split_ifs
      exacts [(hH _).2.1.2 ω, (hH 0).2.1.2 ω]
  have hzm : ∀ i, Measurable[gridPast (R.ret i)] (z i) := by
    intro i
    induction i with
    | zero =>
      have h := (hH 0).2.2.1
      rw [hk0] at h
      rw [hz0]
      exact h
    | succ i ih =>
      have hz' : Measurable[gridPast (leg i).k₀] (leg i).z₀ := by
        rw [hlegd]
        change Measurable[gridPast (R.leg i).k₀] (z i)
        rw [hk0]
        exact ih
      have h := ordLegs_state_adapted (leg i) (hγ i) (hBase i) hz' (R.ret (i + 1) - R.ret i)
      have e : (leg i).k₀ + (R.ret (i + 1) - R.ret i) = R.ret (i + 1) := by
        have h1 : (leg i).k₀ = R.ret i := by
          rw [hlegd]
          exact hk0 i
        have h2 : R.ret i ≤ R.ret (i + 1) := hret.monotone (Nat.le_succ i)
        omega
      rw [e, hlegd] at h
      rw [hzs]
      exact h
  have hRH : ∀ i, RunHyps (leg i) gp aH Ng N0 AF D := by
    intro i
    obtain ⟨g1, -, -, -, g5, g6, g7⟩ := hH i
    refine ⟨?_, hBase i, ?_, fun ω => ?_, ?_, ?_, ?_⟩
    · rw [hlegd]; exact g1
    · rw [hlegd]
      change Measurable[gridPast (R.leg i).k₀] (z i)
      rw [hk0]
      exact hzm i
    · rw [hlegd]
      change BaseMat (H' i ω) aH ((L : ℝ) ^ 2)
      rw [hH'd]
      dsimp only
      split_ifs
      exacts [(hH _).2.2.2.1 ω, (hH 0).2.2.2.1 ω]
    · rw [hlegd]; exact g5
    · rw [hlegd]; exact g6
    · rw [hlegd]; exact g7
  have hhop : ∀ i ω, HopRange ((leg i).H0 ω) kh := by
    intro i ω
    rw [hlegd]
    change HopRange (H' i ω) kh
    rw [hH'd]
    dsimp only
    split_ifs
    exacts [hk _ ω, hk 0 ω]
  obtain ⟨nc, hncd⟩ : ∃ nc : ℕ → ℕ, nc = fun i => if i < H then R.nc i else 0 := ⟨_, rfl⟩
  obtain ⟨comp, hcompd⟩ : ∃ comp : ℕ → ℕ → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ,
      comp = fun i c ω => if ω ∈ W ∧ i < H ∧ c < R.nc i then R.comp i c ω else 0 := ⟨_, rfl⟩
  obtain ⟨supp, hsuppd⟩ : ∃ supp : ℕ → ℕ → GridSpace (Site L) n Ωs → Finset (Site L),
      supp = fun i c ω => if ω ∈ W ∧ i < H ∧ c < R.nc i then R.supp i c ω else ∅ := ⟨_, rfl⟩
  obtain ⟨acc, haccd⟩ : ∃ acc : ℕ → ℕ → GridSpace (Site L) n Ωs → Prop,
      acc = fun i c ω => if ω ∈ W then R.acc i c ω else
        ∀ x, InverseTests ((leg i).dat ω (R.ret (i + 1) - R.ret i))
          (0 : Matrix (Site L) (Site L) ℂ) ∅ x (a i) (b i) := ⟨_, rfl⟩
  have hcm' : ∀ i c, Measurable[gridPast (R.ret i)] fun ω => comp i c ω := by
    intro i c
    by_cases h : i < H ∧ c < R.nc i
    · have e : (fun ω => comp i c ω) = fun ω => W.indicator (R.comp i c) ω := by
        funext ω
        rw [hcompd]
        by_cases hω : ω ∈ W
        · simp only [hω, h.1, h.2, and_self, ite_true, Set.indicator_of_mem hω]
        · simp only [hω, false_and, ite_false, Set.indicator_of_notMem hω]
      rw [e]
      exact hcm i h.1 c h.2
    · have e : (fun ω => comp i c ω) = fun _ => 0 := by
        funext ω
        rw [hcompd]
        exact ite_eq_right fun hh => h hh.2
      rw [e]
      exact measurable_const
  have hdatW : ∀ ω ∈ W, ∀ i ≤ H, z i ω = (R.leg i).z₀ ω → ∀ j,
      (leg i).st ω j = (R.leg i).st ω j ∧ (leg i).dat ω j = (R.leg i).dat ω j := by
    intro ω hω i hi hz j
    have hHi : H' i ω = (R.leg i).H0 ω := by
      rw [hH'd]
      dsimp only
      rw [ite_eq_left hω, min_eq_left hi]
    rw [hlegd]
    exact ⟨ordRun_st (R.leg i) (H' i) (z i) ω hHi hz j,
      ordRun_dat (R.leg i) (H' i) (z i) ω hHi hz j⟩
  have hzW : ∀ ω ∈ W, ∀ i ≤ H, z i ω = (R.leg i).z₀ ω := by
    intro ω hω i
    induction i with
    | zero => exact fun _ => by rw [hz0]
    | succ i ih =>
      intro hi
      have h := (hdatW ω hω i (by omega) (ih (by omega)) (R.ret (i + 1) - R.ret i)).1
      rw [hzs]
      change (({ R.leg i with H0 := H' i, z₀ := z i } : Run L n Ωs).st ω
        (R.ret (i + 1) - R.ret i)).2 = _
      rw [hlegd] at h
      rw [h]
      exact (hR.2.2.2.2.2 i ω).symm
  refine ⟨⟨H, R.ret, leg, nc, comp, supp, acc⟩, ?_, rfl, rfl, hleg0, hRH, hhop,
    fun i => by rw [hncd], fun i c ω hω hi hc => ?_, fun i c ω hω => ?_, hcm', ?_, ?_⟩
  · refine ⟨hret, fun i => ?_, fun i => ?_, fun i c => ⟨?_, ?_⟩, fun i ω => ?_, fun i ω => ?_⟩
    · change (leg i).k₀ = R.ret i
      rw [hlegd]
      exact hk0 i
    · change (leg i).E = (leg 0).E ∧ (leg i).γ = (leg 0).γ ∧ (leg i).gp = (leg 0).gp ∧
        (leg i).g = (leg 0).g ∧ (leg i).x = (leg 0).x
      rw [hleg0, hlegd]
      exact hR.2.2.1 i
    · change Measurable[gridPast (R.ret (i + 1))] (comp i c)
      exact (hcm' i c).mono (gridPast_mono (hret.monotone (Nat.le_succ i))) le_rfl
    · change MeasurableSet[gridPast (R.ret (i + 1))] {ω | acc i c ω}
      have h1 : MeasurableSet[gridPast (R.ret (i + 1))] W := hmeas0 (i + 1)
      have h2 := (hR.2.2.2.1 i c).2
      have h3 : Measurable[gridPast (R.ret (i + 1))]
          fun ω => ((leg i).dat ω (R.ret (i + 1) - R.ret i)).G := by
        have h := ordLegs_datG_meas (leg i) gp aH Ng N0 AF D (hRH i) (R.ret (i + 1) - R.ret i)
        have e : (leg i).k₀ + (R.ret (i + 1) - R.ret i) = R.ret (i + 1) := by
          have h4 : (leg i).k₀ = R.ret i := by
            rw [hlegd]
            exact hk0 i
          have h5 : R.ret i ≤ R.ret (i + 1) := hret.monotone (Nat.le_succ i)
          omega
        rwa [e] at h
      have e : {ω | acc i c ω} = (W ∩ {ω | R.acc i c ω}) ∪ (Wᶜ ∩ {ω | ∀ x,
          InverseTests ((leg i).dat ω (R.ret (i + 1) - R.ret i))
            (0 : Matrix (Site L) (Site L) ℂ) ∅ x (a i) (b i)}) := by
        ext ω
        rw [haccd]
        by_cases hω : ω ∈ W <;> simp [hω]
      rw [e]
      let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (R.ret (i + 1))
      exact (h1.inter h2).union (h1.compl.inter (ordRun_tests_meas h3 _ _))
    · change (leg (i + 1)).H0 ω = (leg i).H0 ω +
        ∑ c ∈ (Finset.range (nc i)).filter (fun c => acc i c ω), comp i c ω
      have e : ∀ j, (leg j).H0 ω = H' j ω := fun j => by rw [hlegd]
      rw [e, e]
      by_cases hω : ω ∈ W
      · have eH : ∀ j, H' j ω = (R.leg (min j H)).H0 ω := fun j => by
          rw [hH'd]
          exact ite_eq_left hω
        by_cases hi : i < H
        · rw [eH, eH, min_eq_left (show i + 1 ≤ H by omega), min_eq_left hi.le,
            hR.2.2.2.2.1 i ω]
          unfold LegRun.Δacc
          have enc : nc i = R.nc i := by
            rw [hncd]
            exact ite_eq_left hi
          refine congrArg _ (Finset.sum_congr (by
            rw [enc]
            refine Finset.filter_congr fun c _ => ?_
            rw [haccd]
            simp [hω]) fun c hc => ?_)
          have hc' : c < R.nc i := enc ▸ Finset.mem_range.1 (Finset.mem_filter.1 hc).1
          rw [hcompd]
          exact (ite_eq_left ⟨hω, hi, hc'⟩).symm
        · rw [eH, eH, min_eq_right (show H ≤ i + 1 by omega), min_eq_right (not_lt.1 hi)]
          have enc : nc i = 0 := by
            rw [hncd]
            exact ite_eq_right hi
          rw [enc, Finset.range_zero, Finset.filter_empty, Finset.sum_empty, add_zero]
      · have eH : ∀ j, H' j ω = (R.leg 0).H0 ω := fun j => by
          rw [hH'd]
          exact ite_eq_right hω
        rw [eH, eH, Finset.sum_eq_zero, add_zero]
        intro c _
        rw [hcompd]
        exact ite_eq_right fun h => hω h.1
    · change (leg (i + 1)).z₀ ω = ((leg i).st ω (R.ret (i + 1) - R.ret i)).2
      rw [hlegd]
      change z (i + 1) ω = _
      rw [hzs]
  · change comp i c ω = R.comp i c ω ∧ supp i c ω = R.supp i c ω
    rw [hcompd, hsuppd]
    exact ⟨ite_eq_left ⟨hω, hi, hc⟩, ite_eq_left ⟨hω, hi, hc⟩⟩
  · change comp i c ω = 0 ∧ supp i c ω = ∅
    rw [hcompd, hsuppd]
    exact ⟨ite_eq_right fun h => hω h.1, ite_eq_right fun h => hω h.1⟩
  · intro i c ω hc
    change c < nc i at hc
    change acc i c ω ↔ ∀ x, InverseTests ((leg i).dat ω (R.ret (i + 1) - R.ret i)) (comp i c ω)
      (supp i c ω) x (a i) (b i)
    have hi : i < H ∧ c < R.nc i := by
      rw [hncd] at hc
      dsimp only at hc
      split_ifs at hc with h
      exacts [⟨h, hc⟩, absurd hc (Nat.not_lt_zero _)]
    by_cases hω : ω ∈ W
    · have e1 : comp i c ω = R.comp i c ω := by
        rw [hcompd]
        exact ite_eq_left ⟨hω, hi⟩
      have e2 : supp i c ω = R.supp i c ω := by
        rw [hsuppd]
        exact ite_eq_left ⟨hω, hi⟩
      have e3 : (leg i).dat ω (R.ret (i + 1) - R.ret i) = R.datAt ω i (R.ret (i + 1)) :=
        (hdatW ω hω i hi.1.le (hzW ω hω i hi.1.le) _).2
      have e4 : acc i c ω ↔ R.acc i c ω := by
        rw [haccd]
        simp [hω]
      rw [e1, e2, e3, e4]
      exact hacc i hi.1 c hi.2 ω hω
    · have e1 : comp i c ω = 0 := by
        rw [hcompd]
        exact ite_eq_right fun h => hω h.1
      have e2 : supp i c ω = ∅ := by
        rw [hsuppd]
        exact ite_eq_right fun h => hω h.1
      rw [e1, e2, haccd]
      simp [hω]
  · intro ω hω i hi
    change (∀ j, (leg i).st ω j = (R.leg i).st ω j) ∧
      (∀ j, (leg i).dat ω j = (R.leg i).dat ω j) ∧
      ∀ k', innerGuard (leg i) ω k' = innerGuard (R.leg i) ω k'
    have h := hdatW ω hω i hi (hzW ω hω i hi)
    refine ⟨fun j => (h j).1, fun j => (h j).2, fun k' => ?_⟩
    have hHi : H' i ω = (R.leg i).H0 ω := by
      rw [hH'd]
      dsimp only
      rw [ite_eq_left hω, min_eq_left hi]
    rw [hlegd]
    exact ordRun_inner (R.leg i) (H' i) (z i) ω hHi k'

end Cut

/-! ### The patches and the supports of the tested components -/

section Patch

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ}

/-- `Σ ‖(A v)_i‖² ≤ ‖A‖² Σ ‖v_j‖²` for the operator norm. -/
private theorem ordRun_opNorm (A : Matrix (Site L) (Site L) ℂ) : OpNormLe A ‖A‖ := by
  intro v
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- (33.4) [low:I:4] on a set of unmarked supertiles of weight at most `U`: a patch with
polynomial size and range. -/
private theorem ordRun_patch {D₂ M K U Kp : ℝ} {tile : Site L → TileIndex N₁ N₂}
    {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂} (hr : ResidOK D₂ M K tile C r) (hM : 1 ≤ M)
    {P : Finset (TileIndex N₁ N₂)} (hP : ∀ A ∈ P, A ∉ C) (hU : ∑ A ∈ P, r.B A ≤ U)
    (hK1 : M ^ D₂ ≤ Kp) (hK2 : 2 * (M ^ D₂ * U) ≤ Kp) :
    IsPatch (r.Δ P) (r.supp P) Kp ∧ HopRange (r.Δ P) Kp := by
  classical
  have hMD : 0 ≤ M ^ D₂ := Real.rpow_nonneg (zero_le_one.trans hM) _
  have hΔ : r.Δ P = ∑ A ∈ P, r.lr A := by
    unfold Resid.Δ
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [((hr A).2.2.2.2.2.2.1 (hP A hA)).1]
    ext x z
    simp [rdiag]
  have hentry : ∀ x z, x ∉ r.supp P ∨ z ∉ r.supp P → r.Δ P x z = 0 := by
    intro x z hxz
    rw [hΔ, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun A hA => (hr A).2.2.2.1 x z ?_
    exact hxz.imp (fun h h' => h (Finset.mem_biUnion.2 ⟨A, hA, h'⟩))
      fun h h' => h (Finset.mem_biUnion.2 ⟨A, hA, h'⟩)
  have hsym : RealSym (r.Δ P) := by
    rw [hΔ]
    refine Finset.sum_induction _ RealSym (fun A B hA hB => ⟨hA.1.add hB.1, fun x z => ?_⟩)
      ⟨isHermitian_zero, fun _ _ => rfl⟩ fun A _ => (hr A).2.1
    rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]
  have hnorm : ‖r.Δ P‖ ≤ M ^ D₂ * U := by
    rw [hΔ]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun A _ =>
      (hr A).2.2.2.2.2.2.2.2.2.2.1).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hU hMD
  have hcard : ((r.supp P).card : ℝ) ≤ M ^ D₂ * U := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun A hA => (hr A).2.2.2.2.2.2.2.1 (hP A hA)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hU hMD
  -- an entry in the row `x` comes from the supertile of `x`
  have hrow : ∀ x z A, r.lr A x z ≠ 0 → tile x = A := by
    intro x z A hne
    by_contra hx
    exact hne ((hr A).2.2.2.1 x z (Or.inl fun h => hx ((hr A).2.2.1 x h)))
  have hone : ∀ x z, ‖r.Δ P x z‖ ≤ ‖r.lr (tile x) x z‖ := by
    intro x z
    rw [hΔ, Matrix.sum_apply]
    by_cases hx : tile x ∈ P
    · rw [Finset.sum_eq_single_of_mem (tile x) hx fun A _ hA => by
        by_contra hne
        exact hA (hrow x z A hne).symm]
    · rw [Finset.sum_eq_zero fun A hA => by
        by_contra hne
        exact hx (hrow x z A hne ▸ hA), norm_zero]
      exact norm_nonneg _
  refine ⟨⟨hentry, hsym, ‖r.Δ P‖, norm_nonneg _, ordRun_opNorm _, by linarith⟩,
    ⟨fun x z hxz => ?_, fun x => ?_⟩⟩
  · have h1 := ((hr (tile x)).2.2.2.2.2.2.2.2.2.2.2).1 x z (hK1.trans_lt hxz)
    have h2 := hone x z
    rw [h1, norm_zero] at h2
    exact norm_le_zero_iff.1 h2
  · exact (Finset.sum_le_sum fun z _ => hone x z).trans
      ((((hr (tile x)).2.2.2.2.2.2.2.2.2.2.2).2 x).trans hK1)

/-- The zero change on the empty support is an ordinary component of rank `0`. -/
private theorem ordRun_zeroComp (r : ℕ) {Kp : ℝ} (hK : 0 ≤ Kp) :
    OrdComp (0 : Matrix (Site L) (Site L) ℂ) ∅ r Kp := by
  refine ⟨⟨fun _ _ _ => rfl, ⟨isHermitian_zero, fun _ _ => rfl⟩, 0, le_rfl, fun x => ?_, ?_⟩,
    ⟨fun _ _ _ => rfl, fun x => ?_⟩, ?_⟩
  · simp
  · simpa using hK
  · simpa using hK
  · rw [Matrix.rank_zero]
    exact Nat.zero_le _

end Patch

/-- Two components tested at the same ordinary level are at distance larger than `e^{10T_j}`,
(34.3) [trn:rank]. -/
private theorem ordRun_separated {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M : ℝ}
    (hok : h.OK lo pr e M) (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hC₁ : 0 < pr.C₁)
    (hH : 1 ≤ lvJ pr M) {ω : h.Ω} (hω : ω ∈ h.warm) {j : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ lvJ pr M)
    {P P' : Finset (TileIndex h.N₁ h.N₂)}
    (hP : (h.gdT pr M ω).Elig (h.failT pr M ω) j P)
    (hP' : (h.gdT pr M ω).Elig (h.failT pr M ω) j P') (hne : P ≠ P') :
    Separated ((h.rs ω).supp P) ((h.rs ω).supp P') (tN h.R j) := by
  classical
  intro x hx z hz
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨A', hA', hzA'⟩ := Finset.mem_biUnion.1 hz
  have htx : h.tile x = A := ((hok.resid ω hω).1 A).2.2.1 x hxA
  have htz : h.tile z = A' := ((hok.resid ω hω).1 A').2.2.1 z hzA'
  have hAA : A ≠ A' := by
    rintro rfl
    exact hne ((graphs_eq_compOf hP.1 hA).symm.trans (graphs_eq_compOf hP'.1 hA'))
  have hGa : ¬ (h.Ga j).Adj A A' := by
    intro hadj
    have h1 := graphs_compOf_adj (graphs_subset hP.1 hA) (graphs_subset hP'.1 hA')
      (G := (h.gdT pr M ω).act j) (Or.inl hadj)
    rw [graphs_eq_compOf hP.1 hA, graphs_eq_compOf hP'.1 hA'] at h1
    exact hne h1.symm
  rcases hj.eq_or_lt with rfl | hj2
  · rw [(hok.first A A').2] at hGa
    have h6 : (6 : ℝ) ≤ indexDist A A' := by
      have : ¬ indexDist A A' ≤ 5 := fun h => hGa ⟨hAA, h⟩
      exact_mod_cast (by omega : 6 ≤ indexDist A A')
    have h1 := (hok.tiles A A' x z htx htz).1
    have h3 : tN h.R 1 = pr.C₁ * Real.log M := by
      rw [hok.nodes.1 1 le_rfl (by omega)]
      unfold lvT
      rw [ite_eq_left hH]
      simp [levelTime]
    have hM0 : 0 < M := by linarith
    have h4 : Real.exp (10 * tN h.R 1) ≤ M ^ (30 * pr.C₁) := by
      rw [h3, Real.rpow_def_of_pos hM0]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h5 : 0 < M ^ (30 * pr.C₁) := Real.rpow_pos_of_pos hM0 _
    have h6' : M ^ (30 * pr.C₁) ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
      le_mul_of_one_le_right h5.le (one_le_pow₀ hΛ)
    have h7 : 5 * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤
        ((indexDist A A' : ℝ) - 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [hok.edges.2.2 j hj2 A A'] at hGa
    have e : tN h.R j = lvT pr M j := hok.nodes.1 j hj (by omega)
    rw [e]
    by_contra hcon
    exact hGa ⟨hAA, x, z, htx, htz, not_lt.1 hcon⟩

/-! ### The common event at larger ceilings -/

section Good

variable {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- Source bounds are monotone in the ceilings of the orders that occur. -/
private theorem ordRun_source_mono {d : RespData L} {V : Set (Site L → ℂ)} {reg : ℝ} {m₀ : ℕ}
    {S S' : ℕ → ℝ} (h : SourceBoundOn d V reg m₀ S) (hS : ∀ j ≤ m₀, S j ≤ S' j) :
    SourceBoundOn d V reg m₀ S' := by
  have hb : ∀ ξ, 0 ≤ bNorm d reg ξ := fun ξ => Real.sqrt_nonneg _
  intro i ξ hξ
  obtain ⟨h1, h2⟩ := h i ξ hξ
  refine ⟨fun j hj A hA => (h1 j hj A hA).trans
    (mul_le_mul_of_nonneg_right (hS j hj) (hb ξ)), fun j hj1 hj ζ hζ => (h2 j hj1 hj ζ hζ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hS j hj) (hb ξ)) (hb ζ)

/-- The common event at a return passes to a run with the same state and components there, at larger
ceilings. -/
private theorem ordRun_good_mono {R R' : LegRun L n Ωs} {ω : GridSpace (Site L) n Ωs}
    {cg : ℕ → Spatial.CellGrid L} {T : ℕ → ℝ} {α q Hn An Hn' An' : ℝ} {k : ℕ} {S S' : ℕ → ℝ}
    {m : ℂ} {ρ₀ κm : ℝ} {i : ℕ} (hd : R'.datAt ω (i - 1) (R'.ret i) = R.datAt ω (i - 1) (R.ret i))
    (hn : R'.nc (i - 1) = R.nc (i - 1))
    (hc : ∀ c < R.nc (i - 1), R'.comp (i - 1) c ω = R.comp (i - 1) c ω)
    (hγ : 0 < (R.leg (i - 1)).γ) (hH : Hn ≤ Hn') (hA : An ≤ An')
    (hS : ∀ j ≤ k + 10, S j ≤ S' j) (h : RetGood R' ω cg T α q Hn An k S m ρ₀ κm i) :
    RetGood R ω cg T α q Hn' An' k S' m ρ₀ κm i := by
  unfold RetGood at h ⊢
  rw [hd, hn] at h
  obtain ⟨⟨h1, ⟨p1, p2, p3, p4⟩, h3, h4⟩, h5, h6⟩ := h
  have hmass : ∀ a, 0 ≤ (R.datAt ω (i - 1) (R.ret i)).mass a := fun a =>
    ordLegs_mass_nonneg _ _ hγ _ a
  refine ⟨⟨h1, ⟨p1, p2, p3.trans hH, ?_⟩, h3, fun c hc' x => ?_⟩, h5, fun x =>
    ordRun_source_mono (h6 x) hS⟩
  · exact continuationTheoremSteps_cellWeighted_mono p4 hA hmass
  · have h7 := h4 c hc' x
    simp only [hc c hc'] at h7
    exact ordRun_source_mono h7 hS

end Good

/-! ### The rows of the size `M` -/

/-- `D^x → ∞` for `x > 0`. -/
private theorem ordRun_dPow_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M => dPow M x) atTop atTop :=
  (tendsto_rpow_atTop hx).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000))

/-- The rows of the premises that are eventual in `M`: the levels `H ≥ 2` with `T_H ≤ T_*`, the
size of `K`, the sum of the ranks, the polynomial sizes and the weights `U_h ≤ K`. -/
private theorem ordRun_rows (pr : CenPar) (hC₁ : 1 < pr.C₁) (hRs : 1 < pr.Rs) (hτ : 0 < pr.τ)
    {B D₂ δ : ℝ} (hB : 1 ≤ B) (hD₂ : 10 ≤ D₂) (hδ : 0 < δ) :
    ∀ᶠ M in atTop, 1 ≤ M ∧ 1 ≤ Real.log M ∧ Real.log B ≤ Real.log M ∧ 2 ≤ lvJ pr M ∧
      levelTime pr.C₁ pr.Rs M (lvJ pr M) ≤ lastTime M ∧ Real.log M ≤ lastTime M ∧
      ∀ K p : ℝ, TrnRange B M K p → 1 ≤ K ∧ 1 / K ≤ δ ∧
        ∑ j ∈ Finset.Icc 1 (lvJ pr M), pathRank (cPath pr) pr.C₁ pr.Rs M j ≤ δ * K ∧
        M ^ D₂ ≤ K ^ (2 * D₂) ∧ (∀ U, U ≤ K → 2 * (M ^ D₂ * U) ≤ K ^ (2 * D₂)) ∧
        ∀ j, 1 ≤ j → j ≤ lvJ pr M → lvU pr M j ≤ K := by
  have hB0 : 0 < B := by linarith
  have hC0 : 0 < pr.C₁ := by linarith
  have hR0 : 0 < pr.Rs := by linarith
  have hcp : 0 < cPath pr := by unfold cPath; positivity
  have hlogo : ∀ (c r : ℝ), 0 < c → 0 < r → ∀ᶠ M : ℝ in atTop, c * Real.log M ≤ M ^ r := by
    intro c r hc hr
    filter_upwards [(isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hc),
      eventually_ge_atTop (1 : ℝ)] with M h hM
    rw [Real.norm_of_nonneg (Real.log_nonneg hM),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_div,
      ← div_eq_inv_mul, le_div_iff₀ hc] at h
    linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log B),
    hlogo (pr.C₁ * 2) (1 / 2) (by positivity) (by norm_num),
    (ordRun_dPow_tendsto (by norm_num : (0 : ℝ) < 4 / 100)).eventually_ge_atTop 1,
    (ordRun_dPow_tendsto (by norm_num : (0 : ℝ) < 399 / 10000)).eventually_ge_atTop pr.Rs,
    hlogo B (1 / 4) hB0 (by norm_num), hlogo (cPath pr * pr.Rs * B)
      (3988 / 1000000000) (by positivity) (by norm_num),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop (1 / δ),
    trn_charges pr hC₁ hRs hτ (B := B) (C := 1) hB le_rfl hδ]
    with M hM2 hΛ hΛB hC1 hd4 hdR hquart hsmall hMδ hch
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hd : ∀ x, 0 < dPow M x := fun x =>
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM0 _) x
  have hdP : ∀ x, dPow M x = M ^ (x / 10000) := fun x => by
    change (M ^ (1 / 10000 : ℝ)) ^ x = _
    rw [← Real.rpow_mul hM0.le]
    ring_nf
  have hT1 : levelTime pr.C₁ pr.Rs M 1 = pr.C₁ * Real.log M := by simp [levelTime]
  -- the level `H`
  obtain ⟨hJ1, hJ2, hJ3⟩ := firstLevel_spec (C₁ := pr.C₁) (R := pr.Rs) (M := M)
    (θ := M * dPow M (-(4 / 100))) (mul_pos hC0 hΛ0) hRs
  change 1 ≤ lvJ pr M at hJ1
  change _ ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) at hJ2
  change ∀ l, 1 ≤ l → l < lvJ pr M → _ at hJ3
  have hθ1 : pr.C₁ * Real.log M < M * dPow M (-(4 / 100)) := by
    have h1 : M ^ (1 / 2 : ℝ) ≤ M * dPow M (-(4 / 100)) := by
      rw [hdP]
      conv_rhs => arg 1; rw [← Real.rpow_one M]
      rw [← Real.rpow_add hM0]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have h2 : 0 < pr.C₁ * Real.log M := mul_pos hC0 hΛ0
    linarith only [h1, hC1, h2]
  have hJ : 2 ≤ lvJ pr M := by
    by_contra hcon
    rw [show lvJ pr M = 1 by omega, hT1] at hJ2
    exact absurd hJ2 (not_le.2 hθ1)
  have hTH : levelTime pr.C₁ pr.Rs M (lvJ pr M) ≤ pr.Rs * (M * dPow M (-(4 / 100))) := by
    obtain ⟨i, hi⟩ : ∃ i, lvJ pr M = i + 2 := ⟨lvJ pr M - 2, by omega⟩
    have h1 := (hJ3 (i + 1) (by omega) (by omega)).le
    have h2 : levelTime pr.C₁ pr.Rs M (i + 2) = pr.Rs * levelTime pr.C₁ pr.Rs M (i + 1) := by
      simp only [levelTime, show i + 2 - 1 = i + 1 by omega, Nat.add_sub_cancel, pow_succ]
      ring
    rw [hi, h2]
    exact mul_le_mul_of_nonneg_left h1 hR0.le
  have hlast : levelTime pr.C₁ pr.Rs M (lvJ pr M) ≤ lastTime M := by
    refine hTH.trans ?_
    have h1 : pr.Rs * dPow M (-(4 / 100)) ≤ dPow M (-(1 / 10000)) := by
      refine (mul_le_mul_of_nonneg_right hdR (hd _).le).trans ?_
      rw [hdP, hdP, hdP, ← Real.rpow_add hM0]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hM0.le
    unfold lastTime
    linarith only [h2]
  have hlev : ∀ j, 1 ≤ j → j ≤ lvJ pr M →
      levelTime pr.C₁ pr.Rs M j ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) := by
    intro j _ h2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hRs.le (by omega))
      (mul_pos hC0 hΛ0).le
  have hΛT : Real.log M ≤ lastTime M := by
    refine le_trans ?_ ((hlev 1 le_rfl (by omega)).trans hlast)
    rw [hT1]
    exact le_mul_of_one_le_left hΛ0.le hC₁.le
  refine ⟨hM1, hΛ, hΛB, hJ, hlast, hΛT, fun K p hr => ?_⟩
  have h2 := hr.2.1
  -- the size of `K`
  have hK34 : M ^ (3 / 4 : ℝ) ≤ K := by
    have h1 : M ≤ B * K * Real.log M := by
      have := mul_le_mul_of_nonneg_right h2 hΛ0.le
      rwa [div_mul_cancel₀ _ hΛ0.ne'] at this
    have h3 : M ^ (3 / 4 : ℝ) * M ^ (1 / 4 : ℝ) = M := by
      rw [← Real.rpow_add hM0]
      norm_num
    have h4 : 0 < M ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hM0 _
    have h5 : 0 ≤ M ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM0.le _
    have h6 : M ^ (3 / 4 : ℝ) * (B * Real.log M) ≤ M := by
      refine (mul_le_mul_of_nonneg_left hquart h5).trans_eq h3
    have h7 : M ^ (3 / 4 : ℝ) * (B * Real.log M) ≤ K * (B * Real.log M) :=
      h6.trans (h1.trans_eq (by ring))
    exact le_of_mul_le_mul_right h7 (mul_pos hB0 hΛ0)
  have hK1 : 1 ≤ K := (Real.one_le_rpow hM1 (by norm_num)).trans hK34
  have hK0 : 0 < K := by linarith
  have hKpow : ∀ x : ℝ, 0 ≤ x → M ^ (3 / 4 * x) ≤ K ^ x := fun x hx => by
    rw [Real.rpow_mul hM0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hK34 hx
  have hMD : M ^ D₂ ≤ K ^ (2 * D₂) :=
    (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith only [hD₂])).trans
      (hKpow _ (by linarith only [hD₂]))
  refine ⟨hK1, ?_, ?_, hMD, fun U hU => ?_, fun j h1 h3 => ?_⟩
  · rw [div_le_iff₀ hK0]
    have h1 := hMδ.trans hK34
    rw [div_le_iff₀ hδ] at h1
    linarith only [h1]
  · obtain ⟨h0, hsum⟩ := hch K p hr
    refine le_trans ?_ hsum
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun j _ _ => h0 j)
    unfold charge
    rw [ite_eq_left (Finset.mem_Icc.1 hj).2]
  · have h1 : M ^ D₂ * M ≤ K ^ (2 * D₂ - 1) := by
      rw [← Real.rpow_add_one hM0.ne']
      exact (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith only [hD₂])).trans
        (hKpow _ (by linarith only [hD₂]))
    have h2' : 2 * M ^ D₂ ≤ K ^ (2 * D₂ - 1) := by
      refine le_trans ?_ h1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hM2 (Real.rpow_nonneg hM0.le _)
    have h3' : K ^ (2 * D₂ - 1) * K = K ^ (2 * D₂) := by
      rw [← Real.rpow_add_one hK0.ne']
      ring_nf
    rw [← h3']
    have h4 : 0 ≤ M ^ D₂ := Real.rpow_nonneg hM0.le _
    calc 2 * (M ^ D₂ * U) = 2 * M ^ D₂ * U := by ring
      _ ≤ 2 * M ^ D₂ * K := mul_le_mul_of_nonneg_left hU (by positivity)
      _ ≤ K ^ (2 * D₂ - 1) * K := mul_le_mul_of_nonneg_right h2' hK0.le
  · unfold lvU
    rw [ite_eq_left h3]
    unfold pathU pathLen
    have hfl : (⌊cPath pr * levelTime pr.C₁ pr.Rs M j⌋₊ : ℝ) ≤
        cPath pr * (pr.Rs * (M * dPow M (-(4 / 100)))) := by
      refine (Nat.floor_le (mul_nonneg hcp.le ?_)).trans
        (mul_le_mul_of_nonneg_left ((hlev j h1 h3).trans hTH) hcp.le)
      unfold levelTime
      positivity
    refine (mul_le_mul_of_nonneg_left hfl (hd _).le).trans ?_
    have h4 : dPow M (12 / 100000) * dPow M (-(4 / 100)) = (M ^ (3988 / 1000000000 : ℝ))⁻¹ := by
      rw [hdP, hdP, ← Real.rpow_add hM0, ← Real.rpow_neg hM0.le]
      norm_num
    have h5 : 0 < M ^ (3988 / 1000000000 : ℝ) := Real.rpow_pos_of_pos hM0 _
    have h6 : M ≤ B * K * Real.log M := by
      have := mul_le_mul_of_nonneg_right h2 hΛ0.le
      rwa [div_mul_cancel₀ _ hΛ0.ne'] at this
    have h7 : dPow M (12 / 100000) * (cPath pr * (pr.Rs * (M * dPow M (-(4 / 100))))) =
        cPath pr * pr.Rs * M * (M ^ (3988 / 1000000000 : ℝ))⁻¹ := by
      rw [← h4]
      ring
    rw [h7, ← div_eq_mul_inv, div_le_iff₀ h5]
    have h8 : cPath pr * pr.Rs * M ≤ K * (cPath pr * pr.Rs * B * Real.log M) := by
      refine (mul_le_mul_of_nonneg_left h6 (mul_nonneg hcp.le hR0.le)).trans_eq ?_
      ring
    exact h8.trans (mul_le_mul_of_nonneg_left hsmall hK0.le)

/-! ### The hypotheses of the estimates at one evolution -/

/-- **The run of the ordinary levels at one evolution of §34**, with the hypotheses of the estimates
of §18.2 [re:uniform] on it: the run `R'` with `H` returns agrees with the run of the host on the
warm event up to the return `H`. -/
private theorem ordRun_host {lo : TrnLow} {h : TrnHost} {pr : CenPar} {e M : ℝ}
    (hok : h.OK lo pr e M) {C1 Rs cp δj a0 δ : ℝ} (hC₁ : 1 < pr.C₁) (hRs1 : 1 < pr.Rs)
    (hcv8 : pr.cv ≤ 1 / 8) (hC1 : 0 < C1) (hC1C : 62 * C1 ≤ pr.C₁) (hRs : Rs ≤ pr.Rs)
    (hcv : pr.cv ≤ cp) (hδj : δ ≤ δj) (hδa : δ ≤ a0 / 2) (ha0 : 0 < a0)
    (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hΛB : Real.log (lo.Cq + 1) ≤ Real.log M)
    (hH : 2 ≤ lvJ pr M) (hlast : levelTime pr.C₁ pr.Rs M (lvJ pr M) ≤ lastTime M)
    (hΛT : Real.log M ≤ lastTime M) (hCq : 1 ≤ lo.Cq)
    (hrow : ∀ K p : ℝ, TrnRange (lo.Cq + 1) M K p → 1 ≤ K ∧ 1 / K ≤ δ ∧
        ∑ j ∈ Finset.Icc 1 (lvJ pr M), pathRank (cPath pr) pr.C₁ pr.Rs M j ≤ δ * K ∧
        M ^ lo.D₂ ≤ K ^ (2 * lo.D₂) ∧ (∀ U, U ≤ K → 2 * (M ^ lo.D₂ * U) ≤ K ^ (2 * lo.D₂)) ∧
        ∀ j, 1 ≤ j → j ≤ lvJ pr M → lvU pr M j ≤ K)
    (hrank : ∀ ω ∈ h.warm, ∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → ∀ P, h.Tst pr M ω j P →
      (j ≤ lvJ pr M → (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M j ∧
        (h.rs ω).D P = (h.rs ω).Δ P ∧
        pathRank (cPath pr) pr.C₁ pr.Rs M j ≤
          dPow M (-(6 / 100000)) * pathLen (cPath pr) pr.C₁ pr.Rs M j) ∧
      ∀ (kk : ℕ) (p : Fin kk → Site h.L), (∀ i, p i ∈ h.nb M ω P) →
        h.pathCost pr M ω p ≤ ∑ A ∈ P with A ∉ (h.gdT pr M ω).marked, (h.rs ω).B A) :
    ∃ (R' : LegRun h.L h.n h.Ωs) (rk : ℕ → ℕ) (Ng : ℝ),
      R'.OK ∧ R'.J = lvJ pr M ∧ R'.ret = h.R.ret ∧ R'.leg 0 = h.R.leg 0 ∧ R'.ret R'.J < h.n ∧
      (∀ i, RunHyps (R'.leg i) lo.gp lo.aH Ng pr.N0 pr.AF lo.pow) ∧
      (∀ i c, Measurable[gridPast (R'.ret i)] fun ω => R'.comp i c ω) ∧
      (∀ i ω, HopRange ((R'.leg i).H0 ω) ((1 / (R'.leg 0).γ) ^ (2 * lo.D₂))) ∧
      (∀ i, tN h.R i = gridTime (R'.leg 0).g (R'.ret i)) ∧
      C1 * (1 + tN h.R 0) ≤ tN h.R 1 ∧
      (∀ i, 1 ≤ i → i < R'.J → Rs * tN h.R i ≤ tN h.R (i + 1)) ∧
      Real.log (1 / (R'.leg 0).γ) ≤ tN h.R 0 ∧ tN h.R R'.J ≤ pVol h.L / 100 ∧
      1 / (R'.leg 0).γ ≤ h.L ∧ pVol h.L * (R'.leg 0).γ ≤ cp ∧
      (∑ i ∈ Finset.range R'.J, (rk i : ℝ)) * (R'.leg 0).γ ≤ δj ∧
      (∀ i, ((rk i : ℝ) + 1) * (R'.leg 0).γ ≤ a0) ∧
      (∀ i c ω, c < R'.nc i →
        OrdComp (R'.comp i c ω) (R'.supp i c ω) (rk i) ((1 / (R'.leg 0).γ) ^ (2 * lo.D₂))) ∧
      (∀ i c c' ω, c < R'.nc i → c' < R'.nc i → c ≠ c' →
        Separated (R'.supp i c ω) (R'.supp i c' ω) (tN h.R (i + 1))) ∧
      (∀ i c ω, c < R'.nc i → (R'.acc i c ω ↔ ∀ x, InverseTests (R'.datAt ω i (R'.ret (i + 1)))
        (R'.comp i c ω) (R'.supp i c ω) x (Real.exp (5 * pr.τ * tN h.R (i + 1)))
          (Real.exp (-(2 * pr.τ * tN h.R (i + 1)))))) ∧
      (∀ ω ∈ h.warm, EntranceLow (R'.datAt ω 0 (R'.ret 0)) (tN h.R 0) (1 / 4 * lo.qg) lo.Cent
          (Real.exp lo.Cent) lo.Cm 1 h.ms lo.ρ₀ (1 / 8) (lo.b / (1 / 4)) (1 / 4 * lo.B) lo.κm
          lo.κp h.G0 {0, 60} (fun _ => 1 / 4 * lo.Cent) ∧
        EntranceHigh (R'.datAt ω 0 (R'.ret 0)) pr.k pr.H₁ h.G0 ∧
        ∀ a, ‖(R'.datAt ω 0 (R'.ret 0)).ν a - h.ms‖ ≤ 1 / 8) ∧
      (∀ ω ∈ h.warm, ∀ i ≤ lvJ pr M, (∀ j, (R'.leg i).st ω j = (h.R.leg i).st ω j) ∧
        (∀ j, (R'.leg i).dat ω j = (h.R.leg i).dat ω j) ∧
        ∀ k', innerGuard (R'.leg i) ω k' = innerGuard (h.R.leg i) ω k') ∧
      ∀ ω ∈ h.warm, ∀ i < lvJ pr M, R'.nc i = h.R.nc i ∧
        ∀ c < h.R.nc i, R'.comp i c ω = h.R.comp i c ω := by
  classical
  obtain ⟨Ng, hHyps⟩ := hok.hyps
  have hR : h.R.OK := hok.coh
  have hret : StrictMono h.R.ret := hR.1
  obtain ⟨hK1, hKa, hsum, hKD, hKU, hUK⟩ := hrow _ _ hok.range.1
  set K := h.K M with hKdef
  have hK0 : 0 < K := by linarith
  have hM0 : 0 < M := by linarith
  have hγ : (h.R.leg 0).γ = 1 / K := hok.scale.2
  have hγK : 1 / (h.R.leg 0).γ = K := by rw [hγ, one_div_one_div]
  set H := lvJ pr M with hHdef
  have hcomp := hok.comp
  have hnc : ∀ i < H, h.R.nc i = Fintype.card (Finset (TileIndex h.N₁ h.N₂)) := by
    intro i hi
    have h1 := (hcomp.2.2 (i + 1) (Nat.succ_pos i) (by rw [← hHdef]; omega)).1
    simpa only [Nat.add_sub_cancel] using h1
  have hθ : ∀ i < H, lvθ pr M (i + 1) = pr.τ := by
    intro i hi
    unfold lvθ
    rw [ite_eq_left (by rw [← hHdef]; omega)]
  -- the components at an ordinary level
  have hidx : ∀ i < H, ∀ c < h.R.nc i, ∃ P : Finset (TileIndex h.N₁ h.N₂),
      ((Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂))) P : ℕ) = c ∧ ∀ ω,
      h.R.comp i c ω = (if (h.gdT pr M ω).Elig (h.failT pr M ω) (i + 1) P then
        (h.rs ω).Δ P else 0) ∧
      h.R.supp i c ω = (if (h.gdT pr M ω).Elig (h.failT pr M ω) (i + 1) P then
        (h.rs ω).supp P else ∅) ∧
      (h.R.acc i c ω ↔ ∀ x, InverseTests (h.R.datAt ω i (h.R.ret (i + 1))) (h.R.comp i c ω)
        (h.R.supp i c ω) x (Real.exp (5 * pr.τ * tN h.R (i + 1)))
          (Real.exp (-(2 * pr.τ * tN h.R (i + 1))))) := by
    intro i hi c hc
    rw [hnc i hi] at hc
    refine ⟨(Fintype.equivFin _).symm ⟨c, hc⟩, by simp, fun ω => ?_⟩
    have h1 := (hcomp.2.2 (i + 1) (Nat.succ_pos i) (by rw [← hHdef]; omega)).2
      ((Fintype.equivFin _).symm ⟨c, hc⟩) ω
    simp only [Equiv.apply_symm_apply, Nat.add_sub_cancel] at h1
    rw [hθ i hi] at h1
    exact h1
  have hElig : ∀ i < H, ∀ (ω : h.Ω) (P : Finset (TileIndex h.N₁ h.N₂)),
      h.Tst pr M ω (i + 1) P ↔ (h.gdT pr M ω).Elig (h.failT pr M ω) (i + 1) P := by
    intro i hi ω P
    have h1 : i + 1 < lvJ pr M + 500 := by rw [← hHdef]; omega
    exact ⟨fun hT => ⟨hT.1, hT.2 h1⟩, fun hE => ⟨hE.1, fun _ => hE.2⟩⟩
  have hmeas : ∀ i < H, ∀ c < h.R.nc i, Measurable[gridPast (h.R.ret i)]
      fun ω => h.warm.indicator (h.R.comp i c) ω := by
    intro i hi c hc
    obtain ⟨P, -, hP⟩ := hidx i hi c hc
    have h00 : h.R.ret 0 ≤ h.R.ret i := hret.monotone (Nat.zero_le _)
    have h1 : MeasurableSet[gridPast (h.R.ret i)]
        {ω | (h.gdT pr M ω).Elig (h.failT pr M ω) (i + 1) P} := by
      have h := ord_tst_meas (pr := pr) (M := M) hok (j := i + 1) (by rw [← hHdef]; omega) P
      rw [Nat.add_sub_cancel] at h
      have e : {ω : GridSpace (Site _) _ _ | (‹TrnHost›.gdT pr M ω).Elig
          (‹TrnHost›.failT pr M ω) (i + 1) P} = {ω | ‹TrnHost›.Tst pr M ω (i + 1) P} := by
        ext ω
        exact (hElig i hi ω P).symm
      rw [e]
      exact h
    have h2 := (ord_Δ_meas hok P).mono (gridPast_mono h00) le_rfl
    have h3 : MeasurableSet[gridPast (h.R.ret i)] h.warm :=
      gridPast_mono h00 _ hok.warmData.2.2
    have e : (fun ω => h.warm.indicator (h.R.comp i c) ω) = fun ω => if ω ∈ h.warm then
        (if (h.gdT pr M ω).Elig (h.failT pr M ω) (i + 1) P then (h.rs ω).Δ P else 0) else 0 := by
      funext ω
      rw [Set.indicator_apply, (hP ω).1]
    rw [e]
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret i)
    exact Measurable.ite h3 (Measurable.ite h1 h2 measurable_const) measurable_const
  obtain ⟨R', hR'OK, hR'J, hR'ret, hR'0, hR'H, hR'hop, hR'nc, hR'W, hR'Wc, hR'cm, hR'acc,
    hR'agree⟩ := ordRun_cut h.R hR lo.gp lo.aH Ng pr.N0 pr.AF lo.pow hHyps h.warm
      hok.warmData.2.2 H (K ^ (2 * lo.D₂)) hok.hop
      (fun i => Real.exp (5 * pr.τ * tN h.R (i + 1)))
      (fun i => Real.exp (-(2 * pr.τ * tN h.R (i + 1)))) hmeas
      (fun i hi c hc ω _ => by
        obtain ⟨P, -, hP⟩ := hidx i hi c hc
        exact (hP ω).2.2)
  -- the ranks
  obtain ⟨rk, hrk⟩ : ∃ rk : ℕ → ℕ, rk = fun i =>
      if i < H then ⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ else 0 := ⟨_, rfl⟩
  have hr0 : ∀ j, 0 ≤ pathRank (cPath pr) pr.C₁ pr.Rs M j := by
    intro j
    have hd : ∀ x, 0 ≤ dPow M x := fun x =>
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM0 _) x).le
    unfold pathRank pathU
    exact mul_nonneg (hd _) (mul_nonneg (hd _) (Nat.cast_nonneg _))
  have hrkle : ∀ i, i < H → (rk i : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1) := by
    intro i hi
    simp only [hrk, hi, ite_true]
    exact Nat.floor_le (hr0 _)
  have hrkH : ∀ i, H ≤ i → rk i = 0 := fun i hi => by simp [hrk, not_lt.2 hi]
  have hrj : ∀ j, 1 ≤ j → j ≤ H → pathRank (cPath pr) pr.C₁ pr.Rs M j ≤ δ * K :=
    fun j h1 h2 =>
      (Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_Icc.2 ⟨h1, h2⟩)).trans hsum
  have htN : ∀ j, 1 ≤ j → j ≤ H → tN h.R j = levelTime pr.C₁ pr.Rs M j := by
    intro j h1 h2
    rw [hok.nodes.1 j h1 (by rw [← hHdef]; omega)]
    unfold lvT
    rw [ite_eq_left (by rw [← hHdef]; exact h2)]
  have hT1 : tN h.R 1 = pr.C₁ * Real.log M := by
    rw [htN 1 le_rfl (by omega)]
    simp [levelTime]
  have hlev0 : ∀ i, 0 ≤ levelTime pr.C₁ pr.Rs M i := by
    intro i
    unfold levelTime
    have h1 : 0 < pr.C₁ := by linarith
    have h2 : 0 < pr.Rs := by linarith
    have h3 : 0 < Real.log M := by linarith
    positivity
  have hL1 : (1 : ℝ) ≤ h.L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h.L)
  have hlogK : Real.log K ≤ 2 * Real.log M := by
    have h1 : K ≤ (lo.Cq + 1) * M := hok.range.1.2.2.1
    have h2 := Real.log_le_log hK0 h1
    rw [Real.log_mul (by linarith) hM0.ne'] at h2
    linarith only [h2, hΛB]
  have hKL : K ≤ h.L := by
    have h2 := hok.vol.2
    unfold pVol at h2
    rw [Real.log_pow] at h2
    push_cast at h2
    exact (Real.log_le_log_iff hK0 (by linarith)).1 (by linarith only [h2, hlogK, hΛT, hΛ])
  have e0 : (R'.leg 0).γ = 1 / K := by rw [hR'0]; exact hγ
  have eγ : 1 / (R'.leg 0).γ = K := by rw [e0, one_div_one_div]
  have hnc' : ∀ i c, c < R'.nc i → i < H ∧ c < h.R.nc i := by
    intro i c hc
    rw [hR'nc] at hc
    split_ifs at hc with hi
    exacts [⟨hi, hc⟩, absurd hc (Nat.not_lt_zero _)]
  refine ⟨R', rk, Ng, hR'OK, hR'J, hR'ret, hR'0, ?_, hR'H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, hR'agree, ?_⟩
  · rw [hR'ret, hR'J]
    exact lt_of_le_of_lt (hret.monotone (show H ≤ lvJ pr M + 500 by rw [← hHdef]; omega))
      hok.nodes.2
  · intro i c
    rw [hR'ret]
    exact hR'cm i c
  · intro i ω
    rw [eγ]
    exact hR'hop i ω
  · intro i
    rw [hR'0, hR'ret]
    rfl
  · rw [hT1]
    have h1 := hok.start.2
    have h2 : C1 * (1 + tN h.R 0) ≤ C1 * (62 * Real.log M) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, hΛ]) hC1.le
    have h3 := mul_le_mul_of_nonneg_right hC1C (by linarith only [hΛ] : 0 ≤ Real.log M)
    linarith only [h2, h3]
  · intro i hi hiJ
    rw [hR'J] at hiJ
    rw [htN _ hi hiJ.le, htN _ (by omega) hiJ]
    have e : levelTime pr.C₁ pr.Rs M (i + 1) = pr.Rs * levelTime pr.C₁ pr.Rs M i := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      unfold levelTime
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hRs (hlev0 i)
  · rw [eγ]
    have h1 := hok.startLate
    linarith only [h1, hlogK, hΛ]
  · rw [hR'J, htN H (by omega) le_rfl]
    have h1 := hok.vol.2
    linarith only [h1, hlast]
  · rw [eγ]
    exact hKL
  · rw [e0, mul_one_div, div_le_iff₀ hK0]
    exact hok.vol.1.trans (mul_le_mul_of_nonneg_right hcv hK0.le)
  · rw [e0, mul_one_div, div_le_iff₀ hK0, hR'J]
    refine ((Finset.sum_le_sum fun i hi => hrkle i (Finset.mem_range.1 hi)).trans ?_).trans
      (mul_le_mul_of_nonneg_right hδj hK0.le)
    refine le_trans (le_of_eq ?_) hsum
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => pathRank (cPath pr) pr.C₁ pr.Rs M j)
      0 H 1]
    rfl
  · intro i
    rw [e0, mul_one_div, add_div]
    have h1 : (rk i : ℝ) / K ≤ a0 / 2 := by
      rw [div_le_iff₀ hK0]
      by_cases hi : i < H
      · exact ((hrkle i hi).trans (hrj _ (Nat.succ_pos i) hi)).trans
          (mul_le_mul_of_nonneg_right hδa hK0.le)
      · rw [hrkH i (not_lt.1 hi), Nat.cast_zero]
        positivity
    linarith only [h1, hKa, hδa]
  · intro i c ω hc
    obtain ⟨hi, hc'⟩ := hnc' i c hc
    have hKp : 0 ≤ K ^ (2 * lo.D₂) := Real.rpow_nonneg hK0.le _
    rw [eγ]
    by_cases hω : ω ∈ h.warm
    swap
    · rw [(hR'Wc i c ω hω).1, (hR'Wc i c ω hω).2]
      exact ordRun_zeroComp _ hKp
    obtain ⟨P, -, hP⟩ := hidx i hi c hc'
    rw [(hR'W i c ω hω hi hc').1, (hR'W i c ω hω hi hc').2, (hP ω).1, (hP ω).2.1]
    by_cases he : (h.gdT pr M ω).Elig (h.failT pr M ω) (i + 1) P
    swap
    · simp only [he, ite_false]
      exact ordRun_zeroComp _ hKp
    simp only [he, ite_true]
    have hiJ : i + 1 ≤ lvJ pr M := by rw [← hHdef]; omega
    have hunm : ∀ A ∈ P, A ∉ (h.gdT pr M ω).marked := he.2.1 hiJ
    have hU : ∑ A ∈ P, (h.rs ω).B A ≤ lvU pr M (i + 1) := he.2.2
    have h1 := ordRun_patch ((hok.resid ω hω).1) hM hunm hU hKD
      (hKU _ (hUK (i + 1) (Nat.succ_pos i) hi))
    have h2 := (hrank ω hω (i + 1) (Nat.succ_pos i) (by omega) P ((hElig i hi ω P).2 he)).1 hiJ
    refine ⟨h1.1, h1.2, ?_⟩
    have h3 : rk i = ⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ := by
      simp only [hrk, hi, ite_true]
    rw [h3, ← h2.2.1]
    exact Nat.le_floor h2.1
  · intro i c c' ω hc hc' hcc
    obtain ⟨hi, hci⟩ := hnc' i c hc
    obtain ⟨-, hci'⟩ := hnc' i c' hc'
    by_cases hω : ω ∈ h.warm
    swap
    · rw [(hR'Wc i c ω hω).2]
      intro x hx
      exact absurd hx (Finset.notMem_empty x)
    obtain ⟨P, hPc, hP⟩ := hidx i hi c hci
    obtain ⟨P', hPc', hP'⟩ := hidx i hi c' hci'
    rw [(hR'W i c ω hω hi hci).2, (hR'W i c' ω hω hi hci').2, (hP ω).2.1, (hP' ω).2.1]
    by_cases he : (h.gdT pr M ω).Elig (h.failT pr M ω) (i + 1) P
    swap
    · simp only [he, ite_false]
      intro x hx
      exact absurd hx (Finset.notMem_empty x)
    by_cases he' : (h.gdT pr M ω).Elig (h.failT pr M ω) (i + 1) P'
    swap
    · simp only [he', ite_false]
      intro x _ z hz
      exact absurd hz (Finset.notMem_empty z)
    simp only [he, he', ite_true]
    refine ordRun_separated hok hM hΛ (by linarith only [hC₁]) (by rw [← hHdef]; omega) hω
      (Nat.succ_pos i) (by rw [← hHdef]; omega) he he' ?_
    rintro rfl
    exact hcc (hPc.symm.trans hPc')
  · intro i c ω hc
    rw [hR'ret]
    exact hR'acc i c ω hc
  · intro ω hω
    have e : R'.datAt ω 0 (R'.ret 0) = h.R.datAt ω 0 (h.R.ret 0) := by
      unfold LegRun.datAt
      rw [hR'0, hR'ret]
    rw [e]
    obtain ⟨⟨a1, a2, ⟨a3, a4, a5⟩, a6⟩, b1, b2, -⟩ := hok.entrance ω hω
    exact ⟨⟨a1, a2, ⟨a3, a4, i9_empErr_mono a5 (by linarith only [hcv8])⟩, a6⟩, b1,
      fun x => (b2 x).trans hcv8⟩
  · intro ω hω i hi
    refine ⟨by rw [hR'nc, ite_eq_left hi], fun c hc => (hR'W i c ω hω hi hc).1⟩

/-! ### The ordinary returns of one evolution -/

/-- A return reached by the run of the host is reached by a run with `H` returns that has the same
states on the legs up to `H`. -/
private theorem ordRun_reach {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {R R' : LegRun L n Ωs} (hR : R.OK) (hret' : R'.ret = R.ret)
    {ω : GridSpace (Site L) n Ωs} {H i : ℕ} (hi1 : 1 ≤ i) (hiH : i ≤ H) (hJ' : R'.J = H)
    (hHJ : H ≤ R.J) (hn : R.ret H < n)
    (hst : ∀ p ≤ H, ∀ j, (R'.leg p).st ω j = (R.leg p).st ω j)
    (h : R.ret i - R.ret 0 ≤ R.uStop ω) : R'.ret i - R'.ret 0 ≤ R'.uStop ω := by
  have hret : StrictMono R.ret := hR.1
  have h0i : R.ret 0 ≤ R.ret i := hret.monotone (Nat.zero_le _)
  have hiH' : R.ret i ≤ R.ret H := hret.monotone hiH
  have hHH : R.ret H ≤ R.ret (H + 1) := hret.monotone (Nat.le_succ _)
  unfold LegRun.uStop
  rw [hret', hJ']
  refine ordLegs_le_firstBad _ (by omega) fun v hv hbad => hbad ?_
  have hvi : R.ret 0 + v < R.ret i := by omega
  have hidx : returns_idx R.ret (R.ret 0 + v) ≤ i - 1 :=
    Nat.sInf_le (show R.ret 0 + v < R.ret (i - 1 + 1) by rwa [Nat.sub_add_cancel hi1])
  have e1 : R'.legIdx (R.ret 0 + v) = returns_idx R.ret (R.ret 0 + v) := by
    unfold LegRun.legIdx
    rw [hret', hJ']
    exact min_eq_left (by omega)
  have e2 : R.legIdx (R.ret 0 + v) = returns_idx R.ret (R.ret 0 + v) := by
    unfold LegRun.legIdx
    exact min_eq_left (by omega)
  have hal : R.AliveTo ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v + 1) := by
    unfold LegRun.uStop at h
    have h' := lt_of_lt_of_le (show v < R.ret i - R.ret 0 by omega) h
    by_contra hc
    exact absurd ((firstBad_le_iff _ _ ω v).2 (Or.inr ⟨v, le_rfl,
      (h'.trans_le (firstBad_le _ _ _)).le, hc⟩)) (not_le.2 h')
  rw [e2] at hal
  rw [e1]
  intro i' hi' j' h1 h2
  rw [hret'] at h1 h2 ⊢
  rw [hst i' (by omega)]
  exact hal i' hi' j' h1 h2

/-- The measure of a host is at most one. -/
private theorem ordRun_prob (h : TrnHost) (A : Set h.Ω) : h.μ A ≤ 1 := by
  have : IsProbabilityMeasure (gridMeasure (ι := Site h.L) h.P) := by
    unfold gridMeasure stdGauss
    infer_instance
  exact prob_le_one (μ := gridMeasure (ι := Site h.L) h.P)

/-- The sizes of the four ceilings that stand before the order of the constants. -/
private theorem ordRun_signs : InLow fun kt sl c _ pr _ _ =>
    0 ≤ kt ∧ 1 ≤ c ∧ 1 ≤ pr.H₂ ∧ sl ≤ pr.H₁ := by
  unfold InLow InOrder
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with kt hkt
  refine Eventually.of_forall fun sl => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
  refine Eventually.of_forall fun cx => Eventually.of_forall fun k => ?_
  filter_upwards [eventually_ge_atTop sl] with H₁ hH₁
  refine Eventually.of_forall fun τ => Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  exact Eventually.of_forall fun Hs => Eventually.of_forall fun C₁ => Eventually.of_forall fun D₁ =>
    Eventually.of_forall fun Rs => Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ e _ => Eventually.of_forall fun cv => Eventually.of_forall fun AF =>
    Eventually.of_forall fun N0 => Eventually.of_forall fun M => ⟨hkt, hc, hH₂, hH₁⟩

/-- *First contact on the ordinary legs.* Outside probability `V^{−75}` every node of every leg
    before `T_H`, both
ends included, lies in the guard with a strict margin. -/
theorem trn_firstContact (lo : TrnLow) (hlo : lo.OK) (hE : TransferRootStmt) (hC : CompareStmt') :
    ForTrn' lo fun _ pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ¬ ∀ p < lvJ pr M, h.LegIn p ω} ≤
      ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-75 : ℝ)) := by
  classical
  obtain ⟨hq, -, -, hκ0, hκ1, hκ2, hρ0, hρ1, hqg0, hqg1, -, hb0, hbB, -, -, hCq, -, -, hD₂, hCF,
    -⟩ := hlo.1
  obtain ⟨KV₀, HF⟩ := ordRun_firstContact lo.aH lo.κm lo.κp lo.ρ₀ (2 * lo.D₂) lo.pow
    (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent) lo.Cm 1 (lo.b / (1 / 4)) (1 / 4 * lo.B) {0, 60}
    (fun _ => 1 / 4 * lo.Cent) (by unfold LowPar.pow; linarith) ⟨hκ0, hκ1, hκ2⟩
    ⟨hρ0, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩ (by simp) le_rfl
  have HS := (trn_start lo hlo).and (trn_ranks' lo hlo)
  unfold ForTrn' InLow at HS ⊢
  filter_upwards [HS, eventually_ge_atTop KV₀] with kt HS hkt
  obtain ⟨c₀, -, HF⟩ := HF kt hkt
  filter_upwards [HS] with sl HS
  filter_upwards [HS, eventually_ge_atTop c₀] with c HS hc
  obtain ⟨k₀, HF⟩ := HF c hc
  filter_upwards [HS] with cx HS
  unfold InOrder at HS ⊢
  filter_upwards [HS, eventually_ge_atTop k₀, eventually_ge_atTop 600] with k HS hk₀ hk
  filter_upwards [HS] with H₁ HS
  have hτ0 : (0 : ℝ) < min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [HS, Ioc_mem_nhdsGT hτ0] with τ HS hτ
  filter_upwards [HS, Ioc_mem_nhdsGT (div_pos hτ.1 (by positivity : (0 : ℝ) < 10 ^ 5))]
    with α HS hα
  obtain ⟨C1, hC1, Rs, hRs, HF⟩ := HF k hk₀ hk τ hτ.1 hτ.2 α hα.1 hα.2
  obtain ⟨Hlow, -, HF⟩ := HF H₁
  filter_upwards [HS, eventually_ge_atTop Hlow] with H₂ HS hH₂
  obtain ⟨cp, δj, a0, hcp, hδj, ha0, AF0, HF⟩ := HF H₂ hH₂
  filter_upwards [HS] with Hs HS
  filter_upwards [HS, eventually_ge_atTop (62 * C1), eventually_gt_atTop (1 : ℝ)]
    with C₁ HS hC₁ hC₁1
  filter_upwards [HS] with D₁ HS
  filter_upwards [HS, eventually_ge_atTop Rs, eventually_gt_atTop (1 : ℝ)] with Rs' HS hRs' hRs1
  filter_upwards [HS] with c₂ HS
  filter_upwards [HS] with c₃ HS
  filter_upwards [HS] with H₃ HS
  intro e he
  filter_upwards [HS e he, Ioc_mem_nhdsGT (lt_min hcp (by norm_num : (0 : ℝ) < 1 / 8))]
    with cv HS hcv
  filter_upwards [HS, eventually_ge_atTop AF0] with AF HS hAF
  obtain ⟨N0', HF⟩ := HF AF hAF
  filter_upwards [HS, eventually_ge_atTop N0'] with N0 HS hN0
  have hmin : 0 < min (min δj (a0 / 2)) 1 := lt_min (lt_min hδj (by linarith)) one_pos
  filter_upwards [HS, ordRun_rows ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs', c₂, c₃, H₃, cv, AF, N0⟩
    hC₁1 hRs1 hτ.1 (B := lo.Cq + 1) (D₂ := lo.D₂) (by linarith) hD₂ hmin] with M HS hrows
  intro h hok
  obtain ⟨hstart, hrank⟩ := HS h hok
  obtain ⟨hM1, hΛ, hΛB, hH, hlast, hΛT, hrow⟩ := hrows
  obtain ⟨R', rk, Ng, hR'OK, hR'J, hR'ret, hR'0, hR'n, hR'H, hcm, hhop, hT, hC1T, hRsT, hlog, hTJ,
    hγL, hcpγ, hδ, ha, hord, hsep, hacc, hent, hagree, -⟩ := ordRun_host hok hC₁1 hRs1
      (hcv.2.trans (min_le_right _ _)) (by linarith only [hC1]) hC₁ hRs'
      (hcv.2.trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) ha0 hM1 hΛ hΛB hH hlast hΛT hCq hrow hrank
  have egp : (lo.warm kt c H₂).gp = ⟨1 / 8, c, H₂, kt, c⟩ := by
    change (⟨lo.gp.q, c, H₂, kt, c⟩ : GuardPar) = _
    rw [hq]
  have hfc := HF h.L h.n h.Ωs h.P R' Ng (tN h.R 0) (tN h.R) rk h.G0 h.ms h.warm hR'OK hR'n
    (fun i => by
      have h1 := ordLegs_runHyps_mono (hR'H i) hN0
      rwa [egp] at h1)
    hcm hhop hT rfl hC1T hRsT hlog hTJ hγL hcpγ hδ ha hord hsep hacc
    (by rw [hR'ret]; exact hok.warmData.2.2) hent
    (fun ω hω => by
      unfold ordLegs_In
      rw [hR'0, hR'ret]
      exact hstart ω hω)
  unfold CondFail at hfc
  refine (measure_mono ?_).trans (hfc.trans (mul_le_of_le_one_right zero_le (ordRun_prob h _)))
  rintro ω ⟨hω, hbad⟩
  refine ⟨hω, fun H => hbad fun p hp j hj => ?_⟩
  have h1 := H p (by rw [hR'J]; exact hp) j (by rw [hR'ret]; exact hj)
  have h2 := hagree ω hω p hp.le
  unfold ordLegs_In at h1
  rw [h2.1, h2.2.2, hR'ret] at h1
  exact h1

/-- The estimates at an ordinary return that is reached, with the low source ceilings through
order 30. -/
theorem trn_run_low (lo : TrnLow) (hlo : lo.OK) : ForTrn' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (lvJ pr M), h.Reach ω i ∧
      ¬ RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (srcOf lo.Sl pr.H₁) h.ms lo.ρ₀
        lo.κm i} ≤ ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-75 : ℝ)) := by
  classical
  obtain ⟨hq, -, -, hκ0, hκ1, hκ2, hρ0, hρ1, hqg0, hqg1, -, hb0, hbB, -, -, hCq, -, -, hD₂, hCF,
    -⟩ := hlo.1
  have hq01 : 0 < lo.gp.q ∧ lo.gp.q < 1 := by rw [hq]; norm_num
  have HU := runUnif_retGood_all' lo.gp.q hq01 lo.aH lo.κm lo.κp lo.ρ₀ (2 * lo.D₂) lo.pow
    (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent) lo.Cm 1 (lo.b / (1 / 4)) (1 / 4 * lo.B) {0, 60}
    (fun _ => 1 / 4 * lo.Cent) (by unfold LowPar.pow; linarith) ⟨hκ0, hκ1, hκ2⟩
    ⟨hρ0, by linarith⟩ ⟨by linarith, by rw [hq]; linarith⟩ ⟨by positivity, by linarith⟩ (by simp)
    le_rfl
  have HS := trn_ranks' lo hlo
  unfold ForTrn' InLow at HS ⊢
  filter_upwards [HS] with kt HS
  obtain ⟨Slo, hSlo, HU⟩ := HU kt
  filter_upwards [HS, eventually_ge_atTop (∑ j ∈ Finset.range 31, 2 * Slo j)] with sl HS hsl
  filter_upwards [HS, eventually_ge_atTop (1 : ℝ)] with c HS hc
  obtain ⟨k₀, HU⟩ := HU c c hc
  filter_upwards [HS] with cx HS
  unfold InOrder at HS ⊢
  filter_upwards [HS, eventually_ge_atTop k₀, eventually_ge_atTop 600] with k HS hk₀ hk
  obtain ⟨Hn, S, -, hSm, -, hSlow, Cκ, hCκ, HU⟩ := HU k hk₀ hk
  filter_upwards [HS, eventually_ge_atTop (S (k + 10))] with H₁ HS hH₁
  have hτ0 : (0 : ℝ) < min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [HS, Ioc_mem_nhdsGT hτ0] with τ HS hτ
  filter_upwards [HS, Ioc_mem_nhdsGT (div_pos hτ.1 (by positivity : (0 : ℝ) < 10 ^ 5))]
    with α HS hα
  have hη : (Cκ + 1) * (1 / (800 * (Cκ + 1))) < 1 / 400 := by
    have e : (Cκ + 1) * (1 / (800 * (Cκ + 1))) = 1 / 800 := by
      field_simp
    rw [e]
    norm_num
  obtain ⟨C1, hC1, Rs, hRs, HU⟩ := HU τ hτ.1 hτ.2 α hα.1 hα.2 (1 / (800 * (Cκ + 1)))
    (by positivity) hη
  obtain ⟨An, -, HU⟩ := HU H₁
  filter_upwards [HS, eventually_ge_atTop Hn, eventually_ge_atTop An, eventually_ge_atTop (1 : ℝ)]
    with H₂ HS hHn hAn hH₂1
  obtain ⟨cp, δj, a0, hcp, hδj, ha0, AF0, HU⟩ :=
    HU ⟨lo.gp.q, c, H₂, kt, c⟩ rfl rfl rfl rfl hH₂1
  filter_upwards [HS] with Hs HS
  filter_upwards [HS, eventually_ge_atTop (62 * C1), eventually_gt_atTop (1 : ℝ)]
    with C₁ HS hC₁ hC₁1
  filter_upwards [HS] with D₁ HS
  filter_upwards [HS, eventually_ge_atTop Rs, eventually_gt_atTop (1 : ℝ)] with Rs' HS hRs' hRs1
  filter_upwards [HS] with c₂ HS
  filter_upwards [HS] with c₃ HS
  filter_upwards [HS] with H₃ HS
  intro e he
  filter_upwards [HS e he, Ioc_mem_nhdsGT (lt_min hcp (by norm_num : (0 : ℝ) < 1 / 8))]
    with cv HS hcv
  filter_upwards [HS, eventually_ge_atTop AF0] with AF HS hAF
  obtain ⟨N0', HU⟩ := HU AF hAF
  filter_upwards [HS, eventually_ge_atTop N0'] with N0 HS hN0
  have hmin : 0 < min (min δj (a0 / 2)) 1 := lt_min (lt_min hδj (by linarith)) one_pos
  filter_upwards [HS, ordRun_rows ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs', c₂, c₃, H₃, cv, AF, N0⟩
    hC₁1 hRs1 hτ.1 (B := lo.Cq + 1) (D₂ := lo.D₂) (by linarith) hD₂ hmin] with M HS hrows
  intro h hok
  have hrank := HS h hok
  obtain ⟨hM1, hΛ, hΛB, hH, hlast, hΛT, hrow⟩ := hrows
  obtain ⟨R', rk, Ng, hR'OK, hR'J, hR'ret, hR'0, -, hR'H, hcm, hhop, hT, hC1T, hRsT, hlog, hTJ,
    hγL, hcpγ, hδ, ha, hord, hsep, hacc, hent, hagree, hcomps⟩ := ordRun_host hok hC₁1 hRs1
      (hcv.2.trans (min_le_right _ _)) (by linarith only [hC1]) hC₁ hRs'
      (hcv.2.trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) ha0 hM1 hΛ hΛB hH hlast hΛT hCq hrow hrank
  have hcg : ∀ i, (h.cg i).Comparable lo.κm lo.κp
      (Spatial.ellAt (1 / (R'.leg 0).γ) (tN h.R i)) := by
    intro i
    have e : 1 / (R'.leg 0).γ = h.K M := by rw [hR'0, hok.scale.2, one_div_one_div]
    rw [e]
    exact (hok.cells i).1
  have hfc := (HU h.L h.n h.Ωs h.P R' Ng (tN h.R 0) (tN h.R) rk h.cg h.G0 h.ms h.warm hR'OK
    (fun i => ordLegs_runHyps_mono (hR'H i) hN0) hcm hhop hT rfl hC1T hRsT hlog hTJ hγL hcpγ hδ
    ha hord hsep hacc hcg (by rw [hR'ret]; exact hok.warmData.2.2) hent).2
  unfold CondFail at hfc
  refine (measure_mono ?_).trans (hfc.trans (mul_le_of_le_one_right zero_le (ordRun_prob h _)))
  rintro ω ⟨hω, i, hi, hr, hbad⟩
  obtain ⟨hi1, hiH⟩ := Finset.mem_Icc.1 hi
  obtain ⟨Ng', hH'⟩ := hok.hyps
  refine ⟨hω, i, by rw [hR'J]; exact hi, ?_, fun hG => hbad ?_⟩
  · exact ordRun_reach hok.coh hR'ret hi1 hiH hR'J
      (by rw [hok.comp.1]; omega)
      (lt_of_le_of_lt (hok.coh.1.monotone (Nat.le_add_right _ _)) hok.nodes.2)
      (fun p hp => (hagree ω hω p hp).1) hr
  · have hi' := lt_of_lt_of_le (Nat.sub_lt hi1 one_pos) hiH
    have hd : R'.datAt ω (i - 1) (R'.ret i) = h.R.datAt ω (i - 1) (h.R.ret i) := by
      unfold LegRun.datAt
      rw [hR'ret, (hagree ω hω (i - 1) hi'.le).2.1]
    refine ordRun_good_mono hd (hcomps ω hω _ hi').1 (hcomps ω hω _ hi').2
      (hH' (i - 1)).2.2.2.2.1.1 hHn hAn (fun j hj => ?_) hG
    change S j ≤ srcOf sl H₁ j
    unfold srcOf
    split_ifs with h30
    · rw [hSlow j h30]
      refine le_trans (Finset.single_le_sum (f := fun j => 2 * Slo j) (fun j _ => ?_)
        (Finset.mem_range.2 (by omega : j < 31))) hsl
      linarith only [hSlo j]
    · exact (hSm hj).trans hH₁

/-- The arrival at the ordinary returns, with the low source ceilings through order 30. -/
theorem trn_arrival (lo : TrnLow) (hlo : lo.OK) (hE : TransferRootStmt) (hC : CompareStmt') :
    ForTrn' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (lvJ pr M), ¬ (h.Reach ω i ∧
      RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (srcOf lo.Sl pr.H₁) h.ms lo.ρ₀
        lo.κm i)} ≤ h.small := by
  have H1 := trn_firstContact lo hlo hE hC
  have H2 := trn_run_low lo hlo
  unfold ForTrn' at H1 H2 ⊢
  refine InLow.mono (InLow.and (InLow.and H1 H2) ordRun_signs) ?_
  rintro kt sl c cx pr e M ⟨⟨H1, H2⟩, hkt, hc, hH₂, -⟩ h hok
  have h1 := H1 h hok
  have h2 := H2 h hok
  have hq : lo.gp.q = 1 / 8 := hlo.1.1
  obtain ⟨Ng, hH⟩ := hok.hyps
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 (NeZero.ne h.L)) with hL | hL
  · refine (ordRun_prob h _).trans_eq ?_
    unfold CenHost.small
    rw [← hL, Nat.cast_one, one_pow, Real.one_rpow, ENNReal.ofReal_one]
  refine (measure_mono (t := {ω | ω ∈ h.warm ∧ ¬ ∀ p < lvJ pr M, h.LegIn p ω} ∪
    {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (lvJ pr M), h.Reach ω i ∧ ¬ RetGood h.R ω h.cg (tN h.R)
      pr.α (lo.out kt sl c cx pr.H₂).gp.q pr.H₂ pr.H₂ pr.k
      (srcOf (lo.out kt sl c cx pr.H₂).Sl pr.H₁) h.ms (lo.out kt sl c cx pr.H₂).ρ₀
      (lo.out kt sl c cx pr.H₂).κm i}) ?_).trans ((measure_union_le _ _).trans
        ((add_le_add h1 h2).trans ?_))
  · rintro ω ⟨hω, i, hi, hbad⟩
    by_cases hleg : ∀ p < lvJ pr M, h.LegIn p ω
    swap
    · exact Or.inl ⟨hω, hleg⟩
    obtain ⟨-, hiH⟩ := Finset.mem_Icc.1 hi
    have hreach : h.Reach ω i := by
      refine reach_of_legIn hok.coh hH ?_ ?_ ?_ ?_ ?_ ω (by rw [hok.comp.1]; omega)
        (le_of_lt (lt_of_le_of_lt (hok.coh.1.monotone (show i ≤ lvJ pr M + 500 by omega))
          hok.nodes.2)) fun p hp => hleg p (by omega)
      · change 0 ≤ lo.gp.q
        rw [hq]
        norm_num
      · change 0 ≤ c
        linarith only [hc]
      · exact hH₂
      · exact hkt
      · change 0 ≤ c
        linarith only [hc]
    exact Or.inr ⟨hω, i, hi, hreach, fun hG => hbad ⟨hreach, hG⟩⟩
  · have hV : (2 : ℝ) ≤ (h.L : ℝ) ^ 2 := by
      have h3 : (2 : ℝ) ≤ h.L := by exact_mod_cast hL
      nlinarith only [h3]
    have hV0 : (0 : ℝ) < (h.L : ℝ) ^ 2 := by linarith only [hV]
    have hx : 0 ≤ ((h.L : ℝ) ^ 2) ^ (-75 : ℝ) := Real.rpow_nonneg hV0.le _
    rw [← ENNReal.ofReal_add hx hx]
    refine ENNReal.ofReal_le_ofReal ?_
    have h14 : 2 ≤ ((h.L : ℝ) ^ 2) ^ (14 : ℝ) := by
      refine hV.trans ?_
      conv_lhs => rw [← Real.rpow_one ((h.L : ℝ) ^ 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hV]) (by norm_num)
    have e : ((h.L : ℝ) ^ 2) ^ (-61 : ℝ) =
        ((h.L : ℝ) ^ 2) ^ (14 : ℝ) * ((h.L : ℝ) ^ 2) ^ (-75 : ℝ) := by
      rw [← Real.rpow_add hV0]
      norm_num
    rw [e, ← two_mul]
    exact mul_le_mul_of_nonneg_right h14 hx

/-- Every ordinary return is reached with its run estimates. -/
theorem trn_ordRun' (lo : TrnLow) (hlo : lo.OK) (hE : TransferRootStmt) (hC : CompareStmt') :
    ForTrn' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ¬ h.OrdRun lo pr M ω} ≤ h.small := by
  have H1 := trn_arrival lo hlo hE hC
  unfold ForTrn' at H1 ⊢
  refine InLow.mono (InLow.and H1 ordRun_signs) ?_
  rintro kt sl c cx pr e M ⟨H1, -, -, -, hsl⟩ h hok
  refine (measure_mono ?_).trans (H1 h hok)
  rintro ω ⟨hω, hbad⟩
  refine ⟨hω, ?_⟩
  by_contra hcon
  obtain ⟨Ng, hH⟩ := hok.hyps
  refine hbad fun i hi => ?_
  have h2 : h.Reach ω i ∧ RetGood h.R ω h.cg (tN h.R) pr.α (lo.out kt sl c cx pr.H₂).gp.q pr.H₂
      pr.H₂ pr.k (srcOf (lo.out kt sl c cx pr.H₂).Sl pr.H₁) h.ms (lo.out kt sl c cx pr.H₂).ρ₀
      (lo.out kt sl c cx pr.H₂).κm i := by
    by_contra h3
    exact hcon ⟨i, hi, h3⟩
  refine ⟨h2.1, ordRun_good_mono rfl rfl (fun _ _ => rfl) (hH (i - 1)).2.2.2.2.1.1 le_rfl le_rfl
    (fun j _ => ?_) h2.2⟩
  change srcOf sl pr.H₁ j ≤ pr.H₁
  unfold srcOf
  split_ifs
  exacts [hsl, le_rfl]

end Anderson2D.Trans

end

end
