module

public import Anderson2D.Flow.SourceBlock
public import Anderson2D.Flow.SourcesSteps

/-!
# The restricted sources along the run

(9.12): the source bounds of §9.1.10 on at most `V^{A₀}` spaces with frames measurable at their
restart nodes, at every alive node up to the stop, jointly for all spaces.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

set_option maxHeartbeats 1000000 in
-- the suppliers of (9.12) are applied in one context
/-- (9.12): the low constants `C_j`,
`j ≤ 30`, are fixed from `m₀` and the low data `K₀, K₆₀, K₁₂₀, K_V` before the gap `q`, `J`, `K₄₀`,
the comparability constants, `A₀`, `D`, `B`, the schedule and `𝒜`; then, for `ε_i ≥ 0`, the
base-matrix exponent `a_H`, the high data `C_k` and the envelope (9.4) as
localization at the nodes before `τ` and at each restart, `C_κ` after all constants. For at most
`V^{A₀}` spaces of dimension `≤ a₀𝔪`, each spanned by a frame measurable at its restart node before
`τ`, the bounds hold at every alive node `≤ τ` from the restart on, jointly for all spaces. -/
theorem flow_sources (m₀ : ℕ) (hm₀ : 32 ≤ m₀) (K0 K60 K120 KV : ℝ) :
    ∃ Clow : ℕ → ℝ, (∀ j, 0 < Clow j) ∧
    ∀ (q J K40 κm κp A0 D Bw : ℝ), 0 ≤ q → q < 1 → 0 < κm → κm ≤ κp → 0 < D → 0 < Bw →
    ∀ (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin → 2 * m₀ + 200 < sc.k →
    ∀ (Ac aH Ck Cf Cs εi : ℝ), 0 ≤ εi →
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧ (∀ j : ℕ, j ≤ 30 → Cj j = Clow j) ∧
    ∃ Cκ : ℝ, 0 < Cκ ∧ ∃ a0 cvol : ℝ, 0 < a0 ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF →
    ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (r : Run l n Ωs) (Ng i T : ℝ) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)) (ι : Type)
      [Fintype ι] (dim : ι → ℕ) (frame : ∀ v, Fin (dim v) → GridSpace (Site l) n Ωs → Site l → ℂ)
      (kr : ι → ℕ) (φ : Site l → ℝ),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = ⟨q, J, Ac, KV, K40⟩ → r.BaseOK →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) →
      pVol l ≤ cvol / r.γ → r.t 0 = i → Bw * Real.log (1 / r.γ) ≤ i → gridTime r.g n ≤ T →
      T ≤ pVol l → Measurable[gridPast r.k₀] r.z₀ → MeasurableSet[gridPast r.k₀] A →
      r.IsStop τ → r.AliveBefore τ → IsLip φ → (Fintype.card ι : ℝ) ≤ ((l : ℝ) ^ 2) ^ A0 →
      (∀ v, (dim v : ℝ) ≤ a0 / r.γ) → (∀ v, r.k₀ ≤ kr v ∧ kr v ≤ n) →
      (∀ v e, Measurable[gridPast (kr v)] (frame v e)) →
      (∀ v (m : ℕ), gridTime r.g (kr v) + m ≤ T → ∃ k, gridTime r.g k = gridTime r.g (kr v) + m) →
      (∀ ω ∈ A, (r.dat ω 0).J (2 * sc.k) ≤ Ck) →
      (∀ ω j, j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * sc.k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j) ∧
        ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤
          fieldEnv Cf εi i Cs (pVol l) (1 / r.γ) (r.t j - i)) →
      CondFail l (gridMeasure P) A {ω | ∃ v, ∃ j ≤ τ ω, kr v ≤ r.k₀ + j ∧ kr v < r.k₀ + τ ω ∧
        (r.st ω j).1 = true ∧
        (∀ a, ‖(r.dat ω (kr v - r.k₀)).ν a‖ + 1 / (r.dat ω (kr v - r.k₀)).y a ≤
          fieldEnv Cf εi i Cs (pVol l) (1 / r.γ) (gridTime r.g (kr v) - i)) ∧
        ¬ SourceBounds (r.dat ω j) (kappaReg Cκ (gridTime r.g (kr v)) (r.t j)) φ m₀ Cj
          (spanOf fun e => frame v e ω)} D :=
  by
  set KIlo : ℝ := 2 ^ 60 * Real.sqrt (max KV 0 * max K0 0) +
    3 ^ 61 * Real.sqrt (max KV 0 * max K120 0) with hKIlo
  -- the low constants `C'_j`, `C''_j` (`j ≤ 30`) of (9.14), (9.15), before the guard
  choose! C1lo hC1lo HNlo using fun j (hj : 1 ≤ j) => flow_Ndrift j hj KIlo
  choose C2lo hC2lo HFlo using fun j : ℕ => flow_Fdrift j (K0 + K60)
  set C1L : ℕ → ℝ := fun j => if 1 ≤ j then C1lo j else 0 with hC1L
  have hC1L0 : ∀ j, 0 ≤ C1L j := fun j => by
    simp only [hC1L]
    split_ifs with h
    · exact (hC1lo j h).le
    · exact le_rfl
  have hpos : ∀ (C1 C2 : ℕ → ℝ), ∀ j, 0 < Real.sqrt (srcThrN C1 j) +
      srcThrF C1 C2 j ^ (1 / 4 : ℝ) + Real.sqrt 2 := by
    intro C1 C2 j
    have h1 := Real.sqrt_nonneg (srcThrN C1 j)
    have hF : 0 ≤ srcThrF C1 C2 j := by unfold srcThrF; positivity
    have h2 := Real.rpow_nonneg hF (1 / 4 : ℝ)
    have h3 : 0 < Real.sqrt 2 := by positivity
    linarith
  refine ⟨fun j => Real.sqrt (srcThrN C1L j) + srcThrF C1L C2lo j ^ (1 / 4 : ℝ) + Real.sqrt 2,
    hpos C1L C2lo, ?_⟩
  intro q J K40 κm κp A0 D Bw hq0 hq1 hκm hκp hD hBw sc δ Amin hv hk Ac aH Ck Cf Cs εi hεi
  set gp : GuardPar := ⟨q, J, Ac, KV, K40⟩ with hgpdef
  -- the high constants (`30 < j ≤ m₀`), after the guard and the schedule
  obtain ⟨Ckm, hCkm, HKM⟩ := comm_kernelMoment gp sc δ Amin hv
  choose! C1hi hC1hi HNhi using fun j (hj : 1 ≤ j) => flow_Ndrift j hj Ckm
  choose C2hi hC2hi HFhi using fun j : ℕ => flow_Fdrift j (K0 + Ck)
  set C1 : ℕ → ℝ := fun j => if j ≤ 30 then C1L j else if 1 ≤ j then C1hi j else 0 with hC1
  set C2 : ℕ → ℝ := fun j => if j ≤ 30 then C2lo j else C2hi j with hC2
  have hC10 : ∀ j, 0 ≤ C1 j := fun j => by
    simp only [hC1]
    split_ifs with h h'
    · exact hC1L0 j
    · exact (hC1hi j h').le
    · exact le_rfl
  have hC1lo_eq : ∀ j, 1 ≤ j → j ≤ 30 → C1 j = C1lo j := fun j h1 h2 => by
    simp [hC1, hC1L, h1, h2]
  have hC1hi_eq : ∀ j, 1 ≤ j → ¬ j ≤ 30 → C1 j = C1hi j := fun j h1 h2 => by
    simp [hC1, h1, h2]
  set HN : ℕ → ℝ := srcThrN C1 with hHN
  set HF : ℕ → ℝ := srcThrF C1 C2 with hHF
  set HA : ℕ → ℝ := fun _ => 1 with hHA
  have hHN1 : ∀ j, 1 ≤ HN j := fun j => (srcThrN_ge C1 hC10 j).2
  have hHN0 : HN 0 = 1 := by simp [hHN, srcThrN_def]
  have hHF1 : ∀ j, 1 ≤ HF j := fun j => by
    simp only [hHF, srcThrF]
    have : 0 ≤ C2 j ^ 2 * srcThrS C1 (j + 1) ^ 2 / 2 := by positivity
    linarith
  -- (9.16) at `j = 0`: the drift of `R`
  obtain ⟨CR, hCR, HR⟩ := flow_Adrift gp 0 HN HF sc δ Amin κm κp hv hq0 hq1 hκm hκp (by omega)
  -- the second stage of (9.14), (9.15), (9.16)
  choose! CNlo hCNlo HNDlo using fun j (hj : 1 ≤ j) (hjm : j ≤ m₀) =>
    HNlo j hj gp HN HF sc δ Amin κm κp hv hq0 hq1 hκm hκp (by omega)
  choose! CNhi hCNhi HNDhi using fun j (hj : 1 ≤ j) (hjm : j ≤ m₀) =>
    HNhi j hj gp HN HF sc δ Amin κm κp hv hq0 hq1 hκm hκp (by omega)
  choose! CFlo hCFlo HFDlo using fun j (hjm : j ≤ m₀) =>
    HFlo j gp HN HF sc δ Amin κm κp hv hq0 hq1 hκm hκp (by omega)
  choose! CFhi hCFhi HFDhi using fun j (hjm : j ≤ m₀) =>
    HFhi j gp HN HF sc δ Amin κm κp hv hq0 hq1 hκm hκp (by omega)
  choose! CA hCA HAD using fun j (hjm : j ≤ m₀) =>
    flow_Adrift gp j HN HF sc δ Amin κm κp hv hq0 hq1 hκm hκp (by omega)
  set CN : ℕ → ℝ := fun j => if j ≤ 30 then CNlo j else CNhi j with hCN
  set CF : ℕ → ℝ := fun j => if j ≤ 30 then CFlo j else CFhi j with hCF
  -- the division of §9.1.10
  choose! γN CHN hγN hCHN HDN using fun j (hj : 1 ≤ j) (hjm : j ≤ m₀) =>
    srcDiv_Ndrift j hj (C1 j) (CN j) CR (hC10 j) HN (srcThrN_eq C1 j hj)
  choose! γF CHF hγF hCHF HDF using fun j (hjm : j ≤ m₀) =>
    srcDiv_Fdrift j (C2 j) (CF j) CR HN HF (srcThrF_eq C1 C2 j)
  choose! γA CHA hγA hCHA HDA using fun j (hj : 1 ≤ j) (hjm : j ≤ m₀) =>
    srcDiv_Adrift j hj (CA j) CR 1 one_pos
  -- the regularizer of §9.1.7, from the initial ratios of §9.1.8
  obtain ⟨Cst, hCst, HINIT⟩ := flow_srcInit gp sc δ Amin κm κp hv hq0 hq1 hκm hκp m₀ (by omega)
    Bw Cf Cs εi hBw hεi
  set Cκ : ℝ := 2 * Cst + 2 with hCκ
  have hCκ0 : 0 < Cκ := by positivity
  have hCκ1 : 1 / 100 ≤ Cκ := by linarith
  -- the caps of the tested variables (`j ≤ m₀`) and of the pairings, through `flow_derivCap`
  obtain ⟨cS, hcS, aS0, aS2, CS, HCS⟩ := derivCaps_sources' q ⟨hq0, hq1⟩ aH m₀ Cκ
  obtain ⟨cP, hcP, aP0, aP2, CP, HCP⟩ := derivCaps_srcR' q ⟨hq0, hq1⟩ aH
  obtain ⟨AF1, HAF1⟩ := flow_derivCap gp aH cS aS0 aS2 CS hcS
  obtain ⟨AF2, HAF2⟩ := flow_derivCap gp aH cP aP0 aP2 CP hcP
  -- the block tests of §9.1.10
  set CH : ℝ := 1 + ∑ j ∈ Finset.range (m₀ + 1), (max (CHN j) 0 + max (CHF j) 0 + max (CHA j) 0)
    with hCHdef
  have hCHle : ∀ j ≤ m₀, CHN j ≤ CH ∧ CHF j ≤ CH ∧ CHA j ≤ CH := by
    intro j hj
    have hmem : j ∈ Finset.range (m₀ + 1) := Finset.mem_range.2 (by omega)
    have h1 := Finset.single_le_sum (f := fun j => max (CHN j) 0 + max (CHF j) 0 + max (CHA j) 0)
      (fun i _ => by positivity) hmem
    set S := ∑ j ∈ Finset.range (m₀ + 1), (max (CHN j) 0 + max (CHF j) 0 + max (CHA j) 0)
    have e : CH = 1 + S := rfl
    have a1 := le_max_left (CHN j) 0
    have a2 := le_max_left (CHF j) 0
    have a3 := le_max_left (CHA j) 0
    have b1 := le_max_right (CHN j) 0
    have b2 := le_max_right (CHF j) 0
    have b3 := le_max_right (CHA j) 0
    clear_value S
    refine ⟨by linarith, by linarith, by linarith⟩
  have hCH : 0 < CH := by
    have : 0 ≤ ∑ j ∈ Finset.range (m₀ + 1), (max (CHN j) 0 + max (CHF j) 0 + max (CHA j) 0) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  set Amax : ℝ := 1 + 2 * m₀ with hAmax
  obtain ⟨AF3, HAF3⟩ := flow_srcBlock Amax CH (1 / 200) D (by positivity) hCH (by norm_num) hD
  obtain ⟨AF4, HAF4⟩ := flow_srcOsc D hD
  -- the volume constants of the union bound of §9.1.10
  set γ0 : ℝ := 1 / (1 + ∑ j ∈ Finset.range (m₀ + 1),
    (max (1 / γN j) 0 + max (1 / γF j) 0 + max (1 / γA j) 0)) with hγ0def
  set cst : ℝ := min (1 / (160000 * CH)) (1 / (250000 * (8 * CR + 1))) with hcst
  have hcst0 : 0 < cst := lt_min (by positivity) (by positivity)
  set m₁ : ℝ := 2 + 2000 * (m₀ + 1) / cst ^ 2 with hm₁
  set cvol : ℝ := min (min (min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000))
    (cst / (3 * (max A0 0 + D + 1)))) (1 / m₁) with hcvol
  set Cj : ℕ → ℝ := fun j => Real.sqrt (HN j) + HF j ^ (1 / 4 : ℝ) + Real.sqrt 2 with hCj
  have hCjlo : ∀ j : ℕ, j ≤ 30 →
      Cj j = Real.sqrt (srcThrN C1L j) + srcThrF C1L C2lo j ^ (1 / 4 : ℝ) + Real.sqrt 2 := by
    intro j hj
    have hS : ∀ i : ℕ, i ≤ 31 → srcThrS C1 i = srcThrS C1L i := fun i hi =>
      srcThrS_congr C1 C1L i fun d hd => by simp [hC1, show d ≤ 30 by omega]
    have hN : HN j = srcThrN C1L j := by
      simp only [hHN, srcThrN]
      rw [hS (j + 1) (by omega), hS j (by omega)]
    have hF : HF j = srcThrF C1L C2lo j := by
      simp only [hHF, srcThrF]
      rw [hS (j + 1) (by omega), show C2 j = C2lo j by simp [hC2, hj]]
    simp only [hCj, hN, hF]
  have hCjpos : ∀ j, 0 < Cj j := fun j => by
    have h1 := Real.sqrt_nonneg (HN j)
    have h2 := Real.rpow_nonneg (le_trans zero_le_one (hHF1 j)) (1 / 4 : ℝ)
    have h3 : 0 < Real.sqrt 2 := by positivity
    simp only [hCj]
    linarith
  have hγ0pos : 0 < γ0 := by
    have : 0 ≤ ∑ j ∈ Finset.range (m₀ + 1),
        (max (1 / γN j) 0 + max (1 / γF j) 0 + max (1 / γA j) 0) :=
      Finset.sum_nonneg fun i _ => by positivity
    positivity
  have hm₁pos : 0 < m₁ := by positivity
  have hcvol0 : 0 < cvol := by
    have hA0 : 0 < 3 * (max A0 0 + D + 1) := by
      have := le_max_right A0 0
      linarith
    refine lt_min (lt_min (lt_min (lt_min (lt_min one_pos hγ0pos) (by positivity)) (by norm_num))
      (by positivity)) (by positivity)
  have hcvol5 : cvol ≤ min (min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000))
      (cst / (3 * (max A0 0 + D + 1))) := min_le_left _ _
  have hcvol4 : cvol ≤ min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000) :=
    hcvol5.trans (min_le_left _ _)
  have hcvol3 : cvol ≤ min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2) := hcvol4.trans (min_le_left _ _)
  have hcvol1 : cvol ≤ 1 := hcvol3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcvolγ : cvol ≤ γ0 := hcvol3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcvolR : cvol ≤ (1000 * CR)⁻¹ ^ 2 := hcvol3.trans (min_le_right _ _)
  have hcvolk : cvol ≤ 1 / 1000 := hcvol4.trans (min_le_right _ _)
  have hcvolA : cvol ≤ cst / (3 * (max A0 0 + D + 1)) := hcvol5.trans (min_le_right _ _)
  have hcvolm : cvol ≤ 1 / m₁ := min_le_right _ _
  have hγ0le : ∀ j ≤ m₀, (1 ≤ j → γ0 ≤ γN j ∧ γ0 ≤ γA j) ∧ γ0 ≤ γF j := by
    intro j hj
    have hmem : j ∈ Finset.range (m₀ + 1) := Finset.mem_range.2 (by omega)
    set S := ∑ j ∈ Finset.range (m₀ + 1),
      (max (1 / γN j) 0 + max (1 / γF j) 0 + max (1 / γA j) 0) with hS
    have h1 := Finset.single_le_sum
      (f := fun j => max (1 / γN j) 0 + max (1 / γF j) 0 + max (1 / γA j) 0)
      (fun i _ => by positivity) hmem
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
    have key : ∀ x : ℝ, 0 < x → max (1 / x) 0 ≤ S → γ0 ≤ x := fun x hx hle => by
      have h2 : 1 / x ≤ 1 + S := ((le_max_left _ _).trans hle).trans (le_add_of_nonneg_left
        zero_le_one)
      exact (one_div_le (by positivity) hx).2 h2
    have := le_max_right (1 / γN j) 0
    have := le_max_right (1 / γF j) 0
    have := le_max_right (1 / γA j) 0
    refine ⟨fun hj1 => ⟨key _ (hγN j hj1 hj) (by linarith), key _ (hγA j hj1 hj) (by linarith)⟩,
      key _ (hγF j hj) (by linarith)⟩
  obtain ⟨AF5, HAF5⟩ := sourcesSteps_dom q aH ⟨hq0, hq1⟩
  refine ⟨Cj, hCjpos, hCjlo, Cκ, hCκ0, cst / 200, cvol, by positivity, hcvol0,
    max (max (max AF1 AF2) (max AF3 AF4)) AF5, ?_⟩
  intro AF hAF'
  have hAF := (le_max_left _ _).trans hAF'
  obtain ⟨N1, HN1⟩ := HAF1 AF ((le_max_left _ _).trans ((le_max_left _ _).trans hAF))
  obtain ⟨N2, HN2⟩ := HAF2 AF ((le_max_right _ _).trans ((le_max_left _ _).trans hAF))
  obtain ⟨N3, HN3⟩ := HAF3 AF ((le_max_left _ _).trans ((le_max_right _ _).trans hAF))
  obtain ⟨N4, HN4⟩ := HAF4 AF ((le_max_right _ _).trans ((le_max_right _ _).trans hAF))
  obtain ⟨N5, HN5⟩ := HAF5 AF ((le_max_right _ _).trans hAF')
  refine ⟨max (max (max N1 N2) (max N3 N4)) N5, ?_⟩
  intro l _ n Ωs _ P _ r Ng i T Gs τ A ι _ dim frame kr φ hsz hE hgp hbase hBM hvol ht0 hBwi hTn
    hTp hz hA hτ halive hφ hcard hdim hkr hfr hgrid hCk hnode
  have hsz5 := hsz
  obtain ⟨hγ0, hγ1, hγV, hN0, hlV, hmesh, hx1, htr, hx2⟩ := hsz
  have hsz' : ∀ N, N ≤ max (max (max N1 N2) (max N3 N4)) N5 → GridSizes l r.γ r.g Ng r.x N AF D :=
    fun N hN => ⟨hγ0, hγ1, hγV, hN.trans hN0, hlV, hmesh, hx1, htr, hx2⟩
  have hsz1 := hsz' N1 ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hsz2 := hsz' N2 ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hsz3 := hsz' N3 ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hsz4 := hsz' N4 ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hdom5 := HN5 l n Ωs r Ng D (hsz' N5 (le_max_right _ _)) hE (by rw [hgp]) hbase hBM
    (hTn.trans hTp)
  have hp1 := sourcesSteps_pVol_ge l
  have hγc : r.γ ≤ cvol := by
    rw [le_div_iff₀ hγ0] at hvol
    exact (le_mul_of_one_le_left hγ0.le hp1).trans hvol
  have hγγ0 : r.γ ≤ γ0 := hγc.trans hcvolγ
  have hTp' : gridTime r.g n ≤ pVol l := hTn.trans hTp
  have hq : r.gp.q = q := by rw [hgp]
  -- the node facts at every node before `τ`
  have hnodeF : ∀ ω j, j < τ ω → RealSym (r.H0 ω) ∧
      ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
      RespGuard (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) gp.q gp.J gp.Ac gp.KV gp.K40
        40 := by
    intro ω j hj
    have hg := (halive ω j hj).2
    simp only [Run.guard, respGuardSet', hgp, Set.mem_ofPred_eq] at hg
    exact ⟨hbase.2 ω, hg.1, hg.2.1⟩
  have hh : ∀ ω j, 0 ≤ (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).h := by
    intro ω j
    simp only [RespData.h, stateData', remVar]
    positivity
  -- the kernel moments (`flow_lowKernel`, `comm_kernelMoment`) and the scalar moments
  have hIlo : ∀ ω j, j < τ ω → ∀ b : ℕ, b ≤ 30 →
      (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).I (2 * b) ≤ KIlo := by
    intro ω j hj b hb
    obtain ⟨-, -, hg⟩ := hnodeF ω j hj
    obtain ⟨-, h0, -, h120, -, -⟩ := hnode ω j hj
    exact flow_lowKernel KV K0 K120 _ (by simp only [stateData']; positivity) (hh ω j)
      hg.2.2.2.2.1 h0 h120 b hb
  have hIhi : ∀ ω j, j < τ ω → ∀ b ≤ m₀,
      (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).I (2 * b) ≤ Ckm := by
    intro ω j hj b hb
    obtain ⟨-, -, hg⟩ := hnodeF ω j hj
    exact HKM l (r.H0 ω) r.E r.γ (r.t j) (r.st ω j).2 b (Gs j) hγ0 hg
      (hnode ω j hj).2.2.2.2.2.1 (by omega)
  have hJlo : ∀ ω j, j < τ ω → ∀ b : ℕ, b ≤ 30 →
      (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).J (2 * b) ≤ K0 + K60 := by
    intro ω j hj b hb
    obtain ⟨-, h0, h60, -, -⟩ := hnode ω j hj
    have := flow_momentInterp _ (hh ω j) b 60 (by omega)
    exact this.trans (add_le_add h0 h60)
  have hJhi : ∀ ω j, j < τ ω → ∀ b ≤ m₀,
      (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).J (2 * b) ≤ K0 + Ck := by
    intro ω j hj b hb
    obtain ⟨-, h0, -, -, hk2, -⟩ := hnode ω j hj
    have := flow_momentInterp _ (hh ω j) b (2 * sc.k) (by omega)
    exact this.trans (add_le_add h0 hk2)
  -- the drift of `R` at a node, from (9.16) at `j = 0`
  have hRd : ∀ ω j', j' < τ ω → ∀ (sr : ℝ) (V : Submodule ℂ (Site l → ℂ)),
      SphereTests (r.dat ω j') (kappaReg Cκ sr (r.t j')) φ m₀ HN HF HA V → ∀ ξ ∈ V, ξ ≠ 0 →
      |genAt (r.H0 ω) r.E r.γ (fun d => srcR d ξ) (r.st ω j').2 (r.t j')| ≤
          CR * srcB (r.dat ω j') (kappaReg Cκ sr (r.t j')) ξ * Real.sqrt r.γ ∧
        bracketAt (r.H0 ω) r.E r.γ (fun d => srcR d ξ) (r.st ω j').2 (r.t j') ≤
          CR * srcB (r.dat ω j') (kappaReg Cκ sr (r.t j')) ξ ^ 2 * r.γ := by
    intro ω j' hj' sr V hST ξ hξV hξ
    simp only [Run.dat] at hST ⊢
    obtain ⟨hsym, hdom, hg⟩ := hnodeF ω j' hj'
    obtain ⟨hcomp, -, -, -, -, hmb, -⟩ := hnode ω j' hj'
    have hκ := sourcesSteps_kappa_pos Cκ sr (r.t j')
    have hward := fun rev => srcR_ward hsym hγ0 hdom
      (lipW (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')) φ) φ rev ξ
      (kappaReg Cκ sr (r.t j')) hκ.le
    have hB0 : 0 ≤ srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ sr (r.t j')) ξ :=
      add_nonneg (hward false).2.1 (mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    obtain ⟨h1, h2⟩ := HR l (r.H0 ω) r.E r.γ (r.t j') (kappaReg Cκ sr (r.t j')) (r.st ω j').2 φ
      false ξ ξ (Gs j') hsym hE hγ0 hγ1 (sourcesSteps_time_nonneg _ _) hκ hξ hξ hφ hdom hg hcomp hmb
      (fun d' hd' rev' v hv => by
        have hd0 : d' = 0 := by omega
        have hv' : v = ξ := by
          rcases hv with hv | hv
          · exact hv
          · exact hv
        subst hd0 hv'
        exact ⟨hHN0 ▸ (hward rev').2.2, (hST v hξV hξ rev' 0 (Nat.zero_le _)).2.1⟩)
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at h1 h2
    rw [Real.sqrt_mul_self hB0] at h1
    have hb := sourcesSteps_bracket_nonneg (r.H0 ω) r.E r.γ
      (fun d => (star ξ ⬝ᵥ (gj d (lipW d φ) 0 false).mulVec ξ).re) (r.st ω j').2 (r.t j') hγ0.le
    refine ⟨(sourcesSteps_im_le _ _).trans h1, ?_⟩
    calc bracketAt (r.H0 ω) r.E r.γ (fun d => srcR d ξ) (r.st ω j').2 (r.t j')
        ≤ CR * (srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
            (kappaReg Cκ sr (r.t j')) ξ * srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
            (kappaReg Cκ sr (r.t j')) ξ) * r.γ := by
          have : bracketAt (r.H0 ω) r.E r.γ (fun d => srcR d ξ) (r.st ω j').2 (r.t j') =
              bracketAt (r.H0 ω) r.E r.γ
                (fun d => (star ξ ⬝ᵥ (gj d (lipW d φ) 0 false).mulVec ξ).im) (r.st ω j').2
                (r.t j') := rfl
          rw [this]
          linarith
      _ = CR * srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
            (kappaReg Cκ sr (r.t j')) ξ ^ 2 * r.γ := by ring
  -- the generator inputs of the block test at a node: (9.14)–(9.16) through the
  -- division of §9.1.10, at every node before `τ` where the full-sphere tests hold on `V`
  set Hk : ℕ → Fin 6 → ℝ := fun j => ![HN j, HF j, 1, 1, 1, 1] with hHk
  have hgen : ∀ ω j', j' < τ ω → ∀ (sr : ℝ) (V : Submodule ℂ (Site l → ℂ)),
      SphereTests (r.dat ω j') (kappaReg Cκ sr (r.t j')) φ m₀ HN HF HA V →
      ∀ η ∈ V, ∀ ξ ∈ V, η ≠ 0 → ξ ≠ 0 → ∀ (j : ℕ) (rev : Bool) (k : Fin 6), j ≤ m₀ →
      (k = 1 ∨ 1 ≤ j) →
      ∃ a : ℝ, 1 / 5 ≤ a ∧ a ≤ Amax ∧
        (gen r.γ (fun p => ((srcVar (stateData' (r.H0 ω) r.E r.γ p) (kappaReg Cκ sr p.2) φ j rev
            η ξ k : ℝ) : ℂ)) ((r.st ω j').2, r.t j')).re ≤
          -a * srcVar (r.dat ω j') (kappaReg Cκ sr (r.t j')) φ j rev η ξ k + a * Hk j k / 8 ∧
        ∑ x, ‖noiseCoef r.γ (fun p => ((srcVar (stateData' (r.H0 ω) r.E r.γ p)
            (kappaReg Cκ sr p.2) φ j rev η ξ k : ℝ) : ℂ)) ((r.st ω j').2, r.t j') x‖ ^ 2 ≤
          CH * r.γ := by
    intro ω j' hj' sr V hST η hηV ξ hξV hη hξ j rev k hjm hk1
    have hRη := hRd ω j' hj' sr V hST η hηV hη
    have hRξ := hRd ω j' hj' sr V hST ξ hξV hξ
    simp only [Run.dat] at hST hRη hRξ ⊢
    obtain ⟨hsym, hdom, hg⟩ := hnodeF ω j' hj'
    obtain ⟨hcomp, -, -, -, -, hmb, -⟩ := hnode ω j' hj'
    have hκ := sourcesSteps_kappa_pos Cκ sr (r.t j')
    have hs0 := sourcesSteps_time_nonneg r.g (r.k₀ + j')
    have hward := fun (v : Site l → ℂ) rev => srcR_ward hsym hγ0 hdom
      (lipW (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')) φ) φ rev v
      (kappaReg Cκ sr (r.t j')) hκ.le
    have hNF : ∀ v ∈ V, v ≠ 0 → ∀ d' ≤ j, ∀ rev',
        normN (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')) (kappaReg Cκ sr (r.t j')) φ d'
          rev' v ≤ HN d' ∧
        normF (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')) (kappaReg Cκ sr (r.t j')) φ d'
          rev' v ≤ HF d' := by
      intro v hvV hv d' hd' rev'
      refine ⟨?_, (hST v hvV hv rev' d' (by omega)).2.1⟩
      rcases Nat.eq_zero_or_pos d' with h0 | h0
      · subst h0
        exact hHN0 ▸ (hward v rev').2.2
      · exact (hST v hvV hv rev' d' (by omega)).1 h0
    have hjR : (j : ℝ) ≤ m₀ := by exact_mod_cast hjm
    have hρξ := sourcesSteps_srcRho_mem _ _ ξ (hward ξ false).2.1 hκ.le
    have hρη := sourcesSteps_srcRho_mem _ _ η (hward η false).2.1 hκ.le
    fin_cases k
    · -- `N_j/B`
      have hj1 : 1 ≤ j := by
        rcases hk1 with h | h
        · exact absurd h (by decide)
        · exact h
      have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      obtain ⟨hg1, hb1⟩ : genAt (r.H0 ω) r.E r.γ (fun d => sqSum (zj d (lipW d φ) j rev ξ))
            (r.st ω j').2 (r.t j') ≤
          -(j / 2) * sqSum (zj (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
              (lipW (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')) φ) j rev ξ) +
            C1 j * (∑ d' ∈ Finset.range j,
              sqSum (zj (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
                (lipW (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')) φ) d' rev ξ)) +
            CN j * srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
              (kappaReg Cκ sr (r.t j')) ξ * Real.sqrt r.γ ∧
          bracketAt (r.H0 ω) r.E r.γ (fun d => sqSum (zj d (lipW d φ) j rev ξ))
            (r.st ω j').2 (r.t j') ≤
          CN j * srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
              (kappaReg Cκ sr (r.t j')) ξ ^ 2 * r.γ := by
        by_cases h30 : j ≤ 30
        · have := HNDlo j hj1 hjm l (r.H0 ω) r.E r.γ (r.t j') (kappaReg Cκ sr (r.t j'))
            (r.st ω j').2 φ rev ξ (Gs j') hsym hE hγ0 hγ1 hs0 hκ hξ hφ hdom hg
            (fun l' hl' => hIlo ω j' hj' l' (by omega)) hcomp hmb (hNF ξ hξV hξ)
          rw [← hC1lo_eq j hj1 h30, show CNlo j = CN j by simp [hCN, h30]] at this
          exact this
        · have := HNDhi j hj1 hjm l (r.H0 ω) r.E r.γ (r.t j') (kappaReg Cκ sr (r.t j'))
            (r.st ω j').2 φ rev ξ (Gs j') hsym hE hγ0 hγ1 hs0 hκ hξ hφ hdom hg
            (fun l' hl' => hIhi ω j' hj' l' (by omega)) hcomp hmb (hNF ξ hξV hξ)
          rw [← hC1hi_eq j hj1 h30, show CNhi j = CN j by simp [hCN, h30]] at this
          exact this
      obtain ⟨hgen, hnoise⟩ := HDN j hj1 hjm l (r.H0 ω) r.E r.γ (r.t j') Cκ sr (r.st ω j').2 φ rev
        ξ hsym hγ0 (hγγ0.trans ((hγ0le j hjm).1 hj1).1) hξ hdom hg1 hb1 hRξ.1 hRξ.2
        (fun d' hd' => (hNF ξ hξV hξ d' hd' rev).1)
      refine ⟨_, by linarith [hρξ.2], by linarith [hρξ.1], hgen,
        hnoise.trans (mul_le_mul_of_nonneg_right (hCHle j hjm).1 hγ0.le)⟩
    · -- `F_j/B²`
      have hJ : ∀ l' ≤ j, (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')).J (2 * l') ≤
          (if j ≤ 30 then K0 + K60 else K0 + Ck) := fun l' hl' => by
        split_ifs with h30
        · exact hJlo ω j' hj' l' (by omega)
        · exact hJhi ω j' hj' l' (by omega)
      obtain ⟨hg1, hb1⟩ : genAt (r.H0 ω) r.E r.γ
            (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) (r.st ω j').2 (r.t j') ≤
          -(1 + 2 * j) * wNorm 4 (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')).mass
              (zj (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
                (lipW (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')) φ) j rev ξ) ^ 4 +
            C2 j * wNorm 4 (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')).mass
              (zj (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
                (lipW (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')) φ) j rev ξ) ^ 2 *
              (∑ d' ∈ Finset.range (j + 1),
                sqSum (zj (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
                  (lipW (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')) φ) d' rev ξ)) +
            CF j * srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
              (kappaReg Cκ sr (r.t j')) ξ ^ 2 * Real.sqrt r.γ ∧
          bracketAt (r.H0 ω) r.E r.γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4)
            (r.st ω j').2 (r.t j') ≤
          CF j * srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
              (kappaReg Cκ sr (r.t j')) ξ ^ 4 * r.γ := by
        by_cases h30 : j ≤ 30
        · have := HFDlo j hjm l (r.H0 ω) r.E r.γ (r.t j') (kappaReg Cκ sr (r.t j'))
            (r.st ω j').2 φ rev ξ (Gs j') hsym hE hγ0 hγ1 hs0 hκ hξ hφ hdom hg
            (fun l' hl' => by simpa [h30] using hJ l' hl') hcomp hmb (hNF ξ hξV hξ)
          rw [show C2lo j = C2 j by simp [hC2, h30], show CFlo j = CF j by simp [hCF, h30]]
            at this
          exact this
        · have := HFDhi j hjm l (r.H0 ω) r.E r.γ (r.t j') (kappaReg Cκ sr (r.t j'))
            (r.st ω j').2 φ rev ξ (Gs j') hsym hE hγ0 hγ1 hs0 hκ hξ hφ hdom hg
            (fun l' hl' => by simpa [h30] using hJ l' hl') hcomp hmb (hNF ξ hξV hξ)
          rw [show C2hi j = C2 j by simp [hC2, h30], show CFhi j = CF j by simp [hCF, h30]]
            at this
          exact this
      obtain ⟨hgen, hnoise⟩ := HDF j hjm l (r.H0 ω) r.E r.γ (r.t j') Cκ sr (r.st ω j').2 φ rev
        ξ hsym hγ0 (hγγ0.trans (hγ0le j hjm).2) hξ hdom hg1 hb1 hRξ.1 hRξ.2
        (fun d' hd' => (hNF ξ hξV hξ d' hd' rev).1) (hNF ξ hξV hξ j le_rfl rev).2
      refine ⟨_, by linarith [hρξ.2], by linarith [hρξ.1], hgen,
        hnoise.trans (mul_le_mul_of_nonneg_right (hCHle j hjm).2.1 hγ0.le)⟩
    all_goals
      have hj1 : 1 ≤ j := by
        rcases hk1 with h | h
        · exact absurd h (by decide)
        · exact h
      obtain ⟨ha1, ha2⟩ := HAD j hjm l (r.H0 ω) r.E r.γ (r.t j') (kappaReg Cκ sr (r.t j'))
        (r.st ω j').2 φ rev η ξ (Gs j') hsym hE hγ0 hγ1 hs0 hκ hη hξ hφ hdom hg hcomp hmb
        (fun d' hd' rev' v hv => by
          rcases hv with hv | hv
          · subst hv
            exact hNF v hηV hη d' hd' rev'
          · rw [Set.mem_singleton_iff] at hv
            subst hv
            exact hNF v hξV hξ d' hd' rev')
      have hAB := (hST ξ hξV hξ rev j hjm).2.2 η hηV hη hj1
      obtain ⟨hre, him, hnoise⟩ := HDA j hj1 hjm l (r.H0 ω) r.E r.γ (r.t j') Cκ sr (r.st ω j').2
        φ rev η ξ hsym hγ0 (hγγ0.trans ((hγ0le j hjm).1 hj1).2) hη hξ hdom ha1 ha2
        (fun v hv => by
          rcases hv with hv | hv
          · subst hv
            exact hRη
          · rw [Set.mem_singleton_iff] at hv
            subst hv
            exact hRξ) hAB.1 hAB.2
      have hnr := Finset.sum_nonneg (s := Finset.univ) fun x (_ : x ∈ Finset.univ) =>
        sq_nonneg ‖noiseCoef r.γ (fun p => (((normA (stateData' (r.H0 ω) r.E r.γ p)
          (kappaReg Cκ sr p.2) φ j rev η ξ).re : ℝ) : ℂ)) ((r.st ω j').2, r.t j') x‖
      have hni := Finset.sum_nonneg (s := Finset.univ) fun x (_ : x ∈ Finset.univ) =>
        sq_nonneg ‖noiseCoef r.γ (fun p => (((normA (stateData' (r.H0 ω) r.E r.γ p)
          (kappaReg Cκ sr p.2) φ j rev η ξ).im : ℝ) : ℂ)) ((r.st ω j').2, r.t j') x‖
      have hCHA := mul_le_mul_of_nonneg_right (hCHle j hjm).2.2 hγ0.le
      have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      set aA : ℝ := (j : ℝ) / 2 - srcRho (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
          (kappaReg Cκ sr (r.t j')) η / 200 -
        srcRho (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j')) (kappaReg Cκ sr (r.t j')) ξ /
          200 with haA
    · -- `Re A_j/B_{η,ξ}`
      refine ⟨aA, by linarith [hρξ.2, hρη.2], by linarith [hρξ.1, hρη.1], ?_, ?_⟩
      · change (gen r.γ (fun p => (((normA (stateData' (r.H0 ω) r.E r.γ p) (kappaReg Cκ sr p.2) φ j
            rev η ξ).re : ℝ) : ℂ)) ((r.st ω j').2, r.t j')).re ≤
          -aA * (normA (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
            (kappaReg Cκ sr (r.t j')) φ j rev η ξ).re + aA * 1 / 8
        have := (abs_le.1 hre).2
        linarith
      · change ∑ x, ‖noiseCoef r.γ (fun p => (((normA (stateData' (r.H0 ω) r.E r.γ p)
            (kappaReg Cκ sr p.2) φ j rev η ξ).re : ℝ) : ℂ)) ((r.st ω j').2, r.t j') x‖ ^ 2 ≤
            CH * r.γ
        linarith
    · -- `−Re A_j/B_{η,ξ}`
      obtain ⟨hn1, hn2⟩ := sourcesSteps_gen_neg r.γ (fun p => (normA (stateData' (r.H0 ω) r.E r.γ p)
        (kappaReg Cκ sr p.2) φ j rev η ξ).re) ((r.st ω j').2, r.t j')
      refine ⟨aA, by linarith [hρξ.2, hρη.2], by linarith [hρξ.1, hρη.1], ?_, ?_⟩
      · change (gen r.γ (fun p => ((-(normA (stateData' (r.H0 ω) r.E r.γ p) (kappaReg Cκ sr p.2) φ j
            rev η ξ).re : ℝ) : ℂ)) ((r.st ω j').2, r.t j')).re ≤
          -aA * -(normA (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
            (kappaReg Cκ sr (r.t j')) φ j rev η ξ).re + aA * 1 / 8
        have e := congrArg Complex.re hn1
        rw [Complex.neg_re] at e
        rw [e]
        have := (abs_le.1 hre).1
        linarith
      · change ∑ x, ‖noiseCoef r.γ (fun p => ((-(normA (stateData' (r.H0 ω) r.E r.γ p)
            (kappaReg Cκ sr p.2) φ j rev η ξ).re : ℝ) : ℂ)) ((r.st ω j').2, r.t j') x‖ ^ 2 ≤
            CH * r.γ
        simp only [hn2, norm_neg]
        linarith
    · -- `Im A_j/B_{η,ξ}`
      refine ⟨aA, by linarith [hρξ.2, hρη.2], by linarith [hρξ.1, hρη.1], ?_, ?_⟩
      · change (gen r.γ (fun p => (((normA (stateData' (r.H0 ω) r.E r.γ p) (kappaReg Cκ sr p.2) φ j
            rev η ξ).im : ℝ) : ℂ)) ((r.st ω j').2, r.t j')).re ≤
          -aA * (normA (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
            (kappaReg Cκ sr (r.t j')) φ j rev η ξ).im + aA * 1 / 8
        have := (abs_le.1 him).2
        linarith
      · change ∑ x, ‖noiseCoef r.γ (fun p => (((normA (stateData' (r.H0 ω) r.E r.γ p)
            (kappaReg Cκ sr p.2) φ j rev η ξ).im : ℝ) : ℂ)) ((r.st ω j').2, r.t j') x‖ ^ 2 ≤
            CH * r.γ
        linarith
    · -- `−Im A_j/B_{η,ξ}`
      obtain ⟨hn1, hn2⟩ := sourcesSteps_gen_neg r.γ (fun p => (normA (stateData' (r.H0 ω) r.E r.γ p)
        (kappaReg Cκ sr p.2) φ j rev η ξ).im) ((r.st ω j').2, r.t j')
      refine ⟨aA, by linarith [hρξ.2, hρη.2], by linarith [hρξ.1, hρη.1], ?_, ?_⟩
      · change (gen r.γ (fun p => ((-(normA (stateData' (r.H0 ω) r.E r.γ p) (kappaReg Cκ sr p.2) φ j
            rev η ξ).im : ℝ) : ℂ)) ((r.st ω j').2, r.t j')).re ≤
          -aA * -(normA (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
            (kappaReg Cκ sr (r.t j')) φ j rev η ξ).im + aA * 1 / 8
        have e := congrArg Complex.re hn1
        rw [Complex.neg_re] at e
        rw [e]
        have := (abs_le.1 him).1
        linarith
      · change ∑ x, ‖noiseCoef r.γ (fun p => ((-(normA (stateData' (r.H0 ω) r.E r.γ p)
            (kappaReg Cκ sr p.2) φ j rev η ξ).im : ℝ) : ℂ)) ((r.st ω j').2, r.t j') x‖ ^ 2 ≤
            CH * r.γ
        simp only [hn2, norm_neg]
        linarith
  -- the frames, the regularizer of each space, and the measurable nets of §9.1.10
  set fr : ∀ v, GridSpace (Site l) n Ωs → Fin (dim v) → Site l → ℂ :=
    fun v ω e => frame v e ω with hfrdef
  have hfrm : ∀ v kb, kr v ≤ kb → Measurable[gridPast kb] (fr v) := fun v kb h => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast kb
    exact measurable_pi_iff.2 fun e => (hfr v e).mono (gridPast_mono h) le_rfl
  set srv : ι → ℝ := fun v => r.t (kr v - r.k₀) with hsrv
  have hsrv0 : ∀ v, 0 ≤ srv v := fun v => sourcesSteps_time_nonneg _ _
  choose! Mn pt hMn hptm hpt using fun v : ι =>
    srcNets_adapted (1 / 2000) (by norm_num) (by norm_num) l (dim v)
  -- the initial ratios at each restart before `τ` (§9.1.8)
  have hinit : ∀ v ω, kr v - r.k₀ < τ ω →
      SphereTests (r.dat ω (kr v - r.k₀)) (kappaReg Cκ (srv v) (srv v)) φ m₀
        (fun _ => Real.exp (-2)) (fun _ => Real.exp (-4)) (fun _ => Real.exp (-2)) ⊤ := by
    intro v ω hv
    obtain ⟨hsym, hdom, hg⟩ := hnodeF ω _ hv
    obtain ⟨hcomp, -, -, -, -, hmb, henv⟩ := hnode ω _ hv
    have hi0 : 0 ≤ i := ht0 ▸ sourcesSteps_time_nonneg _ _
    have hpγ : pVol l * r.γ ≤ 1 := by
      rw [le_div_iff₀ hγ0] at hvol
      exact hvol.trans hcvol1
    exact HINIT l (r.H0 ω) r.E r.γ (r.t (kr v - r.k₀)) i Cκ (r.st ω (kr v - r.k₀)).2 φ
      (Gs (kr v - r.k₀)) hsym hE hγ0 hγ1 hφ hdom hg hcomp hmb hi0
      (ht0 ▸ sourcesSteps_time_mono r.g (by omega)) hBwi hpγ henv le_rfl
  -- the source stops of each reset block (`flow_srcStop`)
  set σ : ι → ℕ → GridSpace (Site l) n Ωs → ℕ := fun v kb =>
    firstBad (srcStopBad r τ Cκ (srv v) φ m₀ HN HF HA (fun ω => spanOf (fr v ω)) (kb - r.k₀))
      (n - r.k₀) with hσdef
  have hσstop : ∀ v kb, kr v ≤ kb → r.IsStop (σ v kb) := fun v kb h =>
    flow_srcStop l r τ Cκ (srv v) φ m₀ HN HF HA (fr v) (kb - r.k₀) (n - r.k₀) hγ0 hbase hz hτ
      (hfrm v _ (by have := hkr v; omega)) (by have := hkr v; omega)
  have hσgood : ∀ v kb ω j', j' < σ v kb ω → j' < τ ω ∧ (kb - r.k₀ ≤ j' →
      SphereTests (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ m₀ HN HF HA (spanOf (fr v ω)) ∧
      BlockComp (r.dat ω (kb - r.k₀)) (r.dat ω j') (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
        (kappaReg Cκ (srv v) (r.t j')) (spanOf (fr v ω))) := by
    intro v kb ω j' hj'
    have h := (sourcesSteps_lt_firstBad _ _ ω j' hj').2
    refine ⟨not_le.1 fun h' => h (Or.inl h'), fun hj => ?_⟩
    by_contra hc
    exact h (Or.inr ⟨hj, hc⟩)
  have hσalive : ∀ v kb, r.AliveBefore (σ v kb) := fun v kb ω j' hj' =>
    halive ω j' (hσgood v kb ω j' hj').1
  -- the nets at a reset node `kb` and the pair of net directions
  set θ : ∀ v, ℕ → Fin (Mn v) → Fin (Mn v) → GridSpace (Site l) n Ωs →
      (Site l → ℂ) × (Site l → ℂ) := fun v kb i i' ω =>
    (pt v i (fr v ω, gPr (r.dat ω (kb - r.k₀)), kappaReg Cκ (srv v) (r.t (kb - r.k₀))),
      pt v i' (fr v ω, gPr (r.dat ω (kb - r.k₀)), kappaReg Cκ (srv v) (r.t (kb - r.k₀))))
    with hθdef
  have hθg : ∀ v kb (i i' : Fin (Mn v)), Measurable fun x :
      (Fin (dim v) → Site l → ℂ) × Matrix (Site l) (Site l) ℂ =>
      (pt v i (x.1, x.2, kappaReg Cκ (srv v) (r.t (kb - r.k₀))),
        pt v i' (x.1, x.2, kappaReg Cκ (srv v) (r.t (kb - r.k₀)))) := fun v kb i i' =>
    ((hptm v i).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).prodMk
      ((hptm v i').comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hnetV : ∀ v kb ω, kb - r.k₀ < τ ω → ∀ i : Fin (Mn v),
      pt v i (fr v ω, gPr (r.dat ω (kb - r.k₀)), kappaReg Cκ (srv v) (r.t (kb - r.k₀))) ∈
        spanOf (fr v ω) ∧
      (pt v i (fr v ω, gPr (r.dat ω (kb - r.k₀)), kappaReg Cκ (srv v) (r.t (kb - r.k₀))) ≠ 0 →
        srcB (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
          (pt v i (fr v ω, gPr (r.dat ω (kb - r.k₀)), kappaReg Cκ (srv v) (r.t (kb - r.k₀)))) =
          1) := by
    intro v kb ω hkb i
    obtain ⟨hsym, hdom, -⟩ := hnodeF ω _ hkb
    have hR : ∀ ξ, 0 ≤ srcR (r.dat ω (kb - r.k₀)) ξ := fun ξ =>
      (srcR_ward hsym hγ0 hdom φ φ false ξ 1 zero_le_one).2.1
    have h := hpt v (fr v ω) (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
      (sourcesSteps_kappa_pos _ _ _) hR
    exact ⟨h.1 i, h.2.1 i⟩
  -- the caps of the tested variables and of the pairings (`flow_derivCap`)
  have hcapS : ∀ (sr : ℝ) (j : ℕ) (rev : Bool) (k : Fin 6), j ≤ m₀ → ∀ η ξ : Site l → ℂ,
      r.DerivCap Ng AF fun H0 s Z =>
        srcVar (stateData' H0 r.E r.γ (Z, s)) (kappaReg Cκ sr s) φ j rev η ξ k := by
    intro sr j rev k hjm η ξ
    refine HN1 l n Ωs r Ng D _ hsz1 hgp hBM hTp' fun H0 s Z hB hs0 hsp hcap => ?_
    have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
    have hc := HCS l H0 r.E r.γ ((l : ℝ) ^ 2) s Z hB hE hγ0 hγ1 hl1 hγV le_rfl hs0 hsp hcap sr φ
      ξ η j rev hφ hjm
    fin_cases k
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact sourcesSteps_jointCap_neg hc.2.2.1
    · exact hc.2.2.2
    · exact sourcesSteps_jointCap_neg hc.2.2.2
  have hcapP : ∀ (im : Bool) (η ξ : Site l → ℂ), ∑ a, ‖η a‖ ^ 2 ≤ (l : ℝ) ^ 2 →
      ∑ a, ‖ξ a‖ ^ 2 ≤ (l : ℝ) ^ 2 →
      r.DerivCap Ng AF fun H0 s Z => pairVar (stateData' H0 r.E r.γ (Z, s)) im η ξ := by
    intro im η ξ hη hξ
    refine HN2 l n Ωs r Ng D _ hsz2 hgp hBM hTp' fun H0 s Z hB hs0 hsp hcap => ?_
    have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
    exact HCP l H0 r.E r.γ ((l : ℝ) ^ 2) s Z hB hE hγ0 hγ1 hl1 hγV le_rfl hs0 hsp hcap im η ξ hη hξ
  -- the block tests of the normalized variables, per space, reset, pair of net
  -- directions, order, orientation and variable
  have hblock : ∀ v kb (i i' : Fin (Mn v)) (j : ℕ) (rev : Bool) (k : Fin 6), kr v ≤ kb →
      j ≤ m₀ → (k = 1 ∨ 1 ≤ j) →
      gridMeasure P (A ∩ {ω | (θ v kb i i' ω).1 ≠ 0 ∧ (θ v kb i i' ω).2 ≠ 0 ∧
          srcVar (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (gridTime r.g kb)) φ j rev
            (θ v kb i i' ω).1 (θ v kb i i' ω).2 k ≤ Hk j k / 2 ∧
          ∃ j' ≤ σ v kb ω, kb ≤ r.k₀ + j' ∧ r.t j' ≤ gridTime r.g kb + 1 ∧ (r.st ω j').1 = true ∧
            Hk j k / 8 + 3 * Hk j k / 8 * Real.exp (-(r.t j' - gridTime r.g kb) / 5) +
                3 * (1 / 200) * Hk j k <
              srcVar (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb i i' ω).1
                (θ v kb i i' ω).2 k}) ≤
        ENNReal.ofReal (2 * Real.exp (-((1 / 200) ^ 2 / (4 * CH)) / r.γ)) * gridMeasure P A := by
    intro v kb i i' j rev k hkb hjm hk1
    have hk0 : r.k₀ ≤ kb := (hkr v).1.trans hkb
    have hH1 : 1 ≤ Hk j k := by
      fin_cases k
      · exact hHN1 j
      · exact hHF1 j
      all_goals exact le_rfl
    refine HN3 l n Ωs P r Ng (Hk j k) Cκ (srv v) φ j rev k (σ v kb) kb A (fr v) _ (θ v kb i i')
      hsz3 hTp' hbase hz (hσstop v kb hkb) (hσalive v kb) hk0 (gridPast_mono hk0 _ hA)
      (hfrm v kb hkb) (hθg v kb i i') (fun ω => rfl) hH1
      (fun η ξ => hcapS (srv v) j rev k hjm η ξ) ?_
    intro ω j' hj' hkbj' _ hθ1 hθ2
    obtain ⟨hτj, hgood⟩ := hσgood v kb ω j' hj'
    have hkbτ : kb - r.k₀ < τ ω := by omega
    exact hgen ω j' hτj (srv v) _ (hgood (by omega)).1 _ (hnetV v kb ω hkbτ i).1 _
      (hnetV v kb ω hkbτ i').1 hθ1 hθ2 j rev k hjm hk1
  -- the oscillation test of `R` on the net: drift `≤ 2C_R√γ`, bracket rate `≤ 4C_Rγ`
  have hRtest : ∀ v kb (i : Fin (Mn v)), kr v ≤ kb →
      gridMeasure P (A ∩ {ω | (θ v kb i i ω).1 ≠ 0 ∧ (θ v kb i i ω).2 ≠ 0 ∧
          ∃ j' ≤ σ v kb ω, kb ≤ r.k₀ + j' ∧ r.t j' ≤ gridTime r.g kb + 1 ∧
            (r.st ω j').1 = true ∧
            2 * CR * Real.sqrt r.γ * (r.t j' - gridTime r.g kb) + 1 / 250 + 1 / Ng <
              |pairVar (r.dat ω j') true (θ v kb i i ω).1 (θ v kb i i ω).2 -
                pairVar (r.dat ω (kb - r.k₀)) true (θ v kb i i ω).1 (θ v kb i i ω).2|}) ≤
        ENNReal.ofReal (2 * Real.exp (-((1 / 250) ^ 2) / (4 * (4 * CR * r.γ * (1 + 1) + 1 / Ng)))) *
          gridMeasure P A := by
    intro v kb i hkb
    have hk0 : r.k₀ ≤ kb := (hkr v).1.trans hkb
    refine HN4 l n Ωs P r Ng (2 * CR) (4 * CR) (1 / 250) 1 true (σ v kb) kb A (fr v) _
      (θ v kb i i) hsz4 hTp' hbase hz (hσstop v kb hkb) (hσalive v kb) hk0
      (gridPast_mono hk0 _ hA)
      (hfrm v kb hkb) (hθg v kb i i) (fun ω => rfl) (by positivity) (by norm_num) one_pos ?_
      (fun η ξ hη hξ => hcapP true η ξ hη hξ) ?_
    · intro ω hσ hθ1 _
      have hkbτ : kb - r.k₀ < τ ω := by
        have h0 : kb - r.k₀ < σ v kb ω := by omega
        exact (hσgood v kb ω _ h0).1
      obtain ⟨hsym, hdom, -⟩ := hnodeF ω _ hkbτ
      have hn := sourcesSteps_unit_norm _ _ ((l : ℝ) ^ 2) _
        (srcR_ward hsym hγ0 hdom φ φ false (θ v kb i i ω).1 1 zero_le_one).2.1
        (sourcesSteps_kappa_pos _ _ _)
        (sourcesSteps_kappa_ge l Cκ (srv v) _ hCκ1 (hsrv0 v)
          ((sourcesSteps_time_le _ _).trans hTp'))
        ((hnetV v kb ω hkbτ i).2 hθ1)
      exact ⟨hn, hn⟩
    · intro ω j' hj' hkbj' _ hθ1 _
      obtain ⟨hτj, hgood⟩ := hσgood v kb ω j' hj'
      have hkbτ : kb - r.k₀ < τ ω := by omega
      obtain ⟨hST, hBC⟩ := hgood (by omega)
      have hxV := (hnetV v kb ω hkbτ i).1
      have hR := hRd ω j' hτj (srv v) _ hST _ hxV hθ1
      obtain ⟨hsym, hdom, -⟩ := hnodeF ω j' hτj
      have hB0 : 0 ≤ srcB (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) (θ v kb i i ω).1 :=
        add_nonneg (srcR_ward hsym hγ0 hdom φ φ false (θ v kb i i ω).1 1 zero_le_one).2.1
          (mul_nonneg (sourcesSteps_kappa_pos _ _ _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hB2 : srcB (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) (θ v kb i i ω).1 ≤ 2 := by
        have := (hBC _ hxV).2
        rwa [(hnetV v kb ω hkbτ i).2 hθ1, mul_one] at this
      have hsq := Real.sqrt_nonneg r.γ
      refine ⟨hR.1.trans ?_, hR.2.trans ?_⟩
      · calc CR * srcB (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) (θ v kb i i ω).1 *
              Real.sqrt r.γ ≤ CR * 2 * Real.sqrt r.γ := by gcongr
          _ = 2 * CR * Real.sqrt r.γ := by ring
      · calc CR * srcB (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) (θ v kb i i ω).1 ^ 2 * r.γ
            ≤ CR * 2 ^ 2 * r.γ := by gcongr
          _ = 4 * CR * r.γ := by ring
  -- the metric comparison and the extension to the full sphere (`srcNets_blockComp`,
  -- `srcNets_extend`), from the outcome of the tests on the net
  have hcover : ∀ v kb ω, kb - r.k₀ < τ ω → ∀ x ∈ spanOf (fr v ω),
      srcB (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀))) x = 1 →
      ∃ i, srcB (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀))) (θ v kb i i ω).1 =
          1 ∧
        srcB (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
          (x - (θ v kb i i ω).1) ≤ (1 / 1000) ^ 2 := by
    intro v kb ω hkbτ x hx hB
    obtain ⟨hsym, hdom, -⟩ := hnodeF ω _ hkbτ
    have h := hpt v (fr v ω) (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
      (sourcesSteps_kappa_pos _ _ _)
      fun ξ => (srcR_ward hsym hγ0 hdom φ φ false ξ 1 zero_le_one).2.1
    obtain ⟨i, hi0, hi⟩ := h.2.2 x hx hB
    exact ⟨i, h.2.1 i hi0, by norm_num at hi ⊢; exact hi⟩
  have hmetric : ∀ v kb ω, kb - r.k₀ < τ ω → ∀ j', kb - r.k₀ ≤ j' →
      r.t j' - r.t (kb - r.k₀) ≤ 1 →
      (∀ i : Fin (Mn v), srcB (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
          (θ v kb i i ω).1 = 1 →
        |srcR (r.dat ω j') (θ v kb i i ω).1 - srcR (r.dat ω (kb - r.k₀)) (θ v kb i i ω).1| ≤
          1 / 100) →
      BlockComp (r.dat ω (kb - r.k₀)) (r.dat ω j') (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
        (kappaReg Cκ (srv v) (r.t (kb - r.k₀)) * Real.exp (-(r.t j' - r.t (kb - r.k₀)) / 100))
        (spanOf (fr v ω)) := by
    intro v kb ω hkbτ j' hj' ht1 hnet
    obtain ⟨hsym, hdom, -⟩ := hnodeF ω _ hkbτ
    exact srcNets_blockComp _ _ _ _ (1 / 1000) _ (fun i => (θ v kb i i ω).1)
      (fun ξ => (srcR_ward hsym hγ0 hdom φ φ false ξ 1 zero_le_one).2.1)
      (sourcesSteps_kappa_pos _ _ _)
      (sub_nonneg.2 (sourcesSteps_time_mono r.g (by omega))) ht1 (by norm_num) (by norm_num)
      (fun i => (hnetV v kb ω hkbτ i).1) (hcover v kb ω hkbτ) hnet
  have hext : ∀ v kb ω, kb - r.k₀ < τ ω → ∀ j',
      ((r.st ω j').2, r.t j') ∈ rootDomain' (r.H0 ω) r.E r.γ → ∀ (hN hF hA CN CF CA : ℕ → ℝ),
      BlockComp (r.dat ω (kb - r.k₀)) (r.dat ω j') (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
        (kappaReg Cκ (srv v) (r.t j')) (spanOf (fr v ω)) →
      SphereTests (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ m₀ CN CF CA (spanOf (fr v ω)) →
      (∀ i : Fin (Mn v), srcB (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
          (θ v kb i i ω).1 = 1 → ∀ (rev : Bool), ∀ j ≤ m₀,
        (1 ≤ j → normN (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb i i ω).1 ≤
          hN j) ∧
        normF (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb i i ω).1 ≤ hF j ∧
        ∀ i' : Fin (Mn v), srcB (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
            (θ v kb i' i' ω).1 = 1 → 1 ≤ j →
          |(normA (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb i' i' ω).1
            (θ v kb i i ω).1).re| ≤ hA j ∧
          |(normA (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb i' i' ω).1
            (θ v kb i i ω).1).im| ≤ hA j) →
      SphereTests (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ m₀
        (fun j => hN j + 8 * (1 / 1000) * CN j) (fun j => hF j + 16 * (1 / 1000) * CF j)
        (fun j => hA j + 8 * Real.sqrt 2 * (1 / 1000) * CA j) (spanOf (fr v ω)) := by
    intro v kb ω hkbτ j' hj' hN hF hA CN CF CA hBC hST hnet
    obtain ⟨hsym, hdom, -⟩ := hnodeF ω _ hkbτ
    exact srcNets_extend _ _ _ _ φ m₀ _ (fun i => (θ v kb i i ω).1) (1 / 1000) CN CF CA hN hF hA
      (fun ξ => (srcR_ward hsym hγ0 hdom φ φ false ξ 1 zero_le_one).2.1)
      (sourcesSteps_kappa_pos _ _ _) (sourcesSteps_mass_pos (hbase.2 ω) hγ0 hj') (by norm_num) hBC
      (fun i => (hnetV v kb ω hkbτ i).1)
      (hcover v kb ω hkbτ) hST hnet
  -- the facts of the run used below
  have hNgγ : 1 / Ng ≤ r.γ := by
    have h1 : 1 / r.γ ≤ Ng := hγV.trans hlV
    rw [div_le_iff₀ hγ0] at h1
    rw [div_le_iff₀ (by nlinarith)]
    linarith
  have hNg0 : 0 < Ng := by
    have h1 : 1 / r.γ ≤ Ng := hγV.trans hlV
    have h2 : 0 < 1 / r.γ := by positivity
    linarith
  have hγR : r.γ ≤ (1000 * CR)⁻¹ ^ 2 := hγc.trans hcvolR
  have hγk : r.γ ≤ 1 / 1000 := hγc.trans hcvolk
  have htk0 : ∀ kb, r.k₀ ≤ kb → r.t (kb - r.k₀) = gridTime r.g kb := fun kb h => by
    simp only [Run.t]
    congr 1
    omega
  have hsrvt : ∀ v, srv v = gridTime r.g (kr v) := fun v => htk0 _ (hkr v).1
  have hHnn : ∀ j, 0 ≤ HN j ∧ 0 ≤ HF j ∧ 0 ≤ HA j := fun j =>
    ⟨by linarith [hHN1 j], by linarith [hHF1 j], by simp [hHA]⟩
  -- the start node of each block: the node `kbf v m` at time `s_r + m`
  have hkbex : ∀ v (m : ℕ), ∃ kb, kr v ≤ kb ∧ kb ≤ n ∧
      (srv v + m ≤ T → gridTime r.g kb = srv v + m) := by
    intro v m
    by_cases hm : srv v + m ≤ T
    · obtain ⟨k, hk⟩ := hgrid v m (by rw [← hsrvt v]; exact hm)
      have e := sourcesSteps_time_min r.g k
      refine ⟨min k n, sourcesSteps_le_of_time r.g (hkr v).2 ?_, min_le_right _ _,
        fun _ => by rw [e, hk, hsrvt v]⟩
      rw [e, hk]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    · exact ⟨kr v, le_rfl, (hkr v).2, fun h => absurd h hm⟩
  choose kbf hkbf1 hkbf2 hkbf3 using hkbex
  have hkbf0 : ∀ v, kbf v 0 = kr v := fun v => by
    have h := hkbf3 v 0 (by
      have := (sourcesSteps_time_le r.g (kr v)).trans hTn
      rw [hsrvt v]
      simpa using this)
    refine le_antisymm (sourcesSteps_le_of_time r.g (hkbf2 v 0) ?_) (hkbf1 v 0)
    rw [h, hsrvt v]
    simp
  -- the number of blocks
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊pVol l⌋₊ := ⟨_, rfl⟩
  -- the first violation of each block
  have hσlow : ∀ v kb ω, kb ≤ n → kb - r.k₀ < τ ω → kb - r.k₀ ≤ σ v kb ω := by
    intro v kb ω hkbn hkbτ
    refine sourcesSteps_le_firstBad _ _ ω _ (by omega) fun j hj hb => ?_
    rcases hb with hb | ⟨hb, -⟩
    · omega
    · omega
  have hσbad : ∀ v kb ω, σ v kb ω < τ ω →
      ¬ (SphereTests (r.dat ω (σ v kb ω)) (kappaReg Cκ (srv v) (r.t (σ v kb ω))) φ m₀ HN HF HA
          (spanOf (fr v ω)) ∧
        BlockComp (r.dat ω (kb - r.k₀)) (r.dat ω (σ v kb ω)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
          (kappaReg Cκ (srv v) (r.t (σ v kb ω))) (spanOf (fr v ω))) := by
    intro v kb ω hlt
    rcases (firstBad_le_iff (srcStopBad r τ Cκ (srv v) φ m₀ HN HF HA (fun ω => spanOf (fr v ω))
      (kb - r.k₀)) (n - r.k₀) ω (σ v kb ω)).1 le_rfl with h | ⟨j, hj, -, hb⟩
    · have := hτ.2 ω
      omega
    · rcases Nat.lt_or_ge j (σ v kb ω) with h' | h'
      · exact absurd hb (sourcesSteps_lt_firstBad _ _ ω j h').2
      · obtain rfl : j = σ v kb ω := le_antisymm hj h'
        rcases hb with hb | ⟨-, hb⟩
        · omega
        · exact hb
  -- the outcomes of the tests of a block, and its start condition
  obtain ⟨TB, hTB⟩ : ∃ TB : ι → ℕ → GridSpace (Site l) n Ωs → Prop, ∀ v kb ω, TB v kb ω ↔
      ∀ (p1 p2 : Fin (Mn v)) (j : ℕ) (rev : Bool) (k : Fin 6), j ≤ m₀ → (k = 1 ∨ 1 ≤ j) →
        (θ v kb p1 p2 ω).1 ≠ 0 → (θ v kb p1 p2 ω).2 ≠ 0 →
        srcVar (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (gridTime r.g kb)) φ j rev
          (θ v kb p1 p2 ω).1 (θ v kb p1 p2 ω).2 k ≤ Hk j k / 2 →
        ∀ j' ≤ σ v kb ω, kb ≤ r.k₀ + j' → r.t j' ≤ gridTime r.g kb + 1 → (r.st ω j').1 = true →
          srcVar (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb p1 p2 ω).1
            (θ v kb p1 p2 ω).2 k ≤
          Hk j k / 8 + 3 * Hk j k / 8 * Real.exp (-(r.t j' - gridTime r.g kb) / 5) +
            3 * (1 / 200) * Hk j k := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨TO, hTO⟩ : ∃ TO : ι → ℕ → GridSpace (Site l) n Ωs → Prop, ∀ v kb ω, TO v kb ω ↔
      ∀ p1 : Fin (Mn v), (θ v kb p1 p1 ω).1 ≠ 0 →
        ∀ j' ≤ σ v kb ω, kb ≤ r.k₀ + j' → r.t j' ≤ gridTime r.g kb + 1 → (r.st ω j').1 = true →
          |pairVar (r.dat ω j') true (θ v kb p1 p1 ω).1 (θ v kb p1 p1 ω).2 -
              pairVar (r.dat ω (kb - r.k₀)) true (θ v kb p1 p1 ω).1 (θ v kb p1 p1 ω).2| ≤
            2 * CR * Real.sqrt r.γ * (r.t j' - gridTime r.g kb) + 1 / 250 + 1 / Ng :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨St, hSt⟩ : ∃ St : ι → ℕ → GridSpace (Site l) n Ωs → Prop, ∀ v kb ω, St v kb ω ↔
      SphereTests (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀))) φ m₀
        (fun j => HN j / 2) (fun j => HF j / 2) (fun j => HA j / 2) (spanOf (fr v ω)) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  -- one node of a block: the metric comparison from the oscillation test of `R`, the net bounds
  -- from the block tests, their extension to the sphere, and the iteration of the extension
  have hNode : ∀ v kb ω, kr v ≤ kb → kb - r.k₀ < τ ω → TB v kb ω → TO v kb ω → St v kb ω →
      ∀ j', kb - r.k₀ ≤ j' → j' ≤ σ v kb ω → (r.st ω j').1 = true →
      ((r.st ω j').2, r.t j') ∈ rootDomain' (r.H0 ω) r.E r.γ → r.t j' ≤ gridTime r.g kb + 1 →
      BlockComp (r.dat ω (kb - r.k₀)) (r.dat ω j') (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
        (kappaReg Cκ (srv v) (r.t j')) (spanOf (fr v ω)) ∧
      SphereTests (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ m₀ (fun j => 3 / 5 * HN j)
        (fun j => 3 / 5 * HF j) (fun j => 3 / 5 * HA j) (spanOf (fr v ω)) ∧
      (gridTime r.g kb + 1 ≤ r.t j' →
        SphereTests (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ m₀ (fun j => 49 / 100 * HN j)
          (fun j => 49 / 100 * HF j) (fun j => 49 / 100 * HA j) (spanOf (fr v ω))) := by
    intro v kb ω hkb hkbτ hTBω hTOω hStω j' hj'1 hj'σ halj hdomj htj
    rw [hTB] at hTBω
    rw [hTO] at hTOω
    rw [hSt] at hStω
    have hk0 : r.k₀ ≤ kb := (hkr v).1.trans hkb
    have htkb := htk0 kb hk0
    have hkbj : kb ≤ r.k₀ + j' := by omega
    have hx0 : 0 ≤ r.t j' - gridTime r.g kb := by
      rw [← htkb]
      exact sub_nonneg.2 (sourcesSteps_time_mono r.g (by omega))
    have hx1 : r.t j' - gridTime r.g kb ≤ 1 := by linarith
    obtain ⟨hsym, hdom, -⟩ := hnodeF ω _ hkbτ
    have hRkb : ∀ ξ, 0 ≤ srcR (r.dat ω (kb - r.k₀)) ξ := fun ξ =>
      (srcR_ward hsym hγ0 hdom φ φ false ξ 1 zero_le_one).2.1
    have hκkb := sourcesSteps_kappa_pos Cκ (srv v) (r.t (kb - r.k₀))
    have hB1 : ∀ p1 : Fin (Mn v), srcB (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v)
        (r.t (kb - r.k₀))) (θ v kb p1 p1 ω).1 = 1 → (θ v kb p1 p1 ω).1 ≠ 0 := fun p1 h h0 => by
      rw [h0] at h
      simp [srcB, srcR] at h
    -- the metric comparison
    have hosc : ∀ p1 : Fin (Mn v), srcB (r.dat ω (kb - r.k₀))
        (kappaReg Cκ (srv v) (r.t (kb - r.k₀))) (θ v kb p1 p1 ω).1 = 1 →
        |srcR (r.dat ω j') (θ v kb p1 p1 ω).1 - srcR (r.dat ω (kb - r.k₀)) (θ v kb p1 p1 ω).1| ≤
          1 / 100 := fun p1 hp1 =>
      (hTOω p1 (hB1 p1 hp1) j' hj'σ hkbj htj halj).trans
        (sourcesSteps_osc CR r.γ Ng _ hCR hγ0 hγR hx1 hNgγ hγk)
    have hBC := hmetric v kb ω hkbτ j' hj'1 (by rw [htkb]; exact hx1) hosc
    rw [sourcesSteps_kappa] at hBC
    -- the net bounds
    rw [htkb] at hStω
    have hstart : ∀ (p1 p2 : Fin (Mn v)) (j : ℕ) (rev : Bool) (k : Fin 6), j ≤ m₀ →
        (k = 1 ∨ 1 ≤ j) → (θ v kb p1 p2 ω).1 ≠ 0 → (θ v kb p1 p2 ω).2 ≠ 0 →
        srcVar (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (gridTime r.g kb)) φ j rev
          (θ v kb p1 p2 ω).1 (θ v kb p1 p2 ω).2 k ≤ Hk j k / 2 := by
      intro p1 p2 j rev k hj hk h1 h2
      have hm1 := (hnetV v kb ω hkbτ p1).1
      have hm2 := (hnetV v kb ω hkbτ p2).1
      obtain ⟨a1, a2, a3⟩ := hStω _ hm2 h2 rev j hj
      fin_cases k
      · exact a1 (hk.resolve_left (by decide))
      · exact a2
      · exact (le_abs_self _).trans (a3 _ hm1 h1 (hk.resolve_left (by decide))).1
      · exact (neg_le_abs _).trans (a3 _ hm1 h1 (hk.resolve_left (by decide))).1
      · exact (le_abs_self _).trans (a3 _ hm1 h1 (hk.resolve_left (by decide))).2
      · exact (neg_le_abs _).trans (a3 _ hm1 h1 (hk.resolve_left (by decide))).2
    set cc : ℝ := 1 / 8 + 3 / 8 * Real.exp (-(r.t j' - gridTime r.g kb) / 5) + 3 / 200 with hcc
    obtain ⟨hcc0, hcc1, hcc2⟩ := sourcesSteps_cc _ hx0
    have htest : ∀ (p1 p2 : Fin (Mn v)) (j : ℕ) (rev : Bool) (k : Fin 6), j ≤ m₀ →
        (k = 1 ∨ 1 ≤ j) → (θ v kb p1 p2 ω).1 ≠ 0 → (θ v kb p1 p2 ω).2 ≠ 0 →
        srcVar (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb p1 p2 ω).1
          (θ v kb p1 p2 ω).2 k ≤ cc * Hk j k := by
      intro p1 p2 j rev k hj hk h1 h2
      have h := hTBω p1 p2 j rev k hj hk h1 h2 (hstart p1 p2 j rev k hj hk h1 h2) j' hj'σ hkbj htj
        halj
      have e : Hk j k / 8 + 3 * Hk j k / 8 * Real.exp (-(r.t j' - gridTime r.g kb) / 5) +
          3 * (1 / 200) * Hk j k = cc * Hk j k := by
        rw [hcc]
        ring
      rw [e] at h
      exact h
    have hnet : ∀ p1 : Fin (Mn v), srcB (r.dat ω (kb - r.k₀))
        (kappaReg Cκ (srv v) (r.t (kb - r.k₀))) (θ v kb p1 p1 ω).1 = 1 → ∀ (rev : Bool),
        ∀ j ≤ m₀,
        (1 ≤ j → normN (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb p1 p1 ω).1 ≤
          (fun j => cc * HN j) j) ∧
        normF (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb p1 p1 ω).1 ≤
          (fun j => cc * HF j) j ∧
        ∀ p2 : Fin (Mn v), srcB (r.dat ω (kb - r.k₀)) (kappaReg Cκ (srv v) (r.t (kb - r.k₀)))
            (θ v kb p2 p2 ω).1 = 1 → 1 ≤ j →
          |(normA (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb p2 p2 ω).1
            (θ v kb p1 p1 ω).1).re| ≤ (fun j => cc * HA j) j ∧
          |(normA (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb p2 p2 ω).1
            (θ v kb p1 p1 ω).1).im| ≤ (fun j => cc * HA j) j := by
      intro p1 hp1 rev j hj
      have h0 := hB1 p1 hp1
      refine ⟨fun hj1 => htest p1 p1 j rev 0 hj (Or.inr hj1) h0 h0,
        htest p1 p1 j rev 1 hj (Or.inl rfl) h0 h0, fun p2 hp2 hj1 => ?_⟩
      have h0' := hB1 p2 hp2
      have e2 : (normA (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb p2 p2 ω).1
          (θ v kb p1 p1 ω).1).re ≤ cc * HA j := htest p2 p1 j rev 2 hj (Or.inr hj1) h0' h0
      have e3 : -(normA (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb p2 p2 ω).1
          (θ v kb p1 p1 ω).1).re ≤ cc * HA j := htest p2 p1 j rev 3 hj (Or.inr hj1) h0' h0
      have e4 : (normA (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb p2 p2 ω).1
          (θ v kb p1 p1 ω).1).im ≤ cc * HA j := htest p2 p1 j rev 4 hj (Or.inr hj1) h0' h0
      have e5 : -(normA (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ j rev (θ v kb p2 p2 ω).1
          (θ v kb p1 p1 ω).1).im ≤ cc * HA j := htest p2 p1 j rev 5 hj (Or.inr hj1) h0' h0
      exact ⟨abs_le.2 ⟨by linarith, e2⟩, abs_le.2 ⟨by linarith, e4⟩⟩
    -- the a priori bound and the iteration of the extension
    obtain ⟨Kc, hKc⟩ := sourcesSteps_cap (r.dat ω (kb - r.k₀)) (r.dat ω j') _ _ φ m₀
      (spanOf (fr v ω)) hRkb hκkb hBC fun a => (sourcesSteps_mass_pos (hbase.2 ω) hγ0 hdomj a).le
    have hboot : ∀ b : ℝ, 0 ≤ b → cc + b / 50 ≤ b →
        SphereTests (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ m₀ (fun j => b * HN j)
          (fun j => b * HF j) (fun j => b * HA j) (spanOf (fr v ω)) := fun b hb hab =>
      sourcesSteps_boot HN HF HA (fun j => cc * HN j) (fun j => cc * HF j) (fun j => cc * HA j)
        cc b Kc hb hab hHnn (fun j => ⟨le_rfl, le_rfl, le_rfl⟩) hKc fun CN CF CA hST =>
          hext v kb ω hkbτ j' hdomj (fun j => cc * HN j) (fun j => cc * HF j)
            (fun j => cc * HA j) CN CF CA hBC hST hnet
    refine ⟨hBC, hboot (3 / 5) (by norm_num) (by linarith), fun hge => hboot (49 / 100)
      (by norm_num) (by linarith [hcc2 (by linarith)])⟩
  -- a block lasts until its end or `τ`
  have hLong : ∀ v kb ω, kr v ≤ kb → kb ≤ n → kb - r.k₀ < τ ω → TB v kb ω → TO v kb ω →
      St v kb ω → ∀ j', kb - r.k₀ ≤ j' → j' < τ ω → r.t j' ≤ gridTime r.g kb + 1 →
      j' < σ v kb ω := by
    intro v kb ω hkb hkbn hkbτ hTBω hTOω hStω j' hj'1 hj'τ htj
    by_contra hc
    have hσj : σ v kb ω ≤ j' := not_lt.1 hc
    have hστ : σ v kb ω < τ ω := lt_of_le_of_lt hσj hj'τ
    have hσ1 := hσlow v kb ω hkbn hkbτ
    have htσ : r.t (σ v kb ω) ≤ gridTime r.g kb + 1 :=
      (sourcesSteps_time_mono r.g (by omega)).trans htj
    obtain ⟨-, hdomσ, -⟩ := hnodeF ω _ hστ
    obtain ⟨hBC, hST, -⟩ := hNode v kb ω hkb hkbτ hTBω hTOω hStω _ hσ1 le_rfl
      (halive ω _ hστ).1 hdomσ htσ
    refine hσbad v kb ω hστ ⟨sourcesSteps_sphere_mono hST (fun j _ => ?_) le_rfl, hBC⟩
    obtain ⟨a1, a2, a3⟩ := hHnn j
    exact ⟨by linarith, by linarith, by linarith⟩
  -- the start condition of every block before `τ`, by induction over the blocks
  have hStart : ∀ v ω, (∀ m : Fin (K + 1), TB v (kbf v m) ω ∧ TO v (kbf v m) ω) →
      kr v - r.k₀ < τ ω → ∀ m : ℕ, m ≤ K → srv v + m ≤ T → kbf v m - r.k₀ < τ ω →
      St v (kbf v m) ω := by
    intro v ω hpass hrτ m
    induction m with
    | zero =>
      intro _ _ _
      rw [hSt, hkbf0 v]
      obtain ⟨he2, he4⟩ := sourcesSteps_exp_small
      refine sourcesSteps_sphere_mono (hinit v ω hrτ) (fun j _ => ?_) le_top
      obtain ⟨a1, a2⟩ : 1 ≤ HN j ∧ 1 ≤ HF j := ⟨hHN1 j, hHF1 j⟩
      refine ⟨by linarith, by linarith, ?_⟩
      change Real.exp (-2) ≤ 1 / 2
      exact he2
    | succ m ih =>
      intro hmK hT1 hτ1
      have hT0 : srv v + m ≤ T := by
        push_cast at hT1
        linarith
      have hgt0 := hkbf3 v m hT0
      have hgt1 := hkbf3 v (m + 1) hT1
      have hle : kbf v m ≤ kbf v (m + 1) := sourcesSteps_le_of_time r.g (hkbf2 v m) (by
        rw [hgt0, hgt1]
        push_cast
        linarith)
      have hk0m : r.k₀ ≤ kbf v m := (hkr v).1.trans (hkbf1 v m)
      have hk0m1 : r.k₀ ≤ kbf v (m + 1) := (hkr v).1.trans (hkbf1 v (m + 1))
      have hτ0 : kbf v m - r.k₀ < τ ω := by omega
      have hS := ih (by omega) hT0 hτ0
      obtain ⟨hTBω, hTOω⟩ := hpass ⟨m, by omega⟩
      have htk : r.t (kbf v (m + 1) - r.k₀) = gridTime r.g (kbf v m) + 1 := by
        rw [htk0 _ hk0m1, hgt0, hgt1]
        push_cast
        ring
      have hlt := hLong v (kbf v m) ω (hkbf1 v m) (hkbf2 v m) hτ0 hTBω hTOω hS
        (kbf v (m + 1) - r.k₀) (by omega) hτ1 htk.le
      obtain ⟨-, hdom1, -⟩ := hnodeF ω _ hτ1
      have h49 := (hNode v (kbf v m) ω (hkbf1 v m) hτ0 hTBω hTOω hS _ (by omega) hlt.le
        (halive ω _ hτ1).1 hdom1 htk.le).2.2 htk.ge
      rw [hSt]
      refine sourcesSteps_sphere_mono h49 (fun j _ => ?_) le_rfl
      obtain ⟨a1, a2, a3⟩ := hHnn j
      exact ⟨by linarith, by linarith, by linarith⟩
  -- the failure events of the tests of each block
  obtain ⟨EB, hEB⟩ : ∃ EB : ∀ v, Fin (K + 1) →
      (Fin (Mn v) × Fin (Mn v)) × (Fin (m₀ + 1) × Bool × Fin 6) →
        Set (GridSpace (Site l) n Ωs), ∀ v m x, EB v m x =
      if (x.2.2.2 = 1 ∨ 1 ≤ (x.2.1 : ℕ)) then
        A ∩ {ω | (θ v (kbf v m) x.1.1 x.1.2 ω).1 ≠ 0 ∧ (θ v (kbf v m) x.1.1 x.1.2 ω).2 ≠ 0 ∧
          srcVar (r.dat ω (kbf v m - r.k₀)) (kappaReg Cκ (srv v) (gridTime r.g (kbf v m))) φ
            (x.2.1 : ℕ) x.2.2.1 (θ v (kbf v m) x.1.1 x.1.2 ω).1 (θ v (kbf v m) x.1.1 x.1.2 ω).2
            x.2.2.2 ≤ Hk (x.2.1 : ℕ) x.2.2.2 / 2 ∧
          ∃ j' ≤ σ v (kbf v m) ω, kbf v m ≤ r.k₀ + j' ∧ r.t j' ≤ gridTime r.g (kbf v m) + 1 ∧
            (r.st ω j').1 = true ∧
            Hk (x.2.1 : ℕ) x.2.2.2 / 8 + 3 * Hk (x.2.1 : ℕ) x.2.2.2 / 8 *
                Real.exp (-(r.t j' - gridTime r.g (kbf v m)) / 5) +
                3 * (1 / 200) * Hk (x.2.1 : ℕ) x.2.2.2 <
              srcVar (r.dat ω j') (kappaReg Cκ (srv v) (r.t j')) φ (x.2.1 : ℕ) x.2.2.1
                (θ v (kbf v m) x.1.1 x.1.2 ω).1 (θ v (kbf v m) x.1.1 x.1.2 ω).2 x.2.2.2}
      else ∅ := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨EO, hEO⟩ : ∃ EO : ∀ v, Fin (K + 1) → Fin (Mn v) → Set (GridSpace (Site l) n Ωs),
      ∀ v m p1, EO v m p1 =
      A ∩ {ω | (θ v (kbf v m) p1 p1 ω).1 ≠ 0 ∧ (θ v (kbf v m) p1 p1 ω).2 ≠ 0 ∧
          ∃ j' ≤ σ v (kbf v m) ω, kbf v m ≤ r.k₀ + j' ∧ r.t j' ≤ gridTime r.g (kbf v m) + 1 ∧
            (r.st ω j').1 = true ∧
            2 * CR * Real.sqrt r.γ * (r.t j' - gridTime r.g (kbf v m)) + 1 / 250 + 1 / Ng <
              |pairVar (r.dat ω j') true (θ v (kbf v m) p1 p1 ω).1 (θ v (kbf v m) p1 p1 ω).2 -
                pairVar (r.dat ω (kbf v m - r.k₀)) true (θ v (kbf v m) p1 p1 ω).1
                  (θ v (kbf v m) p1 p1 ω).2|} := ⟨_, fun _ _ _ => rfl⟩
  -- off the failure events, the bounds hold at every alive node `≤ τ` from the restart on
  have hgood : ∀ ω ∈ A, ω ∉ ⋃ v, ⋃ m, ((⋃ x, EB v m x) ∪ ⋃ p1, EO v m p1) →
      ∀ v j, j ≤ τ ω → kr v ≤ r.k₀ + j → kr v < r.k₀ + τ ω → (r.st ω j).1 = true →
      SourceBounds (r.dat ω j) (kappaReg Cκ (gridTime r.g (kr v)) (r.t j)) φ m₀ Cj
        (spanOf fun e => frame v e ω) := by
    intro ω hωA hωB v j hjτ hkrj hkrτ halj
    have hpass : ∀ m : Fin (K + 1), TB v (kbf v m) ω ∧ TO v (kbf v m) ω := by
      intro m
      have hnot : ω ∉ (⋃ x, EB v m x) ∪ ⋃ p1, EO v m p1 := fun h =>
        hωB (Set.mem_iUnion.2 ⟨v, Set.mem_iUnion.2 ⟨m, h⟩⟩)
      rw [hTB, hTO]
      refine ⟨fun p1 p2 j rev k hj hk h1 h2 hst j' hj' hkbj htj halj' => ?_,
        fun p1 h1 j' hj' hkbj htj halj' => ?_⟩
      · by_contra hc
        refine hnot (Or.inl (Set.mem_iUnion.2 ⟨((p1, p2), (⟨j, by omega⟩, rev, k)), ?_⟩))
        rw [hEB]
        dsimp only
        simp only [hk, ↓reduceIte]
        exact ⟨hωA, h1, h2, hst, j', hj', hkbj, htj, halj', not_le.1 hc⟩
      · by_contra hc
        refine hnot (Or.inr (Set.mem_iUnion.2 ⟨p1, ?_⟩))
        rw [hEO]
        exact ⟨hωA, h1, h1, j', hj', hkbj, htj, halj', not_le.1 hc⟩
    have hk0r : r.k₀ ≤ kr v := (hkr v).1
    have hrτ : kr v - r.k₀ < τ ω := by omega
    have hsj : srv v ≤ r.t j := by
      rw [hsrvt v]
      exact sourcesSteps_time_mono r.g hkrj
    have hsrv0' := hsrv0 v
    have htT : r.t j ≤ T := (sourcesSteps_time_le r.g _).trans hTn
    -- the block of `j`, started before `τ`
    obtain ⟨m', hm'K, hm'T, hm'τ, hm'j, hm'1⟩ : ∃ m' : ℕ, m' ≤ K ∧ srv v + m' ≤ T ∧
        kbf v m' - r.k₀ < τ ω ∧ kbf v m' - r.k₀ ≤ j ∧ r.t j ≤ gridTime r.g (kbf v m') + 1 := by
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊r.t j - srv v⌋₊ := ⟨_, rfl⟩
      have hm1 : (m : ℝ) ≤ r.t j - srv v := hm ▸ Nat.floor_le (by linarith)
      have hm2 : r.t j - srv v < m + 1 := hm ▸ Nat.lt_floor_add_one _
      have hmK : m ≤ K := by
        rw [hm, hK]
        exact Nat.floor_le_floor (by linarith)
      have hT : srv v + m ≤ T := by linarith
      have hg := hkbf3 v m hT
      have hkbj : kbf v m ≤ r.k₀ + j := sourcesSteps_le_of_time r.g (hkbf2 v m) (by
        rw [hg]
        change _ ≤ r.t j
        linarith)
      by_cases hlt : kbf v m - r.k₀ < τ ω
      · exact ⟨m, hmK, hT, hlt, by omega, by rw [hg]; linarith⟩
      · have hm0 : m ≠ 0 := by
          rintro rfl
          rw [hkbf0 v] at hlt
          exact hlt hrτ
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero hm0
        have hT' : srv v + m' ≤ T := by
          push_cast at hT
          linarith
        have hg' := hkbf3 v m' hT'
        have hk0m : r.k₀ ≤ kbf v (m' + 1) := hk0r.trans (hkbf1 v _)
        have hjeq : j = kbf v (m' + 1) - r.k₀ := by omega
        have htj : r.t j = srv v + (m' + 1 : ℕ) := by
          rw [hjeq, htk0 _ hk0m, hg]
        have hlt' : kbf v m' < kbf v (m' + 1) := by
          by_contra hc
          have h1 := sourcesSteps_time_mono r.g (not_lt.1 hc)
          rw [hg, hg'] at h1
          push_cast at h1
          linarith
        have hk0m' : r.k₀ ≤ kbf v m' := hk0r.trans (hkbf1 v _)
        refine ⟨m', by omega, hT', by omega, by omega, ?_⟩
        rw [hg', htj]
        push_cast
        linarith
    have hS := hStart v ω hpass hrτ m' hm'K hm'T hm'τ
    obtain ⟨hTBω, hTOω⟩ := hpass ⟨m', by omega⟩
    have hk0m : r.k₀ ≤ kbf v m' := hk0r.trans (hkbf1 v _)
    have hjσ : j ≤ σ v (kbf v m') ω := by
      by_contra hc
      have hσj : σ v (kbf v m') ω < j := not_le.1 hc
      have hστ : σ v (kbf v m') ω < τ ω := by omega
      exact lt_irrefl _ (hLong v (kbf v m') ω (hkbf1 v m') (hkbf2 v m') hm'τ hTBω hTOω hS _
        (hσlow v (kbf v m') ω (hkbf2 v m') hm'τ) hστ
        ((sourcesSteps_time_mono r.g (by omega)).trans hm'1))
    have hdomj : ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ := by
      rcases Nat.lt_or_ge j (τ ω) with h | h
      · exact (hnodeF ω j h).2.1
      · obtain ⟨j0, hj0⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
        subst hj0
        exact hdom5 ω j0 halj
    obtain ⟨hBC, hST, -⟩ := hNode v (kbf v m') ω (hkbf1 v m') hm'τ hTBω hTOω hS j hm'j hjσ halj
      hdomj hm'1
    obtain ⟨hsym0, hdom0, -⟩ := hnodeF ω _ hm'τ
    have hκj := sourcesSteps_kappa_pos Cκ (srv v) (r.t j)
    have hκ0 := sourcesSteps_kappa_pos Cκ (srv v) (r.t (kbf v m' - r.k₀))
    rw [← hsrvt v]
    exact sourcesSteps_bounds (r.dat ω j) _ φ m₀ (spanOf (fr v ω)) HN HF
      (fun j => (hHnn j).1) (fun j => (hHnn j).2.1)
      (sourcesSteps_sphere_mono hST (fun j _ => by
        obtain ⟨a1, a2, a3⟩ := hHnn j
        exact ⟨by linarith, by linarith, by simp only [hHA]; norm_num⟩) le_rfl)
      (fun ξ hξ hξ0 => lt_of_lt_of_le (half_pos (sourcesSteps_B_pos
        (srcR_ward hsym0 hγ0 hdom0 φ φ false ξ 1 zero_le_one).2.1 hκ0 hξ0)) (hBC ξ hξ).1)
      (fun ξ _ _ rev => hHN0 ▸ (srcR_ward (hbase.2 ω) hγ0 hdomj φ φ rev ξ _ hκj.le).2.2)
      (fun a => (sourcesSteps_mass_pos (hbase.2 ω) hγ0 hdomj a).le)
  -- the union bound of §9.1.10 over spaces, blocks, net points and variables
  set Mb : ℝ := ((4001 : ℝ) ^ 2) ^ (cst / 200 / r.γ) with hMbdef
  obtain ⟨hMb1, hMb2⟩ := sourcesSteps_Mb cst r.γ hcst0 hγ0
  have hMnb : ∀ v, (Mn v : ℝ) ≤ Mb := fun v => by
    have e : ((1 : ℝ) + 2 / (1 / 2000)) ^ 2 = 4001 ^ 2 := by norm_num
    calc (Mn v : ℝ) ≤ ((1 + 2 / (1 / 2000)) ^ 2) ^ dim v := hMn v
      _ = ((4001 : ℝ) ^ 2) ^ ((dim v : ℕ) : ℝ) := by rw [e, Real.rpow_natCast]
      _ ≤ Mb := Real.rpow_le_rpow_of_exponent_le (by norm_num) (hdim v)
  have hmeas := sourcesSteps_union4 (gridMeasure P) K m₀ Mn EB EO A Mb
    (2 * Real.exp (-((1 / 200) ^ 2 / (4 * CH)) / r.γ))
    (2 * Real.exp (-((1 / 250) ^ 2) / (4 * (4 * CR * r.γ * (1 + 1) + 1 / Ng))))
    (by linarith) hMnb (by positivity) (by positivity)
    (fun v m x => by
      rw [hEB]
      split_ifs with hx
      · exact hblock v (kbf v m) x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 (hkbf1 v m)
          (by have := x.2.1.isLt; omega) hx
      · simp)
    (fun v m p1 => by
      rw [hEO]
      exact hRtest v (kbf v m) p1 (hkbf1 v m))
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hpv : pVol l ≤ 1 / r.γ :=
    hvol.trans (div_le_div_of_nonneg_right hcvol1 hγ0.le)
  have ha3 : 0 < max A0 0 + D + 1 := by
    have := le_max_right A0 0
    linarith
  have hcount := sourcesSteps_count cst (1 / r.γ) ((l : ℝ) ^ 2) (pVol l) (max A0 0) D (m₀ : ℝ)
    (K : ℝ) Mb (Fintype.card ι : ℝ) (2 * Real.exp (-((1 / 200) ^ 2 / (4 * CH)) / r.γ))
    (2 * Real.exp (-((1 / 250) ^ 2) / (4 * (4 * CR * r.γ * (1 + 1) + 1 / Ng)))) hcst0 hV1 hD
    (le_max_right _ _) (Nat.cast_nonneg _) (by unfold pVol; linarith) hp1 hpv
    (by
      have h1 : pVol l * r.γ ≤ cvol := (le_div_iff₀ hγ0).1 hvol
      have h2 : cvol * (3 * (max A0 0 + D + 1)) ≤ cst := (le_div_iff₀ (by positivity)).1 hcvolA
      rw [show cst * (1 / r.γ) / 3 = cst / 3 / r.γ by ring, le_div_iff₀ hγ0]
      nlinarith)
    (by
      have h1 : r.γ * m₁ ≤ 1 := by
        have := (le_div_iff₀ hm₁pos).1 (hγc.trans hcvolm)
        linarith
      have h2 : m₁ ≤ 1 / r.γ := by
        rw [le_div_iff₀ hγ0]
        linarith
      have e : cst ^ 2 * m₁ = 2 * cst ^ 2 + 2000 * (m₀ + 1) := by
        rw [hm₁]
        field_simp
      have h3 : cst ^ 2 * m₁ ≤ cst ^ 2 * (1 / r.γ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith)
    (hcard.trans (Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _))) (Nat.cast_nonneg _)
    (by rw [hK]; exact Nat.floor_le (by linarith)) hMb1 hMb2 (by positivity)
    (sourcesSteps_eB CH r.γ cst hCH hγ0 (min_le_left _ _)) (by positivity)
    (sourcesSteps_eO CR r.γ Ng cst hCR hγ0 hNg0 hNgγ (min_le_right _ _))
  -- the bad event lies in the failure events
  unfold CondFail
  refine le_trans (measure_mono ?_) (hmeas.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal hcount) _))
  rintro ω ⟨hωA, hωbad⟩
  by_contra hωB
  obtain ⟨v, j, hjτ, hkrj, hkrτ, halj, -, hnot⟩ := hωbad
  exact hnot (hgood ω hωA hωB v j hjτ hkrj hkrτ halj)


end Anderson2D.Flow
