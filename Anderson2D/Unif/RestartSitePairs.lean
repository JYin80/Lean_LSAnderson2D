module

public import Anderson2D.Unif.RestartSources

/-!
# The restart site pairs

The logarithmic caps of the site pairs after a restart of §18.2 [re:uniform], with the
coefficient `35` explicit.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

/-- §9.1.7: the moment bound `I_{2b} ≤ C`, `b + 3 ≤ k`, under the guard and the matrix bounds of an
order-`k` schedule with weight `δ`, with `C` a function of `K_V`, `J`, `δ` and `k` only. -/
private theorem rsp_kernel (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ) (k : ℕ)
    (hv : sc.Valid δ Amin) (hkk : sc.k = k) (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    (E γ s : ℝ) (Z : Site l → ℝ) (b : ℕ) (G : Spatial.CellGrid l) (hγ : 0 < γ)
    (hg : RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40)
    (hM : MatrixBounds sc (stateData' H0 E γ (Z, s)) s G) (hbk : b + 3 ≤ k) :
    (stateData' H0 E γ (Z, s)).I (2 * b) ≤ Real.sqrt (2 * max gp.KV 0) *
      Real.sqrt (2 ^ (4 * k) * (|gp.J| + 4 / δ ^ (4 * k))) + 1 := by
  subst hkk
  obtain ⟨-, horders, hδ, hdk, -⟩ := hv
  have hk : sc.k ∈ sc.orders := by
    rcases horders with h | h <;> rw [h] <;> simp
  have hJ2 : (stateData' H0 E γ (Z, s)).J (2 * sc.k) ≤ 4 / δ ^ (4 * sc.k) := by
    have h1 := hM.1 sc.k hk
    rw [hdk] at h1
    rw [le_div_iff₀ (pow_pos hδ _)]
    linarith
  have hh : 0 ≤ (stateData' H0 E γ (Z, s)).h := by
    change 0 ≤ remVar γ s / (1 / γ)
    unfold remVar
    positivity
  have := commOps_moment (d := stateData' H0 E γ (Z, s)) (one_div_pos.2 hγ) hh hbk
    hg.2.2.2.2.1 (hg.2.1.trans (le_abs_self _)) hJ2
  linarith

/-- The thresholds of the block tests of §9.1.10 on a block of length at least `7/10`:
`1/8 + (3/8)e^{−x/5} + 3/200 ≤ 47/100` for `x ≥ 7/10`. -/
private theorem rsp_cc (x : ℝ) (hx : 7 / 10 ≤ x) :
    1 / 8 + 3 / 8 * Real.exp (-x / 5) + 3 / 200 ≤ 47 / 100 := by
  have h2 : Real.exp (-x / 5) ≤ Real.exp (-(7 / 50)) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-(7 / 50)) * Real.exp (7 / 50) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := Real.add_one_le_exp (7 / 50 : ℝ)
  have h5 := Real.exp_pos (-(7 / 50 : ℝ))
  have h6 : Real.exp (-(7 / 50)) ≤ 50 / 57 := by nlinarith
  linarith

/-- The volume condition of the count of §9.1.10: `(D + 1)·2p ≤ c𝔪/3` from `p ≤ c_vol𝔪` and
`c_vol ≤ c/(6(D + 1))`. -/
private theorem rsp_vol (cst γ pv cvol D : ℝ) (hγ : 0 < γ) (hD : 0 < D)
    (hvol : pv ≤ cvol / γ) (hA : cvol ≤ cst / (6 * (D + 1))) :
    (0 + D + 1) * (2 * pv) ≤ cst * (1 / γ) / 3 := by
  have h1 : pv * γ ≤ cvol := (le_div_iff₀ hγ).1 hvol
  have h2 : cvol * (6 * (D + 1)) ≤ cst := (le_div_iff₀ (by positivity)).1 hA
  rw [show cst * (1 / γ) / 3 = cst / 3 / γ by ring, le_div_iff₀ hγ]
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ D + 1)
  have e : (0 + D + 1) * (2 * pv) * γ = 2 * ((D + 1) * (pv * γ)) := by ring
  have e2 : cvol * (6 * (D + 1)) = 6 * ((D + 1) * cvol) := by ring
  rw [e]
  linarith

/-- The net condition of the count of §9.1.10: `2000(m + 1) ≤ c²𝔪` from `γ ≤ 1/m₁`,
`m₁ = 2 + 2000(m + 1)/c²`. -/
private theorem rsp_m1 (cst γ m₁ m : ℝ) (hcst : 0 < cst) (hγ : 0 < γ)
    (hm₁ : m₁ = 2 + 2000 * (m + 1) / cst ^ 2) (hγm : γ ≤ 1 / m₁) (hm : 0 ≤ m) :
    2000 * (m + 1) ≤ cst ^ 2 * (1 / γ) := by
  have hm₁pos : 0 < m₁ := by rw [hm₁]; positivity
  have h1 : γ * m₁ ≤ 1 := by
    have := (le_div_iff₀ hm₁pos).1 hγm
    linarith
  have h2 : m₁ ≤ 1 / γ := by
    rw [le_div_iff₀ hγ]
    linarith
  have e : cst ^ 2 * m₁ = 2 * cst ^ 2 + 2000 * (m + 1) := by
    rw [hm₁]
    field_simp
  have h3 : cst ^ 2 * m₁ ≤ cst ^ 2 * (1 / γ) := mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

set_option maxHeartbeats 1000000 in
-- the suppliers of (9.12) are applied in one context
/-- (9.12) after a restart (§18.2 [re:uniform]), for a regularizer `κ_s = e^{C_κ(1+s̃) −
(s−s̃)/100}` with a centre `s̃ ≥ 0` and `C_κ ≥ 1/100` fixed before the weight and the schedule:
the low constants `C_j`, `j ≤ 30`, from the low data; then, for the weight `δ` and the high data
`C_k`, the constants `C_j`, `j ≤ m₀`; then, for the comparability constants and an order-`k`
schedule, the volume constants. From the initial ratios `N_j/B, A_j/B ≤ e⁻²`, `F_j/B² ≤ e⁻⁴` at a
restart node `j_r` on the span of a frame measurable at the restart, the bounds of (9.12) hold on
that span at every node from the restart up to the stop; there `R_s ≥ 0` and the masses are
positive. -/
private theorem rsp_src (q J Ac KV K40 : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (aH D : ℝ)
    (hD : 0 < D) (m₀ k : ℕ) (hm₀ : 32 ≤ m₀) (hk0 : 2 * m₀ + 200 < k) (K0 K60 K120 Cκ : ℝ)
    (hCκ1 : 1 / 100 ≤ Cκ) :
    ∃ Clow : ℕ → ℝ, (∀ j, 0 < Clow j) ∧
    ∀ δ Ck : ℝ, 0 < δ →
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧ (∀ j : ℕ, j ≤ 30 → Cj j = Clow j) ∧
    ∀ κm κp : ℝ, 0 < κm → κm ≤ κp → ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
    ∃ a0 cvol : ℝ, 0 < a0 ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (jr : ℕ) (sr : ℝ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (dim0 : ℕ)
      (frame0 : Fin dim0 → GridSpace (Site l) n Ωs → Site l → ℂ) (φ : Site l → ℝ),
      RunHyps r ⟨q, J, Ac, KV, K40⟩ aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ →
      r.AliveBefore τ → 0 ≤ sr → IsLip φ →
      (dim0 : ℝ) ≤ a0 / r.γ → (∀ e, Measurable[gridPast (r.k₀ + jr)] (frame0 e)) →
      MeasurableSet[gridPast (r.k₀ + jr)] A →
      (∀ ω ∈ A, jr < τ ω ∧ SphereTests (r.dat ω jr) (kappaReg Cκ sr (r.t jr)) φ m₀
        (fun _ => Real.exp (-2)) (fun _ => Real.exp (-4)) (fun _ => Real.exp (-2))
        (spanOf fun e => frame0 e ω)) →
      (∀ ω j, jr ≤ j → j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j)) →
      CondFail l (gridMeasure P) A {ω | ∃ j, jr ≤ j ∧ j < τ ω ∧
        ¬ (SourceBounds (r.dat ω j) (kappaReg Cκ sr (r.t j)) φ m₀ Cj
          (spanOf fun e => frame0 e ω) ∧ (∀ ξ, 0 ≤ srcR (r.dat ω j) ξ) ∧
          ∀ a, 0 < (r.dat ω j).mass a)} D := by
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
  intro δ Ck hδ0
  set gp : GuardPar := ⟨q, J, Ac, KV, K40⟩ with hgpdef
  -- the high constants (`30 < j ≤ m₀`), from the order-`k` weight and the high data only
  set Ckm : ℝ := Real.sqrt (2 * max gp.KV 0) *
    Real.sqrt (2 ^ (4 * k) * (|gp.J| + 4 / δ ^ (4 * k))) + 1 with hCkm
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
  refine ⟨Cj, hCjpos, hCjlo, ?_⟩
  intro κm κp hκm hκp sc Amin hv hkk
  have hk : 2 * m₀ + 200 < sc.k := hkk ▸ hk0
  have HKM := rsp_kernel gp sc δ Amin k hv hkk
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
    (cst / (6 * (D + 1)))) (1 / m₁) with hcvol
  have hγ0pos : 0 < γ0 := by
    have : 0 ≤ ∑ j ∈ Finset.range (m₀ + 1),
        (max (1 / γN j) 0 + max (1 / γF j) 0 + max (1 / γA j) 0) :=
      Finset.sum_nonneg fun i _ => by positivity
    positivity
  have hm₁pos : 0 < m₁ := by positivity
  have hcvol0 : 0 < cvol := by
    refine lt_min (lt_min (lt_min (lt_min (lt_min one_pos hγ0pos) (by positivity))
      (by norm_num)) (by positivity)) (by positivity)
  have hcvol5 : cvol ≤ min (min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000))
      (cst / (6 * (D + 1))) := min_le_left _ _
  have hcvol4 : cvol ≤ min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000) :=
    hcvol5.trans (min_le_left _ _)
  have hcvol3 : cvol ≤ min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2) := hcvol4.trans (min_le_left _ _)
  have hcvol1 : cvol ≤ 1 := hcvol3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcvolγ : cvol ≤ γ0 := hcvol3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcvolR : cvol ≤ (1000 * CR)⁻¹ ^ 2 := hcvol3.trans (min_le_right _ _)
  have hcvolk : cvol ≤ 1 / 1000 := hcvol4.trans (min_le_right _ _)
  have hcvolA : cvol ≤ cst / (6 * (D + 1)) := hcvol5.trans (min_le_right _ _)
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
  refine ⟨cst / 200, cvol, by positivity, hcvol0,
    max (max (max AF1 AF2) (max AF3 AF4)) 0, ?_⟩
  intro AF hAF''
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAF''
  have hAF := (le_max_left _ _).trans hAF''
  obtain ⟨N1, HN1⟩ := HAF1 AF ((le_max_left _ _).trans ((le_max_left _ _).trans hAF))
  obtain ⟨N2, HN2⟩ := HAF2 AF ((le_max_right _ _).trans ((le_max_left _ _).trans hAF))
  obtain ⟨N3, HN3⟩ := HAF3 AF ((le_max_left _ _).trans ((le_max_right _ _).trans hAF))
  obtain ⟨N4, HN4⟩ := HAF4 AF ((le_max_right _ _).trans ((le_max_right _ _).trans hAF))
  refine ⟨max (max N1 N2) (max N3 N4), ?_⟩
  intro l _ n Ωs _ P _ r Ng τ jr sr Gs A dim0 frame0 φ hRH hvol hτ halive hsr0 hφ hdim0
    hfr0 hA hent hnode
  obtain ⟨hgp, hbase, hz, hBM, hsz, hE, hTp⟩ := hRH
  classical
  rcases Set.eq_empty_or_nonempty A with hAe | ⟨ω₀, hω₀⟩
  · simp [CondFail, hAe]
  have hjrn : r.k₀ + jr ≤ n := by
    have h1 := (hent ω₀ hω₀).1
    have h2 := hτ.2 ω₀
    omega
  -- one space, spanned by the frame, restarted at the node `j_r`
  obtain ⟨ι, _, dim, frame, kr, hcard, hdim, hkr, hkreq, hfr, v₀, hspan⟩ :
      ∃ (ι : Type) (_ : Fintype ι) (dim : ι → ℕ)
        (frame : ∀ v, Fin (dim v) → GridSpace (Site l) n Ωs → Site l → ℂ) (kr : ι → ℕ),
        (Fintype.card ι : ℝ) ≤ ((l : ℝ) ^ 2) ^ (0 : ℝ) ∧ (∀ v, (dim v : ℝ) ≤ cst / 200 / r.γ) ∧
        (∀ v, r.k₀ ≤ kr v ∧ kr v ≤ n) ∧ (∀ v, kr v = r.k₀ + jr) ∧
        (∀ v e, Measurable[gridPast (kr v)] (frame v e)) ∧
        ∃ v₀ : ι, ∀ v ω, (spanOf fun e => frame v e ω) = spanOf fun e => frame0 e ω :=
    ⟨Unit, inferInstance, fun _ => dim0, fun _ => frame0, fun _ => r.k₀ + jr,
      by simp, fun _ => hdim0, fun _ => ⟨Nat.le_add_right _ _, hjrn⟩, fun _ => rfl,
      fun _ => hfr0, (), fun _ _ => rfl⟩
  set T : ℝ := gridTime r.g n with hTdef
  have hTn : gridTime r.g n ≤ T := le_rfl
  obtain ⟨hγ0, hγ1, hγV, hN0, hlV, hmesh, hx1, htr, hx2⟩ := hsz
  have hsz' : ∀ N, N ≤ max (max N1 N2) (max N3 N4) → GridSizes l r.γ r.g Ng r.x N AF D :=
    fun N hN => ⟨hγ0, hγ1, hγV, hN.trans hN0, hlV, hmesh, hx1, htr, hx2⟩
  have hsz1 := hsz' N1 ((le_max_left _ _).trans (le_max_left _ _))
  have hsz2 := hsz' N2 ((le_max_right _ _).trans (le_max_left _ _))
  have hsz3 := hsz' N3 ((le_max_left _ _).trans (le_max_right _ _))
  have hsz4 := hsz' N4 ((le_max_right _ _).trans (le_max_right _ _))
  have hp1 := sourcesSteps_pVol_ge l
  have hγc : r.γ ≤ cvol := by
    rw [le_div_iff₀ hγ0] at hvol
    exact (le_mul_of_one_le_left hγ0.le hp1).trans hvol
  have hγγ0 : r.γ ≤ γ0 := hγc.trans hcvolγ
  have hTp' : gridTime r.g n ≤ pVol l := hTp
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
  have hIlo : ∀ ω j, jr ≤ j → j < τ ω → ∀ b : ℕ, b ≤ 30 →
      (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).I (2 * b) ≤ KIlo := by
    intro ω j hjr hj b hb
    obtain ⟨-, -, hg⟩ := hnodeF ω j hj
    obtain ⟨-, h0, -, h120, -, -⟩ := hnode ω j hjr hj
    exact flow_lowKernel KV K0 K120 _ (by simp only [stateData']; positivity) (hh ω j)
      hg.2.2.2.2.1 h0 h120 b hb
  have hIhi : ∀ ω j, jr ≤ j → j < τ ω → ∀ b ≤ m₀,
      (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).I (2 * b) ≤ Ckm := by
    intro ω j hjr hj b hb
    obtain ⟨-, -, hg⟩ := hnodeF ω j hj
    exact HKM l (r.H0 ω) r.E r.γ (r.t j) (r.st ω j).2 b (Gs j) hγ0 hg
      (hnode ω j hjr hj).2.2.2.2.2 (by omega)
  have hJlo : ∀ ω j, jr ≤ j → j < τ ω → ∀ b : ℕ, b ≤ 30 →
      (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).J (2 * b) ≤ K0 + K60 := by
    intro ω j hjr hj b hb
    obtain ⟨-, h0, h60, -, -⟩ := hnode ω j hjr hj
    have := flow_momentInterp _ (hh ω j) b 60 (by omega)
    exact this.trans (add_le_add h0 h60)
  have hJhi : ∀ ω j, jr ≤ j → j < τ ω → ∀ b ≤ m₀,
      (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)).J (2 * b) ≤ K0 + Ck := by
    intro ω j hjr hj b hb
    obtain ⟨-, h0, -, -, hk2, -⟩ := hnode ω j hjr hj
    have := flow_momentInterp _ (hh ω j) b (2 * k) (by omega)
    exact this.trans (add_le_add h0 hk2)
  -- the drift of `R` at a node, from (9.16) at `j = 0`
  have hRd : ∀ ω j', jr ≤ j' → j' < τ ω → ∀ (sr : ℝ) (V : Submodule ℂ (Site l → ℂ)),
      SphereTests (r.dat ω j') (kappaReg Cκ sr (r.t j')) φ m₀ HN HF HA V → ∀ ξ ∈ V, ξ ≠ 0 →
      |genAt (r.H0 ω) r.E r.γ (fun d => srcR d ξ) (r.st ω j').2 (r.t j')| ≤
          CR * srcB (r.dat ω j') (kappaReg Cκ sr (r.t j')) ξ * Real.sqrt r.γ ∧
        bracketAt (r.H0 ω) r.E r.γ (fun d => srcR d ξ) (r.st ω j').2 (r.t j') ≤
          CR * srcB (r.dat ω j') (kappaReg Cκ sr (r.t j')) ξ ^ 2 * r.γ := by
    intro ω j' hjr' hj' sr V hST ξ hξV hξ
    simp only [Run.dat] at hST ⊢
    obtain ⟨hsym, hdom, hg⟩ := hnodeF ω j' hj'
    obtain ⟨hcomp, -, -, -, -, hmb⟩ := hnode ω j' hjr' hj'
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
  have hgen : ∀ ω j', jr ≤ j' → j' < τ ω → ∀ (sr : ℝ) (V : Submodule ℂ (Site l → ℂ)),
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
    intro ω j' hjr' hj' sr V hST η hηV ξ hξV hη hξ j rev k hjm hk1
    have hRη := hRd ω j' hjr' hj' sr V hST η hηV hη
    have hRξ := hRd ω j' hjr' hj' sr V hST ξ hξV hξ
    simp only [Run.dat] at hST hRη hRξ ⊢
    obtain ⟨hsym, hdom, hg⟩ := hnodeF ω j' hj'
    obtain ⟨hcomp, -, -, -, -, hmb⟩ := hnode ω j' hjr' hj'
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
            (fun l' hl' => hIlo ω j' hjr' hj' l' (by omega)) hcomp hmb (hNF ξ hξV hξ)
          rw [← hC1lo_eq j hj1 h30, show CNlo j = CN j by simp [hCN, h30]] at this
          exact this
        · have := HNDhi j hj1 hjm l (r.H0 ω) r.E r.γ (r.t j') (kappaReg Cκ sr (r.t j'))
            (r.st ω j').2 φ rev ξ (Gs j') hsym hE hγ0 hγ1 hs0 hκ hξ hφ hdom hg
            (fun l' hl' => hIhi ω j' hjr' hj' l' (by omega)) hcomp hmb (hNF ξ hξV hξ)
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
        · exact hJlo ω j' hjr' hj' l' (by omega)
        · exact hJhi ω j' hjr' hj' l' (by omega)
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
  set srv : ι → ℝ := fun _ => sr with hsrv
  have hsrv0 : ∀ v, 0 ≤ srv v := fun _ => hsr0
  choose! Mn pt hMn hptm hpt using fun v : ι =>
    srcNets_adapted (1 / 2000) (by norm_num) (by norm_num) l (dim v)
  -- the initial ratios at the restart
  have hinit : ∀ v ω, ω ∈ A →
      SphereTests (r.dat ω (kr v - r.k₀)) (kappaReg Cκ (srv v) (r.t (kr v - r.k₀))) φ m₀
        (fun _ => Real.exp (-2)) (fun _ => Real.exp (-4)) (fun _ => Real.exp (-2))
        (spanOf (fr v ω)) := by
    intro v ω hωA
    have hkrj : kr v - r.k₀ = jr := by
      rw [hkreq v]
      omega
    rw [hkrj]
    have h := (hent ω hωA).2
    rw [← hspan v ω] at h
    exact h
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
    have hk0' : r.k₀ + jr ≤ kb := by
      have := hkreq v
      omega
    have hH1 : 1 ≤ Hk j k := by
      fin_cases k
      · exact hHN1 j
      · exact hHF1 j
      all_goals exact le_rfl
    refine HN3 l n Ωs P r Ng (Hk j k) Cκ (srv v) φ j rev k (σ v kb) kb A (fr v) _ (θ v kb i i')
      hsz3 hTp' hbase hz (hσstop v kb hkb) (hσalive v kb) hk0 (gridPast_mono hk0' _ hA)
      (hfrm v kb hkb) (hθg v kb i i') (fun ω => rfl) hH1
      (fun η ξ => hcapS (srv v) j rev k hjm η ξ) ?_
    intro ω j' hj' hkbj' _ hθ1 hθ2
    obtain ⟨hτj, hgood⟩ := hσgood v kb ω j' hj'
    have hkbτ : kb - r.k₀ < τ ω := by omega
    exact hgen ω j' (by have := hkreq v; omega) hτj (srv v) _ (hgood (by omega)).1 _
      (hnetV v kb ω hkbτ i).1 _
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
    have hk0' : r.k₀ + jr ≤ kb := by
      have := hkreq v
      omega
    refine HN4 l n Ωs P r Ng (2 * CR) (4 * CR) (1 / 250) 1 true (σ v kb) kb A (fr v) _
      (θ v kb i i) hsz4 hTp' hbase hz (hσstop v kb hkb) (hσalive v kb) hk0
      (gridPast_mono hk0' _ hA)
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
      have hR := hRd ω j' (by have := hkreq v; omega) hτj (srv v) _ hST _ hxV hθ1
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
  set trv : ι → ℝ := fun v => gridTime r.g (kr v) with htrv
  have hsrvt : ∀ v, trv v = gridTime r.g (kr v) := fun v => rfl
  have htrv0 : ∀ v, 0 ≤ trv v := fun v => sourcesSteps_time_nonneg _ _
  have hHnn : ∀ j, 0 ≤ HN j ∧ 0 ≤ HF j ∧ 0 ≤ HA j := fun j =>
    ⟨by linarith [hHN1 j], by linarith [hHF1 j], by simp [hHA]⟩
  -- the mesh of the grid is at most `1/20`
  have hmesh20 : ∀ k, gridTime r.g (k + 1) - gridTime r.g k ≤ 1 / 20 := by
    intro k
    have hNg1 : 1 ≤ Ng := by
      have h1 : 1 / r.γ ≤ Ng := hγV.trans hlV
      have h2 : 1 ≤ 1 / r.γ := by
        rw [le_div_iff₀ hγ0]
        linarith
      linarith
    have h1 := Spatial.empiricalStep_step_le_mesh r.g k
    have h2 : r.g.mesh ≤ Ng ^ (-(2 * AF + 36)) := hmesh
    have h3 : Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
    rw [Real.rpow_neg_one] at h3
    have h4 : Ng⁻¹ ≤ r.γ := by
      rw [← one_div]
      exact hNgγ
    linarith
  -- the start node of each block: the last node at or before `s_r + 3m/4`
  obtain ⟨kbf, hkbfdef⟩ : ∃ kbf : ι → ℕ → ℕ, kbf = fun v (m : ℕ) =>
      Nat.findGreatest (fun k => gridTime r.g k ≤ trv v + 3 / 4 * (m : ℝ)) n := ⟨_, rfl⟩
  have hkr0 : ∀ v (m : ℕ), gridTime r.g (kr v) ≤ trv v + 3 / 4 * (m : ℝ) := fun v m => by
    rw [← hsrvt v]
    have : (0 : ℝ) ≤ 3 / 4 * (m : ℝ) := by positivity
    linarith
  have hkbf1 : ∀ v m, kr v ≤ kbf v m := fun v m => by
    rw [hkbfdef]
    exact Nat.le_findGreatest (hkr v).2 (hkr0 v m)
  have hkbf2 : ∀ v m, kbf v m ≤ n := fun v m => by
    rw [hkbfdef]
    exact Nat.findGreatest_le n
  have hkbf3 : ∀ v (m : ℕ), gridTime r.g (kbf v m) ≤ trv v + 3 / 4 * (m : ℝ) := fun v m => by
    rw [hkbfdef]
    exact Nat.findGreatest_spec (P := fun k => gridTime r.g k ≤ trv v + 3 / 4 * (m : ℝ))
      (hkr v).2 (hkr0 v m)
  have hkbf4 : ∀ v (m : ℕ), kbf v m < n →
      trv v + 3 / 4 * (m : ℝ) - 1 / 20 < gridTime r.g (kbf v m) := fun v m h => by
    have h1 : ¬ gridTime r.g (kbf v m + 1) ≤ trv v + 3 / 4 * (m : ℝ) := by
      rw [hkbfdef] at h ⊢
      exact Nat.findGreatest_is_greatest (P := fun k => gridTime r.g k ≤ trv v + 3 / 4 * (m : ℝ))
        (Nat.lt_succ_self _) (Nat.succ_le_of_lt h)
    have h2 := hmesh20 (kbf v m)
    linarith [not_le.1 h1]
  have hkbf0 : ∀ v, kbf v 0 = kr v := fun v => by
    refine le_antisymm (sourcesSteps_le_of_time r.g (hkbf2 v 0) ?_) (hkbf1 v 0)
    have := hkbf3 v 0
    rw [hsrvt v] at this
    simpa using this
  have hkbf_mono : ∀ v (m : ℕ), kbf v m ≤ kbf v (m + 1) := fun v m => by
    rw [hkbfdef]
    exact Nat.findGreatest_mono (fun k (hk : gridTime r.g k ≤ trv v + 3 / 4 * (m : ℝ)) => by
      show gridTime r.g k ≤ trv v + 3 / 4 * ((m + 1 : ℕ) : ℝ)
      push_cast
      linarith) le_rfl
  -- the number of blocks
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊2 * pVol l⌋₊ := ⟨_, rfl⟩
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
      (gridTime r.g kb + 7 / 10 ≤ r.t j' →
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
      (by norm_num) (by linarith [rsp_cc (r.t j' - gridTime r.g kb) (by linarith)])⟩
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
  have hStart : ∀ v ω, ω ∈ A → (∀ m : Fin (K + 1), TB v (kbf v m) ω ∧ TO v (kbf v m) ω) →
      kr v - r.k₀ < τ ω → ∀ m : ℕ, m ≤ K → kbf v m - r.k₀ < τ ω → St v (kbf v m) ω := by
    intro v ω hωA hpass hrτ m
    induction m with
    | zero =>
      intro _ _
      rw [hSt, hkbf0 v]
      obtain ⟨he2, he4⟩ := sourcesSteps_exp_small
      refine sourcesSteps_sphere_mono (hinit v ω hωA) (fun j _ => ?_) le_rfl
      obtain ⟨a1, a2⟩ : 1 ≤ HN j ∧ 1 ≤ HF j := ⟨hHN1 j, hHF1 j⟩
      refine ⟨by linarith, by linarith, ?_⟩
      change Real.exp (-2) ≤ 1 / 2
      exact he2
    | succ m ih =>
      intro hmK hτ1
      have hk0m : r.k₀ ≤ kbf v m := (hkr v).1.trans (hkbf1 v m)
      have hk0m1 : r.k₀ ≤ kbf v (m + 1) := (hkr v).1.trans (hkbf1 v (m + 1))
      have hle := hkbf_mono v m
      have hn1 : kbf v (m + 1) < n := by
        have := hτ.2 ω
        omega
      have hn0 : kbf v m < n := lt_of_le_of_lt hle hn1
      have hτ0 : kbf v m - r.k₀ < τ ω := by omega
      have hS := ih (by omega) hτ0
      obtain ⟨hTBω, hTOω⟩ := hpass ⟨m, by omega⟩
      have h3 := hkbf3 v (m + 1)
      have h4 := hkbf4 v m hn0
      have h5 := hkbf3 v m
      have h6 := hkbf4 v (m + 1) hn1
      push_cast at h3 h6
      have htk : r.t (kbf v (m + 1) - r.k₀) = gridTime r.g (kbf v (m + 1)) := htk0 _ hk0m1
      have hup : r.t (kbf v (m + 1) - r.k₀) ≤ gridTime r.g (kbf v m) + 1 := by
        rw [htk]
        linarith
      have hlo : gridTime r.g (kbf v m) + 7 / 10 ≤ r.t (kbf v (m + 1) - r.k₀) := by
        rw [htk]
        linarith
      have hlt := hLong v (kbf v m) ω (hkbf1 v m) (hkbf2 v m) hτ0 hTBω hTOω hS
        (kbf v (m + 1) - r.k₀) (by omega) hτ1 hup
      obtain ⟨-, hdom1, -⟩ := hnodeF ω _ hτ1
      have h49 := (hNode v (kbf v m) ω (hkbf1 v m) hτ0 hTBω hTOω hS _ (by omega) hlt.le
        (halive ω _ hτ1).1 hdom1 hup).2.2 hlo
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
  -- off the failure events, the bounds hold at every node before `τ` from the restart on
  have hgood : ∀ ω ∈ A, ω ∉ ⋃ v, ⋃ m, ((⋃ x, EB v m x) ∪ ⋃ p1, EO v m p1) →
      ∀ v j, j < τ ω → kr v ≤ r.k₀ + j →
      SourceBounds (r.dat ω j) (kappaReg Cκ (srv v) (r.t j)) φ m₀ Cj
        (spanOf fun e => frame v e ω) := by
    intro ω hωA hωB v j hjτ hkrj
    have halj : (r.st ω j).1 = true := (halive ω j hjτ).1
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
    -- the block of `j`, started before `τ`
    obtain ⟨m', hm'K, hm'τ, hm'j, hm'1⟩ : ∃ m' : ℕ, m' ≤ K ∧
        kbf v m' - r.k₀ < τ ω ∧ kbf v m' - r.k₀ ≤ j ∧ r.t j ≤ gridTime r.g (kbf v m') + 1 := by
      have htj0 : trv v ≤ r.t j := by
        rw [hsrvt v]
        exact sourcesSteps_time_mono r.g hkrj
      have htT : r.t j ≤ gridTime r.g n := sourcesSteps_time_le r.g _
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊(r.t j - trv v) / (3 / 4)⌋₊ := ⟨_, rfl⟩
      have hx0 : 0 ≤ (r.t j - trv v) / (3 / 4) := div_nonneg (by linarith) (by norm_num)
      have hm1 : (m : ℝ) ≤ (r.t j - trv v) / (3 / 4) := hm ▸ Nat.floor_le hx0
      have hm2 : (r.t j - trv v) / (3 / 4) < m + 1 := hm ▸ Nat.lt_floor_add_one _
      rw [le_div_iff₀ (by norm_num)] at hm1
      rw [div_lt_iff₀ (by norm_num)] at hm2
      have hmK : m ≤ K := by
        rw [hm, hK]
        refine Nat.floor_le_floor ?_
        rw [div_le_iff₀ (by norm_num)]
        have := htrv0 v
        linarith
      have hkbj : kbf v m ≤ r.k₀ + j :=
        sourcesSteps_le_of_time r.g (hkbf2 v m)
          (show gridTime r.g (kbf v m) ≤ r.t j by linarith [hkbf3 v m])
      have hjn : r.k₀ + j < n := by
        have := hτ.2 ω
        omega
      have h4 := hkbf4 v m (by omega)
      refine ⟨m, hmK, by omega, by omega, ?_⟩
      linarith
    have hS := hStart v ω hωA hpass hrτ m' hm'K hm'τ
    obtain ⟨hTBω, hTOω⟩ := hpass ⟨m', by omega⟩
    have hk0m : r.k₀ ≤ kbf v m' := hk0r.trans (hkbf1 v _)
    have hjσ : j ≤ σ v (kbf v m') ω := by
      by_contra hc
      have hσj : σ v (kbf v m') ω < j := not_le.1 hc
      have hστ : σ v (kbf v m') ω < τ ω := by omega
      exact lt_irrefl _ (hLong v (kbf v m') ω (hkbf1 v m') (hkbf2 v m') hm'τ hTBω hTOω hS _
        (hσlow v (kbf v m') ω (hkbf2 v m') hm'τ) hστ
        ((sourcesSteps_time_mono r.g (by omega)).trans hm'1))
    have hdomj : ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ := (hnodeF ω j hjτ).2.1
    obtain ⟨hBC, hST, -⟩ := hNode v (kbf v m') ω (hkbf1 v m') hm'τ hTBω hTOω hS j hm'j hjσ halj
      hdomj hm'1
    obtain ⟨hsym0, hdom0, -⟩ := hnodeF ω _ hm'τ
    have hκj := sourcesSteps_kappa_pos Cκ (srv v) (r.t j)
    have hκ0 := sourcesSteps_kappa_pos Cκ (srv v) (r.t (kbf v m' - r.k₀))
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
  have hpv : 2 * pVol l ≤ 1 / r.γ := by
    have h1 : pVol l ≤ cvol / r.γ := hvol
    have h2 : cvol / r.γ ≤ (1 / 1000) / r.γ := div_le_div_of_nonneg_right hcvolk hγ0.le
    have h3 : 0 ≤ 1 / r.γ := by positivity
    have e : (1 / 1000) / r.γ = 1 / 1000 * (1 / r.γ) := by ring
    linarith
  have hcount := sourcesSteps_count cst (1 / r.γ) ((l : ℝ) ^ 2) (2 * pVol l) 0 D (m₀ : ℝ)
    (K : ℝ) Mb (Fintype.card ι : ℝ) (2 * Real.exp (-((1 / 200) ^ 2 / (4 * CH)) / r.γ))
    (2 * Real.exp (-((1 / 250) ^ 2) / (4 * (4 * CR * r.γ * (1 + 1) + 1 / Ng)))) hcst0 hV1 hD
    le_rfl (Nat.cast_nonneg _) (by have := Real.log_nonneg hV1; unfold pVol; linarith)
    (by linarith) hpv
    (rsp_vol cst r.γ (pVol l) cvol D hγ0 hD hvol hcvolA)
    (rsp_m1 cst r.γ m₁ (m₀ : ℝ) hcst0 hγ0 hm₁ (hγc.trans hcvolm) (Nat.cast_nonneg _))
    hcard (Nat.cast_nonneg _)
    (by rw [hK]; exact Nat.floor_le (by linarith)) hMb1 hMb2 (by positivity)
    (sourcesSteps_eB CH r.γ cst hCH hγ0 (min_le_left _ _)) (by positivity)
    (sourcesSteps_eO CR r.γ Ng cst hCR hγ0 hNg0 hNgγ (min_le_right _ _))
  -- the bad event lies in the failure events
  unfold CondFail
  refine le_trans (measure_mono ?_) (hmeas.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal hcount) _))
  rintro ω ⟨hωA, hωbad⟩
  by_contra hωB
  obtain ⟨j, hjr, hjτ, hnot⟩ := hωbad
  have h := hgood ω hωA hωB v₀ j hjτ (by rw [hkreq v₀]; omega)
  rw [hspan v₀ ω] at h
  obtain ⟨hsymj, hdomj, -⟩ := hnodeF ω j hjτ
  exact hnot ⟨h, fun ξ => (srcR_ward hsymj hγ0 hdomj 0 φ false ξ 0 le_rfl).2.1,
    fun a => sourcesSteps_mass_pos hsymj hγ0 hdomj a⟩

section Init

variable {l : ℕ} [NeZero l]

/-- The commutator with the zero weight vanishes. -/
private theorem rsp_commW_zero (M : Matrix (Site l) (Site l) ℂ) : commW 0 M = 0 := by
  simp [commW]

/-- At the zero coordinate `w_s = 0`. -/
private theorem rsp_lipW_zero (d : RespData l) : lipW d 0 = 0 := by
  funext x
  simp [lipW]

/-- With the zero coordinate, `G'_j = 0` for `j ≥ 1`. -/
private theorem rsp_gj_zero (d : RespData l) (j : ℕ) (hj : 1 ≤ j) (rev : Bool) :
    gj d (lipW d 0) j rev = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [rsp_lipW_zero]
  unfold gj
  rw [Function.iterate_succ_apply']
  exact rsp_commW_zero _

omit [NeZero l] in
/-- A vector of the pair space `span{e_x, e_y}` vanishes off `{x, y}`. -/
private theorem rsp_pair_supp (x y : Site l) (ξ : Site l → ℂ)
    (hξ : ξ ∈ spanOf ![(Pi.single x 1 : Site l → ℂ), Pi.single y 1]) (b : Site l)
    (hb : b ∉ ({x, y} : Finset (Site l))) : ξ b = 0 := by
  unfold spanOf at hξ
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hξ
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  simp [Fin.sum_univ_two, hb.1, hb.2]

/-- On the pair space, `|(Mξ)_a|² ≤ 2K²‖ξ‖²` when every entry of `M` is at most `K`. -/
private theorem rsp_pair_entry (x y : Site l) (ξ : Site l → ℂ)
    (hξ : ξ ∈ spanOf ![(Pi.single x 1 : Site l → ℂ), Pi.single y 1])
    (M : Matrix (Site l) (Site l) ℂ) (K : ℝ) (hK : ∀ a b, ‖M a b‖ ≤ K) (a : Site l) :
    ‖(M *ᵥ ξ) a‖ ^ 2 ≤ 2 * K ^ 2 * ∑ b, ‖ξ b‖ ^ 2 := by
  classical
  set S : Finset (Site l) := {x, y} with hS
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a a)
  have hsum : (M *ᵥ ξ) a = ∑ b ∈ S, M a b * ξ b := by
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.sum_subset (Finset.subset_univ S) fun b _ hb => ?_).symm
    rw [rsp_pair_supp x y ξ hξ b hb, mul_zero]
  have h1 : ‖(M *ᵥ ξ) a‖ ≤ K * ∑ b ∈ S, ‖ξ b‖ := by
    rw [hsum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK a b) (norm_nonneg _)
  have h2 : (∑ b ∈ S, ‖ξ b‖) ^ 2 ≤ 2 * ∑ b, ‖ξ b‖ ^ 2 := by
    have hc := sq_sum_le_card_mul_sum_sq (s := S) (f := fun b => ‖ξ b‖)
    have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    have hsub : ∑ b ∈ S, ‖ξ b‖ ^ 2 ≤ ∑ b, ‖ξ b‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
    have h0 : 0 ≤ ∑ b ∈ S, ‖ξ b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ b ∈ S, ‖ξ b‖) ^ 2 ≤ (S.card : ℝ) * ∑ b ∈ S, ‖ξ b‖ ^ 2 := hc
      _ ≤ 2 * ∑ b ∈ S, ‖ξ b‖ ^ 2 := mul_le_mul_of_nonneg_right hcard h0
      _ ≤ 2 * ∑ b, ‖ξ b‖ ^ 2 := by linarith
  have h3 : 0 ≤ ∑ b ∈ S, ‖ξ b‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ‖(M *ᵥ ξ) a‖ ^ 2 ≤ (K * ∑ b ∈ S, ‖ξ b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = K ^ 2 * (∑ b ∈ S, ‖ξ b‖) ^ 2 := by ring
    _ ≤ K ^ 2 * (2 * ∑ b, ‖ξ b‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = 2 * K ^ 2 * ∑ b, ‖ξ b‖ ^ 2 := by ring

/-- `‖z‖_{4,c}⁴ = ∑ c_a⁻¹|z_a|⁴` for positive masses. -/
private theorem rsp_wNorm4 (c : Site l → ℝ) (z : Site l → ℂ) (hc : ∀ a, 0 < c a) :
    wNorm 4 c z ^ 4 = ∑ a, ‖z a‖ ^ 2 * (‖z a‖ ^ 2 / c a) := by
  unfold wNorm
  have hS : 0 ≤ ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖z a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.rpow_neg_one]
  have hca := (hc a).ne'
  field_simp

/-- The order-zero initial ratio on a pair space after a restart (§18.2 [re:uniform], with (9.16)
at order zero as in §9.1.11 [sc-A17-11]): with the zero coordinate, at a state
with the entry bound (10.26) at `i' ≥ 0`, `𝔪 ≤ e^{i'}`, `β ≤ 1` and regularizer
`κ = e^{6(1+i')}`, the tests `N_j/B, A_j/B ≤ e⁻²` (`j ≥ 1`, where they vanish) and
`F_j/B² ≤ e⁻⁴` hold on `span{e_x, e_y}`. -/
private theorem rsp_init {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (i' : ℝ) (hi : 0 ≤ i')
    (hm : 1 / γ ≤ Real.exp i')
    (hcap : LogCapLe (stateData' H0 E γ (Z, s)) i') (m₀ : ℕ) (x y : Site l) :
    SphereTests (stateData' H0 E γ (Z, s)) (Real.exp (6 * (1 + i'))) 0 m₀
      (fun _ => Real.exp (-2)) (fun _ => Real.exp (-4)) (fun _ => Real.exp (-2))
      (spanOf ![(Pi.single x 1 : Site l → ℂ), Pi.single y 1]) := by
  set d := stateData' H0 E γ (Z, s) with hd
  set κ : ℝ := Real.exp (6 * (1 + i')) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  obtain ⟨-, -, hm0, hβ0, hroot, -⟩ := commOps_root hH hγ hp
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hmass : ∀ a, 0 < d.mass a := sourcesSteps_mass_pos hH hγ hp
  have he2 : 0 < Real.exp (-2) := Real.exp_pos _
  have he4 : 0 < Real.exp (-4) := Real.exp_pos _
  -- the vanishing of the orders `j ≥ 1`
  have hz : ∀ j, 1 ≤ j → ∀ rev (ξ : Site l → ℂ), zj d (lipW d 0) j rev ξ = 0 := by
    intro j hj rev ξ
    funext a
    simp [zj, rsp_gj_zero d j hj rev]
  have hzero4 : wNorm 4 d.mass 0 = 0 := by
    unfold wNorm
    simp
  intro ξ hξ hξ0 rev j hj
  have hB : 0 < srcB d κ ξ := by
    have hR := (srcR_ward hH hγ hp 0 0 false ξ κ hκ0.le).2.1
    have hS : 0 < ∑ a, ‖ξ a‖ ^ 2 := by
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hξ0
      exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 ha) 2) (Finset.single_le_sum
        (f := fun a => ‖ξ a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    unfold srcB
    rw [← hd] at hR
    have := mul_pos hκ0 hS
    linarith
  refine ⟨fun hj1 => ?_, ?_, fun η _ _ hj1 => ?_⟩
  · unfold normN
    rw [hz j hj1]
    simp [sqSum, he2.le]
  · rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      -- `F₀ ≤ max_a(|z_a|²/c_a)·N₀` with `|z_a|²/c_a = |(G'ξ)_a|²/y_a ≤ 2𝔪²e^{3i'}‖ξ‖²`
      set M : Matrix (Site l) (Site l) ℂ := gj d (lipW d 0) 0 rev with hM
      have hG : ∀ a b, ‖d.G a b‖ ≤ Real.exp i' := fun a b =>
        (le_max_right _ _).trans ((le_max_right _ _).trans (hcap a a b))
      have hdm : d.m = 1 / γ := rfl
      have hMK : ∀ a b, ‖M a b‖ ≤ d.m * Real.exp i' := by
        intro a b
        have hm' : 0 ≤ d.m := hm0.le
        cases rev
        · simp only [hM, gj, Function.iterate_zero, id, Bool.false_eq_true, ite_false, gPr,
            Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm']
          exact mul_le_mul_of_nonneg_left (hG a b) hm'
        · simp only [hM, gj, Function.iterate_zero, id, ite_true, gPr, Matrix.conjTranspose_apply,
            Matrix.smul_apply, smul_eq_mul, star_mul', norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg hm']
          exact mul_le_mul_of_nonneg_left (hG b a) hm'
      set X : ℝ := ∑ b, ‖ξ b‖ ^ 2 with hX
      have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hzM : ∀ a, ‖zj d (lipW d 0) 0 rev ξ a‖ ^ 2 = d.h * d.y a * ‖(M *ᵥ ξ) a‖ ^ 2 := by
        intro a
        have hh : 0 ≤ d.h := div_nonneg hβ0.le hm0.le
        simp only [zj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (mul_nonneg hh (hy a).le), hM]
      have hper : ∀ a, ‖zj d (lipW d 0) 0 rev ξ a‖ ^ 2 / d.mass a ≤
          2 * Real.exp (5 * i') * X := by
        intro a
        have hh : 0 < d.h := div_pos hβ0 hm0
        have e1 : ‖zj d (lipW d 0) 0 rev ξ a‖ ^ 2 / d.mass a = ‖(M *ᵥ ξ) a‖ ^ 2 / d.y a := by
          rw [hzM a]
          unfold RespData.mass
          field_simp
        rw [e1]
        have hE := rsp_pair_entry x y ξ hξ M _ hMK a
        have hyi : 1 / d.y a ≤ Real.exp i' := by
          have := (le_max_left _ _).trans ((le_max_right _ _).trans (hcap a a a))
          have h2 : ‖d.ν a‖ + 1 / d.y a ≤ Real.exp i' := this
          linarith [norm_nonneg (d.ν a)]
        have hmK : (d.m * Real.exp i') ^ 2 ≤ Real.exp i' ^ 2 * Real.exp i' ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0.le (hdm ▸ hm) 2)
            (sq_nonneg _)
        have e5 : Real.exp (5 * i') = Real.exp i' ^ 2 * Real.exp i' ^ 2 * Real.exp i' := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [div_eq_mul_one_div]
        calc ‖(M *ᵥ ξ) a‖ ^ 2 * (1 / d.y a) ≤ (2 * (d.m * Real.exp i') ^ 2 * X) * Real.exp i' :=
              mul_le_mul hE hyi (one_div_pos.2 (hy a)).le (by positivity)
          _ ≤ (2 * (Real.exp i' ^ 2 * Real.exp i' ^ 2) * X) * Real.exp i' := by gcongr
          _ = 2 * Real.exp (5 * i') * X := by rw [e5]; ring
      have hF0 : wNorm 4 d.mass (zj d (lipW d 0) 0 rev ξ) ^ 4 ≤
          2 * Real.exp (5 * i') * X * sqSum (zj d (lipW d 0) 0 rev ξ) := by
        rw [rsp_wNorm4 _ _ hmass, sqSum, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [mul_comm (2 * Real.exp (5 * i') * X)]
        exact mul_le_mul_of_nonneg_left (hper a) (sq_nonneg _)
      have hN : sqSum (zj d (lipW d 0) 0 rev ξ) ≤ srcB d κ ξ := by
        have h := (srcR_ward hH hγ hp (lipW d 0) 0 rev ξ κ hκ0.le).2.2
        rw [← hd] at h
        unfold normN at h
        rwa [div_le_one hB] at h
      have hXB : X ≤ srcB d κ ξ / κ := by
        rw [le_div_iff₀ hκ0]
        have hR := (srcR_ward hH hγ hp 0 0 false ξ κ hκ0.le).2.1
        rw [← hd] at hR
        unfold srcB
        rw [← hX]
        linarith
      have hsmall : 2 * Real.exp (5 * i') / κ ≤ Real.exp (-4) := by
        rw [div_le_iff₀ hκ0, hκ, ← Real.exp_add]
        have h2 : (2 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ)
          linarith
        calc 2 * Real.exp (5 * i') ≤ Real.exp 2 * Real.exp (5 * i') :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = Real.exp (2 + 5 * i') := by rw [← Real.exp_add]
          _ ≤ Real.exp (-4 + 6 * (1 + i')) := Real.exp_le_exp.2 (by linarith)
      unfold normF
      rw [div_le_iff₀ (by positivity)]
      have hN0 : 0 ≤ sqSum (zj d (lipW d 0) 0 rev ξ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc wNorm 4 d.mass (zj d (lipW d 0) 0 rev ξ) ^ 4
          ≤ 2 * Real.exp (5 * i') * X * sqSum (zj d (lipW d 0) 0 rev ξ) := hF0
        _ ≤ 2 * Real.exp (5 * i') * (srcB d κ ξ / κ) * srcB d κ ξ := by gcongr
        _ = 2 * Real.exp (5 * i') / κ * srcB d κ ξ ^ 2 := by ring
        _ ≤ Real.exp (-4) * srcB d κ ξ ^ 2 :=
            mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
    · unfold normF
      rw [hz j hj1, hzero4]
      simp [he4.le]
  · unfold normA
    rw [rsp_gj_zero d j hj1 rev]
    simp [he2.le]

end Init

section Shift

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The run restarted at the relative node `j'` of §18.2 [re:uniform], with start potential the
frozen potential at `j'`, follows the frozen run from `j'` on wherever it is alive at `j'`. -/
private theorem rsp_shift_st (r : Run l n Ωs) (j' : ℕ) (ω : GridSpace (Site l) n Ωs)
    (h : (r.st ω j').1 = true) (m : ℕ) :
    ({ r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 } : Run l n Ωs).st ω m =
      r.st ω (j' + m) := by
  induction m with
  | zero =>
    simp only [Run.st, frozenSeq, Nat.add_zero]
    exact Prod.ext h.symm rfl
  | succ m ih =>
    simp only [Run.st] at ih ⊢
    rw [show j' + (m + 1) = (j' + m) + 1 by omega]
    simp only [frozenSeq]
    rw [ih, show r.k₀ + j' + m = r.k₀ + (j' + m) by omega]
    rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The node times of the restarted run. -/
private theorem rsp_shift_t (r : Run l n Ωs) (j' m : ℕ) :
    ({ r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 } : Run l n Ωs).t m = r.t (j' + m) := by
  simp only [Run.t]
  rw [Nat.add_assoc]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state data of the restarted run. -/
private theorem rsp_shift_dat (r : Run l n Ωs) (j' : ℕ) (ω : GridSpace (Site l) n Ωs)
    (h : (r.st ω j').1 = true) (m : ℕ) :
    ({ r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 } : Run l n Ωs).dat ω m =
      r.dat ω (j' + m) := by
  simp only [Run.dat]
  rw [rsp_shift_st r j' ω h m, rsp_shift_t r j' m]

/-- The regularizer `e^{6(1+i')}e^{−(s−t)/100}` centred at the restart time `t ≥ 0` is the one
of §9.1.8 with `C_κ = 6` and centre `s̃ = (6i' + t/100)/6.01`. -/
private theorem rsp_kappa_eq (i' t s : ℝ) (ht : 0 ≤ t) :
    kappaReg (6 * (1 + i') / (1 + t)) t s = kappaReg 6 ((6 * i' + t / 100) / (601 / 100)) s := by
  have h : 1 + t ≠ 0 := by positivity
  unfold kappaReg
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem rsp_drawAt (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen run with the history-dependent guard is adapted: the state at relative index `m`
and its alive event are measurable at node `k₀ + m`. -/
private theorem rsp_st_meas (r : Run l n Ωs)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k})
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      rsp_drawAt (r.k₀ + m)
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hH.prodMk hZ) (hguard (r.k₀ + m))
    have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
      (hle _ ih.2).inter (hgd.inter hbox)
    have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
        if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
        else (r.st ω m).2 := by
      funext ω
      exact apply_ite Prod.snd _ _ _
    have halive : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep
      (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ

end Shift

/-- The entry row of the site pairs after a restart (§18.2 [re:uniform], as (9.13)
in §9.1.11 [sc-A17-11]): at elapsed time `a ≥ 0` and a prefix length
`1 ≤ n ≤ 1 + a`, with `U = 𝔪e^{i'+C_X(√(1+n)+n√γ)} + e^{6(1+i')}`, the start bound `𝔪e^{i'}`, twice
the drift `C_AU√γ n`, the threshold `U√(8(C_A+1)(D+4)γnp)` and the grid error `1/N_g ≤ γ` stay
below `e^{6(1+i') + C'(√(1+a) + a√γ)}` with
`C' = log 5 + log(C_A + √(8(C_A+1)(D+4)) + 1) + 3C_X + 1`, for `𝔪 ≤ e^{i'}` and `pγ ≤ 1`. -/
private theorem rsp_rowE {γ i' p a CA D CX Ng U : ℝ} {nn : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hi : 0 ≤ i') (hm : 1 / γ ≤ Real.exp i') (hγp : p * γ ≤ 1) (ha : 0 ≤ a)
    (hn1 : 1 ≤ (nn : ℝ)) (hna : (nn : ℝ) ≤ 1 + a) (hCA : 0 ≤ CA) (hD : 0 < D) (hCX : 0 < CX)
    (hNg : 1 / Ng ≤ γ)
    (hU : U = 1 / γ * Real.exp (i' + CX * (Real.sqrt (1 + nn) + nn * Real.sqrt γ)) +
      Real.exp (6 * (1 + i'))) :
    1 / γ * Real.exp i' + 2 * (CA * U * Real.sqrt γ * nn +
      U * Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p) + 1 / Ng) ≤
    Real.exp (6 * (1 + i') + (Real.log 5 + Real.log (CA + Real.sqrt (8 * (CA + 1) * (D + 4)) + 1) +
      3 * CX + 1) * (Real.sqrt (1 + a) + a * Real.sqrt γ)) := by
  set W : ℝ := Real.sqrt (1 + a) + a * Real.sqrt γ with hW
  set CD : ℝ := Real.sqrt (8 * (CA + 1) * (D + 4)) with hCD
  have hsg0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hsg1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hγ1
  have hsa1 : 1 ≤ Real.sqrt (1 + a) := Real.one_le_sqrt.2 (by linarith)
  have haγ : 0 ≤ a * Real.sqrt γ := mul_nonneg ha hsg0
  have hW1 : 1 ≤ W := by rw [hW]; linarith
  have hW0 : 0 ≤ W := by linarith
  have hCD0 : 0 ≤ CD := Real.sqrt_nonneg _
  -- the prefix in terms of `W`
  have hnγ : (nn : ℝ) * Real.sqrt γ ≤ W := by
    have h1 : (nn : ℝ) * Real.sqrt γ ≤ (1 + a) * Real.sqrt γ :=
      mul_le_mul_of_nonneg_right hna hsg0
    have h2 : (1 + a) * Real.sqrt γ = Real.sqrt γ + a * Real.sqrt γ := by ring
    rw [hW]
    linarith
  have hsn : Real.sqrt (1 + nn) ≤ 2 * W := by
    refine (Real.sqrt_le_left (by linarith)).2 ?_
    have h1 : 1 + a ≤ Real.sqrt (1 + a) ^ 2 := by rw [Real.sq_sqrt (by linarith)]
    have h2 : Real.sqrt (1 + a) ≤ W := by rw [hW]; linarith
    have h3 : Real.sqrt (1 + a) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    nlinarith
  have hsnn : Real.sqrt nn ≤ W := by
    have h1 : Real.sqrt nn ≤ Real.sqrt (1 + a) := Real.sqrt_le_sqrt hna
    rw [hW]
    linarith
  -- `U ≤ 2e^{6(1+i') + 3C_XW}`
  set E6 : ℝ := Real.exp (6 * (1 + i') + 3 * CX * W) with hE6
  have hU1 : 1 / γ * Real.exp (i' + CX * (Real.sqrt (1 + nn) + nn * Real.sqrt γ)) ≤ E6 := by
    calc 1 / γ * Real.exp (i' + CX * (Real.sqrt (1 + nn) + nn * Real.sqrt γ)) ≤
        Real.exp i' * Real.exp (i' + CX * (Real.sqrt (1 + nn) + nn * Real.sqrt γ)) :=
          mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      _ = Real.exp (2 * i' + CX * (Real.sqrt (1 + nn) + nn * Real.sqrt γ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ E6 := by
          refine Real.exp_le_exp.2 ?_
          have : CX * (Real.sqrt (1 + nn) + nn * Real.sqrt γ) ≤ CX * (3 * W) :=
            mul_le_mul_of_nonneg_left (by linarith) hCX.le
          linarith
  have hU2 : Real.exp (6 * (1 + i')) ≤ E6 := Real.exp_le_exp.2 (by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hCX.le) hW0
    linarith)
  have hUle : U ≤ 2 * E6 := by rw [hU]; linarith
  have hUge : 1 ≤ U := by
    have h1 : 0 ≤ 1 / γ * Real.exp (i' + CX * (Real.sqrt (1 + nn) + nn * Real.sqrt γ)) := by
      positivity
    have h2 : 1 ≤ Real.exp (6 * (1 + i')) := Real.one_le_exp (by linarith)
    rw [hU]
    linarith
  -- the bracket `≤ U(C_A + C_D + 1)W`
  have hb1 : CA * U * Real.sqrt γ * nn ≤ U * (CA * W) := by
    have : CA * U * Real.sqrt γ * nn = U * (CA * ((nn : ℝ) * Real.sqrt γ)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnγ hCA) (by linarith)
  have hb2 : Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p) ≤ CD * W := by
    have e : 8 * (CA + 1) * (D + 4) * γ * nn * p = (8 * (CA + 1) * (D + 4)) * (nn * (p * γ)) := by
      ring
    rw [e, Real.sqrt_mul (show (0 : ℝ) ≤ 8 * (CA + 1) * (D + 4) by positivity) (nn * (p * γ)),
      Real.sqrt_mul (show (0 : ℝ) ≤ nn by positivity) (p * γ), ← hCD]
    have h1 : Real.sqrt (p * γ) ≤ 1 := Real.sqrt_le_one.2 hγp
    have h2 : Real.sqrt nn * Real.sqrt (p * γ) ≤ W := by
      calc Real.sqrt nn * Real.sqrt (p * γ) ≤ Real.sqrt nn * 1 :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ ≤ W := by linarith
    exact mul_le_mul_of_nonneg_left h2 hCD0
  have hb3 : 1 / Ng ≤ U * W := by
    have := mul_le_mul hUge hW1 zero_le_one (by linarith)
    linarith
  have hbr : CA * U * Real.sqrt γ * nn + U * Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p) +
      1 / Ng ≤ U * ((CA + CD + 1) * W) := by
    have := mul_le_mul_of_nonneg_left hb2 (show (0 : ℝ) ≤ U by linarith)
    nlinarith
  -- the total `≤ 5E₆(C_A + C_D + 1)W`
  set Q : ℝ := (CA + CD + 1) * W with hQ
  have hQ1 : 1 ≤ Q := by
    have := mul_le_mul (show (1 : ℝ) ≤ CA + CD + 1 by linarith) hW1 zero_le_one (by linarith)
    rw [hQ]
    linarith
  have hst : 1 / γ * Real.exp i' ≤ E6 * Q := by
    have h1 : 1 / γ * Real.exp i' ≤ Real.exp (2 * i') := by
      calc 1 / γ * Real.exp i' ≤ Real.exp i' * Real.exp i' :=
            mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
        _ = Real.exp (2 * i') := by rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (2 * i') ≤ E6 := Real.exp_le_exp.2 (by
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hCX.le) hW0
      linarith)
    have h3 : E6 ≤ E6 * Q := le_mul_of_one_le_right (Real.exp_pos _).le hQ1
    linarith
  have htot : 1 / γ * Real.exp i' + 2 * (CA * U * Real.sqrt γ * nn +
      U * Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p) + 1 / Ng) ≤ 5 * E6 * Q := by
    have h1 : U * Q ≤ 2 * E6 * Q := mul_le_mul_of_nonneg_right hUle (by linarith)
    nlinarith
  -- the logarithm
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlogC : 0 ≤ Real.log (CA + CD + 1) := Real.log_nonneg (by linarith)
  have hlogW : Real.log W ≤ W := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have e5 : 5 * E6 * Q = Real.exp (Real.log 5 + (6 * (1 + i') + 3 * CX * W) +
      Real.log (CA + CD + 1) + Real.log W) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
      Real.exp_log (by linarith), Real.exp_log (by linarith), hQ, hE6]
    ring
  rw [e5] at htot
  refine htot.trans (Real.exp_le_exp.2 ?_)
  have h1 : Real.log 5 ≤ Real.log 5 * W := le_mul_of_one_le_right hlog5 hW1
  have h2 : Real.log (CA + CD + 1) ≤ Real.log (CA + CD + 1) * W :=
    le_mul_of_one_le_right hlogC hW1
  nlinarith

/-- The field row of the site pairs after a restart (§18.2 [re:uniform]): under the restarted
envelope (10.26) at level `i' + C_XW`, `W = √(1+a) + a√γ`, with field excess
`C_X(1 + log(2+a))`, `‖ν‖ + 1/y ≤ e^{35(1+i') + C_X'(W + log(2+a))}` for `C_X' ≥ 2C_X`. -/
private theorem rsp_rowFd {i' a γ CX CXp nu yi : ℝ} (hi : 0 ≤ i') (ha : 0 ≤ a)
    (hCX : 0 < CX) (hCXp : 2 * CX ≤ CXp)
    (hnu : nu ≤ Real.exp (i' + CX * (Real.sqrt (1 + a) + a * Real.sqrt γ) +
      CX * (1 + Real.log (2 + a))))
    (hyi : yi ≤ Real.exp (i' + CX * (Real.sqrt (1 + a) + a * Real.sqrt γ))) :
    nu + yi ≤ Real.exp (35 * (1 + i') + CXp * (Real.sqrt (1 + a) + a * Real.sqrt γ +
      Real.log (2 + a))) := by
  set W : ℝ := Real.sqrt (1 + a) + a * Real.sqrt γ with hW
  have hsa1 : 1 ≤ Real.sqrt (1 + a) := Real.one_le_sqrt.2 (by linarith)
  have hW1 : 1 ≤ W := by
    have := mul_nonneg ha (Real.sqrt_nonneg γ)
    rw [hW]
    linarith
  have hL : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ CX * (1 + Real.log (2 + a)) := by positivity
  have h1 : yi ≤ Real.exp (i' + CX * W + CX * (1 + Real.log (2 + a))) :=
    hyi.trans (Real.exp_le_exp.2 (by linarith))
  have h2 : nu + yi ≤ Real.exp (Real.log 2 + (i' + CX * W + CX * (1 + Real.log (2 + a)))) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    linarith
  refine h2.trans (Real.exp_le_exp.2 ?_)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h3 : CX ≤ CX * W := le_mul_of_one_le_right hCX.le hW1
  have h4 : 2 * CX * W ≤ CXp * W := mul_le_mul_of_nonneg_right hCXp (by linarith)
  have h5 : CX * Real.log (2 + a) ≤ CXp * Real.log (2 + a) :=
    mul_le_mul_of_nonneg_right (by linarith) hL
  nlinarith


section Close

variable {l : ℕ} [NeZero l]

/-- The entry `M_xy` is the pairing `e_x*Me_y`. -/
private theorem rsp_entry (M : Matrix (Site l) (Site l) ℂ) (x y : Site l) :
    star (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (M *ᵥ Pi.single y 1) = M x y := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `‖e_x‖₂² = 1`. -/
private theorem rsp_unit_sq (x : Site l) : ∑ a, ‖(Pi.single x 1 : Site l → ℂ) a‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- On the domain, `B_s(e_x) = 𝔪 y_x + κ` (the root equation `ν = diag G`). -/
private theorem rsp_srcB_unit {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (κ : ℝ) (x : Site l) :
    srcB (stateData' H0 E γ (Z, s)) κ (Pi.single x 1) =
      (stateData' H0 E γ (Z, s)).m * (stateData' H0 E γ (Z, s)).y x + κ := by
  obtain ⟨-, -, -, -, hroot, hG⟩ := commOps_root hH hγ hp
  have hν : (stateData' H0 E γ (Z, s)).ν x = (stateData' H0 E γ (Z, s)).G x x := by
    rw [hG]
    exact hroot.2.1 x
  unfold srcB srcR
  rw [rsp_entry, rsp_unit_sq, mul_one]
  unfold gPr RespData.y
  rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hν]

/-- The count of §9.1.11 for `V ≥ 4`: the envelope at `V^{−D−1}` and `4MV²` oscillation tests of
probability at most `2e^{−(D+4)(1 + log V)}` each, `M ≤ 2 + log V`, give at most `V^{−D}`. -/
private theorem rsp_count (V D : ℝ) (M : ℕ) (hV : 4 ≤ V) (hD : 0 < D)
    (hM : (M : ℝ) ≤ 2 + Real.log V) :
    V ^ (-(D + 1)) + (M * V * V * 2) * (2 * Real.exp (-((D + 4) * (1 + Real.log V)))) ≤
      V ^ (-D) := by
  have hV0 : 0 < V := by linarith
  set L := Real.log V with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLV : L ≤ V - 1 := Real.log_le_sub_one_of_pos hV0
  set x : ℝ := V ^ (-D) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hV0 _
  set w : ℝ := Real.exp (-L) with hw
  have hwV : w * V = 1 := by
    rw [hw, Real.exp_neg, hL, Real.exp_log hV0, inv_mul_cancel₀ hV0.ne']
  have hw0 : 0 < w := Real.exp_pos _
  have e1 : V ^ (-(D + 1)) = x * w := by
    rw [hx, Real.rpow_def_of_pos hV0, Real.rpow_def_of_pos hV0, hw, ← Real.exp_add, hL]
    ring_nf
  have he4 : Real.exp (-(D + 4)) ≤ 1 / 5 := by
    have h1 := Real.add_one_le_exp 4
    have h2 : Real.exp (-(D + 4)) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg 4] at h2
    have h3 : (Real.exp 4)⁻¹ ≤ 1 / 5 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have e2 : Real.exp (-((D + 4) * (1 + L))) = x * w ^ 4 * Real.exp (-(D + 4)) := by
    rw [hx, Real.rpow_def_of_pos hV0, hw, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
      hL]
    congr 1
    push_cast
    ring
  have hVw : V * V * w ^ 4 = w ^ 2 := by
    calc V * V * w ^ 4 = (w * V) ^ 2 * w ^ 2 := by ring
      _ = w ^ 2 := by rw [hwV]; ring
  have e3 : ((M : ℝ) * V * V * 2) * (2 * (x * w ^ 4 * Real.exp (-(D + 4)))) =
      x * (4 * (Real.exp (-(D + 4)) * ((M : ℝ) * w ^ 2))) := by
    linear_combination (4 * (M : ℝ) * x * Real.exp (-(D + 4))) * hVw
  have hw4 : w ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hV hw0.le
    linarith
  have hMw : (M : ℝ) * w ^ 2 ≤ 5 / 16 := by
    have h1 : (M : ℝ) ≤ 1 + V := by linarith
    have h2 : (M : ℝ) * w ^ 2 ≤ (1 + V) * w ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg w)
    have h3 : (1 + V) * w ^ 2 = w ^ 2 + w := by
      calc (1 + V) * w ^ 2 = w ^ 2 + (w * V) * w := by ring
        _ = w ^ 2 + w := by rw [hwV, one_mul]
    have h4 : w ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hw0.le hw4 2
    linarith
  have h5 : Real.exp (-(D + 4)) * ((M : ℝ) * w ^ 2) ≤ 1 / 5 * (5 / 16) :=
    mul_le_mul he4 hMw (by positivity) (by norm_num)
  rw [e1, e2, e3, ← mul_add]
  have h6 : w + 4 * (Real.exp (-(D + 4)) * ((M : ℝ) * w ^ 2)) ≤ 1 := by linarith
  calc x * (w + 4 * (Real.exp (-(D + 4)) * ((M : ℝ) * w ^ 2))) ≤ x * 1 :=
        mul_le_mul_of_nonneg_left h6 hx0.le
    _ = x := mul_one x

/-- The exponent of one oscillation test of §9.1.11 on a prefix of length `n ≥ 1`, with drift
constant `C_AU`, bracket constant `C_AU²`, `U ≥ 1`, `1/N_g ≤ γ` and the threshold
`λ = U√(8(C_A+1)(D+4)γnp)`, is at least `(D + 4)p`. -/
private theorem rsp_testExp {γ CA U D p Ng nn : ℝ} (hγ : 0 < γ) (hCA : 0 ≤ CA) (hU : 1 ≤ U)
    (hD : 0 < D) (hp : 1 ≤ p) (hn : 1 ≤ nn) (hNg : 1 / Ng ≤ γ) (hNg0 : 0 < Ng) :
    -((U * Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p)) ^ 2) /
      (4 * (CA * U ^ 2 * γ * (nn + 1) + 1 / Ng)) ≤ -((D + 4) * p) := by
  set Q : ℝ := U ^ 2 * γ with hQ
  have hU2 : 1 ≤ U ^ 2 := one_le_pow₀ hU
  have hQ0 : 0 ≤ Q := by positivity
  have hQ1 : γ ≤ Q := by
    have := mul_le_mul_of_nonneg_right hU2 hγ.le
    rw [hQ]
    linarith
  have hden0 : 0 < 4 * (CA * U ^ 2 * γ * (nn + 1) + 1 / Ng) := by
    have := one_div_pos.2 hNg0
    positivity
  have hden : 4 * (CA * U ^ 2 * γ * (nn + 1) + 1 / Ng) ≤ 8 * (CA + 1) * nn * Q := by
    have h1 : CA * U ^ 2 * γ * (nn + 1) = CA * Q * (nn + 1) := by rw [hQ]; ring
    have h2 : CA * Q * (nn + 1) ≤ CA * Q * (2 * nn) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCA hQ0)
    have h3 : Q * 1 ≤ Q * (2 * nn) := mul_le_mul_of_nonneg_left (by linarith) hQ0
    rw [h1]
    linarith
  have hlam2 : (U * Real.sqrt (8 * (CA + 1) * (D + 4) * γ * nn * p)) ^ 2 =
      8 * (CA + 1) * nn * Q * ((D + 4) * p) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hQ]
    ring
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden0, hlam2]
  have hDp : 0 ≤ (D + 4) * p := by positivity
  calc (D + 4) * p * (4 * (CA * U ^ 2 * γ * (nn + 1) + 1 / Ng)) ≤
      (D + 4) * p * (8 * (CA + 1) * nn * Q) := mul_le_mul_of_nonneg_left hden hDp
    _ = 8 * (CA + 1) * nn * Q * ((D + 4) * p) := by ring

/-- The order-zero source bound with constant `C₀` gives `F₀/B² ≤ C₀⁴` (§9.1.11). -/
private theorem rsp_normF_le (d : RespData l) (κ C0 : ℝ) (φ : Site l → ℝ)
    (V : Submodule ℂ (Site l → ℂ)) (h : SourceBounds d κ φ 0 (fun _ => C0) V)
    (hc : ∀ a, 0 ≤ d.mass a) (ξ : Site l → ℂ) (hξ : ξ ∈ V) (hB : 0 < srcB d κ ξ) (rev : Bool) :
    normF d κ φ 0 rev ξ ≤ C0 ^ 4 := by
  have h0 := (h ξ hξ rev).1 0 le_rfl
  have hW : 0 ≤ wNorm 4 d.mass (zj d (lipW d φ) 0 rev ξ) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
      (by positivity)) _
  have hW' : wNorm 4 d.mass (zj d (lipW d φ) 0 rev ξ) ≤ C0 * Real.sqrt (srcB d κ ξ) := by
    have := Real.sqrt_nonneg (sqSum (zj d (lipW d φ) 0 rev ξ))
    linarith
  have h4 := pow_le_pow_left₀ hW hW' 4
  have e : (C0 * Real.sqrt (srcB d κ ξ)) ^ 4 = C0 ^ 4 * srcB d κ ξ ^ 2 := by
    rw [mul_pow, show Real.sqrt (srcB d κ ξ) ^ 4 = (Real.sqrt (srcB d κ ξ) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hB.le]
  unfold normF
  rw [div_le_iff₀ (by positivity)]
  linarith

omit [NeZero l] in
/-- The real part is at most the modulus. -/
private theorem rsp_re_le (a b : ℝ) : |a| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  have := Complex.abs_re_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
  simpa using this

omit [NeZero l] in
/-- The union bound over a finite family with a common conditional bound `c`. -/
private theorem rsp_union {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] (μ : Measure Ω)
    (S : X → Set Ω) (B : Set Ω) (c : ℝ) (h : ∀ x, μ (S x) ≤ ENNReal.ofReal c * μ B) :
    μ (⋃ x, S x) ≤ ENNReal.ofReal (Fintype.card X * c) * μ B := by
  refine (measure_iUnion_fintype_le μ S).trans ((Finset.sum_le_sum fun x _ => h x).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

omit [NeZero l] in
/-- The zero coordinate is 1-Lipschitz. -/
private theorem rsp_lip_zero : IsLip (0 : Site l → ℝ) := fun x y => by simp

end Close

/-- A failure event whose part in `A` lies in the union of two events that fail with probability
`V^{−D−1}` fails with probability `V^{−D}` (`V = l²`; for `l = 1` the bound is trivial). -/
private theorem rsp_condFail_union {Ω : Type*} [MeasurableSpace Ω] (l : ℕ) [NeZero l]
    (μ : Measure Ω) (A bad loc src : Set Ω) (D : ℝ) (hsub : A ∩ bad ⊆ loc ∪ src)
    (h1 : CondFail l μ A loc (D + 1)) (h2 : CondFail l μ A src (D + 1)) :
    CondFail l μ A bad D := by
  unfold CondFail at *
  rcases Nat.lt_or_ge l 2 with hl | hl
  · have hl1 : l = 1 := by
      have := NeZero.pos l
      omega
    subst hl1
    simp only [Nat.cast_one, one_pow, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    exact measure_mono Set.inter_subset_left
  · have h2l : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have hV : (4 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
    have key : 2 * ((l : ℝ) ^ 2) ^ (-(D + 1)) ≤ ((l : ℝ) ^ 2) ^ (-D) := by
      have e : ((l : ℝ) ^ 2) ^ (-(D + 1)) = ((l : ℝ) ^ 2) ^ (-D) * ((l : ℝ) ^ 2)⁻¹ := by
        rw [neg_add, Real.rpow_add hV0, Real.rpow_neg_one]
      have hpos : 0 < ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_pos_of_pos hV0 _
      have hi : ((l : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ hV0 (by norm_num)]
        linarith
      rw [e]
      nlinarith
    calc μ (A ∩ bad) ≤ μ (A ∩ loc ∪ A ∩ src) := by
          refine measure_mono fun ω hω => ?_
          rcases hsub hω with h | h
          · exact Or.inl ⟨hω.1, h⟩
          · exact Or.inr ⟨hω.1, h⟩
      _ ≤ μ (A ∩ loc) + μ (A ∩ src) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * μ A +
          ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * μ A := add_le_add h1 h2
      _ = (ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) +
          ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1)))) * μ A := (add_mul _ _ _).symm
      _ ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * μ A := by
          refine mul_le_mul' ?_ le_rfl
          have hx : 0 ≤ ((l : ℝ) ^ 2) ^ (-(D + 1)) := (Real.rpow_pos_of_pos hV0 _).le
          rw [← ENNReal.ofReal_add hx hx]
          exact ENNReal.ofReal_le_ofReal (by linarith)

set_option maxHeartbeats 1000000 in
-- the tests of both parts of every entry are applied in one context
/-- The localized site pairs after a restart at the start node (§18.2 [re:uniform], with the
oscillation tests of §9.1.11 [sc-A17-11] for (9.13)): with the regularizer
`κ_s = e^{6(1+i')}e^{−(s−t₀)/100}`, the entry bound (10.26) at `i'` at the start node,
`log 𝔪 ≤ i'`, `pγ ≤ 1`, and the comparisons, the matrix bounds and the restarted envelope along the
run, at every node before the stop before which the order-zero sources of the pair spaces hold
with constant `C₀`, the logarithmic cap is at most `35(1 + i') + C_X'(√(1+a) + a√γ + log(2+a))`,
`a = t − t₀`, outside probability `V^{−D}`. -/
private theorem rsp_loc (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D CX C0 : ℝ) (hD : 0 < D) (hCX : 0 < CX) :
    ∀ κm κp : ℝ, 0 < κm → κm ≤ κp → ∀ (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    3 ≤ sc.k → ∃ CXp : ℝ, 0 < CXp ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i' Cκ : ℝ) (Gs : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      RunHyps r gp aH Ng N0 AF D → pVol l * r.γ ≤ 1 → r.IsStop τ → r.AliveBefore τ →
      Real.log (1 / r.γ) ≤ i' → Cκ * (1 + r.t 0) = 6 * (1 + i') →
      MeasurableSet[gridPast r.k₀] A → (∀ ω ∈ A, 0 < τ ω ∧ LogCapLe (r.dat ω 0) i') →
      (∀ ω j, j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        MatrixBounds sc (r.dat ω j) (r.t j) (Gs j) ∧
        EnvLe (r.dat ω j) (i' + CX * (Real.sqrt (1 + (r.t j - r.t 0)) +
          (r.t j - r.t 0) * Real.sqrt r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t 0))))) →
      CondFail l (gridMeasure P) A {ω | ∃ j < τ ω,
        (∀ j'' < j, ∀ x y : Site l, SourceBounds (r.dat ω j'') (kappaReg Cκ (r.t 0) (r.t j'')) 0 0
          (fun _ => C0) (spanOf ![Pi.single x 1, Pi.single y 1])) ∧
        ¬ LogCapLe (r.dat ω j) (35 * (1 + i') + CXp * (Real.sqrt (1 + (r.t j - r.t 0)) +
          (r.t j - r.t 0) * Real.sqrt r.γ + Real.log (2 + (r.t j - r.t 0))))} D := by
  intro κm κp hκm hκp sc δ Amin hv hk
  have hq0 : 0 ≤ gp.q := hgp.1.le
  have hq1 : gp.q < 1 := hgp.2.1
  -- (9.16) at `j = 0` for `G'_{xy}`, with `N₀/B ≤ 1` and `F₀/B² ≤ C₀⁴`
  obtain ⟨CA, hCA, HA⟩ := flow_Adrift gp 0 (fun _ => 1) (fun _ => C0 ^ 4) sc δ Amin κm κp hv hq0
    hq1 hκm hκp (by omega)
  -- the caps of the pairings and the oscillation test
  obtain ⟨cP, hcP, aP0, aP2, CP, HCP⟩ := derivCaps_srcR' gp.q ⟨hq0, hq1⟩ aH
  obtain ⟨AF2, HAF2⟩ := flow_derivCap gp aH cP aP0 aP2 CP hcP
  obtain ⟨AF3, HAF3⟩ := flow_srcOsc D hD
  set CD : ℝ := Real.sqrt (8 * (CA + 1) * (D + 4)) with hCD
  set C' : ℝ := Real.log 5 + Real.log (CA + CD + 1) + 3 * CX + 1 with hC'
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlogC : 0 ≤ Real.log (CA + CD + 1) :=
    Real.log_nonneg (by have := Real.sqrt_nonneg (8 * (CA + 1) * (D + 4)); linarith)
  have hC'0 : 0 < C' := by rw [hC']; linarith
  refine ⟨C' + 2 * CX, by linarith, max (max AF2 AF3) 0, ?_⟩
  intro AF hAF
  have hAF2 : AF2 ≤ AF := (le_max_left _ _).trans ((le_max_left _ _).trans hAF)
  have hAF3 : AF3 ≤ AF := (le_max_right _ _).trans ((le_max_left _ _).trans hAF)
  obtain ⟨N2, HN2⟩ := HAF2 AF hAF2
  obtain ⟨N3, HN3⟩ := HAF3 AF hAF3
  refine ⟨max N2 N3, ?_⟩
  intro l _ n Ωs _ P _ r Ng i' Cκ Gs τ A hRH hpγ hτ halive hlogi hCκ hA hstart hnode
  obtain ⟨hgpr, hbase, hz, hBM, hsz, hE, hTp⟩ := hRH
  obtain ⟨hγ0, hγ1, hγV, hN0, hlV, hmesh, hx1, htr, hx2⟩ := hsz
  have hsz' : ∀ N, N ≤ max N2 N3 → GridSizes l r.γ r.g Ng r.x N AF D :=
    fun N hN => ⟨hγ0, hγ1, hγV, hN.trans hN0, hlV, hmesh, hx1, htr, hx2⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hm1 : 1 ≤ 1 / r.γ := by rw [le_div_iff₀ hγ0]; linarith
  have hi0 : 0 ≤ i' := (Real.log_nonneg hm1).trans hlogi
  have hmi : 1 / r.γ ≤ Real.exp i' := by
    rw [← Real.exp_log (one_div_pos.2 hγ0)]
    exact Real.exp_le_exp.2 hlogi
  set t0 : ℝ := r.t 0 with ht0
  -- the node facts before `τ`
  have hnodeF : ∀ ω j, j < τ ω → RealSym (r.H0 ω) ∧
      ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
      RespGuard (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) gp.q gp.J gp.Ac gp.KV gp.K40
        40 := by
    intro ω j hj
    have hg := (halive ω j hj).2
    simp only [Run.guard, respGuardSet', hgpr, Set.mem_ofPred_eq] at hg
    exact ⟨hbase.2 ω, hg.1, hg.2.1⟩
  -- the pair stops (`flow_pairStop`), one per bound `U`
  set σ : ℝ → GridSpace (Site l) n Ωs → ℕ := fun U => firstBad (pairStopBad r τ Cκ C0 U)
    (n - r.k₀) with hσdef
  have hk0n : r.k₀ ≤ n := by
    have hne : Nonempty (GridSpace (Site l) n Ωs) :=
      ⟨(fun k => (nonempty_of_isProbabilityMeasure (P k)).some, 0, 0)⟩
    have := hτ.2 hne.some
    omega
  have hσstop : ∀ U, r.IsStop (σ U) := fun U =>
    flow_pairStop l r τ Cκ C0 U (n - r.k₀) hγ0 hbase hz hτ (by omega)
  have hσgood : ∀ U ω j', j' < σ U ω → j' < τ ω ∧
      (∀ x y : Site l, SourceBounds (r.dat ω j') (kappaReg Cκ (r.t 0) (r.t j')) 0 0 (fun _ => C0)
        (spanOf ![Pi.single x 1, Pi.single y 1])) ∧
      ∀ x : Site l, srcB (r.dat ω j') (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x 1) ≤ U := by
    intro U ω j' hj'
    have h := (sourcesSteps_lt_firstBad _ _ ω j' hj').2
    refine ⟨not_le.1 fun h' => h (Or.inl h'), ?_⟩
    by_contra hc
    exact h (Or.inr hc)
  have hσalive : ∀ U, r.AliveBefore (σ U) := fun U ω j' hj' =>
    halive ω j' (hσgood U ω j' hj').1
  -- the oscillation tests of both parts of `G'_{xy}` on the prefix `[t₀, t₀ + L]`
  have hosc : ∀ (U L lam : ℝ) (im : Bool) (x y : Site l), 0 < U → 0 < L → 0 < lam →
      gridMeasure P (A ∩ {ω | (Pi.single x 1 : Site l → ℂ) ≠ 0 ∧
          (Pi.single y 1 : Site l → ℂ) ≠ 0 ∧ ∃ j' ≤ σ U ω, r.k₀ ≤ r.k₀ + j' ∧
          r.t j' ≤ gridTime r.g r.k₀ + L ∧ (r.st ω j').1 = true ∧
          CA * U * Real.sqrt r.γ * (r.t j' - gridTime r.g r.k₀) + lam + 1 / Ng <
            |pairVar (r.dat ω j') im (Pi.single x 1) (Pi.single y 1) -
              pairVar (r.dat ω (r.k₀ - r.k₀)) im (Pi.single x 1) (Pi.single y 1)|}) ≤
        ENNReal.ofReal (2 * Real.exp (-(lam ^ 2) /
          (4 * (CA * U ^ 2 * r.γ * (L + 1) + 1 / Ng)))) * gridMeasure P A := by
    intro U L lam im x y hU hL hlam
    have hex : ∑ a, ‖(Pi.single x 1 : Site l → ℂ) a‖ ^ 2 ≤ (l : ℝ) ^ 2 := by
      rw [rsp_unit_sq]
      exact hl1
    have hey : ∑ a, ‖(Pi.single y 1 : Site l → ℂ) a‖ ^ 2 ≤ (l : ℝ) ^ 2 := by
      rw [rsp_unit_sq]
      exact hl1
    refine HN3 l n Ωs P r Ng (CA * U) (CA * U ^ 2) lam L im (σ U) r.k₀ A
      (dim := 0) (fun _ => 0) (fun _ => (Pi.single x 1, Pi.single y 1)) _
      (hsz' N3 (le_max_right _ _)) hTp hbase hz (hσstop U) (hσalive U)
      le_rfl hA measurable_const measurable_const (fun ω => rfl) (by positivity) hlam hL
      (fun ω _ _ _ => ⟨hex, hey⟩)
      (fun η ξ hη hξ => HN2 l n Ωs r Ng D _
        (hsz' N2 (le_max_left _ _)) hgpr hBM hTp
        fun H0 s Z hB hs0 hsp hcap =>
          HCP l H0 r.E r.γ ((l : ℝ) ^ 2) s Z hB hE hγ0 hγ1 hl1 hγV le_rfl hs0 hsp hcap im η ξ hη
            hξ) ?_
    intro ω j' hj' _ _ hx hy
    obtain ⟨hτj, hSB, hUb⟩ := hσgood U ω j' hj'
    obtain ⟨hsym, hdom, hg⟩ := hnodeF ω j' hτj
    obtain ⟨hcomp, hmb, -⟩ := hnode ω j' hτj
    have hκ := sourcesSteps_kappa_pos Cκ (r.t 0) (r.t j')
    have hR : ∀ v, 0 ≤ srcR (r.dat ω j') v := fun v =>
      (srcR_ward hsym hγ0 hdom 0 0 false v 1 zero_le_one).2.1
    have hBpos : ∀ v : Site l → ℂ, v ≠ 0 →
        0 < srcB (r.dat ω j') (kappaReg Cκ (r.t 0) (r.t j')) v := fun v hv => by
      have hS : 0 < ∑ a, ‖v a‖ ^ 2 := by
        obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
        exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 ha) 2) (Finset.single_le_sum
          (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
      exact add_pos_of_nonneg_of_pos (hR v) (mul_pos hκ hS)
    have hmem : ∀ z ∈ ({Pi.single x 1, Pi.single y 1} : Set (Site l → ℂ)),
        z ∈ spanOf ![(Pi.single x 1 : Site l → ℂ), Pi.single y 1] := by
      intro z hz
      rcases hz with hz | hz
      · subst hz
        exact Submodule.subset_span ⟨0, rfl⟩
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Submodule.subset_span ⟨1, rfl⟩
    obtain ⟨h1, h2⟩ := HA l (r.H0 ω) r.E r.γ (r.t j') (kappaReg Cκ (r.t 0) (r.t j'))
      (r.st ω j').2 0 false (Pi.single x 1) (Pi.single y 1) (Gs j') hsym hE hγ0 hγ1
      (sourcesSteps_time_nonneg _ _) hκ hx hy rsp_lip_zero hdom hg hcomp hmb
      (fun d' hd' rev' v hv => by
        have hd0 : d' = 0 := Nat.le_zero.1 hd'
        subst hd0
        have hv0 : v ≠ 0 := by
          rcases hv with hv | hv
          · rw [hv]
            exact hx
          · rw [Set.mem_singleton_iff.1 hv]
            exact hy
        have hN := (srcR_ward hsym hγ0 hdom (lipW (r.dat ω j') 0) 0 rev' v
          (kappaReg Cκ (r.t 0) (r.t j')) hκ.le).2.2
        have hF := rsp_normF_le (r.dat ω j') (kappaReg Cκ (r.t 0) (r.t j')) C0 0 _ (hSB x y)
          (fun a => (sourcesSteps_mass_pos hsym hγ0 hdom a).le) v (hmem v hv) (hBpos v hv0) rev'
        exact ⟨hN, hF⟩)
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at h1 h2
    have hBx := hUb x
    have hBy := hUb y
    have hBB2 : srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x 1) *
        srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single y 1) ≤ U ^ 2 := by
      rw [sq]
      exact mul_le_mul hBx hBy (hBpos _ hy).le hU.le
    have hBB : Real.sqrt (srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x 1) *
        srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single y 1)) ≤ U :=
      (Real.sqrt_le_sqrt hBB2).trans_eq (Real.sqrt_sq hU.le)
    have hsq := Real.sqrt_nonneg r.γ
    have hb1 := sourcesSteps_bracket_nonneg (r.H0 ω) r.E r.γ
      (fun d => (star (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (gj d (lipW d 0) 0 false).mulVec
        (Pi.single y 1)).re) (r.st ω j').2 (r.t j') hγ0.le
    have hb2 := sourcesSteps_bracket_nonneg (r.H0 ω) r.E r.γ
      (fun d => (star (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (gj d (lipW d 0) 0 false).mulVec
        (Pi.single y 1)).im) (r.st ω j').2 (r.t j') hγ0.le
    have hg1 : CA * Real.sqrt (srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x 1) *
        srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single y 1)) * Real.sqrt r.γ ≤
        CA * U * Real.sqrt r.γ := by gcongr
    have hg2 : CA * (srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single x 1) *
        srcB (stateData' (r.H0 ω) r.E r.γ ((r.st ω j').2, r.t j'))
        (kappaReg Cκ (r.t 0) (r.t j')) (Pi.single y 1)) * r.γ ≤ CA * U ^ 2 * r.γ := by gcongr
    cases im
    · refine ⟨((rsp_re_le _ _).trans h1).trans hg1, ?_⟩
      change bracketAt (r.H0 ω) r.E r.γ
        (fun d => (star (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (gj d (lipW d 0) 0 false).mulVec
          (Pi.single y 1)).re) (r.st ω j').2 (r.t j') ≤ _
      linarith
    · refine ⟨((sourcesSteps_im_le _ _).trans h1).trans hg1, ?_⟩
      change bracketAt (r.H0 ω) r.E r.γ
        (fun d => (star (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (gj d (lipW d 0) 0 false).mulVec
          (Pi.single y 1)).im) (r.st ω j').2 (r.t j') ≤ _
      linarith
  -- closing step: the union bound over prefixes, pairs and both parts
  unfold CondFail
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · have hl : (l : ℝ) = 1 := by
      have : l = 1 := by have := NeZero.ne l; omega
      exact_mod_cast this
    rw [hl, one_pow, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    exact measure_mono Set.inter_subset_left
  have hV4 : (4 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
    nlinarith
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  set p : ℝ := pVol l with hpdef
  have hp1 : 1 ≤ p := sourcesSteps_pVol_ge l
  have hpV : p = 1 + Real.log V := rfl
  set M : ℕ := ⌈p⌉₊ with hMdef
  have hM : (M : ℝ) ≤ 2 + Real.log V := by
    have := Nat.ceil_lt_add_one (show 0 ≤ p by linarith)
    rw [← hMdef, hpV] at this
    linarith
  have hNg : 1 / Ng ≤ r.γ := by
    have h1 : 1 / r.γ ≤ Ng := hγV.trans hlV
    rw [div_le_iff₀ (by linarith [one_div_pos.2 hγ0])]
    rw [div_le_iff₀ hγ0] at h1
    linarith
  have hNg0 : 0 < Ng := lt_of_lt_of_le (one_div_pos.2 hγ0) (hγV.trans hlV)
  -- the prefix bounds `U_n` and thresholds `λ_n`
  set U : ℕ → ℝ := fun nn => 1 / r.γ * Real.exp (i' + CX * (Real.sqrt (1 + nn) +
    nn * Real.sqrt r.γ)) + Real.exp (6 * (1 + i')) with hUdef
  have hU1 : ∀ nn, 1 ≤ U nn := fun nn => by
    have h1 : 0 ≤ 1 / r.γ * Real.exp (i' + CX * (Real.sqrt (1 + nn) + nn * Real.sqrt r.γ)) := by
      have := one_div_pos.2 hγ0
      positivity
    have h2 : 1 ≤ Real.exp (6 * (1 + i')) := Real.one_le_exp (by linarith)
    simp only [hUdef]
    linarith
  have hlam0 : ∀ nn : ℕ, 1 ≤ nn →
      0 < U nn * Real.sqrt (8 * (CA + 1) * (D + 4) * r.γ * nn * p) := fun nn hnn => by
    have : (1 : ℝ) ≤ nn := by exact_mod_cast hnn
    exact mul_pos (by linarith [hU1 nn]) (Real.sqrt_pos.2 (by positivity))
  -- the test events
  set Tset : ℕ → Site l → Site l → Bool → Set (GridSpace (Site l) n Ωs) :=
    fun nn x y im => A ∩ {ω | (Pi.single x 1 : Site l → ℂ) ≠ 0 ∧
      (Pi.single y 1 : Site l → ℂ) ≠ 0 ∧ ∃ j' ≤ σ (U nn) ω, r.k₀ ≤ r.k₀ + j' ∧
      r.t j' ≤ gridTime r.g r.k₀ + (nn : ℝ) ∧ (r.st ω j').1 = true ∧
      CA * U nn * Real.sqrt r.γ * (r.t j' - gridTime r.g r.k₀) +
          U nn * Real.sqrt (8 * (CA + 1) * (D + 4) * r.γ * nn * p) + 1 / Ng <
        |pairVar (r.dat ω j') im (Pi.single x 1) (Pi.single y 1) -
          pairVar (r.dat ω (r.k₀ - r.k₀)) im (Pi.single x 1) (Pi.single y 1)|} with hTset
  set T : Fin M × Site l × Site l × Bool → Set (GridSpace (Site l) n Ωs) :=
    fun q => Tset ((q.1 : ℕ) + 1) q.2.1 q.2.2.1 q.2.2.2 with hTdef
  set c : ℝ := 2 * Real.exp (-((D + 4) * (1 + Real.log V))) with hcdef
  have hT : ∀ q, gridMeasure P (T q) ≤ ENNReal.ofReal c * gridMeasure P A := by
    intro q
    set nn : ℕ := (q.1 : ℕ) + 1 with hnn
    have hn1 : (1 : ℝ) ≤ nn := by rw [hnn]; push_cast; linarith
    refine (hosc (U nn) nn _ q.2.2.2 q.2.1 q.2.2.1 (by linarith [hU1 nn]) (by linarith)
      (hlam0 nn (by omega))).trans ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [hcdef]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    exact rsp_testExp hγ0 hCA.le (hU1 nn) hD hp1 hn1 hNg hNg0
  -- the count
  have hcard : (Fintype.card (Fin M × Site l × Site l × Bool) : ℝ) = M * V * V * 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Site, ZMod.card]
    rw [hVdef]
    push_cast
    ring
  have hc0 : 0 ≤ c := by positivity
  have hVD1 : 0 ≤ V ^ (-(D + 1)) := Real.rpow_nonneg (by linarith) _
  have hbound : gridMeasure P (⋃ q, T q) ≤ ENNReal.ofReal (V ^ (-D)) * gridMeasure P A := by
    refine (rsp_union _ T A c hT).trans ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [hcard, hcdef]
    have := rsp_count V D M hV4 hD hM
    linarith
  refine (measure_mono (t := ⋃ q, T q) ?_).trans hbound
  -- the inclusion: outside the failure events, every node obeys the caps
  have htk0 : gridTime r.g r.k₀ = t0 := by rw [ht0]; simp [Run.t]
  have htmono : ∀ a b, a ≤ b → r.t a ≤ r.t b := fun a b hab =>
    sourcesSteps_time_mono r.g (by omega)
  have hti : ∀ j, t0 ≤ r.t j := fun j => htmono 0 j (Nat.zero_le j)
  rintro ω ⟨hωA, j, hjτ, hloc, hnot⟩
  by_contra hcon
  simp only [Set.mem_iUnion, not_exists] at hcon
  obtain ⟨h0τ, hcap0⟩ := hstart ω hωA
  -- the prefix of the node
  set a : ℝ := r.t j - t0 with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith [hti j]
  set nn : ℕ := max 1 ⌈a⌉₊ with hnn
  have hnn1 : 1 ≤ nn := le_max_left _ _
  have hnnR1 : (1 : ℝ) ≤ nn := by exact_mod_cast hnn1
  have hsnn : a ≤ nn := by
    have h1 := Nat.le_ceil a
    have h2 : (⌈a⌉₊ : ℝ) ≤ nn := by exact_mod_cast le_max_right _ _
    linarith
  have hnnX : (nn : ℝ) ≤ 1 + a := by
    have h1 := Nat.ceil_lt_add_one ha0
    rw [hnn, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (by linarith)
  have hnnM : nn ≤ M := by
    refine max_le (Nat.one_le_ceil_iff.2 (by linarith)) (Nat.ceil_mono ?_)
    have := sourcesSteps_time_le r.g (r.k₀ + j)
    change r.t j ≤ gridTime r.g n at this
    have h0 := sourcesSteps_time_nonneg r.g (r.k₀ + 0)
    change 0 ≤ t0 at h0
    linarith
  -- the envelope level is monotone in the elapsed time
  have hlevm : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.sqrt (1 + u) + u * Real.sqrt r.γ ≤
      Real.sqrt (1 + v) + v * Real.sqrt r.γ := fun u v hu huv => by
    have h1 : Real.sqrt (1 + u) ≤ Real.sqrt (1 + v) := Real.sqrt_le_sqrt (by linarith)
    have h2 : u * Real.sqrt r.γ ≤ v * Real.sqrt r.γ :=
      mul_le_mul_of_nonneg_right huv (Real.sqrt_nonneg _)
    linarith
  -- the node is before the pair stop at `U_n`
  have hjσ : j ≤ σ (U nn) ω := by
    refine sourcesSteps_le_firstBad _ _ ω j (by have := hτ.2 ω; omega) fun j'' hj'' hb => ?_
    have hj''τ : j'' < τ ω := by omega
    rcases hb with hb | hb
    · omega
    refine hb ⟨fun x' y' => hloc j'' hj'' x' y', fun x' => ?_⟩
    obtain ⟨hsym, hdom, -⟩ := hnodeF ω j'' hj''τ
    have hB := rsp_srcB_unit hsym hγ0 hdom (kappaReg Cκ (r.t 0) (r.t j'')) x'
    have he := ((hnode ω j'' hj''τ).2.2 x').1
    have ht'' : r.t j'' ≤ r.t j := htmono j'' j hj''.le
    have hu0 : 0 ≤ r.t j'' - t0 := by linarith [hti j'']
    have hyF : (r.dat ω j'').y x' ≤ Real.exp (i' + CX * (Real.sqrt (1 + nn) +
        nn * Real.sqrt r.γ)) := by
      refine (le_max_left _ _).trans (he.trans (Real.exp_le_exp.2 ?_))
      have := hlevm (r.t j'' - t0) nn hu0 (by linarith)
      have := mul_le_mul_of_nonneg_left this hCX.le
      linarith
    have hκ : kappaReg Cκ (r.t 0) (r.t j'') ≤ Real.exp (6 * (1 + i')) := by
      unfold kappaReg
      rw [hCκ]
      refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ (r.t j'' - r.t 0) / 100 := by positivity
      linarith
    calc srcB (r.dat ω j'') (kappaReg Cκ (r.t 0) (r.t j'')) (Pi.single x' 1) =
        1 / r.γ * (r.dat ω j'').y x' + kappaReg Cκ (r.t 0) (r.t j'') := hB
      _ ≤ U nn := add_le_add (mul_le_mul_of_nonneg_left hyF (one_div_pos.2 hγ0).le) hκ
  -- both parts of `G'_{x'z}` move by at most the test bound
  have hΔ : ∀ (x y : Site l) (im : Bool), |pairVar (r.dat ω j) im (Pi.single x 1) (Pi.single y 1) -
      pairVar (r.dat ω 0) im (Pi.single x 1) (Pi.single y 1)| ≤
        CA * U nn * Real.sqrt r.γ * nn +
          U nn * Real.sqrt (8 * (CA + 1) * (D + 4) * r.γ * nn * p) + 1 / Ng := by
    intro x y im
    by_contra hc
    push Not at hc
    have hq := hcon (⟨nn - 1, by omega⟩, x, y, im)
    apply hq
    have e : nn - 1 + 1 = nn := by omega
    change ω ∈ Tset (nn - 1 + 1) x y im
    rw [e]
    have hd : CA * U nn * Real.sqrt r.γ * (r.t j - t0) ≤ CA * U nn * Real.sqrt r.γ * nn :=
      mul_le_mul_of_nonneg_left hsnn (by have := hU1 nn; positivity)
    refine ⟨hωA, by simp, by simp, j, hjσ, Nat.le_add_right _ _, ?_, (halive ω j hjτ).1, ?_⟩
    · rw [htk0]
      linarith
    · rw [Nat.sub_self, htk0]
      linarith
  -- the entries of `G`
  have hW1 : 1 ≤ Real.sqrt (1 + a) + a * Real.sqrt r.γ := by
    have := Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 1 + a by linarith)
    have := mul_nonneg ha0 (Real.sqrt_nonneg r.γ)
    linarith
  have hL2 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hG : ∀ x' z, ‖(r.dat ω j).G x' z‖ ≤ Real.exp (35 * (1 + i') + (C' + 2 * CX) *
      (Real.sqrt (1 + a) + a * Real.sqrt r.γ + Real.log (2 + a))) := by
    intro x' z
    have hre := hΔ x' z false
    have him := hΔ x' z true
    simp only [pairVar, Bool.cond_false, Bool.cond_true, rsp_entry] at hre him
    have h1 := norm_le_insert' (gPr (r.dat ω j) x' z) (gPr (r.dat ω 0) x' z)
    have h2 := Complex.norm_le_abs_re_add_abs_im (gPr (r.dat ω j) x' z - gPr (r.dat ω 0) x' z)
    rw [Complex.sub_re, Complex.sub_im] at h2
    have hgpr : ∀ j'', ‖gPr (r.dat ω j'') x' z‖ = 1 / r.γ * ‖(r.dat ω j'').G x' z‖ := by
      intro j''
      have hm' : (r.dat ω j'').m = 1 / r.γ := rfl
      simp only [gPr, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, hm',
        Real.norm_of_nonneg (one_div_pos.2 hγ0).le]
    have hG0 : ‖gPr (r.dat ω 0) x' z‖ ≤ 1 / r.γ * Real.exp i' := by
      rw [hgpr 0]
      exact mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans ((le_max_right _ _).trans (hcap0 x' x' z)))
        (one_div_pos.2 hγ0).le
    have hrow := rsp_rowE (U := U nn) (nn := nn) (Ng := Ng) (a := a) (p := p) hγ0 hγ1 hi0 hmi
      hpγ ha0 hnnR1 hnnX hCA.le hD hCX hNg rfl
    have hGj : ‖gPr (r.dat ω j) x' z‖ ≤ Real.exp (6 * (1 + i') + C' *
        (Real.sqrt (1 + a) + a * Real.sqrt r.γ)) := by
      rw [hC']
      linarith
    have hGG : ‖(r.dat ω j).G x' z‖ ≤ ‖gPr (r.dat ω j) x' z‖ := by
      rw [hgpr j]
      exact le_mul_of_one_le_left (norm_nonneg _) hm1
    refine hGG.trans (hGj.trans (Real.exp_le_exp.2 ?_))
    have h3 : 0 ≤ (C' + 2 * CX) * Real.log (2 + a) := mul_nonneg (by linarith) hL2
    have h4 : 0 ≤ 2 * CX * (Real.sqrt (1 + a) + a * Real.sqrt r.γ) := by positivity
    have e : (C' + 2 * CX) * (Real.sqrt (1 + a) + a * Real.sqrt r.γ + Real.log (2 + a)) =
        C' * (Real.sqrt (1 + a) + a * Real.sqrt r.γ) + (C' + 2 * CX) * Real.log (2 + a) +
          2 * CX * (Real.sqrt (1 + a) + a * Real.sqrt r.γ) := by ring
    rw [e]
    linarith
  -- the field and the floor `2`
  have hν : ∀ x, ‖(r.dat ω j).ν x‖ + 1 / (r.dat ω j).y x ≤ Real.exp (35 * (1 + i') +
      (C' + 2 * CX) * (Real.sqrt (1 + a) + a * Real.sqrt r.γ + Real.log (2 + a))) := by
    intro x
    obtain ⟨e1, e2⟩ := (hnode ω j hjτ).2.2 x
    exact rsp_rowFd hi0 ha0 hCX (by linarith) ((le_max_left _ _).trans e2)
      ((le_max_right _ _).trans e1)
  have h2 : (2 : ℝ) ≤ Real.exp (35 * (1 + i') +
      (C' + 2 * CX) * (Real.sqrt (1 + a) + a * Real.sqrt r.γ + Real.log (2 + a))) := by
    have h3 : 0 ≤ (C' + 2 * CX) * (Real.sqrt (1 + a) + a * Real.sqrt r.γ + Real.log (2 + a)) :=
      mul_nonneg (by linarith) (by linarith)
    have h4 := Real.add_one_le_exp (35 * (1 + i') +
      (C' + 2 * CX) * (Real.sqrt (1 + a) + a * Real.sqrt r.γ + Real.log (2 + a)))
    nlinarith
  exact hnot fun x x' z => max_le h2 (max_le (hν x) (hG x' z))


/-- The restart site pairs of §18.2 [re:uniform]: from a restart at `i'` with `log 𝔪 ≤ i'` and
the entry bound (10.26) at `i'`, with the comparisons, low moments, `J_{2k} ≤ C_k`,
the matrix bounds and the restarted envelope along the run, the logarithms of the largest entry,
field and reciprocal imaginary part are at most `35(1 + i') + C_X'(√(1+a) + a√γ + log(2+a))`,
`a = t − i'`, the coefficient `35` explicit. -/
theorem restart_sitePairs (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D CX : ℝ) (hD : 0 < D) (hCX : 0 < CX) (K0 K60 K120 : ℝ) :
    ∀ κm κp : ℝ, 0 < κm → κm ≤ κp → ∀ (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    264 < sc.k → ∀ Ck : ℝ, ∃ CXp : ℝ, 0 < CXp ∧ ∃ cvol : ℝ, 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ) (i' : ℝ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      Real.log (1 / r.γ) ≤ i' → MeasurableSet[gridPast (r.k₀ + j')] A →
      (∀ ω ∈ A, j' < τ ω ∧ LogCapLe (r.dat ω j') i') →
      (∀ ω j, j' ≤ j → j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * sc.k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j) ∧
        EnvLe (r.dat ω j) (i' + CX * (Real.sqrt (1 + (r.t j - r.t j')) +
          (r.t j - r.t j') * Real.sqrt r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t j'))))) →
      CondFail l (gridMeasure P) A {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧
        ¬ LogCapLe (r.dat ω j) (35 * (1 + i') + CXp * (Real.sqrt (1 + (r.t j - r.t j')) +
          (r.t j - r.t j') * Real.sqrt r.γ + Real.log (2 + (r.t j - r.t j'))))} D := by
  intro κm κp hκm hκp sc δ Amin hv hk Ck
  have hδ : 0 < δ := hv.2.2.1
  -- the sources of order `32` on the pair spaces (§9.1.10 after the restart), at `D + 3`
  obtain ⟨Clow, -, HS⟩ := rsp_src gp.q gp.J gp.Ac gp.KV gp.K40 hgp.1.le hgp.2.1 aH (D + 3)
    (by linarith) 32 sc.k le_rfl (by omega) K0 K60 K120 6 (by norm_num)
  obtain ⟨Cj, hCj, -, HS⟩ := HS δ Ck hδ
  obtain ⟨a0, cvs, ha0, hcvs, AFs, HAFs⟩ := HS κm κp hκm hκp sc Amin hv rfl
  -- the localized caps (9.13) at `D + 1`, with `C₀ = C_0` of the sources
  obtain ⟨CXp, hCXp, AFl, HAFl⟩ := rsp_loc gp hgp aH (D + 1) CX (Cj 0) (by linarith) hCX
    κm κp hκm hκp sc δ Amin hv (by omega)
  refine ⟨CXp, hCXp, min (min cvs (a0 / 2)) 1, lt_min (lt_min hcvs (by positivity)) one_pos,
    max (max AFs AFl) (D + 1), ?_⟩
  intro AF hAF
  have hAFs : AFs ≤ AF := (le_max_left _ _).trans ((le_max_left _ _).trans hAF)
  have hAFl : AFl ≤ AF := (le_max_right _ _).trans ((le_max_left _ _).trans hAF)
  have hAFD : D + 1 ≤ AF := (le_max_right _ _).trans hAF
  obtain ⟨Ns, HNs⟩ := HAFs AF hAFs
  obtain ⟨Nl, HNl⟩ := HAFl AF hAFl
  refine ⟨max Ns Nl, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' i' Gs A hRH hvol hτ halive hlogi hA hstart hnode
  rcases Set.eq_empty_or_nonempty A with hAe | ⟨ω₀, hω₀⟩
  · unfold CondFail
    rw [hAe]
    simp
  obtain ⟨hgpr, hbase, hz, hBM, hsz, hE, hTp⟩ := hRH
  obtain ⟨hγ0, hγ1, hγV, hN0, hlV, hmesh, hx1, htr, hx2⟩ := hsz
  have hmax : ∀ D' : ℝ, D' ≤ D + 3 → max (D' + 2) (AF + 4) = AF + 4 :=
    fun D' h => max_eq_right (by linarith)
  have hsz' : ∀ D' N : ℝ, D' ≤ D + 3 → N ≤ max Ns Nl →
      GridSizes l r.γ r.g Ng r.x N AF D' := fun D' N h2 hN => by
    refine ⟨hγ0, hγ1, hγV, hN.trans hN0, hlV, hmesh, hx1, ?_, hx2⟩
    rw [hmax D' h2]
    rwa [hmax D (by linarith)] at htr
  have hp1 : 1 ≤ pVol l := sourcesSteps_pVol_ge l
  have hcv1 : min (min cvs (a0 / 2)) 1 ≤ cvs := (min_le_left _ _).trans (min_le_left _ _)
  have hcv2 : min (min cvs (a0 / 2)) 1 ≤ a0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hcv3 : min (min cvs (a0 / 2)) 1 ≤ 1 := min_le_right _ _
  have hpγc : pVol l * r.γ ≤ min (min cvs (a0 / 2)) 1 := (le_div_iff₀ hγ0).1 hvol
  have hpγ : pVol l * r.γ ≤ 1 := hpγc.trans hcv3
  have hvols : pVol l ≤ cvs / r.γ := hvol.trans (div_le_div_of_nonneg_right hcv1 hγ0.le)
  have h2a : ((2 : ℕ) : ℝ) ≤ a0 / r.γ := by
    rw [le_div_iff₀ hγ0]
    have : r.γ ≤ pVol l * r.γ := le_mul_of_one_le_left hγ0.le hp1
    push_cast
    linarith
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hm1 : 1 ≤ 1 / r.γ := by rw [le_div_iff₀ hγ0]; linarith
  have hi0 : 0 ≤ i' := (Real.log_nonneg hm1).trans hlogi
  have hmi : 1 / r.γ ≤ Real.exp i' := by
    rw [← Real.exp_log (one_div_pos.2 hγ0)]
    exact Real.exp_le_exp.2 hlogi
  have hnodeF : ∀ ω j, j < τ ω → RealSym (r.H0 ω) ∧
      ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ := by
    intro ω j hj
    have hg := (halive ω j hj).2
    simp only [Run.guard, respGuardSet', hgpr, Set.mem_ofPred_eq] at hg
    exact ⟨hbase.2 ω, hg.1⟩
  have ht'0 : 0 ≤ r.t j' := sourcesSteps_time_nonneg _ _
  have ht'1 : 1 + r.t j' ≠ 0 := by positivity
  set s₁ : ℝ := (6 * i' + r.t j' / 100) / (601 / 100) with hs₁
  have hs₁0 : 0 ≤ s₁ := by positivity
  have hκ0 : kappaReg 6 s₁ (r.t j') = Real.exp (6 * (1 + i')) := by
    rw [hs₁, ← rsp_kappa_eq i' (r.t j') (r.t j') ht'0]
    unfold kappaReg
    rw [div_mul_cancel₀ _ ht'1]
    simp
  -- the sources fail on one of the `V²` pair spaces with probability `V^{−D−1}`
  set src : Site l × Site l → Set (GridSpace (Site l) n Ωs) := fun q => {ω | ∃ j, j' ≤ j ∧
    j < τ ω ∧ ¬ (SourceBounds (r.dat ω j) (kappaReg 6 s₁ (r.t j)) 0 32 Cj
      (spanOf ![(Pi.single q.1 1 : Site l → ℂ), Pi.single q.2 1]) ∧
      (∀ ξ, 0 ≤ srcR (r.dat ω j) ξ) ∧ ∀ a, 0 < (r.dat ω j).mass a)} with hsrc
  have hsrcF : ∀ q, gridMeasure P (A ∩ src q) ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 3))) * gridMeasure P A := by
    intro q
    exact HNs l n Ωs P r Ng τ j' s₁ Gs A 2
      (fun e _ => ![(Pi.single q.1 1 : Site l → ℂ), Pi.single q.2 1] e) 0
      ⟨hgpr, hbase, hz, hBM, hsz' (D + 3) Ns le_rfl (le_max_left _ _), hE, hTp⟩
      hvols hτ halive hs₁0 rsp_lip_zero h2a (fun _ => measurable_const) hA
      (fun ω hω => ⟨(hstart ω hω).1, by
        obtain ⟨hsym, hdom⟩ := hnodeF ω j' (hstart ω hω).1
        rw [hκ0]
        exact rsp_init hsym hγ0 hdom i' hi0 hmi (hstart ω hω).2 32 q.1 q.2⟩)
      (fun ω j h1 h2 => by
        obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hnode ω j h1 h2
        exact ⟨c1, c2, c3, c4, c5, c6⟩)
  have hsrcU : CondFail l (gridMeasure P) A (⋃ q, src q) (D + 1) := by
    unfold CondFail
    rw [Set.inter_iUnion]
    refine (rsp_union _ (fun q => A ∩ src q) A _ hsrcF).trans (le_of_eq ?_)
    have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
    have hcard : (Fintype.card (Site l × Site l) : ℝ) = ((l : ℝ) ^ 2) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      simp only [Fintype.card_prod, Site, ZMod.card]
      push_cast
      ring
    rw [hcard, ← Real.rpow_add hV0]
    congr 3
    ring
  -- the restarted run from the node `j'`
  set r' : Run l n Ωs := { r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 } with hr'
  set τ' : GridSpace (Site l) n Ωs → ℕ := fun ω => τ ω - j' with hτ'def
  set Cκ' : ℝ := 6 * (1 + i') / (1 + r.t j') with hCκ'def
  have hsd : ∀ ω, j' < τ ω → ∀ m, r'.dat ω m = r.dat ω (j' + m) := fun ω h m =>
    rsp_shift_dat r j' ω (halive ω j' h).1 m
  have hst : ∀ ω, j' < τ ω → ∀ m, r'.st ω m = r.st ω (j' + m) := fun ω h m =>
    rsp_shift_st r j' ω (halive ω j' h).1 m
  have htt : ∀ m, r'.t m = r.t (j' + m) := fun m => rsp_shift_t r j' m
  have hRH' : RunHyps r' gp aH Ng Nl AF (D + 1) := by
    refine ⟨hgpr, ⟨hbase.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl, hbase.2⟩, ?_, hBM,
      hsz' (D + 1) Nl (by linarith) (le_max_right _ _), hE, hTp⟩
    exact (rsp_st_meas r (fun k => stopRun_guard_measurable r.E r.γ hγ0 r.gp.q r.gp.J r.gp.Ac
      r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k) hbase hz j').1
  have hτs : r'.IsStop τ' := by
    refine ⟨fun jj => ?_, fun ω => ?_⟩
    · have e : {ω | τ' ω ≤ jj} = {ω | τ ω ≤ j' + jj} := by
        ext ω
        simp only [hτ'def, Set.mem_ofPred_eq]
        omega
      rw [e]
      have := hτ.1 (j' + jj)
      rwa [← Nat.add_assoc] at this
    · change r.k₀ + j' + (τ ω - j') ≤ n
      have h1 := hτ.2 ω
      have h2 := hτ.2 ω₀
      have h3 := (hstart ω₀ hω₀).1
      omega
  have hal' : r'.AliveBefore τ' := by
    intro ω jj hjj
    change jj < τ ω - j' at hjj
    have h2 := halive ω (j' + jj) (by omega)
    change (r'.st ω jj).1 = true ∧ (r'.st ω jj).2 ∈ r.guard ω (r.k₀ + j' + jj)
    rw [hst ω (by omega) jj, Nat.add_assoc]
    exact h2
  have hlocF := HNl l n Ωs P r' Ng i' Cκ' (fun m => Gs (j' + m)) τ' A hRH' hpγ hτs hal' hlogi
    (by
      change Cκ' * (1 + r.t j') = 6 * (1 + i')
      rw [hCκ'def]
      field_simp)
    hA
    (fun ω hω => by
      obtain ⟨h1, h2⟩ := hstart ω hω
      refine ⟨by change 0 < τ ω - j'; omega, ?_⟩
      rw [hsd ω h1 0, Nat.add_zero]
      exact h2)
    (fun ω jj hjj => by
      change jj < τ ω - j' at hjj
      have hjj' : j' + jj < τ ω := by omega
      rw [hsd ω (by omega) jj, htt jj, htt 0, Nat.add_zero]
      obtain ⟨c1, -, -, -, -, c6, c7⟩ := hnode ω (j' + jj) (Nat.le_add_right _ _) hjj'
      exact ⟨c1, c6, c7⟩)
  -- every bad node is a failure of the localized caps or of the sources
  refine rsp_condFail_union l (gridMeasure P) A _ _ _ D ?_ hlocF hsrcU
  rintro ω ⟨hωA, j, hj1, hj2, hnot⟩
  have h0τ := (hstart ω hωA).1
  obtain ⟨jj, rfl⟩ := Nat.exists_eq_add_of_le hj1
  by_cases hall : ∀ j'' < jj, ∀ x y : Site l, SourceBounds (r'.dat ω j'')
      (kappaReg Cκ' (r'.t 0) (r'.t j'')) 0 0 (fun _ => Cj 0)
      (spanOf ![(Pi.single x 1 : Site l → ℂ), Pi.single y 1])
  · left
    refine ⟨jj, by change jj < τ ω - j'; omega, hall, ?_⟩
    rw [hsd ω h0τ jj, htt jj, htt 0, Nat.add_zero]
    exact hnot
  · right
    push Not at hall
    obtain ⟨j'', hj'', x, y, hSB⟩ := hall
    refine Set.mem_iUnion.2 ⟨(x, y), j' + j'', Nat.le_add_right _ _, by omega, fun h => hSB ?_⟩
    have h0 := sourceBounds_orderZero _ _ _ _ _ _ h.1
    rw [hsd ω h0τ j'', htt j'', htt 0, Nat.add_zero, hCκ'def, rsp_kappa_eq i' (r.t j') _ ht'0]
    exact h0


end Anderson2D.Unif
