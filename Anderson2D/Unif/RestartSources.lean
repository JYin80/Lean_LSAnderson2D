module

public import Anderson2D.Unif.LegRecovery
public import Anderson2D.Unif.LegTrack
public import Anderson2D.Flow.Sources
public import Anderson2D.Flow.SitePairsPaper

/-!
# The restart sources

The regularizer of §18.2 [re:uniform] and the restart estimate (10.8) of §18.2 after a
restart with regularizer `κ_t γ`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

/-- The regularizer `κ_t = e^{C_κ(1+s_r) − λ(t − s_r)}` of §18.2 with decay rate `λ`. -/
def kappaRegL (Cκ sr lam s : ℝ) : ℝ := Real.exp (Cκ * (1 + sr)) * Real.exp (-(lam * (s - sr)))


section Helpers

variable {l : ℕ} [NeZero l]

/-- §9.1.7: the moment bound `I_{2b} ≤ C`, `b + 3 ≤ k`, under the guard and the matrix bounds of an
order-`k` schedule with weight `δ`, with `C` a function of `K_V`, `J`, `δ` and `k` only. -/
private theorem restartSources_kernel (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ) (k : ℕ)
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

/-- A `2 → 2` operator bound is monotone in the constant. -/
private theorem restartSources_opNorm_mono {A : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}
    (h : OpNormLe A t) (ht : 0 ≤ t) (htt : t ≤ t') : OpNormLe A t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Helpers

/-- The initial ratio of §18.2 [re:uniform] at the restart: `M²(𝔪/β)Φ ≤ e⁻²κ_{s_r}` with
`C_κ = 5`, `Φ = e^{2s_r}`, `β = γe^{−s_r}`, `𝔪 = 1/γ`, from `M² ≤ 𝔪`, `log 𝔪 ≤ i'` and
`203i' ≤ s_r`. -/
private theorem restartSources_init_arith (γ s i' M : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hMγ : M ^ 2 ≤ 1 / γ) (hlog : Real.log (1 / γ) ≤ i') (hs : 203 * i' ≤ s) :
    M ^ 2 * ((1 / γ) / (γ * Real.exp (-s))) * Real.exp (2 * s) ≤
      Real.exp (-2) * kappaReg 5 s s := by
  have hm0 : 0 < 1 / γ := by positivity
  have hm1 : 1 ≤ 1 / γ := by
    rw [le_div_iff₀ hγ]
    linarith
  have hlog0 : 0 ≤ Real.log (1 / γ) := Real.log_nonneg hm1
  have hs0 : 0 ≤ s := by linarith
  have hmle : 1 / γ ≤ Real.exp (s / 203) :=
    calc 1 / γ = Real.exp (Real.log (1 / γ)) := (Real.exp_log hm0).symm
      _ ≤ Real.exp (s / 203) := Real.exp_le_exp.2 (by linarith)
  have hΛ : (1 / γ) / (γ * Real.exp (-s)) = (1 / γ) ^ 2 * Real.exp s := by
    rw [Real.exp_neg]
    field_simp
  have hκ : Real.exp (-2) * kappaReg 5 s s = Real.exp (3 + 5 * s) := by
    unfold kappaReg
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, ← Real.exp_add]
    congr 1
    ring
  rw [hΛ, hκ]
  have hes := Real.exp_pos s
  have h1 : M ^ 2 * ((1 / γ) ^ 2 * Real.exp s) * Real.exp (2 * s) ≤
      (1 / γ) ^ 3 * Real.exp (3 * s) := by
    have e : Real.exp (3 * s) = Real.exp s * Real.exp (2 * s) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_right hMγ
      (by positivity : (0 : ℝ) ≤ (1 / γ) ^ 2 * Real.exp s * Real.exp (2 * s))
    nlinarith
  have h2 : (1 / γ) ^ 3 ≤ Real.exp (s / 203) ^ 3 := pow_le_pow_left₀ hm0.le hmle 3
  have h3 : Real.exp (s / 203) ^ 3 * Real.exp (3 * s) = Real.exp (3 * (s / 203) + 3 * s) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  have h4 : Real.exp (3 * (s / 203) + 3 * s) ≤ Real.exp (3 + 5 * s) :=
    Real.exp_le_exp.2 (by linarith)
  calc M ^ 2 * ((1 / γ) ^ 2 * Real.exp s) * Real.exp (2 * s)
      ≤ (1 / γ) ^ 3 * Real.exp (3 * s) := h1
    _ ≤ Real.exp (s / 203) ^ 3 * Real.exp (3 * s) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ ≤ Real.exp (3 + 5 * s) := h3 ▸ h4

/-- The thresholds of the block tests of §9.1.10 on a block of length at least `7/10`:
`1/8 + (3/8)e^{−x/5} + 3/200 ≤ 47/100` for `x ≥ 7/10`. -/
private theorem restartSources_cc (x : ℝ) (hx : 7 / 10 ≤ x) :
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
private theorem restartSources_vol (cst γ pv cvol D : ℝ) (hγ : 0 < γ) (hD : 0 < D)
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
private theorem restartSources_m1 (cst γ m₁ m : ℝ) (hcst : 0 < cst) (hγ : 0 < γ)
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
/-- (9.12) after a restart (§18.2 [re:uniform]): the low constants `C_j`, `j ≤ 30`, from the low
data; then, for the weight `δ` and the high data `C_k`, the constants `C_j`, `j ≤ m₀`; then, for
the comparability constants and an order-`k` schedule, the volume constants. From a restart node
`j_r` with `s_r = t_{j_r} ≥ 203i'`, `log 𝔪 ≤ i'` and the envelope (10.26) at level `2s_r` at the
restart, the bounds of (9.12) with regularizer `κ_s = e^{5(1+s_r) − (s−s_r)/100}` hold on the
span of a frame measurable at the restart, at every node from the restart up to the stop; there
`R_s ≥ 0` and the masses are positive. -/
theorem restartSources_core (q J Ac KV K40 : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (aH D : ℝ)
    (hD : 0 < D) (m₀ k : ℕ) (hm₀ : 32 ≤ m₀) (hk0 : 2 * m₀ + 200 < k) (K0 K60 K120 : ℝ) :
    ∃ Clow : ℕ → ℝ, (∀ j, 0 < Clow j) ∧
    ∀ δ Ck : ℝ, 0 < δ → δ ≤ 1 →
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧ (∀ j : ℕ, j ≤ 30 → Cj j = Clow j) ∧
    ∀ κm κp : ℝ, 0 < κm → κm ≤ κp → ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
    ∃ a0 cvol : ℝ, 0 < a0 ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (jr : ℕ) (i' : ℝ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (dim0 : ℕ)
      (frame0 : Fin dim0 → GridSpace (Site l) n Ωs → Site l → ℂ) (φ : Site l → ℝ),
      RunHyps r ⟨q, J, Ac, KV, K40⟩ aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ →
      r.AliveBefore τ → 203 * i' ≤ r.t jr → Real.log (1 / r.γ) ≤ i' → IsLip φ →
      (dim0 : ℝ) ≤ a0 / r.γ → (∀ e, Measurable[gridPast (r.k₀ + jr)] (frame0 e)) →
      MeasurableSet[gridPast (r.k₀ + jr)] A →
      (∀ ω ∈ A, jr < τ ω ∧ EnvLe (r.dat ω jr) (2 * r.t jr) 0) →
      (∀ ω j, jr ≤ j → j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j)) →
      CondFail l (gridMeasure P) A {ω | ∃ j, jr ≤ j ∧ j < τ ω ∧
        ¬ (SourceBounds (r.dat ω j) (kappaReg 5 (r.t jr) (r.t j)) φ m₀ Cj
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
  intro δ Ck hδ0 hδ1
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
  have HKM := restartSources_kernel gp sc δ Amin k hv hkk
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
  -- the operator bound of the initial ratios (§9.1.8), after the schedule
  obtain ⟨Cop, hCop, HOP⟩ := comm_opBound κm κp gp sc δ Amin hv hq0 hq1 hκm hκp
  set Mop : ℝ := max Cop 1 with hMop
  have hMop1 : 1 ≤ Mop := le_max_right _ _
  -- the regularizer of §18.2: `C_κ = 5`, fixed before the weight and the schedule
  obtain ⟨Cκ, hCκ⟩ : ∃ Cκ : ℝ, Cκ = 5 := ⟨5, rfl⟩
  have hCκ0 : 0 < Cκ := by rw [hCκ]; norm_num
  have hCκ1 : 1 / 100 ≤ Cκ := by rw [hCκ]; norm_num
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
  set cvol0 : ℝ := min (min (min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000))
    (cst / (6 * (D + 1)))) (1 / m₁) with hcvol0def
  set cvol : ℝ := min cvol0 (1 / Mop ^ 2) with hcvol
  have hγ0pos : 0 < γ0 := by
    have : 0 ≤ ∑ j ∈ Finset.range (m₀ + 1),
        (max (1 / γN j) 0 + max (1 / γF j) 0 + max (1 / γA j) 0) :=
      Finset.sum_nonneg fun i _ => by positivity
    positivity
  have hm₁pos : 0 < m₁ := by positivity
  have hcvol0 : 0 < cvol := by
    refine lt_min (lt_min (lt_min (lt_min (lt_min (lt_min one_pos hγ0pos) (by positivity))
      (by norm_num)) (by positivity)) (by positivity)) (by positivity)
  have hcvolO : cvol ≤ cvol0 := min_le_left _ _
  have hcvolM : cvol ≤ 1 / Mop ^ 2 := min_le_right _ _
  have hcvol5 : cvol ≤ min (min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000))
      (cst / (6 * (D + 1))) := hcvolO.trans (min_le_left _ _)
  have hcvol4 : cvol ≤ min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000) :=
    hcvol5.trans (min_le_left _ _)
  have hcvol3 : cvol ≤ min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2) := hcvol4.trans (min_le_left _ _)
  have hcvol1 : cvol ≤ 1 := hcvol3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcvolγ : cvol ≤ γ0 := hcvol3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcvolR : cvol ≤ (1000 * CR)⁻¹ ^ 2 := hcvol3.trans (min_le_right _ _)
  have hcvolk : cvol ≤ 1 / 1000 := hcvol4.trans (min_le_right _ _)
  have hcvolA : cvol ≤ cst / (6 * (D + 1)) := hcvol5.trans (min_le_right _ _)
  have hcvolm : cvol ≤ 1 / m₁ := hcvolO.trans (min_le_right _ _)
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
  intro l _ n Ωs _ P _ r Ng τ jr i' Gs A dim0 frame0 φ hRH hvol hτ halive hsr hlogi hφ hdim0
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
        ∃ v₀ : ι, ∀ ω, (spanOf fun e => frame v₀ e ω) = spanOf fun e => frame0 e ω :=
    ⟨Unit, inferInstance, fun _ => dim0, fun _ => frame0, fun _ => r.k₀ + jr,
      by simp, fun _ => hdim0, fun _ => ⟨Nat.le_add_right _ _, hjrn⟩, fun _ => rfl,
      fun _ => hfr0, (), fun _ => rfl⟩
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
  set srv : ι → ℝ := fun v => r.t (kr v - r.k₀) with hsrv
  have hsrv0 : ∀ v, 0 ≤ srv v := fun v => sourcesSteps_time_nonneg _ _
  choose! Mn pt hMn hptm hpt using fun v : ι =>
    srcNets_adapted (1 / 2000) (by norm_num) (by norm_num) l (dim v)
  -- the initial ratios at the restart (§18.2): `M²(𝔪/β)e^{2s_r} ≤ e⁻²κ_{s_r}`
  have hinit : ∀ v ω, ω ∈ A →
      SphereTests (r.dat ω (kr v - r.k₀)) (kappaReg Cκ (srv v) (srv v)) φ m₀
        (fun _ => Real.exp (-2)) (fun _ => Real.exp (-4)) (fun _ => Real.exp (-2)) ⊤ := by
    intro v ω hωA
    obtain ⟨hjτ, henv⟩ := hent ω hωA
    have hkrj : kr v - r.k₀ = jr := by
      rw [hkreq v]
      omega
    have hsv : srv v = r.t jr := by simp only [hsrv, hkrj]
    rw [hsv, hkrj]
    obtain ⟨hsym, hdom, hg⟩ := hnodeF ω jr hjτ
    obtain ⟨hcomp, -, -, -, -, hmb⟩ := hnode ω jr le_rfl hjτ
    obtain ⟨-, -, hm, hβ, hν, -⟩ := commOps_root hsym hγ0 hdom
    have hs0 : 0 ≤ r.t jr := sourcesSteps_time_nonneg _ _
    have hop := fun (j : ℕ) (hj : j ≤ m₀) (rev : Bool) =>
      HOP l (r.H0 ω) r.E r.γ (r.t jr) (r.st ω jr).2 φ rev j (Gs jr) hsym hE hγ0 hγ1 hs0 hφ hdom
        hg hcomp hmb (by omega)
    have hMγ : Mop ^ 2 ≤ 1 / r.γ := by
      have h1 : r.γ ≤ 1 / Mop ^ 2 := hγc.trans hcvolM
      have hM0 : 0 < Mop ^ 2 := by positivity
      rw [le_div_iff₀ hM0] at h1
      rw [le_div_iff₀ hγ0]
      linarith
    refine srcCaps_init_core (r.dat ω jr) φ m₀ (kappaReg Cκ (r.t jr) (r.t jr)) Mop
      (Real.exp (2 * r.t jr)) hm hβ (fun a => hν.2.2 a) (sourcesSteps_kappa_pos _ _ _) hMop1
      (fun ξ => (srcR_ward hsym hγ0 hdom 0 φ false ξ 0 le_rfl).2.1)
      (fun a => (le_max_right _ _).trans (henv a).1)
      (fun j hj rev => restartSources_opNorm_mono (hop j hj rev).1 hCop.le (le_max_left _ _))
      (fun j hj rev x => ((hop j hj rev).2 x).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))) ?_
    rw [hCκ]
    exact restartSources_init_arith r.γ (r.t jr) i' Mop hγ0 hγ1 hMγ hlogi hsr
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
  have hsrvt : ∀ v, srv v = gridTime r.g (kr v) := fun v => htk0 _ (hkr v).1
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
      Nat.findGreatest (fun k => gridTime r.g k ≤ srv v + 3 / 4 * (m : ℝ)) n := ⟨_, rfl⟩
  have hkr0 : ∀ v (m : ℕ), gridTime r.g (kr v) ≤ srv v + 3 / 4 * (m : ℝ) := fun v m => by
    rw [← hsrvt v]
    have : (0 : ℝ) ≤ 3 / 4 * (m : ℝ) := by positivity
    linarith
  have hkbf1 : ∀ v m, kr v ≤ kbf v m := fun v m => by
    rw [hkbfdef]
    exact Nat.le_findGreatest (hkr v).2 (hkr0 v m)
  have hkbf2 : ∀ v m, kbf v m ≤ n := fun v m => by
    rw [hkbfdef]
    exact Nat.findGreatest_le n
  have hkbf3 : ∀ v (m : ℕ), gridTime r.g (kbf v m) ≤ srv v + 3 / 4 * (m : ℝ) := fun v m => by
    rw [hkbfdef]
    exact Nat.findGreatest_spec (P := fun k => gridTime r.g k ≤ srv v + 3 / 4 * (m : ℝ))
      (hkr v).2 (hkr0 v m)
  have hkbf4 : ∀ v (m : ℕ), kbf v m < n →
      srv v + 3 / 4 * (m : ℝ) - 1 / 20 < gridTime r.g (kbf v m) := fun v m h => by
    have h1 : ¬ gridTime r.g (kbf v m + 1) ≤ srv v + 3 / 4 * (m : ℝ) := by
      rw [hkbfdef] at h ⊢
      exact Nat.findGreatest_is_greatest (P := fun k => gridTime r.g k ≤ srv v + 3 / 4 * (m : ℝ))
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
    exact Nat.findGreatest_mono (fun k (hk : gridTime r.g k ≤ srv v + 3 / 4 * (m : ℝ)) => by
      show gridTime r.g k ≤ srv v + 3 / 4 * ((m + 1 : ℕ) : ℝ)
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
      (by norm_num) (by linarith [restartSources_cc (r.t j' - gridTime r.g kb) (by linarith)])⟩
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
      refine sourcesSteps_sphere_mono (hinit v ω hωA) (fun j _ => ?_) le_top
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
      SourceBounds (r.dat ω j) (kappaReg Cκ (gridTime r.g (kr v)) (r.t j)) φ m₀ Cj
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
      have htj0 : srv v ≤ r.t j := by
        rw [hsrvt v]
        exact sourcesSteps_time_mono r.g hkrj
      have htT : r.t j ≤ gridTime r.g n := sourcesSteps_time_le r.g _
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊(r.t j - srv v) / (3 / 4)⌋₊ := ⟨_, rfl⟩
      have hx0 : 0 ≤ (r.t j - srv v) / (3 / 4) := div_nonneg (by linarith) (by norm_num)
      have hm1 : (m : ℝ) ≤ (r.t j - srv v) / (3 / 4) := hm ▸ Nat.floor_le hx0
      have hm2 : (r.t j - srv v) / (3 / 4) < m + 1 := hm ▸ Nat.lt_floor_add_one _
      rw [le_div_iff₀ (by norm_num)] at hm1
      rw [div_lt_iff₀ (by norm_num)] at hm2
      have hmK : m ≤ K := by
        rw [hm, hK]
        refine Nat.floor_le_floor ?_
        rw [div_le_iff₀ (by norm_num)]
        have := hsrv0 v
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
    (restartSources_vol cst r.γ (pVol l) cvol D hγ0 hD hvol hcvolA)
    (restartSources_m1 cst r.γ m₁ (m₀ : ℝ) hcst0 hγ0 hm₁ (hγc.trans hcvolm) (Nat.cast_nonneg _))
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
  have ht : gridTime r.g (kr v₀) = r.t jr := by
    rw [← htk0 _ (hkr v₀).1, hkreq v₀, Nat.add_sub_cancel_left]
  rw [hspan ω, ht, hCκ] at h
  obtain ⟨hsymj, hdomj, -⟩ := hnodeF ω j hjτ
  exact hnot ⟨h, fun ξ => (srcR_ward hsymj hγ0 hdomj 0 φ false ξ 0 le_rfl).2.1,
    fun a => sourcesSteps_mass_pos hsymj hγ0 hdomj a⟩
section Frame

variable {l : ℕ} [NeZero l]

/-- The columns of `Δ` indexed by `T` are linearly independent and of maximal number. -/
def restartSources_maxCols (Δ : Matrix (Site l) (Site l) ℂ) (T : Finset (Site l)) : Prop :=
  LinearIndepOn ℂ Δ.col (T : Set (Site l)) ∧
    ∀ T' : Finset (Site l), LinearIndepOn ℂ Δ.col (T' : Set (Site l)) → T'.card ≤ T.card

omit [NeZero l] in
/-- A maximal set of independent columns spans the column space. -/
private theorem restartSources_maxCols_span (Δ : Matrix (Site l) (Site l) ℂ) (T : Finset (Site l))
    (hT : restartSources_maxCols Δ T) (b : Site l) :
    Δ.col b ∈ Submodule.span ℂ (Δ.col '' (T : Set (Site l))) := by
  classical
  by_contra hb
  have hbT : b ∉ (T : Set (Site l)) := fun h => hb (Submodule.subset_span ⟨b, h, rfl⟩)
  have hli : LinearIndepOn ℂ Δ.col ((insert b T : Finset (Site l)) : Set (Site l)) := by
    rw [Finset.coe_insert]
    exact (linearIndepOn_insert hbT).2 ⟨hT.1, hb⟩
  have h := hT.2 _ hli
  rw [Finset.card_insert_of_notMem (fun h => hbT h)] at h
  omega

/-- Independent columns number at most the rank. -/
private theorem restartSources_maxCols_card (Δ : Matrix (Site l) (Site l) ℂ) (T : Finset (Site l))
    (hT : LinearIndepOn ℂ Δ.col (T : Set (Site l))) : T.card ≤ Δ.rank := by
  have h1 := finrank_span_eq_card hT
  rw [← Matrix.finrank_span_range_col]
  have h2 : Submodule.span ℂ (Set.range fun i : (T : Set (Site l)) => Δ.col i) ≤
      Submodule.span ℂ (Set.range Δ.col) :=
    Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨i, rfl⟩)
  have h3 := Submodule.finrank_mono h2
  have h4 : Fintype.card (T : Set (Site l)) = T.card := by simp
  omega

/-- The frame of `ran Δ + ℂe_x` of §18.2: `e_x`, then a maximal set of independent columns of `Δ`
(the first in a fixed order of the subsets of the sites), then zeros; each entry is measurable when
`Δ` is. -/
private theorem restartSources_frame {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (Δ : Ω → Matrix (Site l) (Site l) ℂ) (hΔ : Measurable[mΩ] Δ) (x : Site l) (dim : ℕ)
    (hdim : ∀ ω, (Δ ω).rank + 1 ≤ dim) :
    ∃ fr : Fin dim → Ω → Site l → ℂ, (∀ e, Measurable[mΩ] (fr e)) ∧
      ∀ ω, srcSpace (Δ ω) x ⊆ spanOf fun e => fr e ω := by
  classical
  have hent : ∀ a b, Measurable[mΩ] fun ω => Δ ω a b := fun a b =>
    measurable_pi_iff.1 (measurable_pi_iff.1 hΔ a) b
  -- the measurable events `Q_T`
  have hLI : ∀ T : Finset (Site l),
      MeasurableSet[mΩ] {ω | LinearIndepOn ℂ (Δ ω).col (T : Set (Site l))} := by
    intro T
    have hmap : Measurable[mΩ] fun ω => fun i : (T : Set (Site l)) => (Δ ω).col i :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => hent a i
    exact hmap (isOpen_setOfPred_linearIndependent (𝕜 := ℂ)
      (E := Site l → ℂ) (ι := (T : Set (Site l)))).measurableSet
  have hQ : ∀ T : Finset (Site l), MeasurableSet[mΩ] {ω | restartSources_maxCols (Δ ω) T} := by
    intro T
    simp only [restartSources_maxCols, measurableSet_setOfPred] at hLI ⊢
    exact (hLI T).and (Measurable.forall fun T' => (hLI T').imp measurable_const)
  have hex : ∀ ω, ∃ T, restartSources_maxCols (Δ ω) T := by
    intro ω
    obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun T : Finset (Site l) => LinearIndepOn ℂ (Δ ω).col (T : Set (Site l)))
      Finset.card ⟨∅, by simp [linearIndepOn_empty]⟩
    refine ⟨T, (Finset.mem_filter.1 hT).2, fun T' hT' => hmax T' ?_⟩
    simp [hT']
  -- the first `T` in a fixed order
  set eq := Fintype.equivFin (Finset (Site l)) with heq
  set Sel : Finset (Site l) → Set Ω := fun T =>
    {ω | restartSources_maxCols (Δ ω) T ∧ ∀ T', eq T' < eq T → ¬ restartSources_maxCols (Δ ω) T'}
    with hSel
  have hSelm : ∀ T, MeasurableSet[mΩ] (Sel T) := by
    intro T
    have := hQ
    simp only [measurableSet_setOfPred] at this
    simp only [hSel, measurableSet_setOfPred]
    exact (this T).and (Measurable.forall fun T' => Measurable.imp measurable_const (this T').not)
  have hSelex : ∀ ω, ∃ T, ω ∈ Sel T := by
    intro ω
    obtain ⟨Tm, hTm⟩ := hex ω
    obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun T => restartSources_maxCols (Δ ω) T) eq ⟨Tm, by simp [hTm]⟩
    refine ⟨T, (Finset.mem_filter.1 hT).2, fun T' hlt hT' => ?_⟩
    have := hmin T' (by simp [hT'])
    exact absurd hlt (not_lt.2 this)
  have hSeluniq : ∀ ω T T', ω ∈ Sel T → ω ∈ Sel T' → T = T' := by
    intro ω T T' h h'
    rcases lt_trichotomy (eq T) (eq T') with hl | he | hl
    · exact absurd h.1 (h'.2 T hl)
    · exact eq.injective he
    · exact absurd h'.1 (h.2 T' hl)
  -- the entries
  set vec : Finset (Site l) → Fin dim → Ω → Site l → ℂ := fun T e ω =>
    if (e : ℕ) = 0 then Pi.single x 1 else
      if h : (e : ℕ) - 1 < T.card then (Δ ω).col (T.equivFin.symm ⟨(e : ℕ) - 1, h⟩) else 0
    with hvec
  refine ⟨fun e ω a => ∑ T : Finset (Site l), (Sel T).indicator (fun ω => vec T e ω a) ω,
    fun e => ?_, fun ω => ?_⟩
  · refine measurable_pi_iff.2 fun a => Finset.measurable_sum _ fun T _ => ?_
    refine Measurable.indicator ?_ (hSelm T)
    simp only [hvec]
    split_ifs with h0 h1
    · exact measurable_const
    · exact hent a _
    · exact measurable_const
  · obtain ⟨T, hT⟩ := hSelex ω
    have hfr : ∀ e, (fun a => ∑ T' : Finset (Site l),
        (Sel T').indicator (fun ω => vec T' e ω a) ω) = vec T e ω := by
      intro e
      funext a
      rw [Finset.sum_eq_single T]
      · simp [Set.indicator_of_mem hT]
      · intro T' _ hne
        have : ω ∉ Sel T' := fun h => hne (hSeluniq ω T' T h hT)
        simp [Set.indicator_of_notMem this]
      · simp
    suffices hs : srcSpace (Δ ω) x ⊆ spanOf fun e => vec T e ω by
      convert hs using 3
      exact funext hfr
    have hcard := restartSources_maxCols_card (Δ ω) T hT.1.1
    have hd := hdim ω
    have hsub : ∀ b ∈ (T : Set (Site l)), (Δ ω).col b ∈ spanOf fun e => vec T e ω := by
      intro b hb
      set i := T.equivFin ⟨b, hb⟩ with hi
      have hlt : (i : ℕ) + 1 < dim := by
        have := i.isLt
        omega
      refine Submodule.subset_span ⟨⟨(i : ℕ) + 1, hlt⟩, ?_⟩
      have hne : ¬ ((i : ℕ) + 1 = 0) := by omega
      have hlt' : (i : ℕ) + 1 - 1 < T.card := by simp
      have key : ∀ (k : ℕ) (hk : k < T.card), k = i → (T.equivFin.symm ⟨k, hk⟩ : Site l) = b := by
        intro k hk hki
        subst hki
        simp [hi]
      simp only [hvec, hne, hlt', ↓reduceIte, dite_true]
      rw [key _ _ (by simp)]
    have hx : Pi.single x 1 ∈ spanOf fun e => vec T e ω := by
      refine Submodule.subset_span ⟨⟨0, by omega⟩, ?_⟩
      simp [hvec]
    have hcol : ∀ b, (Δ ω).col b ∈ spanOf fun e => vec T e ω := by
      intro b
      refine Submodule.span_le.2 ?_ (restartSources_maxCols_span (Δ ω) T hT.1 b)
      rintro _ ⟨c, hc, rfl⟩
      exact hsub c hc
    rintro ξ ⟨u, t, rfl⟩
    refine Submodule.add_mem _ ?_ ?_
    · have e : Δ ω *ᵥ u = ∑ b, u b • (Δ ω).col b := by
        funext a
        simp [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, mul_comm]
      rw [e]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hcol b)
    · have e : (Pi.single x t : Site l → ℂ) = t • Pi.single x 1 := by
        funext a
        by_cases h : a = x
        · subst h; simp
        · simp [h]
      rw [e]
      exact Submodule.smul_mem _ _ hx

end Frame

section Convert

variable {l : ℕ} [NeZero l]

/-- `|sin(x + kπ)| = |sin x|`. -/
private theorem restartSources_abs_sin_shift (x : ℝ) (k : ℤ) :
    |Real.sin (x + k * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul]
  simp

/-- `|sin(π(a − b)/l)| = sin(π d/l)` with `d` the cyclic distance of `a, b`, and
`sin(π d/l) ≤ π d/l`. -/
private theorem restartSources_sin_cyc (a b : ZMod l) :
    |Real.sin (Real.pi * ((a.val : ℝ) - b.val) / l)| =
        Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ≤ Real.pi * (cyclicDist a b : ℝ) / l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hl' : (l : ℝ) ≠ 0 := hl.ne'
  set v := (a - b).val with hv
  set v' := (b - a).val with hv'
  have hint : ((v : ℕ) : ℤ) = ((a.val : ℤ) - b.val) % l := by
    have e : (a - b : ZMod l) = (((a.val : ℤ) - b.val : ℤ) : ZMod l) := by
      push_cast
      simp
    rw [hv, e, ZMod.val_intCast]
  set k : ℤ := ((a.val : ℤ) - b.val) / l
  have hk : ((a.val : ℝ) - b.val) = v + l * k := by
    have h := Int.emod_add_mul_ediv ((a.val : ℤ) - b.val) l
    rw [← hint] at h
    have h' : (((a.val : ℤ) - b.val : ℤ) : ℝ) = (((v : ℤ) + l * k : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  have h1 : |Real.sin (Real.pi * ((a.val : ℝ) - b.val) / l)| =
      |Real.sin (Real.pi * (v : ℝ) / l)| := by
    rw [hk, show Real.pi * ((v : ℝ) + l * k) / l = Real.pi * v / l + k * Real.pi by
      field_simp, restartSources_abs_sin_shift]
  have hvl : v < l := ZMod.val_lt _
  have hsum : v' = if a - b = 0 then 0 else l - v := by
    rw [hv', show b - a = -(a - b) by ring, ZMod.neg_val]
  have h2 : |Real.sin (Real.pi * (v' : ℝ) / l)| = |Real.sin (Real.pi * (v : ℝ) / l)| := by
    rw [hsum]
    split_ifs with h0
    · have : v = 0 := by rw [hv, h0, ZMod.val_zero]
      simp [this]
    · rw [Nat.cast_sub hvl.le, show Real.pi * ((l : ℝ) - v) / l = Real.pi - Real.pi * v / l by
        field_simp, Real.sin_pi_sub]
  have h2l : 2 * min v v' ≤ l := by
    rw [hsum]
    split_ifs <;> omega
  have hcyc : cyclicDist a b = min v v' := rfl
  have hc2 : 2 * (cyclicDist a b : ℝ) ≤ l := by
    rw [hcyc]
    exact_mod_cast h2l
  have hc0 : (0 : ℝ) ≤ cyclicDist a b := Nat.cast_nonneg _
  have harg0 : 0 ≤ Real.pi * (cyclicDist a b : ℝ) / l := by positivity
  have harg1 : Real.pi * (cyclicDist a b : ℝ) / l ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hl]
    nlinarith [Real.pi_pos]
  have hsin0 : 0 ≤ Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) :=
    Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos])
  refine ⟨?_, Real.sin_le harg0⟩
  rw [h1, ← abs_of_nonneg hsin0, hcyc]
  rcases le_total v v' with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, h2]

/-- For one circle coordinate `θ_t = 2πt/l`: `|cos θ_a − cos θ_b|` and `|sin θ_a − sin θ_b|` are at
most `2 sin(π d/l)`. -/
private theorem restartSources_circle (a b : ZMod l) :
    |Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      |Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) := by
  obtain ⟨hs, -⟩ := restartSources_sin_cyc a b
  set ψ := Real.pi * ((a.val : ℝ) - b.val) / l
  set μ := (2 * Real.pi * (a.val : ℝ) / l + 2 * Real.pi * (b.val : ℝ) / l) / 2
  have hψ : (2 * Real.pi * (a.val : ℝ) / l - 2 * Real.pi * (b.val : ℝ) / l) / 2 = ψ := by
    simp only [ψ]
    ring
  rw [Real.cos_sub_cos, Real.sin_sub_sin, hψ]
  rw [← hs]
  have hsμ := Real.abs_sin_le_one μ
  have hcμ := Real.abs_cos_le_one μ
  have hψ0 := abs_nonneg (Real.sin ψ)
  have e1 : |-2 * Real.sin μ * Real.sin ψ| = 2 * |Real.sin μ| * |Real.sin ψ| := by
    rw [abs_mul, abs_mul]
    norm_num
  have e2 : |2 * Real.sin ψ * Real.cos μ| = 2 * |Real.sin ψ| * |Real.cos μ| := by
    rw [abs_mul, abs_mul]
    norm_num
  rw [e1, e2]
  refine ⟨by nlinarith, by nlinarith⟩

/-- The chord coordinates `w_i` of §10.2.1 at scale `ℓ = 1` are 1-Lipschitz in the max distance. -/
private theorem restartSources_chord_lip (i : Fin 4) : IsLip (chord (l := l) 1 i) := by
  intro a b
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hκ : 0 < (l : ℝ) / (2 * Real.pi * 1) := by positivity
  obtain ⟨c1, s1⟩ := restartSources_circle a.1 b.1
  obtain ⟨c2, s2⟩ := restartSources_circle a.2 b.2
  obtain ⟨-, u1⟩ := restartSources_sin_cyc a.1 b.1
  obtain ⟨-, u2⟩ := restartSources_sin_cyc a.2 b.2
  have hd1 : (cyclicDist a.1 b.1 : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_left _ _
  have hd2 : (cyclicDist a.2 b.2 : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_right _ _
  have key : ∀ (X : ℝ) (c : ℕ), X ≤ 2 * Real.sin (Real.pi * (c : ℝ) / l) →
      Real.sin (Real.pi * (c : ℝ) / l) ≤ Real.pi * (c : ℝ) / l →
      (c : ℝ) ≤ torusDist a b → (l : ℝ) / (2 * Real.pi * 1) * X ≤ (torusDist a b : ℝ) := by
    intro X c hX hs hc
    calc (l : ℝ) / (2 * Real.pi * 1) * X ≤ (l : ℝ) / (2 * Real.pi * 1) *
          (2 * (Real.pi * (c : ℝ) / l)) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
      _ = (c : ℝ) := by field_simp
      _ ≤ _ := hc
  unfold chord
  rw [← mul_sub, abs_mul, abs_of_pos hκ]
  fin_cases i
  · exact key _ _ c1 u1 hd1
  · exact key _ _ s1 u1 hd1
  · exact key _ _ c2 u2 hd2
  · exact key _ _ s2 u2 hd2

/-- The chord coordinates at scale `ℓ = 1/√h` are `√h` times those at scale 1 (§10.2.1). -/
private theorem restartSources_chord_eq (d : RespData l) (i : Fin 4) :
    chord (ellOf d) i = lipW d (chord 1 i) := by
  funext x
  unfold chord lipW ellOf
  rcases eq_or_ne (Real.sqrt d.h) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- The commutator iterates are `ℂ`-homogeneous. -/
private theorem restartSources_iter_smul (w : Site l → ℝ) (c : ℂ) (j : ℕ)
    (A : Matrix (Site l) (Site l) ℂ) : (commW w)^[j] (c • A) = c • (commW w)^[j] A := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold commW
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- `G'_j = 𝔪 ∂^j G` (direct) and `𝔪 ∂^j G*` (reverse). -/
private theorem restartSources_gj (d : RespData l) (w : Site l → ℝ) (j : ℕ) (rev : Bool) :
    gj d w j rev = (d.m : ℂ) • derIter w j (if rev then d.Gᴴ else d.G) := by
  unfold gj gPr derIter
  have e : (commW w)^[j] = (der w)^[j] := rfl
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [restartSources_iter_smul, e]
  · simp only [↓reduceIte, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    rw [restartSources_iter_smul, e]

/-- `z_j(ξ) = √𝔪 · R₀ ∂^j A ξ`, `A = G` or `G*`. -/
private theorem restartSources_zj (d : RespData l) (hm : 0 < d.m) (w : Site l → ℝ) (j : ℕ)
    (rev : Bool) (ξ : Site l → ℂ) :
    zj d w j rev ξ = fun x => ((Real.sqrt d.m : ℝ) : ℂ) *
      ((Rmat d * derIter w j (if rev then d.Gᴴ else d.G)) *ᵥ ξ) x := by
  funext x
  unfold zj Rmat
  rw [restartSources_gj, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]
  have key : Real.sqrt (d.h * d.y x) * d.m = Real.sqrt d.m * Real.sqrt (d.β * d.y x) := by
    have e : d.h * d.y x = d.β * d.y x / d.m := by
      unfold RespData.h
      ring
    rw [e, Real.sqrt_div' _ hm.le]
    have hs : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
    field_simp
    rw [Real.sq_sqrt hm.le]
  have := congrArg (fun r : ℝ => (r : ℂ)) key
  push_cast at this
  linear_combination this * (derIter w j (if rev then d.Gᴴ else d.G) *ᵥ ξ) x

/-- `√(∑|c v|²) = c √(∑|v|²)` for `c ≥ 0`. -/
private theorem restartSources_sqSum (c : ℝ) (hc : 0 ≤ c) (v : Site l → ℂ) :
    Real.sqrt (sqSum fun x => (c : ℂ) * v x) = c * Real.sqrt (l2sq v) := by
  have e : (sqSum fun x => (c : ℂ) * v x) = c ^ 2 * l2sq v := by
    unfold sqSum l2sq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    ring
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- `‖c v‖_{4,c} = c ‖v‖_{4,c}` for `c ≥ 0` and positive weights. -/
private theorem restartSources_wNorm (c : ℝ) (hc : 0 ≤ c) (mass : Site l → ℝ)
    (hmass : ∀ a, 0 < mass a) (v : Site l → ℂ) :
    wNorm 4 mass (fun x => (c : ℂ) * v x) = c * wNorm 4 mass v := by
  unfold wNorm
  have e : (∑ a, mass a ^ (1 - (4 : ℝ) / 2) * ‖(c : ℂ) * v a‖ ^ (4 : ℝ)) =
      c ^ (4 : ℝ) * ∑ a, mass a ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      Real.mul_rpow hc (norm_nonneg _)]
    ring
  have hS : 0 ≤ ∑ a, mass a ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hmass a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  rw [e, Real.mul_rpow (Real.rpow_nonneg hc _) hS, ← Real.rpow_mul hc]
  norm_num

/-- `B_s(ξ) = 𝔪 ‖ξ‖²_𝓑` at regularizer `κ/𝔪`. -/
private theorem restartSources_srcB (d : RespData l) (hm : 0 < d.m) (κ : ℝ) (ξ : Site l → ℂ) :
    srcB d κ ξ = d.m * bNormSq d (κ / d.m) ξ := by
  unfold srcB srcR bNormSq gPr l2sq
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.im_ofReal_mul]
  field_simp

/-- The bound (9.12) of the chord coordinate `w_i` on a space `V` gives the shape of (10.8) on any
`W ⊆ V` at a regularizer `reg ≥ κ/𝔪`, for thresholds `S_j ≥ C_j ≥ 0`. -/
private theorem restartSources_convert (d : RespData l) (hm : 0 < d.m)
    (hR : ∀ ξ, 0 ≤ srcR d ξ) (hmass : ∀ a, 0 < d.mass a) (κ reg : ℝ) (hκ : 0 ≤ κ)
    (hreg : κ / d.m ≤ reg) (m₀ : ℕ) (Cj S : ℕ → ℝ) (hCS : ∀ j, 0 ≤ Cj j ∧ Cj j ≤ S j)
    (i : Fin 4) (V : Submodule ℂ (Site l → ℂ)) (W : Set (Site l → ℂ)) (hW : W ⊆ V)
    (h : SourceBounds d κ (chord 1 i) m₀ Cj V) : ∀ ξ ∈ W,
    (∀ j ≤ m₀, ∀ A ∈ ({d.G, d.Gᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ ξ)) +
          wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ ξ) ≤
        S j * bNorm d reg ξ) ∧
    ∀ j, 1 ≤ j → j ≤ m₀ → ∀ ζ ∈ W,
      ‖star ζ ⬝ᵥ (derIter (chord (ellOf d) i) j d.G *ᵥ ξ)‖ ≤
        S j * bNorm d reg ξ * bNorm d reg ζ := by
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  have hbSq : ∀ ξ, 0 ≤ bNormSq d (κ / d.m) ξ := fun ξ => by
    have h1 : 0 ≤ srcB d κ ξ := by
      unfold srcB
      have := hR ξ
      positivity
    rw [restartSources_srcB d hm] at h1
    exact (mul_nonneg_iff_of_pos_left hm).1 h1
  have hbmono : ∀ ξ, bNorm d (κ / d.m) ξ ≤ bNorm d reg ξ := fun ξ => by
    unfold bNorm bNormSq
    refine Real.sqrt_le_sqrt ?_
    have : 0 ≤ l2sq ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hsB : ∀ ξ, Real.sqrt (srcB d κ ξ) = Real.sqrt d.m * bNorm d (κ / d.m) ξ := fun ξ => by
    rw [restartSources_srcB d hm, Real.sqrt_mul hm.le]
    rfl
  rw [restartSources_chord_eq]
  intro ξ hξ
  obtain ⟨h1, h2⟩ := h ξ (hW hξ) false
  refine ⟨fun j hj A hA => ?_, fun j hj1 hjm ζ hζ => ?_⟩
  · obtain ⟨-, -⟩ := hCS j
    have hrev : ∃ rev : Bool, A = if rev then d.Gᴴ else d.G := by
      rcases hA with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨rev, rfl⟩ := hrev
    have hb := ((h ξ (hW hξ) rev).1 j hj)
    rw [restartSources_zj d hm, restartSources_sqSum _ (Real.sqrt_nonneg _),
      restartSources_wNorm _ (Real.sqrt_nonneg _) _ hmass, hsB, ← mul_add] at hb
    have hb' : Real.sqrt (l2sq ((Rmat d * derIter (lipW d (chord 1 i)) j
        (if rev = true then d.Gᴴ else d.G)) *ᵥ ξ)) + wNorm 4 d.mass ((Rmat d *
        derIter (lipW d (chord 1 i)) j (if rev = true then d.Gᴴ else d.G)) *ᵥ ξ) ≤
        Cj j * bNorm d (κ / d.m) ξ := by
      have e : Cj j * (Real.sqrt d.m * bNorm d (κ / d.m) ξ) =
          Real.sqrt d.m * (Cj j * bNorm d (κ / d.m) ξ) := by ring
      rw [e] at hb
      exact le_of_mul_le_mul_left hb hsm
    obtain ⟨hc0, hcS⟩ := hCS j
    have hb0 : 0 ≤ bNorm d (κ / d.m) ξ := Real.sqrt_nonneg _
    calc _ ≤ Cj j * bNorm d (κ / d.m) ξ := hb'
      _ ≤ Cj j * bNorm d reg ξ := mul_le_mul_of_nonneg_left (hbmono ξ) hc0
      _ ≤ S j * bNorm d reg ξ := mul_le_mul_of_nonneg_right hcS (Real.sqrt_nonneg _)
  · have hp := h2 ζ (hW hζ) j hj1 hjm
    rw [restartSources_gj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm] at hp
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    have e : Real.sqrt (srcB d κ ζ * srcB d κ ξ) =
        d.m * (bNorm d (κ / d.m) ζ * bNorm d (κ / d.m) ξ) := by
      rw [restartSources_srcB d hm, restartSources_srcB d hm,
        show d.m * bNormSq d (κ / d.m) ζ * (d.m * bNormSq d (κ / d.m) ξ) =
          (d.m * d.m) * (bNormSq d (κ / d.m) ζ * bNormSq d (κ / d.m) ξ) by ring,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hm.le, Real.sqrt_mul (hbSq ζ)]
      rfl
    rw [e] at hp
    obtain ⟨hc0, hcS⟩ := hCS j
    have hp' : ‖star ζ ⬝ᵥ (derIter (lipW d (chord 1 i)) j d.G *ᵥ ξ)‖ ≤
        Cj j * (bNorm d (κ / d.m) ζ * bNorm d (κ / d.m) ξ) := by
      have e2 : Cj j * (d.m * (bNorm d (κ / d.m) ζ * bNorm d (κ / d.m) ξ)) =
          d.m * (Cj j * (bNorm d (κ / d.m) ζ * bNorm d (κ / d.m) ξ)) := by ring
      rw [e2] at hp
      exact le_of_mul_le_mul_left hp hm
    have hb0 : ∀ η, 0 ≤ bNorm d (κ / d.m) η := fun _ => Real.sqrt_nonneg _
    have hb1 : ∀ η, 0 ≤ bNorm d reg η := fun _ => Real.sqrt_nonneg _
    calc _ ≤ Cj j * (bNorm d (κ / d.m) ζ * bNorm d (κ / d.m) ξ) := hp'
      _ ≤ Cj j * (bNorm d reg ζ * bNorm d reg ξ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hbmono ζ) (hbmono ξ) (hb0 _) (hb1 _)) hc0
      _ ≤ S j * (bNorm d reg ζ * bNorm d reg ξ) :=
          mul_le_mul_of_nonneg_right hcS (mul_nonneg (hb1 _) (hb1 _))
      _ = S j * bNorm d reg ξ * bNorm d reg ζ := by ring

end Convert

/-- A failure event inside the union of four events that fail with probability `V^{−D−1}` fails
with probability `V^{−D}` (`V = l²`; for `l = 1` the bound is trivial). -/
private theorem restartSources_union4 {Ω : Type*} [MeasurableSpace Ω] (l : ℕ) [NeZero l]
    (μ : Measure Ω) (A bad : Set Ω) (B : Fin 4 → Set Ω) (D : ℝ) (hsub : bad ⊆ ⋃ i, B i)
    (h : ∀ i, CondFail l μ A (B i) (D + 1)) : CondFail l μ A bad D := by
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
    have key : 4 * ((l : ℝ) ^ 2) ^ (-(D + 1)) ≤ ((l : ℝ) ^ 2) ^ (-D) := by
      have e : ((l : ℝ) ^ 2) ^ (-(D + 1)) = ((l : ℝ) ^ 2) ^ (-D) * ((l : ℝ) ^ 2)⁻¹ := by
        rw [neg_add, Real.rpow_add hV0, Real.rpow_neg_one]
      have hpos : 0 < ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_pos_of_pos hV0 _
      have hi : ((l : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ hV0 (by norm_num)]
        linarith
      rw [e]
      nlinarith
    have hx : 0 ≤ ((l : ℝ) ^ 2) ^ (-(D + 1)) := (Real.rpow_pos_of_pos hV0 _).le
    calc μ (A ∩ bad) ≤ μ (⋃ i, A ∩ B i) := by
          refine measure_mono fun ω ⟨ha, hb⟩ => ?_
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hsub hb)
          exact Set.mem_iUnion.2 ⟨i, ha, hi⟩
      _ ≤ ∑ i, μ (A ∩ B i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin 4, ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * μ A :=
          Finset.sum_le_sum fun i _ => h i
      _ = ENNReal.ofReal (4 * ((l : ℝ) ^ 2) ^ (-(D + 1))) * μ A := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
          norm_num
      _ ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * μ A :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal key) le_rfl

/-- `κ_t ≤ e^{C_κ(1+s_r) − λ(t − s_r)}` for `t ≥ s_r` and `λ ≤ 1/100`. -/
private theorem restartSources_kappa_le (Cκ sr lam t : ℝ) (hlam : lam ≤ 1 / 100) (ht : sr ≤ t) :
    kappaReg Cκ sr t ≤ kappaRegL Cκ sr lam t := by
  unfold kappaReg kappaRegL
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
  nlinarith

/-- The restart sources of §18.2 [re:uniform] at a restart node `j'`, `s_r = t_{j'}`: the low
thresholds `S_lo` from the low data, then `C_κ` before the weight, the high data and the
schedule; then the thresholds `S` (equal to `S_lo` through order 30) before the schedule; after
the schedule the volume constants. From `s_r ≥ 203i'`, `log 𝔪 ≤ i'`, the envelope (10.26)
 at level `2s_r` at the restart and the restarted envelope after it, the
comparisons, low moments, `J_{2k} ≤ C_k` and the matrix bounds of the schedule, (10.8)
 holds on `ran Δ + ℂe_x` through order `m₀` with regularizer `κ_t γ`. -/
theorem restart_sources (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D CX : ℝ) (hD : 0 < D) (hCX : 0 < CX) (m₀ k : ℕ) (hm : 32 ≤ m₀)
    (hk : 2 * m₀ + 200 < k) (K0 K60 K120 : ℝ) :
    ∃ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) ∧ ∃ Cκ : ℝ, 0 ≤ Cκ ∧
    ∀ δ Ck : ℝ, 0 < δ → δ ≤ 1 →
    ∃ S : ℕ → ℝ, Monotone S ∧ (∀ j, 1 ≤ S j) ∧ (∀ j : ℕ, j ≤ 30 → S j = Slo j) ∧
    ∀ κm κp : ℝ, 0 < κm → κm ≤ κp → ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
    ∃ a0 cvol : ℝ, 0 < a0 ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ) (i' lam : ℝ) (Gs : ℕ → Spatial.CellGrid l)
      (Δ : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (x : Site l)
      (A : Set (GridSpace (Site l) n Ωs)),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      0 < lam → lam ≤ 1 / 100 → 203 * i' ≤ r.t j' → Real.log (1 / r.γ) ≤ i' →
      Measurable[gridPast (r.k₀ + j')] Δ → (∀ ω, ((Δ ω).rank : ℝ) + 1 ≤ a0 / r.γ) →
      MeasurableSet[gridPast (r.k₀ + j')] A →
      (∀ ω ∈ A, j' < τ ω ∧ EnvLe (r.dat ω j') (2 * r.t j') 0) →
      (∀ ω j, j' ≤ j → j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j) ∧
        EnvLe (r.dat ω j) (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) +
          (r.t j - r.t j') * Real.sqrt r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t j'))))) →
      CondFail l (gridMeasure P) A {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧
        ¬ SourceBoundOn (r.dat ω j) (srcSpace (Δ ω) x)
          (kappaRegL Cκ (r.t j') lam (r.t j) * r.γ) m₀ S} D := by
  obtain ⟨Clow, hClow, HC⟩ := restartSources_core gp.q gp.J gp.Ac gp.KV gp.K40 hgp.1.le hgp.2.1
    aH (D + 1) (by linarith) m₀ k hm hk K0 K60 K120
  obtain ⟨Slo, hSlo⟩ : ∃ Slo : ℕ → ℝ, Slo = fun j =>
      max 1 ((Finset.range (j + 1)).sup' Finset.nonempty_range_add_one Clow) := ⟨_, rfl⟩
  refine ⟨Slo, fun j => by rw [hSlo]; exact le_max_left _ _, 5, by norm_num, ?_⟩
  intro δ Ck hδ0 hδ1
  obtain ⟨Cj, hCj, hCjlo, HD⟩ := HC δ Ck hδ0 hδ1
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun j =>
      max 1 ((Finset.range (j + 1)).sup' Finset.nonempty_range_add_one Cj) := ⟨_, rfl⟩
  have hCS : ∀ j, 0 ≤ Cj j ∧ Cj j ≤ S j := fun j => by
    refine ⟨(hCj j).le, ?_⟩
    rw [hS]
    exact (Finset.le_sup' Cj (Finset.mem_range.2 (Nat.lt_succ_self j))).trans (le_max_right _ _)
  refine ⟨S, fun i j hij => ?_, fun j => by rw [hS]; exact le_max_left _ _, fun j hj => ?_, ?_⟩
  · rw [hS]
    exact max_le_max le_rfl (Finset.sup'_mono _ (Finset.range_subset_range.2 (by omega)) _)
  · rw [hS, hSlo]
    simp only
    congr 1
    exact Finset.sup'_congr _ rfl fun i hi => hCjlo i (by simp at hi; omega)
  intro κm κp hκm hκp sc Amin hv hkk
  obtain ⟨a0, cvol, ha0, hcvol, AF0, HAF⟩ := HD κm κp hκm hκp sc Amin hv hkk
  refine ⟨a0, cvol, ha0, hcvol, max AF0 (D + 1), fun AF hAF => ?_⟩
  obtain ⟨N0, HN⟩ := HAF AF ((le_max_left _ _).trans hAF)
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' i' lam Gs Δ x A hRH hvol hτ halive hlam0 hlam1 hsr hlogi hΔ
    hrank hA hent hnode
  have hAF1 : D + 1 ≤ AF := (le_max_right _ _).trans hAF
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  -- the hypotheses of the run at the exponent `D + 1`
  have hRH' : RunHyps r ⟨gp.q, gp.J, gp.Ac, gp.KV, gp.K40⟩ aH Ng N0 AF (D + 1) := by
    obtain ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, h6, h7⟩ := hRH
    refine ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5, g6, g7, ?_, g9⟩, h6, h7⟩
    have e : max (D + 1 + 2) (AF + 4) = max (D + 2) (AF + 4) := by
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    rw [e]
    exact g8
  -- the frame of `ran Δ + ℂe_x`, measurable at the restart
  obtain ⟨dim0, hdim0⟩ : ∃ dim0 : ℕ, dim0 = ⌊a0 / r.γ⌋₊ := ⟨_, rfl⟩
  have hdim : ∀ ω, (Δ ω).rank + 1 ≤ dim0 := fun ω => by
    rw [hdim0]
    exact Nat.le_floor (by push_cast; exact hrank ω)
  have hdimγ : (dim0 : ℝ) ≤ a0 / r.γ := by
    rw [hdim0]
    exact Nat.floor_le (by positivity)
  obtain ⟨fr, hfr, hsub⟩ := restartSources_frame (gridPast (r.k₀ + j')) Δ hΔ x dim0 hdim
  -- (9.12) for the four chord coordinates
  have Hi := fun i : Fin 4 => HN l n Ωs P r Ng τ j' i' Gs A dim0 fr (chord 1 i) hRH' hvol hτ
    halive hsr hlogi (restartSources_chord_lip i) hdimγ hfr hA hent fun ω j hj1 hj2 =>
      let ⟨a1, a2, a3, a4, a5, a6, _⟩ := hnode ω j hj1 hj2
      ⟨a1, a2, a3, a4, a5, a6⟩
  refine restartSources_union4 l (gridMeasure P) A _ _ D ?_ Hi
  rintro ω ⟨j, hj1, hj2, hnot⟩
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hcon
  push Not at hcon
  refine hnot fun i => ?_
  obtain ⟨hSB, hR, hmass⟩ := hcon i j hj1 hj2
  have htt : r.t j' ≤ r.t j := sourcesSteps_time_mono r.g (by omega)
  have hm : 0 < (r.dat ω j).m := one_div_pos.2 hγ0
  have hreg : kappaReg 5 (r.t j') (r.t j) / (r.dat ω j).m ≤
      kappaRegL 5 (r.t j') lam (r.t j) * r.γ := by
    change kappaReg 5 (r.t j') (r.t j) / (1 / r.γ) ≤ _
    rw [div_div_eq_mul_div, div_one]
    exact mul_le_mul_of_nonneg_right (restartSources_kappa_le _ _ _ _ hlam1 htt) hγ0.le
  exact restartSources_convert (r.dat ω j) hm hR hmass _ _ (sourcesSteps_kappa_pos _ _ _).le hreg
    m₀ Cj S hCS i _ _ (hsub ω) hSB


/-! ## The hypotheses of the restart sources at one point -/

set_option maxHeartbeats 1000000 in
-- the suppliers of (9.12) are applied in one context
/-- `restartSources_core` with the low constants `C_j`, `j ≤ 30`, chosen from the low data before
the order `m₀` and the schedule order `k` (they depend on neither). -/
theorem restartSources_core'' (q KV : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (aH D : ℝ)
    (hD : 0 < D) (K0 K60 K120 : ℝ) :
    ∃ Clow : ℕ → ℝ, (∀ j, 0 < Clow j) ∧
    ∀ (J : ℝ) (m₀ k : ℕ), 32 ≤ m₀ → 2 * m₀ + 200 < k →
    ∀ δ Ck : ℝ, 0 < δ → δ ≤ 1 →
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧ (∀ j : ℕ, j ≤ 30 → Cj j = Clow j) ∧
    ∀ Ac K40 κm κp : ℝ, 0 < κm → κm ≤ κp → ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k
    →
    ∃ a0 cvol : ℝ, 0 < a0 ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (jr : ℕ) (i' : ℝ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (dim0 : ℕ)
      (frame0 : Fin dim0 → GridSpace (Site l) n Ωs → Site l → ℂ) (φ : Site l → ℝ),
      RunHyps r ⟨q, J, Ac, KV, K40⟩ aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ →
      r.AliveBefore τ → 203 * i' ≤ r.t jr → Real.log (1 / r.γ) ≤ i' → IsLip φ →
      (dim0 : ℝ) ≤ a0 / r.γ → (∀ e, Measurable[gridPast (r.k₀ + jr)] (frame0 e)) →
      MeasurableSet[gridPast (r.k₀ + jr)] A →
      (∀ ω ∈ A, jr < τ ω ∧ EnvLe (r.dat ω jr) (2 * r.t jr) 0) →
      (∀ ω j, jr ≤ j → j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j)) →
      CondFail l (gridMeasure P) A {ω | ∃ j, jr ≤ j ∧ j < τ ω ∧
        ¬ (SourceBounds (r.dat ω j) (kappaReg 5 (r.t jr) (r.t j)) φ m₀ Cj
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
  intro J m₀ k hm₀ hk0 δ Ck hδ0 hδ1
  -- the high constants (`30 < j ≤ m₀`), from the order-`k` weight and the high data only
  set Ckm : ℝ := Real.sqrt (2 * max KV 0) *
    Real.sqrt (2 ^ (4 * k) * (|J| + 4 / δ ^ (4 * k))) + 1 with hCkm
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
  intro Ac K40 κm κp hκm hκp sc Amin hv hkk
  set gp : GuardPar := ⟨q, J, Ac, KV, K40⟩ with hgpdef
  have hk : 2 * m₀ + 200 < sc.k := hkk ▸ hk0
  have HKM := restartSources_kernel gp sc δ Amin k hv hkk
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
  -- the operator bound of the initial ratios (§9.1.8), after the schedule
  obtain ⟨Cop, hCop, HOP⟩ := comm_opBound κm κp gp sc δ Amin hv hq0 hq1 hκm hκp
  set Mop : ℝ := max Cop 1 with hMop
  have hMop1 : 1 ≤ Mop := le_max_right _ _
  -- the regularizer of §18.2: `C_κ = 5`, fixed before the weight and the schedule
  obtain ⟨Cκ, hCκ⟩ : ∃ Cκ : ℝ, Cκ = 5 := ⟨5, rfl⟩
  have hCκ0 : 0 < Cκ := by rw [hCκ]; norm_num
  have hCκ1 : 1 / 100 ≤ Cκ := by rw [hCκ]; norm_num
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
  set cvol0 : ℝ := min (min (min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000))
    (cst / (6 * (D + 1)))) (1 / m₁) with hcvol0def
  set cvol : ℝ := min cvol0 (1 / Mop ^ 2) with hcvol
  have hγ0pos : 0 < γ0 := by
    have : 0 ≤ ∑ j ∈ Finset.range (m₀ + 1),
        (max (1 / γN j) 0 + max (1 / γF j) 0 + max (1 / γA j) 0) :=
      Finset.sum_nonneg fun i _ => by positivity
    positivity
  have hm₁pos : 0 < m₁ := by positivity
  have hcvol0 : 0 < cvol := by
    refine lt_min (lt_min (lt_min (lt_min (lt_min (lt_min one_pos hγ0pos) (by positivity))
      (by norm_num)) (by positivity)) (by positivity)) (by positivity)
  have hcvolO : cvol ≤ cvol0 := min_le_left _ _
  have hcvolM : cvol ≤ 1 / Mop ^ 2 := min_le_right _ _
  have hcvol5 : cvol ≤ min (min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000))
      (cst / (6 * (D + 1))) := hcvolO.trans (min_le_left _ _)
  have hcvol4 : cvol ≤ min (min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2)) (1 / 1000) :=
    hcvol5.trans (min_le_left _ _)
  have hcvol3 : cvol ≤ min (min 1 γ0) ((1000 * CR)⁻¹ ^ 2) := hcvol4.trans (min_le_left _ _)
  have hcvol1 : cvol ≤ 1 := hcvol3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcvolγ : cvol ≤ γ0 := hcvol3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcvolR : cvol ≤ (1000 * CR)⁻¹ ^ 2 := hcvol3.trans (min_le_right _ _)
  have hcvolk : cvol ≤ 1 / 1000 := hcvol4.trans (min_le_right _ _)
  have hcvolA : cvol ≤ cst / (6 * (D + 1)) := hcvol5.trans (min_le_right _ _)
  have hcvolm : cvol ≤ 1 / m₁ := hcvolO.trans (min_le_right _ _)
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
  intro l _ n Ωs _ P _ r Ng τ jr i' Gs A dim0 frame0 φ hRH hvol hτ halive hsr hlogi hφ hdim0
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
        ∃ v₀ : ι, ∀ ω, (spanOf fun e => frame v₀ e ω) = spanOf fun e => frame0 e ω :=
    ⟨Unit, inferInstance, fun _ => dim0, fun _ => frame0, fun _ => r.k₀ + jr,
      by simp, fun _ => hdim0, fun _ => ⟨Nat.le_add_right _ _, hjrn⟩, fun _ => rfl,
      fun _ => hfr0, (), fun _ => rfl⟩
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
  set srv : ι → ℝ := fun v => r.t (kr v - r.k₀) with hsrv
  have hsrv0 : ∀ v, 0 ≤ srv v := fun v => sourcesSteps_time_nonneg _ _
  choose! Mn pt hMn hptm hpt using fun v : ι =>
    srcNets_adapted (1 / 2000) (by norm_num) (by norm_num) l (dim v)
  -- the initial ratios at the restart (§18.2): `M²(𝔪/β)e^{2s_r} ≤ e⁻²κ_{s_r}`
  have hinit : ∀ v ω, ω ∈ A →
      SphereTests (r.dat ω (kr v - r.k₀)) (kappaReg Cκ (srv v) (srv v)) φ m₀
        (fun _ => Real.exp (-2)) (fun _ => Real.exp (-4)) (fun _ => Real.exp (-2)) ⊤ := by
    intro v ω hωA
    obtain ⟨hjτ, henv⟩ := hent ω hωA
    have hkrj : kr v - r.k₀ = jr := by
      rw [hkreq v]
      omega
    have hsv : srv v = r.t jr := by simp only [hsrv, hkrj]
    rw [hsv, hkrj]
    obtain ⟨hsym, hdom, hg⟩ := hnodeF ω jr hjτ
    obtain ⟨hcomp, -, -, -, -, hmb⟩ := hnode ω jr le_rfl hjτ
    obtain ⟨-, -, hm, hβ, hν, -⟩ := commOps_root hsym hγ0 hdom
    have hs0 : 0 ≤ r.t jr := sourcesSteps_time_nonneg _ _
    have hop := fun (j : ℕ) (hj : j ≤ m₀) (rev : Bool) =>
      HOP l (r.H0 ω) r.E r.γ (r.t jr) (r.st ω jr).2 φ rev j (Gs jr) hsym hE hγ0 hγ1 hs0 hφ hdom
        hg hcomp hmb (by omega)
    have hMγ : Mop ^ 2 ≤ 1 / r.γ := by
      have h1 : r.γ ≤ 1 / Mop ^ 2 := hγc.trans hcvolM
      have hM0 : 0 < Mop ^ 2 := by positivity
      rw [le_div_iff₀ hM0] at h1
      rw [le_div_iff₀ hγ0]
      linarith
    refine srcCaps_init_core (r.dat ω jr) φ m₀ (kappaReg Cκ (r.t jr) (r.t jr)) Mop
      (Real.exp (2 * r.t jr)) hm hβ (fun a => hν.2.2 a) (sourcesSteps_kappa_pos _ _ _) hMop1
      (fun ξ => (srcR_ward hsym hγ0 hdom 0 φ false ξ 0 le_rfl).2.1)
      (fun a => (le_max_right _ _).trans (henv a).1)
      (fun j hj rev => restartSources_opNorm_mono (hop j hj rev).1 hCop.le (le_max_left _ _))
      (fun j hj rev x => ((hop j hj rev).2 x).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))) ?_
    rw [hCκ]
    exact restartSources_init_arith r.γ (r.t jr) i' Mop hγ0 hγ1 hMγ hlogi hsr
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
  have hsrvt : ∀ v, srv v = gridTime r.g (kr v) := fun v => htk0 _ (hkr v).1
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
      Nat.findGreatest (fun k => gridTime r.g k ≤ srv v + 3 / 4 * (m : ℝ)) n := ⟨_, rfl⟩
  have hkr0 : ∀ v (m : ℕ), gridTime r.g (kr v) ≤ srv v + 3 / 4 * (m : ℝ) := fun v m => by
    rw [← hsrvt v]
    have : (0 : ℝ) ≤ 3 / 4 * (m : ℝ) := by positivity
    linarith
  have hkbf1 : ∀ v m, kr v ≤ kbf v m := fun v m => by
    rw [hkbfdef]
    exact Nat.le_findGreatest (hkr v).2 (hkr0 v m)
  have hkbf2 : ∀ v m, kbf v m ≤ n := fun v m => by
    rw [hkbfdef]
    exact Nat.findGreatest_le n
  have hkbf3 : ∀ v (m : ℕ), gridTime r.g (kbf v m) ≤ srv v + 3 / 4 * (m : ℝ) := fun v m => by
    rw [hkbfdef]
    exact Nat.findGreatest_spec (P := fun k => gridTime r.g k ≤ srv v + 3 / 4 * (m : ℝ))
      (hkr v).2 (hkr0 v m)
  have hkbf4 : ∀ v (m : ℕ), kbf v m < n →
      srv v + 3 / 4 * (m : ℝ) - 1 / 20 < gridTime r.g (kbf v m) := fun v m h => by
    have h1 : ¬ gridTime r.g (kbf v m + 1) ≤ srv v + 3 / 4 * (m : ℝ) := by
      rw [hkbfdef] at h ⊢
      exact Nat.findGreatest_is_greatest (P := fun k => gridTime r.g k ≤ srv v + 3 / 4 * (m : ℝ))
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
    exact Nat.findGreatest_mono (fun k (hk : gridTime r.g k ≤ srv v + 3 / 4 * (m : ℝ)) => by
      show gridTime r.g k ≤ srv v + 3 / 4 * ((m + 1 : ℕ) : ℝ)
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
      (by norm_num) (by linarith [restartSources_cc (r.t j' - gridTime r.g kb) (by linarith)])⟩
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
      refine sourcesSteps_sphere_mono (hinit v ω hωA) (fun j _ => ?_) le_top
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
      SourceBounds (r.dat ω j) (kappaReg Cκ (gridTime r.g (kr v)) (r.t j)) φ m₀ Cj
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
      have htj0 : srv v ≤ r.t j := by
        rw [hsrvt v]
        exact sourcesSteps_time_mono r.g hkrj
      have htT : r.t j ≤ gridTime r.g n := sourcesSteps_time_le r.g _
      obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊(r.t j - srv v) / (3 / 4)⌋₊ := ⟨_, rfl⟩
      have hx0 : 0 ≤ (r.t j - srv v) / (3 / 4) := div_nonneg (by linarith) (by norm_num)
      have hm1 : (m : ℝ) ≤ (r.t j - srv v) / (3 / 4) := hm ▸ Nat.floor_le hx0
      have hm2 : (r.t j - srv v) / (3 / 4) < m + 1 := hm ▸ Nat.lt_floor_add_one _
      rw [le_div_iff₀ (by norm_num)] at hm1
      rw [div_lt_iff₀ (by norm_num)] at hm2
      have hmK : m ≤ K := by
        rw [hm, hK]
        refine Nat.floor_le_floor ?_
        rw [div_le_iff₀ (by norm_num)]
        have := hsrv0 v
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
    (restartSources_vol cst r.γ (pVol l) cvol D hγ0 hD hvol hcvolA)
    (restartSources_m1 cst r.γ m₁ (m₀ : ℝ) hcst0 hγ0 hm₁ (hγc.trans hcvolm) (Nat.cast_nonneg _))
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
  have ht : gridTime r.g (kr v₀) = r.t jr := by
    rw [← htk0 _ (hkr v₀).1, hkreq v₀, Nat.add_sub_cancel_left]
  rw [hspan ω, ht, hCκ] at h
  obtain ⟨hsymj, hdomj, -⟩ := hnodeF ω j hjτ
  exact hnot ⟨h, fun ξ => (srcR_ward hsymj hγ0 hdomj 0 φ false ξ 0 le_rfl).2.1,
    fun a => sourcesSteps_mass_pos hsymj hγ0 hdomj a⟩

/-- `restart_sources` with the low thresholds `S_lo` chosen from the low data before the order
`m₀` and the schedule order `k` (§18.2 [re:uniform]: the low ceilings fix the source bounds through
order 30 before `m'` is chosen). -/
theorem restart_sources'' (q KV : ℝ) (hq : 0 < q ∧ q < 1)
    (aH D : ℝ) (hD : 0 < D) (K0 K60 K120 : ℝ) :
    ∃ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) ∧
    ∀ (J : ℝ) (m₀ k : ℕ), 32 ≤ m₀ → 2 * m₀ + 200 < k →
    ∃ Cκ : ℝ, 0 ≤ Cκ ∧
    ∀ δ Ck : ℝ, 0 < δ → δ ≤ 1 →
    ∃ S : ℕ → ℝ, Monotone S ∧ (∀ j, 1 ≤ S j) ∧ (∀ j : ℕ, j ≤ 30 → S j = Slo j) ∧
    ∀ gp : GuardPar, gp.q = q → gp.KV = KV → gp.J = J → ∀ CX : ℝ, 0 < CX →
    ∀ κm κp : ℝ, 0 < κm → κm ≤ κp → ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
    ∃ a0 cvol : ℝ, 0 < a0 ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ) (i' lam : ℝ) (Gs : ℕ → Spatial.CellGrid l)
      (Δ : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (x : Site l)
      (A : Set (GridSpace (Site l) n Ωs)),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      0 < lam → lam ≤ 1 / 100 → 203 * i' ≤ r.t j' → Real.log (1 / r.γ) ≤ i' →
      Measurable[gridPast (r.k₀ + j')] Δ → (∀ ω, ((Δ ω).rank : ℝ) + 1 ≤ a0 / r.γ) →
      MeasurableSet[gridPast (r.k₀ + j')] A →
      (∀ ω ∈ A, j' < τ ω ∧ EnvLe (r.dat ω j') (2 * r.t j') 0) →
      (∀ ω j, j' ≤ j → j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j) ∧
        EnvLe (r.dat ω j) (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) +
          (r.t j - r.t j') * Real.sqrt r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t j'))))) →
      CondFail l (gridMeasure P) A {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧
        ¬ SourceBoundOn (r.dat ω j) (srcSpace (Δ ω) x)
          (kappaRegL Cκ (r.t j') lam (r.t j) * r.γ) m₀ S} D := by
  obtain ⟨Clow, hClow, HC0⟩ := restartSources_core'' q KV hq.1.le hq.2 aH (D + 1)
    (by linarith) K0 K60 K120
  obtain ⟨Slo, hSlo⟩ : ∃ Slo : ℕ → ℝ, Slo = fun j =>
      max 1 ((Finset.range (j + 1)).sup' Finset.nonempty_range_add_one Clow) := ⟨_, rfl⟩
  refine ⟨Slo, fun j => by rw [hSlo]; exact le_max_left _ _, ?_⟩
  intro J m₀ k hm hk
  have HC := HC0 J m₀ k hm hk
  refine ⟨5, by norm_num, ?_⟩
  intro δ Ck hδ0 hδ1
  obtain ⟨Cj, hCj, hCjlo, HD⟩ := HC δ Ck hδ0 hδ1
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun j =>
      max 1 ((Finset.range (j + 1)).sup' Finset.nonempty_range_add_one Cj) := ⟨_, rfl⟩
  have hCS : ∀ j, 0 ≤ Cj j ∧ Cj j ≤ S j := fun j => by
    refine ⟨(hCj j).le, ?_⟩
    rw [hS]
    exact (Finset.le_sup' Cj (Finset.mem_range.2 (Nat.lt_succ_self j))).trans (le_max_right _ _)
  refine ⟨S, fun i j hij => ?_, fun j => by rw [hS]; exact le_max_left _ _, fun j hj => ?_, ?_⟩
  · rw [hS]
    exact max_le_max le_rfl (Finset.sup'_mono _ (Finset.range_subset_range.2 (by omega)) _)
  · rw [hS, hSlo]
    simp only
    congr 1
    exact Finset.sup'_congr _ rfl fun i hi => hCjlo i (by simp at hi; omega)
  intro gp e1 e2 e3 CX _ κm κp hκm hκp sc Amin hv hkk
  subst e1 e2 e3
  obtain ⟨a0, cvol, ha0, hcvol, AF0, HAF⟩ := HD gp.Ac gp.K40 κm κp hκm hκp sc Amin hv hkk
  refine ⟨a0, cvol, ha0, hcvol, max AF0 (D + 1), fun AF hAF => ?_⟩
  obtain ⟨N0, HN⟩ := HAF AF ((le_max_left _ _).trans hAF)
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' i' lam Gs Δ x A hRH hvol hτ halive hlam0 hlam1 hsr hlogi hΔ
    hrank hA hent hnode
  have hAF1 : D + 1 ≤ AF := (le_max_right _ _).trans hAF
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  -- the hypotheses of the run at the exponent `D + 1`
  have hRH' : RunHyps r ⟨gp.q, gp.J, gp.Ac, gp.KV, gp.K40⟩ aH Ng N0 AF (D + 1) := by
    obtain ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, h6, h7⟩ := hRH
    refine ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5, g6, g7, ?_, g9⟩, h6, h7⟩
    have e : max (D + 1 + 2) (AF + 4) = max (D + 2) (AF + 4) := by
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    rw [e]
    exact g8
  -- the frame of `ran Δ + ℂe_x`, measurable at the restart
  obtain ⟨dim0, hdim0⟩ : ∃ dim0 : ℕ, dim0 = ⌊a0 / r.γ⌋₊ := ⟨_, rfl⟩
  have hdim : ∀ ω, (Δ ω).rank + 1 ≤ dim0 := fun ω => by
    rw [hdim0]
    exact Nat.le_floor (by push_cast; exact hrank ω)
  have hdimγ : (dim0 : ℝ) ≤ a0 / r.γ := by
    rw [hdim0]
    exact Nat.floor_le (by positivity)
  obtain ⟨fr, hfr, hsub⟩ := restartSources_frame (gridPast (r.k₀ + j')) Δ hΔ x dim0 hdim
  -- (9.12) for the four chord coordinates
  have Hi := fun i : Fin 4 => HN l n Ωs P r Ng τ j' i' Gs A dim0 fr (chord 1 i) hRH' hvol hτ
    halive hsr hlogi (restartSources_chord_lip i) hdimγ hfr hA hent fun ω j hj1 hj2 =>
      let ⟨a1, a2, a3, a4, a5, a6, _⟩ := hnode ω j hj1 hj2
      ⟨a1, a2, a3, a4, a5, a6⟩
  refine restartSources_union4 l (gridMeasure P) A _ _ D ?_ Hi
  rintro ω ⟨j, hj1, hj2, hnot⟩
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hcon
  push Not at hcon
  refine hnot fun i => ?_
  obtain ⟨hSB, hR, hmass⟩ := hcon i j hj1 hj2
  have htt : r.t j' ≤ r.t j := sourcesSteps_time_mono r.g (by omega)
  have hm : 0 < (r.dat ω j).m := one_div_pos.2 hγ0
  have hreg : kappaReg 5 (r.t j') (r.t j) / (r.dat ω j).m ≤
      kappaRegL 5 (r.t j') lam (r.t j) * r.γ := by
    change kappaReg 5 (r.t j') (r.t j) / (1 / r.γ) ≤ _
    rw [div_div_eq_mul_div, div_one]
    exact mul_le_mul_of_nonneg_right (restartSources_kappa_le _ _ _ _ hlam1 htt) hγ0.le
  exact restartSources_convert (r.dat ω j) hm hR hmass _ _ (sourcesSteps_kappa_pos _ _ _).le hreg
    m₀ Cj S hCS i _ _ (hsub ω) hSB

/-- `restart_sources` with the low thresholds `S_lo` chosen from the low data before the order
`m₀` and the schedule order `k` (§18.2 [re:uniform]: the low ceilings fix the source bounds through
order 30 before `m'` is chosen). -/
theorem restart_sources' (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D CX : ℝ) (hD : 0 < D) (hCX : 0 < CX) (K0 K60 K120 : ℝ) :
    ∃ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) ∧
    ∀ (m₀ k : ℕ), 32 ≤ m₀ → 2 * m₀ + 200 < k →
    ∃ Cκ : ℝ, 0 ≤ Cκ ∧
    ∀ δ Ck : ℝ, 0 < δ → δ ≤ 1 →
    ∃ S : ℕ → ℝ, Monotone S ∧ (∀ j, 1 ≤ S j) ∧ (∀ j : ℕ, j ≤ 30 → S j = Slo j) ∧
    ∀ κm κp : ℝ, 0 < κm → κm ≤ κp → ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
    ∃ a0 cvol : ℝ, 0 < a0 ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ) (i' lam : ℝ) (Gs : ℕ → Spatial.CellGrid l)
      (Δ : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (x : Site l)
      (A : Set (GridSpace (Site l) n Ωs)),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      0 < lam → lam ≤ 1 / 100 → 203 * i' ≤ r.t j' → Real.log (1 / r.γ) ≤ i' →
      Measurable[gridPast (r.k₀ + j')] Δ → (∀ ω, ((Δ ω).rank : ℝ) + 1 ≤ a0 / r.γ) →
      MeasurableSet[gridPast (r.k₀ + j')] A →
      (∀ ω ∈ A, j' < τ ω ∧ EnvLe (r.dat ω j') (2 * r.t j') 0) →
      (∀ ω j, j' ≤ j → j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j) ∧
        EnvLe (r.dat ω j) (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) +
          (r.t j - r.t j') * Real.sqrt r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t j'))))) →
      CondFail l (gridMeasure P) A {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧
        ¬ SourceBoundOn (r.dat ω j) (srcSpace (Δ ω) x)
          (kappaRegL Cκ (r.t j') lam (r.t j) * r.γ) m₀ S} D := by
  obtain ⟨Slo, h1, H⟩ := restart_sources'' gp.q gp.KV ⟨hgp.1, hgp.2.1⟩ aH D hD K0 K60 K120
  refine ⟨Slo, h1, fun m₀ k a1 a2 => ?_⟩
  obtain ⟨Cκ, h2, H⟩ := H gp.J m₀ k a1 a2
  refine ⟨Cκ, h2, fun δ Ck a3 a4 => ?_⟩
  obtain ⟨S, h3, h4, h5, H⟩ := H δ Ck a3 a4
  exact ⟨S, h3, h4, h5, H gp rfl rfl rfl CX hCX⟩

end Anderson2D.Unif
