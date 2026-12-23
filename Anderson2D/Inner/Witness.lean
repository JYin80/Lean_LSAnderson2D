module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.Rows
public import Anderson2D.ListTests.OfFail
public import Anderson2D.Return.JointRun

/-!
# The witness of a failed last test

The diagonal average at the last time and the protected list of a failed test, §33.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-! ### Sums along chains -/

/-- The forward square has at most `(2h + 2)²` sites. -/
private theorem wit_card_fwdSq (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) :
    ((fwdSq h σ c).card : ℝ) ≤ (2 * h + 2) ^ 2 := by
  have h1 : (fwdSq h σ c).card ≤ (2 * h + 2) ^ 2 := by
    refine Finset.card_image_le.trans ?_
    refine le_trans (Finset.card_le_card_of_injOn (t := Finset.Icc (0 : ℤ) (2 * h + 1) ×ˢ
      Finset.Icc (0 : ℤ) (2 * h + 1)) (fun x => (x.1 + x.2, x.1 - x.2)) ?_ ?_) (le_of_eq ?_)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
      omega
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      ext <;> omega
    · have hc : (Finset.Icc (0 : ℤ) (2 * h + 1)).card = 2 * h + 2 := by
        rw [Int.card_Icc]; omega
      rw [Finset.card_product, hc, sq]
  exact_mod_cast h1

/-- Cauchy–Schwarz on every chain, with a constant term: a function at most `w + c` whose `w` has
square sum at most `U` on the chains. -/
private theorem wit_chain_le {f w : ℤ × ℤ → ℝ} {c U : ℝ} (hw : ∀ z, 0 ≤ w z) (hc : 0 ≤ c)
    (hU : 0 ≤ U) (hf : ∀ z, f z ≤ w z + c) {n h : ℕ} {σ : ℤ} {root : ℤ × ℤ}
    (hsq : ChainLe (fun z => w z ^ 2) n h σ root U) :
    ChainLe f n h σ root ((2 * h + 2) * √(n * U) + n * (2 * h + 2) ^ 2 * c) := by
  intro m hm step hstep
  set Q : Fin m → Finset (ℤ × ℤ) := fun b => fwdSq h σ (chainPt root σ step b) with hQ
  have hcard : ∑ b, ((Q b).card : ℝ) ≤ n * (2 * h + 2) ^ 2 := by
    calc ∑ b, ((Q b).card : ℝ) ≤ ∑ _b : Fin m, (2 * (h : ℝ) + 2) ^ 2 :=
          Finset.sum_le_sum fun b _ => wit_card_fwdSq h σ _
      _ = m * (2 * h + 2) ^ 2 := by simp
      _ ≤ n * (2 * h + 2) ^ 2 := by gcongr
  have hcs : (∑ b, ∑ z ∈ Q b, w z) ^ 2 ≤
      (∑ b, ((Q b).card : ℝ)) * ∑ b, ∑ z ∈ Q b, w z ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.sigma Q) (fun _ => (1 : ℝ))
      (fun p => w p.2)
    simp only [one_mul, one_pow, Finset.sum_sigma, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sigma, Nat.cast_sum] at this
    exact this
  have h1 : ∑ b, ∑ z ∈ Q b, w z ≤ (2 * h + 2) * √(n * U) := by
    refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun z _ => hw z)
      (by positivity) two_ne_zero).1 (hcs.trans ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (∑ b, ((Q b).card : ℝ)) * ∑ b, ∑ z ∈ Q b, w z ^ 2
        ≤ (n * (2 * h + 2) ^ 2 : ℝ) * U := mul_le_mul hcard (hsq m hm step hstep)
          (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun z _ => sq_nonneg _) (by positivity)
      _ = (2 * (h : ℝ) + 2) ^ 2 * (n * U) := by ring
  calc ∑ b, ∑ z ∈ Q b, f z ≤ ∑ b, ∑ z ∈ Q b, (w z + c) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun z _ => hf z
    _ = (∑ b, ∑ z ∈ Q b, w z) + (∑ b, ((Q b).card : ℝ)) * c := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_right hcard hc)

/-- The potentials with a chain of large square sum. -/
def witness_bad (l nn h : ℕ) (B : ℝ) : Set (Site l → ℝ) :=
  {x | ∃ root : ℤ × ℤ, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    ¬ ChainLe (fun z => x (toSite l z) ^ 2) nn h σ root B}

/-- They form a measurable set. -/
private theorem wit_bad_meas (l nn h : ℕ) (B : ℝ) : MeasurableSet (witness_bad l nn h B) := by
  have : witness_bad l nn h B = ⋃ root : ℤ × ℤ, ⋃ σ : ℤ, ⋃ _ : σ = 1 ∨ σ = -1,
      ⋃ m : ℕ, ⋃ _ : m ≤ nn, ⋃ step : Fin m → ℤ × ℤ, ⋃ _ : ∀ i, ForwardStep h (step i),
        {x | B < ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), x (toSite l z) ^ 2} := by
    ext x
    simp [witness_bad, ChainLe]
  rw [this]
  refine MeasurableSet.iUnion fun root => MeasurableSet.iUnion fun σ => MeasurableSet.iUnion
    fun _ => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion
    fun step => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const (by fun_prop)

/-- The chain bound of (25.10) [low:A:10] for a potential with the native Gaussian law
`N(0, γ(1 − e^{−t}))`. -/
private theorem wit_law : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (v : Ω → Site l → ℝ) (M γ t : ℝ) (nn h : ℕ), Measurable v →
    μ.map v = Measure.pi (fun _ : Site l => gaussianReal 0 (γ - remVar γ t).toNNReal) →
    2 < M → 0 < γ → γ ≤ 2 / M → 0 < t → 1 ≤ h → 10 * nn * h + 10 * h < l →
    μ {ω | v ω ∈ witness_bad l nn h (C * (pVol l + nn * ((h : ℝ) + 1) ^ 2) / M)} ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-61 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := diag_last 61 (by norm_num)
  refine ⟨C, hC, fun l _ Ω _ μ v M γ t nn h hv hlaw hM hγ hγM ht hh hl => ?_⟩
  let g : GridNodes 1 := ⟨![0, t], rfl, Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i; exact ht⟩
  let P : Fin 2 → Measure Unit := fun _ => Measure.dirac ()
  have h1 := H l 1 (fun _ => Unit) P g M γ 1 nn h hM hγ hγM hh hl Set.univ MeasurableSet.univ
  set S := witness_bad l nn h (C * (pVol l + nn * ((h : ℝ) + 1) ^ 2) / M) with hS
  have hX := gridX_law (ι := Site l) P g hγ 1
  have hXm : Measurable (gridX (ι := Site l) (Ωs := fun _ : Fin 2 => Unit) g γ 1) := by
    refine Measurable.of_eval fun x => Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · fun_prop
    · exact measurable_const
  have h2 : (gridMeasure P).map (gridX (ι := Site l) g γ 1) = μ.map v := by
    rw [hlaw]
    exact hX
  have h3 : {ω | v ω ∈ S} = v ⁻¹' S := rfl
  rw [h3, ← Measure.map_apply hv (wit_bad_meas l nn h _), ← h2,
    Measure.map_apply hXm (wit_bad_meas l nn h _)]
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure stdGauss; infer_instance
  rw [Set.univ_inter, measure_univ, mul_one] at h1
  exact h1

/-! ### Scales -/

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem wit_dPow {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- `A log M ≤ M^r` eventually, for `r > 0`. -/
private theorem wit_log_rpow (A : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ M in atTop, A * Real.log M ≤ M ^ r := by
  have hK : (0 : ℝ) < |A| + 1 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg h1
  rw [Real.norm_of_nonneg hΛ, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_div,
    inv_mul_eq_div, le_div_iff₀ hK] at hM
  have := mul_le_mul_of_nonneg_left (le_abs_self A) hΛ
  nlinarith

/-- `M^{1/2} ≤ T` and `A log M ≤ √T` eventually. -/
private theorem wit_time (A : ℝ) : ∀ᶠ M in atTop, A * Real.log M ≤ √(lastTime M) ∧
    1 ≤ lastTime M ∧ √M ≤ lastTime M := by
  filter_upwards [wit_log_rpow A (r := 1 / 4) (by norm_num), eventually_ge_atTop (1 : ℝ)]
    with M hA h1
  have hM0 : 0 < M := by linarith
  have hT : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime
    rw [wit_dPow hM0.le]
    nth_rw 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    norm_num
  have h2 : √M ≤ lastTime M := by
    rw [hT, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  refine ⟨hA.trans ?_, (Real.one_le_sqrt.2 h1).trans h2, h2⟩
  refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h2)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, Real.sqrt_eq_rpow]
  norm_num

/-- The sizes of the last lists: `n_*`, `h₀ = ⌊H log 𝔪⌋` and `H`. -/
private theorem wit_sizes : ∀ᶠ M in atTop, 32 ≤ M ∧ 3 ≤ Real.log M ∧ √M ≤ lastCount M ∧
    (lastCount M : ℝ) ≤ M ∧ 2 ≤ listBlock M ∧ ∀ η, 0 ≤ η → η ≤ M⁻¹ →
      2 * listBlock M ≤ stepM M η ∧ stepM M η ≤ listStep M ∧ (stepM M η : ℝ) ≤ M ∧
      ((20 * lastCount M * stepM M η + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (lastCount M / 50) := by
  filter_upwards [cen_schedule_eventually (ε := 1) (C₁ := 1) (R := 2) one_pos one_pos one_lt_two,
    eventually_ge_atTop (32 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0 : ℝ) < 135 / 100000 / 10000 by norm_num)).eventually_ge_atTop 2,
    wit_log_rpow 1 (r := 1 / 2) (by norm_num), wit_log_rpow 300 (r := 1 / 2) (by norm_num)]
    with M hs hM hΛ h4 hD hL1 hL2
  obtain ⟨-, -, -, -, -, -, -, -, hlo, -⟩ := hs
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hsq : √M = M ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow M
  have hsqM : √M * √M = M := Real.mul_self_sqrt hM0.le
  have hs1 : 1 ≤ √M := Real.one_le_sqrt.2 hM1
  rw [← hsq] at hL1 hL2
  have hHb : 2 ≤ listBlock M := by
    unfold listBlock
    rw [wit_dPow hM0.le]
    exact Nat.le_floor (by exact_mod_cast hD)
  have hHb' : (2 : ℝ) ≤ listBlock M := by exact_mod_cast hHb
  have hHbu : (listBlock M : ℝ) ≤ √M := by
    unfold listBlock
    refine (Nat.floor_le (by rw [wit_dPow hM0.le]; positivity)).trans ?_
    rw [wit_dPow hM0.le, hsq]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hnn : √M ≤ lastCount M := by
    have h1 : 2 * √M ≤ M * dPow M (-(155 / 100000)) := by
      rw [wit_dPow hM0.le]
      nth_rw 2 [← Real.rpow_one M]
      rw [← Real.rpow_add hM0]
      calc 2 * √M ≤ M ^ (1 / 4 : ℝ) * M ^ (1 / 2 : ℝ) := by rw [hsq]; gcongr
        _ = M ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hM0]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    linarith
  have hnu : (lastCount M : ℝ) ≤ M := by
    unfold lastCount
    refine (Nat.floor_le (div_nonneg (mul_nonneg hM0.le (by rw [wit_dPow hM0.le]; positivity))
      (by linarith))).trans ?_
    refine (div_le_self (mul_nonneg hM0.le (by rw [wit_dPow hM0.le]; positivity))
      (by linarith)).trans ?_
    refine mul_le_of_le_one_right hM0.le ?_
    rw [wit_dPow hM0.le]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  refine ⟨hM, hΛ, hnn, hnu, hHb, fun η h0 h1 => ?_⟩
  obtain ⟨hm1, hm2⟩ := Regrade.massM_bounds hM1 h0 h1
  have hm0 : 0 < Regrade.massM M η := by linarith
  have hlogm : 2 ≤ Real.log (Regrade.massM M η) := by
    have h2 := Real.log_le_log (by positivity) hm1
    rw [Real.log_div hM0.ne' two_ne_zero] at h2
    linarith [Real.log_two_lt_d9]
  have hlogm' : Real.log (Regrade.massM M η) ≤ Real.log M := Real.log_le_log hm0 hm2
  have hle : stepM M η ≤ listStep M :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left hlogm' (by linarith))
  have hhM : (stepM M η : ℝ) ≤ M := by
    have h2 : (listStep M : ℝ) ≤ listBlock M * Real.log M :=
      Nat.floor_le (mul_nonneg (by linarith) (by linarith))
    have h3 : (stepM M η : ℝ) ≤ listStep M := by exact_mod_cast hle
    calc (stepM M η : ℝ) ≤ listBlock M * Real.log M := h3.trans h2
      _ ≤ √M * √M := mul_le_mul hHbu (by linarith) (by linarith) (by linarith)
      _ = M := hsqM
  refine ⟨?_, hle, hhM, ?_⟩
  · refine Nat.le_floor ?_
    push_cast
    nlinarith
  · have hn0 : (0 : ℝ) ≤ lastCount M := Nat.cast_nonneg _
    have hh0 : (0 : ℝ) ≤ stepM M η := Nat.cast_nonneg _
    have h2 : (20 * lastCount M * stepM M η + 1 : ℝ) ≤ M ^ 3 := by
      have h3 : (lastCount M : ℝ) * stepM M η ≤ M * M := mul_le_mul hnu hhM hh0 hM0.le
      nlinarith [mul_pos hM0 hM0]
    push_cast
    calc (20 * lastCount M * stepM M η + 1 : ℝ) ^ 2 ≤ (M ^ 3) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
      _ = Real.exp (6 * Real.log M) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hM0]
          ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- A larger constant in the central range. -/
private theorem wit_range {C B M K p : ℝ} (hC : 0 < C) (hCB : C ≤ B) (h : CenRange C M K p) :
    0 < K ∧ CenRange B M K p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hM0 : 0 < M := by
    by_contra hM
    have h6 : 0 ≤ C * (M / Real.log M) := by linarith
    have h7 : M / Real.log M ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hM) (by linarith)
    nlinarith
  have hq : 0 < M / Real.log M := div_pos hM0 (by linarith)
  have hK : 0 < K := by
    by_contra hK
    nlinarith
  exact ⟨hK, h1, h2.trans (by gcongr), h3.trans (by gcongr), h4, h5.trans (by gcongr)⟩

/-- The constants of the order, with the size `M` chosen after all of them. -/
private theorem wit_order {Q : CenPar → ℝ → ℝ → Prop}
    (hQ : ∀ pr : CenPar, 1 < pr.C₁ → 1 < pr.Rs → 0 < pr.c₃ → 1 ≤ pr.H₃ → 0 < pr.cv → ∀ e : ℝ,
      ∀ᶠ M in atTop, Q pr e M) : InOrder Q := by
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => Eventually.of_forall fun H₂ => Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with C₁ hC
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Rs hR
  refine Eventually.of_forall fun c₂ => ?_
  filter_upwards [self_mem_nhdsWithin] with c₃ (hc : 0 < c₃)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₃ hH e _
  filter_upwards [self_mem_nhdsWithin] with cv (hcv : 0 < cv)
  exact Eventually.of_forall fun AF => Eventually.of_forall fun N0 => hQ _ hC hR hc hH hcv e

/-! ### The state at the last time -/

/-- The field of a state has nonnegative imaginary part. -/
private theorem wit_root_im {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (x : Site l) : 0 ≤ (rootField' H0 E γ p x).im := by
  unfold rootField'
  split_ifs with h
  · obtain ⟨q, hq⟩ := (show ∃ ν q, _ from h).choose_spec
    exact (hq.1.2.2 x).le
  · simp

/-- The excess variance is at most `1/M` at the volumes of §33. -/
private theorem wit_excess : ∀ᶠ M in atTop, ∀ o : Obs, 100 * lastTime M ≤ pVol (hostSide o M) →
    0 ≤ excessVar o M ∧ excessVar o M ≤ M⁻¹ := by
  filter_upwards [excessVar_le_rpow 1 (b := 1) one_pos, wit_time 1, eventually_gt_atTop (1 : ℝ)]
    with M h1 hT hM o hp
  have hM0 : 0 < M := by linarith
  have h2 := h1 .transmission trivial
  rw [Real.rpow_neg_one] at h2
  cases o with
  | transmission => exact ⟨(Real.exp_pos _).le, h2⟩
  | spectral b E =>
    set L := hostSide (.spectral b E) M with hL
    have hL1 : 1 ≤ L := (hostSide_props (.spectral b E) hM0).1
    have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast hL1
      positivity
    have he : excessVar (.spectral b E) M = ((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) := by
      unfold excessVar hostVol
      push_cast
      rfl
    rw [he]
    refine ⟨Real.rpow_nonneg hL0.le _, ?_⟩
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_log (inv_pos.2 hM0), Real.log_inv]
    refine Real.exp_le_exp.2 ?_
    unfold pVol at hp
    have h3 : √(lastTime M) ≤ lastTime M := by
      rw [Real.sqrt_le_left (by linarith [hT.2.1])]
      nlinarith [hT.2.1]
    linarith [hT.1, hT.2.1]

/-- The side of the torus is at least `M⁴`. -/
private theorem wit_side : ∀ᶠ M in atTop, ∀ L : ℕ, 100 * lastTime M ≤ pVol L → M ^ 4 ≤ (L : ℝ) := by
  filter_upwards [wit_time 1, eventually_gt_atTop (1 : ℝ)] with M hT hM L hp
  have hM0 : 0 < M := by linarith
  have h3 : √(lastTime M) ≤ lastTime M := by
    rw [Real.sqrt_le_left (by linarith [hT.2.1])]
    nlinarith [hT.2.1]
  have hL0 : (0 : ℝ) < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · unfold pVol at hp
      norm_num at hp
      linarith [hT.2.1]
    · exact_mod_cast h
  unfold pVol at hp
  rw [Real.log_pow] at hp
  push_cast at hp
  have h4 : 4 * Real.log M ≤ Real.log L := by linarith [hT.1, hT.2.1]
  rw [← Real.log_le_log_iff (by positivity) hL0, Real.log_pow]
  exact_mod_cast h4

namespace CenHost

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- The incoming trace at `T` as the state of the last leg. -/
private theorem wit_dT (ok : h.OK lo pr e M) (ω : h.Ω) :
    h.dT pr M ω = stateData' ((h.R.leg (pr.J M)).H0 ω) 0 (1 / h.K M)
      (((h.R.leg (pr.J M)).st ω (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M))).2, lastTime M) := by
  have h1 := (uniform_datAt_ret h.R ok.coh (pr.J M) ω).1
  rw [ok.scale.1, ok.scale.2] at h1
  rw [← ok.nodes.2.1]
  exact h1

/-- `𝔪 = (M⁻¹ + η_f)⁻¹` lies between `M/2` and `M`, and `K = 𝔪/Y > 0`. -/
private theorem wit_mass (ok : h.OK lo pr e M) (hM : 1 ≤ M) (hY : 0 < h.Y)
    (hη : ∀ o : Obs, 100 * lastTime M ≤ pVol (hostSide o M) →
      0 ≤ excessVar o M ∧ excessVar o M ≤ M⁻¹) :
    (0 ≤ excessVar h.o M ∧ excessVar h.o M ≤ M⁻¹) ∧ M / 2 ≤ h.mass M ∧ h.mass M ≤ M ∧
      0 < h.K M := by
  have h1 := hη h.o (by rw [← ok.side]; exact ok.vol.2)
  have h2 := Regrade.massM_bounds hM h1.1 h1.2
  have h3 : h.mass M = Regrade.massM M (excessVar h.o M) := rfl
  rw [← h3] at h2
  exact ⟨h1, h2.1, h2.2, div_pos (by linarith) hY⟩

/-- On the event of (33.9) [inner:entry] the field at `T` is at most `Z₀`. -/
private theorem wit_nu_le (ok : h.OK lo pr e M) (ω : h.Ω) {t : ℝ}
    (hcap : LogCapLe (h.dT pr M ω) t) (x : Site h.L) : ‖(h.dT pr M ω).ν x‖ ≤ Real.exp t := by
  have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
  have h2 : 0 ≤ (h.dT pr M ω).y x := by
    rw [wit_dT ok ω]
    exact wit_root_im _ _ _ _ x
  have h3 : 0 ≤ 1 / (h.dT pr M ω).y x := by positivity
  linarith

end CenHost

/-- `log Z₀ ≤ τ_*T/10⁵`, `n_* ≤ τ_*T/10⁵`, `(n_* + log Z₀) h₀` small against `M`, and `log Z₀` above
`A log M`, uniformly in the central range. -/
private theorem wit_logZ {C₁ Rs c₃ H₃ C A : ℝ} (hC₁ : 1 < C₁) (hRs : 1 < Rs) (hc : 0 < c₃)
    (hH : 1 ≤ H₃) (hC : 0 < C) : ∀ᶠ M in atTop, ∀ K p : ℝ, CenRange C M K p →
      let Z := H₃ * (levelTime C₁ Rs M (cenJ C₁ Rs M) + √(lastTime M) + lastTime M / √K +
        Real.log M)
      A * Real.log M ≤ Z ∧ Z ≤ cenTau c₃ M * lastTime M / 10 ^ 5 ∧ Z ≤ lastTime M / 2 ∧
        10 ^ 5 * (lastCount M : ℝ) ≤ cenTau c₃ M * lastTime M ∧ 0 < cenTau c₃ M ∧
        cenTau c₃ M ≤ 1 ∧ 10 ^ 4 * ((lastCount M + Z) * listStep M) ≤ M := by
  have hB : 1 ≤ max (max 1 H₃) C := (le_max_left _ _).trans (le_max_left _ _)
  have hτ : ∀ᶠ M in atTop, cenTau c₃ M ≤ 1 ∧ 0 < M := by
    have h0 : Tendsto (fun M : ℝ => c₃ * M ^ (-(8 / 100000 / 10000) : ℝ)) atTop (𝓝 (c₃ * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num)).const_mul c₃
    rw [mul_zero] at h0
    filter_upwards [h0.eventually_le_const one_pos, eventually_gt_atTop (0 : ℝ)] with M h1 h2
    refine ⟨?_, h2⟩
    unfold cenTau
    rw [wit_dPow h2.le]
    convert h1 using 3
    norm_num
  filter_upwards [inner_rows hC₁ hRs hc hB (show (0 : ℝ) < 1 / 10 ^ 4 by norm_num), hτ, wit_time A,
    eventually_gt_atTop (1 : ℝ)] with M hr hτ hT hM K p hKp
  intro Z
  obtain ⟨hK, hr'⟩ := wit_range hC (le_max_right (max 1 H₃) C) hKp
  obtain ⟨-, -, -, -, -, -, -, r8, -, -, -, -, r13, r14, -, -, -⟩ := hr K p hr'
  have hΛ : 1 ≤ Real.log M := hKp.1
  have hM0 : 0 < M := hτ.2
  have hTJ : 0 ≤ levelTime C₁ Rs M (cenJ C₁ Rs M) := by
    unfold levelTime
    positivity
  have hq : 0 ≤ lastTime M / √K := by have := hT.2.1; positivity
  have hs0 : 0 ≤ √(lastTime M) := Real.sqrt_nonneg _
  have hτ0 : 0 < cenTau c₃ M := mul_pos hc (by rw [wit_dPow hM0.le]; positivity)
  have hZ0 : 0 ≤ Z := by positivity
  set ζ := max (max 1 H₃) C * (levelTime C₁ Rs M (cenJ C₁ Rs M) + √(lastTime M) +
    lastTime M / √K + Real.log M) with hζ
  have hZζ : Z ≤ ζ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
    (by linarith)
  have hR : cenR c₃ M = cenTau c₃ M * lastTime M / 1000 := rfl
  rw [hR] at r8 r13
  have hZ1 : Z ≤ cenTau c₃ M * lastTime M / 10 ^ 5 := by
    have h1 : ζ ≤ ζ * Real.log M := le_mul_of_one_le_right (hZ0.trans hZζ) hΛ
    have h2 : 0 ≤ cenTau c₃ M * lastTime M := mul_nonneg hτ0.le (by linarith [hT.2.1])
    linarith
  have hn0 : (0 : ℝ) ≤ lastCount M := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ listStep M := Nat.cast_nonneg _
  refine ⟨?_, hZ1, ?_, ?_, hτ0, hτ.1, ?_⟩
  · have h1 : A * Real.log M ≤ levelTime C₁ Rs M (cenJ C₁ Rs M) + √(lastTime M) +
        lastTime M / √K + Real.log M := by linarith [hT.1]
    exact h1.trans (le_mul_of_one_le_left (by linarith) hH)
  · have h1 : cenTau c₃ M * lastTime M ≤ lastTime M :=
      mul_le_of_le_one_left (by linarith [hT.2.1]) hτ.1
    linarith [hT.2.1]
  · have h1 : (lastCount M : ℝ) ≤ max (max 1 H₃) C * lastCount M := le_mul_of_one_le_left hn0 hB
    have h2 : 0 ≤ cenTau c₃ M * lastTime M := mul_nonneg hτ0.le (by linarith [hT.2.1])
    linarith
  · have h1 : (lastCount M + Z) * listStep M ≤ (lastCount M + ζ) * listStep M := by gcongr
    have h2 : (lastCount M + ζ) * listStep M ≤
        max (max 1 H₃) C * ((lastCount M + ζ) * listStep M) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) hh0) hB
    linarith

/-! ### The diagonal average -/

/-- A larger bound on the chains. -/
private theorem wit_chain_mono {w : ℤ × ℤ → ℝ} {n h : ℕ} {σ : ℤ} {root : ℤ × ℤ} {B B' : ℝ}
    (hB : B ≤ B') (hw : ChainLe w n h σ root B) : ChainLe w n h σ root B' :=
  fun m hm step hs => (hw m hm step hs).trans hB

/-- The average of §33.5 from the scales of (25.10) [low:A:10]. -/
private theorem wit_average {C n h M p c u T : ℝ} (hC : 0 < C) (hn : 1 ≤ n) (hh : 1 ≤ h)
    (hM : 0 < M) (hp : 0 ≤ p) (hc : c ≤ |u| + Real.exp (-(T / 2)))
    (hrow : (4 * √C + 4) * ((h + 1) ^ 2 * (1 / √M + |u| + Real.exp (-(T / 2))) +
      h * √(p / (n * M))) ≤ 1 / 10 ^ 5) :
    (2 * h + 2) * √(n * (C * (p + n * (h + 1) ^ 2) / M)) + n * (2 * h + 2) ^ 2 * c ≤
      n / 10 ^ 5 := by
  have hn0 : 0 < n := by linarith
  have hs0 : 0 < √M := Real.sqrt_pos.2 hM
  have h1 : √(n * (C * (p + n * (h + 1) ^ 2) / M)) ≤
      n * (√C * (√(p / (n * M)) + (h + 1) / √M)) := by
    refine Real.sqrt_le_left (by positivity) |>.2 ?_
    have e1 : √C ^ 2 = C := Real.sq_sqrt hC.le
    have e2 : √(p / (n * M)) ^ 2 = p / (n * M) := Real.sq_sqrt (by positivity)
    have e3 : ((h + 1) / √M) ^ 2 = (h + 1) ^ 2 / M := by rw [div_pow, Real.sq_sqrt hM.le]
    have e4 : n * (C * (p + n * (h + 1) ^ 2) / M) =
        n ^ 2 * (C * (p / (n * M) + (h + 1) ^ 2 / M)) := by field_simp
    have e5 : p / (n * M) + (h + 1) ^ 2 / M ≤ (√(p / (n * M)) + (h + 1) / √M) ^ 2 := by
      have : 0 ≤ √(p / (n * M)) * ((h + 1) / √M) := by positivity
      nlinarith
    rw [e4, mul_pow, mul_pow, e1]
    gcongr
  have h2 : (2 * h + 2) * √(n * (C * (p + n * (h + 1) ^ 2) / M)) ≤
      n * (4 * √C * (h * √(p / (n * M))) + 2 * √C * ((h + 1) ^ 2 * (1 / √M))) := by
    calc _ ≤ (2 * h + 2) * (n * (√C * (√(p / (n * M)) + (h + 1) / √M))) := by gcongr
      _ = n * (2 * (h + 1) * √C * √(p / (n * M)) + 2 * √C * ((h + 1) ^ 2 * (1 / √M))) := by
          ring
      _ ≤ _ := by
          gcongr n * (?_ + _)
          have : 0 ≤ √C * √(p / (n * M)) := by positivity
          nlinarith
  have hE : 0 < Real.exp (-(T / 2)) := Real.exp_pos _
  have h3 : n * (2 * h + 2) ^ 2 * c ≤ n * (4 * ((h + 1) ^ 2 * (|u| + Real.exp (-(T / 2))))) := by
    calc _ ≤ n * (2 * h + 2) ^ 2 * (|u| + Real.exp (-(T / 2))) := by gcongr
      _ = _ := by ring
  have h4 : 4 * √C * (h * √(p / (n * M))) + 2 * √C * ((h + 1) ^ 2 * (1 / √M)) +
      4 * ((h + 1) ^ 2 * (|u| + Real.exp (-(T / 2)))) ≤ 1 / 10 ^ 5 := by
    refine le_trans ?_ hrow
    have a1 : 0 ≤ √C := Real.sqrt_nonneg _
    have a2 : 0 ≤ h * √(p / (n * M)) := by positivity
    have a3 : 0 ≤ (h + 1) ^ 2 * (1 / √M) := by positivity
    have a4 : 0 ≤ (h + 1) ^ 2 * (|u| + Real.exp (-(T / 2))) := by positivity
    nlinarith [mul_nonneg a1 a3, mul_nonneg a1 a4]
  calc _ ≤ n * (4 * √C * (h * √(p / (n * M))) + 2 * √C * ((h + 1) ^ 2 * (1 / √M))) +
        n * (4 * ((h + 1) ^ 2 * (|u| + Real.exp (-(T / 2))))) := add_le_add h2 h3
    _ = n * (4 * √C * (h * √(p / (n * M))) + 2 * √C * ((h + 1) ^ 2 * (1 / √M)) +
        4 * ((h + 1) ^ 2 * (|u| + Real.exp (-(T / 2))))) := by ring
    _ ≤ n * (1 / 10 ^ 5) := mul_le_mul_of_nonneg_left h4 hn0.le
    _ = n / 10 ^ 5 := by ring

/-- the native potential at `T` on all chains. -/
theorem inner_diag' (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun _ pr _ M h =>
    h.μ {ω | LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
      ∃ S ∈ h.last pr M ω, ¬ h.DiagGood pr M ω S} ≤ h.small := by
  obtain ⟨C, hC, H⟩ := wit_law
  have hcq : 0 < lo.cq := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCq : 1 ≤ lo.Cq := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine Eventually.of_forall fun kt => Eventually.of_forall fun sl => Eventually.of_forall
    fun c => Eventually.of_forall fun cx => wit_order fun pr hC₁ hRs hc₃ hH₃ hcv e => ?_
  filter_upwards [wit_sizes, wit_excess, wit_side, wit_time 1,
    wit_logZ (A := 1) (C := lo.Cq + 1) hC₁ hRs hc₃ hH₃ (by linarith),
    cen_diag_rows (ε := 1) (B := 4 * √C + 4) (δ := 1 / 10 ^ 5) one_pos hC₁ hRs
      (by linarith [Real.sqrt_nonneg C]) (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / lo.cq + 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (lo.Cq + 1)]
    with M hs hη hL hT hZ hrow hΛc hΛC h ok
  obtain ⟨hM2, hΛ, hnn, hnM, hHb, hs⟩ := hs
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hs1 : 1 ≤ √M := Real.one_le_sqrt.2 hM1
  have hrange : CenRange (lo.Cq + 1) M (h.K M) (pVol h.L) := ok.range.1
  have hYc : lo.cq * Real.log M ≤ h.Y := ok.range.2.1
  have hY1 : 1 < h.Y := by
    refine lt_of_lt_of_le ?_ hYc
    have h1 := mul_le_mul_of_nonneg_left hΛc hcq.le
    rw [mul_add, mul_one_div_cancel hcq.ne'] at h1
    linarith
  have hY : 0 < h.Y := by linarith
  obtain ⟨hη', hm1, hm2, hK⟩ := CenHost.wit_mass ok hM1 hY hη
  obtain ⟨hh2, -, hhM, -⟩ := hs _ hη'.1 hη'.2
  have hh1 : 1 ≤ h.step M := le_trans (by omega) hh2
  have hh1' : (1 : ℝ) ≤ h.step M := by exact_mod_cast hh1
  have hn1 : (1 : ℝ) ≤ lastCount M := hs1.trans hnn
  have hm0 : 0 < h.mass M := by linarith
  have hT1 : 1 ≤ lastTime M := hT.2.1
  obtain ⟨-, -, hZT, -⟩ := hZ _ _ hrange
  have hside : 10 * lastCount M * h.step M + 10 * h.step M < h.L := by
    have h1 := hL h.L ok.vol.2
    have h2 : (lastCount M : ℝ) * h.step M ≤ M * M :=
      mul_le_mul hnM hhM (Nat.cast_nonneg _) hM0.le
    have h3 : (10 * lastCount M * h.step M + 10 * h.step M : ℝ) < M ^ 4 := by
      have h5 : (h.step M : ℝ) ≤ M := hhM
      have h6 : 32 * M ≤ M * M := by gcongr
      have h7 : (M * M) * 1024 ≤ (M * M) * (M * M) := by
        gcongr
        nlinarith
      nlinarith
    exact_mod_cast h3.trans_le h1
  -- the law of the native potential
  set v : h.Ω → Site h.L → ℝ := fun ω => h.v ω (h.kT pr M) with hv
  have hlaw : h.μ.map v = Measure.pi fun _ : Site h.L => gaussianReal 0
      (1 / h.mass M - remVar (1 / h.mass M) (lastTime M + Real.log h.Y)).toNNReal := by
    rw [hv, ok.law.2]
    have e1 : (1 - Real.exp (-lastTime M) / h.Y) / h.mass M =
        1 / h.mass M - remVar (1 / h.mass M) (lastTime M + Real.log h.Y) := by
      unfold remVar
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log h.Y), Real.exp_log hY]
      ring
    rw [e1]
  refine le_trans (measure_mono ?_) (H h.L h.μ v M (1 / h.mass M) (lastTime M + Real.log h.Y)
    (lastCount M) (h.step M) ok.law.1 hlaw (by linarith) (by positivity) ?_
    (by linarith [Real.log_pos hY1]) hh1 hside)
  swap
  · rw [div_le_div_iff₀ hm0 hM0]
    linarith
  rintro ω ⟨hcap, S, -, hS⟩
  by_contra hbad
  refine hS fun root _ σ hσ => ?_
  have hsq : ChainLe (fun z => |v ω (toSite h.L z)| ^ 2) (lastCount M) (h.step M) σ root
      (C * (pVol h.L + lastCount M * ((h.step M : ℝ) + 1) ^ 2) / M) := by
    simp only [sq_abs]
    by_contra hcon
    exact hbad ⟨root, σ, hσ, hcon⟩
  have hp1 : 1 ≤ pVol h.L := hrange.2.2.2.1
  have hdβ : (h.dT pr M ω).β = 1 / h.K M * Real.exp (-lastTime M) := by
    rw [CenHost.wit_dT ok ω]
    rfl
  have hβ : ∀ x, ‖((h.dT pr M ω).β : ℂ) * (h.dT pr M ω).ν x / (h.Y : ℂ)‖ ≤
      Real.exp (-(lastTime M / 2)) := by
    intro x
    have h1 := CenHost.wit_nu_le ok ω hcap x
    have hexp : Real.exp (h.logZ pr M) ≤ Real.exp (lastTime M / 2) := Real.exp_le_exp.2 hZT
    have hβ0 : 0 < (h.dT pr M ω).β := by rw [hdβ]; positivity
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hβ0.le,
      Real.norm_of_nonneg hY.le, div_le_iff₀ hY, hdβ]
    have e1 : 1 / h.K M = h.Y / h.mass M := by unfold CenHost.K; rw [one_div_div]
    have e2 : Real.exp (-lastTime M) * Real.exp (lastTime M / 2) =
        Real.exp (-(lastTime M / 2)) := by rw [← Real.exp_add]; congr 1; ring
    calc 1 / h.K M * Real.exp (-lastTime M) * ‖(h.dT pr M ω).ν x‖
        ≤ h.Y / h.mass M * Real.exp (-lastTime M) * Real.exp (lastTime M / 2) := by
          rw [e1]
          gcongr
          exact h1.trans hexp
      _ = h.Y / h.mass M * Real.exp (-(lastTime M / 2)) := by rw [mul_assoc, e2]
      _ ≤ h.Y * Real.exp (-(lastTime M / 2)) := by
          gcongr
          exact div_le_self hY.le (by linarith)
      _ = _ := mul_comm _ _
  have hf : ∀ z : ℤ × ℤ, ‖((h.dT pr M ω).β : ℂ) * (h.dT pr M ω).ν (toSite h.L z) / (h.Y : ℂ) -
      ((v ω (toSite h.L z) - h.u : ℝ) : ℂ)‖ ≤
        |v ω (toSite h.L z)| + (|h.u| + Real.exp (-(lastTime M / 2))) := by
    intro z
    have h1 := norm_sub_le (((h.dT pr M ω).β : ℂ) * (h.dT pr M ω).ν (toSite h.L z) / (h.Y : ℂ))
      ((v ω (toSite h.L z) - h.u : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 := abs_sub (v ω (toSite h.L z)) h.u
    linarith [hβ (toSite h.L z)]
  refine wit_chain_mono ?_ (wit_chain_le (fun z => abs_nonneg _) (by positivity) (by positivity)
    hf hsq)
  have hu : |h.u| ≤ 3 * Regrade.baseD M ^ (-(0.003 : ℝ)) := by
    have h1 : |h.u| ≤ 3 * dPow M (-(3 / 1000)) := ok.energy
    refine h1.trans (le_of_eq ?_)
    rw [wit_dPow hM0.le, Regrade.baseD, ← Real.rpow_mul hM0.le]
    norm_num
  have hp2 : pVol h.L ≤ 129 * M := by
    have h1 : pVol h.L ≤ (lo.Cq + 1) * (M / Real.log M) := hrange.2.2.2.2
    have h2 : (lo.Cq + 1) * (M / Real.log M) ≤ M := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  exact wit_average hC hn1 hh1' hM0 (by linarith) le_rfl
    ((hrow _ h.u hη'.1 hη'.2 hu).2 (pVol h.L) hp1 hp2)

/-! ### The native identity at the returns -/

/-- One step of the grid field. -/
private theorem wit_gridX_succ {ι : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type*} (g : GridNodes n)
    (γ : ℝ) (k : ℕ) (ω : GridSpace ι n Ωs) (x : ι) :
    gridX g γ (k + 1) ω x = gridX g γ k ω x + √(g.stepVarN γ k) * drawAt ω k x := by
  by_cases hk : k < n
  · have h1 : √(g.stepVarN γ k) * drawAt ω k x =
        ∑ j : Fin n, if j = ⟨k, hk⟩ then √(g.stepVar γ j) * ω.2.1 j x else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
      simp only [GridNodes.stepVarN, drawAt, dite_eq_left hk]
    rw [h1, gridX, gridX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (j : ℕ) k with h | h | h
    · have hne : j ≠ ⟨k, hk⟩ := fun e => by rw [e] at h; exact lt_irrefl _ h
      simp [h, hne, h.trans (Nat.lt_succ_self k)]
    · have he : j = ⟨k, hk⟩ := Fin.ext h
      subst he
      simp
    · have hne : j ≠ ⟨k, hk⟩ := fun e => by rw [e] at h; exact lt_irrefl _ h
      simp [hne, not_lt.2 h.le, show ¬ (j : ℕ) < k + 1 by omega]
  · have h1 : drawAt ω k x = 0 := by simp [drawAt, hk]
    rw [h1, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := j.isLt
    simp [show (j : ℕ) < k + 1 by omega, show (j : ℕ) < k by omega]

open Classical in
/-- While it is alive, a leg moves by the increments of the grid field. -/
private theorem wit_st {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (m : ℕ)
    (ha : (r.st ω m).1 = true) (x : Site l) :
    (r.st ω m).2 x = r.z₀ ω x + (gridX r.g r.γ (r.k₀ + m) ω x - gridX r.g r.γ r.k₀ ω x) := by
  induction m with
  | zero =>
    rw [add_zero, sub_self, add_zero]
    rfl
  | succ m ih =>
    have h1 : r.st ω (m + 1) = if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (true, (r.st ω m).2 + √(r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m))
        else (false, (r.st ω m).2) := rfl
    by_cases hc : (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x
    · rw [ite_eq_left hc] at h1
      rw [h1, ← add_assoc, wit_gridX_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih hc.1]
      ring
    · rw [ite_eq_right hc] at h1
      rw [h1] at ha
      exact absurd ha (by simp)

open Classical in
/-- The change of the outstanding set at one level is the sum over the tested components that
pass. -/
private theorem wit_out_sum {α G : Type*} [Fintype α] [AddCommGroup G] (D : GraphData α)
    (fail : ℕ → Finset α → Prop) (j : ℕ) (f : α → G) :
    (∑ P ∈ Finset.univ.filter (fun P => D.Elig fail (j + 1) P ∧ ¬ fail (j + 1) P), ∑ x ∈ P, f x) +
      ∑ x ∈ D.out fail (j + 1), f x = ∑ x ∈ D.out fail j, f x := by
  set E := Finset.univ.filter (fun P => D.Elig fail (j + 1) P ∧ ¬ fail (j + 1) P) with hE
  have hmem : ∀ P, P ∈ E ↔ (P ∈ comps (D.act (j + 1)) (D.out fail j) ∧ D.Light (j + 1) P) ∧
      ¬ fail (j + 1) P := fun P => by
    rw [hE, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have hU : E.biUnion id = D.out fail j \ D.out fail (j + 1) := by
    ext x
    rw [Finset.mem_biUnion, Finset.mem_sdiff, D.graphs_mem_out_succ]
    constructor
    · rintro ⟨P, hP, hx⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := (hmem P).1 hP
      refine ⟨graphs_subset h1 hx, fun h => ?_⟩
      rw [graphs_eq_compOf h1 hx] at h
      exact h.2.elim (fun h => h h2) h3
    · rintro ⟨hx, h⟩
      have h1 : ¬ (¬ D.Light (j + 1) (compOf (D.act (j + 1)) (D.out fail j) x) ∨
          fail (j + 1) (compOf (D.act (j + 1)) (D.out fail j) x)) := fun h' => h ⟨hx, h'⟩
      push Not at h1
      exact ⟨_, (hmem _).2 ⟨⟨graphs_mem_comps.2 ⟨x, hx, rfl⟩, h1.1⟩, h1.2⟩,
        graphs_self_mem _ hx⟩
  have hdisj : (E : Set (Finset α)).PairwiseDisjoint id := by
    intro P hP Q hQ hne
    refine Finset.disjoint_left.2 fun x hxP hxQ => hne ?_
    rw [← graphs_eq_compOf ((hmem P).1 hP).1.1 hxP, ← graphs_eq_compOf ((hmem Q).1 hQ).1.1 hxQ]
  have h1 := Finset.sum_biUnion (f := f) hdisj
  rw [hU] at h1
  simp only [id] at h1
  rw [← h1]
  exact Finset.sum_sdiff (D.graphs_out_anti fail (Nat.le_succ j))

namespace CenHost

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

open Classical in
/-- The accepted change at the end of an ordinary leg is the change of the components that
pass. -/
private theorem wit_acc (ok : h.OK lo pr e M) (ω : h.Ω) {j : ℕ} (hj : j < pr.J M) :
    h.R.Δacc j ω + (h.rs ω).Δ (h.out pr M ω (j + 1)) = (h.rs ω).Δ (h.out pr M ω j) := by
  obtain ⟨-, -, hc⟩ := ok.comp
  obtain ⟨hnc, hP⟩ := hc (j + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hnc hP
  set D := h.gd pr M ω with hD
  set fail := failR h.R h.rs pr.τ ω with hfail
  have h1 : _ + (h.rs ω).Δ (h.out pr M ω (j + 1)) = (h.rs ω).Δ (h.out pr M ω j) :=
    wit_out_sum D fail j fun A => (h.rs ω).lr A + rdiag ((h.rs ω).dg A)
  rw [← h1]
  congr 1
  unfold LegRun.Δacc
  set q := Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) with hq
  have e1 : ∑ c ∈ (Finset.range (h.R.nc j)).filter (fun c => h.R.acc j c ω), h.R.comp j c ω =
      ∑ P : Finset (TileIndex h.N₁ h.N₂),
        if h.R.acc j (q P) ω then h.R.comp j (q P) ω else 0 := by
    rw [Finset.sum_filter, hnc, Finset.sum_range]
    exact (Equiv.sum_comp q fun c : Fin _ => if h.R.acc j c ω then h.R.comp j c ω else 0).symm
  rw [e1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  obtain ⟨p1, p2, p3⟩ := hP P ω
  by_cases he : D.Elig fail (j + 1) P
  · rw [ite_eq_left he] at p1 p2
    have h2 : h.R.acc j (q P) ω ↔ ¬ fail (j + 1) P := by
      rw [p3, p1, p2, hfail]
      unfold failR
      rw [not_not]
      rfl
    by_cases hf : fail (j + 1) P
    · rw [ite_eq_right (fun h' => h2.1 h' hf), ite_eq_right (fun h' => h'.2 hf)]
    · rw [ite_eq_left (h2.2 hf), ite_eq_left ⟨he, hf⟩, p1]
      rfl
  · rw [ite_eq_right he] at p1
    rw [p1, ite_self, ite_eq_right fun h' => he h'.1]

/-- Every leg is alive through its last node when the last time is reached. -/
private theorem wit_alive (ok : h.OK lo pr e M) {ω : h.Ω} (hr : h.Reach ω (pr.J M + 1)) {j : ℕ}
    (hj : j ≤ pr.J M) : ((h.R.leg j).st ω (h.R.ret (j + 1) - h.R.ret j)).1 = true := by
  have h1 := jointRun_alive_of_uStop h.R ok.coh ω (pr.J M + 1) (by omega) hr
  have hJ : pr.J M < h.R.J := by rw [ok.comp.1]; omega
  have h2 := (uniform_legIdx_ret h.R ok.coh.1 hJ).2
  have h3 := ok.coh.1.monotone (Nat.zero_le (pr.J M + 1))
  rw [show h.R.ret 0 + (h.R.ret (pr.J M + 1) - h.R.ret 0) - 1 = h.R.ret (pr.J M + 1) - 1 by
    omega] at h2
  rw [h2] at h1
  refine h1 j hj (h.R.ret (j + 1)) (ok.coh.1.monotone (Nat.le_succ j)) ?_
  split_ifs with h4
  · omega
  · rw [show j = pr.J M by omega]
    exact le_min le_rfl le_rfl

/-- A leg that is alive through its last node ends at its start plus the native increment. -/
private theorem wit_leg_end (ok : h.OK lo pr e M) (hY : h.Y ≠ 0) (ω : h.Ω) {j : ℕ}
    (ha : ((h.R.leg j).st ω (h.R.ret (j + 1) - h.R.ret j)).1 = true) :
    ((h.R.leg j).st ω (h.R.ret (j + 1) - h.R.ret j)).2 = (h.R.leg j).z₀ ω +
      fun x => h.Y * (h.v ω (h.R.ret (j + 1)) x - h.v ω (h.R.ret j) x) := by
  funext x
  have h1 := wit_st (h.R.leg j) ω _ ha x
  obtain ⟨-, hγ, -, hg, -⟩ := ok.coh.2.2.1 j
  rw [ok.coh.2.1 j, hγ, hg, Nat.add_sub_cancel' (ok.coh.1.monotone (Nat.le_succ j))] at h1
  rw [h1, Pi.add_apply]
  unfold CenHost.v
  field_simp
  ring

/-- The scaled native matrix moves by the diagonal increment. -/
private theorem wit_native_add {L : ℕ} [NeZero L] (Y E : ℝ) (v w : Site L → ℝ) :
    ctNative Y E w = ctNative Y E v + diagonal fun x => ((Y * (w x - v x) : ℝ) : ℂ) := by
  ext x z
  unfold ctNative Sampling.torusHam
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
  by_cases hx : x = z
  · subst hx
    simp only [diagonal_apply_eq]
    push_cast
    ring
  · simp only [diagonal_apply_ne _ hx]
    push_cast
    ring

/-- Adding to the potential adds to the diagonal. -/
private theorem wit_ham_add {L : ℕ} [NeZero L] (H0 : Matrix (Site L) (Site L) ℂ)
    (z w : Site L → ℝ) :
    respHam' H0 (z + w) = respHam' H0 z + diagonal fun x => ((w x : ℝ) : ℂ) := by
  unfold respHam'
  rw [add_assoc, diagonal_add]
  congr 2
  funext x
  simp

/-- Native minus reference at the start of leg `j` is the outstanding change. -/
private theorem wit_native (ok : h.OK lo pr e M) (hY : h.Y ≠ 0) {ω : h.Ω}
    (hr : h.Reach ω (pr.J M + 1)) {j : ℕ} (hj : j ≤ pr.J M) :
    ctNative h.Y h.u (h.v ω (h.R.ret j)) =
      respHam' ((h.R.leg j).H0 ω) ((h.R.leg j).z₀ ω) + (h.rs ω).Δ (h.out pr M ω j) := by
  induction j with
  | zero =>
    have h1 : h.v ω (h.R.ret 0) = h.v₀ ω := by
      funext x
      simp [CenHost.v]
    rw [h1]
    exact ok.native ω
  | succ j ih =>
    have h1 := ih (by omega)
    rw [wit_native_add h.Y h.u (h.v ω (h.R.ret j)), h1, ← wit_acc ok ω (by omega),
      ok.coh.2.2.2.2.1 j ω, ok.coh.2.2.2.2.2 j ω,
      wit_leg_end ok hY ω (wit_alive ok hr (by omega : j ≤ pr.J M)), wit_ham_add]
    unfold respHam'
    abel

/-- The native identity at `T`: native minus reference is the change of the last components. -/
private theorem wit_native_last (ok : h.OK lo pr e M) (hY : h.Y ≠ 0) {ω : h.Ω}
    (hr : h.Reach ω (pr.J M + 1)) :
    ctNative h.Y h.u (h.v ω (h.kT pr M)) =
      h.Href ω (pr.J M) (h.kT pr M) + (h.rs ω).Δ (h.out pr M ω (pr.J M)) := by
  unfold CenHost.kT CenHost.Href
  rw [wit_native_add h.Y h.u (h.v ω (h.R.ret (pr.J M))), wit_native ok hY hr le_rfl,
    wit_leg_end ok hY ω (wit_alive ok hr le_rfl), wit_ham_add]
  abel

end CenHost

/-! ### The residuals of a component -/

/-- A ball of the torus has at most `(2r + 1)²` sites. -/
private theorem wit_ball {L : ℕ} [NeZero L] (z : Site L) (r : ℕ) :
    (Finset.univ.filter fun x : Site L => torusDist x z ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : (Finset.univ.filter fun x : Site L => torusDist x z ≤ r) ⊆
      (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image
        fun k => (z.1 + (k.1 : ZMod L), z.2 + (k.2 : ZMod L)) := by
    have key : ∀ a b : ZMod L, cyclicDist a b ≤ r →
        ∃ k : ℤ, k ∈ Finset.Icc (-(r : ℤ)) r ∧ b + (k : ZMod L) = a := by
      intro a b hab
      unfold cyclicDist at hab
      rcases min_le_iff.1 hab with h | h
      · refine ⟨((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
      · refine ⟨-((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
    intro x hx
    have h2 : torusDist x z ≤ r := (Finset.mem_filter.1 hx).2
    unfold torusDist at h2
    obtain ⟨k, hk, hk'⟩ := key x.1 z.1 ((le_max_left _ _).trans h2)
    obtain ⟨m, hm, hm'⟩ := key x.2 z.2 ((le_max_right _ _).trans h2)
    exact Finset.mem_image.2 ⟨(k, m), Finset.mem_product.2 ⟨hk, hm⟩, Prod.ext hk' hm'⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

/-- A sum of real symmetric matrices is real symmetric. -/
private theorem wit_realSym_sum {L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Site L) (Site L) ℂ) (hf : ∀ i ∈ s, RealSym (f i)) :
    RealSym (∑ i ∈ s, f i) := by
  refine ⟨?_, fun x z => ?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).1
  · rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i hi => (hf i hi).2 x z

/-- A real diagonal is real symmetric. -/
private theorem wit_realSym_diag {L : ℕ} [NeZero L] (v : Site L → ℝ) : RealSym (rdiag v) := by
  refine ⟨isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (v x)),
    fun x z => ?_⟩
  unfold rdiag
  rw [diagonal_apply]
  split_ifs <;> simp

/-- A sum of two real symmetric matrices is real symmetric. -/
private theorem wit_realSym_add {L : ℕ} [NeZero L] {A B : Matrix (Site L) (Site L) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A + B) :=
  ⟨hA.1.add hB.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩

section Resid

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ}
  {tile : Site L → TileIndex N₁ N₂} {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}

/-- The change of a component is real symmetric. -/
private theorem wit_resid_real (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    RealSym (r.Δ S) :=
  wit_realSym_sum _ _ fun A _ => wit_realSym_add (hr A).2.1 (wit_realSym_diag _)

/-- The residual of one supertile lives on its cells. -/
private theorem wit_resid_cell (hr : ResidOK D₂ M K tile C r) (A : TileIndex N₁ N₂)
    {x z : Site L} (h : x ∉ r.cells A ∨ z ∉ r.cells A) :
    (r.lr A + rdiag (r.dg A)) x z = 0 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := hr A
  rw [Matrix.add_apply, h1 x z h, zero_add, rdiag, diagonal_apply]
  split_ifs with hx
  · subst hx
    rw [h2 x (h.elim id id), Complex.ofReal_zero]
  · rfl

/-- The change of a component lives on its residual cells. -/
private theorem wit_resid_supp (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    {x z : Site L} (h : x ∉ r.supp S ∨ z ∉ r.supp S) : r.Δ S x z = 0 := by
  unfold Resid.Δ
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun A hA => wit_resid_cell hr A (h.imp ?_ ?_) <;>
  · intro h1 h2
    exact h1 (Finset.mem_biUnion.2 ⟨A, hA, h2⟩)

/-- The norm of the change of a component. -/
private theorem wit_resid_norm (hr : ResidOK D₂ M K tile C r) (hM : 1 ≤ M) (hK : 0 < K)
    (hKM : K ≤ M) (hD : 10 ≤ D₂) (S : Finset (TileIndex N₁ N₂)) :
    ‖r.Δ S‖ ≤ 2 * M ^ D₂ * ∑ A ∈ S, r.B A := by
  have hM0 : 0 < M := by linarith
  have h2 : K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ M ^ D₂ := by
    have h3 : K ^ (0.02 : ℝ) ≤ M ^ (0.02 : ℝ) := Real.rpow_le_rpow hK.le hKM (by norm_num)
    calc K ^ (0.02 : ℝ) * dPow M (1 / 320000)
        ≤ M ^ (0.02 : ℝ) * M ^ (1 / 320000 / 10000 : ℝ) := by
          rw [wit_dPow hM0.le]
          gcongr
      _ = M ^ (0.02 + 1 / 320000 / 10000 : ℝ) := (Real.rpow_add hM0 _ _).symm
      _ ≤ M ^ D₂ := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  unfold Resid.Δ
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  obtain ⟨h0, -, -, -, -, h3, h4, -, -, -, h5, -⟩ := hr A
  have h6 : ‖rdiag (r.dg A)‖ ≤ ∑ x, |r.dg A x| := by
    unfold rdiag
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun x => |r.dg A x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
  have h7 : ∑ x, |r.dg A x| ≤ M ^ D₂ * r.B A := by
    by_cases hA : A ∈ C
    · exact (h3 hA).2.trans (mul_le_mul_of_nonneg_right h2 h0)
    · rw [(h4 hA).1]
      simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
      positivity
  calc _ ≤ ‖r.lr A‖ + ‖rdiag (r.dg A)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- The number of residual cells of a component. -/
private theorem wit_resid_card (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    ((r.supp S).card : ℝ) ≤ M ^ D₂ * (S.card + ∑ A ∈ S, r.B A) := by
  have h1 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, ((r.cells A).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine h1.trans ?_
  calc ∑ A ∈ S, ((r.cells A).card : ℝ) ≤ ∑ A ∈ S, M ^ D₂ * (1 + r.B A) :=
        Finset.sum_le_sum fun A _ => (hr A).2.2.2.2.2.2.2.2.1
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp

end Resid

namespace CenHost

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- The `M²` neighbourhood of the residual cells has at most `(2M² + 1)²` sites per cell. -/
private theorem wit_nb_card (M : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) :
    ((h.nb M ω S).card : ℝ) ≤ ((h.rs ω).supp S).card * (2 * M ^ 2 + 1) ^ 2 := by
  classical
  have h1 : h.nb M ω S ⊆ ((h.rs ω).supp S).biUnion fun z =>
      Finset.univ.filter fun x : Site h.L => torusDist x z ≤ ⌊M ^ 2⌋₊ := by
    intro x hx
    unfold CenHost.nb at hx
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor hd⟩⟩
  have h2 := (Finset.card_le_card h1).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => wit_ball z ⌊M ^ 2⌋₊)
  have h3 : ((h.nb M ω S).card : ℝ) ≤
      ((h.rs ω).supp S).card * (2 * (⌊M ^ 2⌋₊ : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  refine h3.trans ?_
  have h4 : (⌊M ^ 2⌋₊ : ℝ) ≤ M ^ 2 := Nat.floor_le (by positivity)
  gcongr

/-- A site belongs to the buffer of a component iff it is near a residual cell. -/
private theorem wit_mem_nb {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)} {x : Site h.L} :
    x ∈ h.nb M ω S ↔ ∃ z ∈ (h.rs ω).supp S, (torusDist x z : ℝ) ≤ M ^ 2 := by
  classical
  unfold CenHost.nb
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- Near the residual cells of a last component no other outstanding supertile has a cell, so the
native row is restored by the change of that component alone. -/
private theorem wit_native_row (ok : h.OK lo pr e M) (hY : h.Y ≠ 0) {ω : h.Ω}
    (hr : h.Reach ω (pr.J M + 1)) (hJ : 1 ≤ pr.J M) {S : Finset (TileIndex h.N₁ h.N₂)}
    (hS : S ∈ h.last pr M ω) {x z : Site h.L} (hx : x ∈ (h.rs ω).supp S)
    (hxz : (torusDist x z : ℝ) ≤ Real.exp (10 * lastTime M)) :
    NativeRow (h.Href ω (pr.J M) (h.kT pr M) + (h.rs ω).Δ S) h.Y
      (fun x => h.v ω (h.kT pr M) x - h.u) z := by
  classical
  have hS' : S ∈ comps ((h.gd pr M ω).act (pr.J M + 1)) (h.out pr M ω (pr.J M)) := hS
  have hsub := graphs_subset hS'
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  have hfar : ∀ A' ∈ h.out pr M ω (pr.J M) \ S, z ∉ (h.rs ω).cells A' := by
    intro A' hA' hz
    obtain ⟨ho, hn⟩ := Finset.mem_sdiff.1 hA'
    have hne : A ≠ A' := fun h' => hn (h' ▸ hA)
    have hadj : (h.Ga (pr.J M + 1)).Adj A A' :=
      ((ok.edges (pr.J M + 1) (by omega) A A').2).2 ⟨hne, x, z,
        (ok.resid ω A).2.2.1 x hxA, (ok.resid ω A').2.2.1 z hz, by rw [ok.nodes.2.1]; exact hxz⟩
    have h1 := graphs_compOf_adj (G := (h.gd pr M ω).act (pr.J M + 1)) (hsub hA) ho
      (Or.inl hadj)
    rw [graphs_eq_compOf hS' hA] at h1
    exact hn (h1 ▸ graphs_self_mem _ ho)
  intro z'
  have h2 := congrFun (congrFun (wit_native_last ok hY hr) z) z'
  have h3 : (h.rs ω).Δ (h.out pr M ω (pr.J M)) z z' = (h.rs ω).Δ S z z' := by
    unfold Resid.Δ
    rw [← Finset.sum_sdiff hsub, Matrix.add_apply, Matrix.sum_apply,
      Finset.sum_eq_zero fun A' hA' => wit_resid_cell (ok.resid ω) A' (Or.inl (hfar A' hA')),
      zero_add]
  rw [Matrix.add_apply] at h2 ⊢
  rw [← h3, ← h2]
  unfold ctNative Sampling.torusHam
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
  have h4 : (((hopping h.L z z').re : ℝ) : ℂ) = hopping h.L z z' := by
    simp only [hopping, Matrix.of_apply]
    split_ifs <;> simp
  rw [Complex.ofReal_add, h4]
  by_cases hzz : z = z'
  · subst hzz
    simp only [diagonal_apply_eq, Matrix.one_apply_eq, ite_true]
    push_cast
    ring
  · simp only [diagonal_apply_ne _ hzz, Matrix.one_apply_ne hzz, hzz, ite_false]
    push_cast
    ring

end CenHost

/-! ### The witness -/

/-- The scales at which the list of §25.6 is applied to a last component, uniformly in the central
range: `P` bounds the polynomial sizes, `r` is the radius of the box. -/
private theorem wit_scales {C₁ Rs c₃ H₃ C D₂ ρ : ℝ} (n₀ : ℕ) (hC₁ : 1 < C₁) (hRs : 1 < Rs)
    (hc : 0 < c₃) (hH : 1 ≤ H₃) (hC : 1 ≤ C) (hD : 10 ≤ D₂) (hρ : 0 < ρ) :
    ∀ᶠ M in atTop, ∀ (K p : ℝ) (L : ℕ), CenRange C M K p → p = pVol L →
      100 * lastTime M ≤ pVol L →
      let lZ := H₃ * (levelTime C₁ Rs M (cenJ C₁ Rs M) + √(lastTime M) + lastTime M / √K +
        Real.log M)
      let Z := Real.exp lZ
      1 ≤ K ∧ K ≤ M ^ (2 : ℝ) ∧ 2 * M ^ D₂ * (H₃ * p) ≤ Z ^ (1 / 10 : ℝ) ∧
        M ^ D₂ * (H₃ * p + H₃ * p) * (2 * M ^ 2 + 1) ^ 2 ≤ Z ^ (1 / 10 : ℝ) ∧
        Z ^ (-(1 / 10) : ℝ) ≤ 1 / K ∧ 4 ≤ Z ∧ K ^ (2 * D₂) ≤ Real.exp (lastTime M / 8) ∧
        Real.log ((L : ℝ) ^ 2) ≤ Real.exp (lastTime M) ∧
        ρ * (K * Real.exp (lastTime M / 2)) ≤ L ∧ M ^ 2 ≤ Real.exp (10 * lastTime M) ∧
        n₀ ≤ lastCount M ∧ ∀ s : ℕ, 1 ≤ s → s ≤ listStep M → ∃ r : ℕ,
          10 * lastCount M * s * (70 * Real.log Z / lastCount M + 3) ≤ r ∧ 4 * r < L ∧
          ((2 * r + lastCount M * (2 * s + 1) : ℕ) : ℝ) ≤ M ^ 2 := by
  have hC0 : 0 < C := by linarith
  filter_upwards [wit_sizes, wit_side, wit_time (32 * D₂), wit_time (1 + |Real.log (ρ * C)|),
    wit_logZ (A := 10 * (D₂ + 6)) hC₁ hRs hc hH hC0, eventually_ge_atTop (18 * H₃ * C),
    wit_log_rpow C (r := 1 / 2) (by norm_num), eventually_ge_atTop ((n₀ : ℝ) ^ 2)]
    with M hs hL hT hT' hZ hMC hΛK hn₀ K p L hKp hpL hp
  intro lZ Z
  obtain ⟨hM32, hΛ, hnn, hnM, -, -⟩ := hs
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := hZ K p hKp
  change 10 * (D₂ + 6) * Real.log M ≤ lZ at z1
  change 10 ^ 4 * ((lastCount M + lZ) * listStep M) ≤ M at z7
  obtain ⟨hΛ1, k1, k2, p1, p2⟩ := hKp
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hT1 : 1 ≤ lastTime M := hT.2.1
  have hsT : √(lastTime M) ≤ lastTime M := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hq : M / Real.log M ≤ M := div_le_self hM0.le hΛ1
  have hHC : 1 ≤ H₃ * C := one_le_mul_of_one_le_of_one_le hH hC
  have hCM' : C ≤ M := by
    have h1 : C ≤ H₃ * C := le_mul_of_one_le_left hC0.le hH
    linarith
  have hCM : C * M ≤ M ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]
    exact mul_le_mul_of_nonneg_right hCM' hM0.le
  have hCq : C * (M / Real.log M) ≤ C * M := mul_le_mul_of_nonneg_left hq hC0.le
  have hKC : K ≤ C * M := k2.trans hCq
  have hKM : K ≤ M ^ (2 : ℝ) := hKC.trans hCM
  have hpM : p ≤ C * M := p2.trans hCq
  have hK1 : 1 ≤ K := by
    have h1 : C ≤ M / Real.log M := by
      rw [le_div_iff₀ (by linarith)]
      refine hΛK.trans ?_
      calc M ^ (1 / 2 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        _ = M := Real.rpow_one M
    exact le_of_mul_le_mul_left (by linarith) hC0
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hZr : ∀ a : ℝ, Z ^ a = Real.exp (a * lZ) := fun a => by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  have hbig : M ^ (D₂ + 6) ≤ Z ^ (1 / 10 : ℝ) := by
    rw [hexp, hZr]
    exact Real.exp_le_exp.2 (by linarith)
  have hP0 : 0 < M ^ D₂ := Real.rpow_pos_of_pos hM0 _
  have hP6 : M ^ (D₂ + 6) = M ^ D₂ * M ^ 6 := by
    rw [Real.rpow_add hM0]
    norm_cast
  have hHp0 : 0 ≤ H₃ * p := mul_nonneg (by linarith) (by linarith)
  have hHp2 : 18 * (H₃ * p) ≤ M ^ 2 := by
    calc 18 * (H₃ * p) ≤ 18 * (H₃ * (C * M)) := by gcongr
      _ = 18 * H₃ * C * M := by ring
      _ ≤ M * M := mul_le_mul_of_nonneg_right hMC hM0.le
      _ = M ^ 2 := (sq M).symm
  have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM1
  have hM4 : M ^ 2 ≤ M ^ 2 * (M ^ 2 * M ^ 2) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hM2 hM2)
  have hM6 : M ^ 6 = M ^ 2 * (M ^ 2 * M ^ 2) := by ring
  have hlogT : 64 * Real.log M ≤ lastTime M := by
    have h1 : 64 * Real.log M ≤ 32 * D₂ * Real.log M :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [hT.1]
  have hside : Real.log ((L : ℝ) ^ 2) = p - 1 := by
    rw [hpL]
    unfold pVol
    ring
  refine ⟨hK1, hKM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hbig
    rw [hP6, hM6, mul_right_comm, mul_comm _ (M ^ D₂)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hHp0, hHp2, hM4]) hP0.le
  · refine le_trans ?_ hbig
    rw [hP6, hM6, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP0.le
    have h1 : (2 * M ^ 2 + 1) ^ 2 ≤ 9 * (M ^ 2 * M ^ 2) := by
      calc (2 * M ^ 2 + 1) ^ 2 ≤ (3 * M ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity)
            (by linarith only [hM2]) 2
        _ = _ := by ring
    calc (H₃ * p + H₃ * p) * (2 * M ^ 2 + 1) ^ 2
        ≤ (H₃ * p + H₃ * p) * (9 * (M ^ 2 * M ^ 2)) := by gcongr
      _ = 18 * (H₃ * p) * (M ^ 2 * M ^ 2) := by ring
      _ ≤ _ := by gcongr
  · rw [Real.rpow_neg (Real.exp_pos _).le, ← one_div]
    refine one_div_le_one_div_of_le (by linarith) (hKM.trans (le_trans ?_ hbig))
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  · have h2 : 10 * (D₂ + 6) * 3 ≤ 10 * (D₂ + 6) * Real.log M :=
      mul_le_mul_of_nonneg_left hΛ (by linarith)
    have h1 : (4 : ℝ) ≤ lZ + 1 := by linarith
    exact h1.trans (Real.add_one_le_exp lZ)
  · calc K ^ (2 * D₂) ≤ (M ^ (2 : ℝ)) ^ (2 * D₂) :=
          Real.rpow_le_rpow (by linarith) hKM (by linarith)
      _ = Real.exp (4 * D₂ * Real.log M) := by
          rw [← Real.rpow_mul hM0.le, hexp]
          congr 1
          ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith [hT.1])
  · have h1 : p ≤ Real.exp (2 * Real.log M) := by
      rw [← hexp]
      exact hpM.trans hCM
    have h2 : Real.exp (2 * Real.log M) ≤ Real.exp (lastTime M) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  · have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) (hL L hp)
    have h1 : 50 * lastTime M - 1 / 2 ≤ Real.log L := by
      rw [Real.log_pow] at hside
      push_cast at hside
      linarith
    have h2 : (1 + |Real.log (ρ * C)|) * Real.log M ≤ lastTime M := hT'.1.trans hsT
    have h3 : |Real.log (ρ * C)| ≤ |Real.log (ρ * C)| * Real.log M :=
      le_mul_of_one_le_right (abs_nonneg _) hΛ1
    have h4 : 0 < ρ * C := mul_pos hρ hC0
    calc ρ * (K * Real.exp (lastTime M / 2))
        ≤ ρ * (C * M * Real.exp (lastTime M / 2)) := by gcongr
      _ = Real.exp (Real.log (ρ * C) + Real.log M + lastTime M / 2) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log h4, Real.exp_log hM0]
          ring
      _ ≤ Real.exp (Real.log L) :=
          Real.exp_le_exp.2 (by linarith [le_abs_self (Real.log (ρ * C))])
      _ = L := Real.exp_log hL0
  · have h1 : M ^ 2 = Real.exp (2 * Real.log M) := by rw [← hexp, Real.rpow_two]
    rw [h1]
    exact Real.exp_le_exp.2 (by linarith)
  · have h1 : (n₀ : ℝ) ≤ √M := Real.le_sqrt_of_sq_le hn₀
    exact_mod_cast h1.trans hnn
  · intro s hs1 hs2
    have hn1 : (1 : ℝ) ≤ lastCount M := (Real.one_le_sqrt.2 hM1).trans hnn
    have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hs2' : (s : ℝ) ≤ listStep M := by exact_mod_cast hs2
    have hlZ : 0 ≤ lZ := le_trans (mul_nonneg (by linarith) (by linarith)) z1
    have h1 : 10 ^ 4 * ((lastCount M + lZ) * s) ≤ M := by
      refine le_trans ?_ z7
      gcongr
    have h2 : 10 * lastCount M * s * (70 * Real.log Z / lastCount M + 3) =
        700 * (lZ * s) + 30 * (lastCount M * s) := by
      rw [show Real.log Z = lZ from Real.log_exp lZ]
      field_simp
      ring
    have h3 : 0 ≤ lZ * s := by positivity
    have h4 : (lastCount M : ℝ) ≤ lastCount M * s := le_mul_of_one_le_right (by linarith) hs1'
    rw [add_mul] at h1
    have h5 := Nat.ceil_lt_add_one (a := 700 * (lZ * s) + 30 * (lastCount M * s)) (by positivity)
    refine ⟨⌈700 * (lZ * s) + 30 * (lastCount M * s)⌉₊, h2 ▸ Nat.le_ceil _, ?_, ?_⟩
    · have h6 := hL L hp
      have h7 : M ≤ M ^ 4 := le_self_pow₀ hM1 (by norm_num)
      have h8 : (4 * ⌈700 * (lZ * s) + 30 * (lastCount M * s)⌉₊ : ℝ) < L := by linarith
      exact_mod_cast h8
    · have h7 : M ≤ M ^ 2 := le_self_pow₀ hM1 (by norm_num)
      have h9 : 0 ≤ (lastCount M : ℝ) * s := by positivity
      push_cast
      linarith only [h1, h3, h4, h5, h7, h9, hM32]

/-- The bound of the operator norm on vectors. -/
private theorem wit_opNorm {L : ℕ} [NeZero L] {A : Matrix (Site L) (Site L) ℂ} {t : ℝ}
    (hA : ‖A‖ ≤ t) : OpNormLe A t := fun x => by
  have h1 := (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  exact h2

/-- A field that vanishes is not close to a number of imaginary part one. -/
private theorem wit_emp {L : ℕ} [NeZero L] {d : RespData L} {m : ℂ} {ρ : ℝ} (hν : d.ν = 0)
    (hm : m.im = 1) (hL : ρ * ellOf d ≤ L) : ¬ EmpErr d m ρ (1 / 4) := by
  intro he
  have h1 := he 0 0 L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h2 : sqrW (0 : ZMod L) 0 L = Finset.univ := by
    unfold sqrW
    exact Finset.filter_true_of_mem fun a _ => ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have h3 : (1 : ℝ) ≤ ‖m‖ ^ 2 := by
    have h4 := Complex.abs_im_le_norm m
    rw [hm, abs_one] at h4
    exact one_le_pow₀ h4
  have h5 : (L : ℝ) ^ 2 ≤ ∑ a ∈ sqrW (0 : ZMod L) 0 L, ‖d.ν a - m‖ ^ 2 := by
    rw [h2, hν]
    simp only [Pi.zero_apply, zero_sub, norm_neg, Finset.sum_const, nsmul_eq_mul]
    have h6 : ((Finset.univ : Finset (Site L)).card : ℝ) = (L : ℝ) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [h6]
    exact le_mul_of_one_le_right (by positivity) h3
  have h7 := Real.le_sqrt_of_sq_le h5
  linarith

namespace CenHost

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- The reference matrix at `T` is real symmetric. -/
private theorem wit_href_real (ok : h.OK lo pr e M) (ω : h.Ω) (j k : ℕ) :
    RealSym (h.Href ω j k) := by
  obtain ⟨Ng, hN⟩ := ok.hyps
  exact wit_realSym_add ((hN j).2.2.2.1 ω).1 (wit_realSym_diag _)

/-- The state at `T` is the positive root of the reference matrix, with entries at most `Z₀`. -/
private theorem wit_root (ok : h.OK lo pr e M) (hY : 0 < h.Y) (hK : 0 < h.K M) {ω : h.Ω}
    (hr : h.RunGood lo pr M ω) (hcap : LogCapLe (h.dT pr M ω) (h.logZ pr M))
    (hL : lo.ρ₀ * (h.K M * Real.exp (lastTime M / 2)) ≤ h.L)
    (hKT : h.K M ^ (2 * lo.D₂) ≤ Real.exp (lastTime M / 8)) :
    JointGood' (h.dT pr M ω) (h.Href ω (pr.J M) (h.kT pr M)) (Real.exp (h.logZ pr M))
      (lastTime M) := by
  have hd := wit_dT ok ω
  set p : (Site h.L → ℝ) × ℝ :=
    (((h.R.leg (pr.J M)).st ω (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M))).2, lastTime M) with hp
  set H0 := (h.R.leg (pr.J M)).H0 ω with hH0
  have hgood := (hr (pr.J M + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).2.1.2.2.1
  change EmpErr (h.dT pr M ω) h.ms lo.ρ₀ (1 / 4) at hgood
  have hms : h.ms.im = 1 := by
    unfold CenHost.ms
    rw [Complex.div_ofReal_im]
    exact div_self hY.ne'
  have hell : ellOf (h.dT pr M ω) = h.K M * Real.exp (lastTime M / 2) := by
    have e1 : (h.dT pr M ω).h = ((h.K M * Real.exp (lastTime M / 2))⁻¹) ^ 2 := by
      rw [hd]
      change 1 / h.K M * Real.exp (-lastTime M) / (1 / (1 / h.K M)) = _
      rw [mul_inv, mul_pow, ← Real.exp_neg, sq (Real.exp _), ← Real.exp_add]
      rw [show -(lastTime M / 2) + -(lastTime M / 2) = -lastTime M by ring]
      field_simp
    unfold ellOf
    rw [e1, Real.sqrt_sq (by positivity), one_div, inv_inv]
  have hdom : p ∈ rootDomain' H0 0 (1 / h.K M) := by
    by_contra hcon
    refine wit_emp ?_ hms (by rw [hell]; exact hL) hgood
    rw [hd]
    change rootField' H0 0 (1 / h.K M) p = 0
    unfold rootField'
    exact dite_eq_right hcon
  have hroot : IsPositiveRoot (respHam' H0 p.1) 0 (h.dT pr M ω).β (h.dT pr M ω).ν := by
    obtain ⟨q', hq'⟩ := (show ∃ ν q, _ from hdom).choose_spec
    have hν : (h.dT pr M ω).ν = (show ∃ ν q, _ from hdom).choose := by
      rw [hd]
      change rootField' H0 0 (1 / h.K M) p = _
      unfold rootField'
      exact dite_eq_left hdom
    rw [hν, hd]
    exact hq'.1
  have hoff : ∀ x z : Site h.L, x ≠ z → respHam' H0 p.1 x z = H0 x z := fun x z hxz => by
    rw [respHam', Matrix.add_apply, diagonal_apply_ne _ hxz, add_zero]
  have hhop := ok.hop (pr.J M) ω
  have hK0 : 0 ≤ h.K M ^ (2 * lo.D₂) := Real.rpow_nonneg hK.le _
  refine ⟨wit_href_real ok ω _ _, hroot, ?_, fun x z => ?_, fun x => ?_, _, _, fun x z hxz => ?_,
    fun x => ?_, hKT, hKT⟩
  · rw [hd]
    rfl
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (hcap x x z))
  · have h1 : ‖(h.dT pr M ω).ν x‖ + 1 / ((h.dT pr M ω).ν x).im ≤ Real.exp (h.logZ pr M) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
    rw [inv_le_comm₀ (Real.exp_pos _) (hroot.2.2 x), ← one_div]
    linarith [norm_nonneg ((h.dT pr M ω).ν x)]
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    exact (hoff x z hne).trans (hhop.1 x z hxz)
  · exact (Finset.sum_congr rfl fun z hz => congrArg norm
      (hoff x z (Finset.ne_of_mem_erase hz).symm)).trans_le (hhop.2 x)

/-- A component whose tests fail has a residual cell. -/
private theorem wit_supp (ok : h.OK lo pr e M) {ω : h.Ω} {θ : ℝ} (hθ : 0 < θ)
    (hT : 0 ≤ lastTime M) (hZ : h.logZ pr M ≤ θ * lastTime M)
    (hgood : JointGood' (h.dT pr M ω) (h.Href ω (pr.J M) (h.kT pr M)) (Real.exp (h.logZ pr M))
      (lastTime M))
    {S : Finset (TileIndex h.N₁ h.N₂)} (hS : ¬ Tests h.R h.rs θ ω (pr.J M + 1) S) :
    ((h.rs ω).supp S).Nonempty := by
  by_contra hcon
  rw [Finset.not_nonempty_iff_eq_empty] at hcon
  refine hS fun x => ?_
  have hΔ : (h.rs ω).Δ S = 0 := by
    ext x z
    exact wit_resid_supp (ok.resid ω) S (Or.inl (by rw [hcon]; exact Finset.notMem_empty x))
  obtain ⟨-, hroot, hG, hent, him, -⟩ := hgood
  have hG' : (h.dT pr M ω).G = (fieldPencil (h.Href ω (pr.J M) (h.kT pr M)) 0 (h.dT pr M ω).β
      (h.dT pr M ω).ν)⁻¹ := hG
  have hgB : gB (h.dT pr M ω) 0 = (h.dT pr M ω).G := by
    unfold gB
    rw [add_zero, hG', Matrix.nonsing_inv_nonsing_inv _ hroot.1]
  have hθT : 0 ≤ θ * lastTime M := mul_nonneg hθ.le hT
  rw [ok.nodes.2.1, hΔ, hcon]
  change InverseTests (h.dT pr M ω) 0 ∅ x _ _
  unfold InverseTests
  rw [hgB]
  constructor
  · intro w
    have h1 : ∀ a, ((projOn (insert x ∅) * (h.dT pr M ω).G * projOn (insert x ∅)) *ᵥ w) a =
        if a = x then (h.dT pr M ω).G x x * w x else 0 := by
      intro a
      simp only [projOn, mulVec, dotProduct, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [Finset.sum_eq_single x]
      · by_cases ha : a = x
        · subst ha
          simp
        · simp [ha]
      · intro b _ hb
        simp [hb]
      · simp
    have h2 : ‖(h.dT pr M ω).G x x‖ ≤ Real.exp (5 * θ * lastTime M) :=
      (hent x x).trans (Real.exp_le_exp.2 (by linarith))
    calc ∑ a, ‖((projOn (insert x ∅) * (h.dT pr M ω).G * projOn (insert x ∅)) *ᵥ w) a‖ ^ 2
        = ‖(h.dT pr M ω).G x x * w x‖ ^ 2 := by
          rw [Finset.sum_eq_single x]
          · rw [h1, ite_eq_left rfl]
          · intro b _ hb
            rw [h1, ite_eq_right hb]
            simp
          · simp
      _ = ‖(h.dT pr M ω).G x x‖ ^ 2 * ‖w x‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ Real.exp (5 * θ * lastTime M) ^ 2 * ∑ a, ‖w a‖ ^ 2 := by
          gcongr
          exact Finset.single_le_sum (f := fun a => ‖w a‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ x)
  · have h3 : (h.dT pr M ω).G x x = (h.dT pr M ω).ν x := by
      rw [hG']
      exact (hroot.2.1 x).symm
    rw [h3]
    refine le_trans ?_ (him x)
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)

end CenHost

/-- at the pre-test event a failure of (33.12) [low:I:8] gives (33.13) [low:I:9] at `Z =
e^{logZ}`, exponent `τ_*`, and a protected list in the buffer with a sixth of its sites of modulus
at least `2e^{−R}`, (33.14) [low:I:10]. -/
theorem inner_witness' (lo : LowPar) (hlo : lo.OK) (hO : ListOfFailLast) :
    ForHosts' lo fun lo pr _ M h =>
    ∀ ω ∈ h.PreT lo pr M, ∀ S ∈ h.last pr M ω, ¬ Tests h.R h.rs (cenTau pr.c₃ M) ω (pr.J M + 1) S →
      ∃ (isNorm : Bool) (x : Site h.L) (χ : Site h.L → ℂ),
        JointWitness (gB (h.dT pr M ω) ((h.rs ω).Δ S)) ((h.rs ω).supp S) (h.nb M ω S)
          (Real.exp (h.logZ pr M)) (cenTau pr.c₃ M) (lastTime M) isNorm x χ ∧
        ∃ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
          IsListFrom root (lastCount M) (h.step M) (listBlock M) D ∧
          listSet h.L D ⊆ h.nb M ω S ∧
          D.length ≤ 6 * D.countP (fun z => decide (2 * Real.exp (-cenR pr.c₃ M) ≤
            ‖jointWitnessVec (gB (h.dT pr M ω) ((h.rs ω).Δ S)) ((h.rs ω).supp S) χ
              (toSite h.L z)‖)) := by
  have hcq : 0 < lo.cq := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCq : 1 ≤ lo.Cq := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD₂ : 10 ≤ lo.D₂ := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ₀ : 0 < lo.ρ₀ := hlo.2.2.2.2.2.2.1
  obtain ⟨n₀, hO⟩ := hO lo.cq hcq
  refine Eventually.of_forall fun kt => Eventually.of_forall fun sl => Eventually.of_forall
    fun c => Eventually.of_forall fun cx => wit_order fun pr hC₁ hRs hc₃ hH₃ hcv e => ?_
  filter_upwards [wit_sizes, wit_excess, wit_time 1,
    wit_logZ (A := 1) (C := lo.Cq + 1) hC₁ hRs hc₃ hH₃ (by linarith),
    wit_scales (C := lo.Cq + 1) (D₂ := lo.D₂) n₀ hC₁ hRs hc₃ hH₃ (by linarith) hD₂ hρ₀,
    cen_schedule_eventually (ε := 1) (C₁ := pr.C₁) (R := pr.Rs) one_pos (by linarith) hRs,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / lo.cq)]
    with M hs hη hT hZ hsc hsch hΛc h ok ω hω S hS hfail
  obtain ⟨hM32, hΛ, hnn, hnM, hHb, hs⟩ := hs
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hrange : CenRange (lo.Cq + 1) M (h.K M) (pVol h.L) := ok.range.1
  have hYc : lo.cq * Real.log M ≤ h.Y := ok.range.2.1
  have hY1 : 1 ≤ h.Y := by
    refine le_trans ?_ hYc
    rwa [div_le_iff₀' hcq] at hΛc
  have hYq : lo.cq ≤ h.Y := le_trans (le_mul_of_one_le_right hcq.le (by linarith)) hYc
  have hY : 0 < h.Y := by linarith
  have hJ : 1 ≤ pr.J M := le_trans (by norm_num) hsch.1
  obtain ⟨hη', hMm, hmM, hK⟩ := CenHost.wit_mass ok hM1 hY hη
  obtain ⟨hh2, hhl, -, hcard⟩ := hs _ hη'.1 hη'.2
  obtain ⟨-, z2, -, z4, z5, z6, -⟩ := hZ _ _ hrange
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hsc _ _ h.L hrange rfl ok.vol.2
  obtain ⟨r, r1, r2, r3⟩ := c12 (h.step M) (le_trans (by omega) hh2) hhl
  obtain ⟨-, -, hrun, -, hfor, hcap, hall⟩ := hω
  obtain ⟨⟨-, -, -, hB, hSc, -⟩, -⟩ := hfor S hS
  obtain ⟨-, -, -, hdiag⟩ := hall S hS
  have hT1 : 1 ≤ lastTime M := hT.2.1
  have hreach := (hrun (pr.J M + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).1
  have hgood := CenHost.wit_root ok hY hK hrun hcap c9 c7
  have hτT : 0 ≤ cenTau pr.c₃ M * lastTime M := mul_nonneg z5.le (by linarith)
  have hF := CenHost.wit_supp ok z5 (by linarith)
    (z2.trans (div_le_self hτT (by norm_num))) hgood hfail
  have hKM : h.K M ≤ M := (div_le_self (by linarith) hY1).trans hmM
  have hp1 : 1 ≤ pVol h.L := hrange.2.2.2.1
  have hHp : 0 ≤ pr.H₃ * pVol h.L := mul_nonneg (by linarith) (by linarith)
  have hP : 0 < M ^ lo.D₂ := Real.rpow_pos_of_pos hM0 _
  -- the sizes of the component
  have hΔn : ‖(h.rs ω).Δ S‖ ≤ Real.exp (h.logZ pr M) ^ (1 / 10 : ℝ) :=
    (wit_resid_norm (ok.resid ω) hM1 hK hKM hD₂ S).trans
      ((mul_le_mul_of_nonneg_left hB (by positivity)).trans c3)
  have hFc : (((h.rs ω).supp S).card : ℝ) ≤
      M ^ lo.D₂ * (pr.H₃ * pVol h.L + pr.H₃ * pVol h.L) := by
    refine (wit_resid_card (ok.resid ω) S).trans (mul_le_mul_of_nonneg_left ?_ hP.le)
    exact add_le_add (hSc.trans (div_le_self hHp (by linarith))) hB
  have hq1 : (1 : ℝ) ≤ (2 * M ^ 2 + 1) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have hFZ : (((h.rs ω).supp S).card : ℝ) ≤ Real.exp (h.logZ pr M) ^ (1 / 10 : ℝ) :=
    hFc.trans ((le_mul_of_one_le_right (by positivity) hq1).trans c4)
  have hAZ : ((h.nb M ω S).card : ℝ) ≤ Real.exp (h.logZ pr M) ^ (1 / 10 : ℝ) :=
    (CenHost.wit_nb_card M ω S).trans
      ((mul_le_mul_of_nonneg_right hFc (by positivity)).trans c4)
  have hFA : (h.rs ω).supp S ⊆ h.nb M ω S := fun x hx =>
    CenHost.wit_mem_nb.2 ⟨x, hx, by rw [torusDist_self, Nat.cast_zero]; positivity⟩
  -- a site within the radius of the box lies in the buffer
  have hnear : ∀ x ∈ (h.rs ω).supp S, ∀ z, torusDist x z ≤
      2 * r + lastCount M * (2 * h.step M + 1) → z ∈ h.nb M ω S := fun x hx z hz =>
    CenHost.wit_mem_nb.2 ⟨x, hx, by
      rw [transferSquares_torusDist_comm]
      exact (Nat.cast_le.2 hz).trans r3⟩
  have hbuf : BufferOK (h.dT pr M ω) (h.Href ω (pr.J M) (h.kT pr M)) ((h.rs ω).Δ S)
      ((h.rs ω).supp S) (h.nb M ω S) h.Y (fun x => h.v ω (h.kT pr M) x - h.u) (lastCount M)
      (h.step M) (2 * r) (2 * r) := by
    refine ⟨fun x hx z hz => ⟨hnear x hx z (hz.trans (Nat.le_add_right _ _)), ?_⟩,
      fun root ⟨x, hx, hxr⟩ σ hσ => ?_⟩
    · refine CenHost.wit_native_row ok hY.ne' hreach hJ hS hx ?_
      have h1 : (torusDist x z : ℝ) ≤ ((2 * r + lastCount M * (2 * h.step M + 1) : ℕ) : ℝ) :=
        Nat.cast_le.2 (hz.trans (Nat.le_add_right _ _))
      exact h1.trans (r3.trans c10)
    · exact hdiag root (hnear x hx _ (hxr.trans (Nat.le_add_right _ _))) σ hσ
  have hβ : (h.dT pr M ω).β = 1 / h.K M * Real.exp (-lastTime M) := by
    rw [CenHost.wit_dT ok ω]
    rfl
  have hcardL : Real.log (Fintype.card (Site h.L)) ≤ Real.exp (lastTime M) := by
    refine le_trans (le_of_eq ?_) c8
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring_nf
  have hlogZ : Real.log (Real.exp (h.logZ pr M)) ≤ cenTau pr.c₃ M * lastTime M / 10 ^ 5 := by
    rw [Real.log_exp]
    exact z2
  obtain ⟨isNorm, x, χ, hJW, root, D, ⟨x', hx', hxr⟩, hlist, hcount⟩ :=
    hO (cenTau pr.c₃ M) (lastTime M) (Real.exp (h.logZ pr M)) (1 / h.K M) h.Y h.L
      (h.Href ω (pr.J M) (h.kT pr M)) ((h.rs ω).Δ S) (h.dT pr M ω) ((h.rs ω).supp S)
      (h.nb M ω S) (fun x => h.v ω (h.kT pr M) x - h.u) (lastCount M) (h.step M) (listBlock M) r
      hYq z5 z6 hgood c6 hT1 hlogZ hβ c5 (div_le_one_of_le₀ c1 hK.le) hcardL
      (wit_resid_real (ok.resid ω) S) (fun x z hxz => wit_resid_supp (ok.resid ω) S hxz)
      (wit_opNorm hΔn) hF hFA hFZ hAZ
      c11 z4 hHb hh2 hcard r1 r2 hbuf (fun hpass => hfail fun x => by
        rw [ok.nodes.2.1]
        exact hpass x)
  refine ⟨isNorm, x, χ, hJW, root, D, hlist, fun z hz => ?_, hcount⟩
  exact hnear x' hx' z (list_margin hlist hxr z hz)

end Anderson2D.Inner
