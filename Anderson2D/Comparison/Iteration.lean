module

public import Anderson2D.Comparison.Annulus

/-!
# The iteration over masks, (46.16)

Applying the contraction across an annulus to the annuli of radii `h_k = 10^k ⌈N^{1/3}⌉`, starting
from the empty mask, bounds the probed entry `E |S(∅)_{ij}|^{1/2}` of the law with every cell
completed by `C N^{-B-1}` for `d(i, j) ≥ N/20`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 256

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-! ### Unitarity of the probed scattering matrix -/

section Scat

variable {N : ℕ} [NeZero N]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem iteration_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem iteration_ham_transpose (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, iteration_hop_transpose, Matrix.diagonal_transpose]

/-- `S_0` is unitary for nonnegative strengths (§37.2.1), and `S_0 = 1` when `Ĥ - E - iD` is
singular. -/
private theorem iteration_scat_unitary (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ) :
    scatMatrix (torusHam N v) a E 0 ∈ unitaryGroup (Site N) ℂ := by
  by_cases hdet : IsUnit (scatArg (torusHam N v) a E 0).det
  · exact scatMatrix_mem_unitaryGroup (iteration_ham_transpose v) ha E hdet
  · have h0 : scatResolvent (torusHam N v) a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hdet
    have h1 : scatMatrix (torusHam N v) a E 0 = 1 := by
      simp only [scatMatrix, h0, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
    rw [h1]
    exact one_mem _

omit [NeZero N] in
/-- The probes are nonnegative. -/
private theorem iteration_probe_nonneg (i j : Site N) {γ : ℝ} (hγ : 0 ≤ γ) (x : Site N) :
    0 ≤ probeVec i j γ x := by
  simp only [probeVec]
  split_ifs
  · exact hγ
  · exact le_rfl

/-- The probed scattering matrix is unitary for nonnegative strengths. -/
private theorem iteration_probed_unitary {w : Sample N} (hw : ∀ x, 0 ≤ w.2 x) (E : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (i j : Site N) : probedScat N E γ i j w ∈ unitaryGroup (Site N) ℂ :=
  iteration_scat_unitary w.1 _ (fun x => add_nonneg (hw x) (iteration_probe_nonneg i j hγ x)) E

/-- The columns of a unitary matrix are unit vectors: `Σ_x |U_xj|² = 1`. -/
private theorem iteration_col_sum {U : Matrix (Site N) (Site N) ℂ}
    (hU : U ∈ unitaryGroup (Site N) ℂ) (j : Site N) : ∑ x, ‖U x j‖ ^ 2 = 1 := by
  have h1 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have h2 : (star U * U) j j = 1 := by rw [h1, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h2
  have h3 : ∀ x, star U j x * U x j = ((‖U x j‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  simp_rw [h3] at h2
  exact_mod_cast h2

end Scat

/-! ### The strengths of the mask laws -/

section Laws

/-- Under the exposed law with relative strengths `t ≥ 0` at every candidate, and `t = 0` at
the candidates off `A`, all strengths are nonnegative and vanish off `A` almost surely. -/
private theorem iteration_ae_str {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M σ : ℝ)
    (hσ0 : 0 ≤ σ) (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ]
    (st : Site L → Measure (ℝ × ℝ)) [∀ z, IsProbabilityMeasure (st z)] (A : Finset (Site L))
    (hst : ∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1 ∧ (z ∉ A → p.1 = 0)) :
    ∀ᵐ w ∂exposedLaw L Lc P c₀ M σ μ st, ∀ z, 0 ≤ w.2 z ∧ (z ∉ A → w.2 z = 0) := by
  have : ∀ c, SigmaFinite (cellStateLaw μ (st c)) := fun c => by
    unfold cellStateLaw; infer_instance
  have hcell : ∀ c : Site L, ∀ᵐ cs ∂cellStateLaw μ (st c),
      0 ≤ cs.2.1 ∧ (c ∉ A → cs.2.1 = 0) := by
    intro c
    rw [cellStateLaw, ae_add_measure_iff]
    constructor
    · exact (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
        (ν := st c)).ae (hst c)
    · refine (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = false})
        (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).ae
          (p := fun q : ℝ × ℝ => 0 ≤ q.1 ∧ (c ∉ A → q.1 = 0)) ?_
      rw [ae_dirac_eq]
      simp
  have hpi : ∀ᵐ c ∂(Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st c)),
      ∀ i : candSet L P c₀, 0 ≤ (c i).2.1 ∧ ((i : Site L) ∉ A → (c i).2.1 = 0) :=
    Measure.ae_pi_le_pi (Filter.eventually_pi fun i : candSet L P c₀ => hcell i)
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun c : candSet L P c₀ =>
    cellStateLaw μ (st c)) (ν := Measure.pi fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal M⁻¹))).ae hpi
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) |
      ∀ z, 0 ≤ w.2 z ∧ (z ∉ A → w.2 z = 0)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun z => ?_
    have hm : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => w.2 z :=
      (measurable_pi_apply z).comp measurable_snd
    rw [Set.ofPred_and]
    refine (measurableSet_le measurable_const hm).inter ?_
    by_cases hz : z ∈ A
    · simp only [hz, not_true_eq_false, false_implies, Set.ofPred_true, MeasurableSet.univ]
    · simp only [hz, not_false_eq_true, true_implies]
      exact measurableSet_eq_fun hm measurable_const
  rw [exposedLaw, ae_map_iff (exposedMap_measurable L Lc P c₀ σ).aemeasurable hS]
  filter_upwards [hprod] with x hx z
  simp only [exposedMap]
  split_ifs with h1 h2
  · exact ⟨mul_nonneg hσ0 (hx _).1, fun hz => by rw [(hx ⟨z, h1⟩).2 hz, mul_zero]⟩
  · exact ⟨le_rfl, fun _ => rfl⟩
  · exact ⟨le_rfl, fun _ => rfl⟩

/-- The completed status has relative strength `0` almost surely. -/
private theorem iteration_complete_ae (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) :
    ∀ᵐ p ∂completeStatus χ Astar σ τ n, p.1 = 0 := by
  unfold completeStatus
  have hm : Measurable fun y : Fin (n + 1) → ℝ => ((0 : ℝ), ∑ k, y k) :=
    measurable_const.prodMk (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
  rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)]
  exact Filter.Eventually.of_forall fun _ => rfl

variable {N : ℕ} [NeZero N]

/-- Under the law of `S(A)` the strengths are nonnegative and vanish off `A` almost surely. -/
private theorem iteration_mask_good {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A : Finset (Site N)) :
    ∀ᵐ w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n A, ∀ x, 0 ≤ w.2 x ∧ (x ∉ A → w.2 x = 0) := by
  have hstp : ∀ c, IsProbabilityMeasure (maskStatus χ M τ T n A c) := fun c =>
    (stageStatus_prob hχ hM hτ0 hτ1 hn hT A ∅ le_rfl c).1
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw
    infer_instance
  refine iteration_ae_str c₀ M (markProb M) (Real.exp_pos _).le (stdCellLaw χ M D₁ D₂ Db cc) _
    A fun c => ?_
  have h1 := (stageStatus_prob hχ hM hτ0 hτ1 hn hT A ∅ le_rfl c).2
  by_cases hc : c ∈ A
  · exact h1.mono fun p hp => ⟨hp, fun h' => absurd hc h'⟩
  · have h2 : ∀ᵐ p ∂maskStatus χ M τ T n A c, p.1 = 0 := by
      simp only [maskStatus, stageStatus, hc, Finset.notMem_empty, ↓reduceIte]
      exact iteration_complete_ae _ _ _ _ _
    filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, fun _ => hp2⟩

/-- The parameters of the setting of §46 at `M ≥ 1` with `K = 𝔪/Y ≥ 9 log M`: `0 ≤ τ < 1`,
`T ≥ 0` and `n ≥ 1`. -/
private theorem iteration_setting {κ C₀ C c M Y CT CN τ T : ℝ} {cc : CellChoice (cellSide M)}
    {n : ℕ} (hM : 1 ≤ M) (hCT : 1 ≤ CT) (hK9 : 9 * Real.log M ≤ trialMass M / Y)
    (hset : CompSetting κ C₀ C c M Y CT CN τ T cc n N) :
    0 ≤ τ ∧ τ < 1 ∧ 0 ≤ T ∧ 1 ≤ n := by
  obtain ⟨-, hn, -, hN, hT, hτ⟩ := hset
  have hK0 : 0 ≤ trialMass M / Y :=
    le_trans (mul_nonneg (by norm_num) (Real.log_nonneg hM)) hK9
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hL : 0 < Real.log (10 * (N : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  have hs : 0 < passTime M CT CN (trialMass M / Y) := by
    unfold passTime
    rw [← hN]
    have : 0 ≤ CT * (trialMass M / Y) := mul_nonneg (by linarith) hK0
    nlinarith
  refine ⟨by rw [hτ]; exact (Real.exp_pos _).le, ?_, ?_, hn⟩
  · rw [hτ, Real.exp_lt_one_iff]
    linarith
  · rw [hT]
    exact mul_nonneg (by linarith) hK0

/-- `𝒯(P') ≤ 1` when the cell law is a probability measure (§46.2). -/
private theorem iteration_transMask_le_one {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ}
    (hM : 0 < M) (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    (hcell : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc)) (c₀ : Site N) {τ T : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (i j : Site N)
    (P' : Finset (Site N)) : transMask χ M D₁ D₂ Db cc N c₀ τ T n i j P' ≤ 1 := by
  have hprob : IsProbabilityMeasure (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n P') := by
    unfold maskLaw stdExposed
    exact exposedLaw_isProbability N (cellSide M) (candPeriod M) c₀ M (markProb M) _ _
      fun c => (stageStatus_prob hχ hM hτ0 hτ1 hn hT P' ∅ le_rfl c).1
  have hγ : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold transMask
  calc ∫⁻ w, ENNReal.ofReal ((∑ x ∈ insert i P',
          ‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w x j‖ ^ 2) ^ (1 / 4 : ℝ))
          ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n P'
      ≤ ∫⁻ _, 1 ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n P' := by
        refine lintegral_mono_ae ?_
        filter_upwards [iteration_mask_good hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT P'] with w hw
        have hU := iteration_probed_unitary (fun x => (hw x).1) cc.E hγ i j
        have hs : ∑ x ∈ insert i P',
            ‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w x j‖ ^ 2 ≤ 1 := by
          rw [← iteration_col_sum hU j]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by positivity)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_one (Finset.sum_nonneg fun _ _ => by positivity) hs (by norm_num))
    _ = 1 := by simp

end Laws

/-! ### The count of annuli -/

/-- If `h_K > N/10⁴` and `N ≥ 10^{26}`, then `(10^{-204})^K ≤ N^{-101}` (§46.2). -/
private theorem iteration_count {N : ℕ} (hN : (10 : ℝ) ^ 26 ≤ N) {K : ℕ}
    (hK : (N : ℝ) / 10 ^ 4 < annulusRadius N K) :
    (1 / 10 ^ 204 : ℝ) ^ K ≤ (N : ℝ) ^ (-(101 : ℝ)) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  set u : ℝ := (N : ℝ) ^ (1 / 3 : ℝ) with hu
  have hu3 : u ^ 3 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  have hu0 : 0 ≤ u := Real.rpow_nonneg hN0 _
  have hu1 : 1 ≤ u := by
    by_contra hlt
    push Not at hlt
    have h1 : u ^ 3 < 1 := pow_lt_one₀ hu0 hlt (by norm_num)
    rw [hu3] at h1
    have h2 : (1 : ℝ) ≤ 10 ^ 26 := by norm_num
    linarith
  set x : ℝ := (10 : ℝ) ^ K with hx
  have hx0 : 0 < x := by positivity
  have ha : (⌈u⌉₊ : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0
  have hxu : u ^ 2 < 2 * 10 ^ 4 * x := by
    unfold annulusRadius at hK
    rw [← hu, ← hx, div_lt_iff₀ (by norm_num)] at hK
    have h2 : x * (⌈u⌉₊ : ℝ) ≤ x * (2 * u) := by gcongr; linarith
    have h3 : u * u ^ 2 < u * (2 * 10 ^ 4 * x) := by
      have : u * u ^ 2 = u ^ 3 := by ring
      rw [this, hu3]
      nlinarith
    exact lt_of_mul_lt_mul_left h3 hu0
  have hpow : u ^ 408 < (2 * 10 ^ 4) ^ 204 * x ^ 204 := by
    rw [← mul_pow, show 408 = 2 * 204 from rfl, pow_mul]
    exact pow_lt_pow_left₀ hxu (by positivity) (by norm_num)
  have hbig : (2 * 10 ^ 4 : ℝ) ^ 204 ≤ u ^ 105 := by
    calc (2 * 10 ^ 4 : ℝ) ^ 204 ≤ ((10 : ℝ) ^ 26) ^ 35 := by norm_num
      _ ≤ (u ^ 3) ^ 35 := by rw [hu3]; exact pow_le_pow_left₀ (by positivity) hN _
      _ = u ^ 105 := by rw [← pow_mul]
  have hfin : (N : ℝ) ^ 101 ≤ x ^ 204 := by
    rw [← hu3, ← pow_mul]
    have hc : (0 : ℝ) < (2 * 10 ^ 4) ^ 204 := by positivity
    have h1 : u ^ 303 * (2 * 10 ^ 4) ^ 204 ≤ u ^ 408 := by
      rw [show 408 = 303 + 105 from rfl, pow_add]
      gcongr
    have h2 : u ^ 303 * (2 * 10 ^ 4) ^ 204 < x ^ 204 * (2 * 10 ^ 4) ^ 204 := by
      rw [mul_comm (x ^ 204)]
      exact lt_of_le_of_lt h1 hpow
    exact (lt_of_mul_lt_mul_right h2 hc.le).le
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 101 := by
    have : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN
    positivity
  have hl : (1 / 10 ^ 204 : ℝ) ^ K = 1 / x ^ 204 := by
    rw [hx, div_pow, one_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [hl, Real.rpow_neg hN0, show (101 : ℝ) = ((101 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    one_div]
  exact inv_anti₀ hNpos hfin

/-! ### (46.16) -/

/-- (46.16): `E |S(∅)_{ij}|^{1/2} ≤ C N^{-B-1}` for `d(i, j) ≥ N/20`, with `ε₀` fixed
by Lemma 28 at `δ_* = 10^{-2(B+2)}`. -/
theorem mask_iteration {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ ε₀ C₃ : ℝ, 0 < ε₀ ∧ 0 < C₃ ∧
      ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ →
      ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j →
      TerminalSmall χ M D₁ D₂ Db cc N c₀ τ T n ε₀ → (N : ℝ) / 20 ≤ torusDist i j →
        ∫⁻ w, ENNReal.ofReal (‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w i j‖ ^ (1 / 2 : ℝ))
            ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n ∅ ≤
          ENNReal.ofReal (C₃ * (N : ℝ) ^ (-(101 : ℝ))) := by
  classical
  have hχ : IsShiftCutoff χ := hK.1
  obtain ⟨-, hκ, hC₀, hC, hc, hD₁, hDb, -, -, -⟩ := id hK
  obtain ⟨D₂a, hann⟩ := annulus_contract hK
  refine ⟨max D₂a (2 * C₀ + 5), fun D₂ hD₂ => ?_⟩
  have hD₂a : D₂a ≤ D₂ := le_trans (le_max_left _ _) hD₂
  have hD₂b : 2 * C₀ + 5 ≤ D₂ := le_trans (le_max_right _ _) hD₂
  set δ : ℝ := 1 / 10 ^ 204 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by rw [hδ]; norm_num
  have hδ12 : 0 ≤ 1 - 2 * δ := by rw [hδ]; norm_num
  obtain ⟨ε₀, C₇, hε₀, hC₇, hann'⟩ := hann D₂ hD₂a δ hδ0
  obtain ⟨M₃, hM₃⟩ := stdCellLaw_isProb hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂b hDb
  refine ⟨ε₀, 2 * C₇ + 1, hε₀, by positivity, fun CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hann' CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  refine ⟨max (max M₁ M₂) (max M₃ 1),
    fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ i j hfree hsm hij => ?_⟩
  have hMa : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMb : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hMc : M₃ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM1 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hM0 : 0 < M := by linarith
  obtain ⟨-, -, -, -, -, hN26, -, hK9, -⟩ := hM₂ M hMb Y hY1 hY2
  obtain ⟨hτ0, hτ1, hT, hn⟩ := iteration_setting hM1 hCT hK9 hS
  have hN : (10 : ℝ) ^ 26 ≤ N := by
    rw [hS.2.2.2.1]
    exact hN26
  have hcell := hM₃ M hMc cc hS.1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  -- the radii and the masks
  set a : ℕ := ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ with ha
  have hra : ∀ k, annulusRadius N k = (10 : ℝ) ^ k * a := fun k => rfl
  have hr0 : ∀ k, 0 ≤ annulusRadius N k := fun k => by rw [hra]; positivity
  have hru : ∀ k, (N : ℝ) ^ (1 / 3 : ℝ) ≤ annulusRadius N k := fun k => by
    rw [hra]
    calc (N : ℝ) ^ (1 / 3 : ℝ) ≤ a := Nat.le_ceil _
      _ = 1 * (a : ℝ) := (one_mul _).symm
      _ ≤ (10 : ℝ) ^ k * a := by gcongr; exact one_le_pow₀ (by norm_num)
  have hrmono : ∀ l k, l < k → 10 * annulusRadius N l ≤ annulusRadius N k := fun l k hlk => by
    rw [hra, hra, ← mul_assoc, ← pow_succ']
    gcongr
    · norm_num
    · exact hlk
  set P : ℕ → Finset (Site N) := fun k =>
    (Finset.range k).biUnion fun l => annulus (candPeriod M) c₀ i (annulusRadius N l) with hP
  have hP0 : P 0 = ∅ := by simp [hP]
  have hPs : ∀ k, P (k + 1) = P k ∪ annulus (candPeriod M) c₀ i (annulusRadius N k) :=
    fun k => by
      simp only [hP, Finset.range_add_one, Finset.biUnion_insert]
      exact Finset.union_comm _ _
  have hPsub : ∀ k, P k ⊆ candSet N (candPeriod M) c₀ ∩ maxBall i (annulusRadius N k) := by
    intro k o ho
    simp only [hP, Finset.mem_biUnion, Finset.mem_range] at ho
    obtain ⟨l, hl, ho⟩ := ho
    simp only [annulus, Finset.mem_filter] at ho
    refine Finset.mem_inter.2 ⟨ho.1, ?_⟩
    simp only [maxBall, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hrmono l k hl
    have h2 := hr0 l
    linarith [ho.2.2]
  set c' : ℝ := C₇ * (N : ℝ) ^ (-(101 : ℝ)) with hc'
  have hc'0 : 0 ≤ c' := by positivity
  set 𝒯 : Finset (Site N) → ℝ≥0∞ := fun P' => transMask χ M D₁ D₂ Db cc N c₀ τ T n i j P'
    with h𝒯
  -- one application of (46.1)
  have hstep : ∀ k, annulusRadius N k ≤ N / 10 ^ 4 →
      𝒯 (P k) ≤ ENNReal.ofReal δ * 𝒯 (P (k + 1)) + ENNReal.ofReal c' := by
    intro k hk
    rw [hPs]
    exact hM₁ M hMa Y hY1 hY2 cc τ T n N hS c₀ i j hfree hsm (annulusRadius N k) (hru k) hk
      (by linarith) (P k) (hPsub k)
  -- the iteration
  have hiter : ∀ k, (∀ l < k, annulusRadius N l ≤ N / 10 ^ 4) →
      𝒯 ∅ ≤ ENNReal.ofReal (δ ^ k) * 𝒯 (P k) +
        ENNReal.ofReal (c' * ∑ l ∈ Finset.range k, δ ^ l) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hP0]
    | succ k ih =>
      intro hk
      have h1 := ih fun l hl => hk l (by omega)
      have h2 := hstep k (hk k (by omega))
      have e1 : ENNReal.ofReal (δ ^ (k + 1)) = ENNReal.ofReal (δ ^ k) * ENNReal.ofReal δ := by
        rw [pow_succ, ENNReal.ofReal_mul (by positivity)]
      have e2 : ENNReal.ofReal (c' * ∑ l ∈ Finset.range (k + 1), δ ^ l) =
          ENNReal.ofReal (c' * ∑ l ∈ Finset.range k, δ ^ l) +
            ENNReal.ofReal (δ ^ k) * ENNReal.ofReal c' := by
        rw [Finset.sum_range_succ, mul_add,
          ENNReal.ofReal_add (by positivity) (by positivity), mul_comm c' (δ ^ k),
          ENNReal.ofReal_mul (pow_nonneg hδ0.le k)]
      calc 𝒯 ∅ ≤ ENNReal.ofReal (δ ^ k) * 𝒯 (P k) +
            ENNReal.ofReal (c' * ∑ l ∈ Finset.range k, δ ^ l) := h1
        _ ≤ ENNReal.ofReal (δ ^ k) * (ENNReal.ofReal δ * 𝒯 (P (k + 1)) + ENNReal.ofReal c') +
            ENNReal.ofReal (c' * ∑ l ∈ Finset.range k, δ ^ l) := by gcongr
        _ = ENNReal.ofReal (δ ^ (k + 1)) * 𝒯 (P (k + 1)) +
            ENNReal.ofReal (c' * ∑ l ∈ Finset.range (k + 1), δ ^ l) := by
          rw [e1, e2]
          ring
  -- the number of admissible radii
  have hex : ∃ k, (N : ℝ) / 10 ^ 4 < annulusRadius N k := by
    refine ⟨N, ?_⟩
    have ha1 : (1 : ℝ) ≤ a := by
      have : 0 < a := Nat.ceil_pos.2 (Real.rpow_pos_of_pos
        (lt_of_lt_of_le (by norm_num) hN) _)
      exact_mod_cast this
    have hNlt : (N : ℝ) < 10 ^ N := by exact_mod_cast Nat.lt_pow_self (by norm_num)
    rw [hra]
    calc (N : ℝ) / 10 ^ 4 ≤ N := div_le_self hN0 (by norm_num)
      _ < 10 ^ N := hNlt
      _ = 10 ^ N * 1 := (mul_one _).symm
      _ ≤ 10 ^ N * a := by gcongr
  set K := Nat.find hex with hKdef
  have hKspec : (N : ℝ) / 10 ^ 4 < annulusRadius N K := Nat.find_spec hex
  have hKmin : ∀ l < K, annulusRadius N l ≤ N / 10 ^ 4 := fun l hl =>
    not_lt.1 (Nat.find_min hex hl)
  have hδK : δ ^ K ≤ (N : ℝ) ^ (-(101 : ℝ)) := iteration_count hN hKspec
  have hgeom' : ∀ k, ∑ l ∈ Finset.range k, δ ^ l ≤ 2 - 2 * δ ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h3 : 0 ≤ δ ^ k * (1 - 2 * δ) := mul_nonneg (pow_nonneg hδ0.le k) hδ12
      linarith [ih, h3]
  have hgeom : ∑ l ∈ Finset.range K, δ ^ l ≤ 2 := by
    have := pow_nonneg hδ0.le K
    linarith [hgeom' K]
  -- the left side is `𝒯(∅)`
  have hL : ∫⁻ w, ENNReal.ofReal
      (‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w i j‖ ^ (1 / 2 : ℝ))
        ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n ∅ = 𝒯 ∅ := by
    simp only [h𝒯, transMask, Finset.insert_empty, Finset.sum_singleton]
    refine lintegral_congr fun w => ?_
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hL]
  calc 𝒯 ∅ ≤ ENNReal.ofReal (δ ^ K) * 𝒯 (P K) +
        ENNReal.ofReal (c' * ∑ l ∈ Finset.range K, δ ^ l) := hiter K hKmin
    _ ≤ ENNReal.ofReal (δ ^ K) * 1 + ENNReal.ofReal (c' * 2) := by
        gcongr
        exact iteration_transMask_le_one hχ hM0 D₁ D₂ Db cc hcell c₀ hτ0 hτ1 hn hT i j (P K)
    _ = ENNReal.ofReal (δ ^ K + c' * 2) := by
        rw [mul_one, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((2 * C₇ + 1) * (N : ℝ) ^ (-(101 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hc']
        linarith

end Anderson2D.Comparison
