module

public import Anderson2D.Comparison.Passes
public import Anderson2D.Transmission.DiskIntegral

/-!
# Contraction across an annulus, Lemma 28

Integrating the bounds of the two passes over the disk `|z| ≤ 1` gives the contraction (46.1)
of the transmission mask across an annulus, Lemma 28.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 256

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-! ### The probed scattering matrix -/

section Scat

variable {N : ℕ} [NeZero N]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem annulus_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem annulus_ham_transpose (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, annulus_hop_transpose, Matrix.diagonal_transpose]

/-- The entries of `S_ξ = I + 2i U G_ξ U`, `U = diag √a`. -/
private theorem annulus_scat_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E ξ : ℝ) (x y : Site N) :
    scatMatrix H a E ξ x y = (if x = y then 1 else 0) + 2 * Complex.I *
      (((Real.sqrt (a x) : ℝ) : ℂ) * scatResolvent H a E ξ x y * ((Real.sqrt (a y) : ℝ) : ℂ)) := by
  simp only [scatMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]

/-- `S_0` is unitary for nonnegative strengths (§37.2.1), and `S_0 = 1` when `Ĥ - E - iD` is
singular. -/
private theorem annulus_scat_unitary (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ) :
    scatMatrix (torusHam N v) a E 0 ∈ unitaryGroup (Site N) ℂ := by
  by_cases hdet : IsUnit (scatArg (torusHam N v) a E 0).det
  · exact scatMatrix_mem_unitaryGroup (annulus_ham_transpose v) ha E hdet
  · have h0 : scatResolvent (torusHam N v) a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hdet
    have h1 : scatMatrix (torusHam N v) a E 0 = 1 := by
      simp only [scatMatrix, h0, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
    rw [h1]
    exact one_mem _

/-- An off-diagonal entry `S_xb` vanishes when the strength at `x` vanishes. -/
private theorem annulus_scat_zero (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ} (E ξ : ℝ)
    {x b : Site N} (hxb : x ≠ b) (hx : a x = 0) : scatMatrix H a E ξ x b = 0 := by
  rw [annulus_scat_apply, hx, Real.sqrt_zero]
  simp [hxb]

omit [NeZero N] in
/-- The probes are nonnegative. -/
private theorem annulus_probe_nonneg (i j : Site N) {γ : ℝ} (hγ : 0 ≤ γ) (x : Site N) :
    0 ≤ probeVec i j γ x := by
  simp only [probeVec]
  split_ifs
  · exact hγ
  · exact le_rfl

/-- The probed scattering matrix is unitary for nonnegative strengths. -/
private theorem annulus_probed_unitary {w : Sample N} (hw : ∀ x, 0 ≤ w.2 x) (E : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (i j : Site N) : probedScat N E γ i j w ∈ unitaryGroup (Site N) ℂ :=
  annulus_scat_unitary w.1 _ (fun x => add_nonneg (hw x) (annulus_probe_nonneg i j hγ x)) E

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem annulus_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem annulus_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (annulus_meas_det hA).inv.mul (annulus_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem annulus_meas_arg (γ : Site N → ℝ) (E ξ : ℝ) (i j : Site N) :
    Measurable fun w : Sample N => scatArg (torusHam N w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of the probed scattering matrix are measurable in the sample. -/
private theorem annulus_meas_scat (E γ : ℝ) (i j x y : Site N) :
    Measurable fun w : Sample N => probedScat N E γ i j w x y := by
  unfold probedScat
  simp only [annulus_scat_apply]
  have hst : ∀ z, Measurable fun w : Sample N => (w.2 + probeVec i j γ) z := fun z => by
    simp only [Pi.add_apply]
    have h : Measurable fun w : Sample N => w.2 z := (measurable_pi_apply z).comp measurable_snd
    exact h.add_const _
  have hs : ∀ z, Measurable fun w : Sample N =>
      ((Real.sqrt ((w.2 + probeVec i j γ) z) : ℝ) : ℂ) := fun z =>
    Complex.measurable_ofReal.comp (hst z).sqrt
  have hres : Measurable fun w : Sample N =>
      scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E 0 x y :=
    annulus_meas_inv (annulus_meas_arg _ E 0) x y
  exact measurable_const.add (measurable_const.mul (((hs x).mul hres).mul (hs y)))

/-- The columns of a unitary matrix are unit vectors: `Σ_x |U_xj|² = 1`. -/
private theorem annulus_col_sum {U : Matrix (Site N) (Site N) ℂ}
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

/-- `1 - |U_jj|² = Σ_{x ≠ j} |U_xj|²` for a unitary `U`. -/
private theorem annulus_one_sub {U : Matrix (Site N) (Site N) ℂ}
    (hU : U ∈ unitaryGroup (Site N) ℂ) (j : Site N) :
    1 - Complex.normSq (U j j) = ∑ x ∈ Finset.univ.erase j, ‖U x j‖ ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, ← annulus_col_sum hU j,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  ring

/-- At the end, `j ∉ X`: `Σ_{x ∈ X} |S_xj|² ≤ 1 - |S_jj|²`. -/
private theorem annulus_end_le {w : Sample N} (hw : ∀ x, 0 ≤ w.2 x) (E : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (i j : Site N) {X : Finset (Site N)} (hjX : j ∉ X) :
    ∑ x ∈ X, ‖probedScat N E γ i j w x j‖ ^ 2 ≤
      1 - Complex.normSq (probedScat N E γ i j w j j) := by
  rw [annulus_one_sub (annulus_probed_unitary hw E hγ i j)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun _ _ _ => by positivity)
  refine Finset.mem_erase.2 ⟨fun h => hjX (h ▸ hx), Finset.mem_univ _⟩

/-- At the start, with every strength off `A` zero and `j ∉ {i} ∪ A`:
`1 - |S_jj|² = Σ_{x ∈ {i} ∪ A} |S_xj|²`. -/
private theorem annulus_start_eq {w : Sample N} (hw : ∀ x, 0 ≤ w.2 x) {A : Finset (Site N)}
    (hA : ∀ x, x ∉ A → w.2 x = 0) (E : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {i j : Site N}
    (hij : i ≠ j) (hjA : j ∉ A) :
    1 - Complex.normSq (probedScat N E γ i j w j j) =
      ∑ x ∈ insert i A, ‖probedScat N E γ i j w x j‖ ^ 2 := by
  rw [annulus_one_sub (annulus_probed_unitary hw E hγ i j)]
  symm
  refine Finset.sum_subset (fun x hx => ?_) (fun x hx hxA => ?_)
  · refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_insert.1 hx with h | h
    · exact hij h.symm
    · exact hjA h
  · have hxj : x ≠ j := (Finset.mem_erase.1 hx).1
    rw [Finset.mem_insert, not_or] at hxA
    have hstr : (w.2 + probeVec i j γ) x = 0 := by
      simp [probeVec, hxA.1, hxj, hA x hxA.2]
    rw [probedScat, annulus_scat_zero _ E 0 hxj hstr]
    simp

end Scat

/-! ### The strengths of the mask laws -/

section Laws

/-- Under the exposed law with relative strengths `t ≥ 0` at every candidate, and `t = 0` at
the candidates off `A`, all strengths are nonnegative and vanish off `A` almost surely. -/
private theorem annulus_ae_str {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M σ : ℝ)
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
private theorem annulus_complete_ae (χ : ℝ → ℝ) (Astar σ τ : ℝ) (n : ℕ) :
    ∀ᵐ p ∂completeStatus χ Astar σ τ n, p.1 = 0 := by
  unfold completeStatus
  have hm : Measurable fun y : Fin (n + 1) → ℝ => ((0 : ℝ), ∑ k, y k) :=
    measurable_const.prodMk (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
  rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)]
  exact Filter.Eventually.of_forall fun _ => rfl

variable {N : ℕ} [NeZero N]

/-- Under the law of `S(A)` the strengths are nonnegative and vanish off `A` almost surely. -/
private theorem annulus_mask_good {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A : Finset (Site N)) :
    ∀ᵐ w ∂maskLaw χ M D₁ D₂ Db cc N c₀ τ T n A, ∀ x, 0 ≤ w.2 x ∧ (x ∉ A → w.2 x = 0) := by
  have hstp : ∀ c, IsProbabilityMeasure (maskStatus χ M τ T n A c) := fun c =>
    (stageStatus_prob hχ hM hτ0 hτ1 hn hT A ∅ le_rfl c).1
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw
    infer_instance
  refine annulus_ae_str c₀ M (markProb M) (Real.exp_pos _).le (stdCellLaw χ M D₁ D₂ Db cc) _
    A fun c => ?_
  have h1 := (stageStatus_prob hχ hM hτ0 hτ1 hn hT A ∅ le_rfl c).2
  by_cases hc : c ∈ A
  · exact h1.mono fun p hp => ⟨hp, fun h' => absurd hc h'⟩
  · have h2 : ∀ᵐ p ∂maskStatus χ M τ T n A c, p.1 = 0 := by
      simp only [maskStatus, stageStatus, hc, Finset.notMem_empty, ↓reduceIte]
      exact annulus_complete_ae _ _ _ _ _
    filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, fun _ => hp2⟩

/-- The law of `S(A)` is s-finite. -/
private theorem annulus_mask_sfinite {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A : Finset (Site N)) :
    SFinite (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n A) := by
  have hstp : ∀ c, IsProbabilityMeasure (maskStatus χ M τ T n A c) := fun c =>
    (stageStatus_prob hχ hM hτ0 hτ1 hn hT A ∅ le_rfl c).1
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw
    infer_instance
  have : ∀ c : candSet N (candPeriod M) c₀, SigmaFinite
      (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (maskStatus χ M τ T n A c)) := fun c => by
    unfold cellStateLaw
    infer_instance
  unfold maskLaw stdExposed exposedLaw
  infer_instance

/-- The parameters of the setting of §46 at `M ≥ 1` with `K = 𝔪/Y ≥ 9 log M`: `0 ≤ τ < 1`,
`T ≥ 0` and `n ≥ 1`. -/
private theorem annulus_setting {κ C₀ C c M Y CT CN τ T : ℝ} {cc : CellChoice (cellSide M)}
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

end Laws

/-! ### Measurability of the transmission on the disk -/

section Meas

/-- `h_z(r)` is measurable in `(z, r)`. -/
private theorem annulus_transFun_meas : Measurable fun p : ℂ × ℂ => transFun p.1 p.2 := by
  have hn : Measurable Complex.normSq := Complex.continuous_normSq.measurable
  unfold transFun
  exact ((measurable_const.sub (hn.comp measurable_fst)).mul
    (measurable_const.sub (hn.comp measurable_snd))).div
    (hn.comp (measurable_const.sub (measurable_fst.mul measurable_snd)))

/-- The disk point is measurable in its coordinates. -/
private theorem annulus_diskPoint_meas : Measurable diskPoint := by
  unfold diskPoint
  fun_prop

end Meas

/-! ### One point of the disk -/

section PerPoint

variable {α : Type*} [MeasurableSpace α]

/-- `μ ⊗ (μ ⊗ μ)` integrates a function of the first coordinate as `μ` does. -/
private theorem annulus_triple_fst (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ ω, f ω.1 ∂(μ.prod (μ.prod μ)) = ∫⁻ w, f w ∂μ := by
  have h := lintegral_prod_mul (μ := μ) (ν := μ.prod μ) hf.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa using h

/-- Adding (46.12) and (46.13) at one `z` (§46.1.6): with Markov's inequality
`1{h_z(w) > θ/4} ≤ 4 h_z(w)/θ`,
`E h_z(r^f) ≤ E[h_z(w) 1{h_z(w) ≤ θ}] + (η + 8c_s/θ) E h_z(w) + e₁ + e₂`. -/
private theorem annulus_point {μ μ' : Measure α} [IsProbabilityMeasure μ]
    {Q : Measure ((α × α × α) × α)} (hQ2 : Q.map Prod.snd = μ') {r : α → ℂ}
    (hr : Measurable r) {H : Set (α × α × α)} (hH : MeasurableSet H) (z : ℂ)
    {θ cs η e₁ e₂ : ℝ} (hθ : 0 < θ) (hcs : 0 ≤ cs) (hη : 0 ≤ η) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (h1 : ∫⁻ ω, Hᶜ.indicator (fun _ => ENNReal.ofReal (transFun z (r ω.2))) ω.1 ∂Q ≤
      ∫⁻ ω, ENNReal.ofReal (transFun z (r ω.1) *
          if transFun z (r ω.1) ≤ θ then 1 else 0) ∂(μ.prod (μ.prod μ)) +
        ENNReal.ofReal η * ∫⁻ ω, ENNReal.ofReal (transFun z (r ω.1)) ∂(μ.prod (μ.prod μ)) +
        ENNReal.ofReal e₁)
    (h2 : ∫⁻ ω, H.indicator (fun _ => ENNReal.ofReal (transFun z (r ω.2))) ω.1 ∂Q ≤
      ENNReal.ofReal (2 * cs) * (μ.prod (μ.prod μ)) {ω | θ / 4 < transFun z (r ω.1)} +
        ENNReal.ofReal e₂) :
    ∫⁻ w, ENNReal.ofReal (transFun z (r w)) ∂μ' ≤
      ∫⁻ w, ENNReal.ofReal (transFun z (r w) * if transFun z (r w) ≤ θ then 1 else 0) ∂μ +
        ENNReal.ofReal (η + 8 * cs / θ) * ∫⁻ w, ENNReal.ofReal (transFun z (r w)) ∂μ +
        ENNReal.ofReal (e₁ + e₂) := by
  have ht : Measurable fun w => transFun z (r w) :=
    annulus_transFun_meas.comp (measurable_const.prodMk hr)
  have hg : Measurable fun w => ENNReal.ofReal (transFun z (r w)) :=
    ENNReal.measurable_ofReal.comp ht
  have hgi : Measurable fun w => ENNReal.ofReal (transFun z (r w) *
      if transFun z (r w) ≤ θ then 1 else 0) :=
    ENNReal.measurable_ofReal.comp (ht.mul (Measurable.ite (measurableSet_le ht measurable_const)
      measurable_const measurable_const))
  rw [annulus_triple_fst μ hgi, annulus_triple_fst μ hg] at h1
  have hmk : ENNReal.ofReal (θ / 4) * (μ.prod (μ.prod μ)) {ω | θ / 4 < transFun z (r ω.1)} ≤
      ∫⁻ w, ENNReal.ofReal (transFun z (r w)) ∂μ := by
    calc _ ≤ ENNReal.ofReal (θ / 4) * (μ.prod (μ.prod μ))
          {ω | ENNReal.ofReal (θ / 4) ≤ ENNReal.ofReal (transFun z (r ω.1))} := by
          exact mul_le_mul_right (measure_mono fun ω hω =>
            ENNReal.ofReal_le_ofReal (le_of_lt hω)) _
      _ ≤ ∫⁻ ω, ENNReal.ofReal (transFun z (r ω.1)) ∂(μ.prod (μ.prod μ)) :=
          mul_meas_ge_le_lintegral₀ (hg.comp measurable_fst).aemeasurable _
      _ = _ := annulus_triple_fst μ hg
  have h2' : ∫⁻ ω, H.indicator (fun _ => ENNReal.ofReal (transFun z (r ω.2))) ω.1 ∂Q ≤
      ENNReal.ofReal (8 * cs / θ) * ∫⁻ w, ENNReal.ofReal (transFun z (r w)) ∂μ +
        ENNReal.ofReal e₂ := by
    refine h2.trans (add_le_add ?_ le_rfl)
    have e : ENNReal.ofReal (2 * cs) = ENNReal.ofReal (8 * cs / θ) * ENNReal.ofReal (θ / 4) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    rw [e, mul_assoc]
    gcongr
  have hsplit : ∀ ω : (α × α × α) × α, ENNReal.ofReal (transFun z (r ω.2)) =
      Hᶜ.indicator (fun _ => ENNReal.ofReal (transFun z (r ω.2))) ω.1 +
        H.indicator (fun _ => ENNReal.ofReal (transFun z (r ω.2))) ω.1 := fun ω => by
    by_cases h : ω.1 ∈ H <;> simp [Set.indicator, h]
  have hm1 : Measurable fun ω : (α × α × α) × α =>
      Hᶜ.indicator (fun _ => ENNReal.ofReal (transFun z (r ω.2))) ω.1 := by
    have e : (fun ω : (α × α × α) × α =>
        Hᶜ.indicator (fun _ => ENNReal.ofReal (transFun z (r ω.2))) ω.1) =
        (Prod.fst ⁻¹' Hᶜ).indicator (fun ω => ENNReal.ofReal (transFun z (r ω.2))) := by
      funext ω
      rfl
    rw [e]
    exact (hg.comp measurable_snd).indicator (measurable_fst hH.compl)
  rw [← hQ2, lintegral_map hg measurable_snd, lintegral_congr hsplit, lintegral_add_left hm1]
  calc _ ≤ (∫⁻ w, ENNReal.ofReal (transFun z (r w) *
          if transFun z (r w) ≤ θ then 1 else 0) ∂μ +
        ENNReal.ofReal η * ∫⁻ w, ENNReal.ofReal (transFun z (r w)) ∂μ + ENNReal.ofReal e₁) +
        (ENNReal.ofReal (8 * cs / θ) * ∫⁻ w, ENNReal.ofReal (transFun z (r w)) ∂μ +
          ENNReal.ofReal e₂) := add_le_add h1 h2'
    _ = _ := by
      rw [ENNReal.ofReal_add hη (by positivity), ENNReal.ofReal_add he₁ he₂]
      ring

end PerPoint

/-! ### The integration over the disk -/

section Disk

variable {α : Type*} [MeasurableSpace α]

/-- The disk measure lives on `0 < x ≤ 1/2`. -/
private theorem annulus_disk_ae : ∀ᵐ q ∂diskMeasure, 0 < q.1 ∧ q.1 ≤ 1 / 2 := by
  have h1 : ∀ᵐ q ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (-Real.pi) Real.pi)),
      q ∈ Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (-Real.pi) Real.pi :=
    ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have h2 : ∀ᵐ q ∂diskMeasure, q ∈ Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (-Real.pi) Real.pi :=
    (withDensity_absolutelyContinuous _
      fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ (-(7 : ℝ) / 4) / (2 * Real.pi))).ae_le h1
  exact h2.mono fun q hq => hq.1

/-- The disk measure is s-finite. -/
private theorem annulus_disk_sfinite : SFinite diskMeasure := by
  unfold diskMeasure
  infer_instance

/-- `|z| = 1 - x` at the disk point with coordinates `(x, θ)`, `x ≤ 1`. -/
private theorem annulus_diskPoint_norm (q : ℝ × ℝ) (h : q.1 ≤ 1) : ‖diskPoint q‖ = 1 - q.1 := by
  rw [diskPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- The integration over the disk (§46.1.6, (46.14)): from `c b^{1/4} ≤ ∫ h_z(r) dν`
at the end, the bounds of (46.14) at the start, the strip `x < t` and the bound at each
`z` with `1/2 ≤ |z| ≤ 1 - t`,
`c E F ≤ (C θ^{1/8} + a C) E G + C t^{1/4} + e ν{x ≥ t}`. -/
private theorem annulus_disk {μ μ' : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {r : α → ℂ} (hr : Measurable r) {F G : α → ℝ≥0∞}
    {c CI Cs Cθ t θ a e : ℝ} (hc : 0 < c) (hCI : 0 < CI) (hCs : 0 < Cs) (hCθ : 0 < Cθ)
    (ht : 0 < t)
    (hθ : 0 < θ) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hlow : ∀ r : ℂ, ‖r‖ ≤ 1 → ENNReal.ofReal (c * (1 - Complex.normSq r) ^ (1 / 4 : ℝ)) ≤
      ∫⁻ q, ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure)
    (hup : ∀ r : ℂ, ‖r‖ ≤ 1 → ∫⁻ q, ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤
      ENNReal.ofReal (CI * (1 - Complex.normSq r) ^ (1 / 4 : ℝ)))
    (hstrip : ∀ r : ℂ, ‖r‖ ≤ 1 → ∫⁻ q in {q : ℝ × ℝ | q.1 < t},
      ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤
        ENNReal.ofReal (Cs * t ^ (1 / 4 : ℝ)))
    (hsmall : ∀ r : ℂ, ‖r‖ ≤ 1 → ∫⁻ q in {q : ℝ × ℝ | transFun (diskPoint q) r ≤ θ},
      ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤
        ENNReal.ofReal (Cθ * θ ^ (1 / 8 : ℝ) * (1 - Complex.normSq r) ^ (1 / 4 : ℝ)))
    (hF : ∀ᵐ w ∂μ', ‖r w‖ ≤ 1 ∧
      F w ≤ ENNReal.ofReal ((1 - Complex.normSq (r w)) ^ (1 / 4 : ℝ)))
    (hG : ∀ᵐ w ∂μ, ‖r w‖ ≤ 1 ∧
      ENNReal.ofReal ((1 - Complex.normSq (r w)) ^ (1 / 4 : ℝ)) ≤ G w)
    (hz : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 - t →
      ∫⁻ w, ENNReal.ofReal (transFun z (r w)) ∂μ' ≤
        ∫⁻ w, ENNReal.ofReal (transFun z (r w) * if transFun z (r w) ≤ θ then 1 else 0) ∂μ +
          ENNReal.ofReal a * ∫⁻ w, ENNReal.ofReal (transFun z (r w)) ∂μ + ENNReal.ofReal e) :
    ENNReal.ofReal c * ∫⁻ w, F w ∂μ' ≤
      ENNReal.ofReal (Cθ * θ ^ (1 / 8 : ℝ) + a * CI) * ∫⁻ w, G w ∂μ +
        ENNReal.ofReal (Cs * t ^ (1 / 4 : ℝ) + e * (4 / 3 * t ^ (-(3 : ℝ) / 4))) := by
  have := annulus_disk_sfinite
  set ν := diskMeasure with hν
  have htm : Measurable fun p : (ℝ × ℝ) × α => transFun (diskPoint p.1) (r p.2) :=
    annulus_transFun_meas.comp ((annulus_diskPoint_meas.comp measurable_fst).prodMk
      (hr.comp measurable_snd))
  set f : (ℝ × ℝ) × α → ℝ≥0∞ := fun p => ENNReal.ofReal (transFun (diskPoint p.1) (r p.2))
    with hfdef
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp htm
  set f1 : (ℝ × ℝ) × α → ℝ≥0∞ := fun p => ENNReal.ofReal (transFun (diskPoint p.1) (r p.2) *
    if transFun (diskPoint p.1) (r p.2) ≤ θ then 1 else 0) with hf1def
  have hf1m : Measurable f1 := ENNReal.measurable_ofReal.comp (htm.mul
    (Measurable.ite (measurableSet_le htm measurable_const) measurable_const measurable_const))
  set s : Set (ℝ × ℝ) := {q | q.1 < t} with hsdef
  have hs : MeasurableSet s := measurableSet_lt measurable_fst measurable_const
  have hqm : ∀ w, Measurable fun q : ℝ × ℝ => transFun (diskPoint q) (r w) := fun w =>
    annulus_transFun_meas.comp (annulus_diskPoint_meas.prodMk measurable_const)
  -- the end: `c b_f^{1/4} ≤ ∫ h_z(r^f) dν`
  have step1 : ENNReal.ofReal c * ∫⁻ w, F w ∂μ' ≤ ∫⁻ w, ∫⁻ q, f (q, w) ∂ν ∂μ' := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hF.mono fun w hw => ?_)
    calc ENNReal.ofReal c * F w ≤
          ENNReal.ofReal c * ENNReal.ofReal ((1 - Complex.normSq (r w)) ^ (1 / 4 : ℝ)) := by
          gcongr
          exact hw.2
      _ = ENNReal.ofReal (c * (1 - Complex.normSq (r w)) ^ (1 / 4 : ℝ)) :=
          (ENNReal.ofReal_mul hc.le).symm
      _ ≤ _ := hlow _ hw.1
  have hA : Measurable fun w => ∫⁻ q in s, f (q, w) ∂ν := hfm.lintegral_prod_left'
  have step2 : ∫⁻ w, ∫⁻ q, f (q, w) ∂ν ∂μ' =
      ∫⁻ w, ∫⁻ q in s, f (q, w) ∂ν ∂μ' + ∫⁻ w, ∫⁻ q in sᶜ, f (q, w) ∂ν ∂μ' := by
    rw [← lintegral_add_left hA]
    exact lintegral_congr fun w => (lintegral_add_compl _ hs).symm
  -- the strip `x < t`
  have step3 : ∫⁻ w, ∫⁻ q in s, f (q, w) ∂ν ∂μ' ≤ ENNReal.ofReal (Cs * t ^ (1 / 4 : ℝ)) := by
    calc _ ≤ ∫⁻ _w, ENNReal.ofReal (Cs * t ^ (1 / 4 : ℝ)) ∂μ' :=
          lintegral_mono_ae (hF.mono fun w hw => hstrip _ hw.1)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  -- `x ≥ t`: the bound at each `z`
  have hswap : ∫⁻ w, ∫⁻ q in sᶜ, f (q, w) ∂ν ∂μ' = ∫⁻ q in sᶜ, ∫⁻ w, f (q, w) ∂μ' ∂ν :=
    lintegral_lintegral_swap (hfm.comp measurable_swap).aemeasurable
  have hbox : ∀ᵐ q ∂ν.restrict sᶜ, t ≤ q.1 ∧ q.1 ≤ 1 / 2 := by
    filter_upwards [ae_restrict_of_ae annulus_disk_ae, ae_restrict_mem hs.compl] with q hq hqs
    exact ⟨not_lt.1 hqs, hq.2⟩
  have hX : Measurable fun q => ∫⁻ w, f1 (q, w) ∂μ := hf1m.lintegral_prod_right'
  have hY : Measurable fun q => ∫⁻ w, f (q, w) ∂μ := hfm.lintegral_prod_right'
  have step4 : ∫⁻ q in sᶜ, ∫⁻ w, f (q, w) ∂μ' ∂ν ≤
      ∫⁻ q in sᶜ, ∫⁻ w, f1 (q, w) ∂μ ∂ν +
        ENNReal.ofReal a * ∫⁻ q in sᶜ, ∫⁻ w, f (q, w) ∂μ ∂ν + ENNReal.ofReal e * ν sᶜ := by
    calc _ ≤ ∫⁻ q in sᶜ, (∫⁻ w, f1 (q, w) ∂μ + ENNReal.ofReal a * ∫⁻ w, f (q, w) ∂μ +
          ENNReal.ofReal e) ∂ν := by
          refine lintegral_mono_ae (hbox.mono fun q hq => ?_)
          have hn := annulus_diskPoint_norm q (by linarith [hq.2])
          exact hz (diskPoint q) (by rw [hn]; linarith [hq.2]) (by rw [hn]; linarith [hq.1])
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_add_left hX,
            lintegral_const_mul _ hY, setLIntegral_const]
  -- the small values, (46.14) second line
  have step5 : ∫⁻ q in sᶜ, ∫⁻ w, f1 (q, w) ∂μ ∂ν ≤
      ENNReal.ofReal (Cθ * θ ^ (1 / 8 : ℝ)) * ∫⁻ w, G w ∂μ := by
    calc _ ≤ ∫⁻ q, ∫⁻ w, f1 (q, w) ∂μ ∂ν := setLIntegral_le_lintegral _ _
      _ = ∫⁻ w, ∫⁻ q, f1 (q, w) ∂ν ∂μ := lintegral_lintegral_swap hf1m.aemeasurable
      _ ≤ ∫⁻ w, ENNReal.ofReal (Cθ * θ ^ (1 / 8 : ℝ)) * G w ∂μ := by
          refine lintegral_mono_ae (hG.mono fun w hw => ?_)
          have hset : MeasurableSet {q : ℝ × ℝ | transFun (diskPoint q) (r w) ≤ θ} :=
            measurableSet_le (hqm w) measurable_const
          calc ∫⁻ q, f1 (q, w) ∂ν = ∫⁻ q in {q : ℝ × ℝ | transFun (diskPoint q) (r w) ≤ θ},
                ENNReal.ofReal (transFun (diskPoint q) (r w)) ∂ν := by
                rw [← lintegral_indicator hset]
                refine lintegral_congr fun q => ?_
                by_cases hq : transFun (diskPoint q) (r w) ≤ θ <;> simp [f1, Set.indicator, hq]
            _ ≤ ENNReal.ofReal (Cθ * θ ^ (1 / 8 : ℝ) *
                (1 - Complex.normSq (r w)) ^ (1 / 4 : ℝ)) := hsmall _ hw.1
            _ = ENNReal.ofReal (Cθ * θ ^ (1 / 8 : ℝ)) *
                ENNReal.ofReal ((1 - Complex.normSq (r w)) ^ (1 / 4 : ℝ)) :=
                ENNReal.ofReal_mul (by positivity)
            _ ≤ _ := by
                gcongr
                exact hw.2
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- the whole disk, (46.14) first line
  have step6 : ∫⁻ q in sᶜ, ∫⁻ w, f (q, w) ∂μ ∂ν ≤ ENNReal.ofReal CI * ∫⁻ w, G w ∂μ := by
    calc _ ≤ ∫⁻ q, ∫⁻ w, f (q, w) ∂μ ∂ν := setLIntegral_le_lintegral _ _
      _ = ∫⁻ w, ∫⁻ q, f (q, w) ∂ν ∂μ := lintegral_lintegral_swap hfm.aemeasurable
      _ ≤ ∫⁻ w, ENNReal.ofReal CI * G w ∂μ := by
          refine lintegral_mono_ae (hG.mono fun w hw => ?_)
          calc ∫⁻ q, f (q, w) ∂ν ≤ ENNReal.ofReal (CI *
                (1 - Complex.normSq (r w)) ^ (1 / 4 : ℝ)) := hup _ hw.1
            _ = ENNReal.ofReal CI *
                ENNReal.ofReal ((1 - Complex.normSq (r w)) ^ (1 / 4 : ℝ)) :=
                ENNReal.ofReal_mul hCI.le
            _ ≤ _ := by
                gcongr
                exact hw.2
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- the mass of `x ≥ t`
  have step7 : ν sᶜ ≤ ENNReal.ofReal (4 / 3 * t ^ (-(3 : ℝ) / 4)) := by
    have e : sᶜ = {q : ℝ × ℝ | t ≤ q.1} := by
      ext q
      simp [hsdef, not_lt]
    rw [e]
    exact diskMeasure_strip_le ht
  calc ENNReal.ofReal c * ∫⁻ w, F w ∂μ'
      ≤ ENNReal.ofReal (Cs * t ^ (1 / 4 : ℝ)) +
          (ENNReal.ofReal (Cθ * θ ^ (1 / 8 : ℝ)) * ∫⁻ w, G w ∂μ +
            ENNReal.ofReal a * (ENNReal.ofReal CI * ∫⁻ w, G w ∂μ) +
            ENNReal.ofReal e * ENNReal.ofReal (4 / 3 * t ^ (-(3 : ℝ) / 4))) := by
        refine step1.trans ?_
        rw [step2, hswap]
        refine add_le_add step3 (step4.trans ?_)
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha,
          ENNReal.ofReal_mul he]
        ring

end Disk

/-! ### The selection event -/

section Select

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The tile mixture is measurable in the pair of samples. -/
private theorem annulus_tileMix_meas (keep : Site N → Prop) :
    Measurable fun p : Sample N × Sample N => tileMix keep p.1 p.2 := by
  classical
  refine Measurable.prodMk (Measurable.of_eval fun y => ?_) (Measurable.of_eval fun y => ?_)
  · by_cases h : keep y
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_fst.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_fst.comp measurable_snd)
  · by_cases h : keep y
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_snd.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply y).comp (measurable_snd.comp measurable_snd)

/-- The selection event `𝓗_z` of §46.1.4 is measurable. -/
private theorem annulus_select_meas (Lc P : ℕ) (c₀ i j : Site N) (h E γ : ℝ) (z : ℂ)
    (θ : ℝ) : MeasurableSet (selectEvent Lc P c₀ i j h E γ z θ) := by
  have ho : Measurable (outerCopy Lc P c₀ i h) := by
    unfold outerCopy
    exact (annulus_tileMix_meas _).comp
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  have hm : Measurable fun w : Sample N => transFun z (probedScat N E γ i j w j j) :=
    annulus_transFun_meas.comp (measurable_const.prodMk (annulus_meas_scat E γ i j j j))
  exact measurableSet_lt measurable_const (hm.comp ho)

end Select

/-! ### Lemma 28 -/

/-- (46.1), Lemma 28: for each `δ_* > 0` there is `ε₀ > 0` such that,
under (41.1) at `ε₀`, uniformly in `C_T`, `C_N`, `Y` and the splitting,
`𝒯(P') ≤ δ_* 𝒯(P' ∪ Z) + C N^{-B-1}` for `N^{1/3} ≤ h ≤ N/10⁴`, `d(i, j) ≥ 10h`,
`P' ⊂ O ∩ B_∞(i, h)`. -/
theorem annulus_contract {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ δs : ℝ, 0 < δs → ∃ ε₀ C₇ : ℝ, 0 < ε₀ ∧ 0 < C₇ ∧
      ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ →
      ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j →
      TerminalSmall χ M D₁ D₂ Db cc N c₀ τ T n ε₀ →
      ∀ h : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) ≤ h → h ≤ N / 10 ^ 4 → 10 * h ≤ torusDist i j →
      ∀ P' ⊆ candSet N (candPeriod M) c₀ ∩ maxBall i h,
        transMask χ M D₁ D₂ Db cc N c₀ τ T n i j P' ≤
          ENNReal.ofReal δs *
              transMask χ M D₁ D₂ Db cc N c₀ τ T n i j (P' ∪ annulus (candPeriod M) c₀ i h) +
            ENNReal.ofReal (C₇ * (N : ℝ) ^ (-(101 : ℝ))) := by
  classical
  have hχ : IsShiftCutoff χ := hK.1
  obtain ⟨C₆, hC₆, D₂₀, hpt⟩ := pass_transmission hK
  obtain ⟨c, CI, hc, hCI, hdisk⟩ := disk_integral_bounds
  obtain ⟨Cs, hCs, hstrip⟩ := disk_strip_bound
  obtain ⟨Cθ, hCθ, hsmall⟩ := disk_small_bound
  refine ⟨D₂₀, fun D₂ hD₂ δs hδs => ?_⟩
  -- the choice of `θ`, `c_s`, `η` from `δ_*`
  set θ : ℝ := min (1 / 2) ((c * δs / (3 * Cθ)) ^ 8) with hθdef
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set η : ℝ := c * δs / (3 * CI) with hηdef
  set cs : ℝ := c * δs * θ / (24 * CI) with hcsdef
  have hη : 0 < η := by positivity
  have hcs : 0 < cs := by positivity
  obtain ⟨ε₁, hε₁, hpt'⟩ := hpt D₂ hD₂ θ cs hθ0 hθ1 hcs
  refine ⟨ε₁, (Cs + 3 * C₆) / c, hε₁, by positivity, fun CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hpt' ε₁ hε₁ le_rfl η hη CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  refine ⟨max (max M₁ M₂) 1, fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ i j hfree hsm h hh1 hh2
    hij P' hP' => ?_⟩
  have hMa : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMb : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hM0 : 0 < M := by linarith
  obtain ⟨-, -, -, -, -, -, -, hK9, -⟩ := hM₂ M hMb Y hY1 hY2
  obtain ⟨hτ0, hτ1, hT, hn⟩ := annulus_setting hM1 hCT hK9 hS
  obtain ⟨Q, hQp, hQ1, hQ2, hQz⟩ :=
    hM₁ M hMa Y hY1 hY2 cc τ T n N hS c₀ i j hfree hsm h hh1 hh2 hij P' hP'
  set Z := annulus (candPeriod M) c₀ i h with hZ
  set μ := maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ Z) with hμ
  set μ' := maskLaw χ M D₁ D₂ Db cc N c₀ τ T n P' with hμ'
  set γ : ℝ := (N : ℝ) ^ (-(2 : ℝ)) with hγdef
  -- the laws
  have hSF : SFinite μ := annulus_mask_sfinite hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT _
  have hμ1 : IsProbabilityMeasure μ := by
    have h1 : (μ.prod (μ.prod μ)) Set.univ = 1 := by
      rw [← hQ1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    rw [← Set.univ_prod_univ (α := Sample N) (β := Sample N × Sample N), Measure.prod_prod,
      ← Set.univ_prod_univ (α := Sample N) (β := Sample N), Measure.prod_prod] at h1
    refine ⟨?_⟩
    have ha0 : μ Set.univ ≠ 0 := by
      intro h0
      rw [h0] at h1
      simp at h1
    have hat : μ Set.univ ≠ ⊤ := by
      intro ht
      rw [ht] at h1
      simp at h1
    have h2 : (μ Set.univ).toReal * ((μ Set.univ).toReal * (μ Set.univ).toReal) = 1 := by
      have := congrArg ENNReal.toReal h1
      simpa [ENNReal.toReal_mul] using this
    have h3 : 0 ≤ (μ Set.univ).toReal := ENNReal.toReal_nonneg
    have h4 : (μ Set.univ).toReal = 1 := by
      have h5 : ((μ Set.univ).toReal - 1) * ((μ Set.univ).toReal ^ 2 + (μ Set.univ).toReal + 1)
          = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h5 with h6 | h6
      · linarith
      · nlinarith
    rw [← ENNReal.ofReal_toReal hat, h4, ENNReal.ofReal_one]
  have hμ'1 : IsProbabilityMeasure μ' := by
    rw [← hQ2]
    infer_instance
  -- the geometry
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hh0 : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hh1
  have hij' : i ≠ j := by
    rintro rfl
    rw [show torusDist i i = 0 by simp [torusDist, cyclicDist]] at hij
    push_cast at hij
    linarith
  have hjP : j ∉ P' := fun hj => by
    have := (Finset.mem_inter.1 (hP' hj)).2
    simp only [maxBall, Finset.mem_filter] at this
    linarith [this.2]
  have hjZ : j ∉ Z := fun hj => by
    simp only [hZ, annulus, Finset.mem_filter] at hj
    linarith [hj.2.2]
  have hjPZ : j ∉ P' ∪ Z := by
    rw [Finset.mem_union, not_or]
    exact ⟨hjP, hjZ⟩
  have hjX : j ∉ insert i P' := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hij'.symm, hjP⟩
  have hN2 : (2 : ℝ) ≤ N := by
    by_contra hlt
    push Not at hlt
    have hNe : N = 1 := by
      have h2 : N < 2 := by exact_mod_cast hlt
      have h0 : N ≠ 0 := NeZero.ne N
      omega
    rw [hNe, Nat.cast_one, Real.one_rpow] at hh1
    rw [hNe, Nat.cast_one] at hh2
    linarith
  have hγ : 0 ≤ γ := Real.rpow_nonneg hN0.le _
  -- the strip width `t = N^{-4B-4}`
  set t : ℝ := (N : ℝ) ^ (-(404 : ℝ)) with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos hN0 _
  have ht12 : t ≤ 1 / 2 := by
    calc t ≤ (N : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) hN2
  -- the end: `Σ_{x ∈ X} |S_xj|² ≤ 1 - |r^f|²`
  have hF : ∀ᵐ w ∂μ', ‖probedScat N cc.E γ i j w j j‖ ≤ 1 ∧
      ENNReal.ofReal ((∑ x ∈ insert i P', ‖probedScat N cc.E γ i j w x j‖ ^ 2) ^ (1 / 4 : ℝ)) ≤
        ENNReal.ofReal ((1 - Complex.normSq (probedScat N cc.E γ i j w j j)) ^ (1 / 4 : ℝ)) := by
    filter_upwards [annulus_mask_good hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT P'] with w hw
    have hw0 : ∀ x, 0 ≤ w.2 x := fun x => (hw x).1
    refine ⟨entry_norm_bound_of_unitary (annulus_probed_unitary hw0 cc.E hγ i j) j j, ?_⟩
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
      (annulus_end_le hw0 cc.E hγ i j hjX) (by norm_num))
  -- the start: `1 - |w|² = Σ_{x ∈ X ∪ Z} |S_xj|²`
  have hG : ∀ᵐ w ∂μ, ‖probedScat N cc.E γ i j w j j‖ ≤ 1 ∧
      ENNReal.ofReal ((1 - Complex.normSq (probedScat N cc.E γ i j w j j)) ^ (1 / 4 : ℝ)) ≤
        ENNReal.ofReal ((∑ x ∈ insert i (P' ∪ Z),
          ‖probedScat N cc.E γ i j w x j‖ ^ 2) ^ (1 / 4 : ℝ)) := by
    filter_upwards [annulus_mask_good hχ hM0 D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT (P' ∪ Z)] with w hw
    have hw0 : ∀ x, 0 ≤ w.2 x := fun x => (hw x).1
    refine ⟨entry_norm_bound_of_unitary (annulus_probed_unitary hw0 cc.E hγ i j) j j, ?_⟩
    rw [annulus_start_eq hw0 (fun x hx => (hw x).2 hx) cc.E hγ hij' hjPZ]
  -- each `z` with `1/2 ≤ |z| ≤ 1 - t`: (46.12) + (46.13)
  have hz : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 - t →
      ∫⁻ w, ENNReal.ofReal (transFun z (probedScat N cc.E γ i j w j j)) ∂μ' ≤
        ∫⁻ w, ENNReal.ofReal (transFun z (probedScat N cc.E γ i j w j j) *
            if transFun z (probedScat N cc.E γ i j w j j) ≤ θ then 1 else 0) ∂μ +
          ENNReal.ofReal (η + 8 * cs / θ) *
            ∫⁻ w, ENNReal.ofReal (transFun z (probedScat N cc.E γ i j w j j)) ∂μ +
          ENNReal.ofReal (C₆ * (N : ℝ) ^ (-(9000 : ℝ)) + C₆ * (N : ℝ) ^ (-(8000 : ℝ))) := by
    intro z hz1 hz2
    obtain ⟨h1, h2⟩ := hQz z hz1 hz2
    exact annulus_point hQ2 (annulus_meas_scat cc.E γ i j j j)
      (annulus_select_meas _ _ c₀ i j h cc.E γ z θ) z hθ0 hcs.le hη.le (by positivity)
      (by positivity) h1 h2
  have key := annulus_disk (μ := μ) (μ' := μ')
    (r := fun w => probedScat N cc.E γ i j w j j) (annulus_meas_scat cc.E γ i j j j)
    (F := fun w => ENNReal.ofReal
      ((∑ x ∈ insert i P', ‖probedScat N cc.E γ i j w x j‖ ^ 2) ^ (1 / 4 : ℝ)))
    (G := fun w => ENNReal.ofReal
      ((∑ x ∈ insert i (P' ∪ Z), ‖probedScat N cc.E γ i j w x j‖ ^ 2) ^ (1 / 4 : ℝ)))
    hc hCI hCs hCθ ht0 hθ0 (a := η + 8 * cs / θ) (by positivity)
    (e := C₆ * (N : ℝ) ^ (-(9000 : ℝ)) + C₆ * (N : ℝ) ^ (-(8000 : ℝ))) (by positivity)
    (fun r hr => (hdisk r hr).1) (fun r hr => (hdisk r hr).2)
    (fun r hr => hstrip t ht0 ht12 r hr) (fun r hr => hsmall θ hθ0 r hr) hF hG hz
  have e1 : transMask χ M D₁ D₂ Db cc N c₀ τ T n i j P' = ∫⁻ w, ENNReal.ofReal
      ((∑ x ∈ insert i P', ‖probedScat N cc.E γ i j w x j‖ ^ 2) ^ (1 / 4 : ℝ)) ∂μ' := rfl
  have e2 : transMask χ M D₁ D₂ Db cc N c₀ τ T n i j (P' ∪ Z) = ∫⁻ w, ENNReal.ofReal
      ((∑ x ∈ insert i (P' ∪ Z), ‖probedScat N cc.E γ i j w x j‖ ^ 2) ^ (1 / 4 : ℝ)) ∂μ := rfl
  rw [e1, e2]
  set A := ∫⁻ w, ENNReal.ofReal
      ((∑ x ∈ insert i P', ‖probedScat N cc.E γ i j w x j‖ ^ 2) ^ (1 / 4 : ℝ)) ∂μ'
  set B := ∫⁻ w, ENNReal.ofReal
      ((∑ x ∈ insert i (P' ∪ Z), ‖probedScat N cc.E γ i j w x j‖ ^ 2) ^ (1 / 4 : ℝ)) ∂μ
  set K := Cθ * θ ^ (1 / 8 : ℝ) + (η + 8 * cs / θ) * CI with hKdef
  set E' := Cs * t ^ (1 / 4 : ℝ) + (C₆ * (N : ℝ) ^ (-(9000 : ℝ)) +
    C₆ * (N : ℝ) ^ (-(8000 : ℝ))) * (4 / 3 * t ^ (-(3 : ℝ) / 4)) with hEdef
  -- the constants, (46.1)
  have hK0 : 0 ≤ K := by positivity
  have hE0 : 0 ≤ E' := by positivity
  have hKc : K / c ≤ δs := by
    have hθle : θ ≤ (c * δs / (3 * Cθ)) ^ 8 := min_le_right _ _
    have h8 : θ ^ (1 / 8 : ℝ) ≤ c * δs / (3 * Cθ) := by
      calc θ ^ (1 / 8 : ℝ) ≤ ((c * δs / (3 * Cθ)) ^ 8) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow hθ0.le hθle (by norm_num)
        _ = c * δs / (3 * Cθ) := by
            rw [show (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
            exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have hA1 : Cθ * θ ^ (1 / 8 : ℝ) ≤ c * δs / 3 := by
      calc Cθ * θ ^ (1 / 8 : ℝ) ≤ Cθ * (c * δs / (3 * Cθ)) := by gcongr
        _ = c * δs / 3 := by field_simp
    have hA2 : (η + 8 * cs / θ) * CI = 2 * (c * δs / 3) := by
      rw [hηdef, hcsdef]
      field_simp
      ring
    rw [div_le_iff₀ hc]
    linarith
  have hEc : E' / c ≤ (Cs + 3 * C₆) / c * (N : ℝ) ^ (-(101 : ℝ)) := by
    have ht4 : t ^ (1 / 4 : ℝ) = (N : ℝ) ^ (-(101 : ℝ)) := by
      rw [htdef, ← Real.rpow_mul hN0.le]
      norm_num
    have ht34 : t ^ (-(3 : ℝ) / 4) = (N : ℝ) ^ (303 : ℝ) := by
      rw [htdef, ← Real.rpow_mul hN0.le]
      norm_num
    have p1 : (N : ℝ) ^ (-(9000 : ℝ)) * (N : ℝ) ^ (303 : ℝ) ≤ (N : ℝ) ^ (-(101 : ℝ)) := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have p2 : (N : ℝ) ^ (-(8000 : ℝ)) * (N : ℝ) ^ (303 : ℝ) ≤ (N : ℝ) ^ (-(101 : ℝ)) := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hu : 0 ≤ (N : ℝ) ^ (-(101 : ℝ)) := Real.rpow_nonneg hN0.le _
    have hE' : E' ≤ (Cs + 3 * C₆) * (N : ℝ) ^ (-(101 : ℝ)) := by
      have e3 : E' = Cs * (N : ℝ) ^ (-(101 : ℝ)) + 4 / 3 * C₆ *
          ((N : ℝ) ^ (-(9000 : ℝ)) * (N : ℝ) ^ (303 : ℝ) +
            (N : ℝ) ^ (-(8000 : ℝ)) * (N : ℝ) ^ (303 : ℝ)) := by
        rw [hEdef, ht4, ht34]
        ring
      have h6 : 4 / 3 * C₆ * ((N : ℝ) ^ (-(9000 : ℝ)) * (N : ℝ) ^ (303 : ℝ) +
            (N : ℝ) ^ (-(8000 : ℝ)) * (N : ℝ) ^ (303 : ℝ)) ≤
          4 / 3 * C₆ * (2 * (N : ℝ) ^ (-(101 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [e3]
      nlinarith
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hE' hc.le
  calc A = ENNReal.ofReal (1 / c) * (ENNReal.ofReal c * A) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (1 / c) * (ENNReal.ofReal K * B + ENNReal.ofReal E') :=
        by gcongr
    _ = ENNReal.ofReal (K / c) * B + ENNReal.ofReal (E' / c) := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div, one_div_mul_eq_div]
    _ ≤ ENNReal.ofReal δs * B + ENNReal.ofReal ((Cs + 3 * C₆) / c * (N : ℝ) ^ (-(101 : ℝ))) := by
        gcongr

end Anderson2D.Comparison
