module

public import Anderson2D.Comparison.ProductLaw
public import Anderson2D.Comparison.CompleteTV

/-!
# The restored product law

Under the terminal smallness at the threshold of the iteration over masks, the probed entry of the
physical torus with only the two probes satisfies `E |S^γ_{ij}|^{1/2} ≤ C N^{-B-1}` for
`d(i, j) ≥ N/20`.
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
private theorem restore_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem restore_ham_transpose (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, restore_hop_transpose, Matrix.diagonal_transpose]

/-- The entries of `S_ξ = I + 2i U G_ξ U`, `U = diag √a`. -/
private theorem restore_scat_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E ξ : ℝ) (x y : Site N) :
    scatMatrix H a E ξ x y = (if x = y then 1 else 0) + 2 * Complex.I *
      (((Real.sqrt (a x) : ℝ) : ℂ) * scatResolvent H a E ξ x y * ((Real.sqrt (a y) : ℝ) : ℂ)) := by
  simp only [scatMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]

/-- `S_0` is unitary for nonnegative strengths (§37.2.1), and `S_0 = 1` when `Ĥ - E - iD` is
singular. -/
private theorem restore_scat_unitary (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ) :
    scatMatrix (torusHam N v) a E 0 ∈ unitaryGroup (Site N) ℂ := by
  by_cases hdet : IsUnit (scatArg (torusHam N v) a E 0).det
  · exact scatMatrix_mem_unitaryGroup (restore_ham_transpose v) ha E hdet
  · have h0 : scatResolvent (torusHam N v) a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hdet
    have h1 : scatMatrix (torusHam N v) a E 0 = 1 := by
      simp only [scatMatrix, h0, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
    rw [h1]
    exact one_mem _

omit [NeZero N] in
/-- The probes are nonnegative. -/
private theorem restore_probe_nonneg (i j : Site N) {γ : ℝ} (hγ : 0 ≤ γ) (x : Site N) :
    0 ≤ probeVec i j γ x := by
  simp only [probeVec]
  split_ifs
  · exact hγ
  · exact le_rfl

/-- The columns of a unitary matrix are unit vectors: `Σ_x |U_xj|² = 1`. -/
private theorem restore_col_sum {U : Matrix (Site N) (Site N) ℂ}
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

/-- An entry of a unitary matrix has norm at most `1`. -/
private theorem restore_entry_le {U : Matrix (Site N) (Site N) ℂ}
    (hU : U ∈ unitaryGroup (Site N) ℂ) (i j : Site N) : ‖U i j‖ ≤ 1 := by
  have h1 : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← restore_col_sum hU j]
    exact Finset.single_le_sum (f := fun x => ‖U x j‖ ^ 2) (fun x _ => by positivity)
      (Finset.mem_univ i)
  by_contra h
  push Not at h
  nlinarith [norm_nonneg (U i j)]

/-- For nonnegative probes the scattering entry of every potential has norm at most `1`. -/
private theorem restore_entry_norm_le (v : Site N → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (E : ℝ)
    (i j : Site N) : ‖scatMatrix (torusHam N v) (probeVec i j γ) E 0 i j‖ ≤ 1 :=
  restore_entry_le (restore_scat_unitary v _ (restore_probe_nonneg i j hγ) E) i j

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem restore_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem restore_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (restore_meas_det hA).inv.mul (restore_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem restore_meas_arg (γ : Site N → ℝ) (E ξ : ℝ) (i j : Site N) :
    Measurable fun w : Sample N => scatArg (torusHam N w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of the probed scattering matrix are measurable in the sample. -/
private theorem restore_meas_scat (E γ : ℝ) (i j x y : Site N) :
    Measurable fun w : Sample N => probedScat N E γ i j w x y := by
  unfold probedScat
  simp only [restore_scat_apply]
  have hst : ∀ z, Measurable fun w : Sample N => (w.2 + probeVec i j γ) z := fun z => by
    simp only [Pi.add_apply]
    have h : Measurable fun w : Sample N => w.2 z := (measurable_pi_apply z).comp measurable_snd
    exact h.add_const _
  have hs : ∀ z, Measurable fun w : Sample N =>
      ((Real.sqrt ((w.2 + probeVec i j γ) z) : ℝ) : ℂ) := fun z =>
    Complex.measurable_ofReal.comp (hst z).sqrt
  have hres : Measurable fun w : Sample N =>
      scatResolvent (torusHam N w.1) (w.2 + probeVec i j γ) E 0 x y :=
    restore_meas_inv (restore_meas_arg _ E 0) x y
  exact measurable_const.add (measurable_const.mul (((hs x).mul hres).mul (hs y)))

end Scat

/-- Restoring the product law (§46.2): under (41.1) at the `ε₀` of
(46.16), the scattering entry with only the two probes on the physical torus satisfies
`E |S^γ_{ij}|^{1/2} ≤ C N^{-B-1}` for `d(i, j) ≥ N/20`. -/
theorem restore_product {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ ε₀ C₄ : ℝ, 0 < ε₀ ∧ 0 < C₄ ∧
      ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ →
      ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ : Site N,
      TerminalSmall χ M D₁ D₂ Db cc N c₀ τ T n ε₀ →
      ∀ i j : Site N, (N : ℝ) / 20 ≤ torusDist i j →
        ∫⁻ ω, ENNReal.ofReal (‖scatMatrix (torusHam N fun x => ω x / Real.sqrt M)
            (probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) cc.E 0 i j‖ ^ (1 / 2 : ℝ)) ∂noiseLaw N ≤
          ENNReal.ofReal (C₄ * (N : ℝ) ^ (-(101 : ℝ))) := by
  classical
  have hχ : IsShiftCutoff χ := hK.1
  obtain ⟨-, hκ, hC₀, hC, hc, hD₁, hDb, -, -, -⟩ := id hK
  obtain ⟨D₂a, hmi⟩ := mask_iteration hK
  refine ⟨max D₂a (2 * C₀ + 5), fun D₂ hD₂ => ?_⟩
  have hD₂a : D₂a ≤ D₂ := le_trans (le_max_left _ _) hD₂
  have hD₂b : 2 * C₀ + 5 ≤ D₂ := le_trans (le_max_right _ _) hD₂
  obtain ⟨ε₀, C₃, hε₀, hC₃, hmi'⟩ := hmi D₂ hD₂a
  obtain ⟨M₁, hM₁⟩ := condComplete_product hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂b hDb
  obtain ⟨M₂, hM₂⟩ := complete_tv hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂b hDb
  refine ⟨ε₀, C₃ + 1, hε₀, by positivity, fun CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₃, hM₃⟩ := hmi' CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₄, hM₄⟩ := eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  obtain ⟨M₅, hM₅⟩ := eventually_atTop.1 (complete_tv_small hcκ hCκ hCT hCN)
  refine ⟨max (max (max M₁ M₂) (max M₃ M₄)) (max M₅ 2),
    fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ hsm i j hij => ?_⟩
  obtain ⟨⟨⟨hMa, hMb⟩, hMc, hMd⟩, hMe, hMf⟩ := by simpa only [max_le_iff] using hM
  have hM0 : 0 < M := by linarith
  obtain ⟨hadm, -, hsplit, hN, -, -⟩ := id hS
  have hP : candPeriod M ∣ N := by
    rw [hN]
    exact dvd_mul_right _ _
  obtain ⟨hscale, -⟩ := hM₄ M hMd Y hY1 hY2
  have hLc : 2 * (20 * cellSide M + 3) < candPeriod M := by exact_mod_cast hscale
  obtain ⟨c₁, hfree⟩ := probeFree_exists N (cellSide M) (candPeriod M) hP hLc i j
  have hsm₁ : TerminalSmall χ M D₁ D₂ Db cc N c₁ τ T n ε₀ := by
    unfold TerminalSmall at hsm ⊢
    rwa [← terminalMean_translate χ M D₁ D₂ Db cc N hM0 hP c₀ c₁ τ T n]
  have hmask := hM₃ M hMc Y hY1 hY2 cc τ T n N hS c₁ i j hfree hsm₁ hij
  have hphys := hM₁ M hMa cc hadm N hP c₁
  have htail := hM₅ M hMe Y hY1 hY2
  rw [← hN] at htail
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hγ0 : 0 ≤ (N : ℝ) ^ (-(2 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
  have hlin : (0 : ℝ) ≤ (N : ℝ) ^ (-(101 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
  have hgm : Measurable fun w : Sample N => ENNReal.ofReal (min 1
      (‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w i j‖ ^ (1 / 2 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min
      ((restore_meas_scat cc.E _ i j i j).norm.pow_const _))
  have hφ : Measurable fun ω : Site N → ℝ =>
      ((fun x => ω x / Real.sqrt M), (0 : Site N → ℝ)) :=
    (Measurable.of_eval fun x => (measurable_pi_apply x).div_const _).prodMk measurable_const
  have hF : ∀ ω : Site N → ℝ, ENNReal.ofReal (‖scatMatrix
      (torusHam N fun x => ω x / Real.sqrt M) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) cc.E 0 i j‖ ^
        (1 / 2 : ℝ)) = ENNReal.ofReal (min 1 (‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j
          ((fun x => ω x / Real.sqrt M), (0 : Site N → ℝ)) i j‖ ^ (1 / 2 : ℝ))) := by
    intro ω
    have hle : ‖scatMatrix (torusHam N fun x => ω x / Real.sqrt M)
        (probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) cc.E 0 i j‖ ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) (restore_entry_norm_le _ hγ0 _ _ _) (by norm_num)
    simp only [probedScat, zero_add]
    rw [min_eq_right hle]
  calc ∫⁻ ω, ENNReal.ofReal (‖scatMatrix (torusHam N fun x => ω x / Real.sqrt M)
            (probeVec i j ((N : ℝ) ^ (-(2 : ℝ)))) cc.E 0 i j‖ ^ (1 / 2 : ℝ)) ∂noiseLaw N
      = ∫⁻ w, ENNReal.ofReal (min 1 (‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w i j‖ ^
          (1 / 2 : ℝ))) ∂physLaw N M := by
        rw [physLaw, lintegral_map hgm hφ]
        exact lintegral_congr hF
    _ = ∫⁻ w, ENNReal.ofReal (min 1 (‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w i j‖ ^
          (1 / 2 : ℝ))) ∂stdExposed χ M D₁ D₂ Db cc N c₁ (fun _ =>
          (totalShiftLaw χ (shiftCut M) (totalCut M) cc.b).map fun d => ((0 : ℝ), d)) := by
        rw [hphys]
    _ ≤ ∫⁻ w, ENNReal.ofReal (min 1 (‖probedScat N cc.E ((N : ℝ) ^ (-(2 : ℝ))) i j w i j‖ ^
          (1 / 2 : ℝ))) ∂maskLaw χ M D₁ D₂ Db cc N c₁ τ T n ∅ +
        ENNReal.ofReal ((N : ℝ) ^ 2 * (3 * Real.exp
          (-(totalCut M / (2 * shiftCut M) * Real.log (shiftCut M / markProb M))))) :=
        (hM₂ M hMb cc hadm τ n hsplit N c₁ T _ hgm fun w =>
          ENNReal.ofReal_le_one.2 (min_le_left _ _)).1
    _ ≤ ENNReal.ofReal (C₃ * (N : ℝ) ^ (-(101 : ℝ))) +
        ENNReal.ofReal ((N : ℝ) ^ (-(101 : ℝ))) :=
        add_le_add (le_trans (lintegral_mono fun w =>
          ENNReal.ofReal_le_ofReal (min_le_right _ _)) hmask) (ENNReal.ofReal_le_ofReal htail)
    _ = ENNReal.ofReal ((C₃ + 1) * (N : ℝ) ^ (-(101 : ℝ))) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC₃.le hlin) hlin]
        congr 1
        ring

end Anderson2D.Comparison
