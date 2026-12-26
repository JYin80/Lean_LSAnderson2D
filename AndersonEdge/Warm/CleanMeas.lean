module

public import AndersonEdge.Warm.CleanNode
public import AndersonEdge.Warm.FreeFourth

/-!
# Measurability of the stop, the coefficients and the clean event (§17.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The edge data as measurable families -/

private theorem cleanMeas_pencil {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L] (E β : ℝ)
    {Z : Ω → Site L → ℝ} {ν : Ω → Site L → ℂ} (hZ : Measurable Z) (hν : Measurable ν) :
    Measurable fun ω => fieldPencil (respHam (Z ω)) E β (ν ω) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    diagonal_apply, smul_eq_mul]
  refine ((measurable_const.add ?_).sub measurable_const).sub (measurable_const.mul ?_)
  · by_cases h : a = b
    · simp only [h, ite_true]
      exact Complex.measurable_ofReal.comp ((measurable_pi_apply b).comp hZ)
    · simp only [h, ite_false]
      exact measurable_const
  · by_cases h : a = b
    · simp only [h, ite_true]
      exact (measurable_pi_apply b).comp hν
    · simp only [h, ite_false]
      exact measurable_const

private theorem cleanMeas_root {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L] (E γ ρ s : ℝ)
    {Z : Ω → Site L → ℝ} {ν : Ω → Site L → ℂ} (hZ : Measurable Z) (hν : Measurable ν) :
    Measurable fun ω => (contStep E γ ρ (Z ω, s) (ν ω)).getD 0 := by
  have h : Measurable fun ω => (((Z ω, s), ν ω) : ((Site L → ℝ) × ℝ) × (Site L → ℂ)) :=
    (hZ.prodMk measurable_const).prodMk hν
  have h' := (contStep_measurable (l := L) E γ ρ).2.comp h
  simp only [Function.comp_def] at h'
  exact h'

private theorem cleanMeas_dat {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L]
    (E u γ Y s : ℝ) {Z : Ω → Site L → ℝ} {ν : Ω → Site L → ℂ} (hZ : Measurable Z)
    (hν : Measurable ν) :
    TsEvent_DatOK (fun ω => clData E u γ Y (Z ω, s) (ν ω)) (u / Y) (Y ^ 2 * remVar γ s) := by
  have hP := cleanMeas_pencil E (remVar γ s) hZ hν
  refine ⟨fun ω => by simp only [clData], fun ω => by simp only [clData], ?_, ?_⟩
  · refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [clData, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.mul (tsEvent_inv_meas hP).eval_matrix
  · simp only [clData]
    exact measurable_pi_iff.mpr fun x => ((measurable_pi_apply x).comp hν).div_const _

/-- The node conditions at a fixed time are a measurable condition of the potential and root. -/
private theorem cleanMeas_margin {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L]
    (E u γ cg s : ℝ) (m : ℂ) {Z : Ω → Site L → ℝ} {ν : Ω → Site L → ℂ} (hZ : Measurable Z)
    (hν : Measurable ν) :
    MeasurableSet {ω | comparisonNode_margin E u γ cg m (Z ω, s) (ν ω)} := by
  have : SecondCountableTopology (Matrix (Site L) (Site L) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site L → Site L → ℂ))
  have : SecondCountableTopology (Matrix (Site L) (Site L) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Site L → Site L → ℝ))
  have h := cleanMeas_dat E u γ m.im s hZ hν
  have hP := cleanMeas_pencil E (remVar γ s) hZ hν
  simp only [comparisonNode_margin, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ ?_)))
  · simp only [IsPositiveRoot, isUnit_iff_ne_zero, Set.ofPred_and, Set.ofPred_forall]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter (MeasurableSet.iInter fun x => ?_)
      (MeasurableSet.iInter fun x => ?_))
    · exact (measurableSet_singleton (0 : ℂ)).compl.preimage
        (continuous_id.matrix_det.measurable.comp hP)
    · exact measurableSet_eq_fun ((measurable_pi_apply x).comp hν)
        (tsEvent_inv_meas hP).eval_matrix
    · exact measurableSet_lt measurable_const
        (Complex.measurable_im.comp ((measurable_pi_apply x).comp hν))
  · exact measurableSet_le (tsEvent_supNorm_meas (measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply x).comp h.ν).sub_const _)) measurable_const
  · refine (tsEvent_opNormLe_closed _).measurableSet.preimage
      (Measurable.of_eval_matrix _ fun a b => ?_)
    simp only [Matrix.sub_apply]
    exact (tsEvent_Q h).eval_matrix.sub measurable_const
  · exact (measurable_const.prodMk (tsEvent_Lap h))
      (tsEvent_loewner_closed (l := L)).measurableSet
  · exact ((tsEvent_Lap h).prodMk measurable_const)
      (tsEvent_loewner_closed (l := L)).measurableSet

/-- The tracked quantities and the clean observables of a measurable family are measurable. -/
private theorem cleanMeas_obs {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L] {jmax : ℕ}
    {X : RespData L → Matrix (Site L) (Site L) ℂ}
    (hX : X ∈ comparisonNode_obs (l := L) ∨ X ∈ cleanObs (l := L) jmax)
    {d : Ω → RespData L} {m₀ β₀ : ℝ} (h : TsEvent_DatOK d m₀ β₀) :
    Measurable fun ω => X (d ω) := by
  have hQ : Measurable fun ω => analyticQ (d ω).G (d ω).β := tsEvent_Q h
  have hN : Measurable fun ω => pNat (d ω) := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    have e : Measurable fun ω => (d ω).G a b := h.G.eval_matrix
    simp only [pNat, of_apply, h.β]
    fun_prop
  have hpow : ∀ k : ℕ, Measurable fun ω => (d ω).Qd ^ k := by
    intro k
    induction k with
    | zero => simp only [pow_zero]; exact measurable_const
    | succ k ih => simp only [pow_succ]; exact tsEvent_mul_meas ih (tsEvent_Qd h)
  rcases hX with hX | hX
  · simp only [comparisonNode_obs, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl
    · exact tsEvent_diag_meas h.ν
    · exact hQ
    · refine Measurable.of_eval_matrix _ fun a b => ?_
      have hinv : Measurable fun ω => ((d ω).Lap + constProj)⁻¹ := by
        refine tsEvent_meas_invR (Measurable.of_eval_matrix _ fun i j => ?_)
        simp only [Matrix.add_apply]
        exact (tsEvent_Lap h).eval_matrix.add measurable_const
      simp only [Matrix.map_apply, offConstInv, Matrix.sub_apply]
      exact Complex.measurable_ofReal.comp (hinv.eval_matrix.sub measurable_const)
  · simp only [cleanObs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hX
    rcases hX with (rfl | rfl) | ⟨j, -, rfl⟩
    · exact hQ
    · exact hN
    · exact tsEvent_diag_meas (tsEvent_mulVec_meas (hpow (j + 1)) measurable_const)

/-- A tracked quantity along the continuation step is measurable. -/
private theorem cleanMeas_fn {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L]
    (E u γ Y ρ s : ℝ) {jmax : ℕ} {X : RespData L → Matrix (Site L) (Site L) ℂ}
    (hX : X ∈ comparisonNode_obs (l := L) ∨ X ∈ cleanObs (l := L) jmax)
    {Z : Ω → Site L → ℝ} {ν : Ω → Site L → ℂ} (hZ : Measurable Z) (hν : Measurable ν)
    (a b : Site L) :
    Measurable fun ω => comparisonNode_fn E u γ Y ρ X (ν ω) (Z ω, s) a b := by
  simp only [comparisonNode_fn]
  exact (cleanMeas_obs hX (cleanMeas_dat E u γ Y s hZ
    (cleanMeas_root E γ ρ s hZ hν))).eval_matrix

/-! ### The `C³` ball at a node -/

private theorem cleanMeas_caps (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) (jmax : ℕ) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ X : RespData L → Matrix (Site L) (Site L) ℂ,
      (X ∈ comparisonNode_obs (l := L) ∨ X ∈ cleanObs (l := L) jmax) →
    ∃ r : ℝ, 0 < r ∧ ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
      comparisonNode_margin E u γ c m p ν₀ → ∀ a b : Site L,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E u γ m.im (((L : ℝ) ^ 2) ^ (-aρ)) X ν₀ q a b)
        {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
  obtain ⟨C₁, A₁, u₁, hC₁, -, h1⟩ := edgeNode_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₂, A₂, u₂, hC₂, -, h2⟩ := edgeNode_powCaps c C Ab B₀ aρ hc hC hAb hB₀ haρ jmax
  refine ⟨max u₁ u₂, fun u γ 𝔟 hu L _ E m hEC X hX => ?_⟩
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hV : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  rcases hX with hX | hX
  · have hC0 : 0 < C₁ := by linarith
    refine ⟨1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁),
      mul_pos (by positivity) (Real.rpow_pos_of_pos hV _), fun p ν₀ hp0 hpT hmar a b => ?_⟩
    exact ((h1 u γ 𝔟 ((le_max_left _ _).trans hu) L E m hEC p ν₀ hp0 hpT hmar).2 X
      (Or.inl hX) a b).1
  · have hC0 : 0 < C₂ := by linarith
    refine ⟨1 / C₂ * ((L : ℝ) ^ 2) ^ (-A₂),
      mul_pos (by positivity) (Real.rpow_pos_of_pos hV _), fun p ν₀ hp0 hpT hmar a b => ?_⟩
    exact (h2 u γ 𝔟 ((le_max_right _ _).trans hu) L E m hEC p ν₀ hp0 hpT hmar X hX a b).1

/-! ### The node condition and the stop -/

/-- The condition of §17.3 at node `k` is an event of the past at `k`. -/
theorem edgeNode_measurable {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E u γ 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    MeasurableSet[gridPast k]
      {ω : GridSpace (Site L) n Ωs | EdgeNode E u γ 𝔟 cg ρ m g ω k} := by
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast k
  obtain ⟨hZ, hν, hsome⟩ := tsEvent_node_data (l := L) (Ωs := Ωs) E γ ρ m g k
  have hmar := cleanMeas_margin E u γ cg (gridTime g k) m hZ hν
  have hJ := tsEvent_J (cleanMeas_dat E u γ m.im (gridTime g k) hZ hν) 0
  have hS : MeasurableSet {ω : GridSpace (Site L) n Ωs |
      comparisonStep_good E u γ cg ρ m g ω k} := hsome.inter hmar
  exact hS.inter (measurableSet_le hJ measurable_const)

/-- The stop of §17.3 is after node `k ≤ n` exactly when the node conditions hold at every node up
to `k`. -/
theorem edgeStop_lt_iff {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E u γ 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site L) n Ωs) (k : ℕ)
    (hk : k ≤ n) :
    k < edgeStop E u γ 𝔟 cg ρ m g ω ↔ ∀ i : ℕ, i ≤ k → EdgeNode E u γ 𝔟 cg ρ m g ω i := by
  classical
  unfold edgeStop
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨j, hj, hkj⟩ i hi
    rw [Finset.mem_filter] at hj
    exact hj.2 i (lt_of_le_of_lt hi hkj)
  · intro h
    exact ⟨k + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      fun i hi => h i (by omega)⟩, by simp⟩

/-! ### The stopped coefficients -/

/-- The stopped coefficients of `ν/Y`, `Q`, `𝓛⁻¹`, `𝒫^♮` and of `diag(𝒬^j1)` at node `j` are
measurable for the past at `j` (§17.3). -/
theorem edgeProc_measurable (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) (jmax : ℕ) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log u →
    ∀ X : RespData L → Matrix (Site L) (Site L) ℂ,
      (X ∈ comparisonNode_obs (l := L) ∨ X ∈ cleanObs (l := L) jmax) → ∀ j : ℕ,
      let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
      (∀ y, Measurable[gridPast j]
        (comparisonStep_linProc (Ωs := Ωs) E u γ c ρ m g X j y)) ∧
      ∀ a b, Measurable[gridPast j]
        (comparisonStep_quadProc (Ωs := Ωs) E u γ c ρ m g X j a b) := by
  obtain ⟨u₁, hcaps⟩ := cleanMeas_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ jmax
  refine ⟨u₁, fun u γ 𝔟 hu L _ E m hEC n Ωs _ g hg X hX j => ?_⟩
  intro ρ
  obtain ⟨r, hr, hcd⟩ := hcaps u γ 𝔟 hu L E m hEC X hX
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
  obtain ⟨hZ, hν, hsome⟩ := tsEvent_node_data (l := L) (Ωs := Ωs) E γ ρ m g j
  have hS : MeasurableSet {ω : GridSpace (Site L) n Ωs |
      comparisonStep_good E u γ c ρ m g ω j} :=
    hsome.inter (cleanMeas_margin E u γ c (gridTime g j) m hZ hν)
  have hcs : ∀ ω ∈ {ω : GridSpace (Site L) n Ωs | comparisonStep_good E u γ c ρ m g ω j},
      ∀ a b, ContDiffOn ℝ 3 (fun q => comparisonNode_fn E u γ m.im ρ X
        ((rootPath E γ ρ m g ω j).getD 0) q a b)
        {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < r} := fun ω hω a b =>
    hcd (gridX g γ j ω, gridTime g j) _ (tsEvent_time_nonneg g j)
      ((tsEvent_time_le g j).trans hg) hω.2 a b
  have hfm : ∀ z : GridSpace (Site L) n Ωs → Site L → ℝ, Measurable z → ∀ a b : Site L,
      Measurable fun ω => comparisonNode_fn E u γ m.im ρ X
        ((rootPath E γ ρ m g ω j).getD 0) (z ω, gridTime g j) a b := fun z hz a b =>
    cleanMeas_fn E u γ m.im ρ (gridTime g j) hX hz hν a b
  refine ⟨fun y => ?_, fun a b => ?_⟩
  · refine Measurable.of_eval_matrix _ fun a b => ?_
    have hm := tsEvent_meas_fderiv hS (Pi.single y (1 : ℝ))
      (f := fun ω Z => comparisonNode_fn E u γ m.im ρ X
        ((rootPath E γ ρ m g ω j).getD 0) (Z, gridTime g j) a b)
      (x := fun ω => gridX g γ j ω)
      (fun t => hfm _ (hZ.add measurable_const) a b)
      (fun ω hω => (tsEvent_slice (p := (gridX g γ j ω, gridTime g j)) (hcs ω hω a b)
        (by simpa using hr)).differentiableAt (by norm_num))
    refine (Eq.subst (motive := Measurable) ?_ hm)
    funext ω
    by_cases hω : comparisonStep_good E u γ c ρ m g ω j
    · rw [Set.indicator_of_mem (show ω ∈ {ω | comparisonStep_good E u γ c ρ m g ω j} from hω)]
      simp only [comparisonStep_linProc, ite_eq_left hω, comparisonStep_lin, of_apply]
    · rw [Set.indicator_of_notMem
        (show ω ∉ {ω | comparisonStep_good E u γ c ρ m g ω j} from hω)]
      simp only [comparisonStep_linProc, ite_eq_right hω, Matrix.zero_apply]
  · refine Measurable.of_eval_matrix _ fun y y' => ?_
    have hm := tsEvent_meas_fderiv2 hS (Pi.single y (1 : ℝ)) (Pi.single y' (1 : ℝ)) hr
      (f := fun ω Z => comparisonNode_fn E u γ m.im ρ X
        ((rootPath E γ ρ m g ω j).getD 0) (Z, gridTime g j) a b)
      (x := fun ω => gridX g γ j ω)
      (fun t t' => hfm _ ((hZ.add measurable_const).add measurable_const) a b)
      (fun ω hω z hz => (tsEvent_slice (p := (gridX g γ j ω, gridTime g j)) (hcs ω hω a b)
        hz).differentiableAt (by norm_num))
      (fun ω hω => ((tsEvent_slice (p := (gridX g γ j ω, gridTime g j)) (hcs ω hω a b)
        (by simpa using hr)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num))
    refine (Eq.subst (motive := Measurable) ?_ hm)
    funext ω
    by_cases hω : comparisonStep_good E u γ c ρ m g ω j
    · rw [Set.indicator_of_mem (show ω ∈ {ω | comparisonStep_good E u γ c ρ m g ω j} from hω)]
      simp only [comparisonStep_quadProc, ite_eq_left hω, comparisonStep_quad, of_apply]
    · rw [Set.indicator_of_notMem
        (show ω ∉ {ω | comparisonStep_good E u γ c ρ m g ω j} from hω)]
      simp only [comparisonStep_quadProc, ite_eq_right hω, Matrix.zero_apply]

/-! ### The reference form and the node conditions from (19.4) -/

private theorem cleanMeas_proj_sq {L : ℕ} [NeZero L] :
    (constProj : Matrix (Site L) (Site L) ℝ) * constProj = constProj := by
  have hl0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  ext a b
  simp [constProj, Matrix.mul_apply]
  field_simp

/-- The inverse off constants is homogeneous of degree `-1`. -/
private theorem cleanMeas_offInv_smul {L : ℕ} [NeZero L] {X : Matrix (Site L) (Site L) ℝ}
    (h1 : X * constProj = 0) (h2 : constProj * X = 0) (h3 : IsUnit (X + constProj).det) {t : ℝ}
    (ht : t ≠ 0) : offConstInv (t • X) = t⁻¹ • offConstInv X := by
  set K := (X + constProj)⁻¹ with hK
  have hPP := cleanMeas_proj_sq (L := L)
  have hKP : K * constProj = constProj := by
    have h : (X + constProj) * constProj = constProj := by
      rw [Matrix.add_mul, h1, hPP, zero_add]
    calc K * constProj = K * ((X + constProj) * constProj) := by rw [h]
      _ = constProj := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h3, Matrix.one_mul]
  have hPK : constProj * K = constProj := by
    have h : constProj * (X + constProj) = constProj := by
      rw [Matrix.mul_add, h2, hPP, zero_add]
    calc constProj * K = (constProj * (X + constProj)) * K := by rw [h]
      _ = constProj := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h3, Matrix.mul_one]
  have hXK : X * K = 1 - constProj := by
    have h : (X + constProj) * K = 1 := Matrix.mul_nonsing_inv _ h3
    rw [Matrix.add_mul, hPK] at h
    exact eq_sub_of_add_eq h
  have hinv : (t • X + constProj) * (t⁻¹ • (K - constProj) + constProj) = 1 := by
    have e1 : X * (K - constProj) = 1 - constProj := by rw [Matrix.mul_sub, hXK, h1, sub_zero]
    have e2 : constProj * (K - constProj) = 0 := by rw [Matrix.mul_sub, hPK, hPP, sub_self]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, e1, e2, h1, hPP, smul_smul, mul_inv_cancel₀ ht, one_smul,
      smul_zero, smul_zero, add_zero, zero_add, sub_add_cancel]
  rw [offConstInv, offConstInv, Matrix.inv_eq_right_inv hinv, add_sub_cancel_right, ← hK]

private theorem cleanMeas_lap_scale {L : ℕ} [NeZero L] {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ)
    (hY : 0 < Y) (p : (Site L → ℝ) × ℝ) (ν : Site L → ℂ) : (clData E u γ Y p ν).Lap =
      (1 / (u * γ)) • (Anderson2D.Evol.clData E γ Y p ν).Lap := by
  ext a b
  simp only [RespData.Lap, RespData.mass, RespData.h, RespData.T0, RespData.C, RespData.y, clData,
    Anderson2D.Evol.clData, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, of_apply,
    smul_eq_mul]
  split_ifs
  · field_simp
  · field_simp
    ring

private theorem cleanMeas_freeGap {L : ℕ} [NeZero L] {E γ : ℝ} {m : ℂ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (h : FreeRoot L E γ m) :
    ∃ cg Cg : ℝ, 0 < cg ∧ FreeGapHyp L (1 / γ) E m cg Cg := by
  obtain ⟨M, hM, rfl⟩ : ∃ M : ℝ, 0 < M ∧ γ = 1 / M := ⟨1 / γ, by positivity, by simp⟩
  have hY := edgeDefs_root_im hγ h
  obtain ⟨cf, Cf, hcf, -, hS, hV⟩ := edgeDefs_symbol_exists (𝔪 := M) hγ hM hY h
  have hM1 : 1 ≤ M := by rwa [div_le_one hM] at hγ1
  rw [one_div_one_div]
  have hz : (Anderson2D.PathWarm.freeZ M E m).im = m.im / M := by
    simp [Anderson2D.PathWarm.freeZ]
    ring
  have e : symScale M (1 / M) m = m.im * (Anderson2D.PathWarm.freeZ M E m).im ^ 2 := by
    rw [hz, symScale]
    field_simp
  have hη : 0 < (Anderson2D.PathWarm.freeZ M E m).im := by rw [hz]; positivity
  refine tsEvent_freeGap (c := cf) (C := Cf) hcf hM1 hY ⟨fun ξ => ?_, ?_⟩ fun ξ => ?_
  · obtain ⟨-, -, h3, h4, h5⟩ := hS ξ
    have h1 : freqNorm L ξ ^ 2 / symScale M (1 / M) m =
        (freqNorm L ξ / (Anderson2D.PathWarm.freeZ M E m).im) ^ 2 / m.im := by
      rw [e]
      field_simp
    have h2 : min (1 / m.im) ((freqNorm L ξ / (Anderson2D.PathWarm.freeZ M E m).im) ^ 2 / m.im) =
        min 1 ((freqNorm L ξ / (Anderson2D.PathWarm.freeZ M E m).im) ^ 2) / m.im :=
      min_div_div_right hY.le _ _
    rw [h1, h2, ← mul_div_assoc] at h3
    rw [mul_div_assoc, h1, ← mul_div_assoc] at h4
    exact ⟨h5, h3, h4⟩
  · rw [← e]
    exact hV
  · exact ⟨(hS ξ).1, (hS ξ).2.1⟩

/-- The reference form `𝓛̄_s` of the data of §17.2 is nonnegative. -/
private theorem cleanMeas_refL_nonneg {L : ℕ} [NeZero L] {E u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) {m : ℂ} (hm : FreeRoot L E γ m) {s : ℝ} (hs : 0 ≤ s) :
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    LoewnerLe 0 (refL d0.Lap (d0.β / d0.m) s) := by
  intro d0
  have hY := edgeDefs_root_im hγ hm
  obtain ⟨cg, Cg, hcg, hgap⟩ := cleanMeas_freeGap hγ hγ1 hm
  have hM : (0 : ℝ) < 1 / γ := by positivity
  have hm' : FreeRoot L E (1 / (1 / γ)) m := by rwa [one_div_one_div]
  have hlib := lateSteps_refL_nonneg hM hcg hm' hgap hs
  have h0 := refU_facts (1 / γ) hM L E m cg Cg hcg hm' hgap 0 le_rfl
  have hs' := refU_facts (1 / γ) hM L E m cg Cg hcg hm' hgap s hs
  rw [one_div_one_div] at hlib h0 hs'
  set d1 := Anderson2D.Evol.clData (l := L) E γ m.im ((0 : Site L → ℝ), 0) (fun _ => m) with hd1
  obtain ⟨hUT0, -, hUP0, hUdet0⟩ := h0
  obtain ⟨hUT, -, hUP, hUdet⟩ := hs'
  have hPT : (constProj : Matrix (Site L) (Site L) ℝ)ᵀ = constProj := by
    ext a b; simp [constProj]
  have hPP := cleanMeas_proj_sq (L := L)
  have hPU : ∀ U : Matrix (Site L) (Site L) ℝ, Uᵀ = U → U * constProj = 0 → constProj * U = 0 :=
    fun U hT hP => by
      have := congrArg Matrix.transpose hP
      rwa [transpose_mul, hT, hPT, transpose_zero] at this
  have hU : refU d1.Lap (d1.β / d1.m) 0 = offConstInv d1.Lap := by simp [refU]
  have hUP' : refU d1.Lap (d1.β / d1.m) 0 + constProj = (d1.Lap + constProj)⁻¹ := by
    rw [hU, offConstInv, sub_add_cancel]
  have hLdet : IsUnit (d1.Lap + constProj).det := by
    rw [hUP'] at hUdet0
    exact isUnit_nonsing_inv_det_iff.mp hUdet0
  have hLP : d1.Lap * constProj = 0 := by
    have h1 : (d1.Lap + constProj)⁻¹ * constProj = constProj := by
      rw [← hUP', Matrix.add_mul, hUP0, hPP, zero_add]
    have h2 : (d1.Lap + constProj) * constProj = constProj := by
      calc (d1.Lap + constProj) * constProj
          = (d1.Lap + constProj) * ((d1.Lap + constProj)⁻¹ * constProj) := by rw [h1]
        _ = constProj := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLdet, Matrix.one_mul]
    rwa [Matrix.add_mul, hPP, add_eq_right] at h2
  have hPL : constProj * d1.Lap = 0 := by
    have h1 : constProj * (d1.Lap + constProj)⁻¹ = constProj := by
      rw [← hUP', Matrix.mul_add, hPU _ hUT0 hUP0, hPP, zero_add]
    have h2 : constProj * (d1.Lap + constProj) = constProj := by
      calc constProj * (d1.Lap + constProj)
          = (constProj * (d1.Lap + constProj)⁻¹) * (d1.Lap + constProj) := by rw [h1]
        _ = constProj := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLdet, Matrix.mul_one]
    rwa [Matrix.mul_add, hPP, add_eq_right] at h2
  have ht : 0 < 1 / (u * γ) := by positivity
  have hL : d0.Lap = (1 / (u * γ)) • d1.Lap := cleanMeas_lap_scale hu hγ hY _ _
  have hc₀ : d0.β / d0.m = 1 / (u * γ) * (d1.β / d1.m) := by
    simp only [d0, hd1, clData, Anderson2D.Evol.clData]
    field_simp
  have hUs : refU d0.Lap (d0.β / d0.m) s =
      (1 / (u * γ))⁻¹ • refU d1.Lap (d1.β / d1.m) s := by
    rw [refU, refU, hL, cleanMeas_offInv_smul hLP hPL hLdet ht.ne', hc₀, smul_add, smul_smul,
      mul_inv, mul_assoc]
  have hRL : refL d0.Lap (d0.β / d0.m) s = (1 / (u * γ)) • refL d1.Lap (d1.β / d1.m) s := by
    rw [refL, refL, hUs, cleanMeas_offInv_smul hUP (hPU _ hUT hUP) hUdet (inv_ne_zero ht.ne'),
      inv_inv]
  intro f
  have h := hlib f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  rw [hRL, Matrix.zero_mulVec, dotProduct_zero, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg ht.le h

/-- (19.4) with `𝔪 = u` implies the node conditions of §17.3 at a positive root, at large `u`. -/
private theorem cleanMeas_margin_of_flow {L : ℕ} [NeZero L] {c u γ 𝔟 E s Ca bInt : ℝ} {m : ℂ}
    (hu : 0 < u) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hm : FreeRoot L E γ m)
    (h45 : u ^ (-(0.45 : ℝ)) ≤ 1 / 8) (h29 : u ^ (-(0.29 : ℝ)) ≤ min 1 c / 8)
    (h19 : u ^ (-(0.19 : ℝ)) ≤ 1 / 8) (hs : 0 ≤ s) (hb : 0 ≤ bInt) {Z : Site L → ℝ}
    {ν : Site L → ℂ} (hroot : IsPositiveRoot (respHam Z) E (remVar γ s) ν)
    (hflow : TsFlowAt (clData E u γ m.im (Z, s) ν) (clData E u γ m.im (0, 0) (fun _ => m)) m s u
      𝔟 Ca bInt) :
    comparisonNode_margin E u γ c m (Z, s) ν := by
  have hR := cleanMeas_refL_nonneg hu hγ hγ1 hm hs
  obtain ⟨-, -, h3, -, -, h6, h7, h8⟩ := hflow
  have hη : 0 ≤ u ^ (-(0.19 : ℝ)) := Real.rpow_nonneg hu.le _
  refine ⟨hroot, ?_, ?_, fun f => ?_, fun f => ?_⟩
  · have := tsEvent_bQty_nonneg (clData E u γ m.im (Z, s) ν)
    linarith
  · exact (tsEvent_opNorm_le_iff _ ((Real.rpow_nonneg hu.le _).trans h29)).1 (h6.trans h29)
  · have h := hR f
    rw [Matrix.zero_mulVec, dotProduct_zero] at h
    refine le_trans ?_ (h7 f)
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) h
  · have h := hR f
    rw [Matrix.zero_mulVec, dotProduct_zero] at h
    refine (h8 f).trans ?_
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) h

/-! ### The late primitive coefficients of the edge data -/

private theorem cleanMeas_Qedge {L : ℕ} [NeZero L] {E u γ Y : ℝ} (hY : Y ≠ 0)
    (p : (Site L → ℝ) × ℝ) (ν : Site L → ℂ) :
    analyticQ (clData E u γ Y p ν).G (clData E u γ Y p ν).β =
      analyticQ (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ (remVar γ p.2) := by
  ext a b
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY
  simp only [analyticQ, clData, of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private theorem cleanMeas_pNat {L : ℕ} [NeZero L] {E u γ Y : ℝ} (hY : 0 < Y)
    (p : (Site L → ℝ) × ℝ) (ν : Site L → ℂ) (a b : Site L) :
    pNat (clData E u γ Y p ν) a b =
      ((remVar γ p.2 * ‖(fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹ a b‖ ^ 2 : ℝ) : ℂ) := by
  have hY' := hY.ne'
  simp only [pNat, clData, of_apply, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_inv, abs_of_pos hY]
  push_cast
  field_simp
  rw [mul_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hY')]

private theorem cleanMeas_localRoot {L : ℕ} [NeZero L] {E u γ Y ρ s : ℝ} (hY : Y ≠ 0)
    (ν₀ : Site L → ℂ) (Z : Site L → ℝ) (a : Site L) :
    localRoot E γ ρ s ν₀ Z a =
      (Y : ℂ) * comparisonNode_fn E u γ Y ρ (fun d => diagonal d.ν) ν₀ (Z, s) a a := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY
  simp only [comparisonNode_fn, localRoot, clData, diagonal_apply_eq]
  field_simp

/-! ### The clean event -/

/-- The clean event of §§17.3–18.2 is measurable. -/
theorem edgeGood_measurable (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) (jmax : ℕ) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log u →
    ∀ (Ca ϑ aS bS Csp : ℝ) (Fam : Finset (Site L → ℝ)),
    MeasurableSet[gridPast n] (EdgeGood (Ωs := Ωs) E u γ 𝔟 c (((L : ℝ) ^ 2) ^ (-aρ)) Ca ϑ aS bS
      Csp jmax m g (Fam : Set (Site L → ℝ))) := by
  obtain ⟨u₁, hcaps⟩ := cleanMeas_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ jmax
  obtain ⟨u₂, hproc⟩ := edgeProc_measurable c C Ab B₀ aρ hc hC hAb hB₀ haρ jmax
  have hsmall : ∀ a b : ℝ, 0 < a → 0 < b → ∀ᶠ u : ℝ in atTop, u ^ (-a) ≤ b := fun a b ha hb =>
    (tendsto_rpow_neg_atTop ha).eventually_le_const hb
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  obtain ⟨u₃, h3⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 : ℝ)).and
    ((hsmall 0.45 (1 / 8) (by norm_num) (by norm_num)).and
      ((hsmall 0.29 (min 1 c / 8) (by norm_num) (by positivity)).and
        (hsmall 0.19 (1 / 8) (by norm_num) (by norm_num)))))
  refine ⟨max u₁ (max u₂ u₃), fun u γ 𝔟 hu L _ E m hEC n Ωs _ g hg Ca ϑ aS bS Csp Fam => ?_⟩
  set ρ : ℝ := ((L : ℝ) ^ 2) ^ (-aρ) with hρ
  have hu₁ : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu₂ : u₂ ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  obtain ⟨hu2, h45, h29, h19⟩ := h3 u (((le_max_right _ _).trans (le_max_right _ _)).trans hu)
  have hu0 : 0 < u := by linarith
  have hγ : 0 < γ := hEC.base.1
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le (by linarith)).trans hEC.base.2.1
  have hroot0 : FreeRoot L E γ m := hEC.base.2.2.2.2.2.2.2.2
  have hY : 0 < m.im := edgeDefs_root_im hγ hroot0
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast n
  -- the node data at the nodes up to `n`
  set X : ℕ → GridSpace (Site L) n Ωs → Site L → ℝ := fun k ω => gridX g γ k ω with hXdef
  set ν : ℕ → GridSpace (Site L) n Ωs → Site L → ℂ :=
    fun k ω => (rootPath E γ ρ m g ω k).getD 0 with hνdef
  have hnode : ∀ k, k ≤ n → Measurable (X k) ∧ Measurable (ν k) ∧
      MeasurableSet {ω : GridSpace (Site L) n Ωs | (rootPath E γ ρ m g ω k).isSome = true} := by
    intro k hk
    obtain ⟨hZ, hv, hsome⟩ := tsEvent_node_data (l := L) (Ωs := Ωs) E γ ρ m g k
    exact ⟨hZ.mono (gridPast_mono hk) le_rfl, hv.mono (gridPast_mono hk) le_rfl,
      gridPast_mono hk _ hsome⟩
  have hdat : ∀ k, k ≤ n → TsEvent_DatOK (fun ω => edgeDk E u γ ρ m g ω k) (u / m.im)
      (m.im ^ 2 * remVar γ (gridTime g k)) := fun k hk =>
    cleanMeas_dat E u γ m.im (gridTime g k) (hnode k hk).1 (hnode k hk).2.1
  -- the clauses at every node
  set A : Set (GridSpace (Site L) n Ωs) :=
    {ω | ∀ k : ℕ, k ≤ n → EdgeCleanAt E u γ 𝔟 ρ Ca m g ω k} with hAdef
  have hpos : ∀ k, k ≤ n → ∀ ω : GridSpace (Site L) n Ωs,
      (rootPath E γ ρ m g ω k).isSome = true → TsEvent_Pos (edgeDk E u γ ρ m g ω k) := by
    intro k _ ω hω
    have hr := tsEventMeas_root E γ ρ m g ω k hω
    obtain ⟨-, R, hR, hCR⟩ := tsEvent_pos_of_root (l := L) hγ hY hr
    refine ⟨fun x => ?_, R, hR, ?_⟩
    · have hv : 0 < remVar γ (gridTime g k) := mul_pos hγ (Real.exp_pos _)
      have hy : 0 < (ν k ω x).im := hr.2.2 x
      have e : (edgeDk E u γ ρ m g ω k).mass x =
          m.im ^ 2 * remVar γ (gridTime g k) / (u / m.im) * ((ν k ω x).im / m.im) ^ 2 := by
        simp only [edgeDk, RespData.mass, RespData.h, RespData.y, clData,
          Complex.div_ofReal_im, hνdef]
      rw [e]
      positivity
    · have e : (edgeDk E u γ ρ m g ω k).C = (Anderson2D.Evol.clData E γ m.im
          (X k ω, gridTime g k) (ν k ω)).C := by
        ext a b
        simp only [edgeDk, RespData.C, RespData.y, clData, Anderson2D.Evol.clData, of_apply,
          hXdef, hνdef]
      rw [e]
      exact hCR
  have hbsum : ∀ k, k ≤ n → Measurable fun ω : GridSpace (Site L) n Ωs =>
      bSum g (edgeDk E u γ ρ m g ω) k := by
    intro k hk
    simp only [bSum]
    refine Finset.measurable_sum _ fun i hi => measurable_const.mul ?_
    exact tsEvent_bQty_meas (hdat i ((Finset.mem_range.mp hi).le.trans hk))
  have hat : ∀ k, k ≤ n → MeasurableSet
      {ω : GridSpace (Site L) n Ωs | EdgeCleanAt E u γ 𝔟 ρ Ca m g ω k} := by
    intro k hk
    have h := hdat k hk
    obtain ⟨hZ, -, hsome⟩ := hnode k hk
    have hflow := tsEvent_flowAt_meas h (clData E u γ m.im (0, 0) (fun _ => m)) m (gridTime g k)
      u 𝔟 Ca (hbsum k hk)
    have hpow : ∀ j : ℕ, Measurable fun ω : GridSpace (Site L) n Ωs =>
        (edgeDk E u γ ρ m g ω k).Qd ^ j := by
      intro j
      induction j with
      | zero => simp only [pow_zero]; exact measurable_const
      | succ j ih => simp only [pow_succ]; exact tsEvent_mul_meas ih (tsEvent_Qd h)
    have hrows : MeasurableSet {ω : GridSpace (Site L) n Ωs | ∀ j : ℕ, 1 ≤ j → ∀ x,
        ‖((edgeDk E u γ ρ m g ω k).Qd ^ j *ᵥ fun _ => 1) x‖ ≤ u ^ (-(0.3 : ℝ))} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun x => measurableSet_le
          ((measurable_pi_apply x).comp (tsEvent_mulVec_meas (hpow j) measurable_const)).norm
          measurable_const
    have hpass : MeasurableSet ({ω : GridSpace (Site L) n Ωs |
        (rootPath E γ ρ m g ω k).isSome = true} ∩
          {ω | ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN (edgeDk E u γ ρ m g ω k).C w x x).re /
            ((edgeDk E u γ ρ m g ω k).m * (edgeDk E u γ ρ m g ω k).mass x) ≤ Ca}) := by
      refine tsEvent_forall_rat hsome
        (P := fun ω w => ∀ x, (passiveN (edgeDk E u γ ρ m g ω k).C w x x).re /
          ((edgeDk E u γ ρ m g ω k).m * (edgeDk E u γ ρ m g ω k).mass x) ≤ Ca)
        (fun q _ => hsome.inter ?_) (fun ω hω hq w hw x => ?_)
      · have hCm : Measurable fun ω => (edgeDk E u γ ρ m g ω k).C :=
          Measurable.of_eval_matrix _ (tsEvent_C h)
        simp only [Set.ofPred_forall]
        refine MeasurableSet.iInter fun x => measurableSet_le (Measurable.div
          (Complex.measurable_re.comp (tsEvent_passiveN_meas hCm q).eval_matrix) ?_)
          measurable_const
        simp only [h.m]
        exact measurable_const.mul (tsEvent_mass h x)
      · have hcl : IsClosed {M : Matrix (Site L) (Site L) ℂ | (M x x).re /
            ((edgeDk E u γ ρ m g ω k).m * (edgeDk E u γ ρ m g ω k).mass x) ≤ Ca} :=
          isClosed_le ((Complex.continuous_re.comp
            (continuous_id.matrix_elem x x)).div_const _) continuous_const
        exact tsEvent_all_w
          (Ψ := fun M => (M x x).re /
            ((edgeDk E u γ ρ m g ω k).m * (edgeDk E u γ ρ m g ω k).mass x) ≤ Ca) hcl
          (tsEvent_passiveN_cont (hpos k hk ω hω)) (fun q hq1 => hq q hq1 x) w hw
    have hpot : MeasurableSet {ω : GridSpace (Site L) n Ωs | PotForm (γ * u) (gridX g γ k ω)} := by
      have hcl : IsClosed {Z : Site L → ℝ | PotForm (γ * u) Z} := by
        simp only [PotForm, Set.ofPred_forall]
        exact isClosed_iInter fun f => isClosed_le (by fun_prop) continuous_const
      exact hcl.measurableSet.preimage hZ
    have e : {ω : GridSpace (Site L) n Ωs | EdgeCleanAt E u γ 𝔟 ρ Ca m g ω k} =
        ({ω | (rootPath E γ ρ m g ω k).isSome = true} ∩
          {ω | ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN (edgeDk E u γ ρ m g ω k).C w x x).re /
            ((edgeDk E u γ ρ m g ω k).m * (edgeDk E u γ ρ m g ω k).mass x) ≤ Ca}) ∩
        {ω | TsFlowAt (edgeDk E u γ ρ m g ω k) (clData E u γ m.im (0, 0) (fun _ => m)) m
          (gridTime g k) u 𝔟 Ca (bSum g (edgeDk E u γ ρ m g ω) k)} ∩
        {ω | ∀ j : ℕ, 1 ≤ j → ∀ x,
          ‖((edgeDk E u γ ρ m g ω k).Qd ^ j *ᵥ fun _ => 1) x‖ ≤ u ^ (-(0.3 : ℝ))} ∩
        {ω | PotForm (γ * u) (gridX g γ k ω)} := by
      ext ω
      simp only [EdgeCleanAt, PassiveDiagLine, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [e]
    exact ((hpass.inter hflow).inter hrows).inter hpot
  have hA : MeasurableSet A := by
    simp only [hAdef, Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => hat k hk
  -- differentiability of the coefficients on `A`
  have hdiff : ∀ ω ∈ A, ∀ i, i ≤ n → ∀ Y : RespData L → Matrix (Site L) (Site L) ℂ,
      (Y ∈ comparisonNode_obs (l := L) ∨ Y ∈ cleanObs (l := L) jmax) → ∀ a b,
      DifferentiableAt ℝ (fun Z => comparisonNode_fn E u γ m.im ρ Y (ν i ω) (Z, gridTime g i) a b)
        (gridX g γ i ω) := by
    intro ω hω i hi Y hYX a b
    obtain ⟨r, hr, hcd⟩ := hcaps u γ 𝔟 hu₁ L E m hEC Y hYX
    obtain ⟨hsome, hflow, -⟩ := hω i hi
    have hs := tsEvent_time_nonneg g i
    have hmar := cleanMeas_margin_of_flow (c := c) hu0 hγ hγ1 hroot0 h45 h29 h19 hs
      (tsEvent_bSum_nonneg g _ i) (tsEventMeas_root E γ ρ m g ω i hsome) hflow
    have hcdi := hcd (gridX g γ i ω, gridTime g i) (ν i ω) hs ((tsEvent_time_le g i).trans hg)
      hmar a b
    exact (tsEvent_slice (p := (gridX g γ i ω, gridTime g i)) hcdi
      (by simpa using hr)).differentiableAt (by norm_num)
  -- the data along a measurable perturbation of the potential
  have hdZ : ∀ i, i ≤ n → ∀ z : GridSpace (Site L) n Ωs → Site L → ℝ, Measurable z →
      TsEvent_DatOK (fun ω => clData E u γ m.im (z ω, gridTime g i)
        (localRoot E γ ρ (gridTime g i) (ν i ω) (z ω))) (u / m.im)
        (m.im ^ 2 * remVar γ (gridTime g i)) := fun i hi z hz =>
    cleanMeas_dat E u γ m.im (gridTime g i) hz
      (cleanMeas_root E γ ρ (gridTime g i) hz (hnode i hi).2.1)
  have hQmem : (fun d : RespData L => analyticQ d.G d.β) ∈ cleanObs (l := L) jmax := by
    simp [cleanObs]
  have hNmem : (pNat : RespData L → Matrix (Site L) (Site L) ℂ) ∈ cleanObs (l := L) jmax := by
    simp [cleanObs]
  have hKmem : (fun d : RespData L => (offConstInv d.Lap).map fun r => (r : ℂ)) ∈
      comparisonNode_obs (l := L) := by simp [comparisonNode_obs]
  have hνmem : (fun d : RespData L => diagonal d.ν) ∈ comparisonNode_obs (l := L) := by
    simp [comparisonNode_obs]
  -- the start tests
  set s₀ : ℝ := dExp * Real.log 𝔟 with hs₀
  set tol : ℝ := 𝔟 ^ (-(dExp / 100)) with htol
  set good : GridSpace (Site L) n Ωs → ℕ → Prop := fun ω i =>
    (rootPath E γ ρ m g ω i).isSome = true ∧
      opNorm (analyticQ (edgeDk E u γ ρ m g ω i).G (edgeDk E u γ ρ m g ω i).β) < 1 with hgood
  have hgm : ∀ i, i ≤ n → MeasurableSet (A ∩ {ω | good ω i}) := fun i hi =>
    hA.inter ((hnode i hi).2.2.inter (measurableSet_lt
      (tsEvent_opNorm_meas.comp (tsEvent_Q (hdat i hi))) measurable_const))
  have hreg : ∀ (F : GridSpace (Site L) n Ωs → ℕ → (Site L → ℝ) → Matrix (Site L) (Site L) ℂ),
      (∀ i, i ≤ n → ∀ z : GridSpace (Site L) n Ωs → Site L → ℝ, Measurable z → ∀ a b,
        Measurable fun ω => F ω i (z ω) a b) →
      (∀ i, i ≤ n → ∀ ω ∈ A, ∀ a b,
        DifferentiableAt ℝ (fun Z => F ω i Z a b) (gridX g γ i ω)) →
      ∀ k₁ k₂ : ℕ, k₂ ≤ n →
        MeasurableSet (A ∩ {ω | opNorm (regPrimitive g γ (good ω) (F ω) ω k₁ k₂) ≤ tol}) :=
    fun F hF hd k₁ k₂ hk => tsEventMeas_reg_set g γ tol k₁ k₂ hk hA good F
      (fun i hi => hgm i (hi.le.trans hk)) (fun i hi => hF i (hi.le.trans hk))
      (fun i hi ω hω _ => hd i (hi.le.trans hk) ω hω)
  have hwin : ∀ (P : ℕ → ℕ → Prop) (Q : ℕ → ℕ → Set (GridSpace (Site L) n Ωs)),
      (∀ k₁ k₂, P k₁ k₂ → MeasurableSet (A ∩ Q k₁ k₂)) →
      MeasurableSet (A ∩ {ω | ∀ k₁ k₂, P k₁ k₂ → ω ∈ Q k₁ k₂}) := by
    intro P Q h
    have e : {ω | ∀ k₁ k₂, P k₁ k₂ → ω ∈ Q k₁ k₂} =
        {ω | ∀ p ∈ {p : ℕ × ℕ | P p.1 p.2}, ω ∈ Q p.1 p.2} := by
      ext ω
      simp [Prod.forall]
    rw [e]
    exact tsEventMeas_forall_meas (Set.to_countable _) hA fun p hp => h p.1 p.2 hp
  set Uh : ℝ → Matrix (Site L) (Site L) ℂ := fun r =>
    (cfc (fun t : ℝ => (Real.sqrt t)⁻¹)
      (refU (clData E u γ m.im (0, 0) (fun _ => m)).Lap
        ((clData (l := L) E u γ m.im (0, 0) (fun _ => m)).β /
          (clData (l := L) E u γ m.im (0, 0) (fun _ => m)).m) r)).map Complex.ofReal with hUh
  set dZ : GridSpace (Site L) n Ωs → ℕ → (Site L → ℝ) → RespData L := fun ω i Z =>
    clData E u γ m.im (Z, gridTime g i) (localRoot E γ ρ (gridTime g i) (ν i ω) Z) with hdZdef
  have hK : ∀ r : ℝ, ∀ k₁ k₂ : ℕ, k₂ ≤ n → MeasurableSet (A ∩ {ω |
      opNorm (regPrimitive g γ (good ω)
        (fun i Z => Uh r * (offConstInv (dZ ω i Z).Lap).map Complex.ofReal * Uh r)
        ω k₁ k₂) ≤ tol}) := by
    intro r k₁ k₂ hk
    refine hreg (fun ω i Z => Uh r * (offConstInv (dZ ω i Z).Lap).map Complex.ofReal * Uh r)
      (fun i hi z hz a b => ?_) (fun i hi ω hω a b => ?_) k₁ k₂ hk
    · have hm := cleanMeas_obs (jmax := jmax) (Or.inl hKmem) (hdZ i hi z hz)
      exact (tsEvent_mul_meas (tsEvent_mul_meas measurable_const hm)
        measurable_const).eval_matrix
    · have hd : ∀ c' d', DifferentiableAt ℝ
          (fun Z => ((offConstInv (dZ ω i Z).Lap).map Complex.ofReal) c' d') (gridX g γ i ω) :=
        fun c' d' => hdiff ω hω i hi _ (Or.inl hKmem) c' d'
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun d' _ => (DifferentiableAt.fun_sum fun c' _ =>
        (differentiableAt_const _).fun_mul (hd c' d')).mul_const _
  have hj : ∀ j : ℕ, 1 ≤ j → j < jmax → ∀ k₁ k₂ : ℕ, k₂ ≤ n → MeasurableSet (A ∩ {ω |
      opNorm (regPrimitive g γ (good ω)
        (fun i Z => diagonal ((dZ ω i Z).Qd ^ j *ᵥ fun _ => 1)) ω k₁ k₂) ≤ tol}) := by
    intro j hj1 hj2 k₁ k₂ hk
    have hmem : (fun d : RespData L => diagonal (d.Qd ^ j *ᵥ fun _ => 1)) ∈
        cleanObs (l := L) jmax := by
      refine List.mem_append_right _ (List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩)
      simp only [Nat.sub_add_cancel hj1]
    refine hreg (fun ω i Z => diagonal ((dZ ω i Z).Qd ^ j *ᵥ fun _ => 1))
      (fun i hi z hz a b => ?_) (fun i hi ω hω a b => ?_) k₁ k₂ hk
    · exact (cleanMeas_obs (Or.inr hmem) (hdZ i hi z hz)).eval_matrix
    · exact hdiff ω hω i hi _ (Or.inr hmem) a b
  have hstart : MeasurableSet (A ∩ startTests E u γ 𝔟 ρ jmax m g) := by
    set R : Set ℝ := {r | r = s₀ ∨ (∃ q : ℤ, r = q) ∧ s₀ / 2 ≤ r ∧ r ≤ s₀} with hR
    have hRc : R.Countable := by
      refine Set.Countable.mono (s₂ := {s₀} ∪ Set.range (fun q : ℤ => (q : ℝ))) ?_
        ((Set.countable_singleton _).union (Set.countable_range _))
      rintro r (h | ⟨⟨q, h⟩, -⟩)
      · exact Or.inl h
      · exact Or.inr ⟨q, h.symm⟩
    set S₁ : Set (GridSpace (Site L) n Ωs) := {ω | ∀ r ∈ R, ω ∈ {ω | ∀ k₁ k₂ : ℕ,
      (k₁ ≤ k₂ ∧ k₂ ≤ n ∧ s₀ / 2 ≤ gridTime g k₁ ∧ r - 1 ≤ gridTime g k₁ ∧
        gridTime g k₂ ≤ r) → ω ∈ {ω | opNorm (regPrimitive g γ (good ω)
          (fun i Z => Uh r * (offConstInv (dZ ω i Z).Lap).map Complex.ofReal * Uh r)
          ω k₁ k₂) ≤ tol}}} with hS₁
    set S₂ : Set (GridSpace (Site L) n Ωs) := {ω | ∀ j ∈ {j : ℕ | 1 ≤ j ∧ j < jmax},
      ω ∈ {ω | ∀ k₁ k₂ : ℕ, (k₁ ≤ k₂ ∧ k₂ ≤ n ∧ s₀ / 2 ≤ gridTime g k₁) →
        ω ∈ {ω | opNorm (regPrimitive g γ (good ω)
          (fun i Z => diagonal ((dZ ω i Z).Qd ^ j *ᵥ fun _ => 1)) ω k₁ k₂) ≤ tol}}} with hS₂
    have h1 : MeasurableSet (A ∩ S₁) :=
      tsEventMeas_forall_meas hRc hA fun r _ => hwin _ _ fun k₁ k₂ h => hK r k₁ k₂ h.2.1
    have h2 : MeasurableSet (A ∩ S₂) :=
      tsEventMeas_forall_meas (Set.to_countable _) hA fun j hj' =>
        hwin _ _ fun k₁ k₂ h => hj j hj'.1 hj'.2 k₁ k₂ h.2.1
    have e : startTests E u γ 𝔟 ρ jmax m g = S₁ ∩ S₂ := by
      ext ω
      constructor
      · intro h
        refine ⟨fun r hr k₁ k₂ hk => ?_, fun j hj' k₁ k₂ hk => ?_⟩
        · exact h.1 r hr k₁ k₂ hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2
        · exact h.2 j hj'.1 hj'.2 k₁ k₂ hk.1 hk.2.1 hk.2.2
      · intro h
        refine ⟨fun r hr k₁ k₂ a b c' d' e' => ?_, fun j a b k₁ k₂ c' d' e' => ?_⟩
        · exact h.1 r hr k₁ k₂ ⟨a, b, c', d', e'⟩
        · exact h.2 j ⟨a, b⟩ k₁ k₂ ⟨c', d', e'⟩
    have e2 : A ∩ startTests E u γ 𝔟 ρ jmax m g = (A ∩ S₁) ∩ (A ∩ S₂) := by
      rw [e, Set.inter_inter_distrib_left]
    rw [e2]
    exact h1.inter h2
  -- the clean tests
  have hclean : MeasurableSet (cleanTests (l := L) (Ωs := Ωs) E u γ 𝔟 c ρ jmax m g) := by
    have hdraw : ∀ i, i < n → ∀ y : Site L, Measurable fun ω : GridSpace (Site L) n Ωs =>
        drawAt ω i y := fun i hi y => tsEventMeas_draw hi y
    have hw : ∀ i, i < n → Measurable fun ω : GridSpace (Site L) n Ωs =>
        (fun y => ((drawAt ω i y : ℝ) : ℂ)) := fun i hi =>
      measurable_pi_iff.mpr fun y => Complex.measurable_ofReal.comp (hdraw i hi y)
    have hq : ∀ Y ∈ cleanObs (l := L) jmax, ∀ i, i < n → ∀ a b : Site L,
        Measurable fun ω : GridSpace (Site L) n Ωs =>
          comparisonStep_quadProc E u γ c ρ m g Y i a b ω := fun Y hYm i hi a b =>
      ((hproc u γ 𝔟 hu₂ L E m hEC n Ωs g hg Y (Or.inr hYm) i).2 a b).mono
        (gridPast_mono hi.le) le_rfl
    simp only [cleanTests, Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
        MeasurableSet.iInter fun y => measurableSet_le
          (continuous_abs.measurable.comp (hdraw i hi y)) measurable_const
    · have e : {ω : GridSpace (Site L) n Ωs | ∀ Y ∈ cleanObs (l := L) jmax, ∀ k₁ k₂ : ℕ,
            k₁ ≤ k₂ → k₂ ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k₁ → ∀ a a' : Site L,
            ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
              ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
                  (comparisonStep_quadProc E u γ c ρ m g Y i a a' ω *ᵥ
                    (fun y => ((drawAt ω i y : ℝ) : ℂ))) -
                (comparisonStep_quadProc E u γ c ρ m g Y i a a' ω).trace)‖ ≤
              ((L : ℝ) ^ 2) ^ (-(4 : ℝ))} =
          ⋂ Y ∈ {Y | Y ∈ cleanObs (l := L) jmax}, {ω | ∀ k₁ k₂ : ℕ,
            k₁ ≤ k₂ → k₂ ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k₁ → ∀ a a' : Site L,
            ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
              ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
                  (comparisonStep_quadProc E u γ c ρ m g Y i a a' ω *ᵥ
                    (fun y => ((drawAt ω i y : ℝ) : ℂ))) -
                (comparisonStep_quadProc E u γ c ρ m g Y i a a' ω).trace)‖ ≤
              ((L : ℝ) ^ 2) ^ (-(4 : ℝ))} := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      rw [e]
      refine MeasurableSet.biInter (List.finite_toSet _).countable fun Y hYm => ?_
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun k₁ => MeasurableSet.iInter fun k₂ =>
        MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hk =>
        MeasurableSet.iInter fun _ => MeasurableSet.iInter fun a =>
        MeasurableSet.iInter fun a' => measurableSet_le (Measurable.norm
          (Finset.measurable_sum _ fun i hi => measurable_const.mul ?_)) measurable_const
      have hin : i < n := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hk
      have hQm := hq Y hYm i hin a a'
      refine Measurable.sub ?_ ?_
      · simp only [dotProduct, Matrix.mulVec]
        refine Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp (hw i hin)).mul
          (Finset.measurable_sum _ fun y' _ => hQm.eval_matrix.mul
            ((measurable_pi_apply y').comp (hw i hin)))
      · simp only [Matrix.trace, Matrix.diag]
        exact Finset.measurable_sum _ fun y _ => hQm.eval_matrix
  -- the smoothing split
  have hsm : MeasurableSet {ω : GridSpace (Site L) n Ωs | ∀ k : ℕ, k ≤ n →
      s₀ / 2 ≤ gridTime g k →
        SmoothSplit (edgeDk E u γ ρ m g ω k) Ca (𝔟 ^ (-(dExp / 4000)))} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
      MeasurableSet.iInter fun _ => tsEvent_smooth_meas (hdat k hk) _ _
  -- the late primitive tests
  have hlate : MeasurableSet (A ∩ {ω | ∀ k₁ k₂ : ℕ,
      (k₁ ≤ k₂ ∧ k₂ ≤ n ∧ s₀ / 2 ≤ gridTime g k₁) →
        ω ∈ {ω | LatePrimTests E γ ρ tol m g ω k₁ k₂}}) := by
    refine hwin _ _ fun k₁ k₂ h => ?_
    have hgrid : ∀ (F : GridSpace (Site L) n Ωs → ℕ → (Site L → ℝ) → Matrix (Site L) (Site L) ℂ),
        (∀ i, i ≤ n → ∀ z : GridSpace (Site L) n Ωs → Site L → ℝ, Measurable z → ∀ a b,
          Measurable fun ω => F ω i (z ω) a b) →
        (∀ i, i ≤ n → ∀ ω ∈ A, ∀ a b,
          DifferentiableAt ℝ (fun Z => F ω i Z a b) (gridX g γ i ω)) →
        MeasurableSet (A ∩ {ω | opNorm (gridPrimitive g γ (F ω) ω k₁ k₂) ≤ tol}) := by
      intro F hF hd
      simp only [tsEventMeas_grid_eq]
      exact tsEventMeas_reg_set g γ tol k₁ k₂ h.2.1 hA (fun _ _ => True) F
        (fun i _ => by simpa using hA) (fun i hi => hF i (hi.le.trans h.2.1))
        (fun i hi ω hω _ => hd i (hi.le.trans h.2.1) ω hω)
    have h1 := hgrid (fun ω i Z => diagonal fun a =>
        localRoot E γ ρ (gridTime g i) (ν i ω) Z a / ((ν i ω a).im : ℂ))
      (fun i hi z hz a b => by
        have hloc : Measurable fun ω => localRoot E γ ρ (gridTime g i) (ν i ω) (z ω) :=
          cleanMeas_root E γ ρ (gridTime g i) hz (hnode i hi).2.1
        simp only [Matrix.diagonal_apply]
        by_cases hab : a = b
        · simp only [hab, ite_true]
          exact ((measurable_pi_apply b).comp hloc).div (Complex.measurable_ofReal.comp
            (Complex.measurable_im.comp ((measurable_pi_apply b).comp (hnode i hi).2.1)))
        · simp only [hab, ite_false]
          exact measurable_const)
      (fun i hi ω hω a b => by
        simp only [Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab
          simp only [ite_true, cleanMeas_localRoot (u := u) hY.ne', div_eq_mul_inv]
          exact ((hdiff ω hω i hi _ (Or.inl hνmem) a a).const_mul _).mul_const _
        · simp only [hab, ite_false]
          exact differentiableAt_const _)
    have h2 := hgrid (fun ω i Z => analyticQ (fieldPencil (respHam Z) E (remVar γ (gridTime g i))
          (localRoot E γ ρ (gridTime g i) (ν i ω) Z))⁻¹ (remVar γ (gridTime g i)))
      (fun i hi z hz a b => by
        have h := (tsEvent_Q (hdZ i hi z hz)).eval_matrix (i := a) (j := b)
        simpa only [cleanMeas_Qedge hY.ne'] using h)
      (fun i hi ω hω a b => by
        have h := hdiff ω hω i hi _ (Or.inr hQmem) a b
        simpa only [comparisonNode_fn, localRoot, cleanMeas_Qedge hY.ne'] using h)
    have h3 := hgrid (fun ω i Z => of fun a b => ((remVar γ (gridTime g i) *
          ‖(fieldPencil (respHam Z) E (remVar γ (gridTime g i))
            (localRoot E γ ρ (gridTime g i) (ν i ω) Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ))
      (fun i hi z hz a b => by
        have h := (cleanMeas_obs (jmax := jmax) (Or.inr hNmem) (hdZ i hi z hz)).eval_matrix
          (i := a) (j := b)
        simpa only [cleanMeas_pNat hY, of_apply] using h)
      (fun i hi ω hω a b => by
        have h := hdiff ω hω i hi _ (Or.inr hNmem) a b
        simpa only [comparisonNode_fn, localRoot, cleanMeas_pNat hY, of_apply] using h)
    have e : A ∩ {ω | LatePrimTests E γ ρ tol m g ω k₁ k₂} =
        (A ∩ {ω | opNorm (gridPrimitive g γ (fun i Z => diagonal fun a =>
          localRoot E γ ρ (gridTime g i) (ν i ω) Z a / ((ν i ω a).im : ℂ)) ω k₁ k₂) ≤ tol}) ∩
        (A ∩ {ω | opNorm (gridPrimitive g γ (fun i Z => analyticQ (fieldPencil (respHam Z) E
          (remVar γ (gridTime g i)) (localRoot E γ ρ (gridTime g i) (ν i ω) Z))⁻¹
          (remVar γ (gridTime g i))) ω k₁ k₂) ≤ tol}) ∩
        (A ∩ {ω | opNorm (gridPrimitive g γ (fun i Z => of fun a b =>
          ((remVar γ (gridTime g i) * ‖(fieldPencil (respHam Z) E (remVar γ (gridTime g i))
            (localRoot E γ ρ (gridTime g i) (ν i ω) Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ))
          ω k₁ k₂) ≤ tol}) := by
      ext ω
      simp only [LatePrimTests, Set.mem_inter_iff, Set.mem_ofPred_eq, hνdef]
      tauto
    rw [e]
    exact (h1.inter h2).inter h3
  -- the widths and the spatial bounds at the last node
  have hposA : ∀ ω ∈ A, TsEvent_Pos (edgeDk E u γ ρ m g ω n) := fun ω hω =>
    hpos n le_rfl ω (hω n le_rfl).1
  have hwidth := tsEvent_width_meas (hdat n le_rfl) hA hposA u 𝔟 Ca ϑ
  have hwidth5 := tsEventMeas_width5_meas (hdat n le_rfl) Ca
  have hsp := tsEvent_spatial_meas (hdat n le_rfl) hA hposA aS bS (𝔟 ^ dExp) Csp
    (Fam.finite_toSet)
  have e : EdgeGood (Ωs := Ωs) E u γ 𝔟 c ρ Ca ϑ aS bS Csp jmax m g (Fam : Set (Site L → ℝ)) =
      (A ∩ startTests E u γ 𝔟 ρ jmax m g) ∩ cleanTests E u γ 𝔟 c ρ jmax m g ∩
      {ω | ∀ k : ℕ, k ≤ n → s₀ / 2 ≤ gridTime g k →
        SmoothSplit (edgeDk E u γ ρ m g ω k) Ca (𝔟 ^ (-(dExp / 4000)))} ∩
      (A ∩ {ω | ∀ k₁ k₂ : ℕ, (k₁ ≤ k₂ ∧ k₂ ≤ n ∧ s₀ / 2 ≤ gridTime g k₁) →
        ω ∈ {ω | LatePrimTests E γ ρ tol m g ω k₁ k₂}}) ∩
      (A ∩ {ω |
        (∀ x, ‖((edgeDk E u γ ρ m g ω n).Qd *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-ϑ)) ∧
          MixLe (edgeDk E u γ ρ m g ω n).mass (edgeDk E u γ ρ m g ω n).C (u ^ (0.334 : ℝ)) ∧
          (∀ w : ℝ, 1 ≤ w → MixLe (edgeDk E u γ ρ m g ω n).mass
            (passiveN (edgeDk E u γ ρ m g ω n).C w) (u ^ (0.445 : ℝ))) ∧
          ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN (edgeDk E u γ ρ m g ω n).C w x x).re /
            ((edgeDk E u γ ρ m g ω n).m * (edgeDk E u γ ρ m g ω n).mass x) ≤ Ca}) ∩
      {ω | ∀ x, (cfc (fun t : ℝ => t ^ (0.51 : ℝ)) ((edgeDk E u γ ρ m g ω n).Cᴴ *
        (edgeDk E u γ ρ m g ω n).C) x x).re ≤
          Ca * (edgeDk E u γ ρ m g ω n).m * (edgeDk E u γ ρ m g ω n).mass x} ∩
      (A ∩ {ω | SpatialFirst (edgeDk E u γ ρ m g ω n) (Fam : Set (Site L → ℝ)) aS bS
        (𝔟 ^ dExp) Csp}) := by
    ext ω
    constructor
    · rintro ⟨⟨hst, hcl⟩, hat', hsm', hlp, ⟨w1, w2, w3, w4, w5⟩, hspa⟩
      have hAω : ω ∈ A := hat'
      exact ⟨⟨⟨⟨⟨⟨⟨hAω, hst⟩, hcl⟩, hsm'⟩, hAω, fun k₁ k₂ h => hlp k₁ k₂ h.1 h.2.1 h.2.2⟩,
        hAω, w1, w2, w3, w4⟩, w5⟩, hAω, hspa⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨hAω, hst⟩, hcl⟩, hsm'⟩, -, hlp⟩, -, w1, w2, w3, w4⟩, w5⟩, -, hspa⟩
      exact ⟨⟨hst, hcl⟩, hAω, hsm', fun k₁ k₂ a b c' => hlp k₁ k₂ ⟨a, b, c'⟩,
        ⟨w1, w2, w3, w4, w5⟩, hspa⟩
  rw [e]
  exact (((((hstart.inter hclean).inter hsm).inter hlate).inter hwidth).inter hwidth5).inter hsp

end AndersonEdge
