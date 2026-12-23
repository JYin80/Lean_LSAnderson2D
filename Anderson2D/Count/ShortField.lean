module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs
public import Anderson2D.Count.DensityDefs
public import Anderson2D.PathWarm.TsClean
public import Anderson2D.Evol.Prop7Final
public import Anderson2D.Free.Central

/-!
# The short field on the whole bulk

(48.3) [win:short] from Propositions 7 [cl:out] and 15 [ts:clean], §48.1 [win:mass].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

open Anderson2D.Grid

/-! ### The good set is closed -/

/-- The pencil `H − E − β[f]` is invertible when `β > 0` and `Im f > 0`, since `H` is Hermitian. -/
private theorem shortFieldAux_det {N : ℕ} [NeZero N] (M E : ℝ) {β : ℝ} (hβ : 0 < β)
    (ω : Site N → ℝ) {f : Site N → ℂ} (hf : ∀ x, 0 < (f x).im) :
    IsUnit (hamiltonian M ω - (E : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) -
      (β : ℂ) • Matrix.diagonal f).det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hv
  have him := congrArg (fun u => (star v ⬝ᵥ u).im) hv
  have hH := (hamiltonian_isHermitian M ω).im_star_dotProduct_mulVec_self v
  have hn : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow]
  have hd : (star v ⬝ᵥ (Matrix.diagonal f *ᵥ v)).im = ∑ i, (f i).im * ‖v i‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (starRingEnd ℂ) (v i) * (f i * v i) = f i * ((starRingEnd ℂ) (v i) * v i) by ring,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_mul_ofReal]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_im, Complex.im_ofReal_mul,
    dotProduct_zero, Complex.zero_im, hn, hd, Complex.ofReal_im, mul_zero, sub_zero] at him
  have hH' : (star v ⬝ᵥ (hamiltonian M ω *ᵥ v)).im = 0 := hH
  rw [hH', zero_sub, neg_eq_zero] at him
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have hpos : 0 < ∑ i, (f i).im * ‖v i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hf i).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hf i) (pow_pos (norm_pos_iff.mpr hi) 2)⟩
  exact (mul_pos hβ hpos).ne' him

/-- The factor `h(E)` is at least `1`. -/
private theorem shortFieldAux_one_le_height (M E : ℝ) : 1 ≤ height M E := by
  unfold height
  linarith [le_max_right (Real.log (1 / (|E| + M⁻¹))) 0]

/-- The set of potentials with (48.3) [win:short] is closed, hence Borel: it is the projection of
a closed set of pairs `(ω, f)` along the compact set of fields with `c₀h ≤ Im f_x`,
`|f_x| ≤ C₀h`. -/
private theorem shortFieldAux_measurableSet (N : ℕ) [NeZero N] {M E t c₀ : ℝ} (C₀ : ℝ)
    (hM : 0 < M) (ht : 0 < t) (hc₀ : 0 < c₀) :
    MeasurableSet {ω : Site N → ℝ | shortField_good N M E t c₀ C₀ ω} := by
  have hβ : 0 < t / M := div_pos ht hM
  have hh : 0 < c₀ * height M E :=
    mul_pos hc₀ (lt_of_lt_of_le one_pos (shortFieldAux_one_le_height M E))
  obtain ⟨D, hD⟩ : ∃ D : Set ℂ,
      D = {z : ℂ | c₀ * height M E ≤ z.im} ∩ Metric.closedBall 0 (C₀ * height M E) := ⟨_, rfl⟩
  have hDc : IsCompact D := hD ▸ (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨K, hK⟩ : ∃ K : Set (Site N → ℂ), K = Set.univ.pi fun _ => D := ⟨_, rfl⟩
  have hKc : IsCompact K := hK ▸ isCompact_univ_pi fun _ => hDc
  have hmem : ∀ f : Site N → ℂ, f ∈ K ↔
      ∀ x, c₀ * height M E ≤ (f x).im ∧ ‖f x‖ ≤ C₀ * height M E := by
    intro f
    simp [hK, hD, Set.mem_pi]
  have hcs : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  obtain ⟨Pn, hPn⟩ : ∃ Pn : (Site N → ℝ) × K → Matrix (Site N) (Site N) ℂ,
      Pn = fun q => hamiltonian M q.1 - (E : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) -
        ((t / M : ℝ) : ℂ) • Matrix.diagonal q.2.val := ⟨_, rfl⟩
  have hPc : Continuous Pn := by
    rw [hPn]
    have h1 : Continuous fun q : (Site N → ℝ) × K => hamiltonian M q.1 := by
      unfold hamiltonian
      refine continuous_const.add (Continuous.matrix_diagonal ?_)
      fun_prop
    have h2 : Continuous fun q : (Site N → ℝ) × K => Matrix.diagonal q.2.val :=
      Continuous.matrix_diagonal (by fun_prop)
    exact (h1.sub continuous_const).sub (h2.const_smul ((t / M : ℝ) : ℂ))
  have hcl : IsClosed {q : (Site N → ℝ) × K |
      ∀ x, q.2.val x * (Pn q).det = (Pn q).adjugate x x} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_eq ?_ ?_
    · exact ((continuous_apply x).comp (continuous_subtypeVal.comp continuous_snd)).mul
        hPc.matrix_det
    · exact hPc.matrix_adjugate.matrix_elem x x
  have himg := isClosedMap_fst_of_compactSpace _ hcl
  convert himg.measurableSet using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨f, F, hF, hfF, hb⟩
    refine ⟨⟨f, (hmem f).2 hb⟩, fun x => ?_⟩
    have hP : Pn (ω, ⟨f, (hmem f).2 hb⟩) * F = 1 := by rw [hPn]; exact hF
    have hdet := (Matrix.isUnit_det_of_right_inverse hP).ne_zero
    change f x * _ = _
    rw [hfF x, ← Matrix.inv_eq_right_inv hP, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv', mul_right_comm, inv_mul_cancel₀ hdet, one_mul]
  · rintro ⟨⟨f, hf⟩, hx⟩
    have hb := (hmem f).1 hf
    have hu : IsUnit (Pn (ω, ⟨f, hf⟩)).det := by
      rw [hPn]
      exact shortFieldAux_det M E hβ ω fun x => hh.trans_le (hb x).1
    refine ⟨f, (Pn (ω, ⟨f, hf⟩))⁻¹, ?_, fun x => ?_, hb⟩
    · have h := Matrix.mul_nonsing_inv _ hu
      rw [hPn] at h ⊢
      exact h
    · rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        eq_inv_mul_iff_mul_eq₀ hu.ne_zero, mul_comm]
      exact hx x

/-! ### The physical law at the elapsed time `log((1 + t)/t)` -/

/-- `(1 + t)/M · e^{−s_t} = t/M` at `s_t = log((1 + t)/t)`. -/
private theorem shortFieldAux_remVar {M t : ℝ} (hM : 0 < M) (ht : 0 < t) :
    remVar (1 / (M / (1 + t))) (Real.log ((1 + t) / t)) = t / M := by
  have h1 : 0 < 1 + t := by linarith
  rw [remVar, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

section Grid

variable {N : ℕ} [NeZero N] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- At the node `s_t = log((1 + t)/t)` of a run of total variance `(1 + t)/M` the potential
multiplied by `√M` has the law of i.i.d. standard Gaussian coordinates. -/
private theorem shortFieldAux_law (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (k : Fin (n + 1)) {M t : ℝ} (hM : 0 < M) (ht : 0 < t)
    (hk : g.time k = Real.log ((1 + t) / t)) :
    Measurable (fun (ω : GridSpace (Site N) n Ωs) (x : Site N) =>
      Real.sqrt M * gridX g (1 / (M / (1 + t))) k ω x) ∧
    (gridMeasure P).map (fun (ω : GridSpace (Site N) n Ωs) (x : Site N) =>
      Real.sqrt M * gridX g (1 / (M / (1 + t))) k ω x) = noiseLaw N := by
  have h1t : 0 < 1 + t := by linarith
  have hγ : 0 < 1 / (M / (1 + t)) := by positivity
  have hm : Measurable (gridX (ι := Site N) (Ωs := Ωs) g (1 / (M / (1 + t))) k) := by
    refine measurable_pi_iff.mpr fun x => ?_
    unfold gridX
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · fun_prop
    · exact measurable_const
  have hs : Measurable fun (v : Site N → ℝ) (x : Site N) => Real.sqrt M * v x := by fun_prop
  refine ⟨hs.comp hm, ?_⟩
  have hlaw := gridX_law (ι := Site N) P g hγ k
  rw [hk, shortFieldAux_remVar hM ht] at hlaw
  have hv : 1 / (M / (1 + t)) - t / M = 1 / M := by
    field_simp
    ring
  rw [hv] at hlaw
  have hc : (fun (ω : GridSpace (Site N) n Ωs) (x : Site N) =>
      Real.sqrt M * gridX g (1 / (M / (1 + t))) k ω x) =
      (fun (v : Site N → ℝ) (x : Site N) => Real.sqrt M * v x) ∘
        gridX g (1 / (M / (1 + t))) k := rfl
  rw [hc, ← Measure.map_map hs hm, hlaw]
  have h := Measure.pi_map_pi (μ := fun _ : Site N => gaussianReal 0 (1 / M).toNNReal)
    (f := fun _ v => Real.sqrt M * v) fun _ => by fun_prop
  refine h.trans ?_
  unfold noiseLaw
  refine congrArg Measure.pi (funext fun _ => ?_)
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  refine NNReal.coe_injective ?_
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity), Real.sq_sqrt hM.le,
    NNReal.coe_one, mul_one_div_cancel hM.ne']

/-- A set of runs of probability at least `1 − ε` on which (48.3) [win:short] holds at the node
`s_t` bounds the probability of its failure under the physical law by `ε`. -/
private theorem shortFieldAux_transfer (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k : Fin (n + 1)) {M E t c₀ C₀ ε : ℝ}
    (hM : 0 < M) (ht : 0 < t) (hc₀ : 0 < c₀) (hk : g.time k = Real.log ((1 + t) / t))
    {S : Set (GridSpace (Site N) n Ωs)} (hS : 1 - ε ≤ (gridMeasure P).real S)
    (hgood : ∀ ω ∈ S, shortField_good N M E t c₀ C₀
      fun x => Real.sqrt M * gridX g (1 / (M / (1 + t))) k ω x) :
    noiseLaw N {ω | ¬ shortField_good N M E t c₀ C₀ ω} ≤ ENNReal.ofReal ε := by
  have hG : IsProbabilityMeasure (stdGauss (Site N)) := by unfold stdGauss; infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site N) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨hΦ, hlaw⟩ := shortFieldAux_law (N := N) P g k hM ht hk
  have hA := shortFieldAux_measurableSet N (E := E) C₀ hM ht hc₀
  have hB : {ω : Site N → ℝ | ¬ shortField_good N M E t c₀ C₀ ω} =
      {ω | shortField_good N M E t c₀ C₀ ω}ᶜ := rfl
  rw [hB, ← hlaw, Measure.map_apply hΦ hA.compl, Set.preimage_compl, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [probReal_compl_eq_one_sub (hΦ hA)]
  have hsub : (gridMeasure P).real S ≤ (gridMeasure P).real
      ((fun (ω : GridSpace (Site N) n Ωs) (x : Site N) =>
        Real.sqrt M * gridX g (1 / (M / (1 + t))) k ω x) ⁻¹'
          {ω | shortField_good N M E t c₀ C₀ ω}) := measureReal_mono fun ω hω => hgood ω hω
  linarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The node time on `ℕ` at a node of the grid. -/
private theorem shortFieldAux_gridTime (g : GridNodes n) (k : Fin (n + 1)) :
    gridTime g (k : ℕ) = g.time k := by
  unfold gridTime
  congr 1
  exact Fin.ext (min_eq_left (Nat.lt_succ_iff.1 k.isLt))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- (48.3) [win:short] at the node `s_t`: a positive root within `Y/2` of the free root `m`,
`Y = Im m ≍ h(E)`, `|m| ≲ h(E)`. -/
private theorem shortFieldAux_node (g : GridNodes n) (k : Fin (n + 1)) {M E t c₀ C₀ ρ : ℝ} {m : ℂ}
    (ω : GridSpace (Site N) n Ωs) (hM : 0 < M) (ht : 0 < t)
    (hk : g.time k = Real.log ((1 + t) / t)) (hY : 0 < m.im)
    (hsome : (Evol.rootPath E (1 / (M / (1 + t))) ρ m g ω k).isSome)
    (hfield : Evol.supNorm (fun x => (Evol.clData E (1 / (M / (1 + t))) m.im
      (gridX g (1 / (M / (1 + t))) k ω, gridTime g k)
        ((Evol.rootPath E (1 / (M / (1 + t))) ρ m g ω k).getD 0)).ν x - m / (m.im : ℂ)) ≤ 1 / 2)
    (hlo : c₀ * height M E ≤ m.im / 2) (hhi : ‖m‖ + m.im / 2 ≤ C₀ * height M E) :
    shortField_good N M E t c₀ C₀ fun x => Real.sqrt M * gridX g (1 / (M / (1 + t))) k ω x := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
  rw [hν] at hfield
  have hroot := Evol.typicalImproveSteps_rootPath_root E _ ρ m g ω k hν
  rw [shortFieldAux_gridTime, hk, shortFieldAux_remVar hM ht] at hroot
  obtain ⟨hdet, hdiag, -⟩ := hroot
  have hH : hamiltonian M (fun x => Real.sqrt M * gridX g (1 / (M / (1 + t))) k ω x) =
      respHam (gridX g (1 / (M / (1 + t))) k ω) := by
    unfold hamiltonian respHam
    have hq : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
    simp only [mul_div_cancel_left₀ _ hq]
  have hx : ∀ x, ‖ν x - m‖ ≤ m.im / 2 := by
    intro x
    have h := (Evol.typicalImproveSteps_supEntry _ x).trans hfield
    simp only [Evol.clData, Option.getD_some] at h
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
      div_le_iff₀ hY] at h
    linarith
  refine ⟨ν, (fieldPencil (respHam (gridX g (1 / (M / (1 + t))) k ω)) E (t / M) ν)⁻¹, ?_,
    hdiag, fun x => ⟨?_, ?_⟩⟩
  · rw [hH]
    exact Matrix.mul_nonsing_inv _ hdet
  · have h := (Complex.abs_im_le_norm (ν x - m)).trans (hx x)
    rw [Complex.sub_im, abs_le] at h
    linarith [h.1]
  · have h := norm_add_le (ν x - m) m
    rw [sub_add_cancel] at h
    linarith [hx x]

end Grid

/-! ### Grids, sizes and heights -/

/-- For `0 < s < S` and every polynomial mesh condition there is a grid on `[0, S]` with `s` among
its nodes. -/
private theorem shortFieldAux_grid {s S V : ℝ} (hs : 0 < s) (hS : s < S) (hV : 0 < V) (Ag : ℝ) :
    ∃ (n : ℕ) (g : GridNodes n) (k : Fin (n + 1)), g.time k = s ∧ g.time (Fin.last n) = S ∧
      g.MeshCond V Ag := by
  have hVA : 0 < V ^ (-Ag) := Real.rpow_pos_of_pos hV _
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (S / V ^ (-Ag)))
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  have hstep : S / n ≤ V ^ (-Ag) := by
    rw [div_le_iff₀ hn0, mul_comm, ← div_le_iff₀ hVA]
    exact (le_max_right _ _).trans hn
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ,
      T = fun j => s / n * (min j n : ℕ) + (S - s) / n * (j - n : ℕ) := ⟨_, rfl⟩
  have hsn : 0 < s / n := div_pos hs hn0
  have hSn : 0 < (S - s) / n := div_pos (by linarith) hn0
  have hsucc : ∀ j, T j < T (j + 1) ∧ T (j + 1) - T j ≤ V ^ (-Ag) := by
    intro j
    rcases lt_or_ge j n with h | h
    · have e : T (j + 1) - T j = s / n := by
        simp only [hT, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h),
          Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt h)]
        push_cast
        ring
      have h2 : s / n ≤ S / n := by gcongr
      exact ⟨by linarith, by linarith⟩
    · have e : T (j + 1) - T j = (S - s) / n := by
        simp only [hT, min_eq_right h, min_eq_right (h.trans (Nat.le_succ j)),
          Nat.sub_add_comm h]
        push_cast
        ring
      have h2 : (S - s) / n ≤ S / n := by
        gcongr
        linarith
      exact ⟨by linarith, by linarith⟩
  refine ⟨n + n, ⟨fun k => T k, by simp [hT], fun a b hab => ?_⟩, ⟨n, by omega⟩, ?_, ?_, ?_⟩
  · exact strictMono_nat_of_lt_succ (fun j => (hsucc j).1) hab
  · change T n = s
    simp only [hT, min_self, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    field_simp
  · change T (n + n) = S
    simp only [hT, min_eq_right (Nat.le_add_left n n), Nat.add_sub_cancel]
    field_simp
    ring
  · refine Real.iSup_le (fun k => ?_) hVA.le
    simp only [Fin.val_succ, Fin.val_castSucc]
    exact (hsucc k).2

/-- The size conditions of §48.1 [win:mass] at `M' = M/(1 + t)`, for `M` large after `t, δ`: the
time `s_t` precedes `10⁻¹⁰ log M'`, and the side `N` is even with `(M')⁷ ≤ N ≤ (M')²⁰¹`. -/
private theorem shortFieldAux_sizes (R : ℝ) {t δ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hδ : 0 < δ) :
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → 0 < M ∧ R ≤ M / (1 + t) ∧ 16 ≤ M / (1 + t) ∧
      M / (1 + t) ≤ M ∧ M ≤ 2 * (M / (1 + t)) ∧ (M / (1 + t)) ^ (-(1 : ℝ)) ≤ δ ∧
      Real.log ((1 + t) / t) < 1e-10 * Real.log (M / (1 + t)) ∧ Even (compSide M) ∧
      (M / (1 + t)) ^ 7 ≤ (compSide M : ℝ) ∧
      (compSide M : ℝ) ≤ (M / (1 + t)) ^ (201 : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 20 * 2 ^ 200 := ⟨_, rfl⟩
  have hK4 : 16 ≤ K := by rw [hK]; norm_num
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.log ((1 + t) / t) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max (max R K) (max (1 / δ) (Real.exp (1e10 * s + 1))) := ⟨_, rfl⟩
  have hle := hA.symm.le
  simp only [max_le_iff] at hle
  obtain ⟨⟨hRA, hKA⟩, hδA, hsA⟩ := hle
  refine ⟨2 * A, by linarith, fun M hM => ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = M / (1 + t) := ⟨_, rfl⟩
  have hMμ : M = μ * (1 + t) := by rw [hμ]; field_simp
  rw [← hμ, ← hs]
  have hμ0 : 0 < μ := hμ ▸ div_pos hM0 h1t
  have hM2 : M ≤ 2 * μ := by rw [hMμ]; nlinarith
  have hμM : μ ≤ M := by rw [hMμ]; nlinarith
  have hAμ : A ≤ μ := by linarith
  have hμ4 : 16 ≤ μ := by linarith
  have hμ1 : 1 ≤ μ := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hc1 : M ^ 200 ≤ (⌈M ^ 200⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈M ^ 200⌉₊ : ℝ) < M ^ 200 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM200 : 1 ≤ M ^ 200 := one_le_pow₀ hM1
  have hN : (compSide M : ℝ) = 10 * (⌈M ^ 200⌉₊ : ℝ) := by
    unfold compSide
    push_cast
    rfl
  refine ⟨hM0, by linarith, hμ4, hμM, hM2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_neg_one, inv_le_comm₀ hμ0 hδ, ← one_div]
    linarith
  · have h := Real.log_le_log (Real.exp_pos _) (hsA.trans hAμ)
    rw [Real.log_exp] at h
    norm_num at h ⊢
    linarith
  · unfold compSide
    exact ⟨5 * ⌈M ^ 200⌉₊, by ring⟩
  · have h1 : μ ^ 7 ≤ μ ^ 200 := pow_le_pow_right₀ hμ1 (by norm_num)
    have h2 : μ ^ 200 ≤ M ^ 200 := pow_le_pow_left₀ hμ0.le hμM 200
    rw [hN]
    linarith
  · have h1 : M ^ 200 ≤ 2 ^ 200 * μ ^ 200 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hM0.le hM2 200
    have e : μ ^ (201 : ℝ) = μ * μ ^ 200 := by
      rw [show (201 : ℝ) = ((200 + 1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ']
    have h2 : K * μ ^ 200 ≤ μ * μ ^ 200 :=
      mul_le_mul_of_nonneg_right (hKA.trans hAμ) (by positivity)
    rw [e, hN]
    refine le_trans ?_ h2
    rw [hK, mul_assoc]
    linarith

/-- The two versions of `h(E)`, at `M' = M/(1 + t)` and at `M`, differ by a factor at most `2`. -/
private theorem shortFieldAux_heights {μ M : ℝ} (hμ : 0 < μ) (h1 : μ ≤ M) (h2 : M ≤ 2 * μ)
    (E : ℝ) :
    PathWarm.heightFn μ E ≤ height M E ∧ height M E ≤ 2 * PathWarm.heightFn μ E := by
  have hM : 0 < M := by linarith
  have hE := abs_nonneg E
  have hi1 : M⁻¹ ≤ 1 / μ := by rw [one_div]; exact inv_anti₀ hμ h1
  have hi2 : 1 / μ ≤ 2 * M⁻¹ := by
    rw [div_le_iff₀ hμ, mul_comm, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hM]
    linarith
  have hM' : 0 < M⁻¹ := inv_pos.2 hM
  have hr : 0 < |E| + M⁻¹ := by linarith
  have hr' : 0 < |E| + 1 / μ := by linarith
  have l1 : Real.log (1 / (|E| + 1 / μ)) ≤ Real.log (1 / (|E| + M⁻¹)) := by
    refine Real.log_le_log (by positivity) (one_div_le_one_div_of_le hr (by linarith))
  have l2 : Real.log (1 / (|E| + M⁻¹)) ≤ 1 + Real.log (1 / (|E| + 1 / μ)) := by
    have h3 : 1 / (|E| + M⁻¹) ≤ 2 * (1 / (|E| + 1 / μ)) := by
      rw [mul_one_div, div_le_div_iff₀ hr hr']
      linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul two_ne_zero (by positivity)] at h4
    linarith [Real.log_two_lt_d9]
  unfold PathWarm.heightFn height
  have m1 := le_max_left 0 (Real.log (1 / (|E| + 1 / μ)))
  have m2 := le_max_right 0 (Real.log (1 / (|E| + 1 / μ)))
  constructor
  · rw [max_comm 0]
    exact add_le_add le_rfl (max_le_max l1 le_rfl)
  · have : max (Real.log (1 / (|E| + M⁻¹))) 0 ≤
        1 + max 0 (Real.log (1 / (|E| + 1 / μ))) := max_le (by linarith) (by linarith)
    linarith

/-- The torus distance to a fixed site is a nonnegative `1`-Lipschitz function. -/
private theorem shortFieldAux_lipOne {N : ℕ} [NeZero N] (x : Site N) :
    Stage.LipOne (fun z => (torusDist x z : ℝ)) := by
  have hc : ∀ u v : ZMod N, cyclicDist u v = (u - v).valMinAbs.natAbs := by
    intro u v
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub u v, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have htri : ∀ u v w : ZMod N, cyclicDist u w ≤ cyclicDist u v + cyclicDist v w := by
    intro u v w
    rw [hc, hc, hc, show u - w = (u - v) + (v - w) by ring]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have hcomm : ∀ q r : Site N, torusDist q r = torusDist r q := fun q r => by
    simp only [torusDist, cyclicDist, min_comm]
  have htri' : ∀ q r t : Site N, torusDist q t ≤ torusDist q r + torusDist r t := by
    intro q r t
    have h1 := htri q.1 r.1 t.1
    have h2 := htri q.2 r.2 t.2
    simp only [torusDist]
    omega
  refine ⟨fun z => Nat.cast_nonneg _, fun a b => ?_⟩
  have h1 := htri' x a b
  have h2 := htri' x b a
  rw [hcomm b a] at h2
  have h1' : (torusDist x b : ℝ) ≤ torusDist x a + torusDist a b := by exact_mod_cast h1
  have h2' : (torusDist x a : ℝ) ≤ torusDist x b + torusDist a b := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- The size of the free root on `|E| ≤ 𝔪^{−.003}` from Lemma 2 [fr:root]: for `𝔪` large,
`Y ≥ Y₀`, `h/32 ≤ Y` and `|m| + Y/2 ≤ 2h`, for every `h` with `h' ≤ h ≤ 2h'`, `h' = h(E)` at
size `𝔪`. -/
private theorem shortFieldAux_root (Y₀ : ℝ) {μ E h : ℝ} {m : ℂ} (hμ : 16 ≤ μ)
    (hμY : Real.exp (10000 * |Y₀| + 1000) ≤ μ) (hE : |E| ≤ μ ^ (-(0.003 : ℝ)))
    (h1 : PathWarm.heightFn μ E ≤ h) (h2 : h ≤ 2 * PathWarm.heightFn μ E)
    (hm : |2 * Real.pi * m.im - Free.freeHeight E (1 / μ)| ≤ 1 / 2 * Free.freeHeight E (1 / μ))
    (hre : |((E : ℂ) + ((1 / μ : ℝ) : ℂ) * m).re - E| ≤ 1 / μ / 2) :
    Y₀ ≤ m.im ∧ 0 < m.im ∧ 1 / 64 * h ≤ m.im / 2 ∧ ‖m‖ + m.im / 2 ≤ 2 * h := by
  have hμ0 : 0 < μ := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hμY
  rw [Real.log_exp] at hlog
  have hY₀ := le_abs_self Y₀
  have hY₀' := abs_nonneg Y₀
  have hE0 := abs_nonneg E
  have hr' : 0 < |E| + 1 / μ := by positivity
  have hp : 0 < μ ^ (-(0.003 : ℝ)) := Real.rpow_pos_of_pos hμ0 _
  have hr2 : |E| + 1 / μ ≤ 2 * μ ^ (-(0.003 : ℝ)) := by
    have : 1 / μ ≤ μ ^ (-(0.003 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log (1 / (|E| + 1 / μ)) := ⟨_, rfl⟩
  have hu1 : 0.003 * Real.log μ - 1 ≤ u := by
    have h3 := Real.log_le_log hr' hr2
    rw [Real.log_mul two_ne_zero hp.ne', Real.log_rpow hμ0] at h3
    rw [hu, one_div, Real.log_inv]
    linarith [Real.log_two_lt_d9]
  have hu0 : 0 ≤ u := by linarith
  have hh' : PathWarm.heightFn μ E = 1 + u := by
    unfold PathWarm.heightFn
    rw [← hu, max_eq_right hu0]
  have hF : Free.freeHeight E (1 / μ) = 4 * Real.log 2 + u := by
    unfold Free.freeHeight
    rw [hu, div_eq_mul_one_div, Real.log_mul (by norm_num) (by positivity),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [hh'] at h1 h2
  rw [hF, abs_le] at hm
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hpi4 := Real.pi_le_four
  have hpi3 := Real.pi_gt_three
  have hY : 0 < m.im := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * Real.pi) (not_lt.1 hn)
    linarith [hm.1]
  have hY8 : 2 * Real.pi * m.im ≤ 8 * m.im := by nlinarith
  have hY6 : 6 * m.im ≤ 2 * Real.pi * m.im := by nlinarith
  have hre' : |m.re| ≤ 1 / 2 := by
    have e : ((E : ℂ) + ((1 / μ : ℝ) : ℂ) * m).re - E = 1 / μ * m.re := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
      ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / μ), div_eq_mul_one_div (1 / μ) 2] at hre
    exact le_of_mul_le_mul_left hre (by positivity)
  have hn : ‖m‖ ≤ 1 / 2 + m.im := by
    refine (Complex.norm_le_abs_re_add_abs_im m).trans ?_
    rw [abs_of_pos hY]
    linarith
  obtain ⟨hm1, hm2⟩ := hm
  refine ⟨by linarith, hY, by linarith, by linarith⟩

/-! ### The two ranges of energies -/

/-- (48.3) [win:short] for `|E| ≤ (M')^{-.003}`, `M' = M/(1+t)`, from Proposition 7 [cl:out] and
Lemma 2 [fr:root]. -/
theorem shortField_central : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
    shortField_on (fun M t => {E | |E| ≤ (M / (1 + t)) ^ (-(0.003 : ℝ))}) c₀ C₀ := by
  obtain ⟨cg, Cg, 𝔪g, hcg, hCg, hgap⟩ := Stage.freeGapRange_window
  obtain ⟨𝔪r, hroot⟩ := Free.freeRoot_central 0.003 (by norm_num) (1 / 2) (by norm_num)
  obtain ⟨Ca, Bs, -, -, hcl⟩ := Evol.cl_out' 0.003 cg Cg (by norm_num) hcg hCg
  obtain ⟨Cs, Ag, 𝔪₀, hCs, hcl⟩ :=
    hcl 201 1 1 19 (by norm_num) one_pos le_rfl le_rfl
  -- the scaled field is within `1/2` of `m/Y` once `Y ≥ Y₀`
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : ℝ, ∀ y : ℝ, Y₀ ≤ y → Cs * y ^ (-(0.15 : ℝ)) ≤ 1 / 2 := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.15)).const_mul Cs
    rw [mul_zero] at h1
    obtain ⟨B, hB⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 2)))
    exact ⟨B, fun y hy => (hB y hy).le⟩
  refine ⟨1 / 64, 2, by norm_num, by norm_num, fun t δ ht ht1 hδ => ?_⟩
  obtain ⟨M₀, hM₀, hsz⟩ := shortFieldAux_sizes
    (max (max 𝔪g 𝔪r) (max 𝔪₀ (Real.exp (10000 * |Y₀| + 1000)))) ht ht1 hδ
  refine ⟨M₀, hM₀, fun M hM E hE N _ hN => ?_⟩
  obtain ⟨hM0, hR, hμ4, hμM, hM2, hpδ, hst, hev, hN7, hN201⟩ := hsz M hM
  rw [← hN] at hev hN7 hN201
  simp only [max_le_iff] at hR
  obtain ⟨⟨hRg, hRr⟩, hR0, hRY⟩ := hR
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = M / (1 + t) := ⟨_, rfl⟩
  have hE' : |E| ≤ μ ^ (-(0.003 : ℝ)) := hμ ▸ hE
  rw [← hμ] at hRg hRr hR0 hRY hμ4 hμM hM2 hpδ hst hN7 hN201
  have hμ0 : 0 < μ := by linarith
  have hN4 : μ ^ 4 ≤ (N : ℝ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hN7
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN7
  obtain ⟨⟨m, hm, -⟩, hsize⟩ := hroot μ hRr N hN4 E hE'
  obtain ⟨-, hs1, hs2, -⟩ := hsize m hm
  obtain ⟨hh1, hh2⟩ := shortFieldAux_heights hμ0 hμM hM2 E
  obtain ⟨hYY, hY, hlo, hhi⟩ := shortFieldAux_root Y₀ hμ4 hRY hE' hh1 hh2 hs1 hs2
  have hst0 : 0 < Real.log ((1 + t) / t) :=
    Real.log_pos (by rw [lt_div_iff₀ ht]; linarith)
  obtain ⟨n, g, k, hk, hlast, hmesh⟩ := shortFieldAux_grid hst0 hst (pow_pos hNpos 2) Ag
  have hprob := hcl μ μ hR0 hμ0 (by linarith) (by rw [Real.rpow_one]) N hN4 hN201 E hE' m hm
    (hgap μ hRg N hev hN4 E hE') n (fun _ => Unit) (fun _ => Measure.dirac ()) g hlast.le hmesh
  refine (shortFieldAux_transfer _ g k hM0 ht (by norm_num) hk hprob fun ω hω => ?_).trans
    (ENNReal.ofReal_le_ofReal hpδ)
  obtain ⟨hsome, hf, -⟩ := hω.1.1 k (Nat.lt_succ_iff.1 k.isLt)
  rw [hμ] at hsome hf
  refine shortFieldAux_node g k ω hM0 ht hk hY hsome ?_ hlo hhi
  exact (le_add_of_nonneg_right (PathWarm.tsEvent_opNorm_nonneg _)).trans (hf.trans (hY₀ _ hYY))

/-- (48.3) [win:short] on the window (19.1) [ts:range] at size `M'`, from Proposition 15
[ts:clean]. -/
theorem shortField_window (κ : ℝ) (hκ : 0 < κ) (hκ4 : κ < 4) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      shortField_on (fun M t => {E | PathWarm.TsWindow κ (M / (1 + t)) E}) c₀ C₀ := by
  obtain ⟨cf, Cf, -, -, hfree⟩ := PathWarm.ts_free κ ⟨hκ, hκ4⟩
  obtain ⟨𝔪f, hfree⟩ := hfree 201 1 (by norm_num) le_rfl
  obtain ⟨c, C, Ca, ϑ, hc, hC, -, -, hcl⟩ := PathWarm.ts_clean κ ⟨hκ, hκ4⟩
  obtain ⟨Csp, Ag, 𝔪₀, -, hcl⟩ := hcl 201 1 1 19 1 1 2 (by norm_num) one_pos le_rfl le_rfl one_pos
    one_pos le_rfl two_pos 0
  refine ⟨c / 4, max (C * (C + 1)) (c / 4), by positivity, le_max_right _ _,
    fun t δ ht ht1 hδ => ?_⟩
  obtain ⟨M₀, hM₀, hsz⟩ := shortFieldAux_sizes (max 𝔪f 𝔪₀) ht ht1 hδ
  refine ⟨M₀, hM₀, fun M hM E hE N _ hN => ?_⟩
  obtain ⟨hM0, hR, hμ4, hμM, hM2, hpδ, hst, hev, hN7, hN201⟩ := hsz M hM
  rw [← hN] at hev hN7 hN201
  rw [max_le_iff] at hR
  obtain ⟨hRf, hR0⟩ := hR
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = M / (1 + t) := ⟨_, rfl⟩
  have hE' : PathWarm.TsWindow κ μ E := hμ ▸ hE
  rw [← hμ] at hRf hR0 hμ4 hμM hM2 hpδ hst hN7 hN201
  have hμ0 : 0 < μ := by linarith
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN7
  have hμ2 : μ ≤ 2 * μ := by linarith
  have hμ1 : μ ≤ μ ^ (1 : ℝ) := by rw [Real.rpow_one]
  obtain ⟨m, hm, -⟩ := (hfree μ μ hRf hμ0 hμ2 hμ1 N hev hN7 hN201 E hE').1
  obtain ⟨hTF, hrun⟩ := hcl μ μ hR0 hμ0 hμ2 hμ1 N hev hN7 hN201 E hE' m hm
  -- the size of the free root, (19.2) [ts:root]
  have h13 : μ ^ (1 / 3 : ℝ) ≤ μ := by
    conv_rhs => rw [← Real.rpow_one μ]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  obtain ⟨-, hY1, hY2, hmY, -⟩ := (hTF.2 μ h13 le_rfl m hm).1
  obtain ⟨hh1, hh2⟩ := shortFieldAux_heights hμ0 hμM hM2 E
  have hh0 := shortFieldAux_one_le_height M E
  have hh'0 := PathWarm.Defs_one_le_heightFn μ E
  have hY : 0 < m.im := lt_of_lt_of_le (by positivity) hY1
  have hlo : c / 4 * height M E ≤ m.im / 2 := by nlinarith
  have hhi : ‖m‖ + m.im / 2 ≤ max (C * (C + 1)) (c / 4) * height M E := by
    have h1 : m.im ≤ C * height M E := hY2.trans (mul_le_mul_of_nonneg_left hh1 hC.le)
    calc ‖m‖ + m.im / 2 ≤ (C + 1) * m.im := by linarith
      _ ≤ (C + 1) * (C * height M E) := by gcongr
      _ = C * (C + 1) * height M E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hst0 : 0 < Real.log ((1 + t) / t) :=
    Real.log_pos (by rw [lt_div_iff₀ ht]; linarith)
  obtain ⟨n, g, k, hk, hlast, hmesh⟩ := shortFieldAux_grid hst0 hst (pow_pos hNpos 2) Ag
  -- the family of the distances to a site
  obtain ⟨Fam, hFam⟩ : ∃ Fam : Finset (Site N → ℝ),
      Fam = Finset.univ.image (fun x : Site N => fun z => (torusDist x z : ℝ)) := ⟨_, rfl⟩
  have hdist : Stage.distFam (l := N) ⊆ (Fam : Set (Site N → ℝ)) := by
    rw [hFam, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact subset_rfl
  have hLip : ∀ F ∈ Fam, Stage.LipOne F := by
    intro F hF
    rw [hFam, Finset.mem_image] at hF
    obtain ⟨x, -, rfl⟩ := hF
    exact shortFieldAux_lipOne x
  have hcard : (Fam.card : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
    have h1 : Fam.card ≤ N * N := by
      rw [hFam]
      refine Finset.card_image_le.trans_eq ?_
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    rw [Real.rpow_two, sq]
    exact_mod_cast h1
  have hprob := hrun n (fun _ => Unit) (fun _ => Measure.dirac ()) g
    (by rw [hlast, Stage.dExp]) hmesh Fam hLip hdist hcard
  refine (shortFieldAux_transfer _ g k hM0 ht (by positivity) hk hprob fun ω hω => ?_).trans
    (ENNReal.ofReal_le_ofReal hpδ)
  obtain ⟨hnode, -⟩ := hω.2
  have hkn : ∀ j : Fin (n + 1), (j : ℕ) ≤ n := fun j => Nat.lt_succ_iff.1 j.isLt
  obtain ⟨hsome, -, -, hf, -⟩ := hnode k (hkn k)
  have hb0 : 0 ≤ PathWarm.bSum g (fun j => Evol.clData E (1 / μ) m.im
      (gridX g (1 / μ) j ω, gridTime g j) ((Evol.rootPath E (1 / μ)
        (((N : ℝ) ^ 2) ^ (-(19 : ℝ))) m g ω j).getD 0)) k := by
    refine Finset.sum_nonneg fun j hj => mul_nonneg ?_ (PathWarm.tsEvent_bQty_nonneg _)
    refine sub_nonneg.2 (g.strictMono.monotone ?_)
    exact Fin.mk_le_mk.2 (min_le_min (Nat.le_succ j) le_rfl)
  have h45 : μ ^ (-(0.45 : ℝ)) ≤ 1 / 2 := by
    calc μ ^ (-(0.45 : ℝ)) ≤ μ ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ (16 : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hμ4 (by norm_num)
      _ = 1 / 2 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hbq := PathWarm.tsEvent_bQty_nonneg (Evol.clData E (1 / μ) m.im
    (gridX g (1 / μ) k ω, gridTime g k) ((Evol.rootPath E (1 / μ)
      (((N : ℝ) ^ 2) ^ (-(19 : ℝ))) m g ω k).getD 0))
  have hf' := hf.trans h45
  have hf'' := (le_add_of_nonneg_left (add_nonneg hbq hb0)).trans hf'
  rw [hμ] at hsome hf''
  exact shortFieldAux_node g k ω hM0 ht hk hY hsome hf'' hlo hhi

/-- (48.3) [win:short] at one sample is monotone in the two constants. -/
theorem shortField_good_mono {N : ℕ} [NeZero N] {M E t c₀ C₀ c C : ℝ} {ω : Site N → ℝ}
    (hc : c ≤ c₀) (hC : C₀ ≤ C) (h : shortField_good N M E t c₀ C₀ ω) :
    shortField_good N M E t c C ω := by
  obtain ⟨f, F, hF, hfF, hb⟩ := h
  have hh := (zero_lt_one.trans_le (shortFieldAux_one_le_height M E)).le
  exact ⟨f, F, hF, hfF, fun x => ⟨(mul_le_mul_of_nonneg_right hc hh).trans (hb x).1,
    (hb x).2.trans (mul_le_mul_of_nonneg_right hC hh)⟩⟩

/-- (48.3) [win:short] on `I_κ`: the two ranges of energies cover it. -/
theorem shortFieldHyp_of_clean (κ : ℝ) (hκ : 0 < κ) (hκ4 : κ < 4) : ShortFieldHyp κ := by
  obtain ⟨c₁, C₁, hc₁, hcC₁, h₁⟩ := shortField_central
  obtain ⟨c₂, C₂, hc₂, -, h₂⟩ := shortField_window κ hκ hκ4
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂,
    (min_le_left _ _).trans (hcC₁.trans (le_max_left _ _)), fun t δ ht ht1 hδ => ?_⟩
  obtain ⟨M₁, hM₁, h₁⟩ := h₁ t δ ht ht1 hδ
  obtain ⟨M₂, -, h₂⟩ := h₂ t δ ht ht1 hδ
  refine ⟨max M₁ M₂, hM₁.trans_le (le_max_left _ _), fun M hM E hE N _ hN => ?_⟩
  have hM0 : 0 < M := by linarith [(le_max_left M₁ M₂).trans hM]
  by_cases hw : |E| ≤ (M / (1 + t)) ^ (-(0.003 : ℝ))
  · exact (measure_mono (Set.ofPred_subset_ofPred.2 fun ω h h' => h (shortField_good_mono
      (min_le_left _ _) (le_max_left _ _) h'))).trans (h₁ M ((le_max_left _ _).trans hM) E hw N hN)
  · have hE' : |E| ≤ 4 - κ := abs_le.2 ⟨by linarith [hE.1], hE.2⟩
    have hp : 0 < (M / (1 + t)) ^ (-(0.003 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have hw' : PathWarm.TsWindow κ (M / (1 + t)) E := ⟨by linarith [not_le.1 hw], by linarith⟩
    exact (measure_mono (Set.ofPred_subset_ofPred.2 fun ω h h' => h (shortField_good_mono
      (min_le_right _ _) (le_max_right _ _) h'))).trans (h₂ M
      ((le_max_right _ _).trans hM) E hw' N hN)

end Anderson2D
