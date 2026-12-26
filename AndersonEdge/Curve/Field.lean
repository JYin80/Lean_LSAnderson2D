module

public import AndersonEdge.Count.Branch
public import AndersonEdge.Count.TorusTally
public import AndersonEdge.Cuts.Means
public import AndersonEdge.Cuts.Operator

/-!
# Sums over states with marks of the centred field

(69.4) [disp:limit:4]: the version of the intensity per unit `dv` that is smooth in `v`, from the
independent mean of the field, for a mark of the state and of the centred field.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The coordinate `v = (B_h - sg E) / h²` of an energy on the branch of sign `sg`,
§69.1 [ss:limit:1]. -/
def branchCoord (sg h e : ℝ) : ℝ := invDisorder h * (shiftedEdge h - sg * e)

/-- A Borel mark of the centred field and the state that does not depend on the phase of the
state. -/
structure IsMark {β : Type*} [MeasurableSpace β] (g : (Site l → ℝ) → (Site l → ℂ) → β) :
    Prop where
  /-- The mark is jointly Borel. -/
  meas : Measurable fun p : (Site l → ℝ) × (Site l → ℂ) => g p.1 p.2
  /-- The mark does not depend on the phase. -/
  phase : ∀ U ψ (c : ℂ), ‖c‖ = 1 → g U (c • ψ) = g U ψ

/-- The right side of (69.4) [disp:limit:4]: `s⁻² E Σ_j s φ(s(v - v_j°)) g(f_j)` with `s = lh`, the
eigenvalues `v_j°` of the matrix with centred field, and the standard normal density `φ`. The mark
may depend on the centred field. -/
def kernelNu (sg h v : ℝ) (g : (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((l * h) ^ 2)⁻¹ * ∫⁻ ω, torusSum (invDisorder h) Set.univ (fun e ψ =>
    ENNReal.ofReal (l * h * gaussianPDFReal 0 1 (l * h * (v - branchCoord sg h e))) *
      g (centreOn Finset.univ ω) ψ) (centreOn Finset.univ ω) ∂noiseLaw l

/-! ### The mean of the field and translations -/

/-- Adding a constant to the field moves all eigenvalues by one number and keeps the eigenvectors,
§69.3 [ss:limit:3]. -/
private theorem field_frame_add {M : ℝ} {ω v : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    (h : simpleFrame M ω v U) (c : ℝ) :
    simpleFrame M (fun x => ω x + c) (fun j => v j + c / Real.sqrt M) U := by
  obtain ⟨hinj, hU, hH⟩ := h
  have e : hamiltonian M (fun x => ω x + c) =
      hamiltonian M ω + ((c / Real.sqrt M : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext i j
    simp only [hamiltonian, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  refine ⟨fun a b hab => hinj (add_right_cancel hab), hU, ?_⟩
  rw [e, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hH]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  push_cast
  ring

/-- The centred field is the field plus the constant minus its mean, §69.3 [ss:limit:3]. -/
private theorem field_centre_eq (V : Site l → ℝ) :
    centreOn Finset.univ V =
      fun x => V x + -((∑ y, V y) / (Finset.univ : Finset (Site l)).card) := by
  funext x
  simp only [centreOn, sub_eq_add_neg]

/-- The centred field is a Borel function of the field. -/
private theorem field_measurable_centre :
    Measurable (centreOn Finset.univ : (Site l → ℝ) → Site l → ℝ) := by
  refine Measurable.of_eval fun x => ?_
  unfold centreOn
  fun_prop

/-- Centring commutes with translations of the torus. -/
private theorem field_centre_shift (V : Site l → ℝ) (a : Site l) :
    centreOn Finset.univ (fun y => V (y + a)) = fun y => centreOn Finset.univ V (y + a) := by
  have h : ∑ y, V (y + a) = ∑ y, V y := Equiv.sum_comp (Equiv.addRight a) V
  funext y
  simp only [centreOn, h]

/-- With the mean over the whole torus drawn afresh, the field is the centred field plus the
constant `γ / l`, §69.3 [ss:limit:3]. -/
private theorem field_withMean (γ : ℝ) (V : Site l → ℝ) :
    withMean Finset.univ γ V = fun x => centreOn Finset.univ V x + γ / l := by
  have h : Real.sqrt ((Finset.univ : Finset (Site l)).card : ℝ) = l := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.sqrt_mul_self (Nat.cast_nonneg l)]
  funext x
  simp only [withMean, Finset.mem_univ, ite_true, h]

/-- The centred field has sum zero, so centring removes an added constant. -/
private theorem field_centre_add (V : Site l → ℝ) (c : ℝ) :
    centreOn Finset.univ (fun x => centreOn Finset.univ V x + c) = centreOn Finset.univ V := by
  have hn : ((Finset.univ : Finset (Site l)).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 Finset.univ_nonempty).ne'
  have h0 : ∑ x, centreOn Finset.univ V x = 0 := by
    simp only [centreOn, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn, sub_self]
  have h1 : (∑ x, (centreOn Finset.univ V x + c)) / (Finset.univ : Finset (Site l)).card = c := by
    rw [Finset.sum_add_distrib, h0, Finset.sum_const, nsmul_eq_mul, zero_add,
      mul_div_cancel_left₀ _ hn]
  funext x
  have h2 : centreOn Finset.univ (fun y => centreOn Finset.univ V y + c) x =
      centreOn Finset.univ V x + c -
        (∑ y, (centreOn Finset.univ V y + c)) / (Finset.univ : Finset (Site l)).card := by
    simp only [centreOn]
  rw [h2, h1, add_sub_cancel_right]

/-- Translating the field and the vector together keeps the eigenvector equation and the norm. -/
private theorem field_state_shift (M : ℝ) (V : Site l → ℝ) (e : ℝ) (φ : Site l → ℂ) (a : Site l) :
    TorusState M (fun y => V (y + a)) e (fun y => φ (y + a)) ↔ TorusState M V e φ := by
  have hH : hamiltonian M (fun y => V (y + a)) =
      (hamiltonian M V).submatrix (Equiv.addRight a) (Equiv.addRight a) := by
    ext i j
    have h1 : ∀ d : Site l, (j + a = i + a + d ↔ j = i + d) := fun d => by
      rw [add_right_comm, add_left_inj]
    have h2 : ∀ d : Site l, (j + a = i + a - d ↔ j = i - d) := fun d => by
      rw [add_sub_right_comm, add_left_inj]
    simp only [hamiltonian, hopping, Matrix.submatrix_apply, Matrix.add_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Equiv.coe_addRight, h1, h2, add_left_inj]
  have hmv : (hamiltonian M fun y => V (y + a)).mulVec (fun y => φ (y + a)) =
      fun y => (hamiltonian M V).mulVec φ (y + a) := by
    have hφ : (fun y => φ (y + a)) ∘ (Equiv.addRight a).symm = φ := by
      funext y
      simp
    rw [hH, Matrix.submatrix_mulVec_equiv, hφ]
    funext y
    simp only [Function.comp_apply, Equiv.coe_addRight]
  have hsum : ∑ y, ‖φ (y + a)‖ ^ 2 = ∑ y, ‖φ y‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight a) fun y => ‖φ y‖ ^ 2
  unfold TorusState
  rw [hmv, hsum]
  refine and_congr_left' ⟨fun h => funext fun y => ?_, fun h => funext fun y => ?_⟩
  · simpa only [Pi.smul_apply, sub_add_cancel] using congrFun h (y - a)
  · rw [h]
    simp only [Pi.smul_apply]

/-- Translating the field moves the site of the weighted sum, for a weight that is invariant under
joint translations, §69.3 [ss:limit:3]. -/
private theorem field_sum_shift (M : ℝ) (J : Set ℝ)
    {g : (Site l → ℝ) → ℝ → (Site l → ℂ) → ℝ≥0∞}
    (hsh : ∀ U e ψ (a : Site l), g (fun y => U (y + a)) e (fun y => ψ (y + a)) = g U e ψ)
    (U V : Site l → ℝ) (a x : Site l) :
    torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g (fun y => U (y + a)) e ψ) (fun y => V (y + a)) =
      torusSum M J (fun e ψ => ‖ψ (x + a)‖ₑ ^ 2 * g U e ψ) V := by
  unfold torusSum
  refine tsum_congr fun e => ?_
  let E : (Site l → ℂ) ≃ (Site l → ℂ) :=
    Equiv.arrowCongr (Equiv.addRight a).symm (Equiv.refl ℂ)
  rw [← E.iSup_comp]
  refine iSup_congr fun φ => ?_
  have hE : E φ = fun y => φ (y + a) := by
    funext y
    simp [E]
  rw [hE]
  refine iSup_congr_Prop (and_congr_right fun _ => field_state_shift M V e φ a) fun _ => ?_
  simp only [hsh U e φ a]

/-! ### Sums at one site -/

/-- Each column of a unitary matrix on the torus has unit mass. -/
private theorem field_col_mass {U : Matrix (Site l) (Site l) ℂ} (hU : U.conjTranspose * U = 1)
    (j : Site l) : ∑ x, ‖U x j‖ₑ ^ 2 = 1 := by
  have h5 : ∑ x, ‖U x j‖ ^ 2 = 1 := by
    have := congrFun (congrFun hU j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h6 : ((∑ x, ‖U x j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← this]
      push_cast
      exact Finset.sum_congr rfl fun x _ => by
        rw [Matrix.conjTranspose_apply, ← Complex.conj_mul', starRingEnd_apply]
    exact_mod_cast h6
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _, h5, ENNReal.ofReal_one]

omit [NeZero l] in
/-- A phase-invariant weight multiplied by the mass at one site is phase invariant. -/
private theorem field_site_phase {g : ℝ → (Site l → ℂ) → ℝ≥0∞}
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) (x : Site l) :
    ∀ e ψ (c : ℂ), ‖c‖ = 1 → ‖(c • ψ) x‖ₑ ^ 2 * g e (c • ψ) = ‖ψ x‖ₑ ^ 2 * g e ψ := by
  intro e ψ c hc
  have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  rw [hph e ψ c hc, Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]

/-- On a simple frame the sum over states is the sum over the sites of the sums weighted by the
mass at the site. -/
private theorem field_sum_site {M : ℝ} {ω v : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    (h : simpleFrame M ω v U) (J : Set ℝ) {g : ℝ → (Site l → ℂ) → ℝ≥0∞}
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    torusSum M J g ω = ∑ x : Site l, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω := by
  classical
  rw [torusSum_eq_frame h J hph,
    Finset.sum_congr rfl fun x _ => torusSum_eq_frame h J (field_site_phase hph x),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← Finset.sum_mul, field_col_mass h.2.1, one_mul]
  · rw [Finset.sum_const_zero]

/-! ### Measurability -/

/-- A sum over states whose field and weight are Borel functions of a sample is a.e. measurable if
almost every sample has a simple frame. -/
private theorem field_aemeasurable {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} {M : ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    {T : Ω → Site l → ℝ} (hT : Measurable T)
    (hfr : ∀ᵐ ω ∂μ, ∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ), simpleFrame M (T ω) v U)
    {G : Ω → ℝ → (Site l → ℂ) → ℝ≥0∞}
    (hG : Measurable fun p : Ω × ℝ × (Site l → ℂ) => G p.1 p.2.1 p.2.2)
    (hph : ∀ ω e ψ (c : ℂ), ‖c‖ = 1 → G ω e (c • ψ) = G ω e ψ) :
    AEMeasurable (fun ω => torusSum M J (G ω) (T ω)) μ := by
  classical
  -- A frame is coded by its eigenvalues and the array of its entries, a standard Borel space.
  let κ : (Site l → ℝ) × (Site l × Site l → ℂ) → (Site l → ℝ) × Matrix (Site l) (Site l) ℂ :=
    fun y => (y.1, Matrix.of fun i j => y.2 (i, j))
  have hκ : Measurable κ :=
    measurable_fst.prodMk (Measurable.of_eval_matrix _ fun i j =>
      (measurable_pi_apply (i, j)).comp measurable_snd)
  let F : Ω × (Site l → ℝ) × (Site l × Site l → ℂ) → ℝ≥0∞ :=
    fun y => ∑ j, if y.2.1 j ∈ J then G y.1 (y.2.1 j) (fun x => y.2.2 (x, j)) else 0
  have hF : Measurable F := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hv : Measurable fun y : Ω × (Site l → ℝ) × (Site l × Site l → ℂ) => y.2.1 j :=
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    have hcol : Measurable fun y : Ω × (Site l → ℝ) × (Site l × Site l → ℂ) =>
        fun x => y.2.2 (x, j) :=
      Measurable.of_eval fun x =>
        (measurable_pi_apply (x, j)).comp (measurable_snd.comp measurable_snd)
    exact Measurable.ite (hv hJ) (hG.comp (measurable_fst.prodMk (hv.prodMk hcol)))
      measurable_const
  -- The weight may take the value `∞`, so the sum is moved into `ℝ` by a measurable embedding.
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real ℝ≥0∞
  refine hφ.aemeasurable_comp_iff.1 ?_
  -- A measurable null set that contains the samples with no simple frame.
  set N : Set Ω := toMeasurable μ
    {ω | ¬∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ), simpleFrame M (T ω) v U} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hfr
  have hex : ∀ ω ∈ Nᶜ, ∃ y : Ω × (Site l → ℝ) × (Site l × Site l → ℂ),
      y.1 = ω ∧ simpleFrame M (T ω) (κ y.2).1 (κ y.2).2 := by
    intro ω hω
    have h : ∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ), simpleFrame M (T ω) v U := by
      by_contra h
      exact hω (subset_toMeasurable _ _ h)
    obtain ⟨v, U, h⟩ := h
    exact ⟨(ω, v, fun p => U p.1 p.2), rfl, h⟩
  refine (Anderson2D.aestronglyMeasurable_of_measurableSet_graph
    (R := {p : Ω × (Ω × (Site l → ℝ) × (Site l × Site l → ℂ)) |
      p.2.1 = p.1 ∧ simpleFrame M (T p.1) (κ p.2.2).1 (κ p.2.2).2})
    (G := Nᶜ) (F := φ ∘ F) ?_ (measurableSet_toMeasurable _ _).compl (hφ.measurable.comp hF)
    (compl_mem_ae_iff.2 hN0) hex fun ω _ y hy => ?_).aemeasurable
  · exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_fst).inter
      ((Anderson2D.measurableSet_simpleFrame M).preimage
        ((hT.comp measurable_fst).prodMk (hκ.comp (measurable_snd.comp measurable_snd))))
  · obtain ⟨h1, h2⟩ := hy
    have h4 : y.1 = ω := h1
    have h3 : torusSum M J (G ω) (T ω) = F y := by
      rw [torusSum_eq_frame h2 J (hph ω)]
      simp only [F, κ, h4, Matrix.of_apply]
    exact congrArg φ h3

/-- The spectrum of the matrix with centred field is almost surely simple: the mean moves all
eigenvalues by one number, §69.3 [ss:limit:3]. -/
theorem ae_frame_centred {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂noiseLaw l, (∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ), simpleFrame M ω v U) ∧
      ∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ),
        simpleFrame M (centreOn Finset.univ ω) v U := by
  have h : ∀ᵐ ω ∂noiseLaw l, ∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ),
      simpleFrame M ω v U := Anderson2D.ae_exists_simpleFrame hM
  filter_upwards [h] with ω hω
  obtain ⟨v, U, hf⟩ := hω
  refine ⟨⟨v, U, hf⟩, ?_⟩
  rw [field_centre_eq]
  exact ⟨_, U, field_frame_add hf _⟩

/-- Sums over states with a weight that also depends on the field are measurable, for the field and
for the centred field. -/
theorem aemeasurable_torusSum_field {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {g : (Site l → ℝ) → ℝ → (Site l → ℂ) → ℝ≥0∞}
    (hg : Measurable fun p : (Site l → ℝ) × ℝ × (Site l → ℂ) => g p.1 p.2.1 p.2.2)
    (hph : ∀ U e ψ (c : ℂ), ‖c‖ = 1 → g U e (c • ψ) = g U e ψ) :
    AEMeasurable (fun ω => torusSum M J (g (centreOn Finset.univ ω)) ω) (noiseLaw l) ∧
      AEMeasurable (fun ω => torusSum M J (g (centreOn Finset.univ ω)) (centreOn Finset.univ ω))
        (noiseLaw l) := by
  have hG : Measurable fun p : (Site l → ℝ) × ℝ × (Site l → ℂ) =>
      g (centreOn Finset.univ p.1) p.2.1 p.2.2 :=
    hg.comp ((field_measurable_centre.comp measurable_fst).prodMk measurable_snd)
  have h := ae_frame_centred (l := l) hM
  exact ⟨field_aemeasurable hJ (T := fun ω => ω) measurable_id (h.mono fun _ h => h.1) hG
      (fun _ => hph _),
    field_aemeasurable hJ field_measurable_centre (h.mono fun _ h => h.2) hG (fun _ => hph _)⟩

/-- The mean of the sum at one site is the mean of the total sum divided by `l²`, for a field `T ω`
that commutes with translations: the field itself and the centred field, §69.3 [ss:limit:3]. -/
private theorem field_mean_site {M : ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    {g : (Site l → ℝ) → ℝ → (Site l → ℂ) → ℝ≥0∞}
    (hg : Measurable fun p : (Site l → ℝ) × ℝ × (Site l → ℂ) => g p.1 p.2.1 p.2.2)
    (hph : ∀ U e ψ (c : ℂ), ‖c‖ = 1 → g U e (c • ψ) = g U e ψ)
    (hsh : ∀ U e ψ (a : Site l), g (fun y => U (y + a)) e (fun y => ψ (y + a)) = g U e ψ)
    (x : Site l) {T : (Site l → ℝ) → Site l → ℝ} (hT : Measurable T)
    (hTs : ∀ (ω : Site l → ℝ) (a : Site l), T (fun y => ω (y + a)) = fun y => T ω (y + a))
    (hfr : ∀ᵐ ω ∂noiseLaw l,
      ∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ), simpleFrame M (T ω) v U) :
    ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g (centreOn Finset.univ ω) e ψ) (T ω)
        ∂noiseLaw l =
      (∫⁻ ω, torusSum M J (g (centreOn Finset.univ ω)) (T ω) ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 := by
  have hG : Measurable fun p : (Site l → ℝ) × ℝ × (Site l → ℂ) =>
      g (centreOn Finset.univ p.1) p.2.1 p.2.2 :=
    hg.comp ((field_measurable_centre.comp measurable_fst).prodMk measurable_snd)
  have hS : ∀ y : Site l, AEMeasurable (fun ω => torusSum M J
      (fun e ψ => ‖ψ y‖ₑ ^ 2 * g (centreOn Finset.univ ω) e ψ) (T ω)) (noiseLaw l) := fun y =>
    field_aemeasurable hJ hT hfr
      (G := fun ω e ψ => ‖ψ y‖ₑ ^ 2 * g (centreOn Finset.univ ω) e ψ)
      ((((measurable_pi_apply y).comp
        (measurable_snd.comp measurable_snd)).eNorm.pow_const 2).mul hG)
      (fun _ => field_site_phase (hph _) y)
  -- The law of the sample is invariant under translations, so all sites have the same mean.
  have heq : ∀ y : Site l,
      ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ y‖ₑ ^ 2 * g (centreOn Finset.univ ω) e ψ) (T ω)
          ∂noiseLaw l =
        ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g (centreOn Finset.univ ω) e ψ) (T ω)
          ∂noiseLaw l := by
    intro y
    let S := MeasurableEquiv.piCongrLeft (fun _ : Site l => ℝ) (Equiv.subRight (y - x))
    have hS' : MeasurePreserving S (noiseLaw l) (noiseLaw l) :=
      measurePreserving_piCongrLeft (fun _ : Site l => gaussianReal 0 1) (Equiv.subRight (y - x))
    have hSω : ∀ ω : Site l → ℝ, S ω = fun z => ω (z + (y - x)) := fun ω => funext fun z => by
      have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site l => ℝ)
        (Equiv.subRight (y - x)) ω (z + (y - x))
      simpa using this
    have h := hS'.lintegral_comp_emb S.measurableEmbedding
      (fun ω => torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g (centreOn Finset.univ ω) e ψ) (T ω))
    simp only [hSω, field_centre_shift, hTs, field_sum_shift M J hsh, add_sub_cancel] at h
    exact h
  have htot : ∫⁻ ω, torusSum M J (g (centreOn Finset.univ ω)) (T ω) ∂noiseLaw l =
      (l : ℝ≥0∞) ^ 2 *
        ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g (centreOn Finset.univ ω) e ψ) (T ω)
          ∂noiseLaw l := by
    have e : ∀ᵐ ω ∂noiseLaw l, torusSum M J (g (centreOn Finset.univ ω)) (T ω) =
        ∑ y : Site l,
          torusSum M J (fun e ψ => ‖ψ y‖ₑ ^ 2 * g (centreOn Finset.univ ω) e ψ) (T ω) := by
      filter_upwards [hfr] with ω hω
      obtain ⟨v, U, hf⟩ := hω
      exact field_sum_site hf J (hph _)
    rw [lintegral_congr_ae e, lintegral_finsetSum' _ fun y _ => hS y,
      Finset.sum_congr rfl fun y _ => heq y, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul, Nat.cast_mul, sq]
  have h0 : (l : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne l))
  exact (ENNReal.eq_div_iff h0 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top l))).2 htot.symm

/-- The mean of the sum weighted by the mass at any site, for a weight of the state and of the
centred field that is invariant under phases and joint translations, end of
§69.3 [ss:limit:3]. -/
theorem lintegral_torusSum_field_site {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {g : (Site l → ℝ) → ℝ → (Site l → ℂ) → ℝ≥0∞}
    (hg : Measurable fun p : (Site l → ℝ) × ℝ × (Site l → ℂ) => g p.1 p.2.1 p.2.2)
    (hph : ∀ U e ψ (c : ℂ), ‖c‖ = 1 → g U e (c • ψ) = g U e ψ)
    (hsh : ∀ U e ψ (a : Site l), g (fun y => U (y + a)) e (fun y => ψ (y + a)) = g U e ψ)
    (x : Site l) :
    ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g (centreOn Finset.univ ω) e ψ) ω ∂noiseLaw l =
        (∫⁻ ω, torusSum M J (g (centreOn Finset.univ ω)) ω ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 ∧
      ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g (centreOn Finset.univ ω) e ψ)
          (centreOn Finset.univ ω) ∂noiseLaw l =
        (∫⁻ ω, torusSum M J (g (centreOn Finset.univ ω)) (centreOn Finset.univ ω) ∂noiseLaw l) /
          (l : ℝ≥0∞) ^ 2 := by
  have h := ae_frame_centred (l := l) hM
  exact ⟨field_mean_site hJ hg hph hsh x (T := fun ω => ω) measurable_id
      (fun _ _ => by simp only) (h.mono fun _ h => h.1),
    field_mean_site hJ hg hph hsh x field_measurable_centre field_centre_shift
      (h.mono fun _ h => h.2)⟩

/-! ### The integral of the kernel -/

/-- The integral over `J` of the normal density in `v` with mean `x` and standard deviation `1 / s`
is the probability that `x - sg γ / s` lies in `J`, for a standard Gaussian `γ`. -/
private theorem field_gauss {sg s : ℝ} (hsg : IsEdgeSign sg) (hs : 0 < s) {J : Set ℝ}
    (hJ : MeasurableSet J) (x : ℝ) :
    ∫⁻ v in J, ENNReal.ofReal (s * gaussianPDFReal 0 1 (s * (v - x))) =
      gaussianReal 0 1 ((fun γ => x - sg * γ / s) ⁻¹' J) := by
  have hsq : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  set w : NNReal := NNReal.mk ((s⁻¹) ^ 2) (sq_nonneg _) with hw
  have hw0 : w ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    simp only [hw, NNReal.coe_mk, NNReal.coe_zero] at this
    exact pow_ne_zero 2 (inv_ne_zero hs.ne') this
  have hm : (fun γ => x - sg * γ / s) = (fun y => x + y) ∘ fun γ => -(sg / s) * γ := by
    funext γ
    simp only [Function.comp_apply]
    ring
  have hmap : (gaussianReal 0 1).map (fun γ => x - sg * γ / s) = gaussianReal x w := by
    have h1 : x + -(sg / s) * 0 = x := by ring
    have h2 : NNReal.mk ((-(sg / s)) ^ 2) (sq_nonneg _) * 1 = w := by
      rw [mul_one]
      refine NNReal.eq ?_
      simp only [hw, NNReal.coe_mk]
      rw [neg_sq, div_pow, hsq, one_div, inv_pow]
    rw [hm, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, add_comm (-(sg / s) * 0), h1, h2]
  rw [← Measure.map_apply (by fun_prop) hJ, hmap, gaussianReal_apply x hw0]
  refine setLIntegral_congr_fun hJ fun v _ => ?_
  have e : s * gaussianPDFReal 0 1 (s * (v - x)) = gaussianPDFReal x w v := by
    have h1 : -(v - x) ^ 2 / (2 * (s⁻¹) ^ 2) = -(s * (v - x)) ^ 2 / 2 := by
      field_simp
    simp only [gaussianPDFReal, hw, NNReal.coe_mk, NNReal.coe_one, mul_one, sub_zero]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_sq (inv_nonneg.2 hs.le), h1, mul_inv, inv_inv]
    ring
  simp only [gaussianPDF, e]

/-- The mean over the whole torus may be drawn afresh, also in an a.e. measurable function,
§69.3 [ss:limit:3]. -/
private theorem field_split {F : (Site l → ℝ) → ℝ≥0∞} (hF : AEMeasurable F (noiseLaw l)) :
    ∫⁻ V, F V ∂noiseLaw l =
      ∫⁻ V, ∫⁻ γ, F (withMean Finset.univ γ V) ∂gaussianReal 0 1 ∂noiseLaw l := by
  obtain ⟨F', hF', hae⟩ := hF
  set N := toMeasurable (noiseLaw l) {V | F V ≠ F' V} with hN
  have hN0 : noiseLaw l N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hae
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hW : Measurable fun p : (Site l → ℝ) × ℝ => withMean Finset.univ p.2 p.1 := by
    simp only [field_withMean]
    refine Measurable.of_eval fun x => ?_
    exact (((measurable_pi_apply x).comp field_measurable_centre).comp measurable_fst).add
      (measurable_snd.div_const _)
  have hi : Measurable (N.indicator (1 : (Site l → ℝ) → ℝ≥0∞)) := measurable_one.indicator hNm
  have h1 := noise_split_mean Finset.univ hi
  rw [lintegral_indicator_one hNm, hN0] at h1
  have hm : Measurable fun V => ∫⁻ γ, N.indicator (1 : (Site l → ℝ) → ℝ≥0∞)
      (withMean Finset.univ γ V) ∂gaussianReal 0 1 :=
    (hi.comp hW).lintegral_prod_right'
  have h2 := (lintegral_eq_zero_iff hm).1 h1.symm
  rw [lintegral_congr_ae hae, noise_split_mean Finset.univ hF']
  refine lintegral_congr_ae (h2.mono fun V hV => ?_)
  have hγ : Measurable fun γ => N.indicator (1 : (Site l → ℝ) → ℝ≥0∞)
      (withMean Finset.univ γ V) :=
    (hi.comp hW).comp (measurable_const.prodMk measurable_id)
  refine lintegral_congr_ae (((lintegral_eq_zero_iff hγ).1 hV).mono fun γ hγ' => ?_)
  by_contra hne
  have hmem : withMean Finset.univ γ V ∈ N := subset_toMeasurable _ _ (Ne.symm hne)
  simp [Set.indicator_of_mem hmem] at hγ'

/-- **(69.4) [disp:limit:4].** The integral over a Borel set `J` of the smooth version is
`s⁻² E Σ_{v_j ∈ J} g(f_j)`: the mean of the field has standard deviation `1/s` in the coordinate
`v`, is independent of the residual, and does not change the eigenvectors. -/
theorem lintegral_kernelNu {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {J : Set ℝ}
    (hJ : MeasurableSet J) {g : (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞} (hg : IsMark g) :
    ∫⁻ v in J, kernelNu sg h v g = ENNReal.ofReal ((l * h) ^ 2)⁻¹ *
      ∫⁻ ω, torusSum (invDisorder h) (branchSet sg h J) (fun _ ψ => g (centreOn Finset.univ ω) ψ) ω
        ∂noiseLaw l := by
  classical
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hs : (0 : ℝ) < l * h := mul_pos hl hh
  have hfr := ae_frame_centred (l := l) hM
  have hB := (measurableSet_branchSet_iff hsg hh J).2 hJ
  have : IsProbabilityMeasure (noiseLaw l) := by unfold noiseLaw; infer_instance
  have hmark : Measurable fun p : (Site l → ℝ) × (Site l → ℂ) =>
      g (centreOn Finset.univ p.1) p.2 :=
    hg.meas.comp ((field_measurable_centre.comp measurable_fst).prodMk measurable_snd)
  have hd : Measurable fun p : ℝ × ℝ => ENNReal.ofReal
      (l * h * gaussianPDFReal 0 1 (l * h * (p.1 - branchCoord sg h p.2))) := by
    unfold branchCoord
    fun_prop
  have hjoint : AEMeasurable (Function.uncurry fun (v : ℝ) (ω : Site l → ℝ) =>
      torusSum (invDisorder h) Set.univ (fun e ψ => ENNReal.ofReal
        (l * h * gaussianPDFReal 0 1 (l * h * (v - branchCoord sg h e))) *
          g (centreOn Finset.univ ω) ψ) (centreOn Finset.univ ω))
      ((volume.restrict J).prod (noiseLaw l)) :=
    field_aemeasurable (Ω := ℝ × (Site l → ℝ)) MeasurableSet.univ
      (T := fun p => centreOn Finset.univ p.2) (field_measurable_centre.comp measurable_snd)
      (Measure.quasiMeasurePreserving_snd.ae (hfr.mono fun _ h => h.2))
      (G := fun p e ψ => ENNReal.ofReal
        (l * h * gaussianPDFReal 0 1 (l * h * (p.1 - branchCoord sg h e))) *
          g (centreOn Finset.univ p.2) ψ)
      ((hd.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))).mul
        (hmark.comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))))
      (fun p e ψ c hc => by simp only [hg.phase _ ψ c hc])
  have hF0 : AEMeasurable (fun ω => torusSum (invDisorder h) (branchSet sg h J)
      (fun _ ψ => g (centreOn Finset.univ ω) ψ) ω) (noiseLaw l) :=
    field_aemeasurable hB (T := fun ω => ω) measurable_id (hfr.mono fun _ h => h.1)
      (G := fun ω _ ψ => g (centreOn Finset.univ ω) ψ)
      (hmark.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      (fun _ _ ψ c hc => hg.phase _ ψ c hc)
  unfold kernelNu
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hjoint,
    field_split hF0]
  refine congrArg (ENNReal.ofReal ((l * h) ^ 2)⁻¹ * ·)
    (lintegral_congr_ae (hfr.mono fun ω hω => ?_))
  obtain ⟨v, U, hf⟩ := hω.2
  dsimp only
  -- Both sides are sums over the columns of one frame of the matrix with centred field.
  have hL : ∀ w : ℝ, torusSum (invDisorder h) Set.univ (fun e ψ => ENNReal.ofReal
        (l * h * gaussianPDFReal 0 1 (l * h * (w - branchCoord sg h e))) *
          g (centreOn Finset.univ ω) ψ) (centreOn Finset.univ ω) =
      ∑ j, ENNReal.ofReal (l * h * gaussianPDFReal 0 1 (l * h * (w - branchCoord sg h (v j)))) *
        g (centreOn Finset.univ ω) (fun x => U x j) := fun w => by
    rw [torusSum_eq_frame hf Set.univ fun _ ψ c hc => by simp only [hg.phase _ ψ c hc]]
    simp only [Set.mem_univ, ite_true]
  have hmem : ∀ (j : Site l) (γ : ℝ),
      v j + γ / l / Real.sqrt (invDisorder h) ∈ branchSet sg h J ↔
        branchCoord sg h (v j) - sg * γ / (l * h) ∈ J := by
    intro j γ
    have e : invDisorder h * (shiftedEdge h - sg * (v j + γ / l / Real.sqrt (invDisorder h))) =
        branchCoord sg h (v j) - sg * γ / (l * h) := by
      rw [sqrt_invDisorder hh, branchCoord, invDisorder]
      field_simp
      ring
    rw [mem_branchSet_iff hsg hh, e]
  have hR : ∀ γ : ℝ, torusSum (invDisorder h) (branchSet sg h J)
        (fun _ ψ => g (centreOn Finset.univ (withMean Finset.univ γ ω)) ψ)
          (withMean Finset.univ γ ω) =
      ∑ j, if v j + γ / l / Real.sqrt (invDisorder h) ∈ branchSet sg h J then
        g (centreOn Finset.univ ω) (fun x => U x j) else 0 := fun γ => by
    rw [field_withMean, field_centre_add]
    exact torusSum_eq_frame (field_frame_add hf (γ / l)) _ fun _ ψ c hc => hg.phase _ ψ c hc
  have hdv : ∀ j : Site l, Measurable fun w : ℝ => ENNReal.ofReal
      (l * h * gaussianPDFReal 0 1 (l * h * (w - branchCoord sg h (v j)))) := fun j => by
    fun_prop
  have hpre : ∀ j : Site l,
      MeasurableSet ((fun γ => branchCoord sg h (v j) - sg * γ / (l * h)) ⁻¹' J) := fun j =>
    hJ.preimage (by fun_prop)
  rw [lintegral_congr hL, lintegral_congr hR,
    lintegral_finsetSum _ fun j _ => (hdv j).mul_const _,
    lintegral_finsetSum _ fun j _ =>
      Measurable.ite (hB.preimage (by fun_prop)) measurable_const measurable_const]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_mul_const _ (hdv j), field_gauss hsg hs hJ, ← lintegral_indicator_one (hpre j),
    ← lintegral_mul_const _ (measurable_one.indicator (hpre j))]
  refine lintegral_congr fun γ => ?_
  simp only [Set.indicator_apply, Set.mem_preimage, hmem j γ, Pi.one_apply, ite_mul, one_mul,
    zero_mul]

end AndersonEdge
