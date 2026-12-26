module

public import AndersonEdge.Count.PlaneTally
public import AndersonEdge.Form.Weight

/-!
# Transport of mass on the plane

(6.1) [plane:transport] for a covariant weight of the energy, the configuration and the state, with
square tiles of any side. Both sides may be infinite, and no spectral hypothesis is used.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Unit eigenvectors on the plane -/

/-- The modulus of an entry of a vector does not depend on the phase. -/
private theorem transport_enorm_phase {c : ℂ} (hc : ‖c‖ = 1) (ψ : Plane → ℂ) (x : Plane) :
    ‖(c • ψ) x‖ₑ = ‖ψ x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Pi.smul_apply, norm_smul, hc, one_mul]

/-- A unit vector of the plane has total mass one. -/
private theorem transport_unit_mass {ψ : Plane → ℂ} (h : IsUnitVec ψ) :
    ∑' y, ‖ψ y‖ₑ ^ 2 = 1 := by
  have hs : Summable fun y => ‖ψ y‖ ^ 2 := by simpa using h.1.summable (by norm_num)
  have e : ∀ y, ‖ψ y‖ₑ ^ 2 = ENNReal.ofReal (‖ψ y‖ ^ 2) := fun y => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs, h.2, ENNReal.ofReal_one]

/-- Translating the sample translates the unit eigenvectors on the plane, as used in the proof of
(6.1) [plane:transport]. -/
private theorem transport_state_shift {M : ℝ} {ω : Plane → ℝ} {e : ℝ} {ψ : Plane → ℂ}
    (h : PlaneState M ω e ψ) (a : Plane) :
    PlaneState M (fun z => ω (z + a)) e fun y => ψ (y + a) := by
  have hm : Memℓp (fun y => ψ (y + a)) 2 := by
    refine memℓp_gen ?_
    have := (Equiv.addRight a).summable_iff.2 (h.1.1.summable (by norm_num))
    simpa [Function.comp_def] using this
  refine ⟨⟨hm, fun h0 => h.1.2.1 ?_, fun x => ?_⟩, hm,
    ((Equiv.addRight a).tsum_eq fun y => ‖ψ y‖ ^ 2).trans h.2.2⟩
  · funext y
    simpa using congrFun h0 (y - a)
  · have := h.1.2.2 (x + a)
    simp only [planeApply] at this ⊢
    rw [← this]
    simp only [add_right_comm x _ a, sub_add_eq_add_sub]

/-- At a simple spectrum two unit eigenvectors at one energy differ by a phase, as in
(2.4) [eq:intensity]. -/
private theorem transport_state_phase {M : ℝ} {ω : Plane → ℝ} (hS : SimpleOn M ω Set.univ)
    {e : ℝ} {ψ φ : Plane → ℂ} (hψ : PlaneState M ω e ψ) (hφ : PlaneState M ω e φ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  obtain ⟨c, rfl⟩ := hS e trivial ψ φ hψ.1 hφ.1
  have h1 := hφ.2.2
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, tsum_mul_left, hψ.2.2, mul_one] at h1
  exact ⟨c, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1, rfl⟩

/-! ### Sums over states at a simple spectrum -/

/-- The sum over states of (2.4) [eq:intensity] depends on the weight only through its values at the
unit eigenvectors. -/
private theorem transport_sum_congr (M : ℝ) (J : Set ℝ) {ω : Plane → ℝ}
    {g g' : ℝ → (Plane → ℂ) → ℝ≥0∞} (h : ∀ e ψ, PlaneState M ω e ψ → g e ψ = g' e ψ) :
    planeSum M J g ω = planeSum M J g' ω :=
  tsum_congr fun e => iSup_congr fun ψ => iSup_congr fun hψ => h e ψ hψ.2

/-- At a simple spectrum the sums over states of all phase-invariant weights are read from one unit
eigenvector at each energy. -/
private theorem transport_states {M : ℝ} {ω : Plane → ℝ} (hS : SimpleOn M ω Set.univ)
    (J : Set ℝ) :
    ∃ (E : Set ℝ) (Ψ : ℝ → Plane → ℂ), ∀ g : ℝ → (Plane → ℂ) → ℝ≥0∞,
      (∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) →
        planeSum M J g ω = ∑' e, E.indicator (fun e => g e (Ψ e)) e := by
  let E : Set ℝ := {e | e ∈ J ∧ ∃ ψ, PlaneState M ω e ψ}
  let Ψ : ℝ → Plane → ℂ := fun e => Classical.epsilon (PlaneState M ω e)
  have hΨ : ∀ e ∈ E, PlaneState M ω e (Ψ e) := fun e he => Classical.epsilon_spec he.2
  refine ⟨E, Ψ, fun g hg => tsum_congr fun e => ?_⟩
  by_cases he : e ∈ E
  · rw [Set.indicator_of_mem he]
    refine le_antisymm (iSup₂_le fun ψ hψ => ?_) (le_iSup₂_of_le (Ψ e) ⟨he.1, hΨ e he⟩ le_rfl)
    obtain ⟨c, hc, rfl⟩ := transport_state_phase hS (hΨ e he) hψ.2
    exact (hg e _ c hc).le
  · rw [Set.indicator_of_notMem he]
    exact nonpos_iff_eq_zero.1 (iSup₂_le fun ψ hψ => absurd ⟨hψ.1, ψ, hψ.2⟩ he)

/-- At a simple spectrum the sum over states of a sum of weights over the plane is the sum of the
sums over states. -/
private theorem transport_sum_tsum {M : ℝ} {ω : Plane → ℝ} (hS : SimpleOn M ω Set.univ)
    (J : Set ℝ) {g : Plane → ℝ → (Plane → ℂ) → ℝ≥0∞}
    (hg : ∀ i e ψ (c : ℂ), ‖c‖ = 1 → g i e (c • ψ) = g i e ψ) :
    planeSum M J (fun e ψ => ∑' i, g i e ψ) ω = ∑' i, planeSum M J (g i) ω := by
  obtain ⟨E, Ψ, h⟩ := transport_states hS J
  rw [h _ fun e ψ c hc => tsum_congr fun i => hg i e ψ c hc]
  simp only [h _ (hg _)]
  rw [tsum_comm]
  refine tsum_congr fun e => ?_
  by_cases he : e ∈ E <;> simp [he]

/-- At a simple spectrum the sum over states is the sum over the sites `x` of the sums weighted by
the mass at `x`. -/
private theorem transport_sum_sites {M : ℝ} {ω : Plane → ℝ} (hS : SimpleOn M ω Set.univ)
    (J : Set ℝ) {g : ℝ → (Plane → ℂ) → ℝ≥0∞}
    (hg : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    planeSum M J g ω = ∑' x : Plane, planeSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω := by
  rw [← transport_sum_tsum hS J fun x e ψ c hc => by
    rw [transport_enorm_phase hc, hg e ψ c hc]]
  exact transport_sum_congr M J fun e ψ hψ => by
    rw [ENNReal.tsum_mul_right, transport_unit_mass hψ.2, one_mul]

/-! ### The mass at a site as an integral against the spectral measure -/

/-- The total variation of `μ_xx` of (2.18) [main:variation] at one energy is jointly Borel in the
sample and the energy. -/
private theorem transport_measurable_atom (M : ℝ) (x : Plane) :
    Measurable fun p : (Plane → ℝ) × ℝ => (planeKernel M p.1 x x).variation {p.2} := by
  have h : ∀ (ω : Plane → ℝ) (e : ℝ),
      (planeKernel M ω x x).variation {e} = ENNReal.ofReal (planeKernel M ω x x {e}).re := by
    intro ω e
    rw [planeKernel_eq, (Anderson2D.spectralKernel_diag M ω x).2 _ (measurableSet_singleton e),
      Complex.ofReal_re, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [h]
  simp only [planeKernel_eq]
  exact ENNReal.measurable_ofReal.comp (Complex.measurable_re.comp
    ((Anderson2D.reset_measurable_atom M x x).comp measurable_swap))

/-- At a sample with simple spectrum the sum over states of (2.4) [eq:intensity], weighted by the
mass at `x`, is an integral over the atoms of `μ_xx` in `J`. -/
private theorem transport_site_lintegral {M : ℝ} {ω : Plane → ℝ} (hS : SimpleOn M ω Set.univ)
    (x : Plane) (J : Set ℝ) {g : ℝ → (Plane → ℂ) → ℝ≥0∞}
    (hg : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    planeSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω =
      ∫⁻ e in J, (if (planeKernel M ω x x).variation {e} = 0 then 0 else g e (atomVec M ω x e))
        ∂(planeKernel M ω x x).variation := by
  set ν := (planeKernel M ω x x).variation with hν
  have : IsFiniteMeasure ν := Anderson2D.ComplexMeasure.isFiniteMeasure_variation _
  set h : ℝ → ℝ≥0∞ := fun e => if ν {e} = 0 then 0 else g e (atomVec M ω x e) with hh
  set D : Set ℝ := {e | ν {e} ≠ 0} with hDdef
  have hD : D.Countable := by
    simpa [hDdef, pos_iff_ne_zero] using
      Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
  have key : ∀ e, (⨆ (ψ : Plane → ℂ) (_ : e ∈ J ∧ PlaneState M ω e ψ), ‖ψ x‖ₑ ^ 2 * g e ψ) =
      (J ∩ D).indicator (fun e => h e * ν {e}) e := by
    intro e
    by_cases heJ : e ∈ J
    swap
    · simp [heJ]
    have hterm : ∀ ψ, PlaneState M ω e ψ → ‖ψ x‖ₑ ^ 2 * g e ψ = h e * ν {e} := by
      intro ψ hψ
      obtain ⟨hvar, hphase⟩ := atomVec_spec (fun e' _ => hS e' trivial : SimpleOn M ω {e}) hψ x
      rw [← hν] at hvar
      by_cases h0 : ν {e} = 0
      · rw [← hvar, h0, zero_mul, mul_zero]
      · have hx : ψ x ≠ 0 := fun hx => h0 (by rw [hvar, hx]; simp)
        obtain ⟨c, hc, hc'⟩ := hphase hx
        have he : h e = g e ψ := by simp only [hh, ite_eq_right h0, hc', hg e ψ c hc]
        rw [he, hvar, mul_comm]
    by_cases h0 : ν {e} = 0
    · rw [Set.indicator_of_notMem (show e ∉ J ∩ D from fun hm => hm.2 h0)]
      refine nonpos_iff_eq_zero.1 (iSup₂_le fun ψ hψ => ?_)
      rw [hterm ψ hψ.2, h0, mul_zero]
    · rw [Set.indicator_of_mem (show e ∈ J ∩ D from ⟨heJ, h0⟩)]
      have h0' : (Anderson2D.spectralKernel M ω x x).variation {e} ≠ 0 := by
        rw [← planeKernel_eq]
        exact h0
      obtain ⟨ψ, h1, h2⟩ := Anderson2D.densityMass_exists_unit_of_atom h0'
      exact le_antisymm (iSup₂_le fun φ hφ => (hterm φ hφ.2).le)
        (le_iSup₂_of_le ψ ⟨heJ, h1, h2⟩ (hterm ψ ⟨h1, h2⟩).ge)
  have hDh : D.indicator h = h :=
    Set.indicator_eq_self.2 fun e he h0 => he (by simp only [hh, ite_eq_left h0])
  calc planeSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω
      = ∑' e, (J ∩ D).indicator (fun e => h e * ν {e}) e := tsum_congr key
    _ = ∑' e : (J ∩ D : Set ℝ), h e * ν {(e : ℝ)} :=
        (tsum_subtype (J ∩ D) fun e => h e * ν {e}).symm
    _ = ∫⁻ e in J ∩ D, h e ∂ν := (lintegral_countable h (hD.mono Set.inter_subset_right)).symm
    _ = ∫⁻ e in J, h e ∂ν := by
        rw [Set.inter_comm, ← setLIntegral_indicator hD.measurableSet, hDh]

/-! ### Measurability and translation -/

/-- The sum over states on the plane is almost everywhere measurable when the mark depends on the
configuration as well, for (6.1) [plane:transport]. -/
theorem planeSum_mark_aemeasurable {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {m : ℝ → (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hm : Measurable fun p : ℝ × (Plane → ℝ) × (Plane → ℂ) => m p.1 p.2.1 p.2.2)
    (hph : ∀ e ω ψ (c : ℂ), ‖c‖ = 1 → m e ω (c • ψ) = m e ω ψ) :
    AEMeasurable (fun ω => planeSum M J (fun e ψ => m e ω ψ) ω) planeLaw := by
  let h : Plane → (Plane → ℝ) → ℝ → ℝ≥0∞ := fun x ω e =>
    if (planeKernel M ω x x).variation {e} = 0 then 0 else m e ω (atomVec M ω x e)
  have hF : ∀ x, Measurable fun p : (Plane → ℝ) × ℝ => h x p.1 p.2 := fun x =>
    Measurable.ite (transport_measurable_atom M x (measurableSet_singleton 0)) measurable_const
      (hm.comp (measurable_snd.prodMk (measurable_fst.prodMk (measurable_atomVec M x))))
  have hI : ∀ x, Measurable fun ω => ∫⁻ e in J, h x ω e ∂(planeKernel M ω x x).variation := by
    intro x
    have hκ : Measurable fun ω => (planeKernel M ω x x).variation := by
      simp only [planeKernel_eq]
      exact Anderson2D.densityMass_measurable_variation M x
    let κ : ProbabilityTheory.Kernel (Plane → ℝ) ℝ :=
      ⟨fun ω => (planeKernel M ω x x).variation, hκ⟩
    have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun ω => ⟨by
      change (planeKernel M ω x x).variation Set.univ = 1
      rw [planeKernel_eq]
      exact (Anderson2D.spectralKernel_diag M ω x).1⟩⟩
    have hk : Measurable fun ω => ∫⁻ e, J.indicator (h x ω) e ∂κ ω :=
      Measurable.lintegral_kernel_prod_right ((hF x).indicator (measurable_snd hJ))
    have e : (fun ω => ∫⁻ e in J, h x ω e ∂(planeKernel M ω x x).variation) =
        fun ω => ∫⁻ e, J.indicator (h x ω) e ∂κ ω :=
      funext fun ω => (lintegral_indicator hJ _).symm
    rw [e]
    exact hk
  refine ⟨fun ω => ∑' x, ∫⁻ e in J, h x ω e ∂(planeKernel M ω x x).variation,
    Measurable.tsum hI, ?_⟩
  filter_upwards [Anderson2D.ae_simpleOn_univ hM] with ω hω
  rw [transport_sum_sites hω J fun e ψ c hc => hph e ω ψ c hc]
  exact tsum_congr fun x => transport_site_lintegral hω x J fun e ψ c hc => hph e ω ψ c hc

/-- A mark read from the eigenvectors translated by `a` sums to the sum over states for the
translated sample. -/
private theorem transport_sum_shift (M : ℝ) (J : Set ℝ) (g : ℝ → (Plane → ℂ) → ℝ≥0∞)
    (ω : Plane → ℝ) (a : Plane) :
    planeSum M J (fun e ψ => g e fun y => ψ (y + a)) ω =
      planeSum M J g fun z => ω (z + a) := by
  refine tsum_congr fun e => le_antisymm (iSup₂_le fun ψ hψ => ?_) (iSup₂_le fun φ hφ => ?_)
  · exact le_iSup₂_of_le (fun y => ψ (y + a)) ⟨hψ.1, transport_state_shift hψ.2 a⟩ le_rfl
  · have h : PlaneState M ω e fun y => φ (y + -a) := by
      simpa only [neg_add_cancel_right] using transport_state_shift hφ.2 (-a)
    refine le_iSup₂_of_le (fun y => φ (y + -a)) ⟨hφ.1, h⟩ (le_of_eq ?_)
    simp only [add_neg_cancel_right]

/-- The mean of a sum over states on the plane does not change when the mark is read from another
site, proof of (6.1) [plane:transport]. -/
theorem planeSum_translate {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {m : ℝ → (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hm : Measurable fun p : ℝ × (Plane → ℝ) × (Plane → ℂ) => m p.1 p.2.1 p.2.2)
    (hph : ∀ e ω ψ (c : ℂ), ‖c‖ = 1 → m e ω (c • ψ) = m e ω ψ) (a : Plane) :
    ∫⁻ ω, planeSum M J (fun e ψ => m e (fun y => ω (y + a)) fun y => ψ (y + a)) ω ∂planeLaw =
      ∫⁻ ω, planeSum M J (fun e ψ => m e ω ψ) ω ∂planeLaw := by
  have hT : MeasurePreserving (fun (ω : Plane → ℝ) (z : Plane) => ω (z + a)) planeLaw planeLaw :=
    Anderson2D.measurePreserving_planeShift a
  rw [← hT.lintegral_comp' (planeSum_mark_aemeasurable hM hJ hm hph)]
  exact lintegral_congr fun ω =>
    transport_sum_shift M J (fun e ψ => m e (fun y => ω (y + a)) ψ) ω a

/-! ### The transport identity -/

/-- The translates by `n i` of the square of side `n` at the origin partition the plane, so a sum
over the plane is the sum over these tiles. -/
private theorem transport_tiles {n : ℕ} (hn : 0 < n) (f : Plane → ℝ≥0∞) :
    ∑' i : Plane, ∑ x ∈ square 0 n, f (x - n • i) = ∑' y, f y := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hmem : ∀ x : Plane, x ∈ square 0 n ↔
      (0 ≤ x.1 ∧ x.1 < n) ∧ 0 ≤ x.2 ∧ x.2 < n := fun x => by
    simp [square, Finset.mem_product, Finset.mem_Ico]
  have hdiv : ∀ r q : ℤ, 0 ≤ r → r < n → (r - n * q) / n = -q ∧ (r - n * q) % n = r := by
    intro r q h1 h2
    have e : r - n * q = r + n * (-q) := by ring
    refine ⟨?_, ?_⟩
    · rw [e, Int.add_mul_ediv_left _ _ hn0.ne', Int.ediv_eq_zero_of_lt h1 h2, zero_add]
    · rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h1 h2]
  let E : Plane × square 0 n ≃ Plane :=
    { toFun := fun p => (p.2 : Plane) - n • p.1
      invFun := fun y => (-(y.1 / n, y.2 / n), ⟨(y.1 % n, y.2 % n), (hmem _).2
        ⟨⟨Int.emod_nonneg _ hn0.ne', Int.emod_lt_of_pos _ hn0⟩,
          Int.emod_nonneg _ hn0.ne', Int.emod_lt_of_pos _ hn0⟩⟩)
      left_inv := fun p => by
        obtain ⟨i, x, hx⟩ := p
        obtain ⟨⟨a1, a2⟩, b1, b2⟩ := (hmem x).1 hx
        have h1 := hdiv x.1 i.1 a1 a2
        have h2 := hdiv x.2 i.2 b1 b2
        refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext (Prod.ext ?_ ?_))
        · simp [h1.1]
        · simp [h2.1]
        · simpa using h1.2
        · simpa using h2.2
      right_inv := fun y => by
        refine Prod.ext ?_ ?_
        · simpa using Int.emod_add_mul_ediv y.1 n
        · simpa using Int.emod_add_mul_ediv y.2 n }
  calc ∑' i : Plane, ∑ x ∈ square 0 n, f (x - n • i)
      = ∑' i : Plane, ∑' x : square 0 n, f (E (i, x)) :=
        tsum_congr fun i => (Finset.tsum_subtype (square 0 n) fun x => f (x - n • i)).symm
    _ = ∑' p : Plane × square 0 n, f (E p) := (tsum_prod' (f := fun p => f (E p))).symm
    _ = ∑' y, f y := E.tsum_eq f

/-- (6.1) [plane:transport], multiplied by the number of sites of a tile: the tiles are the
translates by `n i` of the square of side `n` at the origin, and the weight of the tile `i` is `w`
read from `n i`. -/
theorem plane_transport {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {w : ℝ → (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hw : Measurable fun p : ℝ × (Plane → ℝ) × (Plane → ℂ) => w p.1 p.2.1 p.2.2)
    (hph : ∀ e ω ψ (c : ℂ), ‖c‖ = 1 → w e ω (c • ψ) = w e ω ψ) {n : ℕ} (hn : 0 < n) :
    ∫⁻ ω, planeSum M J (fun e ψ => (∑ x ∈ square 0 n, ‖ψ x‖ₑ ^ 2) *
        ∑' i : Plane, w e (fun y => ω (y + n • i)) fun y => ψ (y + n • i)) ω ∂planeLaw =
      ∫⁻ ω, planeSum M J (fun e ψ => w e ω ψ) ω ∂planeLaw := by
  -- the term of the tile `i`, and the same term translated to the origin
  let T : Plane → ℝ → (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞ := fun i e ω ψ =>
    (∑ x ∈ square 0 n, ‖ψ x‖ₑ ^ 2) * w e (fun y => ω (y + n • i)) fun y => ψ (y + n • i)
  let N : Plane → ℝ → (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞ := fun i e ω ψ =>
    (∑ x ∈ square 0 n, ‖ψ (x - n • i)‖ₑ ^ 2) * w e ω ψ
  have hTm : ∀ i, Measurable fun p : ℝ × (Plane → ℝ) × (Plane → ℂ) => T i p.1 p.2.1 p.2.2 := by
    intro i
    have hs : Measurable fun p : ℝ × (Plane → ℝ) × (Plane → ℂ) =>
        (p.1, (fun y => p.2.1 (y + n • i)), fun y => p.2.2 (y + n • i)) :=
      measurable_fst.prodMk
        ((measurable_pi_iff.2 fun y => (measurable_pi_apply _).comp
          (measurable_fst.comp measurable_snd)).prodMk
        (measurable_pi_iff.2 fun y => (measurable_pi_apply _).comp
          (measurable_snd.comp measurable_snd)))
    exact Measurable.mul (by fun_prop) (hw.comp hs)
  have hNm : ∀ i, Measurable fun p : ℝ × (Plane → ℝ) × (Plane → ℂ) => N i p.1 p.2.1 p.2.2 :=
    fun i => Measurable.mul (by fun_prop) hw
  have hTp : ∀ i e ω ψ (c : ℂ), ‖c‖ = 1 → T i e ω (c • ψ) = T i e ω ψ := by
    intro i e ω ψ c hc
    have hs : (fun y => (c • ψ) (y + n • i)) = c • fun y => ψ (y + n • i) := by
      funext y
      simp only [Pi.smul_apply]
    simp only [T, transport_enorm_phase hc, hs, hph _ _ _ c hc]
  have hNp : ∀ i e ω ψ (c : ℂ), ‖c‖ = 1 → N i e ω (c • ψ) = N i e ω ψ := by
    intro i e ω ψ c hc
    simp only [N, transport_enorm_phase hc, hph _ _ _ c hc]
  have hTa := fun i => planeSum_mark_aemeasurable hM hJ (hTm i) (hTp i)
  have hNa := fun i => planeSum_mark_aemeasurable hM hJ (hNm i) (hNp i)
  -- translate the term of the tile `i` so that its tile is at the origin
  have hshift : ∀ i, ∫⁻ ω, planeSum M J (fun e ψ => T i e ω ψ) ω ∂planeLaw =
      ∫⁻ ω, planeSum M J (fun e ψ => N i e ω ψ) ω ∂planeLaw := by
    intro i
    have h : ∀ (e : ℝ) (ω : Plane → ℝ) (ψ : Plane → ℂ),
        T i e (fun y => ω (y + -(n • i))) (fun y => ψ (y + -(n • i))) = N i e ω ψ := by
      intro e ω ψ
      simp only [T, N, add_sub_cancel_right, ← sub_eq_add_neg]
    rw [← planeSum_translate hM hJ (hTm i) (hTp i) (-(n • i))]
    simp only [h]
  have hleft : ∫⁻ ω, planeSum M J (fun e ψ => (∑ x ∈ square 0 n, ‖ψ x‖ₑ ^ 2) *
        ∑' i : Plane, w e (fun y => ω (y + n • i)) fun y => ψ (y + n • i)) ω ∂planeLaw =
      ∫⁻ ω, ∑' i, planeSum M J (fun e ψ => T i e ω ψ) ω ∂planeLaw := by
    refine lintegral_congr_ae ?_
    filter_upwards [Anderson2D.ae_simpleOn_univ hM] with ω hω
    rw [← transport_sum_tsum hω J fun i e ψ c hc => hTp i e ω ψ c hc]
    simp only [T, ENNReal.tsum_mul_left]
  have hright : ∫⁻ ω, ∑' i, planeSum M J (fun e ψ => N i e ω ψ) ω ∂planeLaw =
      ∫⁻ ω, planeSum M J (fun e ψ => w e ω ψ) ω ∂planeLaw := by
    refine lintegral_congr_ae ?_
    filter_upwards [Anderson2D.ae_simpleOn_univ hM] with ω hω
    rw [← transport_sum_tsum hω J fun i e ψ c hc => hNp i e ω ψ c hc]
    refine transport_sum_congr M J fun e ψ hψ => ?_
    simp only [N, ENNReal.tsum_mul_right]
    rw [transport_tiles hn fun y => ‖ψ y‖ₑ ^ 2, transport_unit_mass hψ.2, one_mul]
  rw [hleft, lintegral_tsum hTa, tsum_congr hshift, ← lintegral_tsum hNa, hright]

end AndersonEdge
