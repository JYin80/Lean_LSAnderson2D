module

public import AndersonEdge.Count.Mass
public import AndersonEdge.Count.Positive

/-!
# Calculus of the two ratios

Measurability, positivity and finiteness in the first and second ratio of (2.5) [eq:counts], the
change of the event and of the bound, and the union of two events.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge

/-- The indicator of a condition that is Borel in the energy is a Borel function of the energy,
for the mark of (2.4) [eq:intensity]. -/
private theorem tail_measurable_ind {F : ℝ → ℕ → Prop} (hF : ∀ r, MeasurableSet {e | F e r})
    (r : ℕ) : Measurable fun e => Space.ind F e r := by
  classical
  unfold Space.ind
  exact Measurable.ite (hF r) measurable_const measurable_const

/-- The integrands of (2.4) [eq:intensity] are a.e. measurable for every Borel set of energies and
every mark that is Borel in the energy. -/
theorem Space.meas (X : Space) {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {m : ℝ → ℕ → ℝ≥0∞} (hm : ∀ r, Measurable fun e => m e r) : X.Meas M J m := by
  have hm' : Measurable fun p : ℝ × ℕ => m p.1 p.2 := measurable_from_prod_countable_left hm
  cases X with
  | plane =>
    exact ⟨aemeasurable_planeSum hM 0 hJ (g := fun e ψ => m e (planeRadius ψ))
        (hm'.comp (measurable_fst.prodMk (measurable_planeRadius.comp measurable_snd)))
        fun e ψ c hc => by simp only [planeRadius_smul ψ hc],
      (measurable_planeKernel_variation M 0 0 hJ).aemeasurable⟩
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    exact ⟨aemeasurable_torusSum hM hJ (g := fun e ψ => m e (torusRadius ψ))
        (hm'.comp (measurable_fst.prodMk (measurable_torusRadius.comp measurable_snd)))
        fun e ψ c hc => by simp only [torusRadius_smul ψ hc],
      aemeasurable_torusSum hM hJ measurable_const fun _ _ _ _ => rfl⟩

/-- For a Borel set of positive measure the first ratio of (2.5) [eq:counts] is well defined, and
its bound is the inequality of the two intensities. -/
theorem Space.intensityTail_iff (X : Space) {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : 0 < volume J) {F : ℝ → ℕ → Prop}
    (hF : ∀ r, MeasurableSet {e | F e r}) {q : ℝ} :
    X.IntensityTail M J F q ↔
      X.intensity M J (Space.ind F) ≤ ENNReal.ofReal q * X.total M J fun _ => 1 :=
  ⟨fun h => h.2.2.2, fun h => ⟨X.meas hM hJ (tail_measurable_ind hF), X.total_pos hM hJ hv,
    (X.total_le_one M J).trans_lt ENNReal.one_lt_top, h⟩⟩

/-- For a Borel set of positive measure the second ratio of (2.5) [eq:counts] is well defined on
every torus, and its bound is the inequality of the two means. -/
theorem Space.condTail_iff {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : 0 < volume J) (F : ℝ → ℕ → Prop) (q : ℝ) :
    (Space.torus l (NeZero.pos l)).CondTail M J F q ↔
      ∫⁻ ω, torusSum (l := l) M J (fun e ψ => Space.ind F e (torusRadius ψ)) ω /
          torusSum (l := l) M J (fun _ _ => 1) ω ∂noiseLaw l ≤
        ENNReal.ofReal q * noiseLaw l {ω | torusSum (l := l) M J (fun _ _ => 1) ω ≠ 0} :=
  ⟨fun h => h.2, fun h => ⟨noiseLaw_count_pos hM hJ hv, h⟩⟩

/-- The sum over the eigenvalues in `J` on a torus, (2.4) [eq:intensity], is monotone in the
weight on `J`. -/
private theorem tail_torusSum_mono {l : ℕ} [NeZero l] {M : ℝ} {J : Set ℝ}
    {g g' : ℝ → (Site l → ℂ) → ℝ≥0∞} (h : ∀ e ∈ J, ∀ ψ, g e ψ ≤ g' e ψ) (ω : Site l → ℝ) :
    torusSum M J g ω ≤ torusSum M J g' ω :=
  tsum_le_tsum fun e => iSup₂_mono fun ψ hψ => h e hψ.1 ψ

/-- The sum over the eigenvalues in `J` on the plane, (2.4) [eq:intensity], is monotone in the
weight on `J`. -/
private theorem tail_planeSum_mono {M : ℝ} {J : Set ℝ} {g g' : ℝ → (Plane → ℂ) → ℝ≥0∞}
    (h : ∀ e ∈ J, ∀ ψ, g e ψ ≤ g' e ψ) (ω : Plane → ℝ) : planeSum M J g ω ≤ planeSum M J g' ω :=
  tsum_le_tsum fun e => iSup₂_mono fun ψ hψ => h e hψ.1 ψ

/-- The intensity (2.4) [eq:intensity] is monotone in the mark on `J`. -/
private theorem tail_intensity_mono (X : Space) {M : ℝ} {J : Set ℝ} {m m' : ℝ → ℕ → ℝ≥0∞}
    (h : ∀ e ∈ J, ∀ r, m e r ≤ m' e r) : X.intensity M J m ≤ X.intensity M J m' := by
  cases X with
  | plane =>
    exact lintegral_mono (tail_planeSum_mono fun e he ψ => mul_le_mul_right (h e he _) _)
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    exact ENNReal.div_le_div_right
      (lintegral_mono (tail_torusSum_mono fun e he ψ => h e he _)) _

/-- A smaller event has a smaller indicator, for the marks of (2.4) [eq:intensity]. -/
private theorem tail_ind_mono {F F' : ℝ → ℕ → Prop} {e : ℝ} {r : ℕ} (h : F' e r → F e r) :
    Space.ind F' e r ≤ Space.ind F e r := by
  unfold Space.ind
  by_cases h' : F' e r
  · simp [h', h h']
  · simp [h']

/-- The first ratio of (2.5) [eq:counts]: smaller event on `J`, larger bound. -/
theorem Space.IntensityTail.mono {X : Space} {M : ℝ} {J : Set ℝ} {F F' : ℝ → ℕ → Prop} {q q' : ℝ}
    (h : X.IntensityTail M J F q) (hM : 0 < M) (hJ : MeasurableSet J)
    (hF : ∀ r, MeasurableSet {e | F' e r}) (hsub : ∀ e ∈ J, ∀ r, F' e r → F e r) (hq : q ≤ q') :
    X.IntensityTail M J F' q' :=
  ⟨X.meas hM hJ (tail_measurable_ind hF), h.2.1, h.2.2.1,
    (tail_intensity_mono X fun e he r => tail_ind_mono (hsub e he r)).trans
      (h.2.2.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hq) _))⟩

/-- The second ratio of (2.5) [eq:counts]: smaller event on `J`, larger bound. -/
theorem Space.CondTail.mono {X : Space} {M : ℝ} {J : Set ℝ} {F F' : ℝ → ℕ → Prop} {q q' : ℝ}
    (h : X.CondTail M J F q) (hsub : ∀ e ∈ J, ∀ r, F' e r → F e r) (hq : q ≤ q') :
    X.CondTail M J F' q' := by
  cases X with
  | plane => trivial
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    refine ⟨h.1, (lintegral_mono fun ω => ENNReal.div_le_div_right ?_ _).trans
      (h.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hq) _))⟩
    exact tail_torusSum_mono (fun e he ψ => tail_ind_mono (hsub e he _)) ω

/-- Both ratios of (2.5) [eq:counts]: smaller event on `J`, larger bound. -/
theorem Space.BothTail.mono {X : Space} {M : ℝ} {J : Set ℝ} {F F' : ℝ → ℕ → Prop} {q q' : ℝ}
    (h : X.BothTail M J F q) (hM : 0 < M) (hF : ∀ r, MeasurableSet {e | F' e r})
    (hsub : ∀ e ∈ J, ∀ r, F' e r → F e r) (hq : q ≤ q') : X.BothTail M J F' q' :=
  ⟨fun hJ hv => (h.1 hJ hv).mono hM hJ hF hsub hq, fun hJ hv => (h.2 hJ hv).mono hsub hq⟩

end AndersonEdge
