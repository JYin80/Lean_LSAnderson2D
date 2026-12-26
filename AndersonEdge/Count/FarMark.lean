module

public import AndersonEdge.Count.PlaneTally
public import AndersonEdge.Count.TorusTally

/-!
# States far from a set of profiles

Measurability of the integrands in the profile clauses of Theorem 6 [main:rare] and
Theorem 7 [main:lattice], for a Borel phase-invariant condition on the lift.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge

/-! ### Local lifts -/

/-- "Some lift satisfies `P`" is a Borel condition on the energy and the vector, for countably many
Borel lifts, as used in the profile clause of Theorem 6 [main:rare]. -/
private theorem farMark_measurableSet_exists {ι V : Type*} [Countable ι] [MeasurableSpace V]
    {P : (Plane → ℂ) → Prop} (hP : MeasurableSet {g | P g}) {L : ι → V → Plane → ℂ}
    (hL : ∀ a, Measurable (L a)) : MeasurableSet {p : ℝ × V | ∃ a, P (L a p.2)} := by
  have h : {p : ℝ × V | ∃ a, P (L a p.2)} = ⋃ a, (fun p : ℝ × V => L a p.2) ⁻¹' {g | P g} := by
    ext
    simp
  rw [h]
  exact .iUnion fun a => (hL a).comp measurable_snd hP

/-- "Some lift satisfies `P`" does not depend on the phase of the vector, when `P` does not and the
lifts commute with phases, as used in the profile clause of Theorem 6 [main:rare]. -/
private theorem farMark_exists_phase {ι V : Type*} [MulAction ℂ V] {P : (Plane → ℂ) → Prop}
    (hph : ∀ g (c : ℂ), ‖c‖ = 1 → P g → P (c • g)) {L : ι → V → Plane → ℂ}
    (hL : ∀ a (c : ℂ) ψ, L a (c • ψ) = c • L a ψ) {c : ℂ} (hc : ‖c‖ = 1) (ψ : V) :
    (∃ a, P (L a (c • ψ))) ↔ ∃ a, P (L a ψ) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  refine exists_congr fun a => ?_
  rw [hL]
  refine ⟨fun h => ?_, hph _ c hc⟩
  have h' := hph _ c⁻¹ (by rw [norm_inv, hc, inv_one]) h
  rwa [inv_smul_smul₀ hc0] at h'

/-- The lift of a torus vector in Theorem 6 [main:rare] is a Borel function of the vector. -/
private theorem farMark_measurable_torusLift {l : ℕ} [NeZero l] (sg : ℝ) (a : Site l) :
    Measurable (torusLift sg a : (Site l → ℂ) → Plane → ℂ) := by
  refine measurable_pi_iff.2 fun y => ?_
  unfold torusLift
  split_ifs
  · exact measurable_const.mul (measurable_pi_apply _)
  · exact measurable_const

/-- The lift of a torus vector in Theorem 6 [main:rare] commutes with phases. -/
private theorem farMark_torusLift_smul {l : ℕ} [NeZero l] (sg : ℝ) (a : Site l) (c : ℂ)
    (ψ : Site l → ℂ) : torusLift sg a (c • ψ) = c • torusLift sg a ψ := by
  funext y
  rw [Pi.smul_apply]
  unfold torusLift
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [smul_zero]

/-- The translated lift on the plane in Theorem 6 [main:rare] is a Borel function of the vector. -/
private theorem farMark_measurable_planeLift (sg : ℝ) (a : Plane) :
    Measurable (planeLift sg a : (Plane → ℂ) → Plane → ℂ) :=
  measurable_pi_iff.2 fun y => measurable_const.mul (measurable_pi_apply (a + y))

/-- The translated lift on the plane in Theorem 6 [main:rare] commutes with phases. -/
private theorem farMark_planeLift_smul (sg : ℝ) (a : Plane) (c : ℂ) (ψ : Plane → ℂ) :
    planeLift sg a (c • ψ) = c • planeLift sg a ψ := by
  funext y
  simp only [planeLift, Pi.smul_apply, smul_eq_mul]
  ring

/-- The far mark on the plane of Theorem 6 [main:rare], written as the mass at the origin times an
indicator. -/
private theorem farMark_planeSum_ite (M : ℝ) (J : Set ℝ) (F : (Plane → ℂ) → Prop)
    [DecidablePred F] :
    (planeSum M J fun _ ψ => if F ψ then 0 else ‖ψ 0‖ₑ ^ 2) =
      planeSum M J fun _ ψ => ‖ψ 0‖ₑ ^ 2 * if F ψ then 0 else 1 := by
  congr 1
  funext _ ψ
  split_ifs <;> simp

/-! ### Measurability of the far marks -/

open Classical in
/-- On a torus, the count of the states none of whose lifts satisfies `P` is a.e. measurable, for
the profile clause of Theorem 6 [main:rare]. -/
theorem aemeasurable_torusFar {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (sg : ℝ) {P : (Plane → ℂ) → Prop} (hP : MeasurableSet {g | P g})
    (hph : ∀ g (c : ℂ), ‖c‖ = 1 → P g → P (c • g)) :
    AEMeasurable (torusSum (l := l) M J fun _ ψ => if ∃ a, P (torusLift sg a ψ) then 0 else 1)
      (noiseLaw l) := by
  refine aemeasurable_torusSum hM hJ (Measurable.ite
    (farMark_measurableSet_exists hP (farMark_measurable_torusLift sg))
    measurable_const measurable_const) fun _ ψ c hc => ?_
  simp only [farMark_exists_phase hph (farMark_torusLift_smul sg) hc ψ]

open Classical in
/-- On the plane, the mass at the origin of the states none of whose lifts satisfies `P` is a.e.
measurable, for the profile clause of Theorem 6 [main:rare]. -/
theorem aemeasurable_planeFar {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) (sg : ℝ)
    {P : (Plane → ℂ) → Prop} (hP : MeasurableSet {g | P g})
    (hph : ∀ g (c : ℂ), ‖c‖ = 1 → P g → P (c • g)) :
    AEMeasurable (planeSum M J fun _ ψ => if ∃ a, P (planeLift sg a ψ) then 0 else ‖ψ 0‖ₑ ^ 2)
      planeLaw := by
  rw [farMark_planeSum_ite]
  refine aemeasurable_planeSum hM 0 hJ
    (g := fun _ ψ => if ∃ a, P (planeLift sg a ψ) then 0 else 1)
    (Measurable.ite (farMark_measurableSet_exists hP (farMark_measurable_planeLift sg))
      measurable_const measurable_const) fun _ ψ c hc => ?_
  simp only [farMark_exists_phase hph (farMark_planeLift_smul sg) hc ψ]

/-- The profile clause of Theorem 6 [main:rare] passes to a weaker condition and a larger bound. -/
theorem Space.FarBound.mono {X : Space} {M : ℝ} {J : Set ℝ} {sg : ℝ} {P P' : (Plane → ℂ) → Prop}
    {q q' : ℝ} (h : X.FarBound M J sg P q) (hM : 0 < M) (hJ : MeasurableSet J)
    (hP : MeasurableSet {g | P' g}) (hph : ∀ g (c : ℂ), ‖c‖ = 1 → P' g → P' (c • g))
    (hsub : ∀ g, P g → P' g) (hq : q ≤ q') : X.FarBound M J sg P' q' := by
  cases X with
  | plane =>
    refine ⟨aemeasurable_planeFar hM hJ sg hP hph, ?_⟩
    refine (lintegral_mono fun ω => tsum_le_tsum fun e => iSup₂_mono fun ψ _ => ?_).trans
      (h.2.trans (by gcongr))
    have hi : (∃ a, P (planeLift sg a ψ)) → ∃ a, P' (planeLift sg a ψ) :=
      fun ⟨a, ha⟩ => ⟨a, hsub _ ha⟩
    dsimp only
    split_ifs with h1 h2 h2
    all_goals first | exact zero_le | exact le_rfl | exact absurd (hi h2) h1
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    refine ⟨aemeasurable_torusFar hM hJ sg hP hph, ?_⟩
    refine (ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun e =>
      iSup₂_mono fun ψ _ => ?_) _).trans (h.2.trans (by gcongr))
    have hi : (∃ a, P (torusLift sg a ψ)) → ∃ a, P' (torusLift sg a ψ) :=
      fun ⟨a, ha⟩ => ⟨a, hsub _ ha⟩
    dsimp only
    split_ifs with h1 h2 h2
    all_goals first | exact zero_le | exact le_rfl | exact absurd (hi h2) h1

/-! ### Closeness to a translated profile -/

/-- The squared `L²` distance of Theorem 6 [main:rare] between the step interpolation of `g` and
the translate of `q` by `z` with phase `θ` is lower semicontinuous in `(g, z, θ)`. -/
private theorem farMark_lowerSemicontinuous (h : ℝ) {q : ℝ × ℝ → ℝ} (hq : Continuous q) :
    LowerSemicontinuous fun p : (Plane → ℂ) × (ℝ × ℝ) × ℂ =>
      ∫⁻ x, ‖stepFun h p.1 x - p.2.2 * (q (x - p.2.1) : ℂ)‖ₑ ^ 2 := by
  have hc : ∀ x, Continuous fun p : (Plane → ℂ) × (ℝ × ℝ) × ℂ =>
      ‖stepFun h p.1 x - p.2.2 * (q (x - p.2.1) : ℂ)‖ₑ ^ 2 := fun x => by
    refine (ENNReal.continuous_pow 2).comp (continuous_eNorm.comp ?_)
    unfold stepFun
    fun_prop
  have hm : ∀ p : (Plane → ℂ) × (ℝ × ℝ) × ℂ, Measurable fun x : ℝ × ℝ =>
      ‖stepFun h p.1 x - p.2.2 * (q (x - p.2.1) : ℂ)‖ₑ ^ 2 := fun p => by
    have hfl : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun n => by
      rw [Int.preimage_floor_singleton]
      exact measurableSet_Ico
    refine (Measurable.eNorm (Measurable.sub ?_ ?_)).pow_const 2
    · unfold stepFun
      exact ((measurable_of_countable p.1).comp
        ((hfl.comp (measurable_fst.div_const h)).prodMk
          (hfl.comp (measurable_snd.div_const h)))).div_const _
    · exact measurable_const.mul (Complex.measurable_ofReal.comp
        (hq.measurable.comp (measurable_id.sub_const _)))
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y =>
    IsSeqClosed.isClosed fun u p hu hp => ?_
  calc ∫⁻ x, ‖stepFun h p.1 x - p.2.2 * (q (x - p.2.1) : ℂ)‖ₑ ^ 2
      = ∫⁻ x, Filter.liminf (fun n =>
          ‖stepFun h (u n).1 x - (u n).2.2 * (q (x - (u n).2.1) : ℂ)‖ₑ ^ 2) Filter.atTop :=
        lintegral_congr fun x => (((hc x).tendsto p).comp hp).liminf_eq.symm
    _ ≤ Filter.liminf (fun n =>
          ∫⁻ x, ‖stepFun h (u n).1 x - (u n).2.2 * (q (x - (u n).2.1) : ℂ)‖ₑ ^ 2)
          Filter.atTop := lintegral_liminf_le fun n => hm (u n)
    _ ≤ y := Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hu)

/-- Closeness to a translate of a continuous profile, Theorem 6 [main:rare], is a Borel condition
on the lattice function. -/
theorem measurableSet_nearProfile (h ε : ℝ) {q : ℝ × ℝ → ℝ} (hq : Continuous q) :
    MeasurableSet {g : Plane → ℂ | NearProfile h ε q g} := by
  let K : ℕ → Set ((ℝ × ℝ) × ℂ) := fun n => Metric.closedBall 0 n ×ˢ Metric.sphere 0 1
  have hK : ∀ n, CompactSpace (K n) := fun n =>
    isCompact_iff_compactSpace.1 ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
  let S : ∀ n, Set (K n × (Plane → ℂ)) := fun n =>
    (fun p => (p.2, (p.1 : (ℝ × ℝ) × ℂ))) ⁻¹'
      ((fun p : (Plane → ℂ) × (ℝ × ℝ) × ℂ =>
        ∫⁻ x, ‖stepFun h p.1 x - p.2.2 * (q (x - p.2.1) : ℂ)‖ₑ ^ 2) ⁻¹'
          Set.Iic (ENNReal.ofReal (ε ^ 2)))
  have hS : ∀ n, IsClosed (Prod.snd '' S n) := fun n =>
    isClosedMap_snd_of_compactSpace _
      (((farMark_lowerSemicontinuous h hq).isClosed_preimage _).preimage (by fun_prop))
  have hU : {g : Plane → ℂ | NearProfile h ε q g} = ⋃ n, Prod.snd '' S n := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨z, θ, hθ, hb⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, (⟨(z, θ), mem_closedBall_zero_iff.2 hn, mem_sphere_zero_iff_norm.2 hθ⟩, g),
        hb, rfl⟩
    · rintro ⟨n, ⟨⟨⟨z, θ⟩, _, hθ⟩, g'⟩, hb, rfl⟩
      exact ⟨z, θ, mem_sphere_zero_iff_norm.1 hθ, hb⟩
  rw [hU]
  exact .iUnion fun n => (hS n).measurableSet

/-- Closeness to a translate of a profile, Theorem 6 [main:rare], does not depend on the phase. -/
theorem nearProfile_smul {h ε : ℝ} {q : ℝ × ℝ → ℝ} (g : Plane → ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (hg : NearProfile h ε q g) : NearProfile h ε q (c • g) := by
  obtain ⟨z, θ, hθ, hb⟩ := hg
  refine ⟨z, c * θ, by rw [norm_mul, hc, hθ, one_mul], le_trans (le_of_eq ?_) hb⟩
  refine lintegral_congr fun x => ?_
  have hx : stepFun h (c • g) x - c * θ * (q (x - z) : ℂ) =
      c * (stepFun h g x - θ * (q (x - z) : ℂ)) := by
    unfold stepFun
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hc' : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  rw [hx, eNorm_mul, hc', one_mul]

end AndersonEdge
