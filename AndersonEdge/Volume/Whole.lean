module

public import AndersonEdge.Plane.States
public import AndersonEdge.Strip.Main
public import AndersonEdge.Volume.Distance
public import AndersonEdge.Volume.Match

/-!
# Tests of the curve on the plane and on large tori

A test of the curve as a mark of the whole eigenfunction, the tightness of the states of the tori in
the strip, and the lower semicontinuity of the sums of the tests, §69.4 [ss:limit:4]. The coupling
of the tori to one plane sample and Fatou's lemma are those of `whole_mark_le_liminf`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### `ℓ²` of the plane -/

/-- Membership in `ℓ²` is square summability. -/
private theorem whole_memlp_iff (ψ : Plane → ℂ) : Memℓp ψ 2 ↔ Summable fun y => ‖ψ y‖ ^ 2 := by
  have h : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h]
  simp

/-- The norm of `ℓ²`. -/
private theorem whole_norm (u : lp (fun _ : Plane => ℂ) 2) :
    ‖u‖ = Real.sqrt (∑' y, ‖u y‖ ^ 2) := by
  have h : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum h u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  rw [← h1, Real.sqrt_sq (norm_nonneg u)]

/-- The distance of `ℓ²`. -/
private theorem whole_dist (u v : lp (fun _ : Plane => ℂ) 2) :
    dist u v = Real.sqrt (∑' y, ‖u y - v y‖ ^ 2) := by
  rw [dist_eq_norm, whole_norm]
  simp only [lp.coeFn_sub, Pi.sub_apply]

/-- An element of `ℓ²` of norm one is a unit vector. -/
private theorem whole_unit {u : lp (fun _ : Plane => ℂ) 2} (hu : ‖u‖ = 1) : IsUnitVec u := by
  refine ⟨lp.memℓp u, ?_⟩
  rw [whole_norm, Real.sqrt_eq_one] at hu
  exact hu

/-- The unit sphere of `ℓ²` has a dense sequence. -/
private theorem whole_dense : ∃ φ : ℕ → lp (fun _ : Plane => ℂ) 2, (∀ n, ‖φ n‖ = 1) ∧
    ∀ w : lp (fun _ : Plane => ℂ) 2, ‖w‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ n, dist w (φ n) < ε := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : Plane => ℂ) 2) := by
    set D : Set (lp (fun _ : Plane => ℂ) 2) :=
      Set.range fun x : Plane => lp.single 2 x (1 : ℂ) with hD
    have h1 : TopologicalSpace.IsSeparable
        (Submodule.span ℂ D : Set (lp (fun _ : Plane => ℂ) 2)) :=
      (Set.countable_range _).isSeparable.span
    have h2 : Dense (Submodule.span ℂ D : Set (lp (fun _ : Plane => ℂ) 2)) := fun f => by
      refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) f)
        (Eventually.of_forall fun s => Submodule.sum_mem _ fun x _ => ?_)
      have e : lp.single 2 x (f x) = f x • lp.single (E := fun _ : Plane => ℂ) 2 x (1 : ℂ) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    have h3 := h1.closure
    rw [h2.closure_eq] at h3
    exact TopologicalSpace.isSeparable_univ_iff.1 h3
  have : SecondCountableTopology (lp (fun _ : Plane => ℂ) 2) :=
    UniformSpace.secondCountable_of_separable _
  have : Nonempty (Metric.sphere (0 : lp (fun _ : Plane => ℂ) 2) 1) :=
    ⟨⟨lp.single 2 (0, 0) 1, by simp [lp.norm_single]⟩⟩
  refine ⟨fun n => (TopologicalSpace.denseSeq (Metric.sphere (0 : lp (fun _ : Plane => ℂ) 2) 1) n :
      lp (fun _ : Plane => ℂ) 2), fun n => mem_sphere_zero_iff_norm.1 (Subtype.coe_prop _),
    fun w hw ε hε => ?_⟩
  exact (TopologicalSpace.denseRange_denseSeq
    (Metric.sphere (0 : lp (fun _ : Plane => ℂ) 2) 1)).exists_dist_lt
    ⟨w, mem_sphere_zero_iff_norm.2 hw⟩ hε

/-- The square summable functions form a Borel set. -/
private theorem whole_memlp_meas : MeasurableSet {ψ : Plane → ℂ | Memℓp ψ 2} := by
  have e : {ψ : Plane → ℂ | Memℓp ψ 2} =
      {ψ | ∑' y, ((‖ψ y‖₊ ^ 2 : NNReal) : ℝ≥0∞) ≠ ∞} := by
    ext ψ
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ENNReal.tsum_coe_ne_top_iff_summable, whole_memlp_iff,
      ← NNReal.summable_coe]
    simp
  rw [e]
  have m : Measurable fun ψ : Plane → ℂ => ∑' y, ((‖ψ y‖₊ ^ 2 : NNReal) : ℝ≥0∞) :=
    Measurable.tsum fun y => by fun_prop
  exact (m (measurableSet_singleton ∞)).compl

/-- The square of the `ℓ²` distance to a fixed function is Borel. -/
private theorem whole_meas_sum (χ : Plane → ℂ) :
    Measurable fun ψ : Plane → ℂ => ∑' y, ‖ψ y - χ y‖ ^ 2 := by
  have e : (fun ψ : Plane → ℂ => ∑' y, ‖ψ y - χ y‖ ^ 2) =
      fun ψ => (∑' y, ENNReal.ofReal (‖ψ y - χ y‖ ^ 2)).toReal := by
    funext ψ
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun y => (ENNReal.toReal_ofReal (sq_nonneg _)).symm
  rw [e]
  exact (Measurable.tsum fun y => by fun_prop).ennreal_toReal

/-! ### The mark of the whole eigenfunction -/

/-- A test `0 ≤ G ≤ 1` of the curve is a mark of the whole eigenfunction: it extends from the unit
vectors to a Lipschitz function on `ℓ²`, since the distance of two curves is at most `2 ‖f - g‖₂`,
§69.3 [ss:limit:3]. -/
theorem whole_curve {h : ℝ} (hh : 0 < h) {G : Curve → ℝ} (hG : IsBLTest G) (hG0 : ∀ F, 0 ≤ G F) :
    ∃ F : (Plane → ℂ) → ℝ, WholeMark F ∧ ∀ ψ, IsUnitVec ψ → F ψ = G (planeCurve h ψ) := by
  classical
  obtain ⟨φ, hφ, hd⟩ := whole_dense
  set g : (Plane → ℂ) → ℝ := fun ψ => G (planeCurve h ψ) with hg
  set Φ : lp (fun _ : Plane => ℂ) 2 → ℝ :=
    fun u => min 1 (⨅ n, (g (φ n) + 2 * dist u (φ n))) with hΦ
  have g0 : ∀ ψ, 0 ≤ g ψ := fun ψ => hG0 _
  have g1 : ∀ ψ, g ψ ≤ 1 := fun ψ => (le_abs_self _).trans (hG.bound _)
  have glip : ∀ v w : lp (fun _ : Plane => ℂ) 2, ‖v‖ = 1 → ‖w‖ = 1 →
      g v ≤ g w + 2 * dist v w := by
    intro v w hv hw
    have h1 := hG.lip.dist_le_mul (planeCurve h v) (planeCurve h w)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    have h2 := planeCurve_dist hh (whole_unit hv) (whole_unit hw)
    rw [← whole_dist] at h2
    have h3 := (le_abs_self _).trans (h1.trans h2)
    simp only [hg]
    linarith
  have term0 : ∀ u n, 0 ≤ g (φ n) + 2 * dist u (φ n) := fun u n =>
    add_nonneg (g0 _) (mul_nonneg zero_le_two dist_nonneg)
  have Φ1 : ∀ u, Φ u ≤ 1 := fun u => min_le_left _ _
  have Φle : ∀ u n, Φ u ≤ g (φ n) + 2 * dist u (φ n) := fun u n =>
    (min_le_right _ _).trans (ciInf_le ⟨0, Set.forall_mem_range.2 (term0 u)⟩ n)
  have leΦ : ∀ u a, a ≤ 1 → (∀ n, a ≤ g (φ n) + 2 * dist u (φ n)) → a ≤ Φ u := fun u a h1 h2 =>
    le_min h1 (le_ciInf h2)
  have Φw : ∀ u w : lp (fun _ : Plane => ℂ) 2, ‖w‖ = 1 → Φ u ≤ g w + 2 * dist u w := by
    intro u w hw
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := hd w hw (ε / 4) (by positivity)
    have h1 := glip (φ n) w (hφ n) hw
    rw [dist_comm] at h1
    have h2 := dist_triangle u w (φ n)
    linarith [Φle u n]
  have Φunit : ∀ w : lp (fun _ : Plane => ℂ) 2, ‖w‖ = 1 → Φ w = g w := fun w hw =>
    le_antisymm (by simpa using Φw w w hw) (leΦ w _ (g1 _) fun n => glip w (φ n) hw (hφ n))
  have Φlip : ∀ u v, Φ u ≤ Φ v + 2 * dist u v := by
    intro u v
    have h1 : Φ u - 2 * dist u v ≤ Φ v :=
      leΦ v _ (by linarith [Φ1 u, dist_nonneg (x := u) (y := v)]) fun n => by
        have h2 := dist_triangle u v (φ n)
        linarith [Φle u n]
    linarith
  have key : ∀ (c : ℂ) (u : lp (fun _ : Plane => ℂ) 2), ‖c‖ = 1 → Φ (c • u) ≤ Φ u := by
    intro c u hc
    refine leΦ u _ (Φ1 _) fun n => ?_
    have h1 : ‖c • φ n‖ = 1 := by rw [norm_smul, hc, one_mul, hφ n]
    have h2 : g ⇑(c • φ n) = g ⇑(φ n) := by
      have e : planeCurve h ⇑(c • φ n) = planeCurve h ⇑(φ n) :=
        planeCurve_congr h fun x => by
          rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, hc, one_mul]
      simp only [hg, e]
    have h3 := Φw (c • u) _ h1
    rwa [h2, dist_smul₀, hc, one_mul] at h3
  have Φphase : ∀ (c : ℂ) (u : lp (fun _ : Plane => ℂ) 2), ‖c‖ = 1 → Φ (c • u) = Φ u := by
    intro c u hc
    refine le_antisymm (key c u hc) ?_
    have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
    have h1 := key c⁻¹ (c • u) (by rw [norm_inv, hc, inv_one])
    rwa [inv_smul_smul₀ hc0] at h1
  set F : (Plane → ℂ) → ℝ := fun ψ => if hψ : Memℓp ψ 2 then Φ ⟨ψ, hψ⟩ else 0 with hF
  have Fpos : ∀ (ψ : Plane → ℂ) (hψ : Memℓp ψ 2), F ψ = Φ ⟨ψ, hψ⟩ := fun ψ hψ => dite_eq_left hψ
  have Fneg : ∀ ψ : Plane → ℂ, ¬Memℓp ψ 2 → F ψ = 0 := fun ψ hψ => dite_eq_right hψ
  have meas : Measurable F := by
    have e : F = fun ψ => if Memℓp ψ 2 then
        min 1 (⨅ n, (g (φ n) + 2 * Real.sqrt (∑' y, ‖ψ y - φ n y‖ ^ 2))) else 0 := by
      funext ψ
      by_cases hψ : Memℓp ψ 2
      · rw [ite_eq_left hψ, Fpos ψ hψ]
        simp only [hΦ, whole_dist]
      · rw [ite_eq_right hψ, Fneg ψ hψ]
    rw [e]
    refine Measurable.ite whole_memlp_meas
      (measurable_const.min (Measurable.iInf fun n => ?_)) measurable_const
    exact ((whole_meas_sum _).sqrt.const_mul 2).const_add _
  refine ⟨F, ⟨meas, fun ψ => ?_, fun c ψ hc => ?_, 2, fun ψ χ hψ hχ => ?_⟩, fun ψ hψ => ?_⟩
  · by_cases hψ : Memℓp ψ 2
    · rw [Fpos ψ hψ]
      exact ⟨leΦ _ _ zero_le_one (term0 _), Φ1 _⟩
    · rw [Fneg ψ hψ]
      exact ⟨le_rfl, zero_le_one⟩
  · have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
    have hiff : Memℓp (c • ψ) 2 ↔ Memℓp ψ 2 :=
      ⟨fun hm => by simpa only [inv_smul_smul₀ hc0] using hm.const_smul c⁻¹,
        fun hm => hm.const_smul c⟩
    by_cases hψ : Memℓp ψ 2
    · have e : (⟨c • ψ, hiff.2 hψ⟩ : lp (fun _ : Plane => ℂ) 2) = c • ⟨ψ, hψ⟩ :=
        lp.ext (lp.coeFn_smul c (⟨ψ, hψ⟩ : lp (fun _ : Plane => ℂ) 2)).symm
      rw [Fpos _ (hiff.2 hψ), Fpos ψ hψ, e, Φphase c _ hc]
    · rw [Fneg _ (mt hiff.1 hψ), Fneg ψ hψ]
  · have e : dist (⟨ψ, hψ⟩ : lp (fun _ : Plane => ℂ) 2) ⟨χ, hχ⟩ =
        Real.sqrt (mass fun x => ψ x - χ x) := by
      rw [whole_dist]
      simp only [mass]
    rw [Fpos ψ hψ, Fpos χ hχ, ← e, abs_le]
    have h1 := Φlip ⟨ψ, hψ⟩ ⟨χ, hχ⟩
    have h2 := Φlip ⟨χ, hχ⟩ ⟨ψ, hψ⟩
    rw [dist_comm] at h2
    constructor <;> linarith
  · have hu : ‖(⟨ψ, hψ.1⟩ : lp (fun _ : Plane => ℂ) 2)‖ = 1 := by
      rw [whole_norm, Real.sqrt_eq_one]
      exact hψ.2
    rw [Fpos ψ hψ.1, Φunit _ hu]

/-! ### Sums over the states of a torus -/

/-- The sum over the states of a torus is monotone in the weight of the unit states. -/
private theorem whole_states_mono {l : ℕ} [NeZero l] {M : ℝ} {J : Set ℝ}
    {g g' : ℝ → (Site l → ℂ) → ℝ≥0∞} (h : ∀ e ψ, ∑ y, ‖ψ y‖ ^ 2 = 1 → g e ψ ≤ g' e ψ)
    (V : Site l → ℝ) : torusSum M J g V ≤ torusSum M J g' V :=
  tsum_le_tsum fun e => iSup_mono fun ψ => iSup_mono fun hψ => h e ψ hψ.2.2

/-- The sum over the states of a torus is subadditive in the weight. -/
private theorem whole_states_add {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ)
    (g g' : ℝ → (Site l → ℂ) → ℝ≥0∞) (V : Site l → ℝ) :
    torusSum M J (fun e ψ => g e ψ + g' e ψ) V ≤ torusSum M J g V + torusSum M J g' V := by
  rw [torusSum, torusSum, torusSum, ← tsum_add]
  exact tsum_le_tsum fun e => iSup₂_le fun ψ hψ => add_le_add
    (le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M V e ψ) => g e ψ) ψ hψ)
    (le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M V e ψ) => g' e ψ) ψ hψ)

/-- A constant factor of the weight comes out of the sum over the states of a torus. -/
private theorem whole_states_const {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ) (c : ℝ≥0∞)
    (g : ℝ → (Site l → ℂ) → ℝ≥0∞) (V : Site l → ℝ) :
    torusSum M J (fun e ψ => c * g e ψ) V = c * torusSum M J g V := by
  simp only [torusSum]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun e => by simp only [ENNReal.mul_iSup]

/-- The value at a site is at most the norm on a ball about the site. -/
private theorem whole_site_block {l : ℕ} [NeZero l] (ψ : Site l → ℂ) (x : Site l) (R : ℕ) :
    ‖ψ x‖ ≤ torusBlock ψ x R := by
  refine Real.le_sqrt_of_sq_le ?_
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y : Site l =>
    if torusDist y x ≤ R then ‖ψ y‖ ^ 2 else 0) (fun y _ => by positivity) (Finset.mem_univ x))
  simp [torusDist, cyclicDist]

/-! ### Tightness in the strip -/

/-- A torus of scaled side at least `b` has scaled side at least every `a ≤ b`. -/
private theorem whole_sideGE_mono {X : Space} {a b : ℝ} (hab : a ≤ b) (h : X.SideGE b) :
    X.SideGE a := by
  cases X with
  | plane => trivial
  | torus l hl => exact hab.trans h

/-- The plane has a simple pure point family in the empty set of energies. -/
private theorem whole_localized_empty (M : ℝ) : PlaneLocalized M ∅ :=
  Eventually.of_forall fun ω => ⟨fun x => by simp, fun e he => he.elim, fun e he => he.elim⟩

/-- The energy of a branch determines the scaled energy. -/
private theorem whole_injective {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) :
    Function.Injective (branchEnergy sg h) := by
  intro v w hvw
  unfold branchEnergy at hvw
  have h0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
  have h1 := mul_left_cancel₀ h0 hvw
  have h2 : h ^ 2 * v = h ^ 2 * w := by linarith
  exact mul_left_cancel₀ (pow_ne_zero 2 hh.ne') h2

/-- In the logarithmic strip of §69.2 [ss:limit:2] the plane has a simple pure point family with
exponential decay, and the states of large tori anchored at the origin are tight: from (69.3)
[disp:limit:3] on the plane and on the tori, on a finite partition of the strip. -/
theorem strip_tight (hL : LastTest) (hG : GrowTest) : ∃ C₀ h₀ : ℝ, 2 * Real.pi ≤ C₀ ∧ 0 < h₀ ∧
    h₀ ≤ 1 / 4 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ sg, IsEdgeSign sg →
      PlaneLocalized (invDisorder h) (branchSet sg h {v | |v| + 3 ≤ C₀⁻¹ * Real.log (1 / h)}) ∧
      ToriTight (invDisorder h) (branchSet sg h {v | |v| + 3 ≤ C₀⁻¹ * Real.log (1 / h)}) := by
  obtain ⟨C₀, C₁, h₀, c, C, a1, a2, a3, a4, a5, a6, H⟩ := strip_correlator hL hG
  refine ⟨C₀, h₀, a1, a3, a4, fun h hh hhh sg hsg => ?_⟩
  set Λ := C₀⁻¹ * Real.log (1 / h) with hΛ
  set S : Set ℝ := {v | |v| + 3 ≤ Λ} with hS
  have hSm : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  set α := c * h * Real.exp (-(C * (1 + Λ))) with hα
  have hα0 : 0 < α := by positivity
  set f : ℕ → ℝ≥0∞ := fun d => ENNReal.ofReal (C * (1 + |Λ|) ^ C * Real.exp (-(α * d))) with hf
  -- one window of length two
  have one : ∀ J : Set ℝ, MeasurableSet J → J ⊆ S → (∀ x ∈ J, ∀ y ∈ J, |x - y| ≤ 2) →
      PlaneLocalized (invDisorder h) (branchSet sg h J) ∧ ∀ X : Space,
        X.SideGE (Real.exp (C₁ * (1 + |Λ|)) / h) → X.PairLe sg h J f := by
    intro J hJ hJS hJ2
    rcases J.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · have e : branchSet sg h ∅ = ∅ := Set.image_empty _
      refine ⟨by rw [e]; exact whole_localized_empty _, fun X _ => ?_⟩
      cases X with
      | plane => intro x y; simp [e, planeSum]
      | torus l hl => intro x y; simp [e, torusSum]
    · have hvS : |v| + 3 ≤ Λ := hJS hv
      have hvΛ : |v| ≤ Λ := by linarith
      have hΛ0 : 0 ≤ Λ := (abs_nonneg v).trans hvΛ
      obtain ⟨p1, p2⟩ := H h v hh hhh hvS sg hsg J hJ fun x hx => by
        have := abs_le.1 (hJ2 x hx v hv)
        exact ⟨by linarith, by linarith⟩
      refine ⟨p1, fun X hX => pairLe_mono X (fun d => ?_) (p2 X (whole_sideGE_mono ?_ hX))⟩
      · refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg hΛ0]
        have e1 : (1 + |v|) ^ C ≤ (1 + Λ) ^ C :=
          Real.rpow_le_rpow (by positivity) (by linarith) a6.le
        have e2 : Real.exp (-(c * (h * d) * Real.exp (-(C * (1 + |v|))))) ≤
            Real.exp (-(α * d)) := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have : Real.exp (-(C * (1 + Λ))) ≤ Real.exp (-(C * (1 + |v|))) :=
            Real.exp_le_exp.2 (by nlinarith)
          calc α * d = c * (h * d) * Real.exp (-(C * (1 + Λ))) := by rw [hα]; ring
            _ ≤ _ := by gcongr
        gcongr
      · rw [abs_of_nonneg hΛ0]
        gcongr
  -- finitely many windows
  have many : ∀ n : ℕ, ∀ J : Set ℝ, MeasurableSet J → J ⊆ S → J ⊆ Set.Ico (-Λ) (-Λ + n) →
      PlaneLocalized (invDisorder h) (branchSet sg h J) ∧ ∀ X : Space,
        X.SideGE (Real.exp (C₁ * (1 + |Λ|)) / h) → X.PairLe sg h J f := by
    intro n
    induction n with
    | zero =>
      intro J hJ hJS hJn
      have : J = ∅ := Set.subset_empty_iff.1 (hJn.trans (by simp))
      exact one J hJ hJS (by simp [this])
    | succ n ih =>
      intro J hJ hJS hJn
      set A := J ∩ Set.Iio (-Λ + n) with hA
      set B := J ∩ Set.Ici (-Λ + n) with hB
      have hAB : A ∪ B = J := by
        rw [hA, hB, ← Set.inter_union_distrib_left, Set.Iio_union_Ici, Set.inter_univ]
      have mA : MeasurableSet A := hJ.inter measurableSet_Iio
      have mB : MeasurableSet B := hJ.inter measurableSet_Ici
      have dj : Disjoint A B := by
        rw [Set.disjoint_left]
        rintro x ⟨_, h1⟩ ⟨_, h2⟩
        exact absurd h1 (not_lt.2 h2)
      obtain ⟨q1, q2⟩ := ih A mA (Set.inter_subset_left.trans hJS)
        fun x hx => ⟨(hJn hx.1).1, hx.2⟩
      obtain ⟨r1, r2⟩ := one B mB (Set.inter_subset_left.trans hJS) fun x hx y hy => by
        have x1 := (hJn hx.1).2
        have y1 := (hJn hy.1).2
        have x2 : -Λ + n ≤ x := hx.2
        have y2 : -Λ + n ≤ y := hy.2
        push_cast at x1 y1
        rw [abs_le]
        constructor <;> linarith
      have e : branchSet sg h (A ∪ B) = branchSet sg h A ∪ branchSet sg h B := Set.image_union _ _ _
      refine ⟨?_, fun X hX => hAB ▸ pairLe_union X hsg hh mA mB dj (q2 X hX) (r2 X hX)⟩
      rw [← hAB, e]
      exact planeLocalized_union ((measurableSet_branchSet_iff hsg hh A).2 mA)
        ((measurableSet_branchSet_iff hsg hh B).2 mB) q1 r1
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Λ)
  have cov : ∀ J ⊆ S, J ⊆ Set.Ico (-Λ) (-Λ + n) := fun J hJ x hx => by
    have : |x| + 3 ≤ Λ := hJ hx
    have h2 := abs_le.1 (show |x| ≤ Λ - 3 by linarith)
    exact ⟨by linarith, by linarith⟩
  refine ⟨(many n S hSm subset_rfl (cov S subset_rfl)).1, ?_⟩
  obtain ⟨C', -, hsum⟩ := exp_far_sum
  obtain ⟨l₀, hl₀⟩ := exists_nat_ge (Real.exp (C₁ * (1 + |Λ|)) / h)
  refine tight_of_pairs hM fun J hJG hJ _ => ?_
  set J' := branchEnergy sg h ⁻¹' J with hJ'
  have hJ'm : MeasurableSet J' :=
    (by unfold branchEnergy; fun_prop : Measurable (branchEnergy sg h)) hJ
  have hJe : branchSet sg h J' = J := branchSet_preimage hsg hh J
  have hJ'S : J' ⊆ S := by
    intro v hv
    obtain ⟨w, hw, e⟩ := hJG hv
    exact whole_injective hsg hh e ▸ hw
  have hvol : volume J' ≠ ∞ := by
    have : Bornology.IsBounded S := by
      refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Λ)).subset fun v hv => ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have : |v| + 3 ≤ Λ := hv
      linarith
    exact (this.subset hJ'S).measure_lt_top.ne
  refine ⟨fun d => f d * volume J', ?_, l₀, fun l _ hl y => ?_⟩
  · rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hvol
    have h1 := (hsum α (-1) hα0).1
    simp only [show ∀ y : Plane, (-1 : ℝ) < planeDist 0 y from fun y => by
      linarith [(Nat.cast_nonneg (planeDist 0 y) : (0 : ℝ) ≤ _)], ite_true] at h1
    have e : ∀ y : Plane, f (planeDist 0 y) = ENNReal.ofReal (C * (1 + |Λ|) ^ C) *
        ENNReal.ofReal (Real.exp (-(α * planeDist 0 y))) := fun y => by
      rw [hf, ← ENNReal.ofReal_mul (by positivity)]
    simp only [e]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h1.trans_lt ENNReal.ofReal_lt_top).ne
  · have h1 := (many n J' hJ'm hJ'S (cov _ hJ'S)).2 (Space.torus l (NeZero.pos l))
      (hl₀.trans (by exact_mod_cast hl)) 0 y
    rw [hJe] at h1
    refine le_trans (lintegral_mono fun V => whole_states_mono (fun e ψ _ => ?_) V) h1
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (whole_site_block _ _ _) (whole_site_block _ _ _)
      (norm_nonneg _) (Real.sqrt_nonneg _))

/-! ### The sums of the tests on the plane and on the tori -/

/-- The modulus in the extended half line does not depend on the phase. -/
private theorem whole_enorm {ι : Type*} {c : ℂ} (hc : ‖c‖ = 1) (ψ : ι → ℂ) (x : ι) :
    ‖(c • ψ) x‖ₑ = ‖ψ x‖ₑ := by
  rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, ← ofReal_norm c, hc, ENNReal.ofReal_one, one_mul]

/-- The sum over the states of the mass at the origin times the tail is a.e. measurable. -/
private theorem whole_tail_meas {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) {l : ℕ}
    [NeZero l] (R : ℕ) : AEMeasurable (torusSum M J fun _ (ψ : Site l → ℂ) =>
      ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)) (noiseLaw l) := by
  refine aemeasurable_torusSum hM hJ (Measurable.mul (by fun_prop) (Measurable.ennreal_ofReal ?_))
    fun e ψ c hc => ?_
  · unfold torusTail
    refine Finset.measurable_sum _ fun y _ => ?_
    split_ifs
    · fun_prop
    · exact measurable_const
  · have e1 : torusTail R (c • ψ) = torusTail R ψ := by
      simp only [torusTail, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
    rw [whole_enorm hc, e1]

/-- The mean mass of the states of a torus at the origin is at most one. -/
private theorem whole_origin_le {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) {l : ℕ}
    [NeZero l] :
    ∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) => ‖ψ 0‖ₑ ^ 2) V ∂noiseLaw l ≤ 1 := by
  have h := lintegral_torusSum_site (l := l) hM hJ (g := fun _ _ => 1) measurable_const
    (fun _ _ _ _ => Eq.refl (1 : ℝ≥0∞)) (fun _ _ _ => Eq.refl (1 : ℝ≥0∞)) 0
  simp only [mul_one] at h
  rw [h]
  exact Space.total_le_one (Space.torus l (NeZero.pos l)) M J

/-- The lift of a unit torus state is a unit vector. -/
private theorem whole_lift_unit {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) :
    IsUnitVec (torusLift 1 0 ψ) := by
  refine ⟨(torusLift_sum 1 0 ψ).1, ?_⟩
  have h := (torusLift_sum 1 0 ψ).2 fun _ => 1
  simp only [one_mul] at h
  rw [h, hψ]

/-- The tests on the lift and on the torus differ by at most the square root of the tail. -/
private theorem whole_lift_test {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) {G : Curve → ℝ}
    (hG : IsBLTest G) (hG0 : ∀ F, 0 ≤ G F) {R : ℕ} (hR : 4 * R + 2 ≤ l) {ψ : Site l → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (G (planeCurve h (torusLift 1 0 ψ))) ≤
      ENNReal.ofReal (G (torusCurve h ψ)) +
        (ENNReal.ofReal η + ENNReal.ofReal (16 / η) * ENNReal.ofReal (torusTail R ψ)) := by
  have e : vecOn ψ (tball 0 R)ᶜ = Real.sqrt (torusTail R ψ) := by
    unfold vecOn torusTail
    rw [← Finset.sum_filter]
    refine congrArg Real.sqrt (Finset.sum_congr ?_ fun _ _ => rfl)
    ext x
    simp [tball]
  have t0 : 0 ≤ torusTail R ψ := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  set τ := Real.sqrt (torusTail R ψ) with hτ
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hs : τ ^ 2 = torusTail R ψ := Real.sq_sqrt t0
  have h1 : G (planeCurve h (torusLift 1 0 ψ)) ≤ G (torusCurve h ψ) + 8 * τ := by
    rcases le_or_gt τ (1 / 2) with h2 | h2
    · have a := torusCurve_tail hh 1 0 hR hψ h2 e.le
      have b := hG.lip.dist_le_mul (torusCurve h ψ) (planeCurve h (torusLift 1 0 ψ))
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at b
      linarith [(abs_le.1 (b.trans a)).1]
    · linarith [(abs_le.1 (hG.bound (planeCurve h (torusLift 1 0 ψ)))).2, hG0 (torusCurve h ψ)]
  have h2 : 8 * τ ≤ η + 16 / η * torusTail R ψ := by
    rw [← hs]
    have : 0 ≤ (η - 4 * τ) ^ 2 / η := by positivity
    have e1 : (η - 4 * τ) ^ 2 / η = η - 8 * τ + 16 / η * τ ^ 2 := by
      field_simp
      ring
    linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη.le (by positivity),
    ← ENNReal.ofReal_add (hG0 _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h1.trans (by linarith))

/-- "Fatou with the fixed local weight bounds the plane integral by the limit of torus integrals",
§69.4 [ss:limit:4]: for a test `0 ≤ G ≤ 1` of the curve and a bounded open window on which the
states of the tori are tight. -/
theorem plane_open_le {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {S I : Set ℝ}
    (hS : ToriTight (invDisorder h) (branchSet sg h S)) (hI : IsOpen I) (hIS : I ⊆ S)
    (hIb : Bornology.IsBounded I) {G : Curve → ℝ} (hG : IsBLTest G) (hG0 : ∀ F, 0 ≤ G F) :
    ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h I)
        (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (planeCurve h ψ))) ω ∂planeLaw ≤
      liminf (fun l : ℕ => ∫⁻ V, torusSum (invDisorder h) (branchSet sg h I)
        (fun _ (ψ : Site (l + 1) → ℂ) => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (torusCurve h ψ))) V
          ∂noiseLaw (l + 1)) atTop := by
  obtain ⟨F, hF, hFG⟩ := whole_curve hh hG hG0
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hIo : IsOpen (branchSet sg h I) := by
    have e : branchSet sg h I = (fun e => invDisorder h * (shiftedEdge h - sg * e)) ⁻¹' I :=
      Set.ext (mem_branchSet_iff hsg hh I)
    rw [e]
    exact hI.preimage (by fun_prop)
  have hIm := hIo.measurableSet
  have hsub : branchSet sg h I ⊆ branchSet sg h S := Set.image_mono hIS
  have hbd : Bornology.IsBounded (branchSet sg h I) := by
    obtain ⟨r, hr⟩ := hIb.subset_closedBall 0
    exact ((isCompact_closedBall (0 : ℝ) r).image (f := branchEnergy sg h)
      (by unfold branchEnergy; fun_prop)).isBounded.subset (Set.image_mono hr)
  have key := whole_mark_le_liminf hM hS hIo hsub hbd hF
  have e1 : ∀ ω, planeSum (invDisorder h) (branchSet sg h I)
      (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F ψ)) ω = planeSum (invDisorder h) (branchSet sg h I)
        (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (planeCurve h ψ))) ω := fun ω =>
    tsum_congr fun e => iSup_congr fun ψ => iSup_congr fun hψ => by
      beta_reduce
      rw [hFG ψ hψ.2.2]
  simp only [e1] at key
  refine key.trans ?_
  set a : ℕ → ℝ≥0∞ := fun l => ∫⁻ V, torusSum (invDisorder h) (branchSet sg h I)
    (fun _ (ψ : Site (l + 1) → ℂ) => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (torusCurve h ψ))) V
      ∂noiseLaw (l + 1) with ha
  set t : ℕ → ℕ → ℝ≥0∞ := fun R l => ∫⁻ V, torusSum (invDisorder h) (branchSet sg h I)
    (fun _ (ψ : Site (l + 1) → ℂ) => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)) V
      ∂noiseLaw (l + 1) with ht
  have hT : Tendsto (fun R : ℕ => limsup (t R) atTop) atTop (𝓝 0) := hS _ hsub hIm hbd
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hη : 0 < (ε : ℝ) / 2 := by positivity
  set η := (ε : ℝ) / 2 with hηd
  -- choice of the radius
  obtain ⟨R, hR⟩ := ((ENNReal.Tendsto.const_mul hT (Or.inr ENNReal.ofReal_ne_top)
    (a := ENNReal.ofReal (16 / η))).eventually_lt_const (u := ENNReal.ofReal η)
      (by simpa using hη)).exists
  have step : ∀ l, 4 * R + 2 ≤ l + 1 → ∫⁻ V, torusSum (invDisorder h) (branchSet sg h I)
      (fun _ (ψ : Site (l + 1) → ℂ) => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F (torusLift 1 0 ψ))) V
        ∂noiseLaw (l + 1) ≤ a l + (ENNReal.ofReal η + ENNReal.ofReal (16 / η) * t R l) := by
    intro l hl
    have hp : ∀ V, torusSum (invDisorder h) (branchSet sg h I) (fun _ (ψ : Site (l + 1) → ℂ) =>
        ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F (torusLift 1 0 ψ))) V ≤
        torusSum (invDisorder h) (branchSet sg h I) (fun _ (ψ : Site (l + 1) → ℂ) =>
          ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (torusCurve h ψ))) V +
        (ENNReal.ofReal η * torusSum (invDisorder h) (branchSet sg h I)
          (fun _ (ψ : Site (l + 1) → ℂ) => ‖ψ 0‖ₑ ^ 2) V + ENNReal.ofReal (16 / η) *
          torusSum (invDisorder h) (branchSet sg h I) (fun _ (ψ : Site (l + 1) → ℂ) =>
            ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)) V) := by
      intro V
      rw [← whole_states_const, ← whole_states_const]
      refine le_trans (whole_states_mono (fun e ψ hψ => ?_) V)
        ((whole_states_add _ _ _ _ V).trans (add_le_add le_rfl (whole_states_add _ _ _ _ V)))
      rw [hFG _ (whole_lift_unit hψ)]
      refine (mul_le_mul' le_rfl (whole_lift_test hh hG hG0 hl hψ hη)).trans (le_of_eq ?_)
      ring
    refine (lintegral_mono hp).trans ?_
    have m1 : AEMeasurable (torusSum (invDisorder h) (branchSet sg h I)
        (fun _ (ψ : Site (l + 1) → ℂ) => ‖ψ 0‖ₑ ^ 2)) (noiseLaw (l + 1)) :=
      aemeasurable_torusSum hM hIm (by fun_prop) fun e ψ c hc => by rw [whole_enorm hc]
    have m2 := whole_tail_meas (l := l + 1) hM hIm R
    refine (lintegral_add_right' _ ((m1.const_mul (ENNReal.ofReal η)).add
      (m2.const_mul (ENNReal.ofReal (16 / η))))).le.trans ?_
    simp only [Pi.add_apply]
    rw [lintegral_add_left' (m1.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    calc _ ≤ ENNReal.ofReal η * 1 := by gcongr; exact whole_origin_le hM hIm
      _ = _ := mul_one _
  calc liminf (fun l : ℕ => ∫⁻ V, torusSum (invDisorder h) (branchSet sg h I)
        (fun _ (ψ : Site (l + 1) → ℂ) => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F (torusLift 1 0 ψ))) V
          ∂noiseLaw (l + 1)) atTop
      ≤ liminf (fun l => a l + ENNReal.ofReal ε) atTop := by
        refine liminf_le_liminf ?_
        have h1 : ∀ᶠ l in atTop, ENNReal.ofReal (16 / η) * t R l < ENNReal.ofReal η := by
          have : limsup (fun l => ENNReal.ofReal (16 / η) * t R l) atTop < ENNReal.ofReal η := by
            rwa [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
          exact eventually_lt_of_limsup_lt this
        filter_upwards [h1, eventually_ge_atTop (4 * R + 2)] with l h2 h3
        refine (step l (by omega)).trans ?_
        gcongr
        calc _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := by gcongr
          _ = _ := by rw [← ENNReal.ofReal_add hη.le hη.le, hηd, add_halves]
    _ = liminf a atTop + ENNReal.ofReal ε := by
        exact liminf_add_const atTop a _ (by isBoundedDefault) (by isBoundedDefault)
    _ = _ := by rw [ENNReal.ofReal_coe_nnreal]

end AndersonEdge
