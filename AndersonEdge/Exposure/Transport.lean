module

public import AndersonEdge.Chart.Form
public import AndersonEdge.Exposure.Semigroup
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# The current of the central map and its transport

A bounded weak current between two densities, §46.4 [sub:exposure-4], and the map that transports
the Gaussian law to the density `1 + p Q (F₁ - F_c)`.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ContDiff

noncomputable section

namespace AndersonEdge.Exposure

open Chart

variable {S : Type} [Fintype S] [DecidableEq S]

/-- `G = div_γ J` in the weak sense, for smooth test functions with compact support. -/
def IsWeakDiv (G : (S → ℝ) → ℝ) (J : (S → ℝ) → S → ℝ) : Prop :=
  ∀ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, φ x * G x ∂stdGauss S = -∫ x, ∑ i, fderiv ℝ φ x (Pi.single i 1) * J x i ∂stdGauss S

/-! ### The Euclidean length -/

section Length

omit [DecidableEq S]

private theorem transport_isProb : IsProbabilityMeasure (stdGauss S) := by
  unfold stdGauss; infer_instance

private theorem transport_vlen_eq (v : S → ℝ) :
    vlen v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ S)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

private theorem transport_vlen_nonneg (v : S → ℝ) : 0 ≤ vlen v := Real.sqrt_nonneg _

private theorem transport_vlen_add (v w : S → ℝ) : vlen (v + w) ≤ vlen v + vlen w := by
  simp only [transport_vlen_eq, WithLp.toLp_add]
  exact norm_add_le _ _

private theorem transport_vlen_smul (c : ℝ) (v : S → ℝ) : vlen (c • v) = |c| * vlen v := by
  simp only [transport_vlen_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

private theorem transport_vlen_zero : vlen (0 : S → ℝ) = 0 := by simp [vlen]

private theorem transport_vlen_sq (v : S → ℝ) : ∑ i, v i * v i = vlen v ^ 2 := by
  rw [vlen, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

private theorem transport_dot_le (v w : S → ℝ) : ∑ i, v i * w i ≤ vlen v * vlen w := by
  simpa only [vlen, Real.norm_eq_abs, sq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v w

private theorem transport_abs_le_vlen (v : S → ℝ) (i : S) : |v i| ≤ vlen v := by
  refine Real.le_sqrt_of_sq_le ?_
  have := Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  rwa [Real.norm_eq_abs] at this

private theorem transport_norm_le_vlen (v : S → ℝ) : ‖v‖ ≤ vlen v :=
  (pi_norm_le_iff_of_nonneg (transport_vlen_nonneg v)).2 fun i => transport_abs_le_vlen v i

private theorem transport_vlen_cont : Continuous fun v : S → ℝ => vlen v := by
  unfold vlen; fun_prop

end Length

attribute [local instance] transport_isProb

private theorem transport_fderiv_eq (L : (S → ℝ) →L[ℝ] ℝ) (v : S → ℝ) :
    ∑ i, L (Pi.single i 1) * v i = L v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-! ### The image of a velocity field under a map -/

section Push

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [DecidableEq S] in
/-- The image of a signed density `u` under `τ` has a density against the Gaussian law. -/
private theorem transport_push_one {τ : Ω → S → ℝ} (hτ : Measurable τ) {u : Ω → ℝ}
    (hu : Measurable u) (hui : Integrable u P) {K : ENNReal}
    (hb : ∀ N : Set (S → ℝ), MeasurableSet N →
      ∫⁻ z in τ ⁻¹' N, ENNReal.ofReal |u z| ∂P ≤ K * stdGauss S N) :
    ∃ q : (S → ℝ) → ℝ, Measurable q ∧ Integrable q (stdGauss S) ∧
      ∀ ψ : (S → ℝ) → ℝ, Measurable ψ → (∃ B, ∀ x, |ψ x| ≤ B) →
        ∫ x, ψ x * q x ∂stdGauss S = ∫ z, ψ (τ z) * u z ∂P := by
  have key : ∀ v : Ω → ℝ, Measurable v → Integrable v P → (∀ z, |v z| ≤ |u z|) →
      ∃ q : (S → ℝ) → ℝ, Measurable q ∧ Integrable q (stdGauss S) ∧
      ∀ ψ : (S → ℝ) → ℝ, Measurable ψ → (∃ B, ∀ x, |ψ x| ≤ B) →
        Integrable (fun x => ψ x * q x) (stdGauss S) ∧
        Integrable (fun z => ψ (τ z) * max (v z) 0) P ∧
        ∫ x, ψ x * q x ∂stdGauss S = ∫ z, ψ (τ z) * max (v z) 0 ∂P := by
    intro v hv hvi hvu
    set m : Measure (S → ℝ) := (P.withDensity fun z => ENNReal.ofReal (v z)).map τ with hm
    have hfin : IsFiniteMeasure (P.withDensity fun z => ENNReal.ofReal (v z)) :=
      isFiniteMeasure_withDensity_ofReal hvi.2
    have hfin' : IsFiniteMeasure m := by rw [hm]; infer_instance
    have hac : m ≪ stdGauss S := by
      refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
      rw [hm, Measure.map_apply hτ hN, withDensity_apply _ (hτ hN)]
      refine le_antisymm (((lintegral_mono fun z => ?_).trans (hb N hN)).trans ?_) bot_le
      · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hvu z))
      · rw [h0, mul_zero]
    have hqi : Integrable (fun x => (m.rnDeriv (stdGauss S) x).toReal) (stdGauss S) :=
      Measure.integrable_toReal_rnDeriv
    refine ⟨fun x => (m.rnDeriv (stdGauss S) x).toReal,
      (Measure.measurable_rnDeriv _ _).ennreal_toReal, hqi, fun ψ hψ ⟨B, hB⟩ => ⟨?_, ?_, ?_⟩⟩
    · exact hqi.bdd_mul hψ.aestronglyMeasurable (Filter.Eventually.of_forall hB)
    · exact (hvi.pos_part).bdd_mul (hψ.comp hτ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => hB (τ z))
    · have h1 := integral_rnDeriv_smul (f := ψ) hac
      simp only [smul_eq_mul] at h1
      simp_rw [mul_comm (ψ _)]
      rw [h1, hm, integral_map hτ.aemeasurable hψ.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  obtain ⟨q, hq, hqi, h⟩ := key u hu hui fun _ => le_rfl
  obtain ⟨q', hq', hqi', h'⟩ := key (fun z => -u z) hu.neg hui.neg fun z => (abs_neg _).le
  refine ⟨fun x => q x - q' x, hq.sub hq', hqi.sub hqi', fun ψ hψ hB => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h ψ hψ hB
  obtain ⟨b1, b2, b3⟩ := h' ψ hψ hB
  simp only [mul_sub]
  rw [integral_sub a1 b1, a3, b3, ← integral_sub a2 b2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change ψ (τ z) * max (u z) 0 - ψ (τ z) * max (-u z) 0 = ψ (τ z) * u z
  rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]

omit [DecidableEq S] in
/-- The image of a velocity field `u` of length at most `V g`, where the image of the weight `g`
has density at most `K`, is a field of length at most `V K`. -/
private theorem transport_push {τ : Ω → S → ℝ} (hτ : Measurable τ) {u : Ω → S → ℝ}
    (hu : Measurable u) {g : Ω → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgi : Integrable g P)
    {V K : ℝ} (hV : 0 ≤ V) (hK : 0 ≤ K) (hug : ∀ z, vlen (u z) ≤ V * g z) (C : Set S)
    (huC : ∀ z, ∀ i ∉ C, u z i = 0)
    (hb : ∀ N : Set (S → ℝ), MeasurableSet N →
      ∫⁻ z in τ ⁻¹' N, ENNReal.ofReal (g z) ∂P ≤ ENNReal.ofReal K * stdGauss S N) :
    ∃ J : (S → ℝ) → S → ℝ, Measurable J ∧ (∀ x, vlen (J x) ≤ V * K) ∧
      (∀ x, ∀ i ∉ C, J x i = 0) ∧
      ∀ ψ : (S → ℝ) → S → ℝ, Measurable ψ → (∃ B, ∀ x i, |ψ x i| ≤ B) →
        ∫ x, ∑ i, ψ x i * J x i ∂stdGauss S = ∫ z, ∑ i, ψ (τ z) i * u z i ∂P := by
  classical
  have hum : ∀ i, Measurable fun z => u z i := fun i => (measurable_pi_apply i).comp hu
  have hub : ∀ i z, |u z i| ≤ V * g z := fun i z => (transport_abs_le_vlen _ i).trans (hug z)
  have hui : ∀ i, Integrable (fun z => u z i) P := fun i =>
    (hgi.const_mul V).mono' (hum i).aestronglyMeasurable (Filter.Eventually.of_forall (hub i))
  have hub' : ∀ i (N : Set (S → ℝ)), MeasurableSet N →
      ∫⁻ z in τ ⁻¹' N, ENNReal.ofReal |u z i| ∂P ≤
        (ENNReal.ofReal V * ENNReal.ofReal K) * stdGauss S N := by
    intro i N hN
    calc ∫⁻ z in τ ⁻¹' N, ENNReal.ofReal |u z i| ∂P
        ≤ ∫⁻ z in τ ⁻¹' N, ENNReal.ofReal V * ENNReal.ofReal (g z) ∂P :=
          lintegral_mono fun z => by
            rw [← ENNReal.ofReal_mul hV]; exact ENNReal.ofReal_le_ofReal (hub i z)
      _ = ENNReal.ofReal V * ∫⁻ z in τ ⁻¹' N, ENNReal.ofReal (g z) ∂P :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (hb N hN) _
  choose q hq hqi hq' using fun i => transport_push_one hτ (hum i) (hui i) (hub' i)
  set J₀ : (S → ℝ) → S → ℝ := fun x i => if i ∈ C then q i x else 0 with hJ₀
  have hJm : ∀ i, Measurable fun x => J₀ x i := by
    intro i
    by_cases hi : i ∈ C
    · simpa only [hJ₀, hi, ite_true] using hq i
    · simp only [hJ₀, hi, ite_false]; exact measurable_const
  have hJM : Measurable J₀ := measurable_pi_iff.2 hJm
  have hJi : ∀ i, Integrable (fun x => J₀ x i) (stdGauss S) := by
    intro i
    by_cases hi : i ∈ C
    · simpa only [hJ₀, hi, ite_true] using hqi i
    · simp only [hJ₀, hi, ite_false]; exact integrable_zero _ _ _
  have hid : ∀ ψ : (S → ℝ) → S → ℝ, Measurable ψ → (∃ B, ∀ x i, |ψ x i| ≤ B) →
      ∫ x, ∑ i, ψ x i * J₀ x i ∂stdGauss S = ∫ z, ∑ i, ψ (τ z) i * u z i ∂P := by
    intro ψ hψ ⟨B, hB⟩
    have hψi : ∀ i, Measurable fun x => ψ x i := fun i => (measurable_pi_apply i).comp hψ
    rw [integral_finsetSum _ fun i _ => (hJi i).bdd_mul (hψi i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hB x i),
      integral_finsetSum (f := fun i z => ψ (τ z) i * u z i) _ fun i _ =>
        (hui i).bdd_mul ((hψi i).comp hτ).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => hB (τ z) i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C
    · simp only [hJ₀, hi, ite_true]
      exact hq' i _ (hψi i) ⟨B, fun x => hB x i⟩
    · simp only [hJ₀, hi, ite_false, mul_zero, integral_zero, huC _ i hi]
  have hvm : Measurable fun x => vlen (J₀ x) := transport_vlen_cont.measurable.comp hJM
  have hvi : Integrable (fun x => vlen (J₀ x)) (stdGauss S) := by
    refine (integrable_finsetSum Finset.univ fun i _ => (hJi i).abs).mono'
      hvm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (transport_vlen_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  have hae : ∀ᵐ x ∂stdGauss S, vlen (J₀ x) ≤ V * K := by
    refine ae_le_of_forall_setIntegral_le hvi (integrable_const _) fun N hN _ => ?_
    set ψ : (S → ℝ) → S → ℝ := N.indicator fun x => (vlen (J₀ x))⁻¹ • J₀ x with hψ
    have hψm : Measurable ψ := (hvm.inv.smul hJM).indicator hN
    have hψ1 : ∀ x, vlen (ψ x) ≤ N.indicator (fun _ => 1) x := by
      intro x
      by_cases hx : x ∈ N
      · simp only [hψ, Set.indicator_of_mem hx]
        rw [transport_vlen_smul, abs_of_nonneg (inv_nonneg.2 (transport_vlen_nonneg _))]
        exact inv_mul_le_one
      · simp only [hψ, Set.indicator_of_notMem hx, transport_vlen_zero, le_refl]
    have hψB : ∀ x i, |ψ x i| ≤ 1 := fun x i =>
      ((transport_abs_le_vlen _ i).trans (hψ1 x)).trans
        (Set.indicator_le_self' (fun _ _ => zero_le_one) x)
    have h1 := hid ψ hψm ⟨1, hψB⟩
    have h2 : ∀ x, ∑ i, ψ x i * J₀ x i = N.indicator (fun x => vlen (J₀ x)) x := by
      intro x
      by_cases hx : x ∈ N
      · simp only [hψ, Set.indicator_of_mem hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [← Finset.mul_sum, transport_vlen_sq]
        rcases eq_or_ne (vlen (J₀ x)) 0 with h | h
        · simp [h]
        · field_simp
      · simp [hψ, Set.indicator_of_notMem hx]
    simp only [h2] at h1
    rw [integral_indicator hN] at h1
    rw [h1]
    have hgN : Integrable (fun z => (τ ⁻¹' N).indicator g z) P := hgi.indicator (hτ hN)
    calc ∫ z, ∑ i, ψ (τ z) i * u z i ∂P ≤ ∫ z, V * (τ ⁻¹' N).indicator g z ∂P := by
          refine integral_mono_ae ?_ (hgN.const_mul V) (Filter.Eventually.of_forall fun z => ?_)
          · exact integrable_finsetSum _ fun i _ => (hui i).bdd_mul
              ((measurable_pi_apply i).comp (hψm.comp hτ)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun z => hψB (τ z) i)
          · refine (transport_dot_le _ _).trans ?_
            dsimp only
            by_cases hx : τ z ∈ N
            · have := hψ1 (τ z)
              rw [Set.indicator_of_mem hx] at this
              rw [Set.indicator_of_mem (show z ∈ τ ⁻¹' N from hx)]
              exact (mul_le_of_le_one_left (transport_vlen_nonneg _) this).trans (hug z)
            · have := hψ1 (τ z)
              rw [Set.indicator_of_notMem hx] at this
              rw [Set.indicator_of_notMem (show z ∉ τ ⁻¹' N from hx), mul_zero]
              exact mul_nonpos_of_nonpos_of_nonneg this (transport_vlen_nonneg _)
      _ = V * ∫ z in τ ⁻¹' N, g z ∂P := by
          rw [integral_const_mul, integral_indicator (hτ hN)]
      _ ≤ V * (K * (stdGauss S).real N) := by
          refine mul_le_mul_of_nonneg_left ?_ hV
          rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0)
            hg.aestronglyMeasurable]
          refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (measure_ne_top _ _)) (hb N hN)).trans_eq ?_
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK]
          rfl
      _ = ∫ _ in N, V * K ∂stdGauss S := by
          rw [setIntegral_const, smul_eq_mul]; ring
  refine ⟨fun x => if vlen (J₀ x) ≤ V * K then J₀ x else 0,
    Measurable.ite (measurableSet_le hvm measurable_const) hJM measurable_const,
    fun x => ?_, fun x i hi => ?_, fun ψ hψ hB => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · rw [transport_vlen_zero]; exact mul_nonneg hV hK
  · dsimp only
    split_ifs
    · simp only [hJ₀, hi, ite_false]
    · rfl
  · rw [← hid ψ hψ hB]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    simp only [hx, ite_true]

end Push

omit [DecidableEq S] in
/-- Integrals against the image law with density `F`. -/
private theorem transport_law {F : (S → ℝ) → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → S → ℝ} (hf : Measurable f)
    (h : μ.map f = (stdGauss S).withDensity fun x => ENNReal.ofReal (F x))
    {φ : (S → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ w, φ (f w) ∂μ = ∫ x, φ x * F x ∂stdGauss S := by
  rw [← integral_map hf.aemeasurable hφ.aestronglyMeasurable, h,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hF0 x), smul_eq_mul, mul_comm]

/-- The current of §46.4 [sub:exposure-4]. A probability law `μ` of labels and field is moved by
maps `Θ_y` with speed at most `V` in the coordinates of `C`; the density at each shift is at most
`Λ`. Then the difference of the densities at the shift zero and with the shift averaged over `ν`
is the divergence of a current of length at most `Λ V E|y|` supported on `C`. -/
theorem exists_current {L : Type} [MeasurableSpace L] {μ : Measure (L × (S → ℝ))}
    [IsProbabilityMeasure μ] {R V Λ : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (C : Set S)
    (T : ℝ → L × (S → ℝ) → S → ℝ) (hT : Measurable fun w : ℝ × (L × (S → ℝ)) => T w.1 w.2)
    (h0 : ∀ w, T 0 w = w.2)
    (hspeed : ∀ w, ∀ y : ℝ, |y| ≤ R → ∃ v, HasDerivAt (fun y' => T y' w) v y ∧ vlen v ≤ V ∧
      ∀ i ∉ C, v i = 0)
    (F : ℝ → (S → ℝ) → ℝ) (hF : Measurable fun w : ℝ × (S → ℝ) => F w.1 w.2)
    (hFΛ : ∀ y x, 0 ≤ F y x ∧ F y x ≤ Λ)
    (hlaw : ∀ y : ℝ, |y| ≤ R →
      μ.map (T y) = (stdGauss S).withDensity fun x => ENNReal.ofReal (F y x))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ y ∂ν, |y| ≤ R) :
    ∃ J : (S → ℝ) → S → ℝ, Measurable J ∧ (∀ x, vlen (J x) ≤ Λ * V * ∫ y, |y| ∂ν) ∧
      (∀ x, ∀ i ∉ C, J x i = 0) ∧ IsWeakDiv (fun x => F 0 x - ∫ y, F y x ∂ν) J := by
  have hR : 0 ≤ R := by
    obtain ⟨y, hy⟩ := hν.exists
    exact (abs_nonneg y).trans hy
  have hTm : ∀ y, Measurable (T y) := fun y => hT.comp measurable_prodMk_left
  have hFm : ∀ y, Measurable (F y) := fun y => hF.comp measurable_prodMk_left
  -- the speed, set to zero for large parameters
  set D : ℝ × (L × (S → ℝ)) → S → ℝ := {q | |q.1| ≤ R}.indicator
    fun q => deriv (fun y' => T y' q.2) q.1 with hD
  have hset : MeasurableSet {q : ℝ × (L × (S → ℝ)) | |q.1| ≤ R} :=
    measurableSet_le (by fun_prop) measurable_const
  have hDd : ∀ w y, |y| ≤ R → HasDerivAt (fun y' => T y' w) (D (y, w)) y := by
    intro w y hy
    obtain ⟨v, hv, -, -⟩ := hspeed w y hy
    rw [hD, Set.indicator_of_mem (show (y, w) ∈ {q : ℝ × (L × (S → ℝ)) | |q.1| ≤ R} from hy)]
    dsimp only
    rwa [hv.deriv]
  have hDv : ∀ q, vlen (D q) ≤ V ∧ ∀ i ∉ C, D q i = 0 := by
    rintro ⟨y, w⟩
    by_cases hy : |y| ≤ R
    · obtain ⟨v, hv, h1, h2⟩ := hspeed w y hy
      rw [← (hDd w y hy).unique hv] at h1 h2
      exact ⟨h1, h2⟩
    · rw [hD, Set.indicator_of_notMem
        (show (y, w) ∉ {q : ℝ × (L × (S → ℝ)) | |q.1| ≤ R} from hy), transport_vlen_zero]
      exact ⟨hV, fun _ _ => rfl⟩
  have hDm : Measurable D := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) => {q | |q.1| ≤ R}.indicator
      fun q : ℝ × (L × (S → ℝ)) => (1 / ((n : ℝ) + 1))⁻¹ •
        (T (q.1 + 1 / ((n : ℝ) + 1)) q.2 - T q.1 q.2)) (fun n => ?_) ?_
    · refine Measurable.indicator ?_ hset
      exact Measurable.const_smul (M := ℝ)
        ((hT.comp ((measurable_fst.add_const _).prodMk measurable_snd)).sub hT) _
    · refine tendsto_pi_nhds.2 fun q => ?_
      by_cases hq : |q.1| ≤ R
      · have h1 := (hDd q.2 q.1 hq).tendsto_slope_zero_right
        have h2 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop
            (nhdsWithin 0 (Set.Ioi 0)) :=
          tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
            Filter.Eventually.of_forall fun n => Set.mem_Ioi.2 (by positivity)⟩
        have h3 := h1.comp h2
        simp only [Set.indicator_of_mem
          (show q ∈ {q : ℝ × (L × (S → ℝ)) | |q.1| ≤ R} from hq)]
        exact h3
      · rw [hD]
        simp only [Set.indicator_of_notMem
          (show q ∉ {q : ℝ × (L × (S → ℝ)) | |q.1| ≤ R} from hq)]
        exact tendsto_const_nhds
  -- the measure on starting points, shifts and interpolation parameters
  set A : Measure ℝ := volume.restrict (Set.Ioc 0 1) with hA
  have hA1 : IsProbabilityMeasure A := ⟨by simp [hA]⟩
  set P : Measure (((L × (S → ℝ)) × ℝ) × ℝ) := (μ.prod ν).prod A with hP
  have hm1 : Measurable fun z : ((L × (S → ℝ)) × ℝ) × ℝ => (z.2 * z.1.2, z.1.1) := by fun_prop
  have hτ : Measurable fun z : ((L × (S → ℝ)) × ℝ) × ℝ => T (z.2 * z.1.2) z.1.1 := hT.comp hm1
  have hu : Measurable fun z : ((L × (S → ℝ)) × ℝ) × ℝ => z.1.2 • D (z.2 * z.1.2, z.1.1) :=
    (by fun_prop : Measurable fun z : ((L × (S → ℝ)) × ℝ) × ℝ => z.1.2).smul (hDm.comp hm1)
  have hyi : Integrable (fun y : ℝ => |y|) ν :=
    (integrable_const R).mono' (by fun_prop) (hν.mono fun y hy => by
      rwa [Real.norm_eq_abs, abs_abs])
  have hgi : Integrable (fun z : ((L × (S → ℝ)) × ℝ) × ℝ => |z.1.2|) P :=
    (hyi.comp_snd μ).comp_fst A
  have hαy : ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∀ y : ℝ, |y| ≤ R → |α * y| ≤ R := fun α hα y hy => by
    rw [abs_mul, abs_of_pos hα.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα.2).trans hy
  have hbd : ∀ N : Set (S → ℝ), MeasurableSet N → ∀ y, |y| ≤ R →
      μ (T y ⁻¹' N) ≤ ENNReal.ofReal Λ * stdGauss S N := by
    intro N hN y hy
    rw [← Measure.map_apply (hTm y) hN, hlaw y hy, withDensity_apply _ hN,
      ← setLIntegral_const]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hFΛ y x).2
  have hb : ∀ N : Set (S → ℝ), MeasurableSet N →
      ∫⁻ z in (fun z : ((L × (S → ℝ)) × ℝ) × ℝ => T (z.2 * z.1.2) z.1.1) ⁻¹' N,
        ENNReal.ofReal |z.1.2| ∂P ≤ ENNReal.ofReal (Λ * ∫ y, |y| ∂ν) * stdGauss S N := by
    intro N hN
    have hgm : Measurable fun z : ((L × (S → ℝ)) × ℝ) × ℝ => ENNReal.ofReal |z.1.2| := by
      fun_prop
    have hfm := hgm.indicator (hτ hN)
    rw [← lintegral_indicator (hτ hN), hP, lintegral_prod_symm' _ hfm]
    calc _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (Λ * ∫ y, |y| ∂ν) * stdGauss S N ∂A := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun α hα => ?_)
          refine (lintegral_prod_symm' _ (hfm.comp measurable_prodMk_right)).trans_le ?_
          calc _ ≤ ∫⁻ y, ENNReal.ofReal |y| * (ENNReal.ofReal Λ * stdGauss S N) ∂ν := by
                refine lintegral_mono_ae (hν.mono fun y hy => ?_)
                refine le_trans (le_of_eq ?_)
                  (mul_le_mul_right (hbd N hN _ (hαy α hα y hy)) (ENNReal.ofReal |y|))
                rw [← lintegral_indicator_const (hTm _ hN)]
                rfl
            _ = _ := by
                rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hyi
                  (Filter.Eventually.of_forall fun _ => abs_nonneg _), ENNReal.ofReal_mul hΛ]
                ring
      _ = _ := by simp
  obtain ⟨J, hJm, hJv, hJC, hJ⟩ := transport_push (P := P) hτ hu
    (g := fun z => |z.1.2|) (by fun_prop) (fun _ => abs_nonneg _) hgi hV
    (mul_nonneg hΛ (integral_nonneg fun _ => abs_nonneg _)) (fun z => by
      rw [transport_vlen_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hDv _).1 (abs_nonneg _)) C
    (fun z i hi => by rw [Pi.smul_apply, (hDv _).2 i hi, smul_zero]) hb
  refine ⟨J, hJm, fun x => (hJv x).trans_eq (by ring), hJC, fun φ hφ hc => ?_⟩
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨B', hB'⟩ := hφ'.bounded_above_of_compact_support (hc.fderiv ℝ)
  have hφd : ∀ x, HasFDerivAt φ (fderiv ℝ φ x) x := fun x =>
    (hφ.differentiable (by simp) x).hasFDerivAt
  rw [hJ (fun x i => fderiv ℝ φ x (Pi.single i 1))
    (measurable_pi_iff.2 fun i => (hφ'.clm_apply continuous_const).measurable)
    ⟨B', fun x i => ((fderiv ℝ φ x).le_opNorm _).trans (by
      rw [Pi.norm_single, norm_one, mul_one]; exact hB' x)⟩]
  simp only [transport_fderiv_eq]
  have hB0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0)
  have hint : ∀ z : ((L × (S → ℝ)) × ℝ) × ℝ,
      ‖fderiv ℝ φ (T (z.2 * z.1.2) z.1.1) (z.1.2 • D (z.2 * z.1.2, z.1.1))‖ ≤
        B' * V * |z.1.2| := fun z => by
    refine ((fderiv ℝ φ _).le_opNorm _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, mul_assoc, mul_comm V]
    refine mul_le_mul (hB' _) (mul_le_mul_of_nonneg_left
      ((transport_norm_le_vlen _).trans (hDv _).1) (abs_nonneg _)) (by positivity) hB0
  have hmeas : Measurable fun z : ((L × (S → ℝ)) × ℝ) × ℝ =>
      fderiv ℝ φ (T (z.2 * z.1.2) z.1.1) (z.1.2 • D (z.2 * z.1.2, z.1.1)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := S → ℝ) (F := ℝ)).continuous.measurable.comp
      ((hφ'.measurable.comp hτ).prodMk hu)
  have hi : Integrable (fun z : ((L × (S → ℝ)) × ℝ) × ℝ =>
      fderiv ℝ φ (T (z.2 * z.1.2) z.1.1) (z.1.2 • D (z.2 * z.1.2, z.1.1))) P :=
    (hgi.const_mul (B' * V)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hint)
  have hbdd : ∀ {X : Type _} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
      {f : X → S → ℝ}, Measurable f → Integrable (fun w => φ (f w)) m := fun m _ f hf =>
    (integrable_const B).mono' (hφ.continuous.measurable.comp hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hB _)
  have hTs : Measurable fun q : (L × (S → ℝ)) × ℝ => T q.2 q.1 :=
    hT.comp (measurable_snd.prodMk measurable_fst)
  have hFi : Integrable (fun q : (S → ℝ) × ℝ => φ q.1 * F q.2 q.1) ((stdGauss S).prod ν) := by
    refine (integrable_const (B * Λ)).mono' ((hφ.continuous.measurable.comp measurable_fst).mul
      (hF.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hFΛ _ _).1]
    exact mul_le_mul (hB _) (hFΛ _ _).2 (hFΛ _ _).1 ((norm_nonneg _).trans (hB 0))
  have hF0 : Integrable (fun x => φ x * F 0 x) (stdGauss S) := by
    refine (integrable_const (B * Λ)).mono' (hφ.continuous.measurable.mul
      (hFm 0)).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hFΛ _ _).1]
    exact mul_le_mul (hB _) (hFΛ _ _).2 (hFΛ _ _).1 ((norm_nonneg _).trans (hB 0))
  have hstep : ∀ᵐ q ∂μ.prod ν, ∫ α, fderiv ℝ φ (T (α * q.2) q.1) (q.2 • D (α * q.2, q.1)) ∂A =
      φ (T q.2 q.1) - φ q.1.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hν] with q hq
    rw [hA, ← intervalIntegral.integral_of_le zero_le_one]
    have hder : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun α => φ (T (α * q.2) q.1))
        (fderiv ℝ φ (T (α * q.2) q.1) (q.2 • D (α * q.2, q.1))) α := by
      intro α hα
      rw [Set.uIcc_of_le zero_le_one] at hα
      have h1 : |α * q.2| ≤ R := by
        rw [abs_mul, abs_of_nonneg hα.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hα.2).trans hq
      have h2 : HasDerivAt (fun α : ℝ => α * q.2) q.2 α := by
        simpa using (hasDerivAt_id α).mul_const q.2
      have h3 := (hDd q.1 _ h1).scomp α h2
      exact (hφd _).comp_hasDerivAt α h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder, one_mul, zero_mul, h0]
    refine (intervalIntegrable_const (c := B' * V * |q.2|)).mono_fun'
      (hmeas.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => hint (q, α))
  have hsub : ∫ q, (φ (T q.2 q.1) - φ q.1.2) ∂μ.prod ν =
      ∫ q, φ (T q.2 q.1) ∂μ.prod ν - ∫ q, φ q.1.2 ∂μ.prod ν :=
    integral_sub (hbdd _ hTs) (hbdd _ (measurable_snd.comp measurable_fst))
  have hlaw0 : μ.map Prod.snd = (stdGauss S).withDensity fun x => ENNReal.ofReal (F 0 x) := by
    rw [← (funext h0 : T 0 = Prod.snd)]
    exact hlaw 0 (by rwa [abs_zero])
  rw [hP, integral_prod _ hi, integral_congr_ae hstep, hsub,
    integral_prod_symm _ (hbdd _ hTs), integral_fun_fst (fun w : L × (S → ℝ) => φ w.2),
    transport_law (hFm 0) (fun x => (hFΛ 0 x).1) measurable_snd hlaw0 hφ.continuous.measurable,
    integral_congr_ae (hν.mono fun y hy => transport_law (hFm y) (fun x => (hFΛ y x).1) (hTm y)
      (hlaw y hy) hφ.continuous.measurable), ← integral_prod_symm _ hFi, integral_prod _ hFi]
  simp only [mul_sub, integral_const_mul, probReal_univ, one_smul]
  rw [integral_sub hF0 (by simpa only [integral_const_mul] using hFi.integral_prod_left)]
  ring

/-! ### Test functions without compact support -/

omit [DecidableEq S] in
private theorem transport_int {f : (S → ℝ) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable f (stdGauss S) :=
  (integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)

omit [DecidableEq S] in
private theorem transport_meas_apply {ψ : (S → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {J : (S → ℝ) → S → ℝ} (hJ : Measurable J) : Measurable fun x => fderiv ℝ ψ x (J x) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := S → ℝ) (F := ℝ)).continuous.measurable.comp
    ((hψ.continuous_fderiv (by simp)).measurable.prodMk hJ)

/-- The weak identity holds for bounded smooth test functions with bounded gradient. -/
private theorem transport_cutoff {G : (S → ℝ) → ℝ} {J : (S → ℝ) → S → ℝ} (hG : Measurable G)
    (hJ : Measurable J) {B B' : ℝ} (hGB : ∀ x, |G x| ≤ B) (hJB : ∀ x, ‖J x‖ ≤ B')
    (h : IsWeakDiv G J) {ψ : (S → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K L : ℝ} (hK : ∀ x, |ψ x| ≤ K)
    (hL : ∀ x, ‖fderiv ℝ ψ x‖ ≤ L) :
    ∫ x, ψ x * G x ∂stdGauss S = -∫ x, fderiv ℝ ψ x (J x) ∂stdGauss S := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hGB 0)
  have hB0' : 0 ≤ B' := (norm_nonneg _).trans (hJB 0)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let f : ContDiffBump (0 : S → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have hfc : HasCompactSupport f := f.hasCompactSupport
  obtain ⟨M, hM⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hfc.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hf1 : ∀ y, |f y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [f.nonneg (x := y)], f.le_one⟩
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc
  have hc0 : ∀ n, 0 < c n := fun n => by simp only [hc]; positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n => by
    simp only [hc]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left n.cast_nonneg)
  have hct : Filter.Tendsto c Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsm : ∀ n, ContDiff ℝ ∞ fun x : S → ℝ => f (c n • x) := fun n =>
    hf.comp (contDiff_const_smul _)
  have hD : ∀ n x, HasFDerivAt (fun x : S → ℝ => ψ x * f (c n • x))
      (ψ x • (c n • fderiv ℝ f (c n • x)) + f (c n • x) • fderiv ℝ ψ x) x := by
    intro n x
    have h1 : HasFDerivAt (fun x : S → ℝ => f (c n • x)) (c n • fderiv ℝ f (c n • x)) x := by
      have h2 := (hf.differentiable (by simp) (c n • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (c n))
      refine h2.congr_fderiv ?_
      ext v
      simp
    exact (hψ.differentiable (by simp) x).hasFDerivAt.mul h1
  have key : ∀ n, ∫ x, (ψ x * f (c n • x)) * G x ∂stdGauss S =
      -∫ x, fderiv ℝ (fun x : S → ℝ => ψ x * f (c n • x)) x (J x) ∂stdGauss S := by
    intro n
    have h1 := h (fun x => ψ x * f (c n • x)) (hψ.mul (hsm n))
      ((hfc.comp_smul (hc0 n).ne').mul_left)
    simpa only [transport_fderiv_eq] using h1
  have hcx : ∀ x : S → ℝ, Filter.Tendsto (fun n => c n • x) Filter.atTop (nhds 0) := fun x => by
    simpa using hct.smul_const x
  have hfx : ∀ x : S → ℝ, Filter.Tendsto (fun n => f (c n • x)) Filter.atTop (nhds 1) := by
    intro x
    have h1 := (hf.continuous.tendsto 0).comp (hcx x)
    have h2 : f (0 : S → ℝ) = 1 := f.eventuallyEq_one.self_of_nhds
    rwa [h2] at h1
  have t1 : Filter.Tendsto (fun n => ∫ x, (ψ x * f (c n • x)) * G x ∂stdGauss S) Filter.atTop
      (nhds (∫ x, ψ x * G x ∂stdGauss S)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K * 1 * B)
      (fun n => ((hψ.mul (hsm n)).continuous.measurable.mul hG).aestronglyMeasurable)
      (integrable_const _) (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hK x) (hf1 _) (norm_nonneg _) hK0) (hGB x) (norm_nonneg _)
        (by positivity)
    · simpa using ((hfx x).const_mul (ψ x)).mul_const (G x)
  have t2 : Filter.Tendsto (fun n => ∫ x, fderiv ℝ (fun x : S → ℝ => ψ x * f (c n • x)) x (J x)
      ∂stdGauss S) Filter.atTop (nhds (∫ x, fderiv ℝ ψ x (J x) ∂stdGauss S)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (K * M + L) * B')
      (fun n => (transport_meas_apply (hψ.mul (hsm n)) hJ).aestronglyMeasurable)
      (integrable_const _) (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [(hD n x).fderiv]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (hJB x) (norm_nonneg _)
          (by positivity))
      · rw [norm_smul, norm_smul]
        refine mul_le_mul (hK x) ?_ (by positivity) hK0
        rw [Real.norm_of_nonneg (hc0 n).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hc1 n)).trans (hM _)
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf1 _)).trans (hL x)
    · have e : ∀ n, fderiv ℝ (fun x : S → ℝ => ψ x * f (c n • x)) x (J x) =
          ψ x * (c n * fderiv ℝ f (c n • x) (J x)) + f (c n • x) * fderiv ℝ ψ x (J x) :=
        fun n => by rw [(hD n x).fderiv]; rfl
      simp only [e]
      have h1 : Filter.Tendsto (fun n => fderiv ℝ f (c n • x) (J x)) Filter.atTop
          (nhds (fderiv ℝ f 0 (J x))) :=
        (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).tendsto 0).comp (hcx x)
      simpa using ((hct.mul h1).const_mul (ψ x)).add ((hfx x).mul_const (fderiv ℝ ψ x (J x)))
  exact tendsto_nhds_unique t1 (by simpa only [key] using t2.neg)

/-! ### The semigroup on bounded functions -/

omit [DecidableEq S] in
private theorem transport_semi_int {f : (S → ℝ) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (t : ℝ) (x : S → ℝ) :
    Integrable (fun z => f (Real.exp (-t) • x + z)) (Measure.pi fun _ : S =>
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1))) :=
  (integrable_const B).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => hB _)

omit [DecidableEq S] in
private theorem transport_semi_affine {f : (S → ℝ) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (t a b : ℝ) (x : S → ℝ) :
    semi t (fun y => a * f y + b) x = a * semi t f x + b := by
  unfold semi Anderson2D.Sampling.ouSemigroup
  rw [integral_add ((transport_semi_int hf hB t x).const_mul a) (integrable_const b),
    integral_const_mul]
  simp

omit [DecidableEq S] in
private theorem transport_semi_basic {f : (S → ℝ) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (semi t f) ∧ ∀ x, |semi t f x| ≤ B := by
  classical
  exact ⟨(semi_basic hf hf hB hB ht ht).1, (semi_basic hf hf hB hB ht ht).2.1⟩

omit [DecidableEq S] in
/-- `P_t f` is smooth with bounded gradient for bounded `f` and `t > 0`. -/
private theorem transport_semi_smooth {f : (S → ℝ) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (semi t f) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖fderiv ℝ (semi t f) x‖ ≤ K := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = min t 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min ht one_pos
  have hr1 : r ≤ 1 := by rw [hr]; exact min_le_right _ _
  have hrt : 0 ≤ t - r := by rw [hr, sub_nonneg]; exact min_le_left _ _
  have hs : semi t f = semi r (semi (t - r) f) := by
    rw [(semi_basic hf hf hB hB hr0.le hrt).2.2.1, add_sub_cancel]
  obtain ⟨hgm, hgB⟩ := transport_semi_basic hf hB hrt
  rw [hs]
  set g := semi (t - r) f
  obtain ⟨C, -, hC⟩ := semi_jet
  refine ⟨(hC S r B g hr0 hr1 hgm hgB).1, ?_⟩
  obtain ⟨C', hC', h⟩ := semi_log_gradient
  obtain ⟨b, hb⟩ : ∃ b, b = |B| + 1 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hgb : ∀ x, |g x| ≤ b := fun x => (hgB x).trans (by rw [hb]; linarith [le_abs_self B])
  set q : (S → ℝ) → ℝ := fun x => (1 / (2 * b)) * g x + 1 / 2 with hq
  have hq01 : ∀ x, 0 ≤ q x ∧ q x ≤ 1 := by
    intro x
    obtain ⟨h1, h2⟩ := abs_le.1 (hgb x)
    have e : q x = (g x + b) / (2 * b) := by rw [hq]; field_simp
    rw [e]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hqm : Measurable q := (hgm.const_mul _).add_const _
  have hqB : ∀ x, |q x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hq01 x).1], (hq01 x).2⟩
  have hgq : semi r g = fun x => (2 * b) * semi r q x + -b := by
    funext x
    rw [← transport_semi_affine hqm hqB]
    congr 1
    funext y
    rw [hq]; field_simp; ring
  have hqs : ContDiff ℝ ∞ (semi r q) := (hC S r 1 q hr0 hr1 hqm hqB).1
  have h2 := h S r 1 q hr0 hr1 one_pos le_rfl hqm hq01
  obtain ⟨M, hM⟩ : ∃ M, M = C' * Real.log (2 / 1) / r * 4 := ⟨_, rfl⟩
  have hM0 : 0 ≤ C' * Real.log (2 / 1) / r := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 / 1 by norm_num)
    positivity
  have h3 : ∀ x i, |fderiv ℝ (semi r q) x (Pi.single i 1)| ≤ √M := by
    intro x i
    refine Real.abs_le_sqrt ?_
    refine (Finset.single_le_sum (f := fun i => (fderiv ℝ (semi r q) x (Pi.single i 1)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ((h2 x).trans ?_)
    rw [hM]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    obtain ⟨h4, h5⟩ := abs_le.1 ((transport_semi_basic hqm hqB hr0.le).2 x)
    nlinarith
  refine ⟨2 * b * (Fintype.card S * √M), by positivity, fun x => ?_⟩
  have h6 : fderiv ℝ (semi r g) x = (2 * b) • fderiv ℝ (semi r q) x := by
    rw [hgq]
    exact (((hqs.differentiable (by simp) x).hasFDerivAt.const_mul (2 * b)).add_const (-b)).fderiv
  rw [h6, norm_smul, Real.norm_of_nonneg (by linarith)]
  refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun v => ?_) (by linarith)
  rw [← transport_fderiv_eq, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (h3 x i) (norm_le_pi_norm v i) (norm_nonneg _) (Real.sqrt_nonneg _)

/-- The gradient commutation `∂_i P_t φ = e^{-t} P_t ∂_i φ`. -/
private theorem transport_semi_grad {φ : (S → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) {K L : ℝ}
    (hK : ∀ x, |φ x| ≤ K) (hL : ∀ x, ‖fderiv ℝ φ x‖ ≤ L) (t : ℝ) (x : S → ℝ) (i : S) :
    fderiv ℝ (semi t φ) x (Pi.single i 1) =
      Real.exp (-t) * semi t (fun y => fderiv ℝ φ y (Pi.single i 1)) x := by
  have hc := hφ.continuous_fderiv (by simp)
  have hm : Measurable fun z => Real.exp (-t) • fderiv ℝ φ (Real.exp (-t) • x + z) := by
    have h0 : Continuous fun z => fderiv ℝ φ (Real.exp (-t) • x + z) := hc.comp (by fun_prop)
    exact (h0.const_smul (Real.exp (-t))).measurable
  have h1 : HasFDerivAt (semi t φ) (∫ z, Real.exp (-t) • fderiv ℝ φ (Real.exp (-t) • x + z)
      ∂(Measure.pi fun _ : S => ProbabilityTheory.gaussianReal 0
        (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1)))) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun (y z : S → ℝ) => φ (Real.exp (-t) • y + z))
      (F' := fun (y z : S → ℝ) => Real.exp (-t) • fderiv ℝ φ (Real.exp (-t) • y + z))
      (bound := fun _ => Real.exp (-t) * L) Filter.univ_mem
      (Filter.Eventually.of_forall fun y =>
        (transport_semi_int hφ.continuous.measurable hK t y).aestronglyMeasurable)
      (transport_semi_int hφ.continuous.measurable hK t x)
      hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z y _ => ?_) (integrable_const _)
      (Filter.Eventually.of_forall fun z y _ => ?_)
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hL _) (Real.exp_pos _).le
    · have h2 := (hφ.differentiable (by simp) (Real.exp (-t) • y + z)).hasFDerivAt.comp y
        (((hasFDerivAt_id y).const_smul (Real.exp (-t))).add_const z)
      refine h2.congr_fderiv ?_
      ext v
      simp
  have hi : Integrable (fun z => Real.exp (-t) • fderiv ℝ φ (Real.exp (-t) • x + z))
      (Measure.pi fun _ : S => ProbabilityTheory.gaussianReal 0
        (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1))) := by
    refine (integrable_const (Real.exp (-t) * L)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hL _) (Real.exp_pos _).le
  rw [h1.fderiv, ContinuousLinearMap.integral_apply hi]
  simp only [smul_apply, smul_eq_mul]
  rw [integral_const_mul]
  rfl

/-- `div_γ (e^{-t} P_t J) = P_t G` for `G = div_γ J`. -/
private theorem transport_semi_div {G : (S → ℝ) → ℝ} {J : (S → ℝ) → S → ℝ} (hG : Measurable G)
    (hJ : Measurable J) {B B' : ℝ} (hGB : ∀ x, |G x| ≤ B) (hJB : ∀ x, ‖J x‖ ≤ B')
    (h : IsWeakDiv G J) {t : ℝ} (ht : 0 < t) :
    IsWeakDiv (semi t G) fun x i => Real.exp (-t) * semi t (fun y => J y i) x := by
  intro φ hφ hc
  obtain ⟨K, hK⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨L, hL⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have hφm := hφ.continuous.measurable
  have hJi : ∀ i, Measurable fun y => J y i := fun i => (measurable_pi_apply i).comp hJ
  have hJiB : ∀ i x, |J x i| ≤ B' := fun i x => (norm_le_pi_norm (J x) i).trans (hJB x)
  have hdm : ∀ i, Measurable fun y => fderiv ℝ φ y (Pi.single i 1) := fun i =>
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  have hdB : ∀ i x, |fderiv ℝ φ x (Pi.single i 1)| ≤ L := fun i x =>
    ((fderiv ℝ φ x).le_opNorm _).trans (by
      rw [Pi.norm_single, norm_one, mul_one]; exact hL x)
  have sym : ∀ {f g : (S → ℝ) → ℝ} {a b : ℝ}, Measurable f → Measurable g → (∀ x, |f x| ≤ a) →
      (∀ x, |g x| ≤ b) →
      ∫ x, semi t f x * g x ∂stdGauss S = ∫ x, f x * semi t g x ∂stdGauss S :=
    fun hf hg ha hb => (semi_basic hf hg (fun x => (ha x).trans (le_max_left _ _))
      (fun x => (hb x).trans (le_max_right _ _)) ht.le ht.le).2.2.2.1
  obtain ⟨hs, M, -, hM⟩ := transport_semi_smooth hφm hK ht
  rw [← sym hφm hG hK hGB, transport_cutoff hG hJ hGB hJB h hs
    (transport_semi_basic hφm hK ht.le).2 hM]
  congr 1
  have e : ∀ x, fderiv ℝ (semi t φ) x (J x) = ∑ i, Real.exp (-t) *
      (semi t (fun y => fderiv ℝ φ y (Pi.single i 1)) x * J x i) := by
    intro x
    rw [← transport_fderiv_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [transport_semi_grad hφ hK hL, mul_assoc]
  simp only [e]
  have bdd : ∀ {f g : (S → ℝ) → ℝ} {a b : ℝ}, Measurable f → Measurable g → (∀ x, |f x| ≤ a) →
      (∀ x, |g x| ≤ b) → Integrable (fun x => f x * g x) (stdGauss S) :=
    fun hf hg ha hb => (transport_int hg hb).bdd_mul hf.aestronglyMeasurable
      (Filter.Eventually.of_forall ha)
  have hPd := fun i => transport_semi_basic (hdm i) (hdB i) ht.le
  have hPJ := fun i => transport_semi_basic (hJi i) (hJiB i) ht.le
  simp only [mul_left_comm (fderiv ℝ φ _ _) (Real.exp (-t))]
  rw [integral_finsetSum _ fun i _ => (bdd (hPd i).1 (hJi i) (hPd i).2 (hJiB i)).const_mul _,
    integral_finsetSum _ fun i _ => (bdd (hdm i) (hPJ i).1 (hdB i) (hPJ i).2).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, sym (hdm i) (hJi i) (hdB i) (hJiB i)]

omit [DecidableEq S] in
/-- The length of `P_t J` is at most the supremum of the length of `J`. -/
private theorem transport_semi_vlen {J : (S → ℝ) → S → ℝ} (hJ : Measurable J) {B : ℝ}
    (hJB : ∀ x, vlen (J x) ≤ B) (t : ℝ) (x : S → ℝ) :
    vlen (fun i => semi t (fun y => J y i) x) ≤ B := by
  have hB0 : 0 ≤ B := (transport_vlen_nonneg _).trans (hJB 0)
  set v : S → ℝ := fun i => semi t (fun y => J y i) x with hv
  have hi : ∀ i, Integrable (fun z => J (Real.exp (-t) • x + z) i) (Measure.pi fun _ : S =>
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1))) :=
    fun i => transport_semi_int ((measurable_pi_apply i).comp hJ)
      (fun y => (transport_abs_le_vlen _ i).trans (hJB y)) t x
  have h1 : vlen v ^ 2 ≤ vlen v * B := by
    calc vlen v ^ 2 = ∑ i, ∫ z, v i * J (Real.exp (-t) • x + z) i ∂(Measure.pi fun _ : S =>
          ProbabilityTheory.gaussianReal 0
            (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1))) := by
          rw [← transport_vlen_sq]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
          rfl
      _ = ∫ z, ∑ i, v i * J (Real.exp (-t) • x + z) i ∂(Measure.pi fun _ : S =>
          ProbabilityTheory.gaussianReal 0
            (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1))) :=
          (integral_finsetSum _ fun i _ => (hi i).const_mul _).symm
      _ ≤ ∫ _, vlen v * B ∂(Measure.pi fun _ : S =>
          ProbabilityTheory.gaussianReal 0
            (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1))) :=
          integral_mono (integrable_finsetSum _ fun i _ => (hi i).const_mul _)
            (integrable_const _) fun z => (transport_dot_le _ _).trans
              (mul_le_mul_of_nonneg_left (hJB _) (transport_vlen_nonneg _))
      _ = vlen v * B := by simp
  rcases (transport_vlen_nonneg v).eq_or_lt with h | h
  · rw [← h]; exact hB0
  · rw [sq] at h1; exact le_of_mul_le_mul_left h1 h

/-! ### The Euler scheme of the flow -/

/-- The velocity `-u/(1 + α w)` of the transport, §46.4 [sub:exposure-4]. -/
def transport_vel (w : (S → ℝ) → ℝ) (u : (S → ℝ) → S → ℝ) (α : ℝ) (x : S → ℝ) : S → ℝ :=
  -((1 + α * w x)⁻¹ • u x)

/-- `k` Euler steps of length `h` for the time dependent field `b`, from the time zero. -/
def transport_euler (b : ℝ → (S → ℝ) → S → ℝ) (h : ℝ) : ℕ → (S → ℝ) → S → ℝ
  | 0, x => x
  | k + 1, x => transport_euler b h k x + h • b (k * h) (transport_euler b h k x)

section Scheme

omit [DecidableEq S]

variable {b : ℝ → (S → ℝ) → S → ℝ} {M L : ℝ}

/-- Two half steps against one step. -/
private theorem transport_euler_step (hL : 0 ≤ L)
    (hbM : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖b α x‖ ≤ M)
    (hbx : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x y, ‖b α x - b α y‖ ≤ L * ‖x - y‖)
    (hbt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖b α x - b β x‖ ≤ L * |α - β|) {η α : ℝ} (hη : 0 ≤ η) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hα' : α + η ∈ Set.Icc (0 : ℝ) 1) (y z : S → ℝ) :
    ‖(y + η • b α y + η • b (α + η) (y + η • b α y)) - (z + (2 * η) • b α z)‖ ≤
      (1 + 2 * η * L) * ‖y - z‖ + L * (1 + M) * η ^ 2 := by
  have e : (y + η • b α y + η • b (α + η) (y + η • b α y)) - (z + (2 * η) • b α z) =
      (y - z) + (2 * η) • (b α y - b α z) + η • ((b (α + η) (y + η • b α y) - b (α + η) y) +
        (b (α + η) y - b α y)) := by
    module
  have h1 : ‖b (α + η) (y + η • b α y) - b (α + η) y‖ ≤ L * (η * M) := by
    refine (hbx _ hα' _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (hbM α hα y) hη
  have h2 : ‖b (α + η) y - b α y‖ ≤ L * η := by
    refine (hbt _ hα' _ hα y).trans_eq ?_
    rw [add_sub_cancel_left, abs_of_nonneg hη]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖(2 * η) • (b α y - b α z)‖ ≤ 2 * η * (L * ‖y - z‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hbx α hα y z) (by positivity)
  have h4 : ‖η • ((b (α + η) (y + η • b α y) - b (α + η) y) + (b (α + η) y - b α y))‖ ≤
      η * (L * (η * M) + L * η) := by
    rw [norm_smul, Real.norm_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) hη
  have h5 := norm_add_le (y - z) ((2 * η) • (b α y - b α z))
  linarith

private theorem transport_growth (hL : 0 ≤ L) {n : ℕ} (hn : 0 < n) :
    (1 + 1 / (n : ℝ) * L) ^ n ≤ Real.exp L := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : 1 + 1 / (n : ℝ) * L ≤ Real.exp (1 / n * L) := by
    linarith [Real.add_one_le_exp (1 / (n : ℝ) * L)]
  refine (pow_le_pow_left₀ (by positivity) h1 n).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp

private theorem transport_euler_double (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hbM : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖b α x‖ ≤ M)
    (hbx : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x y, ‖b α x - b α y‖ ≤ L * ‖x - y‖)
    (hbt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖b α x - b β x‖ ≤ L * |α - β|) {n : ℕ} (hn : 0 < n) (x : S → ℝ) :
    ‖transport_euler b (1 / ((2 * n : ℕ) : ℝ)) (2 * n) x - transport_euler b (1 / (n : ℝ)) n x‖ ≤
      L * (1 + M) * Real.exp L * (1 / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / ((2 * n : ℕ) : ℝ) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have h2η : 1 / (n : ℝ) = 2 * η := by rw [hη]; push_cast; field_simp
  have hnη : 2 * n * η = 1 := by rw [hη]; push_cast; field_simp
  have hq : 1 ≤ 1 + 2 * η * L := le_add_of_nonneg_right (by positivity)
  rw [← hη, h2η]
  have key : ∀ k : ℕ, k ≤ n → ‖transport_euler b η (2 * k) x - transport_euler b (2 * η) k x‖ ≤
      k * (L * (1 + M) * η ^ 2) * (1 + 2 * η * L) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [transport_euler]
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      have h1 := transport_euler_step hL hbM hbx hbt (η := η) (α := 2 * k * η) hη0.le
        ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩
        (transport_euler b η (2 * k) x) (transport_euler b (2 * η) k x)
      have e : transport_euler b η (2 * (k + 1)) x - transport_euler b (2 * η) (k + 1) x =
          (transport_euler b η (2 * k) x + η • b (2 * k * η) (transport_euler b η (2 * k) x) +
            η • b (2 * k * η + η) (transport_euler b η (2 * k) x +
              η • b (2 * k * η) (transport_euler b η (2 * k) x))) -
          (transport_euler b (2 * η) k x + (2 * η) • b (2 * k * η)
            (transport_euler b (2 * η) k x)) := by
        have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        have e2 : ((2 * k + 1 : ℕ) : ℝ) * η = 2 * k * η + η := by push_cast; ring
        have e3 : ((2 * k : ℕ) : ℝ) * η = 2 * k * η := by push_cast; ring
        have e4 : (k : ℝ) * (2 * η) = 2 * k * η := by ring
        rw [e1]
        simp only [transport_euler, e2, e3, e4]
      rw [e]
      refine h1.trans ?_
      have h2 : L * (1 + M) * η ^ 2 ≤
          (L * (1 + M) * η ^ 2) * (1 + 2 * η * L) ^ (k + 1) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)
      have h3 := mul_le_mul_of_nonneg_left ih' (zero_le_one.trans hq)
      calc _ ≤ (1 + 2 * η * L) * (k * (L * (1 + M) * η ^ 2) * (1 + 2 * η * L) ^ k) +
            (L * (1 + M) * η ^ 2) * (1 + 2 * η * L) ^ (k + 1) := add_le_add h3 h2
        _ = _ := by push_cast; ring
  refine (key n le_rfl).trans ?_
  have h4 := transport_growth hL hn
  rw [h2η] at h4
  calc _ ≤ n * (L * (1 + M) * η ^ 2) * Real.exp L :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (L * (1 + M) * Real.exp L) * (2 * n * η * η / 2) := by ring
    _ ≤ (L * (1 + M) * Real.exp L) * (2 * η) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hnη]; linarith

/-- The Euler maps converge. -/
private theorem transport_euler_lim (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hbM : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖b α x‖ ≤ M)
    (hbx : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x y, ‖b α x - b α y‖ ≤ L * ‖x - y‖)
    (hbt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖b α x - b β x‖ ≤ L * |α - β|) :
    ∃ Φ : (S → ℝ) → S → ℝ, ∀ x, Filter.Tendsto
      (fun m : ℕ => transport_euler b (1 / ((2 ^ m : ℕ) : ℝ)) (2 ^ m) x) Filter.atTop
        (nhds (Φ x)) := by
  refine Classical.skolem.1 fun x => cauchySeq_tendsto_of_complete ?_
  refine cauchySeq_of_le_geometric (1 / 2) (L * (1 + M) * Real.exp L) one_half_lt_one fun m => ?_
  rw [dist_comm, dist_eq_norm]
  have h := transport_euler_double hL hM hbM hbx hbt (n := 2 ^ m) (by positivity) x
  have e : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [e]
  refine h.trans_eq ?_
  push_cast
  rw [one_div_pow]

omit [Fintype S] in
private theorem transport_euler_cont (hb : ∀ α ∈ Set.Icc (0 : ℝ) 1, Continuous (b α)) {n : ℕ}
    (hn : 0 < n) : ∀ k ≤ n, Continuous (transport_euler b (1 / (n : ℝ)) k) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  intro k
  induction k with
  | zero => intro _; exact continuous_id
  | succ k ih =>
    intro hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le hk
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 := (hb (k * (1 / (n : ℝ))) ⟨by positivity, by
      rw [mul_one_div]; exact (div_le_one hn').2 hk'⟩).comp h1
    exact h1.add (h2.const_smul (1 / (n : ℝ)))

private theorem transport_euler_dist {K : ℝ} (hb : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, vlen (b α x) ≤ K)
    {C : Set S} (hC : ∀ α x, ∀ i ∉ C, b α x i = 0) {n : ℕ} (hn : 0 < n) (x : S → ℝ) :
    ∀ k ≤ n, vlen (transport_euler b (1 / (n : ℝ)) k x - x) ≤ k * (1 / (n : ℝ) * K) ∧
      ∀ i ∉ C, transport_euler b (1 / (n : ℝ)) k x i = x i := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  intro k
  induction k with
  | zero => intro _; simp [transport_euler, transport_vlen_zero]
  | succ k ih =>
    intro hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le hk
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨?_, fun i hi => ?_⟩
    · have h3 := hb (k * (1 / (n : ℝ))) ⟨by positivity, by
        rw [mul_one_div]; exact (div_le_one hn').2 hk'⟩ (transport_euler b (1 / (n : ℝ)) k x)
      have e : transport_euler b (1 / (n : ℝ)) (k + 1) x - x =
          (transport_euler b (1 / (n : ℝ)) k x - x) +
            (1 / (n : ℝ)) • b (k * (1 / (n : ℝ))) (transport_euler b (1 / (n : ℝ)) k x) := by
        simp only [transport_euler]; abel
      rw [e]
      refine (transport_vlen_add _ _).trans ?_
      rw [transport_vlen_smul, abs_of_nonneg (by positivity)]
      push_cast
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / (n : ℝ))
      linarith
    · simp only [transport_euler, Pi.add_apply, Pi.smul_apply, hC _ _ i hi, smul_zero, add_zero,
        h2 i hi]

end Scheme

/-! ### The law along the scheme -/

omit [DecidableEq S] in
/-- A Lipschitz bound of a smooth field bounds its derivative. -/
private theorem transport_fderiv_le {b : (S → ℝ) → S → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hbx : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (x : S → ℝ) : ‖fderiv ℝ b x‖ ≤ L := by
  have : LipschitzWith ⟨L, hL⟩ b := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact hbx x y
  exact norm_fderiv_le_of_lipschitz ℝ this

omit [DecidableEq S] in
/-- A test function composed with the map `x + s b(x)`. -/
private theorem transport_comp {b : (S → ℝ) → S → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hb : ContDiff ℝ ∞ b) (hbx : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    {ψ : (S → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {Q : ℝ} (hQ : ∀ x, ‖fderiv ℝ ψ x‖ ≤ Q) (s : ℝ) :
    ContDiff ℝ ∞ (fun x => ψ (x + s • b x)) ∧
      (∀ x v, fderiv ℝ (fun x => ψ (x + s • b x)) x v =
        fderiv ℝ ψ (x + s • b x) (v + s • fderiv ℝ b x v)) ∧
      ∀ x, ‖fderiv ℝ (fun x => ψ (x + s • b x)) x‖ ≤ Q * (1 + |s| * L) := by
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
  have hsd : ∀ x v, fderiv ℝ (fun x => ψ (x + s • b x)) x v =
      fderiv ℝ ψ (x + s • b x) (v + s • fderiv ℝ b x v) := by
    intro x v
    have h1 := (hψ.differentiable (by simp) (x + s • b x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add ((hb.differentiable (by simp) x).hasFDerivAt.const_smul s))
    have h2 : fderiv ℝ (fun x => ψ (x + s • b x)) x = _ := h1.fderiv
    rw [h2]
    simp
  refine ⟨hψ.comp (contDiff_id.add (hb.const_smul s)), hsd, fun x => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [hsd, mul_assoc]
  refine ((fderiv ℝ ψ _).le_opNorm _).trans (mul_le_mul (hQ _) ?_ (norm_nonneg _) hQ0)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (((fderiv ℝ b x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (transport_fderiv_le hL hbx x) (norm_nonneg _))) (abs_nonneg _))

/-- One Euler step moves the density `1 + α w` to `1 + (α + h) w` up to `O(h²)`. -/
private theorem transport_law_step {w : (S → ℝ) → ℝ} {u : (S → ℝ) → S → ℝ}
    (hw : Continuous w) (hu : Continuous u) (hw2 : ∀ x, |w x| ≤ 1 / 2) {K M L : ℝ}
    (huK : ∀ x, ‖u x‖ ≤ K) (hdiv : IsWeakDiv w u) (hL : 0 ≤ L)
    {b : (S → ℝ) → S → ℝ} (hb : ContDiff ℝ ∞ b) (hbM : ∀ x, ‖b x‖ ≤ M)
    (hbx : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) {α : ℝ}
    (hbu : ∀ x, (1 + α * w x) • b x = -u x) (hα : α ∈ Set.Icc (0 : ℝ) 1) {h : ℝ} (hh : 0 ≤ h)
    {ψ : (S → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {A Q : ℝ} (hA : ∀ x, |ψ x| ≤ A)
    (hQ : ∀ x, ‖fderiv ℝ ψ x‖ ≤ Q) :
    |∫ x, ψ (x + h • b x) * (1 + α * w x) ∂stdGauss S -
      ∫ x, ψ x * (1 + (α + h) * w x) ∂stdGauss S| ≤ Q * (M + L * K) * h ^ 2 := by
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hbM 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (huK 0)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hψd : ∀ x, HasFDerivAt ψ (fderiv ℝ ψ x) x := fun x =>
    (hψ.differentiable (by simp) x).hasFDerivAt
  have hbL := transport_fderiv_le hL hbx
  have hψ' := hψ.continuous_fderiv (by simp)
  have hb' := hb.continuous_fderiv (by simp)
  have hr : ∀ x, |1 + α * w x| ≤ 2 := fun x => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hw2 x)
    exact abs_le.2 ⟨by nlinarith [hα.1, hα.2], by nlinarith [hα.1, hα.2]⟩
  have hsm := fun s : ℝ => (transport_comp hL hb hbx hψ hQ s).1
  have hsd := fun s : ℝ => (transport_comp hL hb hbx hψ hQ s).2.1
  have hsb := fun s : ℝ => (transport_comp hL hb hbx hψ hQ s).2.2
  have hTc : ∀ s : ℝ, Continuous fun x => x + s • b x := fun s =>
    continuous_id.add (hb.continuous.const_smul s)
  have hwi : ∀ {f : (S → ℝ) → ℝ} {B : ℝ}, Continuous f → (∀ x, |f x| ≤ B) →
      Integrable f (stdGauss S) := fun hf hB => transport_int hf.measurable hB
  -- the derivative in `s`
  have hg : ∀ s : ℝ, HasDerivAt (fun s => ∫ x, ψ (x + s • b x) * (1 + α * w x) ∂stdGauss S)
      (∫ x, fderiv ℝ ψ (x + s • b x) (b x) * (1 + α * w x) ∂stdGauss S) s := by
    intro s
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGauss S)
      (F := fun (s : ℝ) (x : S → ℝ) => ψ (x + s • b x) * (1 + α * w x))
      (F' := fun (s : ℝ) (x : S → ℝ) => fderiv ℝ ψ (x + s • b x) (b x) * (1 + α * w x))
      (bound := fun _ => Q * M * 2) Filter.univ_mem
      (Filter.Eventually.of_forall fun s => ((hψ.continuous.comp (hTc s)).mul
        (by fun_prop)).aestronglyMeasurable) ?_ ?_
      (Filter.Eventually.of_forall fun x s _ => ?_) (integrable_const _)
      (Filter.Eventually.of_forall fun x s _ => ?_)).2
    · refine hwi (B := A * 2) ((hψ.continuous.comp (hTc s)).mul (by fun_prop)) fun x => ?_
      rw [abs_mul]
      exact mul_le_mul (hA _) (hr x) (abs_nonneg _) hA0
    · exact (((hψ'.comp (hTc s)).clm_apply hb.continuous).mul (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (((fderiv ℝ ψ _).le_opNorm _).trans
        (mul_le_mul (hQ _) (hbM x) (norm_nonneg _) hQ0)) (hr x) (norm_nonneg _) (by positivity)
    · have h1 : HasDerivAt (fun s : ℝ => x + s • b x) (b x) s := by
        simpa using ((hasDerivAt_id s).smul_const (b x)).const_add x
      exact ((hψd _).comp_hasDerivAt s h1).mul_const _
  have hgs : ∀ s ∈ Set.Icc 0 h, |∫ x, fderiv ℝ ψ (x + s • b x) (b x) * (1 + α * w x) ∂stdGauss S -
      ∫ x, ψ x * w x ∂stdGauss S| ≤ Q * (M + L * K) * h := by
    intro s hs
    have c1 : Continuous fun x => fderiv ℝ (fun x => ψ (x + s • b x)) x (u x) :=
      ((hsm s).continuous_fderiv (by simp)).clm_apply hu
    have c2 : Continuous fun x => s * fderiv ℝ ψ (x + s • b x) (fderiv ℝ b x (u x)) :=
      ((hψ'.comp (hTc s)).clm_apply (hb'.clm_apply hu)).const_mul s
    have c3 : Continuous fun x => ψ (x + s • b x) * w x := (hψ.continuous.comp (hTc s)).mul hw
    have c4 : Continuous fun x => ψ x * w x := hψ.continuous.mul hw
    have b2 : ∀ x, |s * fderiv ℝ ψ (x + s • b x) (fderiv ℝ b x (u x))| ≤ h * (Q * (L * K)) := by
      intro x
      rw [abs_mul, abs_of_nonneg hs.1]
      refine mul_le_mul hs.2 (((fderiv ℝ ψ _).le_opNorm _).trans
        (mul_le_mul (hQ _) (((fderiv ℝ b x).le_opNorm _).trans
          (mul_le_mul (hbL x) (huK x) (norm_nonneg _) hL)) (norm_nonneg _) hQ0))
        (abs_nonneg _) hh
    have i1 : Integrable (fun x => fderiv ℝ (fun x => ψ (x + s • b x)) x (u x)) (stdGauss S) :=
      hwi (B := Q * (1 + |s| * L) * K) c1 fun x => ((fderiv ℝ _ x).le_opNorm _).trans
        (mul_le_mul (hsb s x) (huK x) (norm_nonneg _) (by positivity))
    have i2 := hwi c2 b2
    have i3 : Integrable (fun x => ψ (x + s • b x) * w x) (stdGauss S) :=
      hwi (B := A * (1 / 2)) c3 fun x => by
        rw [abs_mul]; exact mul_le_mul (hA _) (hw2 x) (abs_nonneg _) hA0
    have i4 : Integrable (fun x => ψ x * w x) (stdGauss S) :=
      hwi (B := A * (1 / 2)) c4 fun x => by
        rw [abs_mul]; exact mul_le_mul (hA _) (hw2 x) (abs_nonneg _) hA0
    have e1 : ∀ x, fderiv ℝ ψ (x + s • b x) (b x) * (1 + α * w x) =
        s * fderiv ℝ ψ (x + s • b x) (fderiv ℝ b x (u x)) -
          fderiv ℝ (fun x => ψ (x + s • b x)) x (u x) := by
      intro x
      rw [hsd, map_add, map_smul, smul_eq_mul, mul_comm (fderiv ℝ ψ _ (b x)), ← smul_eq_mul,
        ← map_smul, hbu, map_neg]
      ring
    have e2 := transport_cutoff hw.measurable hu.measurable hw2 huK hdiv (hsm s)
      (fun x => hA _) (hsb s)
    simp only [e1]
    rw [integral_sub i2 i1, sub_eq_add_neg (∫ x, _ ∂stdGauss S), ← e2, add_sub_assoc,
      ← integral_sub i3 i4]
    have b3 : ∀ x, ‖ψ (x + s • b x) * w x - ψ x * w x‖ ≤ Q * (h * M) := by
      intro x
      rw [← sub_mul, norm_mul]
      have h1 : ‖ψ (x + s • b x) - ψ x‖ ≤ Q * ‖(x + s • b x) - x‖ :=
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := Set.univ)
          (fun y _ => (hψd y).hasFDerivWithinAt) (fun y _ => hQ y) convex_univ
          (Set.mem_univ _) (Set.mem_univ _)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at h1
      have h2 : ‖ψ (x + s • b x) - ψ x‖ ≤ Q * (h * M) :=
        h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hs.2 (hbM x) (norm_nonneg _) hh) hQ0)
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h2
      exact (hw2 x).trans (by norm_num)
    have h5 : |∫ x, s * fderiv ℝ ψ (x + s • b x) (fderiv ℝ b x (u x)) ∂stdGauss S| ≤
        h * (Q * (L * K)) :=
      (norm_integral_le_of_norm_le_const (μ := stdGauss S)
        (f := fun x => s * fderiv ℝ ψ (x + s • b x) (fderiv ℝ b x (u x)))
        (Filter.Eventually.of_forall b2)).trans_eq (by simp)
    have h6 : |∫ x, (ψ (x + s • b x) * w x - ψ x * w x) ∂stdGauss S| ≤ Q * (h * M) :=
      (norm_integral_le_of_norm_le_const (μ := stdGauss S)
        (Filter.Eventually.of_forall b3)).trans_eq (by simp)
    refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans_eq (by ring))
  have hfin := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.Icc 0 h)
    (f := fun s => ∫ x, ψ (x + s • b x) * (1 + α * w x) ∂stdGauss S -
      s * ∫ x, ψ x * w x ∂stdGauss S) (C := Q * (M + L * K) * h)
    (fun s _ => ((hg s).sub ((hasDerivAt_id s).mul_const _)).hasDerivWithinAt)
    (fun s hs => by rw [one_mul]; exact hgs s hs) (convex_Icc 0 h)
    (Set.left_mem_Icc.2 hh) (Set.right_mem_Icc.2 hh)
  have j1 : Integrable (fun x => ψ x * (1 + α * w x)) (stdGauss S) :=
    hwi (B := A * 2) (hψ.continuous.mul (by fun_prop)) fun x => by
      rw [abs_mul]; exact mul_le_mul (hA _) (hr x) (abs_nonneg _) hA0
  have j2 : Integrable (fun x => ψ x * w x) (stdGauss S) :=
    hwi (B := A * (1 / 2)) (hψ.continuous.mul hw) fun x => by
      rw [abs_mul]; exact mul_le_mul (hA _) (hw2 x) (abs_nonneg _) hA0
  have e : ∫ x, ψ x * (1 + (α + h) * w x) ∂stdGauss S =
      ∫ x, ψ x * (1 + α * w x) ∂stdGauss S + h * ∫ x, ψ x * w x ∂stdGauss S := by
    rw [← integral_const_mul, ← integral_add j1 (j2.const_mul h)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; ring)
  rw [e]
  simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_of_nonneg hh] at hfin
  rw [Real.norm_eq_abs] at hfin
  calc _ = _ := by congr 1; ring
    _ ≤ _ := hfin
    _ = _ := by ring

/-- The law of the Euler maps against bounded smooth functions with bounded gradient. -/
private theorem transport_law_euler {w : (S → ℝ) → ℝ} {u : (S → ℝ) → S → ℝ}
    (hw : Continuous w) (hu : Continuous u) (hw2 : ∀ x, |w x| ≤ 1 / 2) {K M L : ℝ}
    (huK : ∀ x, ‖u x‖ ≤ K) (hdiv : IsWeakDiv w u) (hL : 0 ≤ L)
    {b : ℝ → (S → ℝ) → S → ℝ} (hb : ∀ α ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ ∞ (b α))
    (hbM : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖b α x‖ ≤ M)
    (hbx : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x y, ‖b α x - b α y‖ ≤ L * ‖x - y‖)
    (hbu : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, (1 + α * w x) • b α x = -u x) {n : ℕ} (hn : 0 < n)
    {A : ℝ} : ∀ k ≤ n, ∀ (Q : ℝ) (ψ : (S → ℝ) → ℝ), ContDiff ℝ ∞ ψ → (∀ x, |ψ x| ≤ A) →
      (∀ x, ‖fderiv ℝ ψ x‖ ≤ Q) →
      |∫ x, ψ (transport_euler b (1 / (n : ℝ)) k x) ∂stdGauss S -
        ∫ x, ψ x * (1 + k * (1 / (n : ℝ)) * w x) ∂stdGauss S| ≤
          k * (Q * (1 + 1 / (n : ℝ) * L) ^ k * (M + L * K) * (1 / (n : ℝ)) ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hbM 0 ⟨le_rfl, zero_le_one⟩ 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (huK 0)
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / (n : ℝ) := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  rw [← hh]
  intro k
  induction k with
  | zero => intro _ Q ψ _ _ _; simp [transport_euler]
  | succ k ih =>
    intro hk Q ψ hψ hA hQ
    have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le hk
    have hα : (k : ℝ) * h ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [hh, mul_one_div]; exact (div_le_one hn').2 hk'⟩
    obtain ⟨c1, -, c3⟩ := transport_comp hL (hb _ hα) (hbx _ hα) hψ hQ h
    rw [abs_of_pos hh0] at c3
    have h1 := ih (Nat.le_of_succ_le hk) (Q * (1 + h * L)) (fun y => ψ (y + h • b (k * h) y)) c1
      (fun _ => hA _) c3
    have h2 := transport_law_step hw hu hw2 huK hdiv hL (hb _ hα) (hbM _ hα) (hbx _ hα)
      (hbu _ hα) hα hh0.le hψ hA hQ
    have e : (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
    rw [e] at h2
    have h3 : (1 : ℝ) ≤ (1 + h * L) ^ (k + 1) :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have h4 : Q * (M + L * K) * h ^ 2 ≤ Q * (M + L * K) * h ^ 2 * (1 + h * L) ^ (k + 1) :=
      le_mul_of_one_le_right (by positivity) h3
    refine (abs_sub_le _ _ _).trans ((add_le_add h1 (h2.trans h4)).trans_eq ?_)
    push_cast
    ring

/-! ### The law of the limit -/

omit [DecidableEq S] in
private theorem transport_charFun {m : Measure (S → ℝ)} [IsFiniteMeasure m]
    (L : StrongDual ℝ (S → ℝ)) :
    charFunDual m L = ((∫ x, Real.cos (L x) ∂m : ℝ) : ℂ) +
      ((∫ x, Real.sin (L x) ∂m : ℝ) : ℂ) * Complex.I := by
  have hc : Integrable (fun x => Real.cos (L x)) m :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => Real.abs_cos_le_one _)
  have hs : Integrable (fun x => Real.sin (L x)) m :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => Real.abs_sin_le_one _)
  have e : ∀ f : (S → ℝ) → ℝ, ((∫ x, f x ∂m : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂m := fun f =>
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [charFunDual_apply, e, e, ← integral_mul_const,
    ← integral_add hc.ofReal (hs.ofReal.mul_const _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Complex.exp_mul_I]

omit [DecidableEq S] in
/-- Finite measures with the same integrals of bounded smooth functions with bounded gradient. -/
private theorem transport_ext {m m' : Measure (S → ℝ)} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : ∀ ψ : (S → ℝ) → ℝ, ContDiff ℝ ∞ ψ → (∀ x, |ψ x| ≤ 1) →
      (∃ Q, ∀ x, ‖fderiv ℝ ψ x‖ ≤ Q) → ∫ x, ψ x ∂m = ∫ x, ψ x ∂m') : m = m' := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [transport_charFun, transport_charFun,
    h (fun x => Real.cos (L x)) (Real.contDiff_cos.comp L.contDiff)
      (fun x => Real.abs_cos_le_one _) ⟨‖L‖, fun x => ?_⟩,
    h (fun x => Real.sin (L x)) (Real.contDiff_sin.comp L.contDiff)
      (fun x => Real.abs_sin_le_one _) ⟨‖L‖, fun x => ?_⟩]
  · rw [(L.hasFDerivAt.sin).fderiv, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [(L.hasFDerivAt.cos).fderiv, norm_smul, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

/-- The flow of `-u/(1 + α w)` for smooth `w = div_γ u` carries the Gaussian law to the density
`1 + w`. -/
private theorem transport_flow {w : (S → ℝ) → ℝ} {u : (S → ℝ) → S → ℝ}
    (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u) (hw2 : ∀ x, |w x| ≤ 1 / 2) {K : ℝ}
    (huK : ∀ x, vlen (u x) ≤ K) {Lw Lu : ℝ} (hLw : 0 ≤ Lw) (hLu : 0 ≤ Lu)
    (hwL : ∀ x y, |w x - w y| ≤ Lw * ‖x - y‖) (huL : ∀ x y, ‖u x - u y‖ ≤ Lu * ‖x - y‖)
    (C : Set S) (huC : ∀ x, ∀ i ∉ C, u x i = 0) (hdiv : IsWeakDiv w u) :
    ∃ Φ : (S → ℝ) → S → ℝ, Measurable Φ ∧ (∀ x, vlen (Φ x - x) ≤ 2 * K) ∧
      (∀ x, ∀ i ∉ C, Φ x i = x i) ∧
      (stdGauss S).map Φ = (stdGauss S).withDensity fun x => ENNReal.ofReal (1 + w x) := by
  have hK0 : 0 ≤ K := (transport_vlen_nonneg _).trans (huK 0)
  have huK' : ∀ x, ‖u x‖ ≤ K := fun x => (transport_norm_le_vlen _).trans (huK x)
  set b := transport_vel w u with hb
  -- the denominator
  have hr : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, 1 / 2 ≤ 1 + α * w x := fun α hα x => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hw2 x)
    nlinarith [hα.1, hα.2]
  have hr0 : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 < 1 + α * w x := fun α hα x =>
    one_half_pos.trans_le (hr α hα x)
  have hri : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, (1 + α * w x)⁻¹ ≤ 2 := fun α hα x => by
    simpa using inv_anti₀ one_half_pos (hr α hα x)
  have hri0 : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ (1 + α * w x)⁻¹ := fun α hα x =>
    (inv_pos.2 (hr0 α hα x)).le
  have hdiff : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ x y,
      |(1 + α * w x)⁻¹ - (1 + β * w y)⁻¹| ≤ 4 * |β * w y - α * w x| := by
    intro α hα β hβ x y
    have e : (1 + α * w x)⁻¹ - (1 + β * w y)⁻¹ =
        ((1 + α * w x)⁻¹ * (1 + β * w y)⁻¹) * (β * w y - α * w x) := by
      have h1 := (hr0 α hα x).ne'
      have h2 := (hr0 β hβ y).ne'
      field_simp
      ring
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg (hri0 α hα x) (hri0 β hβ y))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (mul_le_mul (hri α hα x) (hri β hβ y) (hri0 β hβ y) zero_le_two).trans_eq (by norm_num)
  have hbv : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, vlen (b α x) ≤ 2 * K := by
    intro α hα x
    have e : b α x = (-(1 + α * w x)⁻¹) • u x := (neg_smul _ _).symm
    rw [e, transport_vlen_smul, abs_neg, abs_of_nonneg (hri0 α hα x)]
    exact mul_le_mul (hri α hα x) (huK x) (transport_vlen_nonneg _) zero_le_two
  have hbM : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖b α x‖ ≤ 2 * K := fun α hα x =>
    (transport_norm_le_vlen _).trans (hbv α hα x)
  have hbC : ∀ α x, ∀ i ∉ C, b α x i = 0 := fun α x i hi => by
    simp [hb, transport_vel, huC x i hi]
  have hbu : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, (1 + α * w x) • b α x = -u x := fun α hα x => by
    rw [hb, transport_vel, smul_neg, smul_inv_smul₀ (hr0 α hα x).ne']
  have hbs : ∀ α ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ ∞ (b α) := fun α hα =>
    (((contDiff_const.add (contDiff_const.mul hw)).inv fun x => (hr0 α hα x).ne').smul hu).neg
  obtain ⟨L, hLdef⟩ : ∃ L, L = 2 * Lu + 4 * Lw * K + 2 * K := ⟨_, rfl⟩
  have hL : 0 ≤ L := by rw [hLdef]; positivity
  have hbx : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ x y, ‖b α x - b α y‖ ≤ L * ‖x - y‖ := by
    intro α hα x y
    have e : b α x - b α y = -((1 + α * w x)⁻¹ • (u x - u y) +
        ((1 + α * w x)⁻¹ - (1 + α * w y)⁻¹) • u y) := by
      simp only [hb, transport_vel]; module
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hri0 α hα x), Real.norm_eq_abs]
    have h1 := mul_le_mul (hri α hα x) (huL x y) (norm_nonneg _) zero_le_two
    have h2 : |(1 + α * w x)⁻¹ - (1 + α * w y)⁻¹| ≤ 4 * (Lw * ‖x - y‖) := by
      refine (hdiff α hα α hα x y).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [← mul_sub, abs_mul, abs_of_nonneg hα.1, abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) hα.2).trans (hwL x y)
    have h3 := mul_le_mul h2 (huK' y) (norm_nonneg _) (by positivity)
    have h4 : 0 ≤ 2 * K * ‖x - y‖ := by positivity
    rw [hLdef]
    linarith
  have hbt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖b α x - b β x‖ ≤ L * |α - β| := by
    intro α hα β hβ x
    have e : b α x - b β x = -(((1 + α * w x)⁻¹ - (1 + β * w x)⁻¹) • u x) := by
      simp only [hb, transport_vel]; module
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs]
    have h2 : |(1 + α * w x)⁻¹ - (1 + β * w x)⁻¹| ≤ 4 * (|α - β| * (1 / 2)) := by
      refine (hdiff α hα β hβ x x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [← sub_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hw2 x) (abs_nonneg _)
    have h3 := mul_le_mul h2 (huK' x) (norm_nonneg _) (by positivity)
    have h4 : 0 ≤ (2 * Lu + 4 * Lw * K) * |α - β| := by positivity
    rw [hLdef]
    linarith
  obtain ⟨Φ, hΦ⟩ := transport_euler_lim hL (by positivity) hbM hbx hbt
  have hpos : ∀ m : ℕ, 0 < 2 ^ m := fun m => by positivity
  have hEm : ∀ m : ℕ, Measurable (transport_euler b (1 / ((2 ^ m : ℕ) : ℝ)) (2 ^ m)) := fun m =>
    (transport_euler_cont (fun α hα => (hbs α hα).continuous) (hpos m) _ le_rfl).measurable
  have hΦm : Measurable Φ := measurable_of_tendsto_metrizable hEm (tendsto_pi_nhds.2 hΦ)
  refine ⟨Φ, hΦm, fun x => ?_, fun x i hi => ?_, ?_⟩
  · refine le_of_tendsto ((transport_vlen_cont.tendsto _).comp ((hΦ x).sub_const x))
      (Filter.Eventually.of_forall fun m => ?_)
    refine (transport_euler_dist hbv hbC (hpos m) x _ le_rfl).1.trans_eq ?_
    have : ((2 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos m).ne'
    field_simp
  · have h1 := (tendsto_pi_nhds.1 (hΦ x)) i
    simp only [(transport_euler_dist hbv hbC (hpos _) x _ le_rfl).2 i hi] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · have hw0 : ∀ x, 0 ≤ 1 + w x := fun x => by linarith [(abs_le.1 (hw2 x)).1]
    have hwc := hw.continuous
    have hwi : Integrable (fun x => 1 + w x) (stdGauss S) :=
      transport_int (by fun_prop) (B := 2) fun x => by
        obtain ⟨h1, h2⟩ := abs_le.1 (hw2 x)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have : IsFiniteMeasure ((stdGauss S).withDensity fun x => ENNReal.ofReal (1 + w x)) :=
      isFiniteMeasure_withDensity_ofReal hwi.2
    have : IsFiniteMeasure ((stdGauss S).map Φ) := by infer_instance
    refine transport_ext fun ψ hψ hψ1 ⟨Q, hQ⟩ => ?_
    have hψc := hψ.continuous
    have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
    rw [integral_map hΦm.aemeasurable hψc.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul, mul_comm (1 + w _)]
    have t1 : Filter.Tendsto (fun m : ℕ => ∫ x, ψ (transport_euler b (1 / ((2 ^ m : ℕ) : ℝ))
        (2 ^ m) x) ∂stdGauss S) Filter.atTop (nhds (∫ x, ψ (Φ x) ∂stdGauss S)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun m => (hψc.measurable.comp (hEm m)).aestronglyMeasurable) (integrable_const _)
        (fun m => Filter.Eventually.of_forall fun x => hψ1 _)
        (Filter.Eventually.of_forall fun x => (hψc.tendsto _).comp (hΦ x))
    refine tendsto_nhds_unique t1 ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have t2 : Filter.Tendsto (fun m : ℕ => (Q * Real.exp L * (2 * K + L * K)) * (1 / 2 : ℝ) ^ m)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        one_half_lt_one).const_mul (Q * Real.exp L * (2 * K + L * K))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) t2
    have h1 := transport_law_euler hwc hu.continuous hw2 huK' hdiv hL hbs hbM hbx hbu (hpos m)
      _ le_rfl Q ψ hψ hψ1 hQ
    have h2 := transport_growth hL (hpos m)
    have hn : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_pos.2 (hpos m)
    have e1 : ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ)) = 1 := by field_simp
    rw [e1] at h1
    simp only [one_mul] at h1
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    calc _ ≤ ((2 ^ m : ℕ) : ℝ) * (Q * Real.exp L * (2 * K + L * K) *
          (1 / ((2 ^ m : ℕ) : ℝ)) ^ 2) := by gcongr
      _ = (Q * Real.exp L * (2 * K + L * K)) * (((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ))) *
          (1 / ((2 ^ m : ℕ) : ℝ)) := by ring
      _ = _ := by rw [e1, mul_one, one_div_pow]; push_cast; ring

/-! ### The transport -/

omit [DecidableEq S] in
private theorem transport_vlen_sum {J : Type} (s : Finset J) (a : J → ℝ) (v : J → S → ℝ) {B : ℝ}
    (hv : ∀ j, vlen (v j) ≤ B) : vlen (∑ j ∈ s, a j • v j) ≤ (∑ j ∈ s, |a j|) * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [transport_vlen_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mul]
    refine (transport_vlen_add _ _).trans (add_le_add ?_ ih)
    rw [transport_vlen_smul]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

/-- Finite linear combinations of weak identities. -/
private theorem transport_div_sum {J : Type} [Fintype J] (a : J → ℝ) {G : J → (S → ℝ) → ℝ}
    {U : J → (S → ℝ) → S → ℝ} (hG : ∀ j, Measurable (G j)) (hU : ∀ j, Measurable (U j))
    {B B' : ℝ} (hGB : ∀ j x, |G j x| ≤ B) (hUB : ∀ j x, ‖U j x‖ ≤ B')
    (h : ∀ j, IsWeakDiv (G j) (U j)) :
    IsWeakDiv (fun x => ∑ j, a j * G j x) fun x => ∑ j, a j • U j x := by
  intro φ hφ hc
  obtain ⟨K, hK⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨L, hL⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have h' := fun j => h j φ hφ hc
  simp only [transport_fderiv_eq] at h' ⊢
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm (φ _)]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have i1 : ∀ j, Integrable (fun x => φ x * G j x) (stdGauss S) := fun j =>
    (transport_int (hG j) (hGB j)).bdd_mul hφ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hK)
  have i2 : ∀ j, Integrable (fun x => fderiv ℝ φ x (U j x)) (stdGauss S) := fun j =>
    transport_int (transport_meas_apply hφ (hU j)) (B := L * B') fun x =>
      ((fderiv ℝ φ x).le_opNorm _).trans (mul_le_mul (hL x) (hUB j x) (norm_nonneg _) hL0)
  rw [integral_finsetSum _ fun j _ => (i1 j).const_mul _,
    integral_finsetSum _ fun j _ => (i2 j).const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_const_mul, h' j, mul_neg]

omit [DecidableEq S] in
/-- A smooth function with bounded gradient is Lipschitz. -/
private theorem transport_lip {f : (S → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) {K : ℝ}
    (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ K) (x y : S → ℝ) : |f x - f y| ≤ K * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := Set.univ)
    (fun z _ => (hf.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ => hK z) convex_univ (Set.mem_univ _) (Set.mem_univ _)

/-- The transport of §46.4 [sub:exposure-4]: positive times `t_j`, weights `c_j` with
`Σ |c_j| ≤ A`, a bounded function `G` with a weak current of length at most `B` supported on `C`,
and `p A sup |G| ≤ 1/2`. A measurable map moves every point by at most `2 p A B` in the
coordinates of `C` and carries the Gaussian law to the density `1 + p Σ_j c_j P_{t_j} G`. -/
theorem exists_transport {J : Type} [Fintype J] (t c : J → ℝ) (ht : ∀ j, 0 < t j) {A B B' p : ℝ}
    (hA : ∑ j, |c j| ≤ A) (hp : 0 ≤ p) {G : (S → ℝ) → ℝ} (hG : Measurable G)
    (hGB : ∀ x, |G x| ≤ B') (hsmall : p * A * B' ≤ 1 / 2) {Jc : (S → ℝ) → S → ℝ}
    (hJ : Measurable Jc) (hJB : ∀ x, vlen (Jc x) ≤ B) (C : Set S) (hJC : ∀ x, ∀ i ∉ C, Jc x i = 0)
    (hdiv : IsWeakDiv G Jc) :
    ∃ Φ : (S → ℝ) → S → ℝ, Measurable Φ ∧ (∀ x, vlen (Φ x - x) ≤ 2 * p * A * B) ∧
      (∀ x, ∀ i ∉ C, Φ x i = x i) ∧
      (stdGauss S).map Φ = (stdGauss S).withDensity fun x =>
        ENNReal.ofReal (1 + p * ∑ j, c j * semi (t j) G x) := by
  have hB0 : 0 ≤ B := (transport_vlen_nonneg _).trans (hJB 0)
  have hB0' : 0 ≤ B' := (abs_nonneg _).trans (hGB 0)
  have hJn : ∀ x, ‖Jc x‖ ≤ B := fun x => (transport_norm_le_vlen _).trans (hJB x)
  have hJi : ∀ i, Measurable fun y => Jc y i := fun i => (measurable_pi_apply i).comp hJ
  have hJiB : ∀ i x, |Jc x i| ≤ B := fun i x => (transport_abs_le_vlen _ i).trans (hJB x)
  have hac : ∑ j, |p * c j| ≤ p * A := by
    simp only [abs_mul, abs_of_nonneg hp, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hA hp
  -- the current of one time
  set U : J → (S → ℝ) → S → ℝ := fun j x i =>
    Real.exp (-t j) * semi (t j) (fun y => Jc y i) x with hU
  have hUv : ∀ j x, vlen (U j x) ≤ B := by
    intro j x
    have e : U j x = Real.exp (-t j) • fun i => semi (t j) (fun y => Jc y i) x := rfl
    rw [e, transport_vlen_smul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (transport_vlen_nonneg _)
      (Real.exp_le_one_iff.2 (by linarith [ht j]))).trans (transport_semi_vlen hJ hJB _ x)
  have hUs : ∀ j i, ContDiff ℝ ∞ fun x => U j x i := fun j i =>
    contDiff_const.mul (transport_semi_smooth (hJi i) (hJiB i) (ht j)).1
  have hUs' : ∀ j, ContDiff ℝ ∞ (U j) := fun j => contDiff_pi.2 (hUs j)
  have hGs : ∀ j, ContDiff ℝ ∞ (semi (t j) G) := fun j => (transport_semi_smooth hG hGB (ht j)).1
  have hGb : ∀ j x, |semi (t j) G x| ≤ B' := fun j =>
    (transport_semi_basic hG hGB (ht j).le).2
  choose Lg hLg0 hLg using fun j => (transport_semi_smooth hG hGB (ht j)).2
  choose Lj hLj0 hLj using fun j i => (transport_semi_smooth (hJi i) (hJiB i) (ht j)).2
  have hdiv' : IsWeakDiv (fun x => ∑ j, (p * c j) * semi (t j) G x)
      fun x => ∑ j, (p * c j) • U j x :=
    transport_div_sum _ (fun j => (hGs j).continuous.measurable)
      (fun j => (hUs' j).continuous.measurable) hGb
      (fun j x => (transport_norm_le_vlen _).trans (hUv j x))
      fun j => transport_semi_div hG hJ hGB hJn hdiv (ht j)
  obtain ⟨Φ, h1, h2, h3, h4⟩ := transport_flow (K := p * A * B)
    (w := fun x => ∑ j, (p * c j) * semi (t j) G x) (u := fun x => ∑ j, (p * c j) • U j x)
    (ContDiff.sum fun j _ => contDiff_const.mul (hGs j))
    (ContDiff.sum fun j _ => (hUs' j).const_smul (p * c j))
    (fun x => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hsmall)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hac hB0')
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hGb j x) (abs_nonneg _))
    (fun x => (transport_vlen_sum _ _ _ fun j => hUv j x).trans
      (mul_le_mul_of_nonneg_right hac hB0))
    (Lw := ∑ j, |p * c j| * Lg j) (Lu := ∑ j, |p * c j| * ∑ i, Lj j i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hLg0 j))
    (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun i _ => hLj0 j i))
    (fun x y => by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (transport_lip (hGs j) (hLg j) x y) (abs_nonneg _))
    (fun x y => by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (mul_nonneg
        (Finset.sum_nonneg fun i _ => hLj0 j i) (norm_nonneg _))).2 fun i => ?_) (abs_nonneg _)
      have h5 := transport_lip (transport_semi_smooth (hJi i) (hJiB i) (ht j)).1 (hLj j i) x y
      have h6 : Lj j i ≤ ∑ i, Lj j i :=
        Finset.single_le_sum (fun i _ => hLj0 j i) (Finset.mem_univ i)
      rw [Pi.sub_apply, hU, ← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.2 (by linarith [ht j]))).trans (h5.trans ?_)
      exact mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
    C (fun x i hi => by
      have h7 : ∀ j, semi (t j) (fun y => Jc y i) x = 0 := fun j => by
        have h8 : (fun y => Jc y i) = fun _ => 0 := funext fun y => hJC y i hi
        rw [h8]
        simp [semi, Anderson2D.Sampling.ouSemigroup]
      simp [hU, h7]) hdiv'
  refine ⟨Φ, h1, fun x => (h2 x).trans_eq (by ring), h3, ?_⟩
  rw [h4]
  simp only [Finset.mul_sum, mul_assoc]

end AndersonEdge.Exposure
