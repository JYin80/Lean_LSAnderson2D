module

public import AndersonEdge.Curve.Kernel
public import AndersonEdge.Curve.Smooth
public import AndersonEdge.Volume.Distance

/-!
# Tests of the energy and of the curve

The tests of the energy near `v` with a free bound, §69.5 [ss:limit:5], and the integral of a test
of the curve against the intensity kernel, §69.3 [ss:limit:3].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- An energy test supported in `[v - 1, v + 1]` with sup norm and Lipschitz constant at most `Λ`,
§69.4 [ss:limit:4] and §69.5 [ss:limit:5]; `Λ = 1` is the normalized test. -/
structure IsScaledTest (v Λ : ℝ) (z : ℝ → ℝ) : Prop where
  /-- The sup norm is at most `Λ`. -/
  bound : ∀ u, |z u| ≤ Λ
  /-- The Lipschitz constant is at most `Λ`. -/
  lip : ∀ u w, |z u - z w| ≤ Λ * |u - w|
  /-- The support is in `[v - 1, v + 1]`. -/
  supp : ∀ u, 1 < |u - v| → z u = 0

variable {l : ℕ} [NeZero l]

/-- The integral `μ_{h,s}(v)(G)` of a test of the curve for the torus of scaled side `s = lh`,
§69.3 [ss:limit:3]. -/
def curveMean (sg h : ℝ) (l : ℕ) [NeZero l] (G : Curve → ℝ) (v : ℝ) : ℝ :=
  ∫ F, G F ∂curveKernel sg h l v

/-- The weight `z(v_j) G(F_{f_j})` of a state on the upper branch, §69.4 [ss:limit:4]. -/
def testWeight (h : ℝ) (z : ℝ → ℝ) (G : Curve → ℝ) (e : ℝ) (ψ : Site l → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (z (branchCoord 1 h e)) * ENNReal.ofReal (G (torusCurve h ψ))

/-- A Borel function of the curve is a mark of the state. -/
theorem isMark_curve {h : ℝ} (hh : 0 < h) {β : Type*} [MeasurableSpace β] {H : Curve → β}
    (hH : Measurable H) : IsMark fun (_ : Site l → ℝ) ψ => H (torusCurve h ψ) := by
  refine ⟨hH.comp ((measurable_torusCurve hh).comp measurable_snd), fun _ ψ c hc => ?_⟩
  exact congrArg H
    (torusCurve_congr h fun x => by rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])

/-- The integral of a test of the curve is (69.4) [disp:limit:4] at the mark `G(F_f)`. -/
theorem curveMean_eq (sg : ℝ) {h : ℝ} (hh : 0 < h) {G : Curve → ℝ} (hG : IsBLTest G) :
    curveMean sg h l G = kernelMean (l := l) sg h fun _ ψ => G (torusCurve h ψ) := by
  funext v
  obtain ⟨hf, hv⟩ := curveKernel_spec (l := l) sg hh v
  have hm : Measurable G := hG.lip.continuous.measurable
  have hi : Integrable G (curveKernel sg h l v) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun F => hG.bound F)
  rw [curveMean, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    hv _ hm.ennreal_ofReal, hv (fun F => ENNReal.ofReal (-G F)) hm.neg.ennreal_ofReal, kernelMean]

/-- `v ↦ μ_{h,s}(v)(G)` is smooth on every torus, §69.3 [ss:limit:3]. -/
theorem curveMean_smooth {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {G : Curve → ℝ}
    (hG : IsBLTest G) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (curveMean sg h l G) := by
  rw [curveMean_eq sg hh hG]
  exact (kernelMean_frame hsg hh (isMark_curve hh hG.lip.continuous.measurable)
    fun _ _ => hG.bound _).1

end AndersonEdge
