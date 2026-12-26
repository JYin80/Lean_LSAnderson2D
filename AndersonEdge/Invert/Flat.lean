module

public import AndersonEdge.Curve.Space
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Curves that are flat at one half

The plateau event of (69.7) [disp:limit:7] as a closed set of curves, its neighbourhoods, and the
comparison of the first levels of two nearby curves, §69.6 [ss:limit:6].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

open scoped ENNReal

/-- The event of (69.7) [disp:limit:7]: the curve rises from `1/2 - δ` to at most `1/2 + δ` over an
interval of length `η`. -/
def flatSet (η δ : ℝ) : Set Curve :=
  {F | ∃ t : ℝ, 0 ≤ t ∧ 1 / 2 - δ ≤ F.fn t ∧ F.fn (t + η) ≤ 1 / 2 + δ}

/-- A curve is nondecreasing in the finite radius. -/
private theorem flat_fn_mono (F : Curve) : Monotone F.fn :=
  fun _ _ h => F.property.1 (ENNReal.ofReal_le_ofReal h)

/-- The values of two curves differ by at most their distance. -/
private theorem flat_fn_dist (F G : Curve) (t : ℝ) : |F.fn t - G.fn t| ≤ dist F G := by
  rw [← Real.dist_eq, Subtype.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := F.val) (g := G.val) (ENNReal.ofReal t)

/-- The plateau event is closed, §69.6 [ss:limit:6]: `δ < 1/2` keeps the level `t` bounded. -/
theorem flatSet_isClosed {η δ : ℝ} (hη : 0 ≤ η) (hδ : δ < 1 / 2) : IsClosed (flatSet η δ) := by
  have himage : flatSet η δ = Prod.fst '' {p : Curve × ℝ≥0∞ |
      1 / 2 - δ ≤ p.1.val p.2 ∧ p.1.val (p.2 + ENNReal.ofReal η) ≤ 1 / 2 + δ} := by
    ext F
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      refine ⟨(F, ENNReal.ofReal t), ⟨h1, ?_⟩, rfl⟩
      simp only [Curve.fn, ENNReal.ofReal_add ht hη] at h2
      exact h2
    · rintro ⟨⟨G, x⟩, ⟨h1, h2⟩, rfl⟩
      have hx : x ≠ ⊤ := by
        intro h
        simp only [h, top_add, G.property.2.2] at h2
        linarith
      refine ⟨x.toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
      · simpa only [Curve.fn, ENNReal.ofReal_toReal hx] using h1
      · simpa only [Curve.fn, ENNReal.ofReal_add ENNReal.toReal_nonneg hη,
          ENNReal.ofReal_toReal hx] using h2
  have heval : Continuous fun p : Curve × ℝ≥0∞ => p.1.val p.2 :=
    (continuous_subtypeVal.comp continuous_fst).eval continuous_snd
  have hshift : Continuous fun p : Curve × ℝ≥0∞ => p.1.val (p.2 + ENNReal.ofReal η) :=
    (continuous_subtypeVal.comp continuous_fst).eval (continuous_snd.add continuous_const)
  rw [himage]
  exact isClosedMap_fst_of_compactSpace _
    ((isClosed_le continuous_const heval).inter (isClosed_le hshift continuous_const))

/-- A neighbourhood of the plateau event in the sup metric is a plateau event with a larger
tolerance: "fixed Lipschitz neighborhoods of the plateau test", §69.6 [ss:limit:6]. -/
theorem flatSet_thickening {η δ r : ℝ} :
    Metric.thickening r (flatSet η δ) ⊆ flatSet η (δ + r) := by
  intro F hF
  obtain ⟨G, ⟨t, ht, h1, h2⟩, hd⟩ := Metric.mem_thickening_iff.1 hF
  have a := abs_le.1 (flat_fn_dist F G t)
  have b := abs_le.1 (flat_fn_dist F G (t + η))
  exact ⟨t, ht, by linarith [a.1], by linarith [b.2]⟩

/-- The plateau event is monotone in the length and in the tolerance. -/
theorem flatSet_mono {η η' δ δ' : ℝ} (hη : η' ≤ η) (hδ : δ ≤ δ') :
    flatSet η δ ⊆ flatSet η' δ' := by
  rintro F ⟨t, ht, h1, h2⟩
  have h3 : F.fn (t + η') ≤ F.fn (t + η) := flat_fn_mono F (by linarith)
  exact ⟨t, ht, by linarith, by linarith⟩

end AndersonEdge
