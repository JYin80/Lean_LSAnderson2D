module

public import Anderson2D.Grid.Law

/-!
# Observation on the grid

At the node `s_obs = log(γ/η_f)`, `γ = M⁻¹ + η_f`, the rescaled native diagonal is standard
Gaussian and the remaining increment has variance `η_f` and is independent of the past
((23.2) [sharp:reserve]); and the two-stage split `(M⁻¹ − r) + r` of (40.2) [ct:times].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Classical

noncomputable section

namespace Anderson2D.Grid

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The remaining variance at the clock time `log (γ/a)` equals `a`. -/
private theorem observe_remVar_log {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    remVar γ (Real.log (γ / a)) = a := by
  rw [remVar, Real.exp_neg, Real.exp_log (div_pos hγ ha), inv_div, mul_div_cancel₀ a hγ.ne']

section Laws

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- L6: two-stage split of (40.2) [ct:times]: exposed variance `M⁻¹ − r` at `i`; the
increment from `i` to the observation node has variance `r` and is independent of `ℱ_i`,
which contains the seed of node `i`. -/
theorem gridX_twoStage (g : GridNodes n) {M η r : ℝ} (hM : 1 < M) (hη : 0 < η) (hr : 0 < r)
    (i o : Fin (n + 1)) (hi : g.time i = Real.log ((M⁻¹ + η) / (r + η)))
    (ho : g.time o = Real.log ((M⁻¹ + η) / η)) :
    (gridMeasure (ι := ι) P).map (gridX g (M⁻¹ + η) i) =
        Measure.pi (fun _ : ι => gaussianReal 0 (M⁻¹ - r).toNNReal) ∧
    Indep (gridPast (ι := ι) (Ωs := Ωs) i)
      (MeasurableSpace.comap
        (fun ω x => gridX g (M⁻¹ + η) o ω x - gridX g (M⁻¹ + η) i ω x) inferInstance)
      (gridMeasure P) ∧
    (gridMeasure P).map (fun ω x => gridX g (M⁻¹ + η) o ω x - gridX g (M⁻¹ + η) i ω x) =
      Measure.pi fun _ : ι => gaussianReal 0 r.toNNReal := by
  have hγ : 0 < M⁻¹ + η := add_pos (inv_pos.2 (zero_lt_one.trans hM)) hη
  have hrη : 0 < r + η := add_pos hr hη
  have hβi : remVar (M⁻¹ + η) (g.time i) = r + η := by rw [hi, observe_remVar_log hγ hrη]
  have hβo : remVar (M⁻¹ + η) (g.time o) = η := by rw [ho, observe_remVar_log hγ hη]
  have hio : i ≤ o := by
    refine g.strictMono.le_iff_le.1 ?_
    rw [hi, ho]
    exact Real.log_le_log (div_pos hγ hrη)
      (div_le_div_of_nonneg_left hγ.le hη (le_add_of_nonneg_left hr.le))
  have hlaw := gridX_law (ι := ι) P g hγ i
  rw [hβi, add_sub_add_right_eq_sub] at hlaw
  have hinc := gridX_increment (ι := ι) P g hγ i o hio
  rw [hβi, hβo, add_sub_cancel_right] at hinc
  exact ⟨hlaw, hinc⟩

end Laws

end Anderson2D.Grid
