module

public import Anderson2D.Grid.Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The truncation event

The event that every coordinate of every step's draw is at most `x`, the only union over grid
steps in the grid model; its complement has probability at most `2 n |ι| e^{-x²/2}`, and at
the cap `x_*² = 2 log(2n|ι|) + 2(D + 2) log N_g` at most `N_g^{-D-2}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Classical

noncomputable section

namespace Anderson2D.Grid

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The cap `x_*² = 2 log(2n|ι|) + 2(D_𝒯 + 2) log N_g`. -/
def truncCap (d n : ℕ) (Ng D : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (2 * n * d) + 2 * (D + 2) * Real.log Ng)

/-- The truncation event `𝒯 = {|g_{k,y}| ≤ x for all steps k and sites y}`. -/
def truncEvent (x : ℝ) : Set (GridSpace ι n Ωs) := {ω | ∀ j y, |ω.2.1 j y| ≤ x}

/-- Two-sided tail of one standard Gaussian coordinate. -/
private theorem truncGauss_tail {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real {t : ℝ | x < |t|} ≤ 2 * Real.exp (-x ^ 2 / 2) := by
  have hmgf : ∀ t : ℝ, mgf (fun s : ℝ => s) (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) :=
    fun t => by simp [mgf_gaussianReal (p := gaussianReal 0 1) (X := fun s : ℝ => s)
      (μ := 0) (v := 1) HasLaw.id]
  have hup : (gaussianReal 0 1).real {t : ℝ | x ≤ id t} ≤ Real.exp (-x ^ 2 / 2) := by
    refine (measure_ge_le_exp_mul_mgf x hx (integrable_exp_mul_gaussianReal x)).trans_eq ?_
    rw [hmgf, ← Real.exp_add]
    ring_nf
  have hlo : (gaussianReal 0 1).real {t : ℝ | id t ≤ -x} ≤ Real.exp (-x ^ 2 / 2) := by
    refine (measure_le_le_exp_mul_mgf (-x) (neg_nonpos.2 hx)
      (integrable_exp_mul_gaussianReal (-x))).trans_eq ?_
    rw [hmgf, ← Real.exp_add]
    ring_nf
  have hsub : {t : ℝ | x < |t|} ⊆ {t : ℝ | x ≤ id t} ∪ {t : ℝ | id t ≤ -x} := by
    intro t (ht : x < |t|)
    rcases lt_abs.1 ht with h | h
    · exact Or.inl h.le
    · exact Or.inr (show t ≤ -x by linarith)
  calc (gaussianReal 0 1).real {t : ℝ | x < |t|}
      ≤ (gaussianReal 0 1).real ({t : ℝ | x ≤ id t} ∪ {t : ℝ | id t ≤ -x}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-x ^ 2 / 2) := by linarith

/-- Tail of one coordinate of one step's draw under the grid law. -/
private theorem truncCoord_tail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {x : ℝ} (hx : 0 ≤ x) (j : Fin n) (y : ι) :
    gridMeasure P {ω : GridSpace ι n Ωs | x < |ω.2.1 j y|} ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 / 2)) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hdraws : MeasurePreserving (fun ω : GridSpace ι n Ωs => ω.2.1) (gridMeasure P)
      (Measure.pi fun _ : Fin n => stdGauss ι) :=
    measurePreserving_fst.comp measurePreserving_snd
  have hsite : MeasurePreserving (fun g : ι → ℝ => g y) (stdGauss ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 1) y
  have hcoord : MeasurePreserving (fun ω : GridSpace ι n Ωs => ω.2.1 j y) (gridMeasure P)
      (gaussianReal 0 1) :=
    hsite.comp ((measurePreserving_eval (fun _ : Fin n => stdGauss ι) j).comp hdraws)
  have hS : MeasurableSet {t : ℝ | x < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  calc gridMeasure P {ω : GridSpace ι n Ωs | x < |ω.2.1 j y|}
      = gaussianReal 0 1 {t : ℝ | x < |t|} := hcoord.measure_preimage hS.nullMeasurableSet
    _ = ENNReal.ofReal ((gaussianReal 0 1).real {t : ℝ | x < |t|}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (truncGauss_tail hx)

/-- `P(𝒯ᶜ) ≤ 2 n |ι| e^{−x²/2}`. -/
theorem truncEvent_compl_le_exp (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {x : ℝ} (hx : 0 ≤ x) :
    gridMeasure P (truncEvent (ι := ι) (Ωs := Ωs) x)ᶜ ≤
      ENNReal.ofReal (2 * n * Fintype.card ι * Real.exp (-x ^ 2 / 2)) := by
  have hunion : (truncEvent (ι := ι) (Ωs := Ωs) x)ᶜ =
      ⋃ p : Fin n × ι, {ω : GridSpace ι n Ωs | x < |ω.2.1 p.1 p.2|} := by
    ext ω
    simp [truncEvent]
  calc gridMeasure P (truncEvent (ι := ι) (Ωs := Ωs) x)ᶜ
      ≤ ∑ p : Fin n × ι, gridMeasure P {ω : GridSpace ι n Ωs | x < |ω.2.1 p.1 p.2|} := by
        rw [hunion]
        exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin n × ι, ENNReal.ofReal (2 * Real.exp (-x ^ 2 / 2)) :=
        Finset.sum_le_sum fun p _ => truncCoord_tail P hx p.1 p.2
    _ = ENNReal.ofReal (2 * n * Fintype.card ι * Real.exp (-x ^ 2 / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring

/-- At the cap, `P(𝒯ᶜ) ≤ N_g^{−D−2}` for every mesh. -/
theorem truncEvent_compl_le (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    [Nonempty ι] (hn : 0 < n) {Ng D : ℝ} (hNg : 1 ≤ Ng) (hD : 0 ≤ D) :
    gridMeasure P (truncEvent (ι := ι) (Ωs := Ωs) (truncCap (Fintype.card ι) n Ng D))ᶜ ≤
      ENNReal.ofReal (Ng ^ (-(D + 2))) := by
  refine (truncEvent_compl_le_exp P (Real.sqrt_nonneg _)).trans_eq ?_
  congr 1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hA : (1 : ℝ) ≤ 2 * n * Fintype.card ι := by
    have := one_le_mul_of_one_le_of_one_le hn1 hd1
    nlinarith
  have hrad : 0 ≤ 2 * Real.log (2 * n * Fintype.card ι) + 2 * (D + 2) * Real.log Ng := by
    have h1 := Real.log_nonneg hA
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (D + 2)) (Real.log_nonneg hNg)
    linarith
  have hexp : Real.exp (-truncCap (Fintype.card ι) n Ng D ^ 2 / 2) =
      (2 * n * Fintype.card ι : ℝ)⁻¹ * Ng ^ (-(D + 2)) := by
    rw [truncCap, Real.sq_sqrt hrad, Real.rpow_def_of_pos (by linarith),
      ← Real.exp_log (by linarith : (0 : ℝ) < 2 * n * Fintype.card ι), ← Real.exp_neg,
      ← Real.exp_add, Real.log_exp]
    ring_nf
  unfold truncCap at hexp
  rw [hexp, mul_inv_cancel_left₀ (by linarith)]

end Anderson2D.Grid
