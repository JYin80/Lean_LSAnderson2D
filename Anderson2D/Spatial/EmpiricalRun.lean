module

public import Anderson2D.Spatial.Empirical
public import Anderson2D.Flow.BaseMassMaximal
public import Anderson2D.Flow.BaseGapMaximal
public import Anderson2D.Flow.BaseGapMaximalResp
public import Anderson2D.Flow.BaseGenerator
public import Anderson2D.Flow.White
public import Anderson2D.Flow.LocalDrift
public import Anderson2D.Flow.GridStep

/-!
# (6.1) and (6.23) on the run

The frozen process of a guard family along a random base matrix, its state data and derivative
caps, and the mass drift (6.1) and line 2 of (6.23) on this process up to a stopping index,
from the maximal inequalities (5.34) and (5.35).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Spatial

section Family

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The frozen state (alive, potential) at relative index `j` for the guard family `G` along
the base matrix `H₀(ω)`. -/
def famSt (g : GridNodes n) (γ : ℝ) (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ))
    (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : Bool × (Site l → ℝ) :=
  frozenSeq g γ (G (H0 ω)) x k₀ z₀ ω j

/-- The state data of `H₀(ω) + diag Z_j` at the node time `s_{k₀+j}`. -/
def famDat (E γ : ℝ) (g : GridNodes n) (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ))
    (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : RespData l :=
  stateData' (H0 ω) E γ ((famSt g γ G x k₀ z₀ H0 ω j).2, gridTime g (k₀ + j))

/-- Polynomial derivative caps of `F(H₀, s, Z)` on the step balls of the guard family along
`H₀(ω)` (orders 1–3 in `Z`), with second-order time regularity and the increment of the
Laplacian in `Z`. -/
def FamCap (g : GridNodes n) (γ x Ng AF : ℝ)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ))
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (F : Matrix (Site l) (Site l) ℂ → ℝ → (Site l → ℝ) → ℝ) : Prop :=
  ∀ ω k, ∀ Z ∈ G (H0 ω) k,
    (∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
      ContDiffAt ℝ 3 (F (H0 ω) (gridTime g (k + 1))) Z' ∧
        ∀ i ∈ Finset.Icc 1 3,
          ‖iteratedFDeriv ℝ i (F (H0 ω) (gridTime g (k + 1))) Z'‖ ≤ Ng ^ AF) ∧
    |F (H0 ω) (gridTime g (k + 1)) Z - F (H0 ω) (gridTime g k) Z -
        (gridTime g (k + 1) - gridTime g k) *
          deriv (fun s => F (H0 ω) s Z) (gridTime g k)| ≤
      Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
    |laplacianAt (F (H0 ω) (gridTime g (k + 1))) Z - laplacianAt (F (H0 ω) (gridTime g k)) Z| ≤
      Ng ^ AF * (gridTime g (k + 1) - gridTime g k)

/-- The guard family of the run: the §5 guard at order 40 with field cap `L²`, at each base. -/
def runFam (E γ q J Ac KV K40 : ℝ) (g : GridNodes n) :
    Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ) :=
  fun H => respGuardSet' H E γ q J Ac KV K40 ((l : ℝ) ^ 2) 40 g

end Family

section Restart

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The draw at relative step `m` of a block `w` of `r` draws, and `0` after the block. -/
def empiricalRun_draw (r : ℕ) (w : Fin r → ι → ℝ) (m : ℕ) : ι → ℝ :=
  if h : m < r then w ⟨m, h⟩ else 0

open scoped Classical in
/-- The frozen process from node `k₀` started at `z` and driven by the block `w` of `r` draws:
state (alive, value); a step is applied only while alive, inside the guard and with all draw
coordinates at most `x`. -/
def empiricalRun_seq (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ r : ℕ)
    (z : ι → ℝ) (w : Fin r → ι → ℝ) : ℕ → Bool × (ι → ℝ)
  | 0 => (true, z)
  | m + 1 =>
    if (empiricalRun_seq g γ guard x k₀ r z w m).1 = true ∧
        (empiricalRun_seq g γ guard x k₀ r z w m).2 ∈ guard (k₀ + m) ∧
        ∀ y, |empiricalRun_draw r w m y| ≤ x then
      (true, (empiricalRun_seq g γ guard x k₀ r z w m).2 +
        Real.sqrt (g.stepVarN γ (k₀ + m)) • empiricalRun_draw r w m)
    else (false, (empiricalRun_seq g γ guard x k₀ r z w m).2)

omit [Fintype ι] in
/-- The draw of step `k` is measurable. -/
private theorem erun_drawAt_meas (k : ℕ) :
    Measurable fun ω : GridSpace ι n Ωs => drawAt ω k := by
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- When the block ends at the last node, the frozen process from `k₀` is the process driven by
the draws of steps `k₀, …, n − 1`. -/
private theorem erun_seq_eq (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) (x : ℝ)
    (k₀ r : ℕ) (hkr : k₀ + r = n) (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs)
    (m : ℕ) :
    frozenSeq g γ guard x k₀ z₀ ω m =
      empiricalRun_seq g γ guard x k₀ r (z₀ ω) (fun i : Fin r => drawAt ω (k₀ + (i : ℕ))) m := by
  have hd : ∀ m, drawAt ω (k₀ + m) =
      empiricalRun_draw r (fun i : Fin r => drawAt ω (k₀ + (i : ℕ))) m := by
    intro m
    by_cases h : m < r
    · simp only [empiricalRun_draw, dite_eq_left h]
    · have h' : ¬ k₀ + m < n := by omega
      simp only [empiricalRun_draw, dite_eq_right h, drawAt, dite_eq_right h']
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [frozenSeq, empiricalRun_seq, ← ih, ← hd m]

/-- The driven process is jointly measurable in a parameter `θ`, the start and the block of
draws, for a guard family that is jointly measurable in `θ` and the potential. -/
private theorem erun_seq_meas (g : GridNodes n) (γ : ℝ) {Θ : Type} [MeasurableSpace Θ]
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    (x : ℝ) (k₀ r : ℕ) (z : Θ → ι → ℝ) (hz : Measurable z) (m : ℕ) :
    Measurable (fun p : Θ × (Fin r → ι → ℝ) =>
        (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).2) ∧
      MeasurableSet {p : Θ × (Fin r → ι → ℝ) |
        (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).1 = true} := by
  classical
  induction m with
  | zero =>
    refine ⟨hz.comp measurable_fst, ?_⟩
    simp only [empiricalRun_seq]
    exact MeasurableSet.univ
  | succ m ih =>
    have hdraw : Measurable fun p : Θ × (Fin r → ι → ℝ) => empiricalRun_draw r p.2 m := by
      by_cases h : m < r
      · simp only [empiricalRun_draw, dite_eq_left h]
        exact (measurable_pi_apply _).comp measurable_snd
      · simp only [empiricalRun_draw, dite_eq_right h]
        exact measurable_const
    have hbox : MeasurableSet
        {p : Θ × (Fin r → ι → ℝ) | ∀ y, |empiricalRun_draw r p.2 m y| ≤ x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hin : MeasurableSet {p : Θ × (Fin r → ι → ℝ) |
        (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).2 ∈ G p.1 (k₀ + m)} :=
      (hG (k₀ + m)).preimage (measurable_fst.prodMk ih.1)
    have hstep := ih.2.inter (hin.inter hbox)
    have hval : (fun p : Θ × (Fin r → ι → ℝ) =>
        (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 (m + 1)).2) = fun p =>
          if p ∈ {p : Θ × (Fin r → ι → ℝ) |
              (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).1 = true} ∩
              ({p | (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).2 ∈ G p.1 (k₀ + m)} ∩
                {p | ∀ y, |empiricalRun_draw r p.2 m y| ≤ x}) then
            (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).2 +
              Real.sqrt (g.stepVarN γ (k₀ + m)) • empiricalRun_draw r p.2 m
          else (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).2 := by
      funext p
      rw [empiricalRun_seq]
      by_cases hc : (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).1 = true ∧
          (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).2 ∈ G p.1 (k₀ + m) ∧
          ∀ y, |empiricalRun_draw r p.2 m y| ≤ x
      · rw [ite_eq_left hc]
        exact (ite_eq_left hc).symm
      · rw [ite_eq_right hc]
        exact (ite_eq_right hc).symm
    have halive : {p : Θ × (Fin r → ι → ℝ) |
        (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 (m + 1)).1 = true} =
        {p : Θ × (Fin r → ι → ℝ) |
          (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).1 = true} ∩
          ({p | (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).2 ∈ G p.1 (k₀ + m)} ∩
            {p | ∀ y, |empiricalRun_draw r p.2 m y| ≤ x}) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [empiricalRun_seq]
      by_cases hc : (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).1 = true ∧
          (empiricalRun_seq g γ (G p.1) x k₀ r (z p.1) p.2 m).2 ∈ G p.1 (k₀ + m) ∧
          ∀ y, |empiricalRun_draw r p.2 m y| ≤ x
      · rw [ite_eq_left hc]
        exact iff_of_true rfl hc
      · rw [ite_eq_right hc]
        exact iff_of_false (by simp) hc
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep (ih.1.add (show Measurable fun p : Θ × (Fin r → ι → ℝ) =>
      Real.sqrt (g.stepVarN γ (k₀ + m)) • empiricalRun_draw r p.2 m from
        (continuous_const_smul _).measurable.comp hdraw)) ih.1

/-- Conditioning on the past at node `k₀`: if the event `(θ, w) ∈ S` for the block `w` of the
draws of steps `k₀, …, k₀ + r − 1` has probability at most `c` at every value `θ = Y(ω₀)`,
`ω₀ ∈ A`, of a past-measurable `Y`, then `P(A ∩ {(Y, w) ∈ S}) ≤ c P(A)` for a past event `A`. -/
private theorem erun_condFail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ r : ℕ) (hkr : k₀ + r ≤ n) {Θ : Type} [MeasurableSpace Θ] (Y : GridSpace ι n Ωs → Θ)
    (hY : Measurable[gridPast k₀] Y) (S : Set (Θ × (Fin r → ι → ℝ))) (hS : MeasurableSet S)
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k₀] A) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ ω₀ ∈ A,
      gridMeasure P {ω | (Y ω₀, fun i : Fin r => drawAt ω (k₀ + (i : ℕ))) ∈ S} ≤
        ENNReal.ofReal c) :
    gridMeasure P (A ∩ {ω | (Y ω, fun i : Fin r => drawAt ω (k₀ + (i : ℕ))) ∈ S}) ≤
      ENNReal.ofReal c * gridMeasure P A := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hle := gridPast_le (ι := ι) (n := n) (Ωs := Ωs) k₀
  set W : GridSpace ι n Ωs → Fin r → ι → ℝ := fun ω i => drawAt ω (k₀ + (i : ℕ)) with hWdef
  have hWm : Measurable W := Measurable.of_eval fun i => erun_drawAt_meas _
  set f : Θ → (Fin r → ι → ℝ) → ℝ := fun y w => S.indicator (fun _ => (1 : ℝ)) (y, w)
    with hfdef
  have hfm : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hS : Measurable (S.indicator fun _ => (1 : ℝ)))
  have hT : ∀ Y' : GridSpace ι n Ωs → Θ, Measurable Y' →
      MeasurableSet {ω | (Y' ω, W ω) ∈ S} := fun Y' hY' => hS.preimage (hY'.prodMk hWm)
  have hfT : ∀ Y' : GridSpace ι n Ωs → Θ, (fun ω => f (Y' ω) (W ω)) =
      {ω | (Y' ω, W ω) ∈ S}.indicator fun _ => (1 : ℝ) := fun Y' => rfl
  have hint : ∀ Y' : GridSpace ι n Ωs → Θ, Measurable Y' →
      Integrable (fun ω => f (Y' ω) (W ω)) (gridMeasure P) := fun Y' hY' => by
    rw [hfT Y']
    exact (integrable_const (1 : ℝ)).indicator (hT Y' hY')
  set φ : Θ → ℝ := fun y => ∫ w, f y w ∂(Measure.pi fun _ : Fin r => stdGauss ι) with hφdef
  -- the bound at each value of `Y` on `A`
  have hφ : ∀ ω₀ ∈ A, φ (Y ω₀) ≤ c := by
    intro ω₀ hω₀
    have h0 := grid_restart P k₀ r hkr (fun _ => Y ω₀) measurable_const f hfm
      (hint _ measurable_const)
    have e1 : ∫ ω, f (Y ω₀) (W ω) ∂gridMeasure P = φ (Y ω₀) := by
      rw [← integral_condExp hle, integral_congr_ae h0, integral_const, probReal_univ, one_smul]
    have e2 : ∫ ω, f (Y ω₀) (W ω) ∂gridMeasure P =
        (gridMeasure P).real {ω | (Y ω₀, W ω) ∈ S} := by
      rw [hfT (fun _ => Y ω₀)]
      exact integral_indicator_one (hT _ measurable_const)
    rw [← e1, e2]
    exact ENNReal.toReal_le_of_le_ofReal hc0 (hc ω₀ hω₀)
  have h1 := grid_restart P k₀ r hkr Y hY f hfm (hint Y (hY.mono hle le_rfl))
  have hreal : (gridMeasure P).real (A ∩ {ω | (Y ω, W ω) ∈ S}) ≤ c * (gridMeasure P).real A := by
    have e3 : ∫ ω in A, f (Y ω) (W ω) ∂gridMeasure P =
        (gridMeasure P).real (A ∩ {ω | (Y ω, W ω) ∈ S}) := by
      rw [hfT Y, setIntegral_indicator (hT Y (hY.mono hle le_rfl)), setIntegral_const,
        smul_eq_mul, mul_one]
    rw [← e3, ← setIntegral_condExp hle (hint Y (hY.mono hle le_rfl)) hA]
    calc ∫ ω in A, (gridMeasure P)[fun ω => f (Y ω) (W ω) | gridPast k₀] ω ∂gridMeasure P
        ≤ ∫ _ in A, c ∂gridMeasure P := by
          refine setIntegral_mono_on_ae integrable_condExp.integrableOn
            (integrable_const c).integrableOn (hle _ hA) ?_
          filter_upwards [h1] with ω hω hωA
          rw [hω]
          exact hφ ω hωA
      _ = c * (gridMeasure P).real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul hc0]
  exact ENNReal.ofReal_le_ofReal hreal

end Restart

section Facts

variable {l : ℕ} [NeZero l]

/-- On the root domain the imaginary parts of the root field are positive. -/
private theorem erun_y_pos {H : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H E γ) (a : Site l) : 0 < (rootField' H E γ p a).im := by
  obtain ⟨q, hq⟩ := hp.choose_spec
  unfold rootField'
  rw [dite_eq_left hp]
  exact hq.1.2.2 a

/-- (6.1) and the log-field: at two states of the root domain, the mass-drift quantity is
twice the increment of `log y_a`. -/
private theorem erun_mass_log {H : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hγ : 0 < γ)
    {Zi Zj : Site l → ℝ} {si sj : ℝ} (hi : (Zi, si) ∈ rootDomain' H E γ)
    (hj : (Zj, sj) ∈ rootDomain' H E γ) (a : Site l) :
    |Real.log ((stateData' H E γ (Zj, sj)).mass a / (stateData' H E γ (Zi, si)).mass a) +
        (sj - si)| =
      2 * |Real.log (rootField' H E γ (Zj, sj) a).im -
        Real.log (rootField' H E γ (Zi, si) a).im| := by
  have hlog : ∀ (s : ℝ) (p : (Site l → ℝ) × ℝ), p ∈ rootDomain' H E γ →
      Real.log (remVar γ s / (1 / γ) * (rootField' H E γ p a).im ^ 2) =
        Real.log (γ ^ 2) - s + 2 * Real.log (rootField' H E γ p a).im := by
    intro s p hp
    have hy := erun_y_pos hp a
    have e : remVar γ s / (1 / γ) = γ ^ 2 * Real.exp (-s) := by
      unfold remVar
      field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_exp]
    simp only [Real.log_pow]
    push_cast
    ring
  have hmi : 0 < (stateData' H E γ (Zi, si)).mass a := by
    change 0 < remVar γ si / (1 / γ) * (rootField' H E γ (Zi, si) a).im ^ 2
    have := erun_y_pos hi a
    unfold remVar
    positivity
  have hmj : 0 < (stateData' H E γ (Zj, sj)).mass a := by
    change 0 < remVar γ sj / (1 / γ) * (rootField' H E γ (Zj, sj) a).im ^ 2
    have := erun_y_pos hj a
    unfold remVar
    positivity
  rw [Real.log_div hmj.ne' hmi.ne']
  have ej : Real.log ((stateData' H E γ (Zj, sj)).mass a) =
      Real.log (γ ^ 2) - sj + 2 * Real.log (rootField' H E γ (Zj, sj) a).im := hlog sj _ hj
  have ei : Real.log ((stateData' H E γ (Zi, si)).mass a) =
      Real.log (γ ^ 2) - si + 2 * Real.log (rootField' H E γ (Zi, si) a).im := hlog si _ hi
  rw [ej, ei, show Real.log (γ ^ 2) - sj + 2 * Real.log (rootField' H E γ (Zj, sj) a).im -
      (Real.log (γ ^ 2) - si + 2 * Real.log (rootField' H E γ (Zi, si) a).im) + (sj - si) =
      2 * (Real.log (rootField' H E γ (Zj, sj) a).im -
        Real.log (rootField' H E γ (Zi, si) a).im) by ring, abs_mul, abs_two]

end Facts

section EmpiricalRun

/-- `spatial_massDrift_resp` with the root-domain hypothesis at alive nodes `≤ τ` asked on the
entrance event `A` only: (6.1) on the frozen process of a guard family inside the
order-8 guard, outside conditional probability `V^{−D₀}`. -/
theorem spatial_massDrift_resp' (q J Ac KV C8 D0 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hD0 : 0 < D0) :
    ∃ CD : ℝ, 0 < CD ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (E γ : ℝ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (Ng x : ℝ) (k₀ : ℕ)
      (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 10) → 1 ≤ x → truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x →
      x ^ 2 ≤ Ng → Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 →
      (∀ ω, RealSym (H0 ω)) →
      (∀ ω k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) → (∀ ω, k₀ + τ ω ≤ n) →
      (∀ ω j, j < τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j)) →
      (∀ ω ∈ A, ∀ j ≤ τ ω, (famSt g γ G x k₀ z₀ H0 ω j).1 = true →
        ((famSt g γ G x k₀ z₀ H0 ω j).2, gridTime g (k₀ + j)) ∈ rootDomain' (H0 ω) E γ) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω k a, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
          ContDiffAt ℝ 3
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z'‖ ≤
              Ng ^ AF) →
      (∀ ω k a, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        |Real.log (rootField' (H0 ω) E γ (Z, gridTime g (k + 1)) a).im -
            Real.log (rootField' (H0 ω) E γ (Z, gridTime g k) a).im -
            (gridTime g (k + 1) - gridTime g k) *
              deriv (fun s => Real.log (rootField' (H0 ω) E γ (Z, s) a).im) (gridTime g k)| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im)
              Z -
            laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g k) a).im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) →
      CondFail l (gridMeasure P) A {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ τ ω ∧
        (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        ¬ MassPair (famDat E γ g G x k₀ z₀ H0 ω i) (famDat E γ g G x k₀ z₀ H0 ω j)
          (gridTime g (k₀ + i)) (gridTime g (k₀ + j))
          (2 * CD * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * γ) + J * Real.sqrt γ))} D0 := by
  obtain ⟨CD, hCD, hmax⟩ := resp_massMaximal' q J Ac KV C8 D0 hq hJ hA hD0
  refine ⟨CD, hCD, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hmax AF hAF
  refine ⟨N0, ?_⟩
  intro l _ E γ n Ωs _ P _ g Ng x k₀ z₀ H0 G τ A hγ hγ1 hγl hN hlN hmesh hx htr hx2 hz₀ hH0
    hHs hsub hT hτn halive hdom hAm hcap1 hcap2
  unfold CondFail
  rcases isEmpty_or_nonempty (GridSpace (Site l) n Ωs) with hE | ⟨⟨ω₁⟩⟩
  · rw [Set.eq_empty_of_isEmpty (A ∩ _), measure_empty]
    exact bot_le
  obtain ⟨r, hkr⟩ : ∃ r, k₀ + r = n := ⟨n - k₀, by have := hτn ω₁; omega⟩
  -- the parameter: the real symmetric base and the start
  have hG8 : ∀ k, MeasurableSet {p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ)) × (Site l → ℝ) |
      p.2 ∈ respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k} := fun k =>
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      (stopRun_guard_measurable (l := l) E γ hγ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k)
  have hseqm := erun_seq_meas g γ
    (fun θ : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      respGuardSet' θ.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) hG8 x k₀ r (fun θ => θ.2)
    measurable_snd
  have hroot := (rootField_smooth' (l := l) E γ hγ).2.1
  have hν : ∀ j a, Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ)) × (Fin r → Site l → ℝ) => Real.log (rootField' p.1.1.val E γ
        ((empiricalRun_seq g γ (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r
          p.1.2 p.2 j).2, gridTime g (k₀ + j)) a).im := fun j a =>
    Real.measurable_log.comp (Complex.measurable_im.comp ((hroot.comp
      ((measurable_fst.comp measurable_fst).prodMk ((hseqm j).1.prodMk measurable_const))).eval))
  refine le_trans (measure_mono ?_) (erun_condFail P k₀ r hkr.le
    (fun ω => ((⟨H0 ω, hHs ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), z₀ ω))
    ((Measurable.subtype_mk hH0).prodMk hz₀)
    {p | ∃ i j : ℕ, i ≤ j ∧ k₀ + j ≤ n ∧
      (empiricalRun_seq g γ (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r
        p.1.2 p.2 j).1 = true ∧
      ∃ a, CD * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * γ) + J * Real.sqrt γ) *
          (1 + (gridTime g (k₀ + j) - gridTime g (k₀ + i))) <
        |Real.log (rootField' p.1.1.val E γ ((empiricalRun_seq g γ
            (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r p.1.2 p.2 j).2,
            gridTime g (k₀ + j)) a).im -
          Real.log (rootField' p.1.1.val E γ ((empiricalRun_seq g γ
            (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r p.1.2 p.2 i).2,
            gridTime g (k₀ + i)) a).im|}
    ?_ A hAm (by positivity) ?_)
  · rintro ω ⟨hωA, i, j, hij, hjτ, hal, hnot⟩
    have hmono : ∀ m ≤ τ ω, famSt g γ G x k₀ z₀ H0 ω m =
        frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω m :=
      fun m hm => frozenSeq_guard_mono g γ _ (G (H0 ω)) (hsub ω) x k₀ z₀ ω m
        fun t ht => (halive ω t (lt_of_lt_of_le ht hm)).2
    have hali : (famSt g γ G x k₀ z₀ H0 ω i).1 = true := by
      rcases lt_or_eq_of_le hij with h | h
      · exact (halive ω i (lt_of_lt_of_le h hjτ)).1
      · subst h
        exact hal
    have hm := erun_mass_log hγ (hdom ω hωA i (le_trans hij hjτ) hali)
      (hdom ω hωA j hjτ hal)
    simp only [MassPair, not_forall, not_le] at hnot
    obtain ⟨a, ha⟩ := hnot
    have ha2 := ha.trans_eq (hm a)
    have ej := erun_seq_eq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r
      hkr z₀ ω j
    have ei := erun_seq_eq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r
      hkr z₀ ω i
    rw [hmono j hjτ, hmono i (le_trans hij hjτ), ej, ei] at ha2
    rw [hmono j hjτ, ej] at hal
    refine ⟨hωA, i, j, hij, by have := hτn ω; omega, hal, a, ?_⟩
    refine lt_of_mul_lt_mul_left ?_ (zero_le_two (α := ℝ))
    convert ha2 using 1
    ring
  · exact measurableSet_setOfPred.2 (Measurable.exists fun i => Measurable.exists fun j =>
      measurable_const.and (measurable_const.and ((measurableSet_setOfPred.1 (hseqm j).2).and
        (Measurable.exists fun a => measurableSet_setOfPred.1 (measurableSet_lt
          (by fun_prop) (continuous_abs.measurable.comp ((hν j a).sub (hν i a))))))))
  · intro ω₀ _
    refine le_trans (measure_mono ?_) (hN0 l E γ n Ωs P g Ng x k₀ (fun _ => z₀ ω₀)
      (fun _ => H0 ω₀) hγ hγ1 hγl hN hlN hmesh hx htr hx2 measurable_const measurable_const
      (fun _ => hHs ω₀) hT (fun _ => hcap1 ω₀) (fun _ => hcap2 ω₀))
    rintro ω ⟨i, j, hij, hjn, hal, a, hlt⟩
    have ej := erun_seq_eq g γ (respGuardSet' (H0 ω₀) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀
      r hkr (fun _ => z₀ ω₀) ω j
    have ei := erun_seq_eq g γ (respGuardSet' (H0 ω₀) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀
      r hkr (fun _ => z₀ ω₀) ω i
    refine ⟨i, j, hij, hjn, ?_, a, ?_⟩
    · rw [ej]
      exact hal
    · rw [ej, ei]
      exact hlt

/-- (6.1) on the frozen process of a guard family inside the order-8 guard, from
(5.34): given an entrance event `A` of the past at `k₀`, outside conditional
probability `V^{−D₀}`, at all pairs of nodes `i ≤ j ≤ τ` with `j` alive,
`|log(c_j/c_i) + (s_j − s_i)| ≤ η(1 + s_j − s_i)` with `η = 2C_{D₀}(√(pJγ) + J√γ)`. -/
theorem spatial_massDrift_resp (q J Ac KV C8 D0 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hD0 : 0 < D0) :
    ∃ CD : ℝ, 0 < CD ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (E γ : ℝ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (Ng x : ℝ) (k₀ : ℕ)
      (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 10) → 1 ≤ x → truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x →
      x ^ 2 ≤ Ng → Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 →
      (∀ ω, RealSym (H0 ω)) →
      (∀ ω k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) → (∀ ω, k₀ + τ ω ≤ n) →
      (∀ ω j, j < τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j)) →
      (∀ ω j, j ≤ τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true →
        ((famSt g γ G x k₀ z₀ H0 ω j).2, gridTime g (k₀ + j)) ∈ rootDomain' (H0 ω) E γ) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω k a, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
          ContDiffAt ℝ 3
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z'‖ ≤
              Ng ^ AF) →
      (∀ ω k a, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        |Real.log (rootField' (H0 ω) E γ (Z, gridTime g (k + 1)) a).im -
            Real.log (rootField' (H0 ω) E γ (Z, gridTime g k) a).im -
            (gridTime g (k + 1) - gridTime g k) *
              deriv (fun s => Real.log (rootField' (H0 ω) E γ (Z, s) a).im) (gridTime g k)| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im)
              Z -
            laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g k) a).im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) →
      CondFail l (gridMeasure P) A {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ τ ω ∧
        (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        ¬ MassPair (famDat E γ g G x k₀ z₀ H0 ω i) (famDat E γ g G x k₀ z₀ H0 ω j)
          (gridTime g (k₀ + i)) (gridTime g (k₀ + j))
          (2 * CD * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * γ) + J * Real.sqrt γ))} D0 := by
  obtain ⟨CD, hCD, hmax⟩ := spatial_massDrift_resp' q J Ac KV C8 D0 hq hJ hA hD0
  refine ⟨CD, hCD, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hmax AF hAF
  refine ⟨N0, ?_⟩
  intro l _ E γ n Ωs _ P _ g Ng x k₀ z₀ H0 G τ A hγ hγ1 hγl hN hlN hmesh hx htr hx2 hz₀ hH0
    hHs hsub hT hτn halive hdom hAm hcap1 hcap2
  exact hN0 l E γ n Ωs P g Ng x k₀ z₀ H0 G τ A hγ hγ1 hγl hN hlN hmesh hx htr hx2 hz₀ hH0 hHs
    hsub hT hτn halive (fun ω _ => hdom ω) hAm hcap1 hcap2

/-- Line 2 of (6.23) on the frozen process of a guard family inside the order-8
guard, without returns, from (5.35): given an entrance event `A` of the past at
`k₀` on which `‖Q(0)‖ ≤ q₀`, outside conditional probability `V^{−D₀}`, at every alive node
`t ≤ τ`, `‖Q_t‖ ≤ e^{−(s_t−s_0)}q₀ + (1 − e^{−(s_t−s_0)})(q² + C_*J/√𝔪) + C_{D₀}𝒜J^{1/4}√(p/𝔪)`. -/
theorem spatial_gapLine_resp (q₀ q J Ac KV C8 D0 : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < q ∧ q < 1)
    (hJ : 1 ≤ J) (hA : 1 ≤ Ac) (hD0 : 0 < D0) :
    ∃ Cs CD : ℝ, 0 < Cs ∧ 0 < CD ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l]
      (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 10) → 1 ≤ x → truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x →
      x ^ 2 ≤ Ng → Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 →
      (∀ ω, RealSym (H0 ω)) →
      (∀ ω k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) → (∀ ω, k₀ + τ ω ≤ n) →
      (∀ ω j, j < τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j)) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, AnalyticGap (analyticQ (stateG' (H0 ω) E γ (z₀ ω, gridTime g k₀))
        (remVar γ (gridTime g k₀))) q₀) →
      (∀ ω k a b, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
          ContDiffAt ℝ 3 (fun Z'' => analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
            (remVar γ (gridTime g (k + 1))) a b) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun Z'' => analyticQ
            (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a b)
              Z'‖ ≤ Ng ^ AF) →
      (∀ ω k a b, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ‖analyticQ (stateG' (H0 ω) E γ (Z, gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a
              b -
            analyticQ (stateG' (H0 ω) E γ (Z, gridTime g k)) (remVar γ (gridTime g k)) a b -
            ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
              deriv (fun s => analyticQ (stateG' (H0 ω) E γ (Z, s)) (remVar γ s) a b)
                (gridTime g k)‖ ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).re) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).re) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).im) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) →
      CondFail l (gridMeasure P) A {ω | ∃ t ≤ τ ω, (famSt g γ G x k₀ z₀ H0 ω t).1 = true ∧
        ¬ OpNormLe (analyticQ (famDat E γ g G x k₀ z₀ H0 ω t).G (famDat E γ g G x k₀ z₀ H0 ω t).β)
          (Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) * q₀ +
            (1 - Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀))) *
              (q ^ 2 + Cs * J * Real.sqrt γ) +
            CD * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ))} D0 := by
  obtain ⟨Cs, CD, hCs, hCD, hmax⟩ := resp_gapMaximal' q₀ q J Ac KV C8 D0 hq hJ hA hD0
  refine ⟨Cs, CD, hCs, hCD, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hmax AF hAF
  refine ⟨N0, ?_⟩
  intro l _ E γ n Ωs _ P _ g Ng x k₀ z₀ H0 G τ A hγ hγ1 hγl hN hlN hmesh hx htr hx2 hz₀ hH0
    hHs hsub hT hτn halive hAm hstart hcap1 hcap2
  unfold CondFail
  rcases isEmpty_or_nonempty (GridSpace (Site l) n Ωs) with hE | ⟨⟨ω₁⟩⟩
  · rw [Set.eq_empty_of_isEmpty (A ∩ _), measure_empty]
    exact bot_le
  obtain ⟨r, hkr⟩ : ∃ r, k₀ + r = n := ⟨n - k₀, by have := hτn ω₁; omega⟩
  have hG8 : ∀ k, MeasurableSet {p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ)) × (Site l → ℝ) |
      p.2 ∈ respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k} := fun k =>
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      (stopRun_guard_measurable (l := l) E γ hγ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k)
  have hseqm := erun_seq_meas g γ
    (fun θ : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      respGuardSet' θ.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) hG8 x k₀ r (fun θ => θ.2)
    measurable_snd
  have hGm := (rootField_smooth' (l := l) E γ hγ).2.2
  have hQ : ∀ j, Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ)) × (Fin r → Site l → ℝ) => analyticQ (stateG' p.1.1.val E γ
        ((empiricalRun_seq g γ (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀
          r p.1.2 p.2 j).2, gridTime g (k₀ + j))) (remVar γ (gridTime g (k₀ + j))) := fun j => by
    have hf : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        (Site l → ℝ)) × (Fin r → Site l → ℝ) => (p.1.1,
          ((empiricalRun_seq g γ (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x
            k₀ r p.1.2 p.2 j).2, gridTime g (k₀ + j))) :=
      (measurable_fst.comp measurable_fst).prodMk ((hseqm j).1.prodMk measurable_const)
    have hS := hGm.comp hf
    refine Measurable.of_eval_matrix _ fun a b => ?_
    exact measurable_const.mul ((hS.eval_matrix (i := a) (j := b)).pow_const 2)
  refine le_trans (measure_mono (Set.inter_subset_inter_right A ?_)) (erun_condFail P k₀ r hkr.le
    (fun ω => ((⟨H0 ω, hHs ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), z₀ ω))
    ((Measurable.subtype_mk hH0).prodMk hz₀)
    {p | ∃ j : ℕ, k₀ + j ≤ n ∧
      (empiricalRun_seq g γ (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r
        p.1.2 p.2 j).1 = true ∧
      ¬ AnalyticGap (analyticQ (stateG' p.1.1.val E γ ((empiricalRun_seq g γ
          (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r p.1.2 p.2 j).2,
          gridTime g (k₀ + j))) (remVar γ (gridTime g (k₀ + j))))
        (Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀)) * q₀ +
          (1 - Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) *
            (q ^ 2 + Cs * J * Real.sqrt γ) +
          CD * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ))}
    ?_ A hAm (by positivity) ?_)
  · rintro ω ⟨t, htτ, hal, hnot⟩
    have hmono : famSt g γ G x k₀ z₀ H0 ω t =
        frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω t :=
      frozenSeq_guard_mono g γ _ (G (H0 ω)) (hsub ω) x k₀ z₀ ω t
        fun t' ht' => (halive ω t' (lt_of_lt_of_le ht' htτ)).2
    have et := erun_seq_eq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r
      hkr z₀ ω t
    change ¬ OpNormLe (analyticQ (stateG' (H0 ω) E γ ((famSt g γ G x k₀ z₀ H0 ω t).2,
      gridTime g (k₀ + t))) (remVar γ (gridTime g (k₀ + t)))) _ at hnot
    rw [hmono, et] at hal hnot
    exact ⟨t, by have := hτn ω; omega, hal, hnot⟩
  · have hgap : ∀ b : ℝ, MeasurableSet {M : Matrix (Site l) (Site l) ℂ | AnalyticGap M b} := by
      intro b
      have e : {M : Matrix (Site l) (Site l) ℂ | AnalyticGap M b} =
          ⋂ v : Site l → ℂ, {M | ∑ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ b ^ 2 * ∑ a, ‖v a‖ ^ 2} := by
        ext M
        simp only [AnalyticGap, Set.mem_ofPred_eq, Set.mem_iInter]
      rw [e]
      refine IsClosed.measurableSet (isClosed_iInter fun v => isClosed_le ?_ continuous_const)
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact measurableSet_setOfPred.2 (Measurable.exists fun j => measurable_const.and
      ((measurableSet_setOfPred.1 (hseqm j).2).and
        (measurableSet_setOfPred.1 ((hgap _).preimage (hQ j))).not))
  · intro ω₀ hω₀
    refine le_trans (measure_mono ?_) (hN0 l E γ n Ωs P g Ng x k₀ (fun _ => z₀ ω₀)
      (fun _ => H0 ω₀) hγ hγ1 hγl hN hlN hmesh hx htr hx2 measurable_const measurable_const
      (fun _ => hHs ω₀) hT (fun _ => hstart ω₀ hω₀) (fun _ => hcap1 ω₀) (fun _ => hcap2 ω₀))
    rintro ω ⟨j, hjn, hal, hnot⟩
    have ej := erun_seq_eq g γ (respGuardSet' (H0 ω₀) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀
      r hkr (fun _ => z₀ ω₀) ω j
    refine ⟨j, hjn, ?_, ?_⟩
    · rw [ej]
      exact hal
    · rw [ej]
      exact hnot

end EmpiricalRun

/-- Line 2 of (6.23) on the frozen process of a guard family as in `spatial_gapLine_resp`, with
`C_s`, `C_D`, `N₀` chosen before the start bound `q₀`, which is only asked to be nonnegative. -/
theorem spatial_gapLine_resp' (q J Ac KV C8 D0 : ℝ) (hq : 0 < q ∧ q < 1)
    (hJ : 1 ≤ J) (hA : 1 ≤ Ac) (hD0 : 0 < D0) :
    ∃ Cs CD : ℝ, 0 < Cs ∧ 0 < CD ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ q₀ : ℝ, 0 ≤ q₀ →
      ∀ (l : ℕ) [NeZero l]
      (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (τ : GridSpace (Site l) n Ωs → ℕ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 10) → 1 ≤ x → truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x →
      x ^ 2 ≤ Ng → Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 →
      (∀ ω, RealSym (H0 ω)) →
      (∀ ω k, G (H0 ω) k ⊆ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) → (∀ ω, k₀ + τ ω ≤ n) →
      (∀ ω j, j < τ ω → (famSt g γ G x k₀ z₀ H0 ω j).1 = true ∧
        (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j)) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, AnalyticGap (analyticQ (stateG' (H0 ω) E γ (z₀ ω, gridTime g k₀))
        (remVar γ (gridTime g k₀))) q₀) →
      (∀ ω k a b, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
          ContDiffAt ℝ 3 (fun Z'' => analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
            (remVar γ (gridTime g (k + 1))) a b) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun Z'' => analyticQ
            (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a b)
              Z'‖ ≤ Ng ^ AF) →
      (∀ ω k a b, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ‖analyticQ (stateG' (H0 ω) E γ (Z, gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a
              b -
            analyticQ (stateG' (H0 ω) E γ (Z, gridTime g k)) (remVar γ (gridTime g k)) a b -
            ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
              deriv (fun s => analyticQ (stateG' (H0 ω) E γ (Z, s)) (remVar γ s) a b)
                (gridTime g k)‖ ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).re) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).re) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).im) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) →
      CondFail l (gridMeasure P) A {ω | ∃ t ≤ τ ω, (famSt g γ G x k₀ z₀ H0 ω t).1 = true ∧
        ¬ OpNormLe (analyticQ (famDat E γ g G x k₀ z₀ H0 ω t).G (famDat E γ g G x k₀ z₀ H0 ω t).β)
          (Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) * q₀ +
            (1 - Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀))) *
              (q ^ 2 + Cs * J * Real.sqrt γ) +
            CD * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ))} D0 := by
  obtain ⟨Cs, CD, hCs, hCD, hmax⟩ := resp_gapMaximal'' q J Ac KV C8 D0 hq hJ hA hD0
  refine ⟨Cs, CD, hCs, hCD, fun AF hAF => ?_⟩
  obtain ⟨N0, hN0⟩ := hmax AF hAF
  refine ⟨N0, ?_⟩
  intro q₀ hq₀ l _ E γ n Ωs _ P _ g Ng x k₀ z₀ H0 G τ A hγ hγ1 hγl hN hlN hmesh hx htr hx2 hz₀
    hH0 hHs hsub hT hτn halive hAm hstart hcap1 hcap2
  unfold CondFail
  rcases isEmpty_or_nonempty (GridSpace (Site l) n Ωs) with hE | ⟨⟨ω₁⟩⟩
  · rw [Set.eq_empty_of_isEmpty (A ∩ _), measure_empty]
    exact bot_le
  obtain ⟨r, hkr⟩ : ∃ r, k₀ + r = n := ⟨n - k₀, by have := hτn ω₁; omega⟩
  have hG8 : ∀ k, MeasurableSet {p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ)) × (Site l → ℝ) |
      p.2 ∈ respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k} := fun k =>
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      (stopRun_guard_measurable (l := l) E γ hγ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k)
  have hseqm := erun_seq_meas g γ
    (fun θ : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      respGuardSet' θ.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) hG8 x k₀ r (fun θ => θ.2)
    measurable_snd
  have hGm := (rootField_smooth' (l := l) E γ hγ).2.2
  have hQ : ∀ j, Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ)) × (Fin r → Site l → ℝ) => analyticQ (stateG' p.1.1.val E γ
        ((empiricalRun_seq g γ (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀
          r p.1.2 p.2 j).2, gridTime g (k₀ + j))) (remVar γ (gridTime g (k₀ + j))) := fun j => by
    have hf : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        (Site l → ℝ)) × (Fin r → Site l → ℝ) => (p.1.1,
          ((empiricalRun_seq g γ (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x
            k₀ r p.1.2 p.2 j).2, gridTime g (k₀ + j))) :=
      (measurable_fst.comp measurable_fst).prodMk ((hseqm j).1.prodMk measurable_const)
    have hS := hGm.comp hf
    refine Measurable.of_eval_matrix _ fun a b => ?_
    exact measurable_const.mul ((hS.eval_matrix (i := a) (j := b)).pow_const 2)
  refine le_trans (measure_mono (Set.inter_subset_inter_right A ?_)) (erun_condFail P k₀ r hkr.le
    (fun ω => ((⟨H0 ω, hHs ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), z₀ ω))
    ((Measurable.subtype_mk hH0).prodMk hz₀)
    {p | ∃ j : ℕ, k₀ + j ≤ n ∧
      (empiricalRun_seq g γ (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r
        p.1.2 p.2 j).1 = true ∧
      ¬ AnalyticGap (analyticQ (stateG' p.1.1.val E γ ((empiricalRun_seq g γ
          (respGuardSet' p.1.1.val E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r p.1.2 p.2 j).2,
          gridTime g (k₀ + j))) (remVar γ (gridTime g (k₀ + j))))
        (Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀)) * q₀ +
          (1 - Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) *
            (q ^ 2 + Cs * J * Real.sqrt γ) +
          CD * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ))}
    ?_ A hAm (by positivity) ?_)
  · rintro ω ⟨t, htτ, hal, hnot⟩
    have hmono : famSt g γ G x k₀ z₀ H0 ω t =
        frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω t :=
      frozenSeq_guard_mono g γ _ (G (H0 ω)) (hsub ω) x k₀ z₀ ω t
        fun t' ht' => (halive ω t' (lt_of_lt_of_le ht' htτ)).2
    have et := erun_seq_eq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ r
      hkr z₀ ω t
    change ¬ OpNormLe (analyticQ (stateG' (H0 ω) E γ ((famSt g γ G x k₀ z₀ H0 ω t).2,
      gridTime g (k₀ + t))) (remVar γ (gridTime g (k₀ + t)))) _ at hnot
    rw [hmono, et] at hal hnot
    exact ⟨t, by have := hτn ω; omega, hal, hnot⟩
  · have hgap : ∀ b : ℝ, MeasurableSet {M : Matrix (Site l) (Site l) ℂ | AnalyticGap M b} := by
      intro b
      have e : {M : Matrix (Site l) (Site l) ℂ | AnalyticGap M b} =
          ⋂ v : Site l → ℂ, {M | ∑ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ b ^ 2 * ∑ a, ‖v a‖ ^ 2} := by
        ext M
        simp only [AnalyticGap, Set.mem_ofPred_eq, Set.mem_iInter]
      rw [e]
      refine IsClosed.measurableSet (isClosed_iInter fun v => isClosed_le ?_ continuous_const)
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact measurableSet_setOfPred.2 (Measurable.exists fun j => measurable_const.and
      ((measurableSet_setOfPred.1 (hseqm j).2).and
        (measurableSet_setOfPred.1 ((hgap _).preimage (hQ j))).not))
  · intro ω₀ hω₀
    refine le_trans (measure_mono ?_) (hN0 q₀ hq₀ l E γ n Ωs P g Ng x k₀
      (fun _ => z₀ ω₀) (fun _ => H0 ω₀) hγ hγ1 hγl hN hlN hmesh hx htr hx2 measurable_const
      measurable_const (fun _ => hHs ω₀) hT (fun _ => hstart ω₀ hω₀) (fun _ => hcap1 ω₀)
      (fun _ => hcap2 ω₀))
    rintro ω ⟨j, hjn, hal, hnot⟩
    have ej := erun_seq_eq g γ (respGuardSet' (H0 ω₀) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀
      r hkr (fun _ => z₀ ω₀) ω j
    refine ⟨j, hjn, ?_, ?_⟩
    · rw [ej]
      exact hal
    · rw [ej]
      exact hnot


end Anderson2D.Spatial
