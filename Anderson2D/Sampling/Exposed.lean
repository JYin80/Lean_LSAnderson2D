module

public import Anderson2D.Sampling.Density
public import Anderson2D.Sampling.EightSite
public import Anderson2D.Transmission.Resonant.Cell
public import Anderson2D.Scatter.Mixture
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The exposed law on a torus, (37.1) and Lemma 24

The law of one cell with its status, the candidate sites, the placement of cells and streets on a
torus, the exposed law, its measurability and total mass, and the mean relative strength of
§39.3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-- The law of one cell: the marked branch with subdensity `p f`, the unmarked branch with
subdensity `φ_M - p f_c`. -/
def cellLaw {L : ℕ} (M p : ℝ) (f fc : CellCoord L → ℝ) : Measure (Bool × CellCoord L) :=
  (Measure.dirac true).prod (volume.withDensity fun y => ENNReal.ofReal (p * f y)) +
    (Measure.dirac false).prod
      (volume.withDensity fun y => ENNReal.ofReal (gaussDens M y - p * fc y))

/-- A cell with its status on the marked branch: relative strength `t` and used root shift
`d` drawn from `st`; none on the unmarked branch. -/
def cellStateLaw {L : ℕ} (μ : Measure (Bool × CellCoord L)) (st : Measure (ℝ × ℝ)) :
    Measure ((Bool × CellCoord L) × (ℝ × ℝ)) :=
  (μ.restrict {p | p.1 = true}).prod st +
    (μ.restrict {p | p.1 = false}).prod (Measure.dirac (0, 0))

/-- The candidate sites `c₀ + (P ℤ)²` of the torus of side `L`. -/
def candSet (L P : ℕ) [NeZero L] (c₀ : Site L) : Finset (Site L) :=
  Finset.univ.filter fun z => P ∣ (z.1 - c₀.1).val ∧ P ∣ (z.2 - c₀.2).val

/-- The potential and strength vectors built from the cells and the streets: cell coordinates
are placed with `cellEmb`, the root receives the used shift, a marked root has strength
`σ t`, and every other site carries its street value and strength zero. -/
def exposedMap (L Lc P : ℕ) [NeZero L] (c₀ : Site L) (σ : ℝ)
    (w : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ)) :
    (Site L → ℝ) × (Site L → ℝ) := by
  classical
  exact (fun z => if h : ∃ p : candSet L P c₀ × CellSlot Lc,
        cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z then
      (w.1 h.choose.1).1.2 h.choose.2 +
        (if h.choose.2 = none ∧ (w.1 h.choose.1).1.1 = true then (w.1 h.choose.1).2.2 else 0)
    else w.2 z,
    fun z => if h : z ∈ candSet L P c₀ then
      (if (w.1 ⟨z, h⟩).1.1 = true then σ * (w.1 ⟨z, h⟩).2.1 else 0) else 0)

/-- The exposed law: independent cells at the candidates, with per-candidate status laws `st`,
and independent `N(0, M⁻¹)` streets; its image is the pair (potential, strength). -/
def exposedLaw (L Lc P : ℕ) [NeZero L] (c₀ : Site L) (M σ : ℝ) (μ : Measure (Bool × CellCoord Lc))
    (st : Site L → Measure (ℝ × ℝ)) : Measure ((Site L → ℝ) × (Site L → ℝ)) :=
  ((Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st c)).prod
    (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))).map
      (exposedMap L Lc P c₀ σ)

/-- The cell law of Lemma 24 at the scales of (37.1). -/
def stdCellLaw (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) :
    Measure (Bool × CellCoord (cellSide M)) :=
  cellLaw M (markProb M) (markedDens (cellSide M) D₁ D₂ Db cc)
    (completedDens (cellSide M) χ M D₁ D₂ Db cc)

/-- The exposed law of Lemma 24 on a torus of side `L`, `P_* = 100 L_c`,
strengths `σ t`. -/
def stdExposed (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (L : ℕ) [NeZero L]
    (c₀ : Site L) (st : Site L → Measure (ℝ × ℝ)) : Measure ((Site L → ℝ) × (Site L → ℝ)) :=
  exposedLaw L (cellSide M) (candPeriod M) c₀ M (markProb M) (stdCellLaw χ M D₁ D₂ Db cc) st

/-- The placement map of the exposed law is measurable. -/
theorem exposedMap_measurable (L Lc P : ℕ) [NeZero L] (c₀ : Site L) (σ : ℝ) :
    Measurable (exposedMap L Lc P c₀ σ) := by
  classical
  unfold exposedMap
  refine Measurable.prodMk (Measurable.of_eval fun z => ?_) (Measurable.of_eval fun z => ?_)
  · by_cases h : ∃ p : candSet L P c₀ × CellSlot Lc,
        cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z
    · simp only [dite_eq_left h]
      generalize h.choose = q
      have hc : ∀ i : candSet L P c₀,
          Measurable fun w : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) ×
            (Site L → ℝ) => w.1 i := fun i => (measurable_pi_apply i).comp measurable_fst
      refine Measurable.add (((measurable_pi_apply q.2).comp (measurable_snd.comp
        (measurable_fst.comp (hc q.1))))) ?_
      by_cases hs : q.2 = none
      · simp only [hs, true_and]
        exact Measurable.ite
          (measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp (hc q.1)))
            measurable_const)
          (measurable_snd.comp (measurable_snd.comp (hc q.1))) measurable_const
      · simp [hs]
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply z).comp measurable_snd
  · by_cases h : z ∈ candSet L P c₀
    · simp only [dite_eq_left h]
      have hc : Measurable fun w : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) ×
            (Site L → ℝ) => w.1 ⟨z, h⟩ := (measurable_pi_apply _).comp measurable_fst
      exact Measurable.ite
        (measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp hc)) measurable_const)
        (measurable_const.mul (measurable_fst.comp (measurable_snd.comp hc))) measurable_const
    · simp only [dite_eq_right h]
      exact measurable_const

private lemma exposed_cellStateLaw_isProbability {Lc : ℕ} (μ : Measure (Bool × CellCoord Lc))
    [IsProbabilityMeasure μ] (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (cellStateLaw μ ν) := by
  have ht : MeasurableSet {p : Bool × CellCoord Lc | p.1 = true} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hf : MeasurableSet {p : Bool × CellCoord Lc | p.1 = false} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hd : Disjoint {p : Bool × CellCoord Lc | p.1 = true} {p | p.1 = false} :=
    Set.disjoint_left.2 fun p h1 h2 => by simp_all
  have hu : {p : Bool × CellCoord Lc | p.1 = true} ∪ {p | p.1 = false} = Set.univ := by
    ext p; cases p.1 <;> simp
  refine ⟨?_⟩
  rw [cellStateLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one, Measure.restrict_apply_univ]
  rw [← measure_union hd hf, hu, measure_univ]

/-- The exposed law is a probability measure when the cell law and every status law are. -/
theorem exposedLaw_isProbability (L Lc P : ℕ) [NeZero L] (c₀ : Site L) (M σ : ℝ)
    (μ : Measure (Bool × CellCoord Lc)) [IsProbabilityMeasure μ]
    (st : Site L → Measure (ℝ × ℝ)) (hst : ∀ c, IsProbabilityMeasure (st c)) :
    IsProbabilityMeasure (exposedLaw L Lc P c₀ M σ μ st) := by
  have : ∀ c, IsProbabilityMeasure (st c) := hst
  have : ∀ c, IsProbabilityMeasure (cellStateLaw μ (st c)) := fun c =>
    exposed_cellStateLaw_isProbability μ (st c)
  refine ⟨?_⟩
  rw [exposedLaw, Measure.map_apply (exposedMap_measurable L Lc P c₀ σ) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma exposed_sum_open (n : ℕ) (q e : ℝ) :
    ∑ A : Finset (Fin (n + 1)),
        q ^ A.card * e ^ (n + 1 - A.card) * (((n + 1 : ℕ) : ℝ) - A.card) =
      ((n + 1 : ℕ) : ℝ) * e * (q + e) ^ n := by
  have h := Finset.sum_powerset_apply_card (α := ℝ) (β := Fin (n + 1)) (x := Finset.univ)
    (fun k : ℕ => q ^ k * e ^ (n + 1 - k) * (((n + 1 : ℕ) : ℝ) - k))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  rw [h, Finset.sum_range_succ, add_pow, Finset.mul_sum]
  simp only [sub_self, mul_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hch : ((n + 1).choose k : ℝ) * ((n + 1 : ℕ) - k : ℝ) = (n.choose k : ℝ) * (n + 1 : ℕ) := by
    have := Nat.choose_mul_succ_eq n k
    have h2 : (((n + 1).choose k * (n + 1 - k) : ℕ) : ℝ) = ((n.choose k * (n + 1) : ℕ) : ℝ) := by
      rw [this]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h2
    push_cast at h2 ⊢
    linarith
  have hpow : e ^ (n + 1 - k) = e ^ (n - k) * e := by
    rw [← pow_succ]; congr 1; omega
  rw [nsmul_eq_mul, hpow]
  push_cast at hch ⊢
  linear_combination (q ^ k * e ^ (n - k) * e) * hch

private lemma exposed_sum_weight (n : ℕ) (q e : ℝ) :
    ∑ A : Finset (Fin n), q ^ A.card * e ^ (n - A.card) = (q + e) ^ n :=
  Fin.sum_pow_mul_eq_add_pow q e

/-- The mean relative strength at time `s` (§39.3.3): over the closed sets of the
`m` ordinary copies, `E t = τ + (1 - τ) e^{-s}`. -/
theorem mean_strength (m : ℕ) (hm : 1 ≤ m) (τ s : ℝ) :
    ∑ A : Finset (Fin m), clockWeight m s A * (τ + (1 - τ) / m * ((m : ℝ) - A.card)) =
      τ + (1 - τ) * Real.exp (-s) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hq : (1 - Real.exp (-s)) + Real.exp (-s) = 1 := by ring
  have h1 := exposed_sum_weight (n + 1) (1 - Real.exp (-s)) (Real.exp (-s))
  have h2 := exposed_sum_open n (1 - Real.exp (-s)) (Real.exp (-s))
  rw [hq, one_pow] at h1 h2
  have hm0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [clockWeight, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ A : Finset (Fin (n + 1)), (1 - Real.exp (-s)) ^ A.card *
      Real.exp (-s) ^ (n + 1 - A.card) * τ = τ := by
    rw [← Finset.sum_mul, h1, one_mul]
  have e2 : ∑ A : Finset (Fin (n + 1)), (1 - Real.exp (-s)) ^ A.card *
      Real.exp (-s) ^ (n + 1 - A.card) * ((1 - τ) / ((n + 1 : ℕ) : ℝ) *
        (((n + 1 : ℕ) : ℝ) - A.card)) = (1 - τ) * Real.exp (-s) := by
    have : ∀ A : Finset (Fin (n + 1)), (1 - Real.exp (-s)) ^ A.card *
        Real.exp (-s) ^ (n + 1 - A.card) * ((1 - τ) / ((n + 1 : ℕ) : ℝ) *
          (((n + 1 : ℕ) : ℝ) - A.card)) = (1 - τ) / ((n + 1 : ℕ) : ℝ) *
        ((1 - Real.exp (-s)) ^ A.card * Real.exp (-s) ^ (n + 1 - A.card) *
          (((n + 1 : ℕ) : ℝ) - A.card)) := fun A => by ring
    rw [Finset.sum_congr rfl fun A _ => this A, ← Finset.mul_sum, h2]
    field_simp
  rw [e1, e2]

end Anderson2D.Sampling
