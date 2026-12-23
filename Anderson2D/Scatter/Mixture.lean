module

public import Anderson2D.MainDefs
public import Anderson2D.Clock.Law
public import Anderson2D.Clock.Step
public import Anderson2D.Clock.Space
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The clock mixture at real times, §37.2.1

The law of the closed set of rate-one clocks at a real time as an explicit mixture, its
identification with the node expectations of the grid clocks, its time derivative, and the
tail of the number of closed clocks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Transmission

section Mixture

open Anderson2D.Clock Anderson2D.Grid

variable {m : ℕ}

/-- The weight `(1 − e^{−s})^{|A|} e^{−s(m − |A|)}` of the closed set `A` at time `s`. -/
def clockWeight (m : ℕ) (s : ℝ) (A : Finset (Fin m)) : ℝ :=
  (1 - Real.exp (-s)) ^ A.card * Real.exp (-s) ^ (m - A.card)

/-- The law of the shifts given the closed set `A`: `ν_a` on `A`, `0` on open copies. -/
def stateLaw (ν : Fin m → Measure ℝ) (A : Finset (Fin m)) : Measure (Fin m → ℝ) :=
  Measure.pi fun a => if a ∈ A then ν a else Measure.dirac 0

/-- The exact expectation `Σ_A w_A(s) ∫ G(A, y) dν^A` of a state function at real time `s`. -/
def clockMix (ν : Fin m → Measure ℝ) (G : Finset (Fin m) → (Fin m → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∑ A, clockWeight m s A * ∫ y, G A y ∂(stateLaw ν A)

/-- The rung sets increase. -/
theorem clockRung_mono {n : ℕ} {ι : Type*} [Fintype ι] (ω : ClockSpace ι n m) {j j' : ℕ}
    (h : j ≤ j') : clockRung ω j ⊆ clockRung ω j' := by
  intro a ha
  simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  obtain ⟨i, hi, hc⟩ := ha
  exact ⟨i, lt_of_lt_of_le hi h, hc⟩

/-- Each state law is a probability measure. -/
instance mixture_stateLaw_isProb (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    (A : Finset (Fin m)) : IsProbabilityMeasure (stateLaw ν A) := by
  unfold stateLaw
  have : ∀ a, IsProbabilityMeasure (if a ∈ A then ν a else Measure.dirac (0 : ℝ)) := by
    intro a
    split_ifs <;> infer_instance
  infer_instance

/-- A bounded measurable function is integrable for a finite measure. -/
private theorem mixture_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact hC x)

/-- The point of the clock sample space whose seeds are `(C k, U k)`, with zero draws. -/
def mixture_pt {n : ℕ} {ι : Type*} (C : Fin (n + 1) → Fin m → Bool)
    (U : Fin (n + 1) → Fin m → ℝ) : ClockSpace ι n m :=
  (fun k => (C k, U k), 0, 0)

/-- The coins and the shifts of the seeds of a sample point. -/
def mixture_split {n : ℕ} {ι : Type*} (ω : ClockSpace ι n m) :
    (Fin (n + 1) → Fin m → Bool) × (Fin (n + 1) → Fin m → ℝ) :=
  (fun k => (ω.1 k).1, fun k => (ω.1 k).2)

/-- The law of the coins of the seeds at all nodes. -/
def mixture_coinLaw {n : ℕ} (g : GridNodes n) : Measure (Fin (n + 1) → Fin m → Bool) :=
  Measure.pi fun k : Fin (n + 1) => Measure.pi fun _ : Fin m =>
    bernoulliMeasure true false (clockProb (if (k : ℕ) = 0 then 0 else clockStep g ((k : ℕ) - 1)))

/-- The law of the coins of the seeds is a probability measure. -/
instance mixture_coinLaw_isProb {n : ℕ} (g : GridNodes n) :
    IsProbabilityMeasure (mixture_coinLaw (m := m) g) := by
  unfold mixture_coinLaw
  infer_instance

/-- The law of the shifts of the seeds at all nodes. -/
def mixture_shiftLaw {n : ℕ} (ν : Fin m → Measure ℝ) :
    Measure (Fin (n + 1) → Fin m → ℝ) :=
  Measure.pi fun _ : Fin (n + 1) => Measure.pi ν

/-- The law of the shifts of the seeds is a probability measure. -/
instance mixture_shiftLaw_isProb {n : ℕ} (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] : IsProbabilityMeasure (mixture_shiftLaw (n := n) ν) := by
  unfold mixture_shiftLaw
  infer_instance

/-- The law of the coins and the shifts of the seeds is the product of the laws of the coins and
of the shifts. -/
private theorem mixture_split_mp {n : ℕ} {ι : Type*} [Fintype ι] (g : GridNodes n)
    (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)] :
    MeasurePreserving (mixture_split (ι := ι) (n := n) (m := m)) (clockMeasure (ι := ι) g ν)
      ((mixture_coinLaw g).prod (mixture_shiftLaw ν)) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have h1 : MeasurePreserving (Prod.fst : ClockSpace ι n m → _) (clockMeasure (ι := ι) g ν)
      (Measure.pi (clockSeedLaw g ν)) := measurePreserving_fst
  have h2 := measurePreserving_arrowProdEquivProdArrow (Fin m → Bool) (Fin m → ℝ) (Fin (n + 1))
    (fun k => Measure.pi fun _ : Fin m => bernoulliMeasure true false
      (clockProb (if (k : ℕ) = 0 then 0 else clockStep g ((k : ℕ) - 1))))
    (fun _ => Measure.pi ν)
  exact h2.comp h1

/-- The rung set depends only on the seeds. -/
private theorem mixture_rung_congr {n : ℕ} {ι : Type*} {ω ω' : ClockSpace ι n m}
    (h : ω.1 = ω'.1) (j : ℕ) : clockRung ω j = clockRung ω' j := by
  obtain ⟨x, r⟩ := ω
  obtain ⟨x', r'⟩ := ω'
  have hx : x = x' := h
  subst hx
  rfl

/-- The shifts of the rung copies depend only on the seeds. -/
private theorem mixture_y_congr {n : ℕ} {ι : Type*} {ω ω' : ClockSpace ι n m}
    (h : ω.1 = ω'.1) (j : ℕ) : clockY ω j = clockY ω' j := by
  obtain ⟨x, r⟩ := ω
  obtain ⟨x', r'⟩ := ω'
  have hx : x = x' := h
  subst hx
  rfl

/-- The node of the closure of copy `a`, as a node of the grid (`s_n` if it does not close). -/
def mixture_idx {n : ℕ} {ι : Type*} (ω : ClockSpace ι n m) (a : Fin m) :
    Fin (n + 1) :=
  ⟨min (clockFirst ω a) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The shift of a rung copy is the shift of the seed at its closure node. -/
private theorem mixture_y_eq {n : ℕ} {ι : Type*} (ω : ClockSpace ι n m) (j : ℕ)
    (a : Fin m) :
    clockY ω j a = if a ∈ clockRung ω j then (ω.1 (mixture_idx ω a)).2 a else 0 := by
  unfold clockY
  by_cases ha : a ∈ clockRung ω j
  · rw [ite_eq_left ha, ite_eq_left ha]
    have hex : ∃ i, clockCoin ω i a = true := by
      simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨i, -, hi⟩ := ha
      exact ⟨i, hi⟩
    have hlt : Nat.find hex + 1 < n + 1 := by
      by_contra hn
      have hcoin : ∀ i, ¬i + 1 < n + 1 → clockCoin ω i a = false := by
        intro i hi
        unfold clockCoin clockSeedAt
        rw [dite_eq_right hi]
      have h1 := hcoin _ hn
      rw [Nat.find_spec hex] at h1
      exact Bool.noConfusion h1
    have hfirst : clockFirst ω a = Nat.find hex + 1 := by
      unfold clockFirst
      rw [dite_eq_left hex]
    have hidx : mixture_idx ω a = ⟨Nat.find hex + 1, hlt⟩ :=
      Fin.ext (by unfold mixture_idx; simp only [hfirst]; omega)
    unfold clockShift
    rw [dite_eq_left hex, hidx]
    unfold clockSeedAt
    rw [dite_eq_left hlt]
  · rw [ite_eq_right ha, ite_eq_right ha]

/-- The coins of the steps depend only on the coins of the seeds. -/
private theorem mixture_coin_congr {n : ℕ} {ι : Type*} {ω ω' : ClockSpace ι n m}
    (h : ∀ k, (ω.1 k).1 = (ω'.1 k).1) (i : ℕ) (a : Fin m) :
    clockCoin ω i a = clockCoin ω' i a := by
  unfold clockCoin clockSeedAt
  by_cases hk : i + 1 < n + 1
  · rw [dite_eq_left hk, dite_eq_left hk, h]
  · rw [dite_eq_right hk, dite_eq_right hk]

/-- The rung set depends only on the coins of the seeds. -/
private theorem mixture_rung_congr' {n : ℕ} {ι : Type*} {ω ω' : ClockSpace ι n m}
    (h : ∀ k, (ω.1 k).1 = (ω'.1 k).1) (j : ℕ) : clockRung ω j = clockRung ω' j := by
  simp only [clockRung, mixture_coin_congr h]

/-- The closure node of a copy depends only on the coins of the seeds. -/
private theorem mixture_idx_congr {n : ℕ} {ι : Type*} {ω ω' : ClockSpace ι n m}
    (h : ∀ k, (ω.1 k).1 = (ω'.1 k).1) (a : Fin m) : mixture_idx ω a = mixture_idx ω' a := by
  have hc : ∀ i, clockCoin ω i a = true ↔ clockCoin ω' i a = true := fun i => by
    rw [mixture_coin_congr h]
  have hfirst : clockFirst ω a = clockFirst ω' a := by
    unfold clockFirst
    by_cases hex : ∃ i, clockCoin ω i a = true
    · have hex' := (exists_congr hc).1 hex
      rw [dite_eq_left hex, dite_eq_left hex']
      exact congrArg (· + 1) (Nat.find_congr' (hc _))
    · rw [dite_eq_right hex, dite_eq_right (mt (exists_congr hc).2 hex)]
  unfold mixture_idx
  simp only [hfirst]

/-- Reading the coordinate `(κ a, a)` of an array of independent shifts, for each copy `a`, gives
independent shifts of the copies. -/
private theorem mixture_pick_law {n : ℕ} (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    (κ : Fin m → Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) => Measure.pi ν).map
        (fun (U : Fin (n + 1) → Fin m → ℝ) (a : Fin m) => U (κ a) a) = Measure.pi ν := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hmeas : Measurable (fun (U : Fin (n + 1) → Fin m → ℝ) (a : Fin m) => U (κ a) a) :=
    measurable_pi_iff.2 fun a => (measurable_pi_apply a).comp (measurable_pi_apply (κ a))
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (U : Fin (n + 1) → Fin m → ℝ) (a : Fin m) => U (κ a) a) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k => Set.univ.pi fun a => if κ a = k then s a else Set.univ := by
    ext U
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h k a
      by_cases hk : κ a = k
      · subst hk
        simpa using h a
      · simp [hk]
    · intro h a
      simpa using h (κ a) a
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_eq_single (κ a)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- The shifts of the rung copies, read from the seeds at the closure nodes, have the state law. -/
private theorem mixture_shift_law {n : ℕ} (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] (κ : Fin m → Fin (n + 1)) (A : Finset (Fin m)) :
    (Measure.pi fun _ : Fin (n + 1) => Measure.pi ν).map
        (fun (U : Fin (n + 1) → Fin m → ℝ) (a : Fin m) => if a ∈ A then U (κ a) a else 0) =
      stateLaw ν A := by
  have hT : Measurable (fun (U : Fin (n + 1) → Fin m → ℝ) (a : Fin m) => U (κ a) a) :=
    measurable_pi_iff.2 fun a => (measurable_pi_apply a).comp (measurable_pi_apply (κ a))
  have hf : ∀ a : Fin m, Measurable (fun z : ℝ => if a ∈ A then z else 0) := by
    intro a
    by_cases ha : a ∈ A
    · simp only [ha, ite_true]
      exact measurable_id
    · simp [ha]
  have hΦ : Measurable (fun (y : Fin m → ℝ) (a : Fin m) => if a ∈ A then y a else 0) :=
    measurable_pi_iff.2 fun a => (hf a).comp (measurable_pi_apply a)
  have hY : (fun (U : Fin (n + 1) → Fin m → ℝ) (a : Fin m) => if a ∈ A then U (κ a) a else 0) =
      (fun (y : Fin m → ℝ) (a : Fin m) => if a ∈ A then y a else 0) ∘
        (fun (U : Fin (n + 1) → Fin m → ℝ) (a : Fin m) => U (κ a) a) := rfl
  rw [hY, ← Measure.map_map hΦ hT, mixture_pick_law ν κ]
  rw [Measure.pi_map_pi (μ := ν) (f := fun a z => if a ∈ A then z else 0)
    fun a => (hf a).aemeasurable]
  unfold stateLaw
  congr 1
  funext a
  by_cases ha : a ∈ A
  · simp [ha]
  · simp [ha, Measure.map_const]

/-- The rung set at a point with given coins does not depend on the shifts. -/
private theorem mixture_pt_rung {n : ℕ} {ι : Type*} (C : Fin (n + 1) → Fin m → Bool)
    (U : Fin (n + 1) → Fin m → ℝ) (j : ℕ) :
    clockRung (mixture_pt (ι := ι) C U) j = clockRung (mixture_pt (ι := ι) C 0) j :=
  mixture_rung_congr' (ω := mixture_pt (ι := ι) C U) (ω' := mixture_pt (ι := ι) C 0)
    (fun _ => rfl) j

/-- The shifts of the rung copies at a point with given coins and shifts. -/
private theorem mixture_pt_y {n : ℕ} {ι : Type*} (C : Fin (n + 1) → Fin m → Bool)
    (U : Fin (n + 1) → Fin m → ℝ) (j : ℕ) :
    clockY (mixture_pt (ι := ι) C U) j = fun a =>
      if a ∈ clockRung (mixture_pt (ι := ι) C 0) j then
        U (mixture_idx (mixture_pt (ι := ι) C 0) a) a else 0 := by
  funext a
  have hidx : mixture_idx (mixture_pt (ι := ι) C U) a = mixture_idx (mixture_pt (ι := ι) C 0) a :=
    mixture_idx_congr (ω := mixture_pt (ι := ι) C U) (ω' := mixture_pt (ι := ι) C 0)
      (fun _ => rfl) a
  rw [mixture_y_eq, mixture_pt_rung, hidx]
  rfl

/-- The shifts of the rung copies are a measurable function of the array of shifts. -/
private theorem mixture_pt_measurable {n : ℕ} {ι : Type*}
    (C : Fin (n + 1) → Fin m → Bool) (j : ℕ) :
    Measurable fun U : Fin (n + 1) → Fin m → ℝ => clockY (mixture_pt (ι := ι) C U) j := by
  simp_rw [mixture_pt_y]
  refine measurable_pi_iff.2 fun a => ?_
  by_cases ha : a ∈ clockRung (mixture_pt (ι := ι) C 0) j
  · simp only [ha, ite_true]
    exact (measurable_pi_apply a).comp
      (measurable_pi_apply (mixture_idx (mixture_pt (ι := ι) C 0) a))
  · simp only [ha, ite_false]
    exact measurable_const

/-- For fixed coins, the expectation over the shifts of a state function at `(A_j, y_j)` is its
expectation over the state law of the rung set. -/
private theorem mixture_inner {n : ℕ} {ι : Type*} (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {G : Finset (Fin m) → (Fin m → ℝ) → ℝ}
    (hGm : ∀ A, Measurable (G A)) (j : ℕ) (C : Fin (n + 1) → Fin m → Bool) :
    ∫ U, G (clockRung (mixture_pt (ι := ι) C U) j) (clockY (mixture_pt (ι := ι) C U) j)
        ∂(mixture_shiftLaw ν) =
      ∫ y, G (clockRung (mixture_pt (ι := ι) C 0) j) y
        ∂(stateLaw ν (clockRung (mixture_pt (ι := ι) C 0) j)) := by
  set A := clockRung (mixture_pt (ι := ι) C 0) j with hA
  have hY : ∀ U : Fin (n + 1) → Fin m → ℝ,
      G (clockRung (mixture_pt (ι := ι) C U) j) (clockY (mixture_pt (ι := ι) C U) j) =
        G A ((fun (U : Fin (n + 1) → Fin m → ℝ) (a : Fin m) =>
          if a ∈ A then U (mixture_idx (mixture_pt (ι := ι) C 0) a) a else 0) U) := by
    intro U
    rw [mixture_pt_rung, mixture_pt_y]
  simp_rw [hY]
  have hm : Measurable (fun (U : Fin (n + 1) → Fin m → ℝ) (a : Fin m) =>
      if a ∈ A then U (mixture_idx (mixture_pt (ι := ι) C 0) a) a else 0) := by
    have := mixture_pt_measurable (ι := ι) C j
    simp_rw [mixture_pt_y] at this
    exact this
  rw [← mixture_shift_law ν (mixture_idx (mixture_pt (ι := ι) C 0)) A,
    integral_map hm.aemeasurable (hGm A).aestronglyMeasurable]
  rfl

/-- The node times are nonnegative. -/
private theorem mixture_clockTime_nonneg {n : ℕ} (g : GridNodes n) (j : ℕ) :
    0 ≤ clockTime g j := by
  unfold clockTime
  split_ifs with h
  · rw [← g.time_zero]
    exact g.strictMono.monotone (Fin.zero_le _)
  · rw [← g.time_zero]
    exact g.strictMono.monotone (Fin.zero_le _)

/-- The joint law of `(A_j, y_j)` at a node is the mixture at `s_j`. -/
theorem clockMix_node {n : ℕ} {ι : Type*} [Fintype ι] (g : GridNodes n)
    (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Gb : ℝ} (hGm : ∀ A, Measurable (G A))
    (hGb : ∀ A y, |G A y| ≤ Gb) (j : ℕ) :
    ∫ ω, G (clockRung ω j) (clockY ω j) ∂(clockMeasure (ι := ι) g ν) =
      clockMix ν G (clockTime g j) := by
  set ψ : Finset (Fin m) → ℝ := fun A => ∫ y, G A y ∂(stateLaw ν A) with hψ
  set F' : ((Fin (n + 1) → Fin m → Bool) × (Fin (n + 1) → Fin m → ℝ)) → ℝ := fun z =>
    G (clockRung (mixture_pt (ι := ι) z.1 z.2) j) (clockY (mixture_pt (ι := ι) z.1 z.2) j)
    with hF'
  have hmp := mixture_split_mp (ι := ι) g ν
  have hF : ∀ ω : ClockSpace ι n m,
      G (clockRung ω j) (clockY ω j) = F' (mixture_split ω) := by
    intro ω
    have h : ω.1 = (mixture_pt (ι := ι) (mixture_split ω).1 (mixture_split ω).2).1 := rfl
    simp only [hF']
    rw [mixture_rung_congr h j, mixture_y_congr h j]
  have hF'm : Measurable F' := by
    refine measurable_from_prod_countable_right fun C => ?_
    have h1 : (fun U : Fin (n + 1) → Fin m → ℝ => F' (C, U)) = fun U =>
        G (clockRung (mixture_pt (ι := ι) C 0) j) (clockY (mixture_pt (ι := ι) C U) j) := by
      funext U
      simp only [hF']
      rw [mixture_pt_rung]
    rw [h1]
    exact (hGm _).comp (mixture_pt_measurable (ι := ι) C j)
  -- the integral over the sample space is the iterated integral over coins and shifts
  have hint1 : ∫ ω, G (clockRung ω j) (clockY ω j) ∂(clockMeasure (ι := ι) g ν) =
      ∫ C, ψ (clockRung (mixture_pt (ι := ι) C 0) j) ∂(mixture_coinLaw g) := by
    simp_rw [hF]
    rw [← integral_map hmp.measurable.aemeasurable hF'm.aestronglyMeasurable, hmp.map_eq,
      integral_prod _ (mixture_integrable hF'm fun z => hGb _ _)]
    refine integral_congr_ae (ae_of_all _ fun C => ?_)
    exact mixture_inner ν hGm j C
  have hint2 : ∫ ω, ψ (clockRung ω j) ∂(clockMeasure (ι := ι) g ν) =
      ∫ C, ψ (clockRung (mixture_pt (ι := ι) C 0) j) ∂(mixture_coinLaw g) := by
    have h1 : ∀ ω : ClockSpace ι n m, ψ (clockRung ω j) =
        (fun z : (Fin (n + 1) → Fin m → Bool) × (Fin (n + 1) → Fin m → ℝ) =>
          ψ (clockRung (mixture_pt (ι := ι) z.1 0) j)) (mixture_split ω) := by
      intro ω
      change ψ (clockRung ω j) = ψ (clockRung (mixture_pt (ι := ι) (mixture_split ω).1 0) j)
      rw [mixture_rung_congr' (ω := ω) (ω' := mixture_pt (ι := ι) (mixture_split ω).1 0)
        (fun _ => rfl) j]
    have hm : Measurable (fun z : (Fin (n + 1) → Fin m → Bool) × (Fin (n + 1) → Fin m → ℝ) =>
        ψ (clockRung (mixture_pt (ι := ι) z.1 0) j)) :=
      (Measurable.of_discrete
        (f := fun C : Fin (n + 1) → Fin m → Bool => ψ (clockRung (mixture_pt (ι := ι) C 0) j))).comp
          measurable_fst
    refine (integral_congr_ae (ae_of_all _ h1)).trans ?_
    rw [← integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable, hmp.map_eq,
      integral_fun_fst (μ := mixture_coinLaw g) (ν := mixture_shiftLaw ν)
        (fun C : Fin (n + 1) → Fin m → Bool => ψ (clockRung (mixture_pt (ι := ι) C 0) j)),
      probReal_univ, one_smul]
  have hev : ∀ A : Finset (Fin m), MeasurableSet {ω : ClockSpace ι n m | clockRung ω j = A} := by
    intro A
    have h1 : {ω : ClockSpace ι n m | clockRung ω j = A} = mixture_split ⁻¹'
        (Prod.fst ⁻¹' {C : Fin (n + 1) → Fin m → Bool |
          clockRung (mixture_pt (ι := ι) C 0) j = A}) := by
      ext ω
      change clockRung ω j = A ↔ clockRung (mixture_pt (ι := ι) (mixture_split ω).1 0) j = A
      rw [mixture_rung_congr' (ω := ω) (ω' := mixture_pt (ι := ι) (mixture_split ω).1 0)
        (fun _ => rfl) j]
    rw [h1]
    exact hmp.measurable (measurable_fst MeasurableSet.of_discrete)
  have hsum : ∫ ω, ψ (clockRung ω j) ∂(clockMeasure (ι := ι) g ν) =
      ∑ A, (clockMeasure (ι := ι) g ν).real {ω | clockRung ω j = A} * ψ A := by
    have hsplit : (fun ω : ClockSpace ι n m => ψ (clockRung ω j)) = fun ω =>
        ∑ A, {ω : ClockSpace ι n m | clockRung ω j = A}.indicator (fun _ => ψ A) ω := by
      funext ω
      rw [Finset.sum_eq_single (clockRung ω j)]
      · rw [Set.indicator_of_mem]
        exact rfl
      · intro A _ hA
        exact Set.indicator_of_notMem (fun h : clockRung ω j = A => hA h.symm) _
      · simp
    rw [hsplit, integral_finsetSum _ fun A _ => (integrable_const (ψ A)).indicator (hev A)]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_indicator_const _ (hev A), smul_eq_mul]
  have hs0 : 0 ≤ clockTime g j := mixture_clockTime_nonneg g j
  have hp1 : Real.exp (-clockTime g j) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hs0)
  have hweight : ∀ A : Finset (Fin m),
      (clockMeasure (ι := ι) g ν).real {ω | clockRung ω j = A} =
        clockWeight m (clockTime g j) A := by
    intro A
    rw [measureReal_def, clockRung_law g ν j A, ENNReal.toReal_ofReal]
    · rfl
    · exact mul_nonneg (pow_nonneg (sub_nonneg.2 hp1) _) (pow_nonneg (Real.exp_pos _).le _)
  rw [hint1, ← hint2, hsum]
  unfold clockMix
  exact Finset.sum_congr rfl fun A _ => by rw [hweight A]

/-- Closing a copy `a` outside `A`: replacing the `a`-coordinate of a sample of the state law of `A`
by an independent sample of `ν a` gives the state law of `A ∪ {a}`. -/
private theorem mixture_update_law (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    (A : Finset (Fin m)) {a : Fin m} (ha : a ∉ A) :
    ((stateLaw ν A).prod (ν a)).map
        (fun p : (Fin m → ℝ) × ℝ => Function.update p.1 a p.2) =
      stateLaw ν (insert a A) := by
  unfold stateLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin m → ℝ) × ℝ => Function.update p.1 a p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun b => if b = a then Set.univ else s b) ×ˢ s a := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun b => ?_, by simpa using h a⟩
      by_cases hb : b = a
      · simp [hb]
      · simpa [hb] using h b
    · rintro ⟨h1, h2⟩ b
      by_cases hb : b = a
      · subst hb
        simpa using h2
      · simpa [hb] using h1 b
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ
      (fun b => (if b ∈ insert a A then ν b else Measure.dirac (0 : ℝ)) (s b))
      (Finset.mem_univ a)]
  have h1 : ∏ b ∈ Finset.univ.erase a,
      (if b ∈ A then ν b else Measure.dirac (0 : ℝ)) (if b = a then Set.univ else s b) =
      ∏ b ∈ Finset.univ.erase a,
        (if b ∈ insert a A then ν b else Measure.dirac (0 : ℝ)) (s b) := by
    refine Finset.prod_congr rfl fun b hb => ?_
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    simp [hba]
  rw [h1]
  simp [ha]
  ring

/-- The expectation of a bounded measurable function over a probability measure is bounded by the
bound. -/
private theorem mixture_abs_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this

/-- Closing one copy `a ∉ A` changes the state expectation from that of `A` to that of
`A ∪ {a}`. -/
private theorem mixture_gen_term (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Gb : ℝ} (hGm : ∀ A, Measurable (G A))
    (hGb : ∀ A y, |G A y| ≤ Gb) (A : Finset (Fin m)) {a : Fin m} (ha : a ∉ A) :
    ∫ y, (∫ z, (G (insert a A) (Function.update y a z) - G A y) ∂ν a) ∂(stateLaw ν A) =
      (∫ y, G (insert a A) y ∂(stateLaw ν (insert a A))) - ∫ y, G A y ∂(stateLaw ν A) := by
  have hm1 : Measurable fun p : (Fin m → ℝ) × ℝ => G (insert a A) (Function.update p.1 a p.2) :=
    (hGm _).comp measurable_update'
  have hi1 : ∀ y, Integrable (fun z => G (insert a A) (Function.update y a z)) (ν a) := fun y =>
    mixture_integrable (hm1.comp measurable_prodMk_left) fun z => hGb _ _
  have hinner : ∀ y, ∫ z, (G (insert a A) (Function.update y a z) - G A y) ∂ν a =
      (∫ z, G (insert a A) (Function.update y a z) ∂ν a) - G A y := by
    intro y
    rw [integral_sub (hi1 y) (integrable_const _), integral_const, probReal_univ, one_smul]
  have hIm : Measurable fun y : Fin m → ℝ =>
      ∫ z, G (insert a A) (Function.update y a z) ∂ν a :=
    (hm1.stronglyMeasurable.integral_prod_right' (ν := ν a)).measurable
  have hI : Integrable (fun y : Fin m → ℝ => ∫ z, G (insert a A) (Function.update y a z) ∂ν a)
      (stateLaw ν A) :=
    mixture_integrable hIm fun y => mixture_abs_integral_le fun z => hGb _ _
  have hGA : Integrable (G A) (stateLaw ν A) := mixture_integrable (hGm A) (hGb A)
  have hprod : ∫ y, (∫ z, G (insert a A) (Function.update y a z) ∂ν a) ∂(stateLaw ν A) =
      ∫ y, G (insert a A) y ∂(stateLaw ν (insert a A)) := by
    rw [← mixture_update_law ν A ha, integral_map measurable_update'.aemeasurable
      (hGm _).aestronglyMeasurable,
      integral_prod _ (mixture_integrable (μ := (stateLaw ν A).prod (ν a)) hm1
        fun p => hGb _ _)]
  simp_rw [hinner]
  rw [integral_sub hI hGA, hprod]

/-- The expectation of the generator of a state function, over the state law of `A`. -/
private theorem mixture_gen_integral (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Gb : ℝ} (hGm : ∀ A, Measurable (G A))
    (hGb : ∀ A y, |G A y| ≤ Gb) (A : Finset (Fin m)) :
    ∫ y, clockGen ν (fun A y _ => G A y) A y 0 ∂(stateLaw ν A) =
      ∑ a ∈ Aᶜ, ((∫ y, G (insert a A) y ∂(stateLaw ν (insert a A))) -
        ∫ y, G A y ∂(stateLaw ν A)) := by
  unfold clockGen
  have hint : ∀ a ∈ Aᶜ, Integrable
      (fun y : Fin m → ℝ => ∫ z, (G (insert a A) (Function.update y a z) - G A y) ∂ν a)
      (stateLaw ν A) := by
    intro a _
    have hm : Measurable fun p : (Fin m → ℝ) × ℝ =>
        G (insert a A) (Function.update p.1 a p.2) - G A p.1 :=
      ((hGm _).comp measurable_update').sub ((hGm A).comp measurable_fst)
    refine mixture_integrable (hm.stronglyMeasurable.integral_prod_right' (ν := ν a)).measurable
      fun y => mixture_abs_integral_le (C := 2 * Gb) fun z => ?_
    have h1 := hGb (insert a A) (Function.update y a z)
    have h2 := hGb A y
    calc |G (insert a A) (Function.update y a z) - G A y|
        ≤ |G (insert a A) (Function.update y a z)| + |G A y| := abs_sub _ _
      _ ≤ 2 * Gb := by linarith
  simp only []
  rw [integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun a ha =>
    mixture_gen_term ν hGm hGb A (by simpa using ha)

/-- The weight `(1 − e^{−s})^{|A|} e^{−s(m − |A|)}` has the derivative
`|A| (1 − e^{−s})^{|A|−1} e^{−s(m − |A| + 1)} − (m − |A|) (1 − e^{−s})^{|A|} e^{−s(m − |A|)}`. -/
private theorem mixture_hasDerivAt_weight (m : ℕ) (A : Finset (Fin m)) (s : ℝ) :
    HasDerivAt (fun s => clockWeight m s A)
      ((A.card : ℝ) * (1 - Real.exp (-s)) ^ (A.card - 1) * Real.exp (-s) ^ (m - A.card + 1) -
        ((m - A.card : ℕ) : ℝ) * ((1 - Real.exp (-s)) ^ A.card * Real.exp (-s) ^ (m - A.card)))
      s := by
  have hq : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-s)) s := by
    simpa using ((hasDerivAt_neg s).exp).const_sub 1
  have hp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  have h := (hq.fun_pow A.card).fun_mul (hp.fun_pow (m - A.card))
  unfold clockWeight
  convert h using 1
  rcases Nat.eq_zero_or_pos (m - A.card) with h0 | h0
  · simp only [h0, pow_succ, pow_zero]
    simp
  · obtain ⟨r, hr⟩ : ∃ r, m - A.card = r + 1 := ⟨m - A.card - 1, by omega⟩
    rw [hr]
    simp only [pow_succ, Nat.add_sub_cancel]
    push_cast
    ring

/-- Reindexing the pairs `(A, a)` with `a ∉ A` by `(A ∪ {a}, a)`. -/
private theorem mixture_reindex (f : Finset (Fin m) → Fin m → ℝ) :
    ∑ A, ∑ a ∈ Aᶜ, f A a = ∑ B, ∑ a ∈ B, f (B.erase a) a := by
  rw [Finset.sum_sigma' Finset.univ (fun A : Finset (Fin m) => Aᶜ) (fun A a => f A a),
    Finset.sum_sigma' Finset.univ (fun B : Finset (Fin m) => B) (fun B a => f (B.erase a) a)]
  refine Finset.sum_bij' (fun x _ => (⟨insert x.2 x.1, x.2⟩ : Σ _ : Finset (Fin m), Fin m))
    (fun x _ => (⟨x.1.erase x.2, x.2⟩ : Σ _ : Finset (Fin m), Fin m)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, a⟩ h
    simp
  · rintro ⟨B, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at h
    simp [h]
  · rintro ⟨A, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and] at h
    simp [h]
  · rintro ⟨B, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at h
    simp [h]
  · rintro ⟨A, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and] at h
    simp [h]

/-- Summing the weights against the one-closure differences of `c` gives the term-wise
derivative of the weights against `c`. -/
private theorem mixture_weight_sum (c : Finset (Fin m) → ℝ) (s : ℝ) :
    ∑ A, clockWeight m s A * ∑ a ∈ Aᶜ, (c (insert a A) - c A) =
      ∑ B, ((B.card : ℝ) * (1 - Real.exp (-s)) ^ (B.card - 1) * Real.exp (-s) ^ (m - B.card + 1) -
        ((m - B.card : ℕ) : ℝ) * ((1 - Real.exp (-s)) ^ B.card * Real.exp (-s) ^ (m - B.card))) *
          c B := by
  have hA : ∀ A : Finset (Fin m), clockWeight m s A * ∑ a ∈ Aᶜ, (c (insert a A) - c A) =
      (∑ a ∈ Aᶜ, clockWeight m s A * c (insert a A)) -
        ((m - A.card : ℕ) : ℝ) * (clockWeight m s A * c A) := by
    intro A
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h1 : ∀ B : Finset (Fin m), ∑ a ∈ B, clockWeight m s (B.erase a) * c (insert a (B.erase a)) =
      ((B.card : ℝ) * (1 - Real.exp (-s)) ^ (B.card - 1) * Real.exp (-s) ^ (m - B.card + 1)) *
        c B := by
    intro B
    rw [Finset.sum_congr rfl (g := fun _ =>
      (1 - Real.exp (-s)) ^ (B.card - 1) * Real.exp (-s) ^ (m - B.card + 1) * c B)]
    · rw [Finset.sum_const, nsmul_eq_mul]
      ring
    · intro a ha
      rw [Finset.insert_erase ha, clockWeight, Finset.card_erase_of_mem ha]
      have hk : B.card ≤ m := by simpa using Finset.card_le_univ B
      have hk1 : 1 ≤ B.card := Finset.card_pos.2 ⟨a, ha⟩
      have : m - (B.card - 1) = m - B.card + 1 := by omega
      rw [this]
  simp_rw [hA]
  rw [Finset.sum_sub_distrib, mixture_reindex (fun A a => clockWeight m s A * c (insert a A))]
  simp only [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  unfold clockWeight
  ring

/-- The mixture is differentiable at every real time, with derivative the mixture of the
generator `𝓛G` (one fresh shift averaged). -/
theorem hasDerivAt_clockMix (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Gb : ℝ} (hGm : ∀ A, Measurable (G A))
    (hGb : ∀ A y, |G A y| ≤ Gb) (s : ℝ) :
    HasDerivAt (clockMix ν G)
      (clockMix ν (fun A y => clockGen ν (fun A y _ => G A y) A y 0) s) s := by
  set c : Finset (Fin m) → ℝ := fun A => ∫ y, G A y ∂(stateLaw ν A) with hc
  have hR : clockMix ν (fun A y => clockGen ν (fun A y _ => G A y) A y 0) s =
      ∑ A, clockWeight m s A * ∑ a ∈ Aᶜ, (c (insert a A) - c A) := by
    unfold clockMix
    exact Finset.sum_congr rfl fun A _ => by rw [mixture_gen_integral ν hGm hGb A]
  rw [hR, mixture_weight_sum c s]
  exact HasDerivAt.fun_sum fun B _ => (mixture_hasDerivAt_weight m B s).mul_const (c B)

/-- The summed weights of the sets with at most `|S| p / 2` open copies of `S`, as a function of the
open probability `p`. -/
private theorem mixture_count_aux (S : Finset (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => ((S \ A).card : ℝ) ≤ S.card * p / 2),
        (1 - p) ^ A.card * p ^ (m - A.card) ≤ Real.exp (-(S.card * p / 8)) := by
  have hnn : ∀ A : Finset (Fin m), 0 ≤ (1 - p) ^ A.card * p ^ (m - A.card) := fun A =>
    mul_nonneg (pow_nonneg (sub_nonneg.2 hp1) _) (pow_nonneg hp0 _)
  set T : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun A => ((S \ A).card : ℝ) ≤ S.card * p / 2 with hT
  set E := Real.exp (Real.log 2 * (S.card * p / 2)) with hE
  have hhalf : ∀ k : ℕ, Real.exp (Real.log 2 * (S.card * p / 2)) * (1 / 2) ^ k =
      Real.exp (Real.log 2 * (S.card * p / 2 - k)) := by
    intro k
    have h : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
    rw [h, ← Real.exp_add]
    congr 1
    ring
  have hterm : ∀ A ∈ T, (1 - p) ^ A.card * p ^ (m - A.card) ≤
      E * ((1 / 2) ^ (S \ A).card * ((1 - p) ^ A.card * p ^ (m - A.card))) := by
    intro A hA
    have hle : ((S \ A).card : ℝ) ≤ S.card * p / 2 := (Finset.mem_filter.1 hA).2
    have h1 : 1 ≤ E * (1 / 2) ^ (S \ A).card := by
      rw [hE, hhalf]
      exact Real.one_le_exp (mul_nonneg (Real.log_nonneg one_le_two) (sub_nonneg.2 hle))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hnn A) h1
  have hsum : ∑ A : Finset (Fin m), (1 / 2 : ℝ) ^ (S \ A).card *
      ((1 - p) ^ A.card * p ^ (m - A.card)) = (1 - p / 2) ^ S.card := by
    have hprod : ∀ A : Finset (Fin m), (1 / 2 : ℝ) ^ (S \ A).card *
        ((1 - p) ^ A.card * p ^ (m - A.card)) =
        (∏ _a ∈ A, (1 - p)) * ∏ a ∈ Finset.univ \ A, p * (if a ∈ S then 1 / 2 else 1) := by
      intro A
      have hfil : (Finset.univ \ A).filter (fun a => a ∈ S) = S \ A := by
        ext a
        simp [and_comm]
      rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite,
        Finset.prod_const, Finset.prod_const_one, mul_one, hfil,
        Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
      ring
    have hfac : ∀ a : Fin m, 1 - p + p * (if a ∈ S then 1 / 2 else 1) =
        if a ∈ S then 1 - p / 2 else 1 := by
      intro a
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun A _ => hprod A, ← Finset.powerset_univ, ← Finset.prod_add,
      Finset.prod_congr rfl fun a _ => hfac a, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const]
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  calc ∑ A ∈ T, (1 - p) ^ A.card * p ^ (m - A.card)
      ≤ ∑ A ∈ T, E * ((1 / 2) ^ (S \ A).card * ((1 - p) ^ A.card * p ^ (m - A.card))) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ A, E * ((1 / 2) ^ (S \ A).card * ((1 - p) ^ A.card * p ^ (m - A.card))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun A _ _ =>
          mul_nonneg hE0 (mul_nonneg (pow_nonneg (by norm_num) _) (hnn A))
    _ = E * (1 - p / 2) ^ S.card := by rw [← Finset.mul_sum, hsum]
    _ ≤ E * Real.exp (-(p / 2)) ^ S.card :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _) hE0
    _ ≤ Real.exp (-(S.card * p / 8)) := by
        rw [hE, ← Real.exp_natCast_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hlog : Real.log 2 ≤ 3 / 4 := by
          rw [Real.log_le_iff_le_exp two_pos]
          exact le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg (by norm_num))
        have hμ : (0 : ℝ) ≤ S.card * p := mul_nonneg (Nat.cast_nonneg _) hp0
        have hmul := mul_le_mul_of_nonneg_right hlog hμ
        linarith

/-- The count event at real times `s ≤ T`: fewer than `|S| e^{−T}/2` open copies of `S` has
weight at most `exp(−|S| e^{−T}/8)` (Section 37.2.2). -/
theorem mix_count_tail (S : Finset (Fin m)) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) =>
        ((S \ A).card : ℝ) ≤ S.card * Real.exp (-T) / 2), clockWeight m s A ≤
      Real.exp (-(S.card * Real.exp (-T) / 8)) := by
  have hp0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hp1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hs)
  have hTp : Real.exp (-T) ≤ Real.exp (-s) := Real.exp_le_exp.2 (neg_le_neg hsT)
  have hnn : ∀ A : Finset (Fin m), 0 ≤ clockWeight m s A := fun A =>
    mul_nonneg (pow_nonneg (sub_nonneg.2 hp1) _) (pow_nonneg hp0 _)
  have hsub : Finset.univ.filter (fun A : Finset (Fin m) =>
        ((S \ A).card : ℝ) ≤ S.card * Real.exp (-T) / 2) ⊆
      Finset.univ.filter (fun A : Finset (Fin m) =>
        ((S \ A).card : ℝ) ≤ S.card * Real.exp (-s) / 2) := by
    intro A hA
    rw [Finset.mem_filter] at hA ⊢
    refine ⟨hA.1, hA.2.trans ?_⟩
    have := mul_le_mul_of_nonneg_left hTp (Nat.cast_nonneg (α := ℝ) S.card)
    linarith
  calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) =>
        ((S \ A).card : ℝ) ≤ S.card * Real.exp (-T) / 2), clockWeight m s A
      ≤ ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) =>
        ((S \ A).card : ℝ) ≤ S.card * Real.exp (-s) / 2), clockWeight m s A :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun A _ _ => hnn A
    _ ≤ Real.exp (-(S.card * Real.exp (-s) / 8)) := mixture_count_aux S hp0 hp1
    _ ≤ Real.exp (-(S.card * Real.exp (-T) / 8)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hTp (Nat.cast_nonneg (α := ℝ) S.card)
        linarith

end Mixture

end Anderson2D.Transmission
