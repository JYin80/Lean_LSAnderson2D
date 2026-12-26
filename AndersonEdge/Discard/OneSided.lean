module

public import AndersonEdge.Leg.Record
public import Anderson2D.Resp.DiscardStep
public import Anderson2D.Grid.CondMax
public import Anderson2D.Unif.DynStepTools

/-!
# One-sided maximal inequalities on a grid

The maximal inequalities of §37 [sec:discard] for a general functional of the state whose drift is
bounded from above only, with a stop, conditionally on an event of the past: on one interval, on
unit pieces with a damped drift, and on the whole interval with a bounded drift.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

section Martingales

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The linear Gaussian part of the steps from the node `k₀`, conditionally on an event of the past
at `k₀`, with a predictable coefficient of bracket at most `σ²`. -/
private theorem oneSided_linear (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ x σ r : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hr : 0 ≤ r) (k₀ K : ℕ)
    (a : ℕ → GridSpace ι n Ωs → ι → ℝ)
    (ha : ∀ i y, Measurable[gridPast (k₀ + i)] fun ω => a i ω y)
    (hbr : ∀ ω, ∑ i ∈ Finset.range K, g.stepVarN γ (k₀ + i) * ∑ y, a i ω y ^ 2 ≤ σ ^ 2)
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k₀] A) :
    (gridMeasure P).real (A ∩ {ω | ∃ m ≤ K, r ≤ |∑ i ∈ Finset.range m,
        boxInd x (drawAt ω (k₀ + i)) * Real.sqrt (g.stepVarN γ (k₀ + i)) *
          ∑ y, a i ω y * drawAt ω (k₀ + i) y|}) ≤
      2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (gridMeasure P).real A := by
  classical
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  obtain ⟨b, hb⟩ : ∃ b : ℕ → GridSpace ι n Ωs → ι → ℝ,
      b = fun j ω => if k₀ ≤ j then a (j - k₀) ω else 0 := ⟨_, rfl⟩
  have hb1 : ∀ i ω, b (k₀ + i) ω = a i ω := fun i ω => by
    simp only [hb, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hbm : ∀ j y, Measurable[gridPast j] fun ω => b j ω y := by
    intro j y
    by_cases h : k₀ ≤ j
    · have h1 := ha (j - k₀) y
      rw [Nat.add_sub_cancel' h] at h1
      simpa only [hb, ite_eq_left h] using h1
    · simp only [hb, ite_eq_right h, Pi.zero_apply]
      exact measurable_const
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, u = fun i => if i = 0 then k₀ else k₀ + K := ⟨_, rfl⟩
  have hu0 : u 0 = k₀ := by simp [hu]
  have hu1 : u 1 = k₀ + K := by simp [hu]
  have hum : Monotone u := by
    intro i j h
    simp only [hu]
    split_ifs <;> omega
  have key := grid_condUnitMax ι n Ωs P g γ x σ r 1 u b A hγ hσ hr hum hbm
    (fun i hi ω => by
      obtain rfl : i = 0 := by omega
      rw [hu0, zero_add, hu1, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      simp only [hb1]
      exact hbr ω)
    (hu0 ▸ hA)
  rw [Nat.cast_one, mul_one] at key
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) key
  rintro ω ⟨hωA, m, hm, h⟩
  refine ⟨hωA, 0, Nat.one_pos, k₀ + m, ?_, ?_, ?_⟩
  · rw [hu0]; exact Nat.le_add_right _ _
  · rw [zero_add, hu1]; exact Nat.add_le_add_left hm _
  · rw [hu0, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp only [hb1]
    exact h

/-- The centred bounded part of the steps from the node `k₀`, conditionally on an event of the past
at `k₀`. -/
private theorem oneSided_centred (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ K : ℕ) (d : ℕ → GridSpace ι n Ωs → ℝ)
    (hd : ∀ i, Measurable[gridPast (k₀ + i + 1)] (d i))
    (hmean : ∀ i, (gridMeasure P)[d i | gridPast (k₀ + i)] =ᵐ[gridMeasure P] 0)
    (c : ℕ → ℝ) (hc : ∀ i < K, ∀ ω, |d i ω| ≤ c i)
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k₀] A) {r : ℝ} (hr : 0 < r) :
    (gridMeasure P).real (A ∩ {ω | ∃ m ≤ K, r ≤ |∑ i ∈ Finset.range m, d i ω|}) ≤
      2 * Real.exp (-r ^ 2 / (2 * ∑ i ∈ Finset.range K, c i ^ 2)) *
        (gridMeasure P).real A := by
  classical
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  obtain ⟨e, he⟩ : ∃ e : ℕ → GridSpace ι n Ωs → ℝ,
      e = fun i ω => if i < K then d i ω else 0 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℝ, c' = fun i => if i < K then c i else 0 := ⟨_, rfl⟩
  have hY : ∀ j, Measurable[gridPast (k₀ + j)] fun ω => ∑ i ∈ Finset.range j, e i ω := by
    intro j
    refine Finset.measurable_sum _ fun i hi => ?_
    have hij : i < j := Finset.mem_range.1 hi
    by_cases h : i < K
    · have h1 := (hd i).mono (gridPast_mono (show k₀ + i + 1 ≤ k₀ + j by omega)) le_rfl
      simpa only [he, ite_eq_left h] using h1
    · simp only [he, ite_eq_right h]
      exact measurable_const
  have hstep : ∀ j ω, (∑ i ∈ Finset.range (j + 1), e i ω) - (∑ i ∈ Finset.range j, e i ω) =
      e j ω := fun j ω => by rw [Finset.sum_range_succ, add_sub_cancel_left]
  have key := grid_condAzuma ι n Ωs P k₀ K (fun j ω => ∑ i ∈ Finset.range j, e i ω) c' A hY
    (fun ω => Finset.sum_range_zero _)
    (fun j ω => by
      rw [hstep]
      by_cases h : j < K
      · simp only [he, hc', ite_eq_left h]; exact hc j h ω
      · simp only [he, hc', ite_eq_right h, abs_zero, le_refl])
    (fun j => by
      rw [show (fun ω => (∑ i ∈ Finset.range (j + 1), e i ω) - (∑ i ∈ Finset.range j, e i ω)) = e j
        from funext (hstep j)]
      by_cases h : j < K
      · rw [show e j = d j from funext fun ω => by simp only [he, ite_eq_left h]]
        exact hmean j
      · rw [show e j = 0 from funext fun ω => by simp only [he, ite_eq_right h, Pi.zero_apply],
          condExp_zero])
    hA r hr
  have hsum : ∑ i ∈ Finset.range K, c' i ^ 2 = ∑ i ∈ Finset.range K, c i ^ 2 :=
    Finset.sum_congr rfl fun i hi => by simp only [hc', ite_eq_left (Finset.mem_range.1 hi)]
  rw [hsum] at key
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) key
  rintro ω ⟨hωA, m, hm, h⟩
  refine ⟨hωA, m, hm, le_of_le_of_eq h (congrArg _ ?_)⟩
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiK : i < K := (Finset.mem_range.1 hi).trans_le hm
  simp only [he, ite_eq_left hiK]

end Martingales

section LegFacts

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The node times of a leg increase. -/
private theorem oneSided_mono (L : Leg l n Ωs) {i j : ℕ} (h : i ≤ j) : L.t i ≤ L.t j :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left h _)))

/-- The hypotheses on the sizes of a leg persist at a smaller `N₀`. -/
private theorem oneSided_adm {c : LegLow} {ε N0 N0' AF Dt : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF Dt) (hN : N0' ≤ N0) : L.Adm c ε N0' AF Dt := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.grid
  exact { h with grid := ⟨g1, g2, g3, hN.trans g4, g5⟩ }

/-- One step of the grid before the end of a leg: the length, the variance and its distance from
`β_s Δ`. -/
private theorem oneSided_step {c : LegLow} {ε N0 AF Dt : ℝ} {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt) {k : ℕ} (hk : k < L.nT) :
    0 < L.t (k + 1) - L.t k ∧ L.t (k + 1) - L.t k ≤ L.Ng ^ (-(2 * AF + 36)) ∧
      0 ≤ L.g.stepVarN L.γ (L.k₀ + k) ∧
      L.g.stepVarN L.γ (L.k₀ + k) ≤ L.t (k + 1) - L.t k ∧
      L.g.stepVarN L.γ (L.k₀ + k) ≤ remVar L.γ (L.t k) * (L.t (k + 1) - L.t k) ∧
      |L.g.stepVarN L.γ (L.k₀ + k) - remVar L.γ (L.t k) * (L.t (k + 1) - L.t k)| ≤
        L.γ * (L.t (k + 1) - L.t k) ^ 2 := by
  obtain ⟨hγ, hγ1, -, -, -, hmesh, -⟩ := hL.grid
  have hn := hL.nodes
  have h1 : L.k₀ + k < n := by omega
  have e0 : L.t k = L.g.time (Fin.castSucc ⟨L.k₀ + k, h1⟩) := by
    unfold Run.t gridTime
    exact congrArg L.g.time (Fin.ext (min_eq_left h1.le))
  have e1 : L.t (k + 1) = L.g.time (Fin.succ ⟨L.k₀ + k, h1⟩) := by
    unfold Run.t gridTime
    exact congrArg L.g.time (Fin.ext (min_eq_left (show L.k₀ + (k + 1) ≤ n by omega)))
  have e2 : L.g.stepVarN L.γ (L.k₀ + k) = remVar L.γ (L.t k) - remVar L.γ (L.t (k + 1)) := by
    rw [e0, e1]
    unfold GridNodes.stepVarN GridNodes.stepVar
    rw [dite_eq_left h1]
  have hpos : 0 < L.t (k + 1) - L.t k := by
    rw [e0, e1]
    exact sub_pos.2 (L.g.strictMono Fin.castSucc_lt_succ)
  have hs : 0 ≤ L.t k := by
    rw [e0, ← L.g.time_zero]
    exact L.g.strictMono.monotone (Fin.zero_le _)
  have hmeshk : L.t (k + 1) - L.t k ≤ L.Ng ^ (-(2 * AF + 36)) := by
    refine le_trans ?_ hmesh
    rw [e0, e1]
    exact le_ciSup (f := fun i : Fin n => L.g.time i.succ - L.g.time i.castSucc)
      (Set.finite_range _).bddAbove ⟨L.k₀ + k, h1⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = L.t k := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = L.t (k + 1) - L.t k := ⟨_, rfl⟩
  have e3 : L.t (k + 1) = s + D := by rw [hsdef, hDdef]; ring
  have hβ : 0 ≤ remVar L.γ s := mul_nonneg hγ.le (Real.exp_pos _).le
  have hβγ : remVar L.γ s ≤ L.γ :=
    mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (by rw [hsdef]; linarith))
  have hD0 : 0 < D := hDdef ▸ hpos
  have e4 : L.g.stepVarN L.γ (L.k₀ + k) = remVar L.γ s * (1 - Real.exp (-D)) := by
    rw [e2, e3, ← hsdef]
    unfold remVar
    rw [neg_add, Real.exp_add]
    ring
  have hlo : 1 - Real.exp (-D) ≤ D := by
    have := Real.add_one_le_exp (-D)
    linarith
  have hlo0 : 0 ≤ 1 - Real.exp (-D) := by
    have := Real.exp_le_one_iff.2 (show -D ≤ 0 by linarith)
    linarith
  have hup : D - (1 - Real.exp (-D)) ≤ D ^ 2 := by
    have h2 := Real.add_one_le_exp D
    have h3 : Real.exp (-D) ≤ 1 - D + D ^ 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have h4 : 0 ≤ 1 - D + D ^ 2 := by nlinarith [sq_nonneg (D - 1 / 2)]
      have h5 := mul_le_mul_of_nonneg_left h2 h4
      nlinarith [pow_pos hD0 3]
    linarith
  have hvβ : remVar L.γ s * (1 - Real.exp (-D)) ≤ remVar L.γ s * D :=
    mul_le_mul_of_nonneg_left hlo hβ
  rw [← hDdef, ← hsdef, e4]
  refine ⟨hD0, hDdef ▸ hmeshk, mul_nonneg hβ hlo0, ?_, hvβ, ?_⟩
  · exact hvβ.trans (mul_le_of_le_one_left hD0.le (hβγ.trans hγ1))
  · rw [abs_sub_comm, abs_of_nonneg (by linarith), ← mul_sub]
    exact mul_le_mul hβγ hup (by linarith) hγ.le

/-- The frozen potential at the relative index `j` is a function of the past at `k₀ + j`. -/
private theorem oneSided_adapted {c : LegLow} {ε N0 AF Dt : ℝ} {L : Leg l n Ωs}
    (hL : L.Adm c ε N0 AF Dt) (j : ℕ) :
    Measurable[gridPast (L.k₀ + j)] fun ω => (L.st ω j).2 :=
  (Anderson2D.Unif.run_adapted L.gp c.aH Dt l n Ωs L.toRun L.Ng N0 AF (fun _ => 0) j
    ⟨rfl, hL.base, hL.meas_z, hL.norm, hL.grid, hL.energy, hL.time⟩ measurable_const).1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A node which is alive at `j` has taken every step before `j`. -/
private theorem oneSided_alive (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) {k j : ℕ}
    (hkj : k < j) (hj : (L.st ω j).1 = true) :
    (L.st ω k).1 = true ∧ (∀ y, |drawAt ω (L.k₀ + k) y| ≤ L.x) ∧
      (L.st ω (k + 1)).2 =
        (L.st ω k).2 + Real.sqrt (L.g.stepVarN L.γ (L.k₀ + k)) • drawAt ω (L.k₀ + k) := by
  classical
  have key : ∀ m, (L.st ω (m + 1)).1 = true → (L.st ω m).1 = true ∧
      (∀ y, |drawAt ω (L.k₀ + m) y| ≤ L.x) ∧ (L.st ω (m + 1)).2 =
        (L.st ω m).2 + Real.sqrt (L.g.stepVarN L.γ (L.k₀ + m)) • drawAt ω (L.k₀ + m) := by
    intro m h
    simp only [Run.st, frozenSeq] at h ⊢
    split_ifs at h ⊢ with hc
    exact ⟨hc.1, hc.2.2, rfl⟩
  have h1 : (L.st ω (k + 1)).1 = true := by
    have h2 : ∀ m, k + 1 ≤ m → (L.st ω m).1 = true → (L.st ω (k + 1)).1 = true := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact id
      | succ m _ ih => exact fun h => ih (key m h).1
    exact h2 j hkj hj
  exact key k h1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A node before an alive node is alive. -/
private theorem oneSided_alive_le (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) {k j : ℕ}
    (hkj : k ≤ j) (hj : (L.st ω j).1 = true) : (L.st ω k).1 = true := by
  rcases hkj.lt_or_eq with h | h
  · exact (oneSided_alive L ω h hj).1
  · rw [h]; exact hj

end LegFacts

/-- The hypotheses on one functional `Φ_θ` of the state along a leg, from the index `js` to a
stopping index `σ`, with a parameter `θ` and an event `A` known at `js`: measurability, the
derivative caps and the bracket at the nodes before `σ`. -/
structure CapRun (cr a₀ a₂ Cr B : ℝ) {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (js : ℕ) (σ : GridSpace (Site l) n Ωs → ℕ)
    (A : Set (GridSpace (Site l) n Ωs)) {Θ : Type} [MeasurableSpace Θ]
    (θ : GridSpace (Site l) n Ωs → Θ) (Φ : Θ → RespData l → ℝ) : Prop where
  /-- `σ` is a stopping index. -/
  stop : L.IsStop σ
  /-- `σ` is at most the length of the leg. -/
  le_nT : ∀ ω, σ ω ≤ L.nT
  /-- The event is known at the start. -/
  event : MeasurableSet[gridPast (L.k₀ + js)] A
  /-- The parameter is known at the start. -/
  param : Measurable[gridPast (L.k₀ + js)] θ
  /-- The functional is measurable in the parameter, the real symmetric matrix at the start and the
  state. -/
  meas : Measurable fun q :
      (Θ × {H : Matrix (Site l) (Site l) ℂ // RealSym H}) × ((Site l → ℝ) × ℝ) =>
    Φ q.1.1 (stateData' q.1.2.val L.E L.γ q.2)
  /-- The derivative caps before `σ`. -/
  cap : ∀ ω ∈ A, ∀ j, js ≤ j → j < σ ω →
    JointCap (fun p => Φ (θ ω) (stateData' (L.H0 ω) L.E L.γ p)) (L.st ω j).2 (L.t j)
      (cr * ((l : ℝ) ^ 2) ^ (-a₀)) (Cr * ((l : ℝ) ^ 2) ^ a₂)
  /-- The bracket before `σ`. -/
  bracket : ∀ ω ∈ A, ∀ j, js ≤ j → j < σ ω →
    bracketAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω j).2 (L.t j) ≤ B

set_option maxHeartbeats 400000 in
-- the decomposition of one step, the two martingale bounds and the union are one proof
/-- One functional on the nodes from `js` to `j₂`: except with probability
`2e^{−ρ²/(64Bv)} + 2e^{−N_g}` relative to the event `A` of the past, every increment between two
nodes up to the stop is at most the integrated generator plus `ρ`. The drift is not bounded from
below. The parameters of the grid depend on the exponents of the caps only. -/
theorem cap_max (cr a₀ a₂ Cr : ℝ) (hcr : 0 < cr) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (c : LegLow) (ε Dt : ℝ)
      (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (js j₂ : ℕ)
      (σ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)) (Θ : Type)
      [MeasurableSpace Θ] (θ : GridSpace (Site l) n Ωs → Θ) (Φ : Θ → RespData l → ℝ) (B v ρ : ℝ),
      L.Adm c ε N0 AF Dt → CapRun cr a₀ a₂ Cr B L js σ A θ Φ → js ≤ j₂ → j₂ ≤ L.nT →
      0 < B → 0 < v → L.t j₂ - L.t js ≤ v → L.Ng⁻¹ ≤ ρ →
      gridMeasure P (A ∩ {ω | ∃ i j, js ≤ i ∧ i ≤ j ∧ j ≤ j₂ ∧ j ≤ σ ω ∧ (L.st ω j).1 = true ∧
          (∑ k ∈ Finset.Ico i j, (L.t (k + 1) - L.t k) *
              genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω k).2 (L.t k)) + ρ <
            Φ (θ ω) (L.dat ω j) - Φ (θ ω) (L.dat ω i)}) ≤
        ENNReal.ofReal (2 * Real.exp (-(ρ ^ 2 / (64 * B * v))) + 2 * Real.exp (-L.Ng)) *
          gridMeasure P A := by
  refine ⟨max a₀ 0 + max a₂ 0 + 2, fun AF hAF => ⟨max 4 (max (1 / cr) Cr), ?_⟩⟩
  intro c ε Dt l _ n Ωs _ P _ L js j₂ σ A Θ _ θ Φ B v ρ hL hR hjj hj2 hB hv0 hv hρ
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨hγ, hγ1, -, hN0, hVN, -, hx, htr, hxN⟩ := hL.grid
  have hA0 : 0 ≤ max a₀ 0 := le_max_right _ _
  have hA2 : 0 ≤ max a₂ 0 := le_max_right _ _
  have hAF0 : 0 ≤ AF := by linarith
  have hNg4 : 4 ≤ L.Ng := (le_max_left _ _).trans hN0
  have hcN : 1 / cr ≤ L.Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN0
  have hCN : Cr ≤ L.Ng := ((le_max_right _ _).trans (le_max_right _ _)).trans hN0
  have hNg0 : 0 < L.Ng := by linarith
  have hNg1 : 1 ≤ L.Ng := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 hNg0) hρ
  -- the size `K` of the caps and their radius `R`
  obtain ⟨K, hKdef⟩ : ∃ K, K = max (Cr * ((l : ℝ) ^ 2) ^ a₂) 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hKdef ▸ le_max_right _ _
  have hK0 : 0 ≤ K := by linarith
  have hKN : K ≤ L.Ng ^ (AF - 1) := by
    have h1 : ((l : ℝ) ^ 2) ^ a₂ ≤ L.Ng ^ max a₂ 0 :=
      (Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)).trans
        (Real.rpow_le_rpow hV0.le hVN hA2)
    have h2 : Cr * ((l : ℝ) ^ 2) ^ a₂ ≤ L.Ng ^ (1 + max a₂ 0) := by
      rw [Real.rpow_add hNg0, Real.rpow_one]
      exact mul_le_mul hCN h1 (Real.rpow_nonneg hV0.le _) hNg0.le
    rw [hKdef]
    exact max_le (h2.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)))
      (Real.one_le_rpow hNg1 (by linarith))
  have hKN' : K ≤ L.Ng ^ AF :=
    hKN.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
  obtain ⟨R, hRdef⟩ : ∃ R, R = cr * ((l : ℝ) ^ 2) ^ (-a₀) := ⟨_, rfl⟩
  have hrad : L.Ng ^ (-(max a₀ 0 + 1)) ≤ R := by
    have h1 : L.Ng ^ (-(max a₀ 0 + 1)) = L.Ng ^ (-max a₀ 0) * L.Ng⁻¹ := by
      rw [neg_add, Real.rpow_add hNg0, Real.rpow_neg_one]
    have h2 : L.Ng ^ (-max a₀ 0) ≤ ((l : ℝ) ^ 2) ^ (-max a₀ 0) :=
      Real.rpow_le_rpow_of_nonpos hV0 hVN (by linarith)
    have h3 : ((l : ℝ) ^ 2) ^ (-max a₀ 0) ≤ ((l : ℝ) ^ 2) ^ (-a₀) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _))
    have h4 : L.Ng⁻¹ ≤ cr := by
      rw [div_le_iff₀ hcr] at hcN
      rw [inv_le_iff_one_le_mul₀ hNg0]
      linarith
    rw [h1, hRdef, mul_comm cr]
    exact mul_le_mul (h2.trans h3) h4 (by positivity) (by positivity)
  -- one step is inside the radius
  have hΔR : ∀ k < L.nT, L.t (k + 1) - L.t k ≤ R := fun k hk =>
    ((oneSided_step hL hk).2.1.trans
      (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))).trans hrad
  have hvR : ∀ k < L.nT, Real.sqrt (L.g.stepVarN L.γ (L.k₀ + k)) * L.x ≤ R := by
    intro k hk
    obtain ⟨-, h2, -, h4, -⟩ := oneSided_step hL hk
    have h5 : Real.sqrt (L.g.stepVarN L.γ (L.k₀ + k)) ≤ L.Ng ^ (-(AF + 18)) := by
      refine (Real.sqrt_le_sqrt (h4.trans h2)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNg0.le]
      exact congrArg (fun e : ℝ => L.Ng ^ e) (by ring)
    have h6 : L.x ≤ L.Ng ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hxN
    calc _ ≤ L.Ng ^ (-(AF + 18)) * L.Ng ^ (1 / 2 : ℝ) :=
          mul_le_mul h5 h6 hx0 (by positivity)
      _ = L.Ng ^ (-(AF + 18) + 1 / 2) := (Real.rpow_add hNg0 _ _).symm
      _ ≤ L.Ng ^ (-(max a₀ 0 + 1)) := Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
      _ ≤ R := hrad
  -- the decomposition of one step
  obtain ⟨K0, hK0def⟩ : ∃ K0, K0 = j₂ - js := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → Set (GridSpace (Site l) n Ωs),
      G = fun i => A ∩ {ω | js + i < σ ω} := ⟨_, rfl⟩
  have hGm : ∀ i, MeasurableSet[gridPast (L.k₀ + js + i)] (G i) := by
    intro i
    rw [hGdef]
    refine MeasurableSet.inter (gridPast_mono (Nat.le_add_right _ _) _ hR.event) ?_
    have h1 : {ω | js + i < σ ω} = {ω | σ ω ≤ js + i}ᶜ := by
      ext ω; simp
    rw [h1, Nat.add_assoc]
    exact (hR.stop.1 (js + i)).compl
  have hnT : ∀ i ω, ω ∈ G i → js + i < L.nT := fun i ω h => by
    rw [hGdef] at h
    exact lt_of_lt_of_le h.2 (hR.le_nT ω)
  have hZm : ∀ i, Measurable[gridPast (L.k₀ + js + i)] fun ω => (L.st ω (js + i)).2 := by
    intro i
    rw [Nat.add_assoc]
    exact oneSided_adapted hL (js + i)
  have hθm : Measurable[gridPast (L.k₀ + js)] fun ω =>
      (θ ω, (⟨L.H0 ω, hL.base.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H})) :=
    hR.param.prodMk ((hL.base.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk)
  obtain ⟨a, dd, ham, hddm, hmean, hddb, haoff, haon, herr⟩ :=
    Anderson2D.Resp.discard_step (Θ := Θ × {H : Matrix (Site l) (Site l) ℂ // RealSym H})
      P L.g (γ := L.γ) (x := L.x) (ρ := R) (K := K) (L.k₀ + js)
      (fun ω => (θ ω, ⟨L.H0 ω, hL.base.2 ω⟩)) hθm
      (fun q p => Φ q.1 (stateData' q.2.val L.E L.γ p)) hR.meas
      (fun i ω => (L.st ω (js + i)).2) hZm (fun i => L.t (js + i)) G hGm hx hK0
      (fun j => by
        unfold GridNodes.stepVarN
        split_ifs with h
        · unfold GridNodes.stepVar remVar
          have h1 := L.g.strictMono.monotone (Fin.castSucc_lt_succ (i := (⟨j, h⟩ : Fin n))).le
          have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
          nlinarith
        · exact le_rfl)
      (fun i ω hω => by
        have h1 := hnT i ω hω
        have h2 := hL.nodes
        rw [hGdef] at hω
        refine ⟨by omega, ?_, (oneSided_step hL h1).1.le, hΔR _ h1, ?_⟩
        · intro Z' s' hZ' hs'
          obtain ⟨h3, h4⟩ := hR.cap ω hω.1 (js + i) (Nat.le_add_right _ _) hω.2 Z' s'
            (hRdef ▸ hZ') (hRdef ▸ hs')
          exact ⟨h3, fun m hm => (h4 m hm).trans (hKdef ▸ le_max_left _ _)⟩
        · rw [Nat.add_assoc]
          exact hvR _ h1)
      (fun i hi => by
        have h1 : js + i < L.nT ∨ L.nT ≤ js + i := lt_or_ge _ _
        rcases h1 with h1 | h1
        · rw [Nat.add_assoc]
          exact (oneSided_step hL h1).2.2.2.2.2
        · have h2 : L.g.stepVarN L.γ (L.k₀ + js + i) =
              remVar L.γ (L.t (js + i)) - remVar L.γ (L.t (js + i + 1)) := by
            have e0 : L.t (js + i) = L.g.time (Fin.castSucc ⟨L.k₀ + js + i, hi⟩) := by
              unfold Run.t gridTime
              exact congrArg L.g.time (Fin.ext
                (show min (L.k₀ + (js + i)) n = L.k₀ + js + i by omega))
            have e1 : L.t (js + i + 1) = L.g.time (Fin.succ ⟨L.k₀ + js + i, hi⟩) := by
              unfold Run.t gridTime
              exact congrArg L.g.time (Fin.ext
                (show min (L.k₀ + (js + i + 1)) n = L.k₀ + js + i + 1 by omega))
            rw [e0, e1]
            unfold GridNodes.stepVarN GridNodes.stepVar
            rw [dite_eq_left hi]
          have hD : 0 ≤ L.t (js + i + 1) - L.t (js + i) :=
            sub_nonneg.2 (oneSided_mono L (Nat.le_succ _))
          have hs : 0 ≤ L.t (js + i) := by
            rw [← L.g.time_zero]
            exact L.g.strictMono.monotone (Fin.zero_le _)
          obtain ⟨s, hsdef⟩ : ∃ s, s = L.t (js + i) := ⟨_, rfl⟩
          obtain ⟨D, hDdef⟩ : ∃ D, D = L.t (js + i + 1) - L.t (js + i) := ⟨_, rfl⟩
          have e3 : L.t (js + i + 1) = s + D := by rw [hsdef, hDdef]; ring
          have hD0 : 0 ≤ D := hDdef ▸ hD
          change |L.g.stepVarN L.γ (L.k₀ + js + i) -
              remVar L.γ (L.t (js + i)) * (L.t (js + i + 1) - L.t (js + i))| ≤
            L.γ * (L.t (js + i + 1) - L.t (js + i)) ^ 2
          rw [h2, ← hDdef, e3, ← hsdef]
          have hβ : 0 ≤ remVar L.γ s := mul_nonneg hγ.le (Real.exp_pos _).le
          have hβγ : remVar L.γ s ≤ L.γ :=
            mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (by rw [hsdef]; linarith))
          have e4 : remVar L.γ s - remVar L.γ (s + D) = remVar L.γ s * (1 - Real.exp (-D)) := by
            unfold remVar
            rw [neg_add, Real.exp_add]
            ring
          have hlo : 1 - Real.exp (-D) ≤ D := by
            have := Real.add_one_le_exp (-D)
            linarith
          have hup : D - (1 - Real.exp (-D)) ≤ D ^ 2 := by
            have h3 := Real.add_one_le_exp D
            have h4 : Real.exp (-D) ≤ 1 - D + D ^ 2 := by
              rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
              have h5 : 0 ≤ 1 - D + D ^ 2 := by nlinarith [sq_nonneg (D - 1 / 2)]
              have h6 := mul_le_mul_of_nonneg_left h3 h5
              nlinarith [pow_nonneg hD0 3]
            linarith
          rw [e4, ← mul_sub, abs_mul, abs_of_nonneg hβ, abs_sub_comm,
            abs_of_nonneg (by linarith : 0 ≤ D - (1 - Real.exp (-D)))]
          exact mul_le_mul hβγ hup (by linarith) hγ.le)
      (fun i => mul_nonneg hγ.le (Real.exp_pos _).le)
  -- the two martingales
  obtain ⟨lin, hlin⟩ : ∃ lin : ℕ → GridSpace (Site l) n Ωs → ℝ, lin = fun i ω =>
      boxInd L.x (drawAt ω (L.k₀ + js + i)) * Real.sqrt (L.g.stepVarN L.γ (L.k₀ + js + i)) *
        ∑ y, a i ω y * drawAt ω (L.k₀ + js + i) y := ⟨_, rfl⟩
  obtain ⟨bad1, hbad1⟩ : ∃ bad : Set (GridSpace (Site l) n Ωs),
      bad = {ω | ∃ m ≤ K0, ρ / 4 ≤ |∑ i ∈ Finset.range m, lin i ω|} := ⟨_, rfl⟩
  obtain ⟨bad2, hbad2⟩ : ∃ bad : Set (GridSpace (Site l) n Ωs),
      bad = {ω | ∃ m ≤ K0, ρ / 8 ≤ |∑ i ∈ Finset.range m, dd i ω|} := ⟨_, rfl⟩
  have hsumΔ : ∑ i ∈ Finset.range K0, (L.t (js + i + 1) - L.t (js + i)) =
      L.t j₂ - L.t js := by
    have h := Finset.sum_range_sub (fun i => L.t (js + i)) K0
    rw [show js + K0 = j₂ by omega, Nat.add_zero] at h
    exact h
  have hlen : L.t j₂ - L.t js ≤ L.Ng := by
    have h1 : L.t j₂ - L.t js ≤ L.el L.nT := by
      unfold Leg.el
      linarith [oneSided_mono L hj2, oneSided_mono L (Nat.zero_le js)]
    have h2 : pVol l ≤ (l : ℝ) ^ 2 := by
      unfold pVol
      linarith [Real.log_le_sub_one_of_pos hV0]
    exact h1.trans (hL.len.trans (hL.p_le.trans (h2.trans hVN)))
  have hA : MeasurableSet[gridPast (L.k₀ + js)] A := hR.event
  have hb1 : (gridMeasure P).real (A ∩ bad1) ≤
      2 * Real.exp (-(ρ ^ 2 / (64 * B * v))) * (gridMeasure P).real A := by
    have hBv : 0 < B * v := mul_pos hB hv0
    have h := oneSided_linear (x := L.x) (σ := Real.sqrt (B * v)) (r := ρ / 4) P L.g hγ
      (Real.sqrt_pos.2 hBv) (by linarith) (L.k₀ + js) K0 a ham (fun ω => by
        rw [Real.sq_sqrt hBv.le]
        have hterm : ∀ i ∈ Finset.range K0,
            L.g.stepVarN L.γ (L.k₀ + js + i) * ∑ y, a i ω y ^ 2 ≤
              B * (L.t (js + i + 1) - L.t (js + i)) := by
          intro i hi
          have hiK := Finset.mem_range.1 hi
          have hi' : js + i < L.nT := by omega
          obtain ⟨h1, -, h3, -, h5, -⟩ := oneSided_step hL hi'
          rw [Nat.add_assoc]
          by_cases hω : ω ∈ G i
          · have hω' := hω
            rw [hGdef] at hω'
            have h6 := hR.bracket ω hω'.1 (js + i) (Nat.le_add_right _ _) hω'.2
            have h7 : bracketAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω (js + i)).2 (L.t (js + i)) =
                remVar L.γ (L.t (js + i)) * ∑ y, a i ω y ^ 2 := by
              unfold bracketAt
              refine congrArg (remVar L.γ (L.t (js + i)) * ·)
                (Finset.sum_congr rfl fun y _ => ?_)
              rw [haon i ω hω y]
              unfold fOf
              congr
            rw [h7] at h6
            calc _ ≤ (remVar L.γ (L.t (js + i)) * (L.t (js + i + 1) - L.t (js + i))) *
                  ∑ y, a i ω y ^ 2 :=
                  mul_le_mul_of_nonneg_right h5 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              _ = (L.t (js + i + 1) - L.t (js + i)) *
                  (remVar L.γ (L.t (js + i)) * ∑ y, a i ω y ^ 2) := by ring
              _ ≤ (L.t (js + i + 1) - L.t (js + i)) * B :=
                  mul_le_mul_of_nonneg_left h6 h1.le
              _ = _ := mul_comm _ _
          · have h6 : ∑ y, a i ω y ^ 2 = 0 :=
              Finset.sum_eq_zero fun y _ => by rw [haoff i ω hω y]; ring
            rw [h6, mul_zero]
            exact mul_nonneg hB.le h1.le
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum, hsumΔ]
        exact mul_le_mul_of_nonneg_left hv hB.le) A hA
    have hset : A ∩ bad1 = A ∩ {ω | ∃ m ≤ K0, ρ / 4 ≤ |∑ i ∈ Finset.range m,
        boxInd L.x (drawAt ω (L.k₀ + js + i)) * Real.sqrt (L.g.stepVarN L.γ (L.k₀ + js + i)) *
          ∑ y, a i ω y * drawAt ω (L.k₀ + js + i) y|} := by rw [hbad1, hlin]
    rw [hset]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [Real.sq_sqrt hBv.le, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_pos hBv (pow_pos hρ0 2)]
  have hb2 : (gridMeasure P).real (A ∩ bad2) ≤
      2 * Real.exp (-L.Ng) * (gridMeasure P).real A := by
    rcases Nat.eq_zero_or_pos K0 with hzero | hpos
    · have h0 : A ∩ bad2 = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω h => ?_
        rw [hbad2] at h
        obtain ⟨-, m, hm, h⟩ := h
        obtain rfl : m = 0 := by omega
        rw [Finset.sum_range_zero, abs_zero] at h
        linarith
      rw [h0, measureReal_empty]
      exact mul_nonneg (by positivity) measureReal_nonneg
    obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ,
        e = fun i => 2 * K * L.x ^ 2 * (L.t (js + i + 1) - L.t (js + i)) := ⟨_, rfl⟩
    have h := oneSided_centred (r := ρ / 8) P (L.k₀ + js) K0 dd hddm hmean e (fun i hi ω => by
      have hi' : js + i < L.nT := by omega
      obtain ⟨-, -, -, h4, -⟩ := oneSided_step hL hi'
      refine (hddb i ω).trans ?_
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * K * L.x ^ 2 by positivity)
      rw [← Nat.add_assoc] at h5
      simp only [he]
      linarith) A hA (by linarith)
    have he0 : ∀ i ∈ Finset.range K0, 0 < e i := by
      intro i hi
      have hiK := Finset.mem_range.1 hi
      have hi' : js + i < L.nT := by omega
      have h1 := (oneSided_step hL hi').1
      rw [he]
      have : 0 < L.x := by linarith
      have : 0 < K := by linarith
      positivity
    have hS0 : 0 < ∑ i ∈ Finset.range K0, e i ^ 2 :=
      Finset.sum_pos (fun i hi => pow_pos (he0 i hi) 2)
        ⟨0, Finset.mem_range.2 hpos⟩
    obtain ⟨w, hw⟩ : ∃ w, w = L.Ng⁻¹ := ⟨_, rfl⟩
    have hw0 : 0 < w := hw ▸ inv_pos.2 hNg0
    have hw4 : w ≤ 1 / 4 := by
      rw [hw, one_div]
      exact inv_anti₀ (by norm_num) hNg4
    have hwN : w * L.Ng = 1 := by rw [hw]; exact inv_mul_cancel₀ hNg0.ne'
    have hS : ∑ i ∈ Finset.range K0, e i ^ 2 ≤ 4 * w ^ 35 := by
      have h1 : ∀ i ∈ Finset.range K0, e i ^ 2 ≤
          (4 * K ^ 2 * L.x ^ 4 * L.Ng ^ (-(2 * AF + 36))) *
            (L.t (js + i + 1) - L.t (js + i)) := by
        intro i hi
        have hiK := Finset.mem_range.1 hi
        have hi' : js + i < L.nT := by omega
        obtain ⟨h2, h3, -⟩ := oneSided_step hL hi'
        have h4 := mul_le_mul_of_nonneg_left h3 h2.le
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * K ^ 2 * L.x ^ 4 by positivity)
        simp only [he]
        nlinarith
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, hsumΔ]
      have h2 : L.x ^ 4 ≤ L.Ng ^ 2 := by
        rw [show L.x ^ 4 = (L.x ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) hxN 2
      have h3 : K ^ 2 ≤ (L.Ng ^ (AF - 1)) ^ 2 := pow_le_pow_left₀ hK0 hKN 2
      have h4 : (L.Ng ^ (AF - 1)) ^ 2 * L.Ng ^ (-(2 * AF + 36)) = w ^ 38 := by
        rw [← Real.rpow_natCast (L.Ng ^ (AF - 1)) 2, ← Real.rpow_mul hNg0.le,
          ← Real.rpow_add hNg0, hw, inv_pow, ← Real.rpow_natCast L.Ng 38,
          ← Real.rpow_neg hNg0.le]
        exact congrArg (fun e : ℝ => L.Ng ^ e) (by push_cast; ring)
      calc _ ≤ 4 * (L.Ng ^ (AF - 1)) ^ 2 * L.Ng ^ 2 * L.Ng ^ (-(2 * AF + 36)) * L.Ng := by
            refine mul_le_mul ?_ hlen (sub_nonneg.2 (oneSided_mono L hjj)) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h2 (by positivity)
              (by positivity)
        _ = 4 * ((L.Ng ^ (AF - 1)) ^ 2 * L.Ng ^ (-(2 * AF + 36))) * L.Ng ^ 3 := by ring
        _ = 4 * w ^ 35 * (w * L.Ng) ^ 3 := by rw [h4]; ring
        _ = 4 * w ^ 35 := by rw [hwN, one_pow, mul_one]
    rw [hbad2]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h1 : w ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hw0.le (hw ▸ hρ) 2
    have h2 : w ^ 32 ≤ (1 / 4) ^ 32 := pow_le_pow_left₀ hw0.le hw4 32
    have h3 := mul_le_mul_of_nonneg_right hS hNg0.le
    have h4 : w ^ 35 * L.Ng = w ^ 2 * w ^ 32 := by
      calc w ^ 35 * L.Ng = w ^ 34 * (w * L.Ng) := by ring
        _ = _ := by rw [hwN]; ring
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg w)
    nlinarith [sq_nonneg w]
  -- the event is inside the two bad events
  have hsub : A ∩ {ω | ∃ i j, js ≤ i ∧ i ≤ j ∧ j ≤ j₂ ∧ j ≤ σ ω ∧ (L.st ω j).1 = true ∧
          (∑ k ∈ Finset.Ico i j, (L.t (k + 1) - L.t k) *
              genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω k).2 (L.t k)) + ρ <
            Φ (θ ω) (L.dat ω j) - Φ (θ ω) (L.dat ω i)} ⊆ (A ∩ bad1) ∪ (A ∩ bad2) := by
    rintro ω ⟨hωA, i, j, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (h1.trans h2)
    have hpq : p ≤ q := by omega
    have hqK : q ≤ K0 := by omega
    by_contra hno
    rw [Set.mem_union, not_or] at hno
    have n1 : ∀ m ≤ K0, |∑ i ∈ Finset.range m, lin i ω| < ρ / 4 := fun m hm =>
      not_le.1 fun h => hno.1 ⟨hωA, by rw [hbad1]; exact ⟨m, hm, h⟩⟩
    have n2 : ∀ m ≤ K0, |∑ i ∈ Finset.range m, dd i ω| < ρ / 8 := fun m hm =>
      not_le.1 fun h => hno.2 ⟨hωA, by rw [hbad2]; exact ⟨m, hm, h⟩⟩
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun m => Φ (θ ω) (L.dat ω (js + m)) := ⟨_, rfl⟩
    obtain ⟨gen, hgen⟩ : ∃ gen : ℕ → ℝ, gen = fun m =>
        genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω (js + m)).2 (L.t (js + m)) := ⟨_, rfl⟩
    have hstep : ∀ m < q, |f (m + 1) - f m - (L.t (js + m + 1) - L.t (js + m)) * gen m -
        lin m ω - dd m ω| ≤ 6 * (L.t (js + m + 1) - L.t (js + m)) * L.Ng ^ (-5 : ℝ) := by
      intro m hm
      have hG' : ω ∈ G m := by
        rw [hGdef]
        exact ⟨hωA, show js + m < σ ω by omega⟩
      have hk : js + m < L.nT := hnT m ω hG'
      obtain ⟨hD, hDm, hv1, hv2, -⟩ := oneSided_step hL hk
      obtain ⟨-, hbox, hZs⟩ := oneSided_alive L ω (k := js + m) (j := js + q) (by omega) h5
      have hbox' : drawAt ω (L.k₀ + js + m) ∈ gaussFreezeSet L.x := fun y => by
        rw [Nat.add_assoc]; exact hbox y
      have hind : boxInd L.x (drawAt ω (L.k₀ + js + m)) = 1 := by
        unfold boxInd
        exact ite_eq_left hbox'
      have h := herr m ω hG'
      rw [ite_eq_left hbox'] at h
      have hZ1 : (L.st ω (js + m)).2 + Real.sqrt (L.g.stepVarN L.γ (L.k₀ + js + m)) •
          drawAt ω (L.k₀ + js + m) = (L.st ω (js + (m + 1))).2 := by
        rw [Nat.add_assoc]; exact hZs.symm
      rw [hZ1] at h
      have hf1 : Φ (θ ω) (stateData' (L.H0 ω) L.E L.γ
          ((L.st ω (js + (m + 1))).2, L.t (js + (m + 1)))) = f (m + 1) := by
        simp only [hf, Run.dat]
      have hf0 : Φ (θ ω) (stateData' (L.H0 ω) L.E L.γ
          ((L.st ω (js + m)).2, L.t (js + m))) = f m := by
        simp only [hf, Run.dat]
      have hg : deriv (fun t => Φ (θ ω) (stateData' (L.H0 ω) L.E L.γ ((L.st ω (js + m)).2, t)))
            (L.t (js + m)) + remVar L.γ (L.t (js + m)) / 2 *
          laplacianAt (fun Z' => Φ (θ ω) (stateData' (L.H0 ω) L.E L.γ (Z', L.t (js + m))))
            (L.st ω (js + m)).2 = gen m := by
        simp only [hgen]
        unfold genAt fOf
        rfl
      have hl : boxInd L.x (drawAt ω (L.k₀ + js + m)) *
          Real.sqrt (L.g.stepVarN L.γ (L.k₀ + js + m)) *
          (∑ y, a m ω y * drawAt ω (L.k₀ + js + m) y) = lin m ω := by
        rw [hlin]
      rw [hf1, hf0, hg, hl] at h
      refine h.trans ?_
      have hgT := Anderson2D.Resp.discard_gT (d := Fintype.card (Site l)) (n := n) (Ng := L.Ng)
        (x := L.x) (AF := AF) (D := Dt) (by have := hL.nodes; omega)
        Fintype.card_pos (by
          have : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
            have h7 : Fintype.card (Site l) = l * l := by rw [Fintype.card_prod, ZMod.card]
            rw [h7]; push_cast; ring
          rw [this]; exact hVN) hx hxN htr
      have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
        have h7 : Fintype.card (Site l) = l * l := by rw [Fintype.card_prod, ZMod.card]
        rw [h7]; push_cast; ring
      have hsm : L.t (js + (m + 1)) - L.t (js + m) = L.t (js + m + 1) - L.t (js + m) := by
        rw [Nat.add_assoc]
      rw [hsm]
      refine Anderson2D.Resp.discard_err (AF := AF) hNg1 hAF0 hD.le hDm (by rwa [Nat.add_assoc])
        (by rwa [Nat.add_assoc]) hγ1 (by rw [hcard]; exact hV1) (by rw [hcard]; exact hVN) hx0 hxN
        ?_ hgT hK0 hKN'
      unfold gaussTail
      positivity
    have hsum : |∑ m ∈ Finset.Ico p q, (f (m + 1) - f m - (L.t (js + m + 1) - L.t (js + m)) *
        gen m - lin m ω - dd m ω)| ≤ 6 * L.Ng ^ (-5 : ℝ) * (L.t j₂ - L.t js) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← hsumΔ, Finset.mul_sum]
      refine (Finset.sum_le_sum fun m hm => (hstep m (Finset.mem_Ico.1 hm).2).trans_eq
        (show 6 * (L.t (js + m + 1) - L.t (js + m)) * L.Ng ^ (-5 : ℝ) =
          6 * L.Ng ^ (-5 : ℝ) * (L.t (js + m + 1) - L.t (js + m)) by ring)).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => ?_
      · exact Finset.mem_range.2 ((Finset.mem_Ico.1 hm).2.trans_le hqK)
      · exact mul_nonneg (by positivity) (sub_nonneg.2 (oneSided_mono L (Nat.le_succ _)))
    have herrb : 6 * L.Ng ^ (-5 : ℝ) * (L.t j₂ - L.t js) ≤ ρ / 4 := by
      obtain ⟨w, hw⟩ : ∃ w, w = L.Ng⁻¹ := ⟨_, rfl⟩
      have hw0 : 0 < w := hw ▸ inv_pos.2 hNg0
      have hw4 : w ≤ 1 / 4 := by
        rw [hw, one_div]
        exact inv_anti₀ (by norm_num) hNg4
      have hwN : w * L.Ng = 1 := by rw [hw]; exact inv_mul_cancel₀ hNg0.ne'
      have h5 : L.Ng ^ (-5 : ℝ) = w ^ 5 := by
        rw [hw, inv_pow, ← Real.rpow_natCast L.Ng 5, ← Real.rpow_neg hNg0.le]
        exact congrArg (fun e : ℝ => L.Ng ^ e) (by norm_num)
      have h6 := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 6 * w ^ 5 by positivity)
      have h7 : w ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hw0.le hw4 3
      have h8 : 6 * w ^ 5 * L.Ng = 6 * w * w ^ 3 := by
        calc 6 * w ^ 5 * L.Ng = 6 * w ^ 4 * (w * L.Ng) := by ring
          _ = _ := by rw [hwN]; ring
      have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 6 * w by positivity)
      have h10 : w ≤ ρ := hw ▸ hρ
      rw [h5]
      linarith
    have hsplit : ∑ m ∈ Finset.Ico p q, (f (m + 1) - f m - (L.t (js + m + 1) - L.t (js + m)) *
        gen m - lin m ω - dd m ω) = (f q - f p) -
          (∑ m ∈ Finset.Ico p q, (L.t (js + m + 1) - L.t (js + m)) * gen m) -
          ((∑ i ∈ Finset.range q, lin i ω) - (∑ i ∈ Finset.range p, lin i ω)) -
          ((∑ i ∈ Finset.range q, dd i ω) - (∑ i ∈ Finset.range p, dd i ω)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_Ico_sub f hpq, Finset.sum_Ico_eq_sub (fun m => lin m ω) hpq,
        Finset.sum_Ico_eq_sub (fun m => dd m ω) hpq]
    have hre : ∑ k ∈ Finset.Ico (js + p) (js + q), (L.t (k + 1) - L.t k) *
          genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω k).2 (L.t k) =
        ∑ m ∈ Finset.Ico p q, (L.t (js + m + 1) - L.t (js + m)) * gen m := by
      rw [Nat.add_comm js p, Nat.add_comm js q, ← Finset.sum_Ico_add (fun k =>
        (L.t (k + 1) - L.t k) * genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω k).2 (L.t k)) p q js]
      simp only [hgen]
    have hfq : Φ (θ ω) (L.dat ω (js + q)) = f q := by rw [hf]
    have hfp : Φ (θ ω) (L.dat ω (js + p)) = f p := by rw [hf]
    rw [hre, hfq, hfp] at h6
    rw [hsplit] at hsum
    have s1 := (abs_le.1 (hsum.trans herrb)).2
    have a1 := abs_lt.1 (n1 q hqK)
    have a2 := abs_lt.1 (n1 p (hpq.trans hqK))
    have a3 := abs_lt.1 (n2 q hqK)
    have a4 := abs_lt.1 (n2 p (hpq.trans hqK))
    linarith [a1.2, a2.1, a3.2, a4.1]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have conv : ∀ (S : Set (GridSpace (Site l) n Ωs)) (c' : ℝ), 0 ≤ c' →
      (gridMeasure P).real S ≤ c' * (gridMeasure P).real A →
        gridMeasure P S ≤ ENNReal.ofReal c' * gridMeasure P A := by
    intro S c' hc' h
    rw [← ofReal_measureReal (μ := gridMeasure P) (s := S),
      ← ofReal_measureReal (μ := gridMeasure P) (s := A), ← ENNReal.ofReal_mul hc']
    exact ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  exact add_le_add (conv _ _ (by positivity) hb1) (conv _ _ (by positivity) hb2)

/-- The deterministic step of the damped tests: a rate `−ax + b` and one-sided oscillations at most
`ρ` between any two nodes give `x_j ≤ e^{−a(t_j − t_0)}x_0 + (1 − e^{−a(t_j − t_0)})b/a + ρ`, up to
the error of the product `∏(1 − aΔt)`, which is kept as the factor `w`. -/
theorem damped_seq (x g t : ℕ → ℝ) (ht : Monotone t) {a b ρ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (J : ℕ)
    (hstep : ∀ k < J, a * (t (k + 1) - t k) ≤ 1) (hdr : ∀ k < J, g k ≤ -a * x k + b)
    (hosc : ∀ i ≤ J, x J - x i ≤ (∑ k ∈ Finset.Ico i J, (t (k + 1) - t k) * g k) + ρ) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ Real.exp (-(a * (t J - t 0))) ∧
      x J ≤ w * x 0 + (1 - w) * (b / a) + ρ := by
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun k => x k - b / a := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ, lam = fun k => a * (t (k + 1) - t k) := ⟨_, rfl⟩
  have h0 : ∀ k, 0 ≤ lam k := fun k => by
    rw [hlam]; exact mul_nonneg ha.le (sub_nonneg.2 (ht (Nat.le_succ k)))
  have h1 : ∀ k < J, lam k ≤ 1 := fun k hk => by rw [hlam]; exact hstep k hk
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, R = fun i => z i - ∑ k ∈ Finset.Ico i J, lam k * z k :=
    ⟨_, rfl⟩
  have hRlow : ∀ i ≤ J, z J - ρ ≤ R i := by
    intro i hi
    have h2 : ∑ k ∈ Finset.Ico i J, (t (k + 1) - t k) * g k ≤
        -∑ k ∈ Finset.Ico i J, lam k * z k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := (Finset.mem_Ico.1 hk).2
      have h3 : g k ≤ -a * z k := by
        have h4 : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
        have h5 := hdr k hk'
        rw [hz]
        dsimp only
        linarith
      have h6 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 (ht (Nat.le_succ k)))
      rw [hlam]
      dsimp only
      linarith
    have h7 := hosc i hi
    have h8 : z J - z i = x J - x i := by rw [hz]; dsimp only; ring
    rw [hR]
    dsimp only
    linarith
  have ind : ∀ m ≤ J, z m - (∏ k ∈ Finset.range m, (1 - lam k)) * z 0 ≤ R m - (z J - ρ) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Finset.prod_range_zero, one_mul, sub_self]
      exact sub_nonneg.2 (hRlow 0 (Nat.zero_le _))
    | succ m ih =>
      intro hm
      have h2 := ih (by omega)
      have h3 : R (m + 1) - R m = z (m + 1) - (1 - lam m) * z m := by
        rw [hR]
        dsimp only
        rw [Finset.sum_eq_sum_Ico_succ_bot (show m < J by omega)]
        ring
      have h4 : 0 ≤ 1 - lam m := sub_nonneg.2 (h1 m (by omega))
      have h5 := mul_le_mul_of_nonneg_left h2 h4
      have h6 := mul_nonneg (h0 m) (sub_nonneg.2 (hRlow m (by omega)))
      rw [Finset.prod_range_succ]
      nlinarith
  obtain ⟨w, hw⟩ : ∃ w, w = ∏ k ∈ Finset.range J, (1 - lam k) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ Finset.prod_nonneg fun k hk =>
    sub_nonneg.2 (h1 k (Finset.mem_range.1 hk))
  refine ⟨w, hw0, ?_, ?_⟩
  · have h2 : w ≤ ∏ k ∈ Finset.range J, Real.exp (-lam k) := by
      rw [hw]
      refine Finset.prod_le_prod₀ (fun k hk => sub_nonneg.2 (h1 k (Finset.mem_range.1 hk)))
        fun k _ => ?_
      have := Real.add_one_le_exp (-lam k)
      linarith
    refine h2.trans_eq ?_
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
    refine congrArg (fun y => Real.exp (-y)) ?_
    rw [hlam]
    dsimp only
    rw [← Finset.mul_sum, Finset.sum_range_sub]
  · have h2 := ind J le_rfl
    have h3 : R J = z J := by
      rw [hR]
      dsimp only
      rw [Finset.Ico_self, Finset.sum_empty, sub_zero]
    rw [← hw, h3, hz] at h2
    dsimp only at h2
    nlinarith

/-- The damped test on unit pieces, the argument "martingale oscillation per piece and the geometric
sum of the damped errors" of §§37.2 and 37.3: with the drift at most `−aΦ + b`, `a ≥ 49/100`, before
the stop, `Φ_j ≤ e^{−a(t_j − t_{js})}Φ_{js} + b/a + 4ρ` at every node up to the stop, except with
probability `(2 + 2v)(2e^{−ρ²/(64B)} + 2e^{−N_g})` relative to `A`. -/
theorem damped_max (cr a₀ a₂ Cr : ℝ) (hcr : 0 < cr) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (c : LegLow) (ε Dt : ℝ)
      (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (js : ℕ)
      (σ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)) (Θ : Type)
      [MeasurableSpace Θ] (θ : GridSpace (Site l) n Ωs → Θ) (Φ : Θ → RespData l → ℝ)
      (B v ρ a b : ℝ), L.Adm c ε N0 AF Dt → CapRun cr a₀ a₂ Cr B L js σ A θ Φ → js ≤ L.nT →
      0 < B → L.t L.nT - L.t js ≤ v → L.Ng⁻¹ ≤ ρ → 49 / 100 ≤ a → a ≤ L.Ng → 0 ≤ b →
      (∀ ω ∈ A, 0 ≤ Φ (θ ω) (L.dat ω js)) →
      (∀ ω ∈ A, ∀ j, js ≤ j → j < σ ω →
        genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω j).2 (L.t j) ≤ -a * Φ (θ ω) (L.dat ω j) + b) →
      gridMeasure P (A ∩ {ω | ∃ j, js ≤ j ∧ j ≤ σ ω ∧ (L.st ω j).1 = true ∧
          Real.exp (-(a * (L.t j - L.t js))) * Φ (θ ω) (L.dat ω js) + b / a + 4 * ρ <
            Φ (θ ω) (L.dat ω j)}) ≤
        ENNReal.ofReal ((2 + 2 * v) *
          (2 * Real.exp (-(ρ ^ 2 / (64 * B))) + 2 * Real.exp (-L.Ng))) * gridMeasure P A := by
  obtain ⟨AF0, H⟩ := cap_max cr a₀ a₂ Cr hcr
  refine ⟨max AF0 0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF ((le_max_left _ _).trans hAF)
  refine ⟨max N0 100, ?_⟩
  intro c ε Dt l _ n Ωs _ P _ L js σ A Θ _ θ Φ B v ρ a b hL hR hjs hB hv hρ ha haN hb hx0 hdr
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAF
  have hNg : 100 ≤ L.Ng := (le_max_right _ _).trans hL.grid.2.2.2.1
  have hmesh : ∀ k < L.nT, L.t (k + 1) - L.t k ≤ L.Ng⁻¹ := fun k hk => by
    refine (oneSided_step hL hk).2.1.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hq : ∀ k < L.nT, L.t (k + 1) - L.t k ≤ 1 / 100 := fun k hk =>
    (hmesh k hk).trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hNg)
  have hv0 : 0 ≤ v := (sub_nonneg.2 (oneSided_mono L hjs)).trans hv
  -- the breakpoints of the unit pieces
  classical
  obtain ⟨nd, hnd0, hnds⟩ : ∃ nd : ℕ → ℕ, nd 0 = js ∧
      ∀ m, nd (m + 1) = Nat.findGreatest (fun k => L.t k ≤ L.t (nd m) + 1) L.nT :=
    ⟨fun m => Nat.rec js
      (fun _ p => Nat.findGreatest (fun k => L.t k ≤ L.t p + 1) L.nT) m, rfl, fun _ => rfl⟩
  have hb1 : ∀ m, nd m ≤ L.nT ∧ nd m ≤ nd (m + 1) ∧ L.t (nd (m + 1)) ≤ L.t (nd m) + 1 ∧
      (nd (m + 1) < L.nT → L.t (nd m) + 1 - 1 / 100 ≤ L.t (nd (m + 1))) := by
    intro m
    have h0 : nd m ≤ L.nT := by
      cases m with
      | zero => rw [hnd0]; exact hjs
      | succ m => rw [hnds]; exact Nat.findGreatest_le _
    have h1 : L.t (nd m) ≤ L.t (nd m) + 1 := by linarith
    refine ⟨h0, ?_, ?_, fun h2 => ?_⟩
    · rw [hnds]; exact Nat.le_findGreatest h0 h1
    · rw [hnds]
      exact Nat.findGreatest_spec (P := fun k => L.t k ≤ L.t (nd m) + 1) h0 h1
    · have h3 : ¬ L.t (nd (m + 1) + 1) ≤ L.t (nd m) + 1 := by
        have h4 : Nat.findGreatest (fun k => L.t k ≤ L.t (nd m) + 1) L.nT <
            nd (m + 1) + 1 := by
          rw [← hnds]; exact Nat.lt_succ_self _
        exact Nat.findGreatest_is_greatest (P := fun k => L.t k ≤ L.t (nd m) + 1) h4 h2
      have := hq _ h2
      linarith
  have hndm : Monotone nd := monotone_nat_of_le_succ fun m => (hb1 m).2.1
  have hndj : ∀ m, js ≤ nd m := fun m => hnd0 ▸ hndm (Nat.zero_le m)
  -- the number of the pieces
  have hfull : ∀ m, nd m < L.nT → L.t js + 99 / 100 * m ≤ L.t (nd m) := by
    intro m
    induction m with
    | zero => intro _; simp [hnd0]
    | succ m ih =>
      intro h
      have h1 := ih (lt_of_le_of_lt (hb1 m).2.1 h)
      have h2 := (hb1 m).2.2.2 h
      push_cast
      linarith
  obtain ⟨M, hM⟩ : ∃ M, M = ⌊2 + 2 * v⌋₊ := ⟨_, rfl⟩
  have hM1 : (M : ℝ) ≤ 2 + 2 * v := hM ▸ Nat.floor_le (by linarith)
  have hM2 : 1 + 2 * v < M := by
    have := Nat.lt_floor_add_one (2 + 2 * v)
    rw [← hM] at this
    linarith
  have hlast : nd M = L.nT := by
    refine le_antisymm (hb1 M).1 (not_lt.1 fun h => ?_)
    have h1 := hfull M h
    have h2 := oneSided_mono L (hb1 M).1
    linarith
  -- the tests on the pieces
  obtain ⟨f, hf⟩ : ∃ f, f = 2 * Real.exp (-(ρ ^ 2 / (64 * B))) + 2 * Real.exp (-L.Ng) :=
    ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by rw [hf]; positivity
  obtain ⟨bad, hbad⟩ : ∃ bad : ℕ → Set (GridSpace (Site l) n Ωs), bad = fun m =>
      {ω | ∃ i j, nd m ≤ i ∧ i ≤ j ∧ j ≤ nd (m + 1) ∧ j ≤ σ ω ∧ (L.st ω j).1 = true ∧
          (∑ k ∈ Finset.Ico i j, (L.t (k + 1) - L.t k) *
              genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω k).2 (L.t k)) + ρ <
            Φ (θ ω) (L.dat ω j) - Φ (θ ω) (L.dat ω i)} := ⟨_, rfl⟩
  have piece : ∀ m, gridMeasure P (A ∩ bad m) ≤ ENNReal.ofReal f * gridMeasure P A := by
    intro m
    have hR' : CapRun cr a₀ a₂ Cr B L (nd m) σ A θ Φ :=
      { stop := hR.stop
        le_nT := hR.le_nT
        event := gridPast_mono (Nat.add_le_add_left (hndj m) _) _ hR.event
        param := hR.param.mono (gridPast_mono (Nat.add_le_add_left (hndj m) _)) le_rfl
        meas := hR.meas
        cap := fun ω hω j h1 h2 => hR.cap ω hω j ((hndj m).trans h1) h2
        bracket := fun ω hω j h1 h2 => hR.bracket ω hω j ((hndj m).trans h1) h2 }
    have h1 := H c ε Dt l n Ωs P L (nd m) (nd (m + 1)) σ A Θ θ Φ B 1 ρ
      (oneSided_adm hL (le_max_left _ _)) hR' (hb1 m).2.1 (hb1 (m + 1)).1 hB one_pos
      (by have := (hb1 m).2.2.1; linarith) hρ
    rw [mul_one] at h1
    rw [hf, hbad]
    exact h1
  have hU : gridMeasure P (A ∩ ⋃ m ∈ Finset.range M, bad m) ≤
      ENNReal.ofReal ((2 + 2 * v) * f) * gridMeasure P A := by
    rw [Set.inter_iUnion₂]
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun m _ => piece m).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM1 hf0)
  rw [← hf]
  refine le_trans (measure_mono ?_) hU
  rintro ω ⟨hA, J, hJ1, hJ2, hJ3, hJ4⟩
  refine ⟨hA, ?_⟩
  by_contra hno
  simp only [Set.mem_iUnion, not_exists, Finset.mem_range] at hno
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (by linarith)) hρ
  have ha0 : 0 < a := by linarith
  have hx := hx0 ω hA
  obtain ⟨x, hxe⟩ : ∃ x : ℕ → ℝ, x = fun j => Φ (θ ω) (L.dat ω j) := ⟨_, rfl⟩
  have hxj : ∀ j, Φ (θ ω) (L.dat ω j) = x j := fun j => by rw [hxe]
  -- one piece
  have step : ∀ m < M, ∀ j, nd m ≤ j → j ≤ nd (m + 1) → j ≤ σ ω → (L.st ω j).1 = true →
      ∃ w : ℝ, 0 ≤ w ∧ w ≤ Real.exp (-(a * (L.t j - L.t (nd m)))) ∧
        x j ≤ w * x (nd m) + (1 - w) * (b / a) + ρ := by
    intro m hm j h1 h2 h3 h4
    have h5 := hno m hm
    rw [hbad] at h5
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨w, w1, w2, w3⟩ := damped_seq (fun i => x (nd m + i))
      (fun i => genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω (nd m + i)).2 (L.t (nd m + i)))
      (fun i => L.t (nd m + i)) (fun i i' h => oneSided_mono L (Nat.add_le_add_left h _)) ha0 hb d
      (ρ := ρ) (fun k hk => by
        have h6 := hmesh (nd m + k) (by have := hR.le_nT ω; omega)
        calc a * (L.t (nd m + k + 1) - L.t (nd m + k)) ≤ L.Ng * L.Ng⁻¹ :=
              mul_le_mul haN h6 (sub_nonneg.2 (oneSided_mono L (Nat.le_succ _)))
                (by linarith)
          _ = 1 := mul_inv_cancel₀ (by linarith))
      (fun k hk => by
        rw [← hxj]
        exact hdr ω hA _ ((hndj m).trans (Nat.le_add_right _ _)) (by omega))
      (fun i hi => by
        by_contra h7
        refine h5 ⟨nd m + i, nd m + d, Nat.le_add_right _ _, Nat.add_le_add_left hi _, h2, h3,
          h4, ?_⟩
        have h8 := Finset.sum_Ico_add (fun k => (L.t (k + 1) - L.t k) *
          genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω k).2 (L.t k)) i d (nd m)
        rw [Nat.add_comm i, Nat.add_comm d] at h8
        rw [← h8, hxj, hxj]
        exact not_le.1 h7)
    simp only [Nat.add_zero] at w2 w3
    exact ⟨w, w1, w2, w3⟩
  have hba : 0 ≤ b / a := div_nonneg hb ha0.le
  have hexp : Real.exp (-(49 / 100 * (99 / 100))) ≤ 2 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (x := 49 / 100 * (99 / 100)) (by norm_num)
    norm_num at this ⊢
    linarith
  have hexpmul : ∀ (w : ℝ) (i j : ℕ), w ≤ Real.exp (-(a * (L.t j - L.t i))) →
      w * (Real.exp (-(a * (L.t i - L.t js))) * x js) ≤
        Real.exp (-(a * (L.t j - L.t js))) * x js := by
    intro w i j hw
    have hxjs : 0 ≤ x js := by rw [← hxj]; exact hx
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hxjs
    refine (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  -- the ends of the pieces
  have ends : ∀ m ≤ M, nd m < L.nT → nd m ≤ σ ω → (L.st ω (nd m)).1 = true →
      x (nd m) ≤ Real.exp (-(a * (L.t (nd m) - L.t js))) * x js + b / a + 3 * ρ := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _
      rw [hnd0, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
      linarith
    | succ m ih =>
      intro h1 h2 h3 h4
      have hle := (hb1 m).2.1
      have e0 := ih (by omega) (lt_of_le_of_lt hle h2) (hle.trans h3)
        (oneSided_alive_le L ω hle h4)
      obtain ⟨w, w1, w2, w3⟩ := step m (by omega) (nd (m + 1)) hle le_rfl h3 h4
      have e1 := (hb1 m).2.2.2 h2
      have w4 : w ≤ 2 / 3 := by
        refine w2.trans (le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) hexp)
        have h5 : 99 / 100 ≤ L.t (nd (m + 1)) - L.t (nd m) := by linarith
        exact mul_le_mul ha h5 (by norm_num) ha0.le
      have e2 := hexpmul w (nd m) (nd (m + 1)) w2
      have e3 := mul_le_mul_of_nonneg_left e0 w1
      have e4 : w * (3 * ρ) ≤ 2 / 3 * (3 * ρ) := mul_le_mul_of_nonneg_right w4 (by linarith)
      nlinarith
  -- the piece that contains the node
  have hJn := hJ2.trans (hR.le_nT ω)
  have hfind : ∃ m < M, nd m ≤ J ∧ J ≤ nd (m + 1) ∧ (nd m < J ∨ J = js) := by
    rcases hJ1.eq_or_lt with h | h
    · have h0 : (0 : ℝ) < M := by linarith
      refine ⟨0, by exact_mod_cast h0, by omega, by have := hndj 1; simpa [← h] using this,
        Or.inr h.symm⟩
    · have hex : ∃ m, J ≤ nd m := ⟨M, hlast ▸ hJn⟩
      have h1 := Nat.find_spec hex
      have h2 : Nat.find hex ≤ M := Nat.find_min' hex (hlast ▸ hJn)
      have h3 : Nat.find hex ≠ 0 := fun h3 => by rw [h3, hnd0] at h1; omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h3
      have h4 := Nat.find_min hex (m := m) (by omega)
      rw [hm] at h1 h2
      exact ⟨m, by omega, by omega, h1, Or.inl (by omega)⟩
  obtain ⟨m, hm, h1, h2, h3⟩ := hfind
  have hal := oneSided_alive_le L ω h1 hJ3
  have hstart : x (nd m) ≤
      Real.exp (-(a * (L.t (nd m) - L.t js))) * x js + b / a + 3 * ρ := by
    rcases h3 with h3 | h3
    · exact ends m hm.le (lt_of_lt_of_le h3 hJn) (h1.trans hJ2) hal
    · have h4 : nd m = js := le_antisymm (h3 ▸ h1) (hndj m)
      rw [h4, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
      linarith
  obtain ⟨w, w1, w2, w3⟩ := step m hm J h1 h2 hJ2 hJ3
  have w4 : w ≤ 1 := w2.trans (Real.exp_le_one_iff.2 (neg_nonpos.2
    (mul_nonneg ha0.le (sub_nonneg.2 (oneSided_mono L h1)))))
  have e2 := hexpmul w (nd m) J w2
  have e3 := mul_le_mul_of_nonneg_left hstart w1
  have e4 : w * (3 * ρ) ≤ 1 * (3 * ρ) := mul_le_mul_of_nonneg_right w4 (by linarith)
  have e5 : x J ≤ Real.exp (-(a * (L.t J - L.t js))) * x js + b / a + 4 * ρ := by nlinarith
  rw [hxj, hxj] at hJ4
  exact absurd e5 (not_le.2 hJ4)

/-- The test on the whole interval for a drift at most `b`, used for `log B`, `Ψ` and the
Hilbert–Schmidt root of §37.2 [sub:discard-2]. -/
theorem drift_max (cr a₀ a₂ Cr : ℝ) (hcr : 0 < cr) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (c : LegLow) (ε Dt : ℝ)
      (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (js : ℕ)
      (σ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)) (Θ : Type)
      [MeasurableSpace Θ] (θ : GridSpace (Site l) n Ωs → Θ) (Φ : Θ → RespData l → ℝ)
      (B v ρ b : ℝ), L.Adm c ε N0 AF Dt → CapRun cr a₀ a₂ Cr B L js σ A θ Φ → js ≤ L.nT →
      0 < B → 0 < v → L.t L.nT - L.t js ≤ v → L.Ng⁻¹ ≤ ρ → 0 ≤ b →
      (∀ ω ∈ A, ∀ j, js ≤ j → j < σ ω →
        genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω j).2 (L.t j) ≤ b) →
      gridMeasure P (A ∩ {ω | ∃ j, js ≤ j ∧ j ≤ σ ω ∧ (L.st ω j).1 = true ∧
          Φ (θ ω) (L.dat ω js) + v * b + ρ < Φ (θ ω) (L.dat ω j)}) ≤
        ENNReal.ofReal (2 * Real.exp (-(ρ ^ 2 / (64 * B * v))) + 2 * Real.exp (-L.Ng)) *
          gridMeasure P A := by
  obtain ⟨AF0, H⟩ := cap_max cr a₀ a₂ Cr hcr
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro c ε Dt l _ n Ωs _ P _ L js σ A Θ _ θ Φ B v ρ b hL hR hjs hB hv0 hv hρ hb hdr
  refine le_trans (measure_mono ?_)
    (H c ε Dt l n Ωs P L js L.nT σ A Θ θ Φ B v ρ hL hR hjs le_rfl hB hv0 hv hρ)
  rintro ω ⟨hA, j, h1, h2, h3, h4⟩
  refine ⟨hA, js, j, le_rfl, h1, h2.trans (hR.le_nT ω), h2, h3, ?_⟩
  have h5 : ∑ k ∈ Finset.Ico js j, (L.t (k + 1) - L.t k) *
      genAt (L.H0 ω) L.E L.γ (Φ (θ ω)) (L.st ω k).2 (L.t k) ≤ v * b := by
    calc _ ≤ ∑ k ∈ Finset.Ico js j, (L.t (k + 1) - L.t k) * b := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_Ico.1 hk
          exact mul_le_mul_of_nonneg_left (hdr ω hA k hk'.1 (hk'.2.trans_le h2))
            (sub_nonneg.2 (oneSided_mono L (Nat.le_succ k)))
      _ = (L.t j - L.t js) * b := by
          rw [← Finset.sum_mul, Finset.sum_Ico_sub _ h1]
      _ ≤ _ := by
          have := oneSided_mono L (h2.trans (hR.le_nT ω))
          exact mul_le_mul_of_nonneg_right (by linarith) hb
  linarith

end AndersonEdge
