module

public import AndersonEdge.Count.Mass
public import AndersonEdge.Join.Bounded
public import AndersonEdge.Join.Strip

/-!
# The upper tail and the spectral statement in the form of Theorem 1

The upper halves of (2.6) [eq:B] and (2.7) [eq:A] in intensity, on every space, and the spectral
statement of Theorem 1 [th:scales] on the part of the axis that §67 [unified-test] covers.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The spectral statement on countable unions -/

/-- The spectral statement of Theorem 1 [th:scales] passes to subsets. -/
theorem PlaneLocalized.mono {M : ℝ} {S S' : Set ℝ} (h : PlaneLocalized M S) (hS : S' ⊆ S) :
    PlaneLocalized M S' :=
  Filter.Eventually.mono h fun _ hω =>
    ⟨hω.1.mono hS, fun e he => hω.2.1 e (hS he), fun e he => hω.2.2 e (hS he)⟩

/-- A finite measure is the sum of its atoms on `I` exactly if the part of `I` off the atoms is
null. -/
private theorem joinMain_atoms (ν : Measure ℝ) [IsFiniteMeasure ν] (I : Set ℝ) :
    ν I = ∑' e : I, ν {(e : ℝ)} ↔ ν (I \ {e | ν {e} ≠ 0}) = 0 := by
  have hD : MeasurableSet {e : ℝ | ν {e} ≠ 0} := by
    have := Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
    exact (by simpa [pos_iff_ne_zero] using this : {e : ℝ | ν {e} ≠ 0}.Countable).measurableSet
  rw [Anderson2D.densityMass_tsum_atoms, ← measure_inter_add_sdiff I hD]
  exact ⟨fun h => (ENNReal.add_right_inj (measure_ne_top _ _)).1 (h.trans (add_zero _).symm),
    fun h => by rw [h, add_zero]⟩

/-- The spectral statement of Theorem 1 [th:scales] passes to countable unions, the last step of the
proof of that theorem in §72 [assembly]. -/
theorem PlaneLocalized.iUnion {ι : Type*} [Countable ι] {M : ℝ} {S : ι → Set ℝ}
    (h : ∀ i, PlaneLocalized M (S i)) : PlaneLocalized M (⋃ i, S i) := by
  filter_upwards [ae_all_iff.2 h] with ω hω
  refine ⟨fun x => ?_, fun e he => ?_, fun e he => ?_⟩
  · have : IsFiniteMeasure (planeKernel M ω x x).variation :=
      Anderson2D.ComplexMeasure.isFiniteMeasure_variation _
    refine (joinMain_atoms _ _).2 ?_
    rw [Set.iUnion_sdiff]
    exact measure_iUnion_null fun i => (joinMain_atoms _ _).1 ((hω i).1 x)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 he
    exact (hω i).2.1 e hi
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 he
    exact (hω i).2.2 e hi

/-! ### The forms of the consumers -/

/-- The region of Theorem 1 [th:scales] (i) and that of §67 [unified-test]. -/
theorem le_inward_iff {lam u d : ℝ} (hlam : 0 < lam) :
    u ≤ edgeShift lam + invDisorder lam * d ↔ lam ^ 2 * (u - edgeShift lam) ≤ d := by
  unfold invDisorder
  rw [← sub_le_iff_le_add', inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]

/-- **The upper half of (2.6) [eq:B] in intensity**, on every torus and on the plane, for every
exponent `C` of the radius from some `C₄` on and every rate `c ≤ 1`; `d₀` and `u₀` do not depend on
`C` and `c`. -/
theorem scales_upper (h : CommonUpperStmt) : ∃ d₀ u₀ C₄ : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ 1 < u₀ ∧ 0 < C₄ ∧
    ∀ C c lam sg u : ℝ, C₄ ≤ C → c ≤ 1 → 0 < lam → IsEdgeSign sg → u₀ ≤ u →
      u ≤ edgeShift lam + invDisorder lam * d₀ → ∀ I : Set ℝ, MeasurableSet I → 0 < volume I →
      I ⊆ Set.Icc (u - 1) (u + 1) → ∀ X : Space,
        X.IntensityTail (invDisorder lam) (branchSet sg lam I)
          (fun _ r => Real.exp (C * u) < lam * r) (Real.exp (-Real.exp (c * u))) := by
  obtain ⟨C', c', C₃, d₀, _, _, hC₃, hd, hd', H⟩ := h
  obtain ⟨u₀, hu₀, H⟩ := H (C₃ + 2) (by linarith)
  refine ⟨d₀, u₀, C₃ + 2, hd, hd', hu₀, by linarith, ?_⟩
  intro C c lam sg u hC hc hlam hsg hu hr I hI hv hIu X
  have hu0 : 0 ≤ u := by linarith
  refine ((H u lam sg hu hlam ((le_inward_iff hlam).1 hr) hsg I hI hIu).2.2 hv X
    (Real.exp (C * u)) (by gcongr)).mono ?_ ((measurableSet_branchSet_iff hsg hlam I).2 hI)
      (fun r => MeasurableSet.const _) (fun _ _ _ h => h) ?_
  · unfold invDisorder
    positivity
  · refine Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 ?_))
    nlinarith

/-- **The upper half of (2.7) [eq:A] in intensity**, on every torus and on the plane: one radius
`b'/λ` for all windows in `[-U, U]` and all small `λ`. -/
theorem scales_quantile (h : BoundedUpperStmt) : ∀ U ε : ℝ, 0 < U → 0 < ε → ∃ b' lam₀ : ℝ,
    0 < b' ∧ 0 < lam₀ ∧ ∀ lam sg : ℝ, 0 < lam → lam ≤ lam₀ → IsEdgeSign sg → ∀ I : Set ℝ,
      MeasurableSet I → 0 < volume I → I ⊆ Set.Icc (-U) U → ∀ X : Space,
        X.IntensityTail (invDisorder lam) (branchSet sg lam I) (fun _ r => b' < lam * r) ε := by
  intro U ε hU hε
  obtain ⟨C, c, _, _, H⟩ := h
  obtain ⟨N, lam₀, hN, h0, _, _, H⟩ := H U hU.le
  obtain ⟨D₀, hD₀, H⟩ := H ε hε
  exact ⟨D₀, lam₀, by linarith, h0, fun lam sg hlam hl hsg I hI hv hIU X =>
    H lam sg hlam hl hsg I hI hIU hv X D₀ le_rfl⟩

/-- **The spectral statement of Theorem 1 [th:scales] on the inward and bounded regions**: for some
margin `d₀`, every `U` and all small `λ`, on the energies with `4 - d₀ ≤ |E| ≤ B_λ + λ²U`. -/
theorem inner_localized (h : CommonUpperStmt) (h' : BoundedUpperStmt) : ∃ d₀ : ℝ, 0 < d₀ ∧
    d₀ < 1 ∧ ∀ U : ℝ, ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      PlaneLocalized (invDisorder lam)
        {E | 4 - d₀ ≤ |E| ∧ |E| ≤ shiftedEdge lam + lam ^ 2 * U} := by
  obtain ⟨C', c', C₃, d₀, _, _, hC₃, hd, hd', H⟩ := h
  obtain ⟨u₀, hu₀, H⟩ := H (C₃ + 2) (by linarith)
  obtain ⟨_, _, _, _, H'⟩ := h'
  refine ⟨d₀, hd, hd', fun U => ?_⟩
  obtain ⟨N, lam₀, _, h0, _, H', _⟩ := H' (max |U| u₀) ((abs_nonneg U).trans (le_max_left _ _))
  refine ⟨lam₀, h0, fun lam hlam hl => ?_⟩
  set V := max |U| u₀ with hV
  have hlam2 : (0 : ℝ) < lam ^ 2 := by positivity
  have hsign : ∀ b : Bool, IsEdgeSign (if b then 1 else -1) := by
    intro b
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  set W : Option ℕ → Set ℝ := fun o => o.elim (Set.Icc (-V) V) fun n =>
    {v | v ∈ Set.Icc (u₀ + n - 1) (u₀ + n + 1) ∧ lam ^ 2 * (u₀ + n - edgeShift lam) ≤ d₀} with hW
  have hbd : ∀ b : Bool, PlaneLocalized (invDisorder lam)
      (branchSet (if b then 1 else -1) lam (Set.Icc (-V) V)) := fun b =>
    (H' lam _ hlam hl (hsign b) _ measurableSet_Icc subset_rfl).1
  have hall : ∀ p : Bool × Option ℕ, PlaneLocalized (invDisorder lam)
      (branchSet (if p.1 then 1 else -1) lam (W p.2)) := by
    rintro ⟨b, _ | n⟩
    · exact hbd b
    · by_cases hn : lam ^ 2 * (u₀ + n - edgeShift lam) ≤ d₀
      · exact PlaneLocalized.mono (H (u₀ + n) lam _ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hlam
          hn (hsign b) _ measurableSet_Icc subset_rfl).1 (Set.image_mono fun v hv => hv.1)
      · exact (hbd b).mono (Set.image_mono fun v hv => absurd hv.2 hn)
  refine (PlaneLocalized.iUnion hall).mono fun E hE => ?_
  obtain ⟨hE1, hE2⟩ := hE
  set v := invDisorder lam * (shiftedEdge lam - |E|) with hv
  have hv1 : lam ^ 2 * v = shiftedEdge lam - |E| := by
    rw [hv, invDisorder, mul_inv_cancel_left₀ hlam2.ne']
  have hv2 : lam ^ 2 * (v - edgeShift lam) ≤ d₀ := by
    rw [mul_sub, hv1, shiftedEdge]
    linarith
  have hv3 : -U ≤ v := by
    by_contra hn
    have := mul_lt_mul_of_pos_left (not_le.1 hn) hlam2
    linarith
  have hmem : ∀ o : Option ℕ, v ∈ W o → E ∈ ⋃ p : Bool × Option ℕ,
      branchSet (if p.1 then 1 else -1) lam (W p.2) := by
    intro o ho
    refine Set.mem_iUnion.2 ⟨(decide (0 ≤ E), o), (mem_branchSet_iff (hsign _) hlam _ E).2 ?_⟩
    have hs : (if decide (0 ≤ E) then (1 : ℝ) else -1) * E = |E| := by
      by_cases h0 : 0 ≤ E
      · simp [h0, abs_of_nonneg h0]
      · simp [h0, abs_of_neg (not_le.1 h0)]
    rw [hs]
    exact ho
  rcases le_or_gt v V with h1 | h1
  · refine hmem none ⟨?_, h1⟩
    linarith [le_max_left |U| u₀, neg_abs_le U, le_abs_self U]
  · have h2 : 0 ≤ v - u₀ := by linarith [le_max_right |U| u₀]
    have h3 := Nat.floor_le h2
    have h4 := Nat.lt_floor_add_one (v - u₀)
    refine hmem (some ⌊v - u₀⌋₊) ⟨⟨by linarith, by linarith⟩, le_trans ?_ hv2⟩
    gcongr
    linarith

end AndersonEdge
