module

public import Anderson2D.Assign.RunInfo

/-!
# The variables of the positions in the grid space

The native draws of the host and the seeds at the joins give the independent variables of all
positions: at a tile the native vector contains the draws of the tile in the steps of the stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ} {L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {I : Type} [Fintype I]
  {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A draw is known from the next node on, a seed from its node on. -/
private theorem run_past_coord (k₀ : ℕ) :
    (∀ i : Fin n, (i : ℕ) < k₀ → ∀ x, Measurable[gridPast k₀]
      fun ω : GridSpace (Site L) n Ωs => ω.2.1 i x) ∧
    ∀ i : Fin (n + 1), (i : ℕ) ≤ k₀ → Measurable[gridPast k₀]
      fun ω : GridSpace (Site L) n Ωs => ω.1 i := by
  constructor
  · intro i hi x
    have h1 : Measurable[gridPast k₀] fun ω : GridSpace (Site L) n Ωs => ω.2.1 i := by
      refine Measurable.mono (comap_measurable _) ?_ le_rfl
      exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)
    exact (measurable_pi_apply x).comp h1
  · intro i hi
    refine Measurable.mono (comap_measurable _) ?_ le_rfl
    exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)

/-- **The variables of the positions**: independent with the law of the variables of a position,
adapted, and equal to the native draws on the tiles through the last join. -/
theorem run_draw (F : Fr n) (hm : StrictMono F.k) (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (hS : SeedRich F Ωs P) :
    ∃ ξ : GridSpace (Site L) n Ωs → Fin (F.N + 1) × Run_Pos k I → Run_X L np n,
      MeasurePreserving ξ (gridMeasure P) (run_law L k np n I F.N) ∧
      (∀ s, Measurable[gridPast (F.k s.1)] fun ω => ξ ω s) ∧
      ∀ ω (i : Fin n) (x : Site L), (i : ℕ) < F.k F.N →
        (ξ ω (run_stg F i, Sum.inl (Sum.inl (run_tile k x)))).1 (i, Sum.inl x) = ω.2.1 i x := by
  classical
  let 𝕋 := Fin (F.N + 1) × Run_Pos k I
  let 𝔦 := Run_Ix L np n
  have hS' : ∀ j : Fin (F.N + 1), _ := fun j => hS j (Nat.lt_succ_iff.1 j.isLt)
  choose hk S hSm hSl using hS'
  let kk : Fin (F.N + 1) → Fin (n + 1) := fun j => ⟨F.k j, hk j⟩
  have hkk : Function.Injective kk := fun j j' h =>
    Fin.ext (hm.injective (congrArg Fin.val h))
  have hX := run_source (ι := Site L) P kk hkk S hSm hSl
  let A := (Fin n × Site L) ⊕ (Fin (F.N + 1) × ℕ)
  let X : GridSpace (Site L) n Ωs → A → ℝ := fun ω =>
    Sum.elim (fun p : Fin n × Site L => ω.2.1 p.1 p.2) fun p => S p.1 (ω.1 (kk p.1)) p.2
  obtain ⟨enc, henc⟩ := exists_injective_nat (Run_Pos k I × (𝔦 ⊕ ℕ × 𝔦))
  -- the coordinates of the native draws
  let nt : Fin n × Site L → 𝕋 × (𝔦 ⊕ ℕ × 𝔦) := fun r =>
    ((run_stg F r.1, Sum.inl (Sum.inl (run_tile k r.2))), Sum.inl (r.1, Sum.inl r.2))
  have hnt : Function.Injective nt := by
    intro r r' h
    have h1 := Prod.ext_iff.1 (Sum.inl.inj (Prod.ext_iff.1 h).2)
    exact Prod.ext h1.1 (Sum.inl.inj h1.2)
  let σ : 𝕋 × (𝔦 ⊕ ℕ × 𝔦) → A := fun q =>
    if h : ∃ r : Fin n × Site L, (r.1 : ℕ) < F.k F.N ∧ nt r = q then Sum.inl h.choose
    else Sum.inr (q.1.1, enc (q.1.2, q.2))
  have hσ : Function.Injective σ := by
    intro q q' h
    by_cases h1 : ∃ r : Fin n × Site L, (r.1 : ℕ) < F.k F.N ∧ nt r = q <;>
      by_cases h2 : ∃ r : Fin n × Site L, (r.1 : ℕ) < F.k F.N ∧ nt r = q'
    · simp only [σ, dite_eq_left h1, dite_eq_left h2] at h
      rw [← h1.choose_spec.2, ← h2.choose_spec.2, Sum.inl.inj h]
    · simp only [σ, dite_eq_left h1, dite_eq_right h2] at h
      exact absurd h Sum.inl_ne_inr
    · simp only [σ, dite_eq_right h1, dite_eq_left h2] at h
      exact absurd h Sum.inr_ne_inl
    · simp only [σ, dite_eq_right h1, dite_eq_right h2] at h
      have h3 := Prod.ext_iff.1 (Sum.inr.inj h)
      have h4 := Prod.ext_iff.1 (henc h3.2)
      exact Prod.ext (Prod.ext h3.1 h4.1) h4.2
  have hmeas : ∀ (s : 𝕋) y, Measurable[gridPast (F.k s.1)] fun ω => X ω (σ (s, y)) := by
    intro s y
    by_cases h1 : ∃ r : Fin n × Site L, (r.1 : ℕ) < F.k F.N ∧ nt r = (s, y)
    · simp only [σ, dite_eq_left h1]
      obtain ⟨h2, h3⟩ := h1.choose_spec
      refine (run_past_coord (F.k s.1)).1 h1.choose.1 ?_ h1.choose.2
      have h4 : run_stg F h1.choose.1 = s.1 := congrArg (fun q => q.1.1) h3
      by_contra hc
      have hlt : (s.1 : ℕ) < F.N := hm.lt_iff_lt.1 ((not_lt.1 hc).trans_lt h2)
      have h5 := run_stg_ge hm (j := s.1 + 1) hlt (not_lt.1 hc)
      rw [h4] at h5
      omega
    · simp only [σ, dite_eq_right h1]
      exact (measurable_pi_apply _).comp ((hSm s.1).comp
        ((run_past_coord (F.k s.1)).2 (kk s.1) le_rfl))
  refine ⟨fun ω s => ((fun i => X ω (σ (s, Sum.inl i))), fun m i => X ω (σ (s, Sum.inr (m, i)))),
    run_streams (gridMeasure P) X hX σ hσ, fun s => ?_, fun ω i x hi => ?_⟩
  · refine Measurable.prodMk ?_ ?_
    · exact @Measurable.of_eval _ _ _ (gridPast (F.k s.1)) _ _ fun i => hmeas s _
    · exact @Measurable.of_eval _ _ _ (gridPast (F.k s.1)) _ _ fun m =>
        @Measurable.of_eval _ _ _ (gridPast (F.k s.1)) _ _ fun i => hmeas s _
  · have h1 : ∃ r : Fin n × Site L, (r.1 : ℕ) < F.k F.N ∧ nt r = ((run_stg F i,
        Sum.inl (Sum.inl (run_tile k x))), Sum.inl (i, Sum.inl x)) := ⟨(i, x), hi, rfl⟩
    have h2 : h1.choose = (i, x) := hnt h1.choose_spec.2
    change X ω (σ _) = _
    simp only [σ, dite_eq_left h1, h2]
    rfl

end Anderson2D.Assign
