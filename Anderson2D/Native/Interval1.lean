module

public import Anderson2D.Native.Rows
public import Anderson2D.Native.EntranceShift
public import Anderson2D.Native.History
public import Anderson2D.Sharp.ReturnTimes

/-!
# The native evolution on the first interval

From Proposition 19 at the return time `j`, the continuation theorem on `[j, i]`: an event of
the past at `i` of probability `≥ 1 − 2V_*^{−60} − η_f^{20}` on which the base is bounded and
`ContGood` holds at the mark time.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native
open Filter Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

section Pure

variable {ι : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type*}

/-- Two samples agree on the past at node `k`: the seeds `≤ k` and the draws `< k` coincide. -/
def interval1_agree (k : ℕ) (ω ω' : GridSpace ι n Ωs) : Prop :=
  (∀ j : Fin (n + 1), (j : ℕ) ≤ k → ω.1 j = ω'.1 j) ∧
    ∀ j : Fin n, (j : ℕ) < k → ω.2.1 j = ω'.2.1 j

/-- The sample with the past at node `k` of `ω` and the future after `k` of `ω'`. -/
def interval1_splice (k : ℕ) (ω ω' : GridSpace ι n Ωs) : GridSpace ι n Ωs :=
  (fun j => if (j : ℕ) ≤ k then ω.1 j else ω'.1 j,
    fun j => if (j : ℕ) < k then ω.2.1 j else ω'.2.1 j, ω'.2.2)

/-- Splicing a sample with itself returns it. -/
private theorem interval1_splice_self (k : ℕ) (ω : GridSpace ι n Ωs) :
    interval1_splice k ω ω = ω := by
  simp [interval1_splice]

/-- The past of a splice is the past of its first argument. -/
private theorem interval1_splice_splice (k : ℕ) (ω ω' ω'' : GridSpace ι n Ωs) :
    interval1_splice k (interval1_splice k ω ω'') ω' = interval1_splice k ω ω' := by
  unfold interval1_splice
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext j
    by_cases h : (j : ℕ) ≤ k <;> simp [h]
  · funext j
    by_cases h : (j : ℕ) < k <;> simp [h]

/-- A splice agrees with its first argument on the past. -/
private theorem interval1_splice_agree (k : ℕ) (ω ω' : GridSpace ι n Ωs) :
    interval1_agree k ω (interval1_splice k ω ω') := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · simp [interval1_splice, hj]
  · simp [interval1_splice, hj]

/-- Samples that agree on the past have the same splice with any third sample. -/
private theorem interval1_splice_congr {k : ℕ} {ω ω' : GridSpace ι n Ωs}
    (h : interval1_agree k ω ω') (ω'' : GridSpace ι n Ωs) :
    interval1_splice k ω ω'' = interval1_splice k ω' ω'' := by
  unfold interval1_splice
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext j
    by_cases hj : (j : ℕ) ≤ k
    · simp [hj, h.1 j hj]
    · simp [hj]
  · funext j
    by_cases hj : (j : ℕ) < k
    · simp [hj, h.2 j hj]
    · simp [hj]

end Pure

section Hull

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

omit [Fintype ι] in
/-- The splice is measurable on the product of two sample spaces. -/
private theorem interval1_splice_measurable (k : ℕ) :
    Measurable (fun p : GridSpace ι n Ωs × GridSpace ι n Ωs => interval1_splice k p.1 p.2) := by
  unfold interval1_splice
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · refine measurable_pi_iff.2 fun j => ?_
    by_cases h : (j : ℕ) ≤ k
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  · refine measurable_pi_iff.2 fun j => ?_
    by_cases h : (j : ℕ) < k
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · exact measurable_snd.comp (measurable_snd.comp measurable_snd)


omit [Fintype ι] in
/-- The splice pulls the past `σ`-algebra back to the one of the first coordinate. -/
private theorem interval1_past_comap (k : ℕ) :
    MeasurableSpace.comap
        (fun p : GridSpace ι n Ωs × GridSpace ι n Ωs => interval1_splice k p.1 p.2)
        (gridPast k) =
      MeasurableSpace.comap (fun p : GridSpace ι n Ωs × GridSpace ι n Ωs => p.1) (gridPast k) := by
  simp only [gridPast, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  refine congrArg₂ (· ⊔ ·) (iSup_congr fun j => iSup_congr fun hj => ?_)
    (iSup_congr fun j => iSup_congr fun hj => ?_)
  · congr 1
    funext q
    simp [interval1_splice, hj]
  · congr 1
    funext q
    simp [interval1_splice, hj]


omit [Fintype ι] in
/-- The splice pulls the future `σ`-algebra back to the one of the second coordinate. -/
private theorem interval1_future_comap (k : ℕ) :
    MeasurableSpace.comap
        (fun p : GridSpace ι n Ωs × GridSpace ι n Ωs => interval1_splice k p.1 p.2)
        (gridFuture k) =
      MeasurableSpace.comap (fun p : GridSpace ι n Ωs × GridSpace ι n Ωs => p.2)
        (gridFuture k) := by
  simp only [gridFuture, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) (iSup_congr fun j => iSup_congr fun hj => ?_)
    (iSup_congr fun j => iSup_congr fun hj => ?_)) ?_
  · congr 1
    funext q
    simp [interval1_splice, not_le.2 hj]
  · congr 1
    funext q
    simp [interval1_splice, not_lt.2 hj]
  · congr 1

omit [Fintype ι] in
/-- Membership of a splice in a past event depends only on the first argument. -/
private theorem interval1_splice_mem_past {k : ℕ} {G : Set (GridSpace ι n Ωs)}
    (hG : MeasurableSet[gridPast k] G) (ω ω' : GridSpace ι n Ωs) :
    interval1_splice k ω ω' ∈ G ↔ ω ∈ G := by
  have h : MeasurableSet[MeasurableSpace.comap
      (fun p : GridSpace ι n Ωs × GridSpace ι n Ωs => interval1_splice k p.1 p.2) (gridPast k)]
      ((fun p : GridSpace ι n Ωs × GridSpace ι n Ωs => interval1_splice k p.1 p.2) ⁻¹' G) :=
    ⟨G, hG, rfl⟩
  rw [interval1_past_comap] at h
  obtain ⟨G', -, hG'⟩ := h
  have h1 := Set.ext_iff.1 hG' (ω, ω')
  have h2 := Set.ext_iff.1 hG' (ω, ω)
  simp only [Set.mem_preimage, interval1_splice_self] at h1 h2
  rw [← h1, ← h2]

omit [Fintype ι] in
/-- Membership of a splice in a future event depends only on the second argument. -/
private theorem interval1_splice_mem_future {k : ℕ} {H : Set (GridSpace ι n Ωs)}
    (hH : MeasurableSet[gridFuture k] H) (ω ω' : GridSpace ι n Ωs) :
    interval1_splice k ω ω' ∈ H ↔ ω' ∈ H := by
  have h : MeasurableSet[MeasurableSpace.comap
      (fun p : GridSpace ι n Ωs × GridSpace ι n Ωs => interval1_splice k p.1 p.2) (gridFuture k)]
      ((fun p : GridSpace ι n Ωs × GridSpace ι n Ωs => interval1_splice k p.1 p.2) ⁻¹' H) :=
    ⟨H, hH, rfl⟩
  rw [interval1_future_comap] at h
  obtain ⟨H', -, hH'⟩ := h
  have h1 := Set.ext_iff.1 hH' (ω, ω')
  have h2 := Set.ext_iff.1 hH' (ω', ω')
  simp only [Set.mem_preimage, interval1_splice_self] at h1 h2
  rw [← h1, ← h2]


omit [Fintype ι] in
/-- A seed at a node `≤ k` is measurable for the past at `k`. -/
private theorem interval1_seed_past {k : ℕ} (j : Fin (n + 1)) (hj : (j : ℕ) ≤ k) :
    Measurable[gridPast k] (fun ω : GridSpace ι n Ωs => ω.1 j) :=
  Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le j hj le_rfl))

omit [Fintype ι] in
/-- A draw at a node `< k` is measurable for the past at `k`. -/
private theorem interval1_draw_past {k : ℕ} (j : Fin n) (hj : (j : ℕ) < k) :
    Measurable[gridPast k] (fun ω : GridSpace ι n Ωs => ω.2.1 j) :=
  Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl))

omit [Fintype ι] in
/-- A seed at a node `> k` is measurable for the future after `k`. -/
private theorem interval1_seed_future {k : ℕ} (j : Fin (n + 1)) (hj : k < (j : ℕ)) :
    Measurable[gridFuture k] (fun ω : GridSpace ι n Ωs => ω.1 j) :=
  Measurable.of_comap_le
    (le_sup_of_le_left (le_sup_of_le_left (le_iSup₂_of_le j hj le_rfl)))

omit [Fintype ι] in
/-- A draw at a node `≥ k` is measurable for the future after `k`. -/
private theorem interval1_draw_future {k : ℕ} (j : Fin n) (hj : k ≤ (j : ℕ)) :
    Measurable[gridFuture k] (fun ω : GridSpace ι n Ωs => ω.2.1 j) :=
  Measurable.of_comap_le
    (le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)))

omit [Fintype ι] in
/-- The final coordinate is measurable for the future after `k`. -/
private theorem interval1_final_future {k : ℕ} :
    Measurable[gridFuture k] (fun ω : GridSpace ι n Ωs => ω.2.2) :=
  Measurable.of_comap_le le_sup_right

omit [Fintype ι] in
/-- The future `σ`-algebra is contained in the product `σ`-algebra. -/
private theorem interval1_future_le (k : ℕ) :
    gridFuture (ι := ι) (n := n) (Ωs := Ωs) k ≤
      (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) := by
  refine sup_le (sup_le (iSup₂_le fun j _ => ?_) (iSup₂_le fun j _ => ?_)) ?_
  · exact ((measurable_pi_apply j).comp measurable_fst).comap_le
  · exact ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).comap_le
  · exact (measurable_snd.comp measurable_snd).comap_le

omit [Fintype ι] in
/-- The product `σ`-algebra is generated by the past and the future at `k`. -/
private theorem interval1_top_le (k : ℕ) :
    (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) ≤
      gridPast (ι := ι) (n := n) (Ωs := Ωs) k ⊔ gridFuture k := by
  have h : Measurable[gridPast (ι := ι) (n := n) (Ωs := Ωs) k ⊔ gridFuture k]
      (id : GridSpace ι n Ωs → GridSpace ι n Ωs) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · refine (@measurable_pi_iff _ _ _ (gridPast (ι := ι) (n := n) (Ωs := Ωs) k ⊔ gridFuture k)
        _ _).2 fun j => ?_
      by_cases hj : (j : ℕ) ≤ k
      · exact (interval1_seed_past j hj).mono le_sup_left le_rfl
      · exact (interval1_seed_future j (not_le.1 hj)).mono le_sup_right le_rfl
    · refine (@measurable_pi_iff _ _ _ (gridPast (ι := ι) (n := n) (Ωs := Ωs) k ⊔ gridFuture k)
        _ _).2 fun j => ?_
      by_cases hj : (j : ℕ) < k
      · exact (interval1_draw_past j hj).mono le_sup_left le_rfl
      · exact (interval1_draw_future j (not_lt.1 hj)).mono le_sup_right le_rfl
    · exact interval1_final_future.mono le_sup_right le_rfl
  exact fun s hs => h hs


/-- The splice of two independent samples has the law of one sample. -/
private theorem interval1_splice_map (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : ℕ) :
    ((gridMeasure (ι := ι) P).prod (gridMeasure (ι := ι) P)).map
        (fun p => interval1_splice k p.1 p.2) = gridMeasure P := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hmeas := interval1_splice_measurable (ι := ι) (n := n) (Ωs := Ωs) k
  refine ext_of_generate_finite
    {s | ∃ G H, MeasurableSet[gridPast k] G ∧ MeasurableSet[gridFuture k] H ∧ s = G ∩ H}
    ?_ ?_ ?_ ?_
  · refine le_antisymm ?_ ?_
    · refine (interval1_top_le k).trans (sup_le ?_ ?_)
      · exact fun G hG => MeasurableSpace.measurableSet_generateFrom
          ⟨G, Set.univ, hG, MeasurableSet.univ, (Set.inter_univ G).symm⟩
      · exact fun H hH => MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, H, MeasurableSet.univ, hH, (Set.univ_inter H).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨G, H, hG, hH, rfl⟩
      exact ((gridPast_le k) _ hG).inter ((interval1_future_le k) _ hH)
  · rintro _ ⟨G₁, H₁, hG₁, hH₁, rfl⟩ _ ⟨G₂, H₂, hG₂, hH₂, rfl⟩ -
    exact ⟨G₁ ∩ G₂, H₁ ∩ H₂, hG₁.inter hG₂, hH₁.inter hH₂, by
      ext ω; simp only [Set.mem_inter_iff]; tauto⟩
  · rintro _ ⟨G, H, hG, hH, rfl⟩
    have hGm : MeasurableSet G := gridPast_le k _ hG
    have hHm : MeasurableSet H := interval1_future_le k _ hH
    rw [Measure.map_apply hmeas (hGm.inter hHm)]
    have hpre : (fun p : GridSpace ι n Ωs × GridSpace ι n Ωs => interval1_splice k p.1 p.2) ⁻¹'
        (G ∩ H) = G ×ˢ H := by
      ext ⟨ω, ω'⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
        interval1_splice_mem_past hG, interval1_splice_mem_future hH]
    rw [hpre, Measure.prod_prod]
    exact ((Indep_iff _ _ _).1 (gridFuture_indep P k) G H hG hH).symm
  · rw [Measure.map_apply hmeas MeasurableSet.univ]
    simp


omit [Fintype ι] in
/-- Splicing with a fixed second sample is measurable for the past at `k`. -/
private theorem interval1_splice_const_measurable (k : ℕ) (ω₀ : GridSpace ι n Ωs) :
    Measurable[gridPast k] (fun ω : GridSpace ι n Ωs => interval1_splice k ω ω₀) := by
  unfold interval1_splice
  refine @Measurable.prodMk _ (gridPast (ι := ι) (n := n) (Ωs := Ωs) k) _ _ _ _ _ _ ?_
    (@Measurable.prodMk _ (gridPast (ι := ι) (n := n) (Ωs := Ωs) k) _ _ _ _ _ _ ?_
      (@measurable_const _ _ _ (gridPast (ι := ι) (n := n) (Ωs := Ωs) k) _))
  · refine (@measurable_pi_iff _ _ _ (gridPast (ι := ι) (n := n) (Ωs := Ωs) k) _ _).2
      fun j => ?_
    by_cases hj : (j : ℕ) ≤ k
    · simp only [hj, ↓reduceIte]
      exact interval1_seed_past j hj
    · simp only [hj, ↓reduceIte]
      exact @measurable_const _ _ _ (gridPast (ι := ι) (n := n) (Ωs := Ωs) k) _
  · refine (@measurable_pi_iff _ _ _ (gridPast (ι := ι) (n := n) (Ωs := Ωs) k) _ _).2
      fun j => ?_
    by_cases hj : (j : ℕ) < k
    · simp only [hj, ↓reduceIte]
      exact interval1_draw_past j hj
    · simp only [hj, ↓reduceIte]
      exact @measurable_const _ _ _ (gridPast (ι := ι) (n := n) (Ωs := Ωs) k) _

/-- A set determined by the past at node `k` has a measurable hull for the past with no larger
measure: the future after `k` is independent of the past. -/
private theorem interval1_hull (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k : ℕ)
    (N : Set (GridSpace ι n Ωs)) (hN : ∀ ω ω' : GridSpace ι n Ωs, interval1_agree k ω ω' →
      ω ∈ N → ω' ∈ N) :
    ∃ N' : Set (GridSpace ι n Ωs), MeasurableSet[gridPast k] N' ∧ N ⊆ N' ∧
      gridMeasure P N' ≤ gridMeasure P N := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  set μ : Measure (GridSpace ι n Ωs) := gridMeasure P with hμ
  have hmeas := interval1_splice_measurable (ι := ι) (n := n) (Ωs := Ωs) k
  obtain ⟨C, hNC, hCm, hCμ⟩ := exists_measurable_superset μ N
  obtain ⟨ω₀⟩ : Nonempty (GridSpace ι n Ωs) := by
    obtain ⟨ω, -⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
    exact ⟨ω⟩
  set f : GridSpace ι n Ωs → ℝ≥0∞ := fun ω => μ {ω' | interval1_splice k ω ω' ∈ C} with hf
  have hT : MeasurableSet ((fun p : GridSpace ι n Ωs × GridSpace ι n Ωs =>
      interval1_splice k p.1 p.2) ⁻¹' C) := hmeas hCm
  have hfm : Measurable f := measurable_measure_prodMk_left hT
  have hint : ∫⁻ ω, f ω ∂μ = μ C := by
    have hmap : (μ.prod μ).map (fun p : GridSpace ι n Ωs × GridSpace ι n Ωs =>
        interval1_splice k p.1 p.2) = μ := interval1_splice_map P k
    conv_rhs => rw [← hmap, Measure.map_apply hmeas hCm, Measure.prod_apply hT]
    rfl
  have hfp : Measurable[gridPast k] f := by
    have hcomp : f = f ∘ (fun ω => interval1_splice k ω ω₀) := by
      funext ω
      simp only [hf, Function.comp, interval1_splice_splice]
    rw [hcomp]
    exact hfm.comp (interval1_splice_const_measurable k ω₀)
  have hĈ : MeasurableSet[gridPast k] {ω | f ω = 1} := hfp (measurableSet_singleton 1)
  refine ⟨{ω | f ω = 1}, hĈ, ?_, ?_⟩
  · intro ω hω
    have hall : {ω' | interval1_splice k ω ω' ∈ C} = Set.univ := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hNC (hN ω _ (interval1_splice_agree k ω ω') hω)
    change f ω = 1
    simp only [hf, hall, measure_univ]
  · calc μ {ω | f ω = 1} = ∫⁻ ω, {ω | f ω = 1}.indicator 1 ω ∂μ :=
          (lintegral_indicator_one (gridPast_le k _ hĈ)).symm
      _ ≤ ∫⁻ ω, f ω ∂μ := by
          refine lintegral_mono fun ω => ?_
          by_cases h : f ω = 1
          · simp [h]
          · simp [h]
      _ = μ N := by rw [hint, hCμ]


omit [Fintype ι] in
/-- A past event is shared by samples that agree on the past. -/
private theorem interval1_past_mem {k : ℕ} {G : Set (GridSpace ι n Ωs)}
    (hG : MeasurableSet[gridPast k] G) {ω ω' : GridSpace ι n Ωs} (h : interval1_agree k ω ω')
    (hω : ω ∈ G) : ω' ∈ G := by
  have h1 := (interval1_splice_mem_past hG ω ω).2 hω
  rw [interval1_splice_congr h ω] at h1
  exact (interval1_splice_mem_past hG ω' ω).1 h1

/-- An event of the past at node `k` that avoids a set determined by the past, up to the bound
of its measure. -/
private theorem interval1_event (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k : ℕ)
    (A₀ bad : Set (GridSpace ι n Ωs)) (hA₀ : MeasurableSet[gridPast k] A₀)
    (hbad : ∀ ω ω' : GridSpace ι n Ωs, interval1_agree k ω ω' → ω ∈ A₀ → ω ∈ bad → ω' ∈ bad)
    (b₁ b₂ : ℝ≥0∞) (h₁ : gridMeasure P A₀ᶜ ≤ b₁) (h₂ : gridMeasure P (A₀ ∩ bad) ≤ b₂) :
    ∃ A : Set (GridSpace ι n Ωs), MeasurableSet[gridPast k] A ∧
      gridMeasure P Aᶜ ≤ b₁ + b₂ ∧ A ⊆ A₀ ∧ ∀ ω ∈ A, ω ∉ bad := by
  obtain ⟨N', hN', hNN', hμ⟩ := interval1_hull P k (A₀ᶜ ∪ (A₀ ∩ bad)) (by
    intro ω ω' h hω
    by_cases hA : ω ∈ A₀
    · have hA' : ω' ∈ A₀ := interval1_past_mem hA₀ h hA
      rcases hω with hω | hω
      · exact absurd hA hω
      · exact Or.inr ⟨hA', hbad ω ω' h hA hω.2⟩
    · left
      intro hA'
      exact hA (interval1_past_mem hA₀ (by
        refine ⟨fun j hj => (h.1 j hj).symm, fun j hj => (h.2 j hj).symm⟩) hA'))
  refine ⟨N'ᶜ, hN'.compl, ?_, ?_, ?_⟩
  · rw [compl_compl]
    refine hμ.trans ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  · intro ω hω
    by_contra hA
    exact hω (hNN' (Or.inl hA))
  · intro ω hω hb
    by_cases hA : ω ∈ A₀
    · exact hω (hNN' (Or.inr ⟨hA, hb⟩))
    · exact hω (hNN' (Or.inl hA))

end Hull

section Frozen

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}

/-- The frozen sequence depends only on the initial value and the draws used so far. -/
private theorem interval1_frozen_congr (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) (x : ℝ)
    (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ) {ω ω' : GridSpace ι n Ωs} (hz : z₀ ω = z₀ ω')
    (m : ℕ) (hd : ∀ i < m, drawAt ω (k₀ + i) = drawAt ω' (k₀ + i)) :
    frozenSeq g γ guard x k₀ z₀ ω m = frozenSeq g γ guard x k₀ z₀ ω' m := by
  induction m with
  | zero => simp [frozenSeq, hz]
  | succ m ih =>
    have h1 := ih fun i hi => hd i (Nat.lt_succ_of_lt hi)
    have h2 := hd m (Nat.lt_succ_self m)
    have hcond : ((frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
        (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x) ↔
        ((frozenSeq g γ guard x k₀ z₀ ω' m).1 = true ∧
        (frozenSeq g γ guard x k₀ z₀ ω' m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω' (k₀ + m) y| ≤ x) := by rw [h1, h2]
    simp only [frozenSeq]
    by_cases hc : (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
        (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x
    · rw [ite_eq_left hc, ite_eq_left (hcond.1 hc), h1, h2]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.2 h)), h1]

/-- While the frozen sequence is alive, its value is the initial value plus the scaled
draws. -/
private theorem interval1_frozen_alive (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) (x : ℝ)
    (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : (frozenSeq g γ guard x k₀ z₀ ω m).1 = true) :
    (frozenSeq g γ guard x k₀ z₀ ω m).2 = z₀ ω +
      ∑ i ∈ Finset.range m, Real.sqrt (g.stepVarN γ (k₀ + i)) • drawAt ω (k₀ + i) := by
  induction m with
  | zero => simp [frozenSeq]
  | succ m ih =>
    simp only [frozenSeq] at h ⊢
    by_cases hc : (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
        (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x
    · rw [ite_eq_left hc]
      rw [ih hc.1, Finset.sum_range_succ, add_assoc]
    · rw [ite_eq_right hc] at h
      exact absurd h (by simp)

end Frozen

section Native

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- The increment of the sampled grid walk between two nodes is the sum of the scaled
draws. -/
private theorem interval1_gridZ_sub {n : ℕ} {Ωs : Fin (n + 1) → Type} (g : GridNodes n) (γ : ℝ)
    (ω : GridSpace (Site L) n Ωs) {k₀ k₁ : ℕ} (h : k₀ ≤ k₁) :
    ctGridZ g γ ω k₁ - ctGridZ g γ ω k₀ =
      ∑ i ∈ Finset.range (k₁ - k₀), Real.sqrt (g.stepVarN γ (k₀ + i)) • drawAt ω (k₀ + i) := by
  funext x
  simp only [ctGridZ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_range_add_sum_Ico _ h, Finset.sum_Ico_eq_sum_range]
  ring

/-- The entries of `Ĥ = Adj + diag v` on the torus. -/
private theorem interval1_torusHam_apply (v : Site L → ℝ) (x y : Site L) :
    torusHam L v x y = (if y = x + (1, 0) then 1 else 0) + (if y = x - (1, 0) then 1 else 0) +
      (if y = x + (0, 1) then 1 else 0) + (if y = x - (0, 1) then 1 else 0) +
      (if x = y then v x else 0) := by
  simp [torusHam, hopping, apply_ite Complex.re, Matrix.diagonal_apply]

/-- The torus Hamiltonian matrix is symmetric. -/
private theorem interval1_torusHam_symm (v : Site L → ℝ) (x y : Site L) :
    torusHam L v x y = torusHam L v y x := by
  rw [interval1_torusHam_apply, interval1_torusHam_apply]
  have key : ∀ a b e : Site L, (a = b + e) ↔ (b = a - e) := fun a b e => by
    constructor <;> (rintro rfl; simp)
  have key' : ∀ a b e : Site L, (a = b - e) ↔ (b = a + e) := fun a b e => by
    constructor <;> (rintro rfl; simp)
  simp only [key x y (1, 0), key' x y (1, 0), key x y (0, 1), key' x y (0, 1)]
  have hd : (if y = x then v y else 0) = (if x = y then v x else 0) := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hd]
  ring

/-- Entries of the native evolution matrix `ctNative`. -/
private theorem interval1_ctNative_apply (Y E : ℝ) (v : Site L → ℝ) (x z : Site L) :
    ctNative Y E v x z =
      ((Y * (torusHam L v x z - if x = z then E else 0) : ℝ) : ℂ) := by
  by_cases h : x = z
  · subst h
    simp [ctNative]
  · simp [ctNative, h]

/-- The Schur test for a symmetric matrix: row sums at most `s` give operator norm at most `s`. -/
private theorem interval1_schur {M : Matrix (Site L) (Site L) ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hMs : ∀ x a, M x a = M a x) (hrow : ∀ x, ∑ a, ‖M x a‖ ≤ s) : OpNormLe M s := by
  intro x
  have hpt : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ s * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 := by
    intro a
    have h1 : ‖(M *ᵥ x) a‖ ≤ ∑ c, ‖M a c‖ * ‖x c‖ := by
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    have h2 : (∑ c, ‖M a c‖ * ‖x c‖) ^ 2 ≤ (∑ c, ‖M a c‖) * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => Real.sqrt ‖M a c‖)
        (fun c => Real.sqrt ‖M a c‖ * ‖x c‖)
      have e1 : ∀ c, Real.sqrt ‖M a c‖ * (Real.sqrt ‖M a c‖ * ‖x c‖) = ‖M a c‖ * ‖x c‖ := by
        intro c
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have e2 : ∀ c, Real.sqrt ‖M a c‖ ^ 2 = ‖M a c‖ := fun c =>
        Real.sq_sqrt (norm_nonneg _)
      have e3 : ∀ c, (Real.sqrt ‖M a c‖ * ‖x c‖) ^ 2 = ‖M a c‖ * ‖x c‖ ^ 2 := by
        intro c
        rw [mul_pow, e2]
      simpa only [e1, e2, e3] using this
    calc ‖(M *ᵥ x) a‖ ^ 2 ≤ (∑ c, ‖M a c‖ * ‖x c‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ c, ‖M a c‖) * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 := h2
      _ ≤ s * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow a) (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (norm_nonneg _) (sq_nonneg _))
  calc ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ∑ a, s * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = s * ∑ c, ‖x c‖ ^ 2 * ∑ a, ‖M a c‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ s * ∑ c, ‖x c‖ ^ 2 * s := by
        gcongr with c _
        have : ∑ a, ‖M a c‖ = ∑ a, ‖M c a‖ := Finset.sum_congr rfl fun a _ => by rw [hMs a c]
        rw [this]
        exact hrow c
    _ = s ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
        rw [← Finset.sum_mul]
        ring

/-- The row sums of the moduli of the entries of `H⁰ = Y(Ĥ − E)`. -/
private theorem interval1_ctNative_row (Y E : ℝ) (hY : 0 ≤ Y) (v : Site L → ℝ) (x : Site L) :
    ∑ z, ‖ctNative Y E v x z‖ ≤ Y * (4 + |E| + |v x|) := by
  obtain ⟨a, ha⟩ : ∃ a : Site L → ℝ, a = fun z => (if z = x + (1, 0) then 1 else 0) +
    (if z = x - (1, 0) then 1 else 0) + (if z = x + (0, 1) then 1 else 0) +
    (if z = x - (0, 1) then (1 : ℝ) else 0) := ⟨_, rfl⟩
  have ha0 : ∀ z, 0 ≤ a z := fun z => by
    rw [ha]
    dsimp only
    split_ifs <;> norm_num
  have hkey : ∀ z, torusHam L v x z = a z + (if x = z then v x else 0) := fun z => by
    rw [interval1_torusHam_apply, ha]
  have hpt : ∀ z, ‖ctNative Y E v x z‖ ≤ Y * (a z + if x = z then |v x| + |E| else 0) := by
    intro z
    rw [interval1_ctNative_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hY, hkey]
    refine mul_le_mul_of_nonneg_left ?_ hY
    have h0 := ha0 z
    by_cases h : x = z
    · simp only [h, ite_true]
      refine abs_le.2 ⟨?_, ?_⟩ <;>
        linarith [le_abs_self (v z), neg_abs_le (v z), le_abs_self E, neg_abs_le E]
    · simp only [h, ite_false, add_zero, sub_zero]
      rw [abs_of_nonneg h0]
  have hsum : ∑ z, a z = 4 := by
    rw [ha]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  calc ∑ z, ‖ctNative Y E v x z‖ ≤ ∑ z, Y * (a z + if x = z then |v x| + |E| else 0) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = Y * (4 + (|v x| + |E|)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum]
        simp
    _ = Y * (4 + |E| + |v x|) := by ring

/-- A bounded potential on the coordinate box gives a bounded native evolution
matrix: `‖ctNative‖ ≤ Y (8 + t)`. -/
private theorem interval1_ctNative_opNorm (Y E t : ℝ) (hY : 0 ≤ Y) (hE : |E| ≤ 4) (ht : 0 ≤ t)
    (v : Site L → ℝ) (hv : ∀ x, |v x| ≤ t) : OpNormLe (ctNative Y E v) (Y * (8 + t)) := by
  refine interval1_schur (by positivity) (fun x a => ?_) (fun x => ?_)
  · rw [interval1_ctNative_apply, interval1_ctNative_apply, interval1_torusHam_symm v x a]
    by_cases h : x = a
    · subst h; rfl
    · simp [h, Ne.symm h]
  · refine (interval1_ctNative_row Y E hY v x).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hY
    linarith [hv x]

/-- The native evolution matrix is real symmetric. -/
private theorem interval1_ctNative_realSym (Y E : ℝ) (v : Site L → ℝ) :
    RealSym (ctNative Y E v) := by
  refine ⟨Matrix.IsHermitian.ext fun x z => ?_, fun x z => ?_⟩
  · rw [interval1_ctNative_apply, interval1_ctNative_apply, Complex.star_def,
      Complex.conj_ofReal, interval1_torusHam_symm v x z]
    by_cases h : x = z
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [interval1_ctNative_apply, Complex.ofReal_im]

end Native

section Tail

/-- The two-sided Gaussian tail: a centred Gaussian of variance `v ≤ V` exceeds `t ≥ 0` in
absolute value with probability at most `2e^{−t²/(2V)}`. -/
private theorem interval1_gauss_tail (v : NNReal) (V t : ℝ) (hv : (v : ℝ) ≤ V)
    (ht : 0 ≤ t) :
    gaussianReal 0 v {y | t < |y|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * V)))) := by
  rcases eq_or_ne v 0 with h0 | h0
  · subst h0
    rw [gaussianReal_zero_var, Measure.dirac_apply,
      Set.indicator_of_notMem (by simpa using ht)]
    simp
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.coe_nonneg (Ne.symm (by exact_mod_cast h0))
  set μ := gaussianReal 0 v with hμ
  have hmgf : ∀ a, mgf id μ a = Real.exp (v * a ^ 2 / 2) := by
    intro a
    rw [hμ, mgf_id_gaussianReal]
    simp only [zero_mul, zero_add]
  have ha : 0 ≤ t / v := div_nonneg ht hvpos.le
  have hexp : Real.exp (-(t / v) * t) * Real.exp (v * (t / v) ^ 2 / 2) =
      Real.exp (-(t ^ 2 / (2 * v))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hexp' : Real.exp (- -(t / v) * -t) * Real.exp (v * (-(t / v)) ^ 2 / 2) =
      Real.exp (-(t ^ 2 / (2 * v))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hup : μ.real {y | t ≤ id y} ≤ Real.exp (-(t ^ 2 / (2 * v))) := by
    refine (measure_ge_le_exp_mul_mgf (X := id) (μ := μ) t ha
      (integrable_exp_mul_gaussianReal (t / v))).trans_eq ?_
    rw [hmgf, hexp]
  have hlo : μ.real {y | id y ≤ -t} ≤ Real.exp (-(t ^ 2 / (2 * v))) := by
    refine (measure_le_le_exp_mul_mgf (X := id) (μ := μ) (t := -(t / v)) (-t)
      (neg_nonpos.2 ha) (integrable_exp_mul_gaussianReal (-(t / v)))).trans_eq ?_
    rw [hmgf, hexp']
  have hsub : {y : ℝ | t < |y|} ⊆ {y | t ≤ id y} ∪ {y | id y ≤ -t} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, id, Set.mem_union] at hy ⊢
    rcases le_or_gt 0 y with h | h
    · left
      rw [abs_of_nonneg h] at hy
      linarith
    · right
      rw [abs_of_neg h] at hy
      linarith
  have hmono : Real.exp (-(t ^ 2 / (2 * v))) ≤ Real.exp (-(t ^ 2 / (2 * V))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  have he : 0 ≤ Real.exp (-(t ^ 2 / (2 * v))) := (Real.exp_pos _).le
  calc μ {y | t < |y|} ≤ μ ({y | t ≤ id y} ∪ {y | id y ≤ -t}) := measure_mono hsub
    _ ≤ μ {y | t ≤ id y} + μ {y | id y ≤ -t} := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {y | t ≤ id y}) + ENNReal.ofReal (μ.real {y | id y ≤ -t}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) +
          ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) :=
        add_le_add (ENNReal.ofReal_le_ofReal hup) (ENNReal.ofReal_le_ofReal hlo)
    _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * v)))) := by
        rw [← ENNReal.ofReal_add he he]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)


/-- Union bound for the coordinate box under a product Gaussian of variance at most `V`. -/
private theorem interval1_box_tail {κ : Type*} [Fintype κ] (v : NNReal) (V t : ℝ) (hv : (v : ℝ) ≤ V)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ => gaussianReal 0 v) {x | ¬ ∀ i, |x i| ≤ t} ≤
      ENNReal.ofReal (2 * (Fintype.card κ : ℝ) * Real.exp (-(t ^ 2 / (2 * V)))) := by
  set μ := gaussianReal 0 v with hμ
  have hset : {x : κ → ℝ | ¬ ∀ i, |x i| ≤ t} =
      ⋃ i, (Function.eval i) ⁻¹' {y : ℝ | t < |y|} := by
    ext x
    simp [not_forall, not_le]
  have hA : MeasurableSet {y : ℝ | t < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hi : ∀ i : κ, (Measure.pi fun _ : κ => μ) ((Function.eval i) ⁻¹'
      {y : ℝ | t < |y|}) = μ {y | t < |y|} :=
    fun i => (measurePreserving_eval (fun _ => μ) i).measure_preimage hA.nullMeasurableSet
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show (2 : ℝ) * (Fintype.card κ : ℝ) * Real.exp (-(t ^ 2 / (2 * V))) =
      (Fintype.card κ : ℝ) * (2 * Real.exp (-(t ^ 2 / (2 * V)))) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  exact interval1_gauss_tail v V t hv ht

end Tail

section Entrance

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- Arc comparability is monotone in the two constants. -/
private theorem interval1_arc_mono {k : ℕ} (cz : ZMod L → Fin k) {κm κp κm' κp' ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : κm' ≤ κm) (h2 : κp ≤ κp') (h : ArcComparable cz κm κp ℓ) :
    ArcComparable cz κm' κp' ℓ := fun i => by
  obtain ⟨a, len, h0, hl, hm, hlo, hhi⟩ := h i
  refine ⟨a, len, h0, hl, hm, ?_, ?_⟩
  · rcases hlo with h | h
    · exact Or.inl (le_trans (mul_le_mul_of_nonneg_right h1 hℓ) h)
    · exact Or.inr h
  · exact hhi.trans (mul_le_mul_of_nonneg_right h2 hℓ)

omit [NeZero L] in
/-- Comparability at `ℓ` is monotone in the constants: smaller `κ₋` and larger `κ₊` keep it. -/
private theorem interval1_comparable_mono (G : CellGrid L) {κm κp κm' κp' ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : κm' ≤ κm) (h2 : κp ≤ κp') (hG : G.Comparable κm κp ℓ) : G.Comparable κm' κp' ℓ :=
  ⟨interval1_arc_mono _ hℓ h1 h2 hG.1, interval1_arc_mono _ hℓ h1 h2 hG.2⟩

/-- The low entrance hypothesis is monotone in the two grid constants. -/
private theorem interval1_entranceLow_mono {d : RespData L} {i qin εi Kf Cm ym : ℝ} {m : ℂ}
    {ρ₀ e b B κm κp κm' κp' : ℝ} {G : CellGrid L} {low : Finset ℕ} {K : ℕ → ℝ}
    (h : EntranceLow d i qin εi Kf Cm ym m ρ₀ e b B κm κp G low K) (h1 : κm' ≤ κm)
    (h2 : κp ≤ κp') : EntranceLow d i qin εi Kf Cm ym m ρ₀ e b B κm' κp' G low K := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  refine ⟨g1, g2, g3, ?_, g5, g6⟩
  exact interval1_comparable_mono G (by unfold ellOf; positivity) h1 h2 g4

end Entrance

section Misc

variable {L : ℕ} [NeZero L]

/-- `gridTime` agrees with the node time on `Fin (n + 1)`. -/
private theorem interval1_gridTime_fin {n : ℕ} (g : GridNodes n) (k : Fin (n + 1)) :
    gridTime g (k : ℕ) = g.time k := by
  unfold gridTime
  congr 1
  exact Fin.ext (min_eq_left (Nat.lt_succ_iff.1 k.isLt))

/-- The operator-norm bound is monotone in the bound. -/
private theorem interval1_opNorm_mono {M : Matrix (Site L) (Site L) ℂ} {s s' : ℝ} (h : OpNormLe M s)
    (hs : 0 ≤ s) (hss : s ≤ s') : OpNormLe M s' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hss 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The zero matrix has operator norm `0`. -/
private theorem interval1_opNorm_zero {s : ℝ} :
    OpNormLe (0 : Matrix (Site L) (Site L) ℂ) s := fun x => by
  simp only [Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero]
  positivity

omit [NeZero L] in
/-- The zero matrix is real symmetric. -/
private theorem interval1_realSym_zero : RealSym (0 : Matrix (Site L) (Site L) ℂ) :=
  ⟨Matrix.isHermitian_zero, fun x z => by simp⟩

/-- `ContGood` is monotone in the field-envelope bound. -/
private theorem interval1_contGood_mono {d : RespData L} {q ρ₀ ef bf Bf mlo mhi Chigh env env' : ℝ}
    {m : ℂ} {G : CellGrid L} {low : Finset ℕ} {Klow : ℕ → ℝ} {k : ℕ}
    (h : ContGood d q m ρ₀ ef bf Bf mlo mhi G low Klow k Chigh env) (hle : env ≤ env') :
    ContGood d q m ρ₀ ef bf Bf mlo mhi G low Klow k Chigh env' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun a => (h9 a).trans hle⟩

/-- The marginal of the grid measure at a seed is the seed law. -/
private theorem interval1_marginal {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k : Fin (n + 1))
    {B : Set (Ωs k)} (hB : MeasurableSet B) :
    gridMeasure (ι := Site L) P {ω | ω.1 k ∈ B} = P k B := by
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have h1 : {ω : GridSpace (Site L) n Ωs | ω.1 k ∈ B} =
      Prod.fst ⁻¹' ((Function.eval k) ⁻¹' B) := rfl
  rw [h1]
  unfold gridMeasure
  rw [(measurePreserving_fst (μ := Measure.pi P)
      (ν := (Measure.pi fun _ : Fin n => stdGauss (Site L)).prod
        (stdGauss (Site L)))).measure_preimage
      ((measurable_pi_apply k hB).nullMeasurableSet),
    (measurePreserving_eval P k).measure_preimage hB.nullMeasurableSet]

/-- The native evolution matrix is a measurable function of the potential. -/
private theorem interval1_measurable_ctNative (Y E : ℝ) :
    Measurable (fun v : Site L → ℝ => ctNative Y E v) := by
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [interval1_ctNative_apply]
  refine Complex.measurable_ofReal.comp ?_
  simp only [interval1_torusHam_apply]
  by_cases h : x = z
  · subst h
    simp only [ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

end Misc

/-- From Proposition 19, the continuation theorem on `[j, i]` with base
`Y(Ĥ_{V_j} − E)`, flow energy `0`, `Z_j = 0`: an event `A ∈ ℱ_{k₁}` of probability
`≥ 1 − 2V_*^{−60} − η_f^{20}` on which the base is bounded by `V_*` and `ContGood` holds at
`(Z_i, i)`, `Z_i = Z_{k₁} − Z_{k₀}`, with field bound `r^{−1/10}`. -/
theorem ct_interval1 (κ : ℝ) (hκ : 0 < κ) (hH : SharpEntryHyp κ) :
    ∃ cκ Cκ : ℝ, 0 < cκ ∧ cκ ≤ Cκ ∧
    ∃ Cm ρ₀ κm κp : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧ 0 < κm ∧ 4 * κm ≤ κp ∧
    ∃ q₁ bf Bf mlo mhi : ℝ, 0 ≤ q₁ ∧ q₁ < 1 ∧ 0 < bf ∧ bf ≤ Bf ∧ 0 < mlo ∧ mlo ≤ mhi ∧
    ∃ Klow : ℕ → ℝ, ∀ kmin : ℕ, ∃ o₁ : ℕ, kmin ≤ o₁ ∧ 600 ≤ o₁ ∧
    ∃ Chigh : ℝ, 0 < Chigh ∧ ∀ ef R : ℝ, 0 < ef → 1 < R →
    ∃ AF₀ : ℝ, ∀ AF : ℝ, AF₀ ≤ AF → ∃ N₀ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ E : ℝ, |E| ≤ 4 - κ / 2 →
    ∃ Y : ℝ, cκ ≤ Y ∧ Y ≤ Cκ * Real.log M ∧ cκ * height M E ≤ Y ∧ Y ≤ Cκ * height M E ∧
    ∃ j : ℝ, R * Real.log M ≤ j ∧ j ≤ Cκ * lastTime M ∧
    ∀ (L : ℕ) [NeZero L], L = hostSide .transmission M →
    ∃ m : ℂ, ‖m‖ ≤ Cm ∧ 1 ≤ m.im ∧
    ∀ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (Gr : ℕ → CellGrid L),
      GridSizes L (Y / trialMass M) g Ng x N₀ AF 60 → k₀ < k₁ →
      g.time k₀ = j → g.time k₁ = markTime M Y →
      g.time (Fin.last n) = obsTime .transmission M Y →
      P k₀ = Measure.pi (fun _ : Site L =>
        gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMass M))) →
      (∀ k, (Gr k).Comparable κm κp (ellAt (1 / (Y / trialMass M)) (gridTime g k))) →
    ∃ A : Set (GridSpace (Site L) n fun _ => Site L → ℝ), MeasurableSet[gridPast k₁] A ∧
      gridMeasure P Aᶜ ≤ ENNReal.ofReal (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ) + etaF M ^ 20) ∧
      ∀ ω ∈ A, OpNormLe (ctNative Y E (ω.1 k₀)) ((L : ℝ) ^ 2) ∧
        (ctGridZ g (Y / trialMass M) ω k₁ - ctGridZ g (Y / trialMass M) ω k₀, markTime M Y) ∈
          rootDomain' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M) ∧
        ContGood (stateData' (ctNative Y E (ω.1 k₀)) 0 (Y / trialMass M)
            (ctGridZ g (Y / trialMass M) ω k₁ - ctGridZ g (Y / trialMass M) ω k₀,
              markTime M Y))
          q₁ m ρ₀ ef bf Bf mlo mhi (Gr k₁) {0, 60} Klow o₁ Chigh
          (markVar M ^ (-(1 / 10 : ℝ))) := by
  obtain ⟨cκ, Cκ, hc0, hcC, qg, Cent, Cm, ρ₀, b, B, κm, κp, hqg0, hqg1, hCent, hρ0, hρ1, hb0,
    hbB, hκm0, hκmp, m₀, hH⟩ := hH
  have hCκ : 0 < Cκ := lt_of_lt_of_le hc0 hcC
  have hKf : 1 ≤ Real.exp Cent := Real.one_le_exp hCent
  obtain ⟨q, J, KV, K40, hqin, hq1, bf, Bf, mlo, mhi, hbf, hbfBf, hmlo, hmlomhi, Klow, hlow⟩ :=
    flow_continuation_low qg Cent (Real.exp Cent) Cm 1 ρ₀ b B 1 (κm / 2) (2 * κp) 1 {0, 60}
      (fun _ => Cent) ⟨hqg0, hqg1⟩ hCent hKf one_pos ⟨hρ0, hρ1⟩ ⟨hb0, hbB⟩ one_pos
      ⟨by positivity, by linarith⟩ ⟨by simp, by simp, by simp⟩ 60 (by norm_num)
  refine ⟨cκ, Cκ, hc0, hcC, Cm, ρ₀, κm / 2, 2 * κp, hρ0, hρ1, by positivity, by linarith,
    q, bf, Bf, mlo, mhi, by linarith, hq1, hbf, hbfBf, hmlo, hmlomhi, Klow, fun kmin => ?_⟩
  obtain ⟨k, hk1, hk2, hklow, hk⟩ := hlow (max kmin m₀)
  refine ⟨k, (le_max_left _ _).trans hk1, hk2, ?_⟩
  obtain ⟨Cm', hCm'⟩ := hH k ((le_max_right _ _).trans hk1)
  obtain ⟨Ac, Chigh, C, Cs, ηin, hAc, hChigh, hCs, hηin, hef⟩ := hk Cm'
  refine ⟨Chigh, hChigh, fun ef R hef0 hR1 => ?_⟩
  obtain ⟨ei, cvol, hei, hei2, hcvol, AF0, hAF⟩ := hef ef hef0
  refine ⟨AF0, fun AF hAF0 => ?_⟩
  obtain ⟨N0, hN0⟩ := hAF AF hAF0
  obtain ⟨M₁, hM₁⟩ := hCm' ei R hei (by linarith)
  have hrows := ct_rows cκ Cκ R 1 ηin 1 cvol 1 C Cs Cent 1 1 q 1 0 1 0 ⟨hc0, hcC⟩
    ⟨one_pos, hR1⟩ ⟨hηin, one_pos⟩ ⟨hcvol, one_pos⟩ hq1 one_pos one_pos
  have hextra : ∀ᶠ M in atTop, 1 ≤ Real.log M ∧ 4 * Cκ * Real.log M ≤ 3 * transP M := by
    have hr : (0 : ℝ) < 1 - 5 / 10 ^ 9 := by norm_num
    have h1 := (isLittleO_log_rpow_atTop hr).def (c := 3 / (4 * Cκ)) (by positivity)
    have h3 := Real.tendsto_log_atTop.eventually_ge_atTop 1
    filter_upwards [h1, h3, eventually_gt_atTop (0 : ℝ)] with M h1 h3 hM
    refine ⟨h3, ?_⟩
    rw [Transmission.transP_eq_rpow hM]
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log M),
      Real.norm_of_nonneg (Real.rpow_nonneg hM.le _)] at h1
    calc 4 * Cκ * Real.log M ≤ 4 * Cκ * (3 / (4 * Cκ) * M ^ (1 - 5 / 10 ^ 9 : ℝ)) := by gcongr
      _ = 3 * M ^ (1 - 5 / 10 ^ 9 : ℝ) := by field_simp
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (((hrows.and hextra).and
    (Transmission.gate_parameters_eventually hc0 hCκ)).and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨N0, max M₁ M₂, fun M hM E hE => ?_⟩
  obtain ⟨Y, hY1, hY2, hY3, hY4, j, hj1, hj2, hL⟩ := hM₁ M ((le_max_left _ _).trans hM) E hE
  refine ⟨Y, hY1, hY2, hY3, hY4, j, hj1, hj2, fun L _ hLeq => ?_⟩
  obtain ⟨⟨⟨hR, hex⟩, hgate⟩, hM0⟩ := hM₂ M ((le_max_right _ _).trans hM)
  obtain ⟨hΛ1, hPΛ⟩ := hex
  obtain ⟨⟨hγ0, hγ1, hγV⟩, ⟨hpv, hp1, hp2⟩, ⟨hj0, hji, hiT, hej⟩, hW1, hW2, ⟨hvol1, hvol2⟩, hfe,
    hfe2, hfe3, hU, hrem, hS4, hC6, hS5, hS6, ⟨hE19, hTi⟩, hP3, hrest⟩ :=
    hR E Y hY1 hY2 hY3 hY4 j hj1 hj2
  obtain ⟨hm1, hm2, hΛP, hK9, hK1, -⟩ := hgate Y hY1 hY2
  obtain ⟨m, G, S, hSm, hSdata, hSμ⟩ := hL L hLeq
  rw [← hLeq] at hp1 hp2 hW1 hW2 hvol1 hvol2 hfe hE19 hP3 hγV
  have hYpos : 0 < Y := lt_of_lt_of_le hc0 hY1
  have hV9 : 9 * transP M ≤ ((L : ℕ) : ℝ) ^ 2 := by
    have h : trialMass M / Y ≤ ((L : ℕ) : ℝ) ^ 2 := by rwa [one_div_div] at hγV
    linarith
  have hV1 : 1 < ((L : ℕ) : ℝ) ^ 2 := by linarith
  have hV12 : 12 * Y ≤ ((L : ℕ) : ℝ) ^ 2 := by linarith
  set V : ℝ := ((L : ℕ) : ℝ) ^ 2 with hVdef
  set t : ℝ := V / Y - 12 with htdef
  have ht0 : 0 ≤ t := by
    rw [htdef, sub_nonneg, le_div_iff₀ hYpos]
    linarith
  have hYt : Y * (8 + t) ≤ V := by
    have : Y * (8 + t) = V - 4 * Y := by
      rw [htdef]
      field_simp
      ring
    linarith
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [Set.compl_empty, measure_univ] at hSμ
    have h1 : V ^ (-60 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hV1 (by norm_num)
    exact absurd hSμ (not_le.2 (ENNReal.ofReal_lt_one.2 h1))
  have hmb : ‖m‖ ≤ Cm ∧ 1 ≤ m.im := by
    obtain ⟨v, hv⟩ := hSne
    obtain ⟨-, hlowE, -⟩ := hSdata v hv
    exact ⟨hlowE.2.2.1.1, hlowE.2.2.1.2.1⟩
  refine ⟨m, hmb.1, hmb.2, fun n g k₀ k₁ Ng x P _ Gr hGS hk01 hg0 hg1 hgn hP0 hGr => ?_⟩
  have hk01' : (k₀ : ℕ) < k₁ := hk01
  have hk1n : (k₁ : ℕ) ≤ n := Nat.lt_succ_iff.1 k₁.isLt
  classical
  obtain ⟨H0, hH0⟩ : ∃ H0 : GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ) →
      Matrix (Site L) (Site L) ℂ, ∀ ω, H0 ω =
        if ∀ y, |ω.1 k₀ y| ≤ t then ctNative Y E (ω.1 k₀) else 0 :=
    ⟨fun ω => if ∀ y, |ω.1 k₀ y| ≤ t then ctNative Y E (ω.1 k₀) else 0, fun _ => rfl⟩
  have hseed : Measurable[gridPast (k₀ : ℕ)]
      (fun ω : GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ) => ω.1 k₀) :=
    interval1_seed_past k₀ le_rfl
  have hboxm : MeasurableSet[gridPast (k₀ : ℕ)]
      {ω : GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ) | ∀ y, |ω.1 k₀ y| ≤ t} := by
    let _ : MeasurableSpace (GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ)) :=
      gridPast (k₀ : ℕ)
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y => measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hseed)) measurable_const
  have hH0m : Measurable[gridPast (k₀ : ℕ)] H0 := by
    let _ : MeasurableSpace (GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ)) :=
      gridPast (k₀ : ℕ)
    have : H0 = fun ω => if ∀ y, |ω.1 k₀ y| ≤ t then ctNative Y E (ω.1 k₀) else 0 :=
      funext hH0
    rw [this]
    exact Measurable.ite hboxm ((interval1_measurable_ctNative Y E).comp hseed) measurable_const
  have hE4 : |E| ≤ 4 := hE.trans (by linarith)
  have hbase : ∀ ω : GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ),
      BaseMat (H0 ω) 1 ((L : ℝ) ^ 2) := by
    intro ω
    rw [hH0 ω]
    by_cases hb : ∀ y, |ω.1 k₀ y| ≤ t
    · rw [ite_eq_left hb]
      refine ⟨interval1_ctNative_realSym Y E _, ?_⟩
      rw [Real.rpow_one]
      exact interval1_opNorm_mono (interval1_ctNative_opNorm Y E t hYpos.le hE4 ht0 _ hb)
        (by positivity) hYt
    · rw [ite_eq_right hb]
      exact ⟨interval1_realSym_zero, by rw [Real.rpow_one]; exact interval1_opNorm_zero⟩
  set A₀ : Set (GridSpace (Site L) n (fun _ : Fin (n + 1) => Site L → ℝ)) :=
    {ω | ω.1 k₀ ∈ S} ∩ {ω | ∀ y, |ω.1 k₀ y| ≤ t} with hA₀
  have hA₀m : MeasurableSet[gridPast (k₀ : ℕ)] A₀ := (hseed hSm).inter hboxm
  have hentr : ∀ ω ∈ A₀, ((fun _ => (0 : Site L → ℝ)) ω, j) ∈
        rootDomain' (H0 ω) 0 (Y / trialMass M) ∧
      EntranceLow (stateData' (H0 ω) 0 (Y / trialMass M) ((fun _ => (0 : Site L → ℝ)) ω, j)) j qg
        Cent (Real.exp Cent) Cm 1 m ρ₀ ei b B (κm / 2) (2 * κp) G {0, 60} (fun _ => Cent) ∧
      EntranceHigh (stateData' (H0 ω) 0 (Y / trialMass M) ((fun _ => (0 : Site L → ℝ)) ω, j))
        k Cm' G := by
    intro ω hω
    obtain ⟨hS', hbox⟩ := hω
    have hbox' : ∀ y, |ω.1 k₀ y| ≤ t := hbox
    rw [hH0 ω, ite_eq_left hbox']
    obtain ⟨hroot, hlowE, hhigh⟩ := hSdata (ω.1 k₀) hS'
    exact ⟨hroot, interval1_entranceLow_mono hlowE (by linarith) (by linarith), hhigh⟩
  have hnT : (k₀ : ℕ) + ((k₁ : ℕ) - k₀) = k₁ := Nat.add_sub_cancel' hk01'.le
  have hF1 := hN0 L n (fun _ => Site L → ℝ) P 0 (Y / trialMass M) g Ng x k₀ ((k₁ : ℕ) - k₀)
    (fun _ => 0) H0 j (markTime M Y) m G (fun i => Gr (k₀ + i)) A₀ hGS (by norm_num)
    hW1 hvol1 (by rw [interval1_gridTime_fin, hg0])
    (by rw [hnT, interval1_gridTime_fin, hg1]) (by rw [hnT]; exact hk1n)
    (by
      have h := interval1_gridTime_fin g (Fin.last n)
      rw [Fin.val_last] at h
      rw [h, hgn]
      exact hW2.2.2.1)
    (fun i => hGr (k₀ + i)) (@measurable_const _ _ _ (gridPast (k₀ : ℕ)) _) hH0m hbase hA₀m hentr
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  have hmpos : 0 < trialMass M := by linarith
  have hvar : ((Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMass M) : NNReal) : ℝ) ≤ 2 / M := by
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have h1 : (1 - Real.exp (-j) / Y) / trialMass M ≤ 1 / trialMass M := by
      refine div_le_div_of_nonneg_right ?_ hmpos.le
      have : 0 ≤ Real.exp (-j) / Y := by positivity
      linarith
    refine h1.trans ?_
    rw [div_le_div_iff₀ hmpos hM0]
    linarith
  have hbm0 : MeasurableSet {y : Site L → ℝ | ∀ i, |y i| ≤ t} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hbm : MeasurableSet {y : Site L → ℝ | ¬ ∀ i, |y i| ≤ t} := hbm0.compl
  have hμ1 : gridMeasure P A₀ᶜ ≤
      ENNReal.ofReal (V ^ (-60 : ℝ)) + ENNReal.ofReal (etaF M ^ 20) := by
    have hsub : A₀ᶜ ⊆ {ω | ω.1 k₀ ∈ Sᶜ} ∪
        {ω | ω.1 k₀ ∈ {v : Site L → ℝ | ¬ ∀ y, |v y| ≤ t}} := by
      intro ω hω
      by_cases hS' : ω.1 k₀ ∈ S
      · exact Or.inr fun hbox => hω ⟨hS', hbox⟩
      · exact Or.inl hS'
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · rw [interval1_marginal P k₀ hSm.compl, hP0]
      exact hSμ
    · rw [interval1_marginal P k₀ hbm, hP0]
      refine (interval1_box_tail _ (2 / M) t hvar ht0).trans (ENNReal.ofReal_le_ofReal ?_)
      have hcard : (Fintype.card (Site L) : ℝ) = V := by
        simp [hVdef, Fintype.card_prod, ZMod.card, sq]
      rw [hcard]
      have : t ^ 2 / (2 * (2 / M)) = M * t ^ 2 / 4 := by
        field_simp
        ring
      rw [this]
      exact hP3
  unfold CondFail at hF1
  obtain ⟨A, hAm, hAμ, hAA₀, hAbad⟩ := interval1_event P k₁ A₀ _
    (gridPast_mono hk01'.le _ hA₀m)
    (by
      intro ω ω' hag hA hb
      obtain ⟨i', hi', hnot⟩ := hb
      refine ⟨i', hi', fun hgood => hnot ?_⟩
      have hseed_eq : ω.1 k₀ = ω'.1 k₀ := hag.1 k₀ hk01'.le
      have hH : H0 ω = H0 ω' := by rw [hH0, hH0, hseed_eq]
      have hfz : ∀ guard : ℕ → Set (Site L → ℝ),
          frozenSeq g (Y / trialMass M) guard x k₀ (fun _ => 0) ω i' =
            frozenSeq g (Y / trialMass M) guard x k₀ (fun _ => 0) ω' i' := by
        intro guard
        refine interval1_frozen_congr g (Y / trialMass M) guard x k₀ (fun _ => 0) (ω := ω)
          (ω' := ω') rfl i' fun i hi => ?_
        have hlt : (k₀ : ℕ) + i < n := lt_of_lt_of_le (by omega) hk1n
        have hi1 : (k₀ : ℕ) + i < k₁ := by omega
        simp only [drawAt, dite_eq_left hlt]
        exact hag.2 ⟨k₀ + i, hlt⟩ hi1
      rw [hH]
      rw [hfz]
      exact hgood)
    _ _ hμ1 (hF1.trans (mul_le_of_le_one_right zero_le prob_le_one))
  have hhalf : (0 : ℝ) ≤ V ^ (-60 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hηnn : (0 : ℝ) ≤ etaF M ^ 20 := pow_nonneg (Real.exp_pos _).le _
  refine ⟨A, hAm, ?_, fun ω hω => ?_⟩
  · refine hAμ.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hhalf hηnn, ← ENNReal.ofReal_add (add_nonneg hhalf hηnn) hhalf]
    congr 1
    ring
  · obtain ⟨hωS, hωbox⟩ := hAA₀ hω
    have hbox' : ∀ y, |ω.1 k₀ y| ≤ t := hωbox
    have hH0ω : H0 ω = ctNative Y E (ω.1 k₀) := by rw [hH0, ite_eq_left hbox']
    have hωbad := hAbad ω hω
    simp only [Set.mem_ofPred_eq] at hωbad
    rw [not_exists] at hωbad
    have hgd := hωbad ((k₁ : ℕ) - k₀)
    rw [not_and, not_not] at hgd
    obtain ⟨halive, hroot, hcg⟩ := hgd le_rfl
    have hz := interval1_frozen_alive g (Y / trialMass M) _ x k₀ (fun _ => 0) ω
      ((k₁ : ℕ) - k₀) halive
    have hsum : (fun _ => (0 : Site L → ℝ)) ω + ∑ i ∈ Finset.range ((k₁ : ℕ) - k₀),
        Real.sqrt (g.stepVarN (Y / trialMass M) (k₀ + i)) • drawAt ω (k₀ + i) =
          ctGridZ g (Y / trialMass M) ω k₁ - ctGridZ g (Y / trialMass M) ω k₀ := by
      rw [← interval1_gridZ_sub g _ ω hk01'.le]
      simp
    rw [hz, hsum] at hroot hcg
    have hgT : gridTime g (k₁ : ℕ) = markTime M Y := by
      rw [interval1_gridTime_fin, hg1]
    rw [hnT, hgT, hH0ω] at hroot hcg
    exact ⟨interval1_opNorm_mono (interval1_ctNative_opNorm Y E t hYpos.le hE4 ht0 _ hbox')
      (by positivity) hYt, hroot, interval1_contGood_mono hcg hfe⟩


end Anderson2D.Native
