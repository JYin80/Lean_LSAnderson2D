module

public import AndersonEdge.Restart.FormSum

/-!
# The local bounds at all nodes of the native field

§22.1 [sub:restart-1]: the maximal form of (22.2) [eq:G28] and (22.3) [eq:G29] over all nodes of the
grid, for the native potential, and the measurability of the event at each node.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Spatial
open AndersonEdge.Annular AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

/-- The set of potentials with the form bound of (22.2) [eq:G28] on `S` is closed. -/
private lemma formMax_form_closed {l : ℕ} [NeZero l] (h : ℝ) (S : Finset (Site l)) (a : ℝ) :
    IsClosed {Z : Site l → ℝ | FormOn h S Z a} := by
  simp only [FormOn, Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun g =>
    isClosed_le (by fun_prop) continuous_const

/-- The form bound of (22.2) [eq:G28] passes to the midpoint of two potentials. -/
private lemma formMax_form_mid {l : ℕ} [NeZero l] {h a : ℝ} {S : Finset (Site l)}
    {X Y Z : Site l → ℝ} (hXYZ : ∀ x, X x + Y x = 2 * Z x) (hX : FormOn h S X a)
    (hY : FormOn h S Y a) : FormOn h S Z a := by
  intro f g
  have e : (∑ x ∈ S, star (f x) * ((X x : ℝ) : ℂ) * g x) +
      (∑ x ∈ S, star (f x) * ((Y x : ℝ) : ℂ) * g x) =
        2 * ∑ x ∈ S, star (f x) * ((Z x : ℝ) : ℂ) * g x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 := congrArg (fun t : ℝ => (t : ℂ)) (hXYZ x)
    push_cast at h2
    linear_combination (star (f x) * g x) * h2
  have h1 := norm_add_le (∑ x ∈ S, star (f x) * ((X x : ℝ) : ℂ) * g x)
    (∑ x ∈ S, star (f x) * ((Y x : ℝ) : ℂ) * g x)
  rw [e, norm_mul, Complex.norm_two] at h1
  linarith [hX f g, hY f g]

/-- The native potential at the node `k` is a measurable function of the past of `k`,
§22.1 [sub:restart-1]. -/
private lemma formMax_measurable_gridX {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs => gridX g γ k ω) := by
  let : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun j _ => ?_
  split_ifs with hj
  · have hd : Measurable fun ω : GridSpace (Site l) n Ωs => ω.2.1 j :=
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl))
    exact ((measurable_pi_apply x).comp hd).const_mul _
  · exact measurable_const

/-- Changing the sign of the Gaussian draws of the steps `j ≥ k` preserves the law of the grid,
the symmetry of the increments of the native field of §22.1 [sub:restart-1]. -/
private lemma formMax_reflect {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : ℕ) :
    MeasurePreserving (fun ω : GridSpace (Site l) n Ωs =>
      (ω.1, (fun j : Fin n => if k ≤ (j : ℕ) then -ω.2.1 j else ω.2.1 j), ω.2.2))
      (gridMeasure P) (gridMeasure P) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by
    unfold stdGauss
    infer_instance
  have hneg : MeasurePreserving (fun w : Site l → ℝ => -w) (stdGauss (Site l))
      (stdGauss (Site l)) := by
    refine measurePreserving_pi _ _ (f := fun _ t => -t) fun _ => ⟨measurable_neg, ?_⟩
    rw [gaussianReal_map_neg, neg_zero]
  have hdraw : MeasurePreserving
      (fun (w : Fin n → Site l → ℝ) (j : Fin n) => if k ≤ (j : ℕ) then -w j else w j)
      (Measure.pi fun _ : Fin n => stdGauss (Site l))
      (Measure.pi fun _ : Fin n => stdGauss (Site l)) := by
    refine measurePreserving_pi _ _
      (f := fun (j : Fin n) (v : Site l → ℝ) => if k ≤ (j : ℕ) then -v else v) fun j => ?_
    split_ifs
    · exact hneg
    · exact MeasurePreserving.id _
  unfold gridMeasure
  exact (MeasurePreserving.id _).prod (hdraw.prod (MeasurePreserving.id _))

/-- Lévy's reflection inequality for the native field: if the complement of `B` is stable under
midpoints, the probability that some node lies in `B` is at most twice the probability that the last
node does. This gives the full time supremum after (22.2) [eq:G28]. -/
private lemma formMax_levy {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (γ : ℝ) {B : Set (Site l → ℝ)} (hB : MeasurableSet B)
    (hmid : ∀ X Y Z : Site l → ℝ, (∀ x, X x + Y x = 2 * Z x) → X ∉ B → Y ∉ B → Z ∉ B) :
    gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n, gridX g γ k ω ∈ B} ≤
      2 * gridMeasure P {ω : GridSpace (Site l) n Ωs | gridX g γ n ω ∈ B} := by
  have hX : ∀ k, Measurable fun ω : GridSpace (Site l) n Ωs => gridX g γ k ω := fun k =>
    (formMax_measurable_gridX g γ k).mono (gridPast_le k) le_rfl
  -- `E k` is the event that `k` is the first node in `B`
  set E : ℕ → Set (GridSpace (Site l) n Ωs) := fun k =>
    {ω | gridX g γ k ω ∈ B ∧ ∀ j < k, gridX g γ j ω ∉ B} with hE
  set F : ℕ → Set (GridSpace (Site l) n Ωs) := fun k => E k ∩ {ω | gridX g γ n ω ∈ B} with hF
  have hEm : ∀ k, MeasurableSet (E k) := fun k => by
    simp only [hE, Set.ofPred_and, Set.ofPred_forall]
    exact (hX k hB).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hX j hB).compl)
  have hFm : ∀ k, MeasurableSet (F k) := fun k => (hEm k).inter (hX n hB)
  have hcover : {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n, gridX g γ k ω ∈ B} ⊆
      ⋃ k ∈ Finset.range (n + 1), E k := by
    classical
    intro ω hω
    obtain ⟨k, hk, hkB⟩ := hω
    have hex : ∃ k, gridX g γ k ω ∈ B := ⟨k, hkB⟩
    refine Set.mem_iUnion₂.2 ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.find_min' hex hkB).trans hk))
  have htwice : ∀ k, gridMeasure P (E k) ≤ 2 * gridMeasure P (F k) := fun k => by
    set R : GridSpace (Site l) n Ωs → GridSpace (Site l) n Ωs := fun ω =>
      (ω.1, (fun j : Fin n => if k ≤ (j : ℕ) then -ω.2.1 j else ω.2.1 j), ω.2.2) with hR
    have hmp : MeasurePreserving R (gridMeasure P) (gridMeasure P) := formMax_reflect P k
    have hsame : ∀ ω, ∀ j ≤ k, gridX g γ j (R ω) = gridX g γ j ω := fun ω j hj => by
      funext x
      unfold gridX
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : (i : ℕ) < j
      · have h2 : ¬ k ≤ (i : ℕ) := by omega
        simp [hR, h1, h2]
      · simp [h1]
    have hsum : ∀ ω x, gridX g γ n ω x + gridX g γ n (R ω) x = 2 * gridX g γ k ω x :=
      fun ω x => by
        unfold gridX
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (i : ℕ) < n := i.isLt
        by_cases h1 : (i : ℕ) < k
        · have h2 : ¬ k ≤ (i : ℕ) := by omega
          simp [hR, hi, h1, h2, two_mul]
        · have h2 : k ≤ (i : ℕ) := by omega
          simp [hR, hi, h1, h2]
    have hsub : E k ⊆ F k ∪ R ⁻¹' F k := fun ω hω => by
      by_cases h1 : gridX g γ n ω ∈ B
      · exact Or.inl ⟨hω, h1⟩
      refine Or.inr ⟨⟨?_, fun j hj => ?_⟩, ?_⟩
      · rw [hsame ω k le_rfl]
        exact hω.1
      · rw [hsame ω j hj.le]
        exact hω.2 j hj
      · by_contra h2
        exact hmid _ _ _ (hsum ω) h1 h2 hω.1
    calc gridMeasure P (E k) ≤ gridMeasure P (F k) + gridMeasure P (R ⁻¹' F k) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = 2 * gridMeasure P (F k) := by
          rw [hmp.measure_preimage (hFm k).nullMeasurableSet, two_mul]
  have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.1.2 i h hi.1.1
    · exact hi.1.2 j h hj.1.1
  calc gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n, gridX g γ k ω ∈ B}
      ≤ ∑ k ∈ Finset.range (n + 1), gridMeasure P (E k) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ k ∈ Finset.range (n + 1), 2 * gridMeasure P (F k) :=
        Finset.sum_le_sum fun k _ => htwice k
    _ = 2 * gridMeasure P (⋃ k ∈ Finset.range (n + 1), F k) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun k _ => hFm k]
    _ ≤ 2 * gridMeasure P {ω : GridSpace (Site l) n Ωs | gridX g γ n ω ∈ B} :=
        mul_le_mul_right (measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)) _

/-- The maximal form of (22.2) [eq:G28] on any set `S` with the exact constant structure: with
`γ#S ≤ V`, the maximum over all nodes of the form norm exceeds `C√q·u√V` with probability at most
`e^{−q}`. No factor for the number of nodes occurs. -/
theorem restart_form_max : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E : ℝ),
    RestartScale l u h E → ∀ (n : ℕ) (g : GridNodes n) (γ : ℝ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (S : Finset (Site l)) (V q : ℝ), 0 < γ → γ * S.card ≤ V → 2 ≤ q →
      gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n,
        ¬ FormOn h S (gridX g γ k ω) (C * Real.sqrt q * u * Real.sqrt V)} ≤
        ENNReal.ofReal (Real.exp (-q)) := by
  obtain ⟨C, hC, H⟩ := restart_form_tail
  refine ⟨C * Real.sqrt 2, by positivity,
    fun l _ u h E hs n g γ Ωs _ P _ S V q hγ hV hq => ?_⟩
  have hu : 0 < u := by linarith [hs.size]
  set a : ℝ := C * Real.sqrt 2 * Real.sqrt q * u * Real.sqrt V with ha
  set B : Set (Site l → ℝ) := {Z | ¬ FormOn h S Z a} with hB
  have hBm : MeasurableSet B := (formMax_form_closed h S a).measurableSet.compl
  have hmid : ∀ X Y Z : Site l → ℝ, (∀ x, X x + Y x = 2 * Z x) → X ∉ B → Y ∉ B → Z ∉ B := by
    intro X Y Z hXYZ hX hY
    simp only [hB, Set.mem_ofPred_eq, not_not] at hX hY ⊢
    exact formMax_form_mid hXYZ hX hY
  -- the last node has independent coordinates of variance `v ≤ γ`
  set v : ℝ := γ - remVar γ (g.time (Fin.last n)) with hv
  have ht : 0 ≤ g.time (Fin.last n) := by
    have h1 := g.strictMono.monotone (Fin.zero_le (Fin.last n))
    rwa [g.time_zero] at h1
  have hv0 : 0 ≤ v := by
    have h1 : Real.exp (-g.time (Fin.last n)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hγ.le
    simp only [hv, remVar]
    linarith
  have hvγ : v ≤ γ := by
    have h1 : 0 ≤ remVar γ (g.time (Fin.last n)) := mul_nonneg hγ.le (Real.exp_pos _).le
    linarith
  have hsum : ∑ _x ∈ S, v ≤ V := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right hvγ (Nat.cast_nonneg _)).trans hV
  have hlaw : gridMeasure P {ω : GridSpace (Site l) n Ωs | gridX g γ n ω ∈ B} =
      fieldLaw (fun _ : Site l => v) B := by
    have h1 := gridX_law (ι := Site l) P g hγ (Fin.last n)
    rw [Fin.val_last] at h1
    have hXn : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g γ n ω :=
      (formMax_measurable_gridX g γ n).mono (gridPast_le n) le_rfl
    rw [fieldLaw, ← hv.symm, ← h1, Measure.map_apply hXn hBm]
    rfl
  have htail := H l u h E hs (fun _ => v) (fun _ => hv0) S V (q + 1) hsum (by linarith)
  have hmono : B ⊆ {Z | ¬ FormOn h S Z (C * Real.sqrt (q + 1) * u * Real.sqrt V)} := by
    intro Z hZ hF
    refine hZ fun f g => (hF f g).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h1 : Real.sqrt (q + 1) ≤ Real.sqrt 2 * Real.sqrt q := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (by linarith)
    calc C * Real.sqrt (q + 1) * u * Real.sqrt V
        ≤ C * (Real.sqrt 2 * Real.sqrt q) * u * Real.sqrt V := by gcongr
      _ = a := by rw [ha]; ring
  calc _ ≤ 2 * gridMeasure P {ω : GridSpace (Site l) n Ωs | gridX g γ n ω ∈ B} :=
        formMax_levy P g γ hBm hmid
    _ ≤ 2 * ENNReal.ofReal (Real.exp (-(q + 1))) := by
        rw [hlaw]
        exact mul_le_mul_right ((measure_mono hmono).trans htail) _
    _ ≤ ENNReal.ofReal (Real.exp (-q)) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc 2 * Real.exp (-(q + 1)) ≤ Real.exp 1 * Real.exp (-(q + 1)) := by gcongr
          _ = Real.exp (-q) := by
            rw [← Real.exp_add]
            ring_nf

/-- (22.2) [eq:G28] and (22.3) [eq:G29] for the native field at all nodes at once: outside
probability `e^{−q}`, `q ≥ u`. With `q = Du` this is the event of §22.3 [sub:restart-5] and of
§24.1. -/
theorem localGood_grid (Cv Cl : ℝ) (hCv : 0 < Cv) (hCl : 0 < Cl) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (u h E q : ℝ), RestartScale l u h E → Real.log l ≤ Cl * u → u ≤ q →
    ∀ (n : ℕ) (g : GridNodes n) (γ : ℝ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)], 0 < γ → γ ≤ Cv * h ^ 2 / u →
      gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n,
        ¬ LocalGood h (C * Real.sqrt (q * u)) 0 (C * (q * u)) (gridX g γ k ω)} ≤
        ENNReal.ofReal (Real.exp (-q)) := by
  obtain ⟨C₀, hC₀, H₀⟩ := restart_form_max
  set D : ℝ := 4 * Cl + 2 with hD
  have hD0 : 0 < D := by linarith
  obtain ⟨C, hC, HC⟩ := formSum_localGood (C₀ * Real.sqrt (D * Cv))
    (mul_pos hC₀ (Real.sqrt_pos.2 (mul_pos hD0 hCv)))
  refine ⟨C, hC, fun l _ u h E q hs hlog hq n g γ Ωs _ P _ hγ hγv => ?_⟩
  have hu1 := hs.size
  have hu : 0 < u := by linarith
  have hq1 : 1 ≤ q := hu1.trans hq
  have hh := hs.mesh.1
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  set bad : Site l × ℕ × ℕ → Set (GridSpace (Site l) n Ωs) := fun p =>
    {ω | ∃ k ≤ n, ¬ FormOn h (latBox p.1 p.2.1 p.2.2) (gridX g γ k ω)
      (C₀ * Real.sqrt (D * Cv) * Real.sqrt (q * u) * (h * max (p.2.1 : ℝ) p.2.2 + 0))} with hbad
  set T : Finset (Site l × ℕ × ℕ) :=
    Finset.univ ×ˢ (Finset.Icc 1 l ×ˢ Finset.Icc 1 l) with hT
  have hsub : {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n,
      ¬ LocalGood h (C * Real.sqrt (q * u)) 0 (C * (q * u)) (gridX g γ k ω)} ⊆
      ⋃ p ∈ T, bad p := by
    rintro ω ⟨k, hk, hZ⟩
    by_contra hnot
    refine hZ (HC l u h E 0 q _ hs le_rfl (Or.inl rfl) hq fun x m₁ m₂ h1 h2 h3 h4 => ?_)
    by_contra hF
    refine hnot (Set.mem_iUnion₂.2 ⟨(x, m₁, m₂), ?_, k, hk, hF⟩)
    simp only [hT, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  have hone : ∀ p ∈ T, gridMeasure P (bad p) ≤ ENNReal.ofReal (Real.exp (-(D * q))) := by
    rintro ⟨x, m₁, m₂⟩ -
    set M : ℝ := max (m₁ : ℝ) m₂ with hM
    have hM0 : 0 ≤ M := le_max_of_le_left (Nat.cast_nonneg _)
    have hbox : ((latBox x m₁ m₂).card : ℝ) ≤ M ^ 2 := by
      have h1 : (latBox x m₁ m₂).card ≤ m₁ * m₂ := by
        unfold latBox
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
      have h2 : ((latBox x m₁ m₂).card : ℝ) ≤ m₁ * m₂ := by exact_mod_cast h1
      refine h2.trans ?_
      rw [sq]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _) hM0
    have hV : γ * (latBox x m₁ m₂).card ≤ Cv * (h * M) ^ 2 / u := by
      refine (mul_le_mul hγv hbox (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      ring
    have h2 : 2 ≤ D * q := by nlinarith
    have h3 := H₀ l u h E hs n g γ Ωs P (latBox x m₁ m₂) (Cv * (h * M) ^ 2 / u) (D * q) hγ hV h2
    have e : C₀ * Real.sqrt (D * q) * u * Real.sqrt (Cv * (h * M) ^ 2 / u) =
        C₀ * Real.sqrt (D * Cv) * Real.sqrt (q * u) * (h * M + 0) := by
      have e1 : u / Real.sqrt u = Real.sqrt u := Real.div_sqrt
      rw [Real.sqrt_div (mul_nonneg hCv.le (sq_nonneg _)), Real.sqrt_mul hCv.le,
        Real.sqrt_sq (mul_nonneg hh.le hM0), Real.sqrt_mul hD0.le, Real.sqrt_mul hD0.le,
        Real.sqrt_mul (by linarith : (0 : ℝ) ≤ q), add_zero]
      calc C₀ * (Real.sqrt D * Real.sqrt q) * u * (Real.sqrt Cv * (h * M) / Real.sqrt u)
          = C₀ * Real.sqrt D * Real.sqrt q * Real.sqrt Cv * (u / Real.sqrt u) * (h * M) := by ring
        _ = C₀ * (Real.sqrt D * Real.sqrt Cv) * (Real.sqrt q * Real.sqrt u) * (h * M) := by
            rw [e1]
            ring
    rw [e] at h3
    exact h3
  have hcard : (T.card : ℝ) = (l : ℝ) ^ 4 := by
    simp only [hT, Finset.card_product, Finset.card_univ, Nat.card_Icc, Fintype.card_prod,
      ZMod.card, add_tsub_cancel_right]
    push_cast
    ring
  have hexp : (T.card : ℝ) * Real.exp (-(D * q)) ≤ Real.exp (-q) := by
    rw [hcard, ← Real.exp_log (pow_pos hl0 4), Real.log_pow, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : Cl * u ≤ Cl * q := mul_le_mul_of_nonneg_left hq hCl.le
    push_cast
    rw [hD]
    linarith
  calc _ ≤ gridMeasure P (⋃ p ∈ T, bad p) := measure_mono hsub
    _ ≤ ∑ p ∈ T, gridMeasure P (bad p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ T, ENNReal.ofReal (Real.exp (-(D * q))) := Finset.sum_le_sum hone
    _ = ENNReal.ofReal (T.card * Real.exp (-(D * q))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hexp

/-- The set of potentials with the bounds (22.2) [eq:G28] and (22.3) [eq:G29] is closed. -/
theorem localGood_closed {l : ℕ} [NeZero l] (h a δ K : ℝ) :
    IsClosed {Z : Site l → ℝ | LocalGood h a δ K Z} := by
  have e : {Z : Site l → ℝ | LocalGood h a δ K Z} =
      (⋂ (x : Site l) (m₁ : ℕ) (m₂ : ℕ) (_ : 1 ≤ m₁) (_ : 1 ≤ m₂) (_ : m₁ ≤ l) (_ : m₂ ≤ l),
        {Z | FormOn h (latBox x m₁ m₂) Z (a * (h * max (m₁ : ℝ) m₂ + δ))}) ∩
        {Z | PotForm (K * h ^ 2) Z} := by
    ext Z
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun H => ⟨H.box, H.full⟩, fun H => ⟨H.1, H.2⟩⟩
  rw [e]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun m₁ => isClosed_iInter fun m₂ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => formMax_form_closed _ _ _
  · simp only [PotForm, Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_le (by fun_prop) continuous_const

end AndersonEdge
