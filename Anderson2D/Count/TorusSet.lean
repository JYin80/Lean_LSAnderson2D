module

public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.Radius

/-!
# The torus counts over an interval

From windows to an interval on tori: the ratio of means and the expected fraction, §2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Anderson2D

section Torus

variable {l : ℕ} [NeZero l]

/-! ### Tallies of a frame -/

/-- A count is nondecreasing in the property counted. -/
private theorem torusSet_tally_mono {p q : Site l → Prop} (h : ∀ j, p j → q j) :
    tally p ≤ tally q := by
  classical
  unfold tally
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj => h j hj)

/-- The tally of a frame lies between `0` and `l ^ 2`. -/
private theorem torusSet_tally_bounds (p : Site l → Prop) :
    0 ≤ tally p ∧ tally p ≤ (l : ℝ) ^ 2 := by
  classical
  refine ⟨Nat.cast_nonneg _, ?_⟩
  unfold tally
  have h := Finset.card_le_univ (Finset.univ.filter p)
  rw [Fintype.card_prod, ZMod.card, ← sq] at h
  exact_mod_cast h

/-- A count is at most the sum of the counts of properties that cover it. -/
private theorem torusSet_tally_le_sum {ι : Type*} [Fintype ι] {p : Site l → Prop}
    {q : ι → Site l → Prop} (h : ∀ j, p j → ∃ i, q i j) : tally p ≤ ∑ i, tally (q i) := by
  classical
  unfold tally
  rw [← Nat.cast_sum, Nat.cast_le]
  refine le_trans (Finset.card_le_card fun j hj => ?_) Finset.card_biUnion_le
  obtain ⟨i, hi⟩ := h j (Finset.mem_filter.1 hj).2
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩

/-- The counts of mutually exclusive properties add up to at most the count of a common
consequence. -/
private theorem torusSet_sum_le_tally {ι : Type*} [Fintype ι] {p : Site l → Prop}
    {q : ι → Site l → Prop} (h : ∀ i j, q i j → p j)
    (hdisj : ∀ i i' j, q i j → q i' j → i = i') : ∑ i, tally (q i) ≤ tally p := by
  classical
  unfold tally
  rw [← Nat.cast_sum, Nat.cast_le, ← Finset.card_biUnion]
  · refine Finset.card_le_card fun j hj => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h i j (Finset.mem_filter.1 hi).2⟩
  · intro i _ i' _ hii
    exact Finset.disjoint_left.2 fun j hj hj' =>
      hii (hdisj i i' j (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hj').2)

/-- The tally of a test invariant under phases does not depend on the simple frame. -/
private theorem torusSet_tally_unique {M : ℝ} {ω : Site l → ℝ} {W : Set ℝ}
    {test : ℝ → (Site l → ℂ) → Prop}
    (hphase : ∀ (e : ℝ) (ψ : Site l → ℂ) (s : ℂ), ‖s‖ = 1 →
      (test e (fun x => s * ψ x) ↔ test e ψ))
    {v v' : Site l → ℝ} {U U' : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M ω v U)
    (h' : simpleFrame M ω v' U') : frameTally W test v' U' = frameTally W test v U := by
  classical
  obtain ⟨σ, hσ⟩ := simpleFrame_unique h h'
  have hp : ∀ j, (v' j ∈ W ∧ test (v' j) fun x => U' x j) ↔
      (v (σ j) ∈ W ∧ test (v (σ j)) fun x => U x (σ j)) := by
    intro j
    obtain ⟨hv, s, hs, hU⟩ := hσ j
    simp only [hv, hU, hphase _ _ s hs]
  unfold frameTally tally
  congr 1
  exact Finset.card_equiv σ fun j => by simp [hp]

/-- The tally of a Borel test over a Borel set is a Borel function of the frame. -/
private theorem torusSet_tally_measurable {W : Set ℝ} (hW : MeasurableSet W)
    {test : ℝ → (Site l → ℂ) → Prop}
    (hmeas : MeasurableSet {p : ℝ × (Site l → ℂ) | test p.1 p.2}) :
    Measurable fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
      frameTally W test p.1 p.2 := by
  classical
  have hsum : (fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ => frameTally W test p.1 p.2) =
      fun p => ∑ j, if p.1 j ∈ W ∧ test (p.1 j) (fun x => p.2 x j) then (1 : ℝ) else 0 := by
    funext p
    rw [Finset.sum_boole]
    unfold frameTally tally
    congr
  rw [hsum]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  have hv : Measurable fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ => p.1 j :=
    (measurable_pi_apply j).comp measurable_fst
  have hcol : Measurable fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ => fun x => p.2 x j :=
    Measurable.of_eval fun _ => measurable_snd.eval_matrix
  exact (hv hW).inter ((hv.prodMk hcol) hmeas)

/-- A statistic of the sample that agrees with a Borel function of every simple frame, wherever
the discriminant of the torus Hamiltonian is nonzero, is a.e. strongly measurable. -/
private theorem torusSet_statistic {M : ℝ} (hM : 0 < M)
    {F : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ → ℝ} (hF : Measurable F)
    {f : (Site l → ℝ) → ℝ}
    (hf : ∀ ω, MvPolynomial.eval ω (simple_discriminant l M) ≠ 0 →
      ∀ v U, simpleFrame M ω v U → f ω = F (v, U)) :
    AEStronglyMeasurable f (noiseLaw l) := by
  -- A frame is coded by its eigenvalues and the array of its entries, a standard Borel space.
  let κ : (Site l → ℝ) × (Site l × Site l → ℂ) → (Site l → ℝ) × Matrix (Site l) (Site l) ℂ :=
    fun y => (y.1, Matrix.of fun i j => y.2 (i, j))
  have hκ : Measurable κ :=
    measurable_fst.prodMk (Measurable.of_eval_matrix _ fun i j =>
      (measurable_pi_apply (i, j)).comp measurable_snd)
  refine aestronglyMeasurable_of_measurableSet_graph
    (R := {p : (Site l → ℝ) × ((Site l → ℝ) × (Site l × Site l → ℂ)) |
      simpleFrame M p.1 (κ p.2).1 (κ p.2).2})
    (G := {ω | MvPolynomial.eval ω (simple_discriminant l M) ≠ 0})
    (F := F ∘ κ)
    ((measurableSet_simpleFrame M).preimage (measurable_fst.prodMk (hκ.comp measurable_snd)))
    (isOpen_ne.preimage (MvPolynomial.continuous_eval _)).measurableSet
    (hF.comp hκ) (mvPolynomial_ae_eval_ne_zero (simple_discriminant_ne_zero hM)) (fun ω hω => ?_)
    (fun ω hω y hy => hf ω hω _ _ hy)
  exact ⟨((hamiltonian_isHermitian M ω).eigenvalues, fun p =>
    ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) p.1 p.2),
    (simple_discriminant_eval_ne_zero_iff M ω).1 hω,
    simple_frame_of_injective (hamiltonian_isHermitian M ω)⟩

/-- The count of the states with eigenvalue in a Borel set `W` that pass a Borel test invariant
under phases is a random variable, up to a null set. -/
theorem torusSet_realizes {M : ℝ} (hM : 0 < M) {W : Set ℝ} (hW : MeasurableSet W)
    {test : ℝ → (Site l → ℂ) → Prop}
    (hmeas : MeasurableSet {p : ℝ × (Site l → ℂ) | test p.1 p.2})
    (hphase : ∀ (e : ℝ) (ψ : Site l → ℂ) (s : ℂ), ‖s‖ = 1 →
      (test e (fun x => s * ψ x) ↔ test e ψ)) :
    ∃ n : (Site l → ℝ) → ℝ, realizesTally M W test n ∧ AEStronglyMeasurable n (noiseLaw l) ∧
      ∀ ω, 0 ≤ n ω ∧ n ω ≤ (l : ℝ) ^ 2 := by
  let n : (Site l → ℝ) → ℝ := fun ω =>
    frameTally W test (hamiltonian_isHermitian M ω).eigenvalues
      ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
  have hframe : ∀ ω : Site l → ℝ, MvPolynomial.eval ω (simple_discriminant l M) ≠ 0 →
      simpleFrame M ω (hamiltonian_isHermitian M ω).eigenvalues
        ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) :=
    fun ω hω => ⟨(simple_discriminant_eval_ne_zero_iff M ω).1 hω,
      simple_frame_of_injective (hamiltonian_isHermitian M ω)⟩
  have hae : ∀ᵐ ω ∂noiseLaw l, MvPolynomial.eval ω (simple_discriminant l M) ≠ 0 :=
    mvPolynomial_ae_eval_ne_zero (simple_discriminant_ne_zero hM)
  refine ⟨n, ?_, ?_, fun ω => torusSet_tally_bounds _⟩
  · filter_upwards [hae] with ω hω
    exact ⟨⟨_, _, hframe ω hω⟩, fun v U h => torusSet_tally_unique hphase h (hframe ω hω)⟩
  exact torusSet_statistic hM (torusSet_tally_measurable hW hmeas) fun ω hω v U h =>
    torusSet_tally_unique hphase h (hframe ω hω)

/-! ### Half-mass tests -/

/-- The half-mass sum depends on the moduli only. -/
private theorem torusSet_halfMass_phase (r : ℝ) (ψ : Site l → ℂ) {s : ℂ} (hs : ‖s‖ = 1) :
    halfMassWithin (fun x => s * ψ x) r ↔ halfMassWithin ψ r := by
  simp only [halfMassWithin, norm_mul, hs, one_mul]

/-- The radius test of (2.4) [bulk:tests] is a Borel condition on the energy and the state. -/
private theorem torusSet_halfMass_measurable (M c : ℝ) :
    MeasurableSet {p : ℝ × (Site l → ℂ) | halfMassWithin p.2 (Real.exp (c * scale M p.1))} := by
  have hr : Measurable fun p : ℝ × (Site l → ℂ) => Real.exp (c * scale M p.1) := by
    unfold scale height
    fun_prop
  -- The cutoff depends on the energy; natural cutoffs below it suffice.
  have h : {p : ℝ × (Site l → ℂ) | halfMassWithin p.2 (Real.exp (c * scale M p.1))} =
      ⋃ n : ℕ, {p | (n : ℝ) ≤ Real.exp (c * scale M p.1)} ∩ {p | halfMassWithin p.2 n} := by
    ext p
    refine ⟨fun hp => Set.mem_iUnion.mpr ?_, fun hp => ?_⟩
    · have h0 := (Real.exp_pos (c * scale M p.1)).le
      exact ⟨_, Nat.floor_le h0, (halfMassWithin_floor _ h0).mp hp⟩
    · obtain ⟨n, hn, hm⟩ := Set.mem_iUnion.mp hp
      exact halfMassWithin_mono hn hm
  rw [h]
  exact .iUnion fun n => (hr measurableSet_Ici).inter
    (measurable_snd (measurableSet_halfMassWithin _))

/-! ### Integrals of tallies -/

/-- A count with values in `[0, l ^ 2]` and its fraction with denominator `n ∨ 1` are
integrable. -/
private theorem torusSet_integrable {n bad : (Site l → ℝ) → ℝ}
    (hn : AEStronglyMeasurable n (noiseLaw l)) (hb : AEStronglyMeasurable bad (noiseLaw l))
    (hbd : ∀ ω, 0 ≤ bad ω ∧ bad ω ≤ (l : ℝ) ^ 2) :
    Integrable bad (noiseLaw l) ∧ Integrable (fun ω => bad ω / max (n ω) 1) (noiseLaw l) := by
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  refine ⟨.of_bound hb ((l : ℝ) ^ 2) (ae_of_all _ fun ω => ?_),
    .of_bound (hb.aemeasurable.div (hn.aemeasurable.max aemeasurable_const)).aestronglyMeasurable
      ((l : ℝ) ^ 2) (ae_of_all _ fun ω => ?_)⟩
  · rw [Real.norm_of_nonneg (hbd ω).1]
    exact (hbd ω).2
  · rw [Real.norm_of_nonneg (div_nonneg (hbd ω).1 (zero_le_one.trans (le_max_right _ _)))]
    exact (div_le_self (hbd ω).1 (le_max_right _ _)).trans (hbd ω).2

/-- The functions of (2.5) [bulk:counts] realize the tallies over the window. -/
private theorem torusSet_of_countBound {M a E cLow cHigh c C : ℝ}
    (h : countBound l M a E cLow cHigh c C) :
    ∃ n small large : (Site l → ℝ) → ℝ,
      realizesTally M (energyWindow M a E) (fun _ _ => True) n ∧
      realizesTally M (energyWindow M a E)
        (fun e ψ => halfMassWithin ψ (Real.exp (cLow * scale M e))) small ∧
      realizesTally M (energyWindow M a E)
        (fun e ψ => ¬halfMassWithin ψ (Real.exp (cHigh * scale M e))) large ∧
      Integrable n (noiseLaw l) ∧
      c * height M E ^ 2 / M ≤ (∫ ω, n ω ∂noiseLaw l) / (l : ℝ) ^ 2 ∧
      tailBound n small (C * Real.exp (-c * scale M E)) ∧
      tailBound n large (C * Real.exp (-Real.exp (c * scale M E))) := by
  obtain ⟨N, hN, hint, hden, hs, hg⟩ := h
  refine ⟨_, _, _, ?_, ?_, ?_, hint, hden.1, hs, hg⟩ <;>
    filter_upwards [hN] with ω hω <;>
    refine ⟨hω.1, fun v U hvU => ?_⟩ <;>
    rw [hω.2 v U hvU] <;>
    simp [frameTally, frameCounts]

/-- The sum over a cover of `W` by subsets of `W`: a common bound `q` for both normalizations
over each subset gives `N * q` over `W`. -/
private theorem torusSet_cover {M q : ℝ} {N : ℕ} {W : Set ℝ} {V : Fin N → Set ℝ}
    {test : ℝ → (Site l → ℂ) → Prop} {n bad : (Site l → ℝ) → ℝ} (hq : 0 ≤ q)
    (hn : realizesTally M W (fun _ _ => True) n) (hni : Integrable n (noiseLaw l))
    (hn0 : ∀ ω, 0 ≤ n ω) (hb : realizesTally M W test bad)
    (hbm : AEStronglyMeasurable bad (noiseLaw l))
    (hbd : ∀ ω, 0 ≤ bad ω ∧ bad ω ≤ (l : ℝ) ^ 2)
    (hsub : ∀ i, V i ⊆ W) (hcov : W ⊆ ⋃ i, V i)
    (h : ∀ i, ∃ m b : (Site l → ℝ) → ℝ, realizesTally M (V i) (fun _ _ => True) m ∧
      realizesTally M (V i) test b ∧ Integrable m (noiseLaw l) ∧ 0 < ∫ ω, m ω ∂noiseLaw l ∧
      tailBound m b q) :
    tailBound n bad (N * q) := by
  choose m b hm hbi hmi hpos ht using h
  have hfr : ∀ᵐ ω ∂noiseLaw l, bad ω ≤ ∑ i, b i ω ∧ ∀ i, m i ω ≤ n ω ∧ 0 ≤ b i ω := by
    filter_upwards [hn, hb, ae_all_iff.2 hm, ae_all_iff.2 hbi] with ω h1 h2 h3 h4
    obtain ⟨v, U, hvU⟩ := h1.1
    rw [h1.2 v U hvU, h2.2 v U hvU]
    simp only [(h3 _).2 v U hvU, (h4 _).2 v U hvU]
    refine ⟨torusSet_tally_le_sum fun j hj => ?_, fun i =>
      ⟨torusSet_tally_mono fun j hj => ⟨hsub i hj.1, hj.2⟩, (torusSet_tally_bounds _).1⟩⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hj.1)
    exact ⟨i, hi, hj.2⟩
  obtain ⟨hI, hIf⟩ := torusSet_integrable hni.aestronglyMeasurable hbm hbd
  have hsum : ∑ _i : Fin N, q * ∫ ω, n ω ∂noiseLaw l = N * q * ∫ ω, n ω ∂noiseLaw l := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hn0' : 0 ≤ ∫ ω, n ω ∂noiseLaw l := integral_nonneg hn0
  refine ⟨hI, hIf, div_le_of_le_mul₀ hn0' (by positivity) ?_, ?_⟩
  · calc ∫ ω, bad ω ∂noiseLaw l ≤ ∫ ω, ∑ i, b i ω ∂noiseLaw l :=
          integral_mono_ae hI (integrable_finsetSum _ fun i _ => (ht i).1)
            (hfr.mono fun _ h => h.1)
      _ = ∑ i, ∫ ω, b i ω ∂noiseLaw l := integral_finsetSum _ fun i _ => (ht i).1
      _ ≤ ∑ _i : Fin N, q * ∫ ω, n ω ∂noiseLaw l := Finset.sum_le_sum fun i _ =>
          ((div_le_iff₀ (hpos i)).1 (ht i).2.2.1).trans (mul_le_mul_of_nonneg_left
            (integral_mono_ae (hmi i) hni (hfr.mono fun _ h => (h.2 i).1)) hq)
      _ = _ := hsum
  · calc ∫ ω, bad ω / max (n ω) 1 ∂noiseLaw l
        ≤ ∫ ω, ∑ i, b i ω / max (m i ω) 1 ∂noiseLaw l := by
          refine integral_mono_ae hIf (integrable_finsetSum _ fun i _ => (ht i).2.1) ?_
          filter_upwards [hfr] with ω hω
          refine (div_le_div_of_nonneg_right hω.1
            (zero_le_one.trans (le_max_right _ _))).trans ?_
          rw [Finset.sum_div]
          exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (hω.2 i).2
            (zero_lt_one.trans_le (le_max_right _ _)) (max_le_max_right _ (hω.2 i).1)
      _ = ∑ i, ∫ ω, b i ω / max (m i ω) 1 ∂noiseLaw l :=
          integral_finsetSum _ fun i _ => (ht i).2.1
      _ ≤ ∑ _i : Fin N, q := Finset.sum_le_sum fun i _ => (ht i).2.2.2
      _ = N * q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `1 ≤ h(v)` for the height of (2.3) [bulk:scale]. -/
private theorem torusSet_one_le_height (M v : ℝ) : 1 ≤ height M v :=
  le_add_of_nonneg_right (le_max_right _ _)

/-- `M / H ≤ K_v` when `h(v) ≤ H`. -/
private theorem torusSet_scale_ge {M H v : ℝ} (hM : 0 < M) (h : height M v ≤ H) :
    M / H ≤ scale M v :=
  div_le_div_of_nonneg_left hM.le (zero_lt_one.trans_le (torusSet_one_le_height M v)) h

/-- `torusSetBound` weakens as the lower density decreases and the ratio increases. -/
theorem torusSet_mono {M : ℝ} {W : Set ℝ} {test : ℝ → (Site l → ℂ) → Prop}
    {c₀ c₀' q q' : ℝ} (hc : c₀' ≤ c₀) (hq : q ≤ q') (h : torusSetBound l M W test c₀ q) :
    torusSetBound l M W test c₀' q' := by
  obtain ⟨n, bad, hn, hb, hi, hd, h1, h2, h3, h4⟩ := h
  exact ⟨n, bad, hn, hb, hi, hc.trans hd, h1, h2, h3.trans hq, h4.trans hq⟩

/-- Fixed intervals on the torus, §2 [sec:intro]: from (2.5) [bulk:counts] at the centers of a
cover by `N` windows inside `[α, β]` and of `k` disjoint windows inside `[α, β]`. -/
theorem torusSet_of_windows {M a H cLow cHigh c C α β : ℝ} {N k : ℕ} {E : Fin N → ℝ}
    {F : Fin k → ℝ} (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hH : ∀ i, height M (E i) ≤ H)
    (hE : ∀ i, energyWindow M a (E i) ⊆ Set.Icc α β)
    (hcov : Set.Icc α β ⊆ ⋃ i, energyWindow M a (E i))
    (hF : ∀ j, energyWindow M a (F j) ⊆ Set.Icc α β)
    (hdisj : Pairwise fun i j => Disjoint (energyWindow M a (F i)) (energyWindow M a (F j)))
    (hEb : ∀ i, countBound l M a (E i) cLow cHigh c C)
    (hFb : ∀ j, countBound l M a (F j) cLow cHigh c C) :
    torusSetBound l M (Set.Icc α β)
        (fun e ψ => halfMassWithin ψ (Real.exp (cLow * scale M e)))
        (k * (c / M)) (N * (C * Real.exp (-c * (M / H)))) ∧
      torusSetBound l M (Set.Icc α β)
        (fun e ψ => ¬halfMassWithin ψ (Real.exp (cHigh * scale M e)))
        (k * (c / M)) (N * (C * Real.exp (-Real.exp (c * (M / H))))) := by
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have := NeZero.pos l
    positivity
  obtain ⟨n, hn, hnm, hnb⟩ := torusSet_realizes (l := l) hM (measurableSet_Icc (a := α) (b := β))
    (test := fun _ _ => True) (by simp) (by simp)
  have hni := (torusSet_integrable hnm hnm hnb).1
  -- Lower density: every window of the packing contributes at least `c / M`.
  have hden : k * (c / M) ≤ (∫ ω, n ω ∂noiseLaw l) / (l : ℝ) ^ 2 := by
    choose m _ _ hm _ _ hmi hmd _ _ using fun j => torusSet_of_countBound (hFb j)
    have hle : ∑ j, ∫ ω, m j ω ∂noiseLaw l ≤ ∫ ω, n ω ∂noiseLaw l := by
      rw [← integral_finsetSum _ fun j _ => hmi j]
      refine integral_mono_ae (integrable_finsetSum _ fun j _ => hmi j) hni ?_
      filter_upwards [hn, ae_all_iff.2 hm] with ω h1 h2
      obtain ⟨v, U, hvU⟩ := h1.1
      simp only [h1.2 v U hvU, (h2 _).2 v U hvU]
      refine torusSet_sum_le_tally (fun i j hj => ⟨hF i hj.1, hj.2⟩) fun i i' j hj hj' => ?_
      by_contra hii
      exact Set.disjoint_left.1 (hdisj hii) hj.1 hj'.1
    refine le_trans ?_ (div_le_div_of_nonneg_right hle hl.le)
    rw [Finset.sum_div]
    calc (k : ℝ) * (c / M) = ∑ _j : Fin k, c / M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => le_trans (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right hc.le (one_le_pow₀ (torusSet_one_le_height M _))) hM.le) (hmd j)
  have hmpos : ∀ i, ∀ m : (Site l → ℝ) → ℝ,
      c * height M (E i) ^ 2 / M ≤ (∫ ω, m ω ∂noiseLaw l) / (l : ℝ) ^ 2 →
      0 < ∫ ω, m ω ∂noiseLaw l := fun i m h => by
    have h0 := zero_lt_one.trans_le (torusSet_one_le_height M (E i))
    exact (div_pos_iff_of_pos_right hl).1 (lt_of_lt_of_le (by positivity) h)
  have hK : ∀ i, c * (M / H) ≤ c * scale M (E i) := fun i =>
    mul_le_mul_of_nonneg_left (torusSet_scale_ge hM (hH i)) hc.le
  have hmono : ∀ {m b : (Site l → ℝ) → ℝ} {q q' : ℝ}, q ≤ q' → tailBound m b q →
      tailBound m b q' :=
    fun hq h => ⟨h.1, h.2.1, h.2.2.1.trans hq, h.2.2.2.trans hq⟩
  constructor
  · obtain ⟨b, hb, hbm, hbb⟩ := torusSet_realizes (l := l) hM
      (measurableSet_Icc (a := α) (b := β))
      (test := fun e ψ => halfMassWithin ψ (Real.exp (cLow * scale M e)))
      (torusSet_halfMass_measurable M cLow)
      fun _ ψ _ hs => torusSet_halfMass_phase _ ψ hs
    refine ⟨n, b, hn, hb, hni, hden, torusSet_cover (by positivity) hn hni (fun ω => (hnb ω).1)
      hb hbm hbb hE hcov fun i => ?_⟩
    obtain ⟨m, s, _, h1, h2, -, h4, h5, h6, -⟩ := torusSet_of_countBound (hEb i)
    refine ⟨m, s, h1, h2, h4, hmpos i m h5, hmono ?_ h6⟩
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    linarith [hK i]
  · obtain ⟨b, hb, hbm, hbb⟩ := torusSet_realizes (l := l) hM
      (measurableSet_Icc (a := α) (b := β))
      (test := fun e ψ => ¬halfMassWithin ψ (Real.exp (cHigh * scale M e)))
      (torusSet_halfMass_measurable M cHigh).compl
      fun _ ψ _ hs => not_congr (torusSet_halfMass_phase _ ψ hs)
    refine ⟨n, b, hn, hb, hni, hden, torusSet_cover (by positivity) hn hni (fun ω => (hnb ω).1)
      hb hbm hbb hE hcov fun i => ?_⟩
    obtain ⟨m, _, g, h1, -, h3, h4, h5, -, h6⟩ := torusSet_of_countBound (hEb i)
    refine ⟨m, g, h1, h3, h4, hmpos i m h5, hmono ?_ h6⟩
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 (hK i)))) hC.le

/-- From the state-dependent tests of (2.4) [bulk:tests] to the fixed radii of (2.8) [eq:joint],
on the torus. -/
theorem torusSet_radii {M cLow cHigh b D c₀ q₁ q₂ α β : ℝ} (hM : 0 < M)
    (hb : ∀ v ∈ Set.Icc α β, b * M ≤ cLow * scale M v)
    (hD : ∀ v ∈ Set.Icc α β, cHigh * scale M v ≤ D * M)
    (h₁ : torusSetBound l M (Set.Icc α β)
      (fun e ψ => halfMassWithin ψ (Real.exp (cLow * scale M e))) c₀ q₁)
    (h₂ : torusSetBound l M (Set.Icc α β)
      (fun e ψ => ¬halfMassWithin ψ (Real.exp (cHigh * scale M e))) c₀ q₂) :
    torusSetBound l M (Set.Icc α β)
      (fun _ ψ => halfMassWithin ψ (Real.exp (b * M)) ∨
        ¬halfMassWithin ψ (Real.exp (D * M))) c₀ (q₁ + q₂) := by
  obtain ⟨n₁, b₁, hn₁, hb₁, hi₁, hd₁, hI₁, hF₁, hr₁, he₁⟩ := h₁
  obtain ⟨n₂, b₂, hn₂, hb₂, hi₂, -, hI₂, hF₂, hr₂, he₂⟩ := h₂
  have hA : MeasurableSet {p : ℝ × (Site l → ℂ) | halfMassWithin p.2 (Real.exp (b * M))} :=
    measurable_snd (measurableSet_halfMassWithin _)
  have hB : MeasurableSet {p : ℝ × (Site l → ℂ) | halfMassWithin p.2 (Real.exp (D * M))} :=
    measurable_snd (measurableSet_halfMassWithin _)
  obtain ⟨b₃, hb₃, hbm, hbb⟩ := torusSet_realizes (l := l) hM
    (measurableSet_Icc (a := α) (b := β))
    (test := fun _ ψ => halfMassWithin ψ (Real.exp (b * M)) ∨
      ¬halfMassWithin ψ (Real.exp (D * M))) (hA.union hB.compl)
    fun _ ψ _ hs => or_congr (torusSet_halfMass_phase _ ψ hs)
      (not_congr (torusSet_halfMass_phase _ ψ hs))
  obtain ⟨hI₃, hF₃⟩ := torusSet_integrable hi₁.aestronglyMeasurable hbm hbb
  have hfr : ∀ᵐ ω ∂noiseLaw l, n₂ ω = n₁ ω ∧ 0 ≤ n₁ ω ∧ b₃ ω ≤ b₁ ω + b₂ ω := by
    filter_upwards [hn₁, hn₂, hb₁, hb₂, hb₃] with ω h1 h2 h3 h4 h5
    obtain ⟨v, U, hvU⟩ := h1.1
    rw [h1.2 v U hvU, h2.2 v U hvU, h3.2 v U hvU, h4.2 v U hvU, h5.2 v U hvU]
    refine ⟨rfl, (torusSet_tally_bounds _).1, ?_⟩
    refine (torusSet_tally_le_sum (q := fun i : Bool => bif i
      then fun j => v j ∈ Set.Icc α β ∧
        halfMassWithin (fun x => U x j) (Real.exp (cLow * scale M (v j)))
      else fun j => v j ∈ Set.Icc α β ∧
        ¬halfMassWithin (fun x => U x j) (Real.exp (cHigh * scale M (v j)))) ?_).trans
      (Fintype.sum_bool _).le
    rintro j ⟨hv, ht | ht⟩
    · exact ⟨true, hv, halfMassWithin_mono (Real.exp_le_exp.2 (hb _ hv)) ht⟩
    · exact ⟨false, hv, fun h => ht (halfMassWithin_mono (Real.exp_le_exp.2 (hD _ hv)) h)⟩
  have hnn : ∫ ω, n₂ ω ∂noiseLaw l = ∫ ω, n₁ ω ∂noiseLaw l :=
    integral_congr_ae (hfr.mono fun _ h => h.1)
  refine ⟨n₁, b₃, hn₁, hb₃, hi₁, hd₁, hI₃, hF₃, ?_, ?_⟩
  · refine le_trans ?_ (add_le_add hr₁ hr₂)
    rw [hnn, ← add_div, ← integral_add hI₁ hI₂]
    exact div_le_div_of_nonneg_right
      (integral_mono_ae hI₃ (hI₁.add hI₂) (hfr.mono fun _ h => h.2.2))
      (integral_nonneg_of_ae (hfr.mono fun _ h => h.2.1))
  · refine le_trans ?_ (add_le_add he₁ he₂)
    rw [← integral_add hF₁ hF₂]
    refine integral_mono_ae hF₃ (hF₁.add hF₂) ?_
    filter_upwards [hfr] with ω h
    simp only [h.1, ← add_div]
    exact div_le_div_of_nonneg_right h.2.2 (zero_le_one.trans (le_max_right _ _))

end Torus

end Anderson2D
