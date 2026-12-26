module

public import AndersonEdge.Cond.Compare
public import AndersonEdge.Cond.Fraction

/-!
# The count of the states of a torus in a window

The law of the count `N` of a torus of scaled side `s` for windows of length at most two,
§70.3 [ss:conditional:3]: the deviation of `N / μ` from one and the probability of `N > 0`. The
squares enter as independent integer counts within `C s^{-20 d} μ` in mean, `d = β / 100`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- A window of §70 [conditional] on one torus: the inputs at the two periods with `d = β / 100`,
and an interval `I` of center `u` and length `w ≤ 2`, open, closed or half open. -/
structure SampleWindow (β D sg h u w : ℝ) (I : Set ℝ) (l : ℕ) [NeZero l] : Prop where
  /-- The edge is the upper or the lower one. -/
  sign : IsEdgeSign sg
  /-- The inputs of §70 [conditional] at the periods `s = l h` and `r ~ s^β`. -/
  inputs : SampleInputs β D (β / 100) sg h u l
  /-- The length is positive. -/
  pos : 0 < w
  /-- The length is at most two. -/
  le : w ≤ 2
  /-- The open interval is contained in the window. -/
  inner : Set.Ioo (u - w / 2) (u + w / 2) ⊆ I
  /-- The window is contained in the closed interval. -/
  outer : I ⊆ Set.Icc (u - w / 2) (u + w / 2)
  /-- The window is a Borel set. -/
  meas : MeasurableSet I

/-! ### The squares -/

/-- Each square reads the noise law of its own torus, §70.2 [ss:conditional:2]. -/
private theorem sample_square {l m : ℕ} [NeZero l] [NeZero m] (c : CellIndex l m) :
    MeasurePreserving (fun ω : Site l → ℝ => cellNoise m ω c) (noiseLaw l) (noiseLaw m) := by
  have : IsProbabilityMeasure (noiseLaw m) := Anderson2D.noiseLaw_isProbabilityMeasure
  exact (measurePreserving_eval (fun _ : CellIndex l m => noiseLaw m) c).comp cellNoise_law

/-- A function of the noise of one square has the integral of its own torus,
§70.2 [ss:conditional:2]. -/
private theorem sample_lintegral_square {l m : ℕ} [NeZero l] [NeZero m] (c : CellIndex l m)
    {f : (Site m → ℝ) → ℝ≥0∞} (hf : AEMeasurable f (noiseLaw m)) :
    ∫⁻ ω : Site l → ℝ, f (cellNoise m ω c) ∂noiseLaw l = ∫⁻ V, f V ∂noiseLaw m := by
  have h := sample_square (l := l) c
  have hf' : AEMeasurable f ((noiseLaw l).map fun ω : Site l → ℝ => cellNoise m ω c) := by
    rw [h.map_eq]; exact hf
  rw [← h.map_eq, lintegral_map' hf' h.aemeasurable]

/-- A count on the torus of a square is a count on the large torus,
§70.2 [ss:conditional:2]. -/
private theorem sample_count_square {l m : ℕ} [NeZero l] [NeZero m] (c : CellIndex l m)
    {N : (Site m → ℝ) → ℝ≥0∞} (hN : IsCount (noiseLaw m) N) :
    IsCount (noiseLaw l) fun ω => N (cellNoise m ω c) :=
  ⟨hN.meas.comp_quasiMeasurePreserving (sample_square c).quasiMeasurePreserving,
    (sample_square c).quasiMeasurePreserving.ae hN.nat⟩

/-- Independence passes through a measure preserving map, §70.2 [ss:conditional:2]. -/
private theorem sample_indep_comp {α Ω γ ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure Ω} {T : α → Ω}
    (hT : MeasurePreserving T μ ν) {f : ι → Ω → γ} (hf : ∀ i, AEMeasurable (f i) ν)
    (hi : iIndepFun f ν) : iIndepFun (fun i a => f i (T a)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro S sets hs
  have h1 : ∀ i ∈ S, NullMeasurableSet (f i ⁻¹' sets i) ν := fun i hiS =>
    (hf i).nullMeasurableSet_preimage (hs i hiS)
  have h2 : NullMeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) ν :=
    .biInter S.countable_toSet h1
  have e : (⋂ i ∈ S, (fun a => f i (T a)) ⁻¹' sets i) = T ⁻¹' ⋂ i ∈ S, f i ⁻¹' sets i := by
    ext a; simp
  rw [e, hT.measure_preimage h2, hi S hs]
  exact Finset.prod_congr rfl fun i hiS => (hT.measure_preimage (h1 i hiS)).symm

/-- The states of different periodized squares are independent, for any two measurable marks,
§70.2 [ss:conditional:2]. -/
theorem cellSum_indep {l m : ℕ} [NeZero l] [NeZero m] {M : ℝ} {J : Set ℝ}
    {g₁ g₂ : ℝ → (Site m → ℂ) → ℝ≥0∞} (h₁ : AEMeasurable (torusSum M J g₁) (noiseLaw m))
    (h₂ : AEMeasurable (torusSum M J g₂) (noiseLaw m)) :
    iIndepFun (fun (c : CellIndex l m) ω => (torusSum M J g₁ (cellNoise m ω c),
      torusSum M J g₂ (cellNoise m ω c))) (noiseLaw l) := by
  have : IsProbabilityMeasure (noiseLaw m) := Anderson2D.noiseLaw_isProbabilityMeasure
  have hX : AEMeasurable (fun V : Site m → ℝ => (torusSum M J g₁ V, torusSum M J g₂ V))
      (noiseLaw m) := h₁.prodMk h₂
  exact sample_indep_comp (cellNoise_law (l := l) (m := m))
    (f := fun (c : CellIndex l m) V => (torusSum M J g₁ (V c), torusSum M J g₂ (V c)))
    (fun c => hX.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ c))
    (iIndepFun_pi (X := fun _ V => (torusSum M J g₁ V, torusSum M J g₂ V)) fun _ => hX)

/-! ### The window and its mean -/

/-- The disorder `h⁻²` of a positive mesh is positive, §70 [conditional]. -/
private theorem sample_disorder {h : ℝ} (hh : 0 < h) : 0 < invDisorder h := by
  unfold invDisorder; positivity

/-- A window of length `w` has measure `w`, §70 [conditional]. -/
private theorem sample_volume {β D sg h u w : ℝ} {I : Set ℝ} {l : ℕ} [NeZero l]
    (W : SampleWindow β D sg h u w I l) : volume I = ENNReal.ofReal w := by
  refine le_antisymm ((measure_mono W.outer).trans_eq ?_) (le_trans ?_ (measure_mono W.inner))
  · rw [Real.volume_Icc]; exact congrArg ENNReal.ofReal (by ring)
  · rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The mean count of a window is a positive number, with the two bounds of (70.4)
[disp:conditional:4]. -/
private theorem sample_window_mean {β D sg h u w : ℝ} {I : Set ℝ} {l : ℕ} [NeZero l]
    (W : SampleWindow β D sg h u w I l) : ∃ μ : ℝ, 0 < μ ∧ stateMean l sg h I = ENNReal.ofReal μ ∧
      (l * h) ^ (2 - β / 100) * w ≤ μ ∧ μ ≤ (l * h) ^ (2 + β / 100) * w := by
  have hv := sample_volume W
  have hh := W.inputs.big.range.h_pos
  have hs : (0 : ℝ) < l * h := by linarith [W.inputs.big.range.R_ge]
  obtain ⟨-, htop, hne⟩ := stateMean_total (l := l) W.sign hh W.meas
  have h0 := hne (by rw [hv]; exact ENNReal.ofReal_pos.2 W.pos)
  have hI : I ⊆ Set.Icc (u - 2) (u + 2) :=
    W.outer.trans (Set.Icc_subset_Icc (by linarith [W.le]) (by linarith [W.le]))
  obtain ⟨b1, b2⟩ := stateMean_bounds W.sign W.inputs hI W.meas
  have hw := W.pos
  rw [hv, ← ENNReal.ofReal_mul (by positivity)] at b1 b2
  refine ⟨_, ENNReal.toReal_pos h0 htop, (ENNReal.ofReal_toReal htop).symm, ?_, ?_⟩
  · exact (ENNReal.ofReal_le_iff_le_toReal htop).1 b1
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) b2

/-! ### The rows of the exponents -/

/-- The squares have no more area than the torus, §70.2 [ss:conditional:2]. -/
private theorem sample_area (l m : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ((l / m : ℕ) : ℝ) ^ 2 * (m * h) ^ 2 ≤ (l * h) ^ 2 := by
  have h1 : ((l / m : ℕ) : ℝ) * m ≤ l := by exact_mod_cast Nat.div_mul_le_self l m
  rw [← mul_pow, ← mul_assoc]
  gcongr

/-- The two terms of (70.3) [disp:conditional:3] at the squares, `s^β / 2 ≤ r ≤ s^β`, summed over
`K ≤ (s / r)²` squares, against a mean `μ ≥ s^{2-d} w`, `d = β / 100`. -/
private theorem sample_pair_row {s r β K w μ : ℝ} (hs : 1 ≤ s) (hβ : 0 < β) (hβ' : β < 1 / 152)
    (hr : 0 < r) (hlo : s ^ β / 2 ≤ r) (hhi : r ≤ s ^ β) (hKr : K * r ^ 2 ≤ s ^ 2)
    (hw : 0 ≤ w) (hμ : s ^ (2 - β / 100) * w ≤ μ) :
    K * (r ^ 34 * w ^ 2 + r ^ (-20 : ℝ) * w) ≤
      2 ^ 22 * ((s ^ (-1 : ℝ) * μ + s ^ (-(20 * (β / 100)))) * μ) := by
  have hs0 : 0 < s := by linarith
  set ν := s ^ (2 - β / 100) * w with hν
  have hν0 : 0 ≤ ν := by positivity
  have hμ0 : 0 ≤ μ := hν0.trans hμ
  have first : K * (r ^ 34 * w ^ 2) ≤ s ^ (-1 : ℝ) * μ ^ 2 := by
    have e : s ^ (-1 : ℝ) * ν ^ 2 = s ^ (3 - 2 * (β / 100)) * w ^ 2 := by
      rw [hν, mul_pow, ← mul_assoc, ← Real.rpow_natCast (s ^ (2 - β / 100)),
        ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
      exact congrArg (fun a => s ^ a * w ^ 2) (by push_cast; ring)
    have h32 : s ^ 2 * r ^ 32 ≤ s ^ (3 - 2 * (β / 100)) := by
      calc s ^ 2 * r ^ 32 ≤ s ^ 2 * (s ^ β) ^ 32 := by gcongr
        _ = s ^ (2 + 32 * β) := by
          rw [← Real.rpow_natCast (s ^ β), ← Real.rpow_mul hs0.le, Real.rpow_add hs0]
          norm_num [mul_comm]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs (by linarith)
    calc K * (r ^ 34 * w ^ 2) = K * r ^ 2 * (r ^ 32 * w ^ 2) := by ring
      _ ≤ s ^ 2 * (r ^ 32 * w ^ 2) := by gcongr
      _ = s ^ 2 * r ^ 32 * w ^ 2 := by ring
      _ ≤ s ^ (3 - 2 * (β / 100)) * w ^ 2 := by gcongr
      _ = s ^ (-1 : ℝ) * ν ^ 2 := e.symm
      _ ≤ _ := by gcongr
  have second : K * (r ^ (-20 : ℝ) * w) ≤ 2 ^ 22 * (s ^ (-(20 * (β / 100))) * μ) := by
    have e : r ^ (-20 : ℝ) = r ^ 2 * r ^ (-22 : ℝ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; norm_num
    have h22 : r ^ (-22 : ℝ) ≤ 2 ^ 22 * s ^ (-(22 * β)) := by
      calc r ^ (-22 : ℝ) ≤ (s ^ β / 2) ^ (-22 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
        _ = 2 ^ 22 * s ^ (-(22 * β)) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hs0.le,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
          refine congrArg₂ (· * ·) (by norm_num) (congrArg (s ^ ·) (by ring))
    have h21 : s ^ 2 * s ^ (-(22 * β)) ≤ s ^ (-(20 * (β / 100))) * s ^ (2 - β / 100) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs0, ← Real.rpow_add hs0]
      exact Real.rpow_le_rpow_of_exponent_le hs (by push_cast; linarith)
    calc K * (r ^ (-20 : ℝ) * w) = K * r ^ 2 * (r ^ (-22 : ℝ) * w) := by rw [e]; ring
      _ ≤ s ^ 2 * (r ^ (-22 : ℝ) * w) := by gcongr
      _ ≤ s ^ 2 * (2 ^ 22 * s ^ (-(22 * β)) * w) := by gcongr
      _ = 2 ^ 22 * (s ^ 2 * s ^ (-(22 * β))) * w := by ring
      _ ≤ 2 ^ 22 * (s ^ (-(20 * (β / 100))) * s ^ (2 - β / 100)) * w := by gcongr
      _ = 2 ^ 22 * (s ^ (-(20 * (β / 100))) * ν) := by rw [hν]; ring
      _ ≤ _ := by gcongr
  have h1 : (1 : ℝ) ≤ 2 ^ 22 := by norm_num
  have h2 : 0 ≤ s ^ (-1 : ℝ) * μ ^ 2 := by positivity
  calc K * (r ^ 34 * w ^ 2 + r ^ (-20 : ℝ) * w)
      = K * (r ^ 34 * w ^ 2) + K * (r ^ (-20 : ℝ) * w) := by ring
    _ ≤ 2 ^ 22 * (s ^ (-1 : ℝ) * μ ^ 2) + 2 ^ 22 * (s ^ (-(20 * (β / 100))) * μ) :=
        add_le_add (first.trans (le_mul_of_one_le_left h2 h1)) second
    _ = _ := by ring

/-- In a window of length at most `s⁻⁴⁴` the mean is at most one, §70.1 [ss:conditional:1]. -/
private theorem sample_small {s β w μ : ℝ} (hs : 1 ≤ s) (hβ' : β < 1 / 152)
    (hw : w ≤ s ^ (-44 : ℝ)) (hμ : μ ≤ s ^ (2 + β / 100) * w) : μ ≤ 1 := by
  have hs0 : 0 < s := by linarith
  calc μ ≤ s ^ (2 + β / 100) * s ^ (-44 : ℝ) := hμ.trans (by gcongr)
    _ = s ^ (2 + β / 100 + -44) := (Real.rpow_add hs0 _ _).symm
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)

/-- "Independence gives `Var(N') ≤ μ' + D'`", §70.3 [ss:conditional:3], as a real inequality with
`t = s⁻¹ ≤ q²`, `q = s^{-20 d}` and `v² μ = 1`. -/
private theorem sample_variance_row {μ v q t C₁ C₂ : ℝ} (hμ : 0 < μ) (hv : v ^ 2 * μ = 1)
    (hv0 : 0 ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : t ≤ q ^ 2) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    μ + C₁ * q * μ + C₂ * (t * μ + q) * μ ≤ (√(1 + C₁ + C₂) * (v + q) * μ) ^ 2 := by
  have e : (√(1 + C₁ + C₂) * (v + q) * μ) ^ 2 = (1 + C₁ + C₂) * ((v + q) ^ 2 * μ ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
  have h1 : μ + q ^ 2 * μ ^ 2 ≤ (v + q) ^ 2 * μ ^ 2 := by
    have e1 : (v + q) ^ 2 * μ ^ 2 = v ^ 2 * μ * μ + 2 * v * q * μ ^ 2 + q ^ 2 * μ ^ 2 := by ring
    rw [e1, hv, one_mul]
    have : 0 ≤ 2 * v * q * μ ^ 2 := by positivity
    linarith
  have h2 : C₁ * q * μ ≤ C₁ * μ := by
    have := mul_le_mul_of_nonneg_left hq1 (mul_nonneg hC₁ hμ.le)
    linarith
  have h3 : C₂ * (t * μ + q) * μ ≤ C₂ * (q ^ 2 * μ ^ 2) + C₂ * μ := by
    have a : t * μ ^ 2 ≤ q ^ 2 * μ ^ 2 := by gcongr
    have b : q * μ ≤ μ := by nlinarith
    have := mul_le_mul_of_nonneg_left (add_le_add a b) hC₂
    linarith
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h4 : 0 ≤ (1 + C₁) * (q ^ 2 * μ ^ 2) := by positivity
  have h5 : 0 ≤ C₂ * (q ^ 2 * μ ^ 2) := by positivity
  linarith

/-- For `μ ≤ s^d` the error of the comparison and of the pairs, times `max 1 μ`, is at most a
constant times `s^{-19 d}`, §70.3 [ss:conditional:3]. -/
private theorem sample_mid_row {s β μ C₁ C₂ : ℝ} (hs : 1 ≤ s) (hβ : 0 < β) (hβ' : β < 1 / 152)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hμ : μ ≤ s ^ (β / 100)) :
    (C₁ * s ^ (-(20 * (β / 100))) + C₂ * (s ^ (-1 : ℝ) * μ + s ^ (-(20 * (β / 100))))) * max 1 μ ≤
      (C₁ + 2 * C₂) * s ^ (-(19 * (β / 100))) := by
  have hs0 : 0 < s := by linarith
  have h1 : max 1 μ ≤ s ^ (β / 100) := max_le (Real.one_le_rpow hs (by positivity)) hμ
  have h2 : s ^ (-1 : ℝ) * μ ≤ s ^ (-(20 * (β / 100))) := by
    calc s ^ (-1 : ℝ) * μ ≤ s ^ (-1 : ℝ) * s ^ (β / 100) := by gcongr
      _ = s ^ (-1 + β / 100) := (Real.rpow_add hs0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have q0 : 0 < s ^ (-(20 * (β / 100))) := Real.rpow_pos_of_pos hs0 _
  calc _ ≤ (C₁ * s ^ (-(20 * (β / 100))) + C₂ * (s ^ (-(20 * (β / 100))) +
        s ^ (-(20 * (β / 100))))) * s ^ (β / 100) :=
        mul_le_mul (by gcongr) h1 (le_max_of_le_left zero_le_one) (by positivity)
    _ = (C₁ + 2 * C₂) * (s ^ (-(20 * (β / 100))) * s ^ (β / 100)) := by ring
    _ = _ := by
        rw [← Real.rpow_add hs0]
        exact congrArg (fun a => (C₁ + 2 * C₂) * s ^ a) (by ring)

/-- For `μ ≥ s^d` the deviation `C (μ^{-1/2} + s^{-20 d})` is at most `2 C s^{-d/2}`,
§70.3 [ss:conditional:3]. -/
private theorem sample_big_row {s β μ C : ℝ} (hs : 1 ≤ s) (hβ : 0 < β) (hC : 0 ≤ C)
    (hμ : s ^ (β / 100) ≤ μ) :
    C * (μ ^ (-(1 / 2) : ℝ) + s ^ (-(20 * (β / 100)))) ≤ 2 * C * s ^ (-(β / 100 / 2)) := by
  have hs0 : 0 < s := by linarith
  have h1 : μ ^ (-(1 / 2) : ℝ) ≤ s ^ (-(β / 100 / 2)) := by
    calc μ ^ (-(1 / 2) : ℝ) ≤ (s ^ (β / 100)) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hμ (by norm_num)
      _ = _ := by
          rw [← Real.rpow_mul hs0.le]
          exact congrArg (s ^ ·) (by ring)
  have h2 : s ^ (-(20 * (β / 100))) ≤ s ^ (-(β / 100 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  calc _ ≤ C * (s ^ (-(β / 100 / 2)) + s ^ (-(β / 100 / 2))) := by gcongr
    _ = _ := by ring

/-- A negative power of a large side beats a constant, §70 [conditional]. -/
private theorem sample_large (A : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ s₁ : ℝ, ∀ s ≥ s₁, A * s ^ (-e) ≤ 1 / 8 := by
  have h := (tendsto_rpow_neg_atTop he).const_mul A
  rw [mul_zero] at h
  exact Filter.eventually_atTop.1 (h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8))

/-! ### The pair bound over the squares -/

/-- The sum `D'` of the pair means of the squares is at most `C (s⁻¹ μ² + s^{-20 d} μ)`,
§70.3 [ss:conditional:3], from (70.3) [disp:conditional:3] at the period of the squares and
`34 β < 1 / 4`. The constant comes before `β`. -/
theorem sample_pairs : ∃ C : ℝ, 0 < C ∧ ∀ (β D sg h u w : ℝ) (I : Set ℝ) (l : ℕ) [NeZero l]
    [NeZero (boxPeriod β h l)], 0 < β → β < 1 / 152 → SampleWindow β D sg h u w I l →
      ∑ c : CellIndex l (boxPeriod β h l), pairMean (noiseLaw l) (fun ω =>
          torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1)
            (cellNoise (boxPeriod β h l) ω c)) ≤
        ENNReal.ofReal (C * ((l * h) ^ (-1 : ℝ) * (stateMean l sg h I).toReal +
          (l * h) ^ (-(20 * (β / 100))))) * stateMean l sg h I := by
  obtain ⟨C, hC, hp⟩ := pair_bound
  refine ⟨C * 2 ^ 22, by positivity, fun β D sg h u w I l _ _ hβ hβ' W => ?_⟩
  obtain ⟨μ, hμ0, e, hlow, -⟩ := sample_window_mean W
  have hh := W.inputs.big.range.h_pos
  have hM := sample_disorder hh
  have hJ := (measurableSet_branchSet_iff W.sign hh I).2 W.meas
  have hs1 : (1 : ℝ) ≤ l * h := by linarith [W.inputs.big.range.R_ge]
  have box := W.inputs.box
  have hr : 20 ≤ (boxPeriod β h l : ℝ) * h := box.range.R_ge
  have hpair := hp h (boxPeriod β h l) hh W.inputs.big.range.h_le hr sg W.sign u w
    (by linarith [box.level]) W.pos W.le I W.outer W.meas
  have cn := torusCount_isCount (l := boxPeriod β h l) hM hJ
  have hsq : ∀ c : CellIndex l (boxPeriod β h l), pairMean (noiseLaw l) (fun ω =>
      torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1)
        (cellNoise (boxPeriod β h l) ω c)) =
      pairMean (noiseLaw (boxPeriod β h l))
        (torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1) := fun c =>
    sample_lintegral_square c (cn.meas.mul (cn.meas.sub_const 1))
  have card : Fintype.card (CellIndex l (boxPeriod β h l)) = (l / boxPeriod β h l) ^ 2 := by
    simp [CellIndex, sq]
  have row := sample_pair_row hs1 hβ hβ' (by linarith) W.inputs.box_ge W.inputs.box_le
    (sample_area l (boxPeriod β h l) hh.le) W.pos.le hlow
  rw [Finset.sum_congr rfl fun c _ => hsq c, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, e, ENNReal.toReal_ofReal hμ0.le, ← ENNReal.ofReal_natCast, Nat.cast_pow]
  refine (mul_le_mul' le_rfl hpair).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left row hC.le
  linear_combination this

/-! ### The interface with the independent squares -/

/-- The two truncated differences are at most `z` if each of `x`, `y` is at most the other plus
`z`, §70.3 [ss:conditional:3]. -/
private theorem sample_symm_le {x y z : ℝ≥0∞} (h1 : x ≤ y + z) (h2 : y ≤ x + z) :
    (x - y) + (y - x) ≤ z := by
  rcases le_total x y with h | h
  · rw [tsub_eq_zero_of_le h, zero_add]; exact tsub_le_iff_left.2 h2
  · rw [tsub_eq_zero_of_le h, add_zero]; exact tsub_le_iff_left.2 h1

/-- The constant one is a curve test, (70.5) [disp:conditional:5] for the counts. -/
private theorem sample_unit : IsBLTest fun _ : Curve => (1 : ℝ) :=
  ⟨fun _ => by simp, (LipschitzWith.const (1 : ℝ)).weaken zero_le⟩

/-- The sum of a curve test over the states is measurable in the noise, §70 [conditional]. -/
private theorem sample_curve_meas {l : ℕ} [NeZero l] {M h : ℝ} (hM : 0 < M) (hh : 0 < h)
    {J : Set ℝ} (hJ : MeasurableSet J) {G : Curve → ℝ} (hG : IsBLTest G) :
    AEMeasurable (torusSum (l := l) M J fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ)))
      (noiseLaw l) :=
  aemeasurable_torusSum hM hJ (g := fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ)))
    (ENNReal.measurable_ofReal.comp (hG.lip.continuous.measurable.comp
      ((measurable_torusCurve hh).comp measurable_snd)))
    fun _ ψ c hc => by rw [torusCurve_congr h (φ := ψ) fun x => by simp [hc]]

/-- A curve test is at most one, so its sum is at most the count, §70 [conditional]. -/
private theorem sample_mark_le {l : ℕ} [NeZero l] {M h : ℝ} {J : Set ℝ} {G : Curve → ℝ}
    (hG : IsBLTest G) (ω : Site l → ℝ) :
    torusSum M J (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) ω ≤
      torusSum M J (fun _ _ => 1) ω :=
  tsum_le_tsum fun _ => iSup₂_mono fun _ _ =>
    ENNReal.ofReal_le_one.2 ((le_abs_self _).trans (hG.bound _))

/-- The mean mark `θ ≤ 1` of a square given one state, §70.3 [ss:conditional:3]. -/
private theorem sample_mean_mark {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {n T : α → ℝ≥0∞} (hn : AEMeasurable n P) (hle : ∀ a, T a ≤ n a) :
    ∃ θ : ℝ≥0∞, θ ≤ 1 ∧ ∫⁻ a in {a | n a = 1}, T a ∂P = θ * P {a | n a = 1} := by
  have hms : NullMeasurableSet {a | n a = 1} P :=
    hn.nullMeasurableSet_preimage (measurableSet_singleton 1)
  have hbd : ∫⁻ a in {a | n a = 1}, T a ∂P ≤ P {a | n a = 1} := by
    rw [← setLIntegral_one]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem₀ hms] with a ha
    exact (hle a).trans_eq ha
  refine ⟨(∫⁻ a in {a | n a = 1}, T a ∂P) / P {a | n a = 1},
    ENNReal.div_le_of_le_mul (by rwa [one_mul]), ?_⟩
  by_cases h0 : P {a | n a = 1} = 0
  · rw [setLIntegral_measure_zero _ _ h0, h0, mul_zero]
  · exact (ENNReal.div_mul_cancel h0 (measure_ne_top _ _)).symm

/-- The identity `E [T; n = 1] = θ P(n = 1)` passes from the torus of a square to the large torus,
§70.3 [ss:conditional:3]. -/
private theorem sample_ratio {l m : ℕ} [NeZero l] [NeZero m] (c : CellIndex l m)
    {n T : (Site m → ℝ) → ℝ≥0∞} (hn : AEMeasurable n (noiseLaw m))
    (hT : AEMeasurable T (noiseLaw m)) {θ : ℝ≥0∞}
    (h : ∫⁻ V in {V | n V = 1}, T V ∂noiseLaw m = θ * noiseLaw m {V | n V = 1}) :
    ∫⁻ ω in {ω : Site l → ℝ | n (cellNoise m ω c) = 1}, T (cellNoise m ω c) ∂noiseLaw l =
      θ * noiseLaw l {ω : Site l → ℝ | n (cellNoise m ω c) = 1} := by
  have hp := sample_square (l := l) c
  have hms : NullMeasurableSet {V | n V = 1} (noiseLaw m) :=
    hn.nullMeasurableSet_preimage (measurableSet_singleton 1)
  have hms' : NullMeasurableSet {ω : Site l → ℝ | n (cellNoise m ω c) = 1} (noiseLaw l) :=
    hms.preimage hp.quasiMeasurePreserving
  have e1 : noiseLaw l {ω : Site l → ℝ | n (cellNoise m ω c) = 1} = noiseLaw m {V | n V = 1} :=
    hp.measure_preimage hms
  have e2 : ∫⁻ ω in {ω : Site l → ℝ | n (cellNoise m ω c) = 1}, T (cellNoise m ω c) ∂noiseLaw l =
      ∫⁻ V in {V | n V = 1}, T V ∂noiseLaw m := by
    rw [← lintegral_indicator₀ hms, ← sample_lintegral_square c (hT.indicator₀ hms),
      ← lintegral_indicator₀ hms']
    exact lintegral_congr fun ω =>
      Set.indicator_comp_right (fun ω : Site l → ℝ => cellNoise m ω c) (s := {V | n V = 1}) (g := T)
  rw [e1, e2, h]

/-- **The interface of §70.3 [ss:conditional:3]**: for a window with `w > s⁻⁴⁴` the count and the
sum of a curve test are within `C s^{-20 d} μ` in mean of the sums of independent pairs `(n_c, T_c)`
of the squares, with integer counts, marks `T_c ≤ n_c` and one mean mark `θ` for the squares with
one state. -/
theorem sample_boxes : ∃ D₀ : ℝ, ∀ β D : ℝ, 0 < β → β < 1 / 152 → D₀ ≤ D → ∃ s₀ C : ℝ, 20 ≤ s₀ ∧
    0 < C ∧ ∀ (sg h u w : ℝ) (I : Set ℝ) (l : ℕ) [NeZero l] [NeZero (boxPeriod β h l)],
    SampleWindow β D sg h u w I l → s₀ ≤ l * h → (l * h) ^ (-44 : ℝ) < w → ∀ G : Curve → ℝ,
    IsBLTest G → (∀ F, 0 ≤ G F) → ∃ θ : ℝ≥0∞, θ ≤ 1 ∧
      let n := fun (c : CellIndex l (boxPeriod β h l)) (ω : Site l → ℝ) => torusSum (invDisorder h)
        (branchSet sg h I) (fun _ _ => 1) (cellNoise (boxPeriod β h l) ω c)
      let T := fun (c : CellIndex l (boxPeriod β h l)) (ω : Site l → ℝ) => torusSum (invDisorder h)
        (branchSet sg h I) (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ)))
          (cellNoise (boxPeriod β h l) ω c)
      iIndepFun (fun c ω => (n c ω, T c ω)) (noiseLaw l) ∧ (∀ c, IsCount (noiseLaw l) (n c)) ∧
      (∀ c, AEMeasurable (T c) (noiseLaw l)) ∧ (∀ c ω, T c ω ≤ n c ω) ∧
      (∀ c, ∫⁻ ω in {ω | n c ω = 1}, T c ω ∂noiseLaw l = θ * noiseLaw l {ω | n c ω = 1}) ∧
      meanDist (noiseLaw l) (torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1)
          (fun ω => ∑ c, n c ω) ≤
        ENNReal.ofReal (C * (l * h) ^ (-(20 * (β / 100)))) * stateMean l sg h I ∧
      meanDist (noiseLaw l) (torusSum (invDisorder h) (branchSet sg h I)
          fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) (fun ω => ∑ c, T c ω) ≤
        ENNReal.ofReal (C * (l * h) ^ (-(20 * (β / 100)))) * stateMean l sg h I := by
  obtain ⟨_, _, D₀, -, -, -, HC⟩ := count_compare
  refine ⟨D₀, fun β D hβ hβ' hD => ?_⟩
  obtain ⟨s₀, C, hs₀, hC, HC⟩ := HC β D hβ hβ' hD
  refine ⟨s₀, C, hs₀, hC, fun sg h u w I l _ _ W hs hw G hG hG0 => ?_⟩
  have hh := W.inputs.big.range.h_pos
  have hM := sample_disorder hh
  have hJ := (measurableSet_branchSet_iff W.sign hh I).2 W.meas
  obtain ⟨U, -, iU, hU⟩ := HC sg h u l W.sign hs W.inputs w I hw W.le W.inner W.outer W.meas
  have : IsProbabilityMeasure (noiseLaw (boxPeriod β h l)) :=
    Anderson2D.noiseLaw_isProbabilityMeasure
  have cn := torusCount_isCount (l := boxPeriod β h l) hM hJ
  have mT := sample_curve_meas (l := boxPeriod β h l) hM hh hJ hG
  obtain ⟨θ, hθ, hmark⟩ := sample_mean_mark cn.meas
    (sample_mark_le (l := boxPeriod β h l) (M := invDisorder h) (h := h)
      (J := branchSet sg h I) hG)
  refine ⟨θ, hθ, ?_⟩
  intro n T
  refine ⟨cellSum_indep cn.meas mT, fun c => sample_count_square c cn, fun c => ?_,
    fun c ω => sample_mark_le hG _, fun c => sample_ratio c cn.meas mT hmark, ?_, ?_⟩
  · exact mT.comp_quasiMeasurePreserving (sample_square c).quasiMeasurePreserving
  · refine (lintegral_mono fun ω => ?_).trans iU
    have := (hU ω).2.2 _ sample_unit fun _ => zero_le_one
    simp only [ENNReal.ofReal_one] at this
    exact sample_symm_le this.1 this.2
  · refine (lintegral_mono fun ω => ?_).trans iU
    have := (hU ω).2.2 G hG hG0
    exact sample_symm_le this.1 this.2

/-! ### The deviation of the count -/

/-- The triangle inequality of the mean distance, §70.3 [ss:conditional:3]. -/
private theorem sample_triangle {α : Type*} [MeasurableSpace α] {P : Measure α}
    {X Y Z : α → ℝ≥0∞} (h : AEMeasurable (fun a => (X a - Y a) + (Y a - X a)) P) :
    meanDist P X Z ≤ meanDist P X Y + meanDist P Y Z := by
  unfold meanDist
  rw [← lintegral_add_left' h]
  refine lintegral_mono fun a => ?_
  calc (X a - Z a) + (Z a - X a)
      ≤ ((X a - Y a) + (Y a - Z a)) + ((Z a - Y a) + (Y a - X a)) :=
        add_le_add tsub_le_tsub_add_tsub tsub_le_tsub_add_tsub
    _ = _ := by ring

/-- The distance of two means is at most the mean distance, §70.3 [ss:conditional:3]. -/
private theorem sample_means {α : Type*} [MeasurableSpace α] {P : Measure α}
    {X Y : α → ℝ≥0∞} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (∫⁻ a, X a ∂P - ∫⁻ a, Y a ∂P) + (∫⁻ a, Y a ∂P - ∫⁻ a, X a ∂P) ≤ meanDist P X Y := by
  unfold meanDist
  have h : AEMeasurable (fun a => X a - Y a) P := hX.sub hY
  rw [lintegral_add_left' h]
  exact add_le_add (lintegral_sub_le' _ _ hY) (lintegral_sub_le' _ _ hX)

/-- "Independence gives `Var(N') ≤ μ' + D'`", §70.3 [ss:conditional:3]: a variable within `δ` in
mean of a sum of independent counts is within `δ + x + δ` of its mean if `μ + δ + D' ≤ x²`. -/
private theorem sample_spread {α ι : Type*} [MeasurableSpace α] {P : Measure α} [Fintype ι]
    {N : α → ℝ≥0∞} (hN : AEMeasurable N P) {n : ι → α → ℝ≥0∞} (hi : iIndepFun n P)
    (hn : ∀ c, IsCount P (n c)) {δ x : ℝ≥0∞} (hμ : ∫⁻ ω, N ω ∂P ≠ ∞) (hδ : δ ≠ ∞)
    (h₁ : meanDist P N (fun ω => ∑ c, n c ω) ≤ δ)
    (h₂ : ∫⁻ ω, N ω ∂P + δ + ∑ c, pairMean P (n c) ≤ x ^ 2) :
    meanDist P N (fun _ => ∫⁻ ω, N ω ∂P) ≤ δ + x + δ := by
  have := hi.isProbabilityMeasure
  have mS : AEMeasurable (fun ω => ∑ c, n c ω) P :=
    Finset.aemeasurable_fun_sum _ fun c _ => (hn c).meas
  have hS : ∫⁻ ω, ∑ c, n c ω ∂P = ∑ c, ∫⁻ ω, n c ω ∂P :=
    lintegral_finsetSum' _ fun c _ => (hn c).meas
  have hm := (sample_means hN mS).trans h₁
  rw [hS] at hm
  have b : ∑ c, ∫⁻ ω, n c ω ∂P ≤ ∫⁻ ω, N ω ∂P + δ :=
    le_add_tsub.trans (by gcongr; exact le_add_self.trans hm)
  have hμ' : ∑ c, ∫⁻ ω, n c ω ∂P ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hμ, hδ⟩) b
  have key := indep_deviation hi hn fun c h =>
    hμ' (ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ c, h⟩)
  have hx : meanDist P (fun ω => ∑ c, n c ω) (fun _ => ∑ c, ∫⁻ ω, n c ω ∂P) ≤ x :=
    (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (key.trans ((add_le_add b le_rfl).trans h₂))
  have hc : meanDist P (fun _ => ∑ c, ∫⁻ ω, n c ω ∂P) (fun _ => ∫⁻ ω, N ω ∂P) ≤ δ := by
    unfold meanDist
    rw [lintegral_const, measure_univ, mul_one, add_comm]
    exact hm
  calc meanDist P N (fun _ => ∫⁻ ω, N ω ∂P)
      ≤ meanDist P N (fun ω => ∑ c, n c ω) +
          meanDist P (fun ω => ∑ c, n c ω) (fun _ => ∫⁻ ω, N ω ∂P) :=
        sample_triangle ((hN.sub mS).add (mS.sub hN))
    _ ≤ meanDist P N (fun ω => ∑ c, n c ω) +
          (meanDist P (fun ω => ∑ c, n c ω) (fun _ => ∑ c, ∫⁻ ω, n c ω ∂P) +
            meanDist P (fun _ => ∑ c, ∫⁻ ω, n c ω ∂P) (fun _ => ∫⁻ ω, N ω ∂P)) := by
        gcongr
        exact sample_triangle ((mS.sub_const _).add (aemeasurable_const.sub mS))
    _ ≤ δ + (x + δ) := add_le_add h₁ (add_le_add hx hc)
    _ = _ := (add_assoc _ _ _).symm

/-- **The deviation of the count, §70.3 [ss:conditional:3]**: `E |N / μ - 1| ≤ C (μ^{-1/2} +
s^{-20 d})`, for every window of length at most two and every size of `μ`. -/
theorem sample_deviation : ∃ D₀ : ℝ, ∀ β D : ℝ, 0 < β → β < 1 / 152 → D₀ ≤ D → ∃ s₀ C : ℝ,
    20 ≤ s₀ ∧ 0 < C ∧ ∀ (sg h u w : ℝ) (I : Set ℝ) (l : ℕ) [NeZero l],
    SampleWindow β D sg h u w I l → s₀ ≤ l * h →
      meanDist (noiseLaw l) (torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1)
          (fun _ => stateMean l sg h I) ≤
        ENNReal.ofReal (C * ((stateMean l sg h I).toReal ^ (-(1 / 2) : ℝ) +
          (l * h) ^ (-(20 * (β / 100))))) * stateMean l sg h I := by
  obtain ⟨D₀, H1⟩ := sample_boxes
  obtain ⟨C₂, hC₂, H2⟩ := sample_pairs
  refine ⟨D₀, fun β D hβ hβ' hD => ?_⟩
  obtain ⟨s₀, C₁, hs₀, hC₁, H1⟩ := H1 β D hβ hβ' hD
  refine ⟨s₀, 2 * C₁ + √(1 + C₁ + C₂) + 2, hs₀, by positivity, fun sg h u w I l _ W hs => ?_⟩
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  have : NeZero (boxPeriod β h l) := ⟨W.inputs.box_pos.ne'⟩
  obtain ⟨μ, hμ0, e, -, hup⟩ := sample_window_mean W
  have hh := W.inputs.big.range.h_pos
  have hM := sample_disorder hh
  have hJ := (measurableSet_branchSet_iff W.sign hh I).2 W.meas
  have hs1 : (1 : ℝ) ≤ l * h := by linarith
  have hs0 : (0 : ℝ) < l * h := by linarith
  have q0 : (0 : ℝ) < (l * h) ^ (-(20 * (β / 100))) := Real.rpow_pos_of_pos hs0 _
  have q1 : (l * h : ℝ) ^ (-(20 * (β / 100))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have v0 : 0 < μ ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hμ0 _
  have mn := (torusCount_isCount (l := l) hM hJ).meas
  have hμ : ∫⁻ ω, torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω ∂noiseLaw l =
      ENNReal.ofReal μ := e
  rw [e, ENNReal.toReal_ofReal hμ0.le]
  rcases le_or_gt w ((l * h) ^ (-44 : ℝ)) with hw | hw
  · have v1 : 1 ≤ μ ^ (-(1 / 2) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hμ0 (sample_small hs1 hβ' hw hup) (by norm_num)
    calc _ ≤ ∫⁻ ω, (torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω +
          ENNReal.ofReal μ) ∂noiseLaw l :=
          lintegral_mono fun ω => add_le_add tsub_le_self tsub_le_self
      _ = ENNReal.ofReal (2 * μ) := by
          rw [lintegral_add_right _ measurable_const, hμ, lintegral_const, measure_univ, mul_one,
            ← ENNReal.ofReal_add hμ0.le hμ0.le, two_mul]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hμ0.le)
          have h2 : 0 ≤ 2 * C₁ + √(1 + C₁ + C₂) := by positivity
          nlinarith
  · obtain ⟨_, -, hi, hc, -, -, -, hd, -⟩ :=
      H1 sg h u w I l W hs hw _ sample_unit fun _ => zero_le_one
    have hp := H2 β D sg h u w I l hβ hβ' W
    rw [e, ENNReal.toReal_ofReal hμ0.le, ← ENNReal.ofReal_mul (by positivity)] at hp
    rw [e, ← ENNReal.ofReal_mul (by positivity)] at hd
    have v2 : (μ ^ (-(1 / 2) : ℝ)) ^ 2 * μ = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμ0.le]
      nth_rw 2 [← Real.rpow_one μ]
      rw [← Real.rpow_add hμ0]; norm_num
    have ht : (l * h : ℝ) ^ (-1 : ℝ) ≤ ((l * h) ^ (-(20 * (β / 100)))) ^ 2 := by
      rw [← Real.rpow_natCast ((l * h : ℝ) ^ (-(20 * (β / 100)))), ← Real.rpow_mul hs0.le]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
    have row := sample_variance_row hμ0 v2 v0.le q0.le q1 ht hC₁.le hC₂.le
    have key := sample_spread mn (hi.comp (fun _ p => p.1) fun _ => measurable_fst) hc
      (δ := ENNReal.ofReal (C₁ * (l * h) ^ (-(20 * (β / 100))) * μ))
      (x := ENNReal.ofReal (√(1 + C₁ + C₂) *
        (μ ^ (-(1 / 2) : ℝ) + (l * h) ^ (-(20 * (β / 100)))) * μ))
      (by rw [hμ]; exact ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top hd (by
        rw [hμ]
        refine (add_le_add le_rfl hp).trans ?_
        rw [← ENNReal.ofReal_add hμ0.le (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_pow (by positivity)]
        exact ENNReal.ofReal_le_ofReal row)
    rw [hμ] at key
    refine key.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ 2 * C₁ * μ ^ (-(1 / 2) : ℝ) * μ := by positivity
    have h2 : 0 ≤ 2 * (μ ^ (-(1 / 2) : ℝ) + (l * h) ^ (-(20 * (β / 100)))) * μ := by positivity
    linarith

/-! ### The probability of at least one state -/

/-- **The probability of at least one state, §70.3 [ss:conditional:3]**: "for all `μ`, the
probability of at least one state is `≥ c min(1, μ)`", with `c = 1/4`. -/
theorem sample_nonempty : ∃ D₀ : ℝ, ∀ β D : ℝ, 0 < β → β < 1 / 152 → D₀ ≤ D → ∃ s₀ : ℝ, 20 ≤ s₀ ∧
    ∀ (sg h u w : ℝ) (I : Set ℝ) (l : ℕ) [NeZero l], SampleWindow β D sg h u w I l → s₀ ≤ l * h →
      ENNReal.ofReal (min 1 (stateMean l sg h I).toReal / 4) ≤ noiseLaw l
        {ω | torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω ≠ 0} := by
  obtain ⟨D₁, H1⟩ := sample_boxes
  obtain ⟨C₂, hC₂, H2⟩ := sample_pairs
  obtain ⟨D₃, H3⟩ := sample_deviation
  obtain ⟨s₈, -, H8⟩ := small_pairs
  refine ⟨max D₁ D₃, fun β D hβ hβ' hD => ?_⟩
  obtain ⟨s₁, C₁, hs₁, hC₁, H1⟩ := H1 β D hβ hβ' ((le_max_left _ _).trans hD)
  obtain ⟨s₃, C₃, -, hC₃, H3⟩ := H3 β D hβ hβ' ((le_max_right _ _).trans hD)
  obtain ⟨s₄, r1⟩ := sample_large (C₁ + 2 * C₂) (e := 19 * (β / 100)) (by positivity)
  obtain ⟨s₅, r2⟩ := sample_large (2 * C₃) (e := β / 100 / 2) (by positivity)
  refine ⟨max (max s₁ s₃) (max s₈ (max s₄ s₅)),
    hs₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun sg h u w I l _ W hs => ?_⟩
  simp only [max_le_iff] at hs
  obtain ⟨⟨h1, h3⟩, h8, h4, h5⟩ := hs
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  have : NeZero (boxPeriod β h l) := ⟨W.inputs.box_pos.ne'⟩
  obtain ⟨μ, hμ0, e, -, -⟩ := sample_window_mean W
  have hh := W.inputs.big.range.h_pos
  have hM := sample_disorder hh
  have hJ := (measurableSet_branchSet_iff W.sign hh I).2 W.meas
  have hs1 : (1 : ℝ) ≤ l * h := by linarith
  have hs0 : (0 : ℝ) < l * h := by linarith
  have cn := torusCount_isCount (l := l) hM hJ
  have hμ : ∫⁻ ω, torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω ∂noiseLaw l =
      ENNReal.ofReal μ := e
  rw [e, ENNReal.toReal_ofReal hμ0.le]
  rcases le_or_gt w ((l * h) ^ (-44 : ℝ)) with hw | hw
  · have hp := H8 β D (β / 100) sg h u l W.sign (by linarith) h8 W.inputs w I W.pos hw W.outer
      W.meas (sample_volume W)
    have q1 : (l * h : ℝ) ^ (-8 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num)
    refine le_trans ?_ (count_prob_ge cn (by positivity) q1
      (by rw [hμ]; exact ENNReal.ofReal_ne_top) hp)
    rw [hμ, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := min_le_right 1 μ
    have := mul_le_mul_of_nonneg_right q1 hμ0.le
    linarith
  rcases le_or_gt μ ((l * h) ^ (β / 100)) with hm | hm
  · obtain ⟨_, -, hi, hc, -, -, -, hd, -⟩ :=
      H1 sg h u w I l W h1 hw _ sample_unit fun _ => zero_le_one
    have hp := H2 β D sg h u w I l hβ hβ' W
    rw [e, ENNReal.toReal_ofReal hμ0.le, ← ENNReal.ofReal_mul (by positivity)] at hp
    rw [e, ← ENNReal.ofReal_mul (by positivity)] at hd
    have q0 : (0 : ℝ) < (l * h) ^ (-(20 * (β / 100))) := Real.rpow_pos_of_pos hs0 _
    refine nonempty_ge cn (hi.comp (fun _ (p : ℝ≥0∞ × ℝ≥0∞) => p.1) fun _ => measurable_fst) hc
      hμ0 hμ (η := C₁ * (l * h) ^ (-(20 * (β / 100))) +
        C₂ * ((l * h) ^ (-1 : ℝ) * μ + (l * h) ^ (-(20 * (β / 100))))) (by positivity)
      ((sample_mid_row hs1 hβ hβ' hC₁.le hC₂.le hm).trans (r1 _ h4)) (hd.trans ?_)
      (hp.trans ?_)
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hμ0.le)
      exact le_add_of_nonneg_right (by positivity)
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hμ0.le)
      exact le_add_of_nonneg_left (by positivity)
  · have hd := H3 sg h u w I l W h3
    rw [e, ENNReal.toReal_ofReal hμ0.le] at hd
    have k := (frac_deviation (S := fun _ => 0) cn aemeasurable_const
      (ae_of_all _ fun _ => zero_le) (by rw [hμ]; exact (ENNReal.ofReal_pos.2 hμ0).ne')
      (by rw [hμ]; exact ENNReal.ofReal_ne_top)
      (η := ENNReal.ofReal (C₃ * (μ ^ (-(1 / 2) : ℝ) + (l * h) ^ (-(20 * (β / 100))))))
      (by rw [hμ]; exact hd)).1
    have hη : ENNReal.ofReal (C₃ * (μ ^ (-(1 / 2) : ℝ) + (l * h) ^ (-(20 * (β / 100))))) ≤
        ENNReal.ofReal (1 / 8) :=
      ENNReal.ofReal_le_ofReal ((sample_big_row hs1 hβ hC₃.le hm.le).trans (r2 _ h5))
    have h7 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 8) ≤ 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc ENNReal.ofReal (min 1 μ / 4) ≤ ENNReal.ofReal (1 / 4) :=
          ENNReal.ofReal_le_ofReal (by linarith [min_le_left 1 μ])
      _ ≤ _ := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
          (h7.trans (k.trans (add_le_add le_rfl hη)))

end AndersonEdge
