module

public import AndersonEdge.Across.Cover
public import AndersonEdge.Across.Host
public import AndersonEdge.Across.Mark
public import AndersonEdge.Radius.Window

/-!
# The intensity of the states of small radius

§68.4 [ss:lower:4]: the first bound of (68.8) [disp:lower:7], from the cells of width
`e^{-1.1c(u + 1)}` of a strip.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The cells of §68.4 [ss:lower:4]: a Borel window of a strip of width two is a finite disjoint
union of Borel sets, each within `w` of a test point of the strip. -/
theorem exists_test_cells {w : ℝ} (hw : 0 < w) (u : ℝ) {I : Set ℝ}
    (hI : I ⊆ Set.Icc (u - 1) (u + 1)) (hIm : MeasurableSet I) :
    ∃ (n : ℕ) (v : ℕ → ℝ) (J : ℕ → Set ℝ),
      I = ⋃ k ∈ Finset.range n, J k ∧ (∀ k < n, MeasurableSet (J k) ∧ |v k - u| ≤ 1 ∧
        ∀ x ∈ J k, |x - v k| ≤ w) ∧ ∑ k ∈ Finset.range n, volume (J k) = volume I := by
  have hk : ∀ k < ⌊2 / w⌋₊ + 1, (k : ℝ) * w ≤ 2 := fun k hk =>
    (le_div_iff₀ hw).1 ((Nat.le_floor_iff (by positivity)).1 (Nat.lt_succ_iff.1 hk))
  have hJm : ∀ k : ℕ, MeasurableSet (I ∩ Set.Ico (u - 1 + k * w) (u - 1 + k * w + w)) :=
    fun k => hIm.inter measurableSet_Ico
  have hU : I = ⋃ k ∈ Finset.range (⌊2 / w⌋₊ + 1),
      I ∩ Set.Ico (u - 1 + k * w) (u - 1 + k * w + w) := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_inter_iff, Set.mem_Ico]
    refine ⟨fun hx => ?_, fun ⟨_, _, hx, _⟩ => hx⟩
    obtain ⟨h1, h2⟩ := hI hx
    have h0 : 0 ≤ (x - (u - 1)) / w := div_nonneg (by linarith) hw.le
    have h3 := (le_div_iff₀ hw).1 (Nat.floor_le h0)
    have h4 := (div_lt_iff₀ hw).1 (Nat.lt_floor_add_one ((x - (u - 1)) / w))
    refine ⟨⌊(x - (u - 1)) / w⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor ?_), hx, ?_, ?_⟩
    · gcongr
      linarith
    · linarith
    · linarith
  refine ⟨⌊2 / w⌋₊ + 1, fun k => u - 1 + k * w,
    fun k => I ∩ Set.Ico (u - 1 + k * w) (u - 1 + k * w + w), hU, fun k hkn => ⟨hJm k, ?_, ?_⟩, ?_⟩
  · have h1 := hk k hkn
    have h2 : 0 ≤ (k : ℝ) * w := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rintro x ⟨-, h1, h2⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hd : ∀ i j : ℕ, i < j → Disjoint (I ∩ Set.Ico (u - 1 + i * w) (u - 1 + i * w + w))
        (I ∩ Set.Ico (u - 1 + j * w) (u - 1 + j * w + w)) := by
      intro i j hij
      refine Set.disjoint_left.2 ?_
      rintro x ⟨-, -, h1⟩ ⟨-, h2, -⟩
      have h3 : ((i : ℝ) + 1) * w ≤ j * w := by
        gcongr
        exact_mod_cast hij
      linarith
    conv_rhs => rw [hU]
    refine (measure_biUnion_finset (fun i _ j _ hij => ?_) fun k _ => hJm k).symm
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd i j h
    · exact (hd j i h).symm

/-- The exponents of (68.8) [disp:lower:7]: `2 - 99/2` against `-39`, with the number of sites of
the unit square; and the other thresholds of one cell. -/
theorem mark_scales {c C T₀ : ℝ} (hc : 0 < c) (hc' : c < 1 / 10) (hC : 0 < C) : ∃ us₀ : ℝ,
    ∀ us lam v : ℝ, us₀ ≤ us → 0 < lam → lam ≤ 1 / 20 → |v - us| ≤ 1 →
      T₀ ≤ c * v ∧ 1 ≤ c * v ∧ 40 ≤ Real.exp (4 * (c * v)) ∧
      C * (1 + |v|) * Real.exp (2 * (c * v)) * Real.exp (-(99 * (c * v))) ^ (1 / 2 : ℝ) ≤
        (2 * (unitRadius lam : ℝ) + 1) ^ 2 / 3 * (lam ^ 2 * Real.exp (-39 * (c * us))) := by
  refine ⟨1 + max (max 1 (T₀ / c)) (max (1 / c) (13 * C / c ^ 2)), ?_⟩
  intro us lam v hus hlam hlam' hv
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have hvm : max (max 1 (T₀ / c)) (max (1 / c) (13 * C / c ^ 2)) ≤ v := by linarith
  have v1 : 1 ≤ v := (le_max_left _ _).trans ((le_max_left _ _).trans hvm)
  have v2 : T₀ ≤ c * v := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).1 ((le_max_right _ _).trans ((le_max_left _ _).trans hvm))
  have v3 : 1 ≤ c * v := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).1 ((le_max_left _ _).trans ((le_max_right _ _).trans hvm))
  have v4 : 13 * C ≤ v * c ^ 2 :=
    (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans ((le_max_right _ _).trans hvm))
  have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
  have e4l : 40 ≤ Real.exp 4 := by
    rw [e4]
    calc (40 : ℝ) ≤ 2.7182818283 ^ 4 := by norm_num
      _ ≤ _ := by gcongr; exact Real.exp_one_gt_d9.le
  have e4u : Real.exp 4 ≤ 55 := by
    rw [e4]
    calc Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 55 := by norm_num
  refine ⟨v2, v3, e4l.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
  -- the number of sites of the unit square
  have hsq : 1 / 4 ≤ (2 * (unitRadius lam : ℝ) + 1) ^ 2 / 3 * lam ^ 2 := by
    have h1 : 1 / (2 * lam) < (unitRadius lam : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : 1 < ((unitRadius lam : ℝ) + 1) * (2 * lam) := (div_lt_iff₀ (by positivity)).1 h1
    have h3 : 19 / 20 ≤ (2 * (unitRadius lam : ℝ) + 1) * lam := by linarith
    have h4 : (19 / 20 : ℝ) ^ 2 ≤ ((2 * (unitRadius lam : ℝ) + 1) * lam) ^ 2 := by gcongr
    calc (1 / 4 : ℝ) ≤ (19 / 20) ^ 2 / 3 := by norm_num
      _ ≤ ((2 * (unitRadius lam : ℝ) + 1) * lam) ^ 2 / 3 := by gcongr
      _ = _ := by ring
  -- the exponent `8.5 T` against the factor `1 + v`
  have habs : 4 * (C * (1 + v)) ≤ Real.exp (8.5 * (c * v) - 4) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := 8.5 * (c * v)) (by linarith)
    have h2 : Real.exp (8.5 * (c * v)) ≤ 55 * Real.exp (8.5 * (c * v) - 4) := by
      calc Real.exp (8.5 * (c * v)) = Real.exp 4 * Real.exp (8.5 * (c * v) - 4) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ _ := by gcongr
    have h3 : 13 * C * v ≤ (c * v) ^ 2 := by
      calc 13 * C * v ≤ v * c ^ 2 * v := by gcongr
        _ = _ := by ring
    have h4 : C * 1 ≤ C * v := by gcongr
    linarith
  have hpow : Real.exp (-(99 * (c * v))) ^ (1 / 2 : ℝ) = Real.exp (-(49.5 * (c * v))) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hcu : c * us ≤ c * v + 1 / 10 := by nlinarith
  rw [abs_of_nonneg (by linarith : 0 ≤ v), hpow]
  calc C * (1 + v) * Real.exp (2 * (c * v)) * Real.exp (-(49.5 * (c * v)))
      = 1 / 4 * (4 * (C * (1 + v)) * Real.exp (-(47.5 * (c * v)))) := by
        rw [show -(47.5 * (c * v)) = 2 * (c * v) + -(49.5 * (c * v)) by ring, Real.exp_add]
        ring
    _ ≤ 1 / 4 * (Real.exp (8.5 * (c * v) - 4) * Real.exp (-(47.5 * (c * v)))) := by gcongr
    _ = 1 / 4 * Real.exp (8.5 * (c * v) - 4 + -(47.5 * (c * v))) := by rw [Real.exp_add]
    _ ≤ 1 / 4 * Real.exp (-39 * (c * us)) := by
        gcongr
        linarith
    _ ≤ (2 * (unitRadius lam : ℝ) + 1) ^ 2 / 3 * lam ^ 2 * Real.exp (-39 * (c * us)) := by gcongr
    _ = _ := by ring

/-- **The first bound of (68.8) [disp:lower:7]** on tori and on the plane, for every constant `c` at
which the rows of the physical test square hold. -/
theorem smallRadius {c us₀ d₁ : ℝ} (hc : 0 < c) (hc' : c < 1 / 10) (hd₁ : 0 < d₁)
    (h : ∀ us lam v : ℝ, us₀ ≤ us → 0 < lam → lam ^ 2 ≤ d₁ →
      lam ^ 2 * (us - edgeShift lam) ≤ d₁ → |v - us| ≤ 1 →
        ∃ (l : ℕ) (_ : NeZero l), HostRow c lam v l) :
    ∃ lam₀ u₀ : ℝ, 0 < lam₀ ∧ SmallRadiusAt c lam₀ u₀ d₁ := by
  obtain ⟨C, hC, hmark⟩ := mark_space
  obtain ⟨T₀, hT₀, hcov⟩ := small_cover
  obtain ⟨u1, h1⟩ := mark_scales (T₀ := T₀) hc hc' hC
  refine ⟨min (1 / 20) √d₁, max us₀ u1, lt_min (by norm_num) (Real.sqrt_pos.2 hd₁), ?_⟩
  intro lam hlam hlam' sg hsg u hu hd I hI hIm X hX
  have hl1 : lam ≤ 1 / 20 := hlam'.trans (min_le_left _ _)
  have hl2 : lam ^ 2 ≤ d₁ := by
    calc lam ^ 2 ≤ √d₁ ^ 2 := by gcongr; exact hlam'.trans (min_le_right _ _)
      _ = d₁ := Real.sq_sqrt hd₁.le
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hF : ∀ r : ℕ, MeasurableSet {e : ℝ | (fun (_ : ℝ) (r : ℕ) =>
      lam * r ≤ Real.exp (0.29 * (c * u))) e r} := fun r => MeasurableSet.const _
  have hm : ∀ r : ℕ, Measurable fun e : ℝ =>
      Space.ind (fun _ r => lam * r ≤ Real.exp (0.29 * (c * u))) e r :=
    fun r => measurable_const
  obtain ⟨n, v, J, hIJ, hJ, hsum⟩ :=
    exists_test_cells (Real.exp_pos (-(1.1 * (c * (u + 1))))) u hI hIm
  -- one cell
  have cell : ∀ k ∈ Finset.range n, X.intensity (invDisorder lam) (branchSet sg lam (J k))
      (Space.ind fun _ r => lam * r ≤ Real.exp (0.29 * (c * u))) ≤
        ENNReal.ofReal (lam ^ 2 * Real.exp (-39 * (c * u))) * volume (J k) := by
    intro k hk
    obtain ⟨hJm, hvu, hJw⟩ := hJ k (Finset.mem_range.1 hk)
    obtain ⟨s1, s2, s3, s4⟩ := h1 u lam (v k) ((le_max_right _ _).trans hu) hlam hl1 hvu
    obtain ⟨m, _, hrow⟩ := h u lam (v k) ((le_max_left _ _).trans hu) hlam hl2 hd hvu
    have hvu' := abs_le.1 hvu
    have hXm : X.SideGE m := by
      cases X with
      | plane => trivial
      | torus l hl =>
        refine le_trans ?_ (show 3 * Real.exp (6 * (c * (u + 1))) / lam ≤ (l : ℝ) from hX)
        rw [le_div_iff₀ hlam, mul_comm]
        refine hrow.side_le.trans ?_
        have : Real.exp (6 * (c * v k)) ≤ Real.exp (6 * (c * (u + 1))) := by
          gcongr; linarith [hvu'.2]
        linarith [Real.exp_pos (6 * (c * (u + 1)))]
    have hw : ∀ x ∈ J k, |x - v k| ≤ Real.exp (-(1.1 * (c * v k))) := fun x hx =>
      (hJw x hx).trans (by gcongr; linarith [hvu'.2])
    have hIoo : J k ⊆ Set.Ioo (v k - 1) (v k + 1) := by
      intro x hx
      have h3 : Real.exp (-(1.1 * (c * v k))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have h4 := abs_lt.1 ((hw x hx).trans_lt h3)
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    have h5 := hcov sg lam (v k) (c * v k) (c * u) hsg hlam hl1 s1
      (by rw [← mul_sub, abs_mul, abs_of_pos hc, abs_sub_comm]; nlinarith [abs_nonneg (v k - u)])
      m hrow.side_ge X hXm (J k) hw
    have hm0 : 2 * unitRadius lam + 1 ≤ m := by
      have h6 : lam * unitRadius lam ≤ 1 / 2 := by
        calc lam * unitRadius lam ≤ lam * (1 / (2 * lam)) := by
              gcongr; exact Nat.floor_le (by positivity)
          _ = 1 / 2 := by field_simp
      have h7 : lam * (2 * unitRadius lam + 1) ≤ lam * m := by
        nlinarith [s3.trans hrow.side_ge]
      exact_mod_cast le_of_mul_le_mul_left h7 hlam
    have h6 := X.intensity_le_markMean hM ((measurableSet_branchSet_iff hsg hlam _).2 hJm)
      (markMass_local lam (v k) (c * v k) sg m hm0) hF h5
    have h7 := h6.trans (hmark sg lam (v k) (c * v k) hsg hlam hl1 (by linarith) m
      (s3.trans hrow.side_ge) X hXm (J k) hIoo hJm)
    set κ : ℝ := (2 * (unitRadius lam : ℝ) + 1) ^ 2 / 3 with hκ
    have hκ0 : 0 < κ := by positivity
    have h8 : ENNReal.ofReal (C * (1 + |v k|) * Real.exp (2 * (c * v k))) *
        noiseLaw m {U | ¬FineGood lam (v k) (c * v k) U} ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal κ * ENNReal.ofReal (lam ^ 2 * Real.exp (-39 * (c * u))) := by
      rw [← ENNReal.ofReal_mul hκ0.le]
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal s4)
      rw [ENNReal.ofReal_mul (p := C * (1 + |v k|) * Real.exp (2 * (c * v k))) (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num)]
      gcongr
      exact hrow.good
    have h9 : ENNReal.ofReal κ * X.intensity (invDisorder lam) (branchSet sg lam (J k))
        (Space.ind fun _ r => lam * r ≤ Real.exp (0.29 * (c * u))) ≤ ENNReal.ofReal κ *
          (ENNReal.ofReal (lam ^ 2 * Real.exp (-39 * (c * u))) * volume (J k)) := by
      refine h7.trans ((mul_le_mul_left h8 _).trans (le_of_eq ?_))
      exact mul_assoc _ _ _
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hκ0).ne' ENNReal.ofReal_ne_top).1 h9
  have hU : branchSet sg lam I = ⋃ k ∈ Finset.range n, branchSet sg lam (J k) := by
    conv_lhs => rw [hIJ]
    simp only [branchSet, Set.image_iUnion]
  rw [hU]
  refine (X.intensity_biUnion_le hM
    (fun k hk => (measurableSet_branchSet_iff hsg hlam _).2 (hJ k hk).1) hm).trans ?_
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum cell

end AndersonEdge
