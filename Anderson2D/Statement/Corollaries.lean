module

public import Anderson2D.Count.WindowCover
public import Anderson2D.Count.PlaneSet
public import Anderson2D.Count.TorusSet
public import Anderson2D.Statement.Final

/-!
# The two corollaries of Theorem 1

The fixed intervals and the regular scale (2.8) [eq:joint] from Theorem 1 [thm:bulk], §2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-- The factor `M` of the number of windows is absorbed by half of the rate at `K_0`. -/
theorem corollaries_rate {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      M * Real.exp (-c * scale M 0) ≤ Real.exp (-(c / 2) * scale M 0) ∧
      M * Real.exp (-Real.exp (c * scale M 0)) ≤
        Real.exp (-Real.exp (c / 2 * scale M 0)) := by
  obtain ⟨M₀, h1, h⟩ := log_le_mul_scale (half_pos hc)
  refine ⟨M₀, h1, fun M hM => ?_⟩
  have hM0 : 0 < M := by linarith
  have hl := h M hM 0
  have hl0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  set x := c / 2 * scale M 0 with hx
  have hcx : c * scale M 0 = x + x := by rw [hx]; ring
  have h2 : Real.exp x * Real.exp x - Real.exp x ≥ x := by
    have h3 := Real.add_one_le_exp x
    nlinarith
  constructor
  · calc M * Real.exp (-c * scale M 0)
        = Real.exp (Real.log M + -c * scale M 0) := by rw [Real.exp_add, Real.exp_log hM0]
      _ ≤ _ := Real.exp_le_exp.2 (by rw [neg_mul, neg_mul, hcx, ← hx]; linarith)
  · calc M * Real.exp (-Real.exp (c * scale M 0))
        = Real.exp (Real.log M + -Real.exp (c * scale M 0)) := by
          rw [Real.exp_add, Real.exp_log hM0]
      _ ≤ _ := Real.exp_le_exp.2 (by rw [hcx, Real.exp_add]; linarith)

/-- The factor `M` at the regular scale: both exceptional rates at `K = M / h` are at most `e^{-(c
/ 2h) M}` up to a constant. -/
theorem corollaries_regular_rate {c h M : ℝ} (hc : 0 < c) (hh : 0 < h) (hM : 0 ≤ M) :
    M * (Real.exp (-c * (M / h)) + Real.exp (-Real.exp (c * (M / h)))) ≤
      4 * h / (Real.exp 1 * c) * Real.exp (-(c / (2 * h)) * M) := by
  set δ := c / (2 * h) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 : c * (M / h) = δ * M + δ * M := by rw [hδ]; field_simp; ring
  have h2 : Real.exp (-Real.exp (c * (M / h))) ≤ Real.exp (-c * (M / h)) := by
    rw [neg_mul, Real.exp_le_exp, neg_le_neg_iff]
    linarith [Real.add_one_le_exp (c * (M / h))]
  have h3 : M * Real.exp (-(δ * M)) ≤ 1 / (Real.exp 1 * δ) := by
    have h4 := Real.add_one_le_exp (δ * M - 1)
    rw [sub_add_cancel, Real.exp_sub, le_div_iff₀ (Real.exp_pos 1)] at h4
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have h5 : Real.exp (-c * (M / h)) = Real.exp (-(δ * M)) * Real.exp (-(δ * M)) := by
    rw [← Real.exp_add, neg_mul, h1]
    ring_nf
  have h6 : 4 * h / (Real.exp 1 * c) = 2 * (1 / (Real.exp 1 * δ)) := by
    rw [hδ]
    field_simp
    ring
  rw [h6, neg_mul δ M]
  calc M * (Real.exp (-c * (M / h)) + Real.exp (-Real.exp (c * (M / h))))
      ≤ M * (Real.exp (-c * (M / h)) + Real.exp (-c * (M / h))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hM
    _ = 2 * (M * Real.exp (-(δ * M))) * Real.exp (-(δ * M)) := by rw [h5]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 zero_le_two)
        (Real.exp_pos _).le

/-- The windows used for `[α, β] ⊆ I_κ` and a subinterval `[α', β']` on which the height is at
most `H`: a cover by at most `10 M` windows, and `k` disjoint windows with `k ≳ M`. -/
theorem corollaries_windows {κ M H α β α' β' : ℝ} (hκ : 0 < κ) (hM : 1 ≤ M)
    (hα : -4 + κ ≤ α) (hβ : β ≤ 4 - κ) (hlen : height M 0 / M ≤ β - α)
    (hα' : α ≤ α') (hαβ' : α' < β') (hβ' : β' ≤ β)
    (hH : ∀ v ∈ Set.Icc α' β', height M v ≤ H) (hMH : 3 * H / (β' - α') ≤ M) :
    ∃ (N k : ℕ) (E : Fin N → ℝ) (F : Fin k → ℝ), (N : ℝ) ≤ 10 * M ∧
      (∀ c : ℝ, 0 < c → c * (β' - α') / (3 * H) ≤ k * (c / M)) ∧
      (∀ i, E i ∈ Set.Icc α β) ∧ (∀ i, energyWindow M (1 / 2) (E i) ⊆ Set.Icc α β) ∧
      Set.Icc α β ⊆ ⋃ i, energyWindow M (1 / 2) (E i) ∧
      (∀ j, F j ∈ Set.Icc α β) ∧ (∀ j, energyWindow M (1 / 2) (F j) ⊆ Set.Icc α β) ∧
      Pairwise fun i j =>
        Disjoint (energyWindow M (1 / 2) (F i)) (energyWindow M (1 / 2) (F j)) := by
  have hM0 : 0 < M := by linarith
  obtain ⟨N, E, hN, hEJ, hEs, hEc⟩ := windowCover_exists hM hlen
  obtain ⟨F, hFJ, hFs, hFd⟩ := windowCover_packing hM0 hαβ'.le hH
  have hsub : Set.Icc α' β' ⊆ Set.Icc α β := Set.Icc_subset_Icc hα' hβ'
  have hH1 : 1 ≤ H := (one_le_height M α').trans (hH α' ⟨le_rfl, hαβ'.le⟩)
  have hH0 : 0 < H := by linarith
  have hd : 0 < β' - α' := sub_pos.2 hαβ'
  refine ⟨N, _, E, F, ?_, fun c hc => ?_, hEJ, hEs, hEc, fun j => hsub (hFJ j),
    fun j => (hFs j).trans hsub, hFd⟩
  · have h1 : M * (β - α) ≤ M * 8 := mul_le_mul_of_nonneg_left (by linarith) hM0.le
    linarith
  · have hx : 1 ≤ M * (β' - α') / (3 * H) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact (div_le_iff₀ hd).1 hMH
    have h2 := Nat.lt_floor_add_one (2 * M * (β' - α') / (3 * H))
    have h3 : 2 * M * (β' - α') / (3 * H) = 2 * (M * (β' - α') / (3 * H)) := by ring
    have h4 : M * (β' - α') / (3 * H) ≤ (⌊2 * M * (β' - α') / (3 * H)⌋₊ : ℝ) := by linarith
    calc c * (β' - α') / (3 * H) = M * (β' - α') / (3 * H) * (c / M) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)

/-- The length condition of the cover holds for large `M`. -/
private theorem corollaries_len {d : ℝ} (hd : 0 < d) :
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → height M 0 / M ≤ d := by
  obtain ⟨M₀, h1, h⟩ := log_le_mul_scale hd
  refine ⟨max M₀ (Real.exp 1), lt_max_of_lt_left h1, fun M hM => ?_⟩
  have hM1 : Real.exp 1 ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := (Real.exp_pos 1).trans_le hM1
  have h2 := h M ((le_max_left _ _).trans hM) 0
  have h3 : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]
    exact hM1
  have h4 : 0 < height M 0 := zero_lt_one.trans_le (one_le_height M 0)
  have h5 : 1 ≤ d * (M / height M 0) := h3.trans h2
  rw [div_le_iff₀ hM0]
  rw [← mul_div_assoc, le_div_iff₀ h4] at h5
  linarith

/-- A quarter of `[α, β]` stays at distance `(β - α) / 4` from zero. -/
private theorem corollaries_away {α β : ℝ} (h : α < β) :
    ∃ α' β' : ℝ, α ≤ α' ∧ β' ≤ β ∧ β' - α' = (β - α) / 4 ∧
      ∀ v ∈ Set.Icc α' β', (β - α) / 4 ≤ |v| := by
  rcases le_total 0 (α + β) with h0 | h0
  · refine ⟨β - (β - α) / 4, β, by linarith, le_rfl, by ring, fun v hv => ?_⟩
    exact le_trans (by linarith [hv.1]) (le_abs_self v)
  · refine ⟨α, α + (β - α) / 4, le_rfl, by linarith, by ring, fun v hv => ?_⟩
    exact le_trans (by linarith [hv.2]) (neg_le_abs v)

/-- Fixed intervals crossing zero, §2 [sec:intro], from Theorem 1 [thm:bulk]. -/
theorem fixedInterval_of_bulk (h : BulkTheorem) : FixedIntervalTarget := by
  intro κ B hκ hκ4 hB
  obtain ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, -, hM₀, hbulk⟩ :=
    h κ (1 / 2) B hκ hκ4 (by norm_num) hB
  refine ⟨cLow, cHigh, c / 2, hl, hlh, half_pos hc, fun α β hα hαβ hβ => ?_⟩
  have hd : 0 < β - α := sub_pos.2 hαβ
  obtain ⟨α', β', hα', hβ', hd', haway⟩ := corollaries_away hαβ
  obtain ⟨M₁, -, hlen⟩ := corollaries_len hd
  obtain ⟨M₂, -, hrate⟩ := corollaries_rate hc
  set H := 1 + max (Real.log (1 / ((β - α) / 4))) 0 with hH
  have hH0 : 0 < H := add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
  refine ⟨c * (β' - α') / (3 * H), 10 * C, max (max M₀ M₁) (max M₂ (3 * H / (β' - α'))),
    by rw [hd']; positivity, by positivity, lt_max_of_lt_left (lt_max_of_lt_left hM₀),
    fun M hM => ?_⟩
  have hMa : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMb : M₁ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMc : M₂ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMd : 3 * H / (β' - α') ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨N, k, E, F, hN, hk, hEJ, hEs, hEc, hFJ, hFs, hFd⟩ :=
    corollaries_windows hκ hM1 hα hβ (hlen M hMb) hα' (by linarith) hβ'
      (fun v hv => windowCover_height_away hM0 (by positivity) (haway v hv)) hMd
  obtain ⟨hr1, hr2⟩ := hrate M hMc
  obtain ⟨hcount, -, -, -, -, -, -, hplane⟩ := hbulk M hMa
  have hJ : Set.Icc α β ⊆ bulk κ := Set.Icc_subset_Icc hα hβ
  have hHE : ∀ i, height M (E i) ≤ 1 + Real.log M := fun i => height_le_one_add_log hM1 _
  have hq1 : (N : ℝ) * (C * Real.exp (-c * (M / (1 + Real.log M)))) ≤
      10 * C * Real.exp (-(c / 2) * scale M 0) := by
    rw [← scale_zero hM1]
    calc (N : ℝ) * (C * Real.exp (-c * scale M 0))
        ≤ 10 * M * (C * Real.exp (-c * scale M 0)) := by gcongr
      _ = 10 * C * (M * Real.exp (-c * scale M 0)) := by ring
      _ ≤ _ := by gcongr
  have hq2 : (N : ℝ) * (C * Real.exp (-Real.exp (c * (M / (1 + Real.log M))))) ≤
      10 * C * Real.exp (-Real.exp (c / 2 * scale M 0)) := by
    rw [← scale_zero hM1]
    calc (N : ℝ) * (C * Real.exp (-Real.exp (c * scale M 0)))
        ≤ 10 * M * (C * Real.exp (-Real.exp (c * scale M 0))) := by gcongr
      _ = 10 * C * (M * Real.exp (-Real.exp (c * scale M 0))) := by ring
      _ ≤ _ := by gcongr
  refine ⟨?_, fun l _ hside => ?_⟩
  · obtain ⟨h1, h2⟩ := planeSet_of_windows hM0 hc hC hHE hEs hEc hFs hFd
      (fun i => hplane _ (hJ (hEJ i))) (fun j => hplane _ (hJ (hFJ j)))
    exact ⟨planeSet_mono (hk c hc) hq1 h1, planeSet_mono (hk c hc) hq2 h2⟩
  · have hs : ∀ v, Real.exp (B * scale M v) ≤ (l : ℝ) := fun v =>
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (scale_bounds hM0 v).2 hB.le)).trans hside
    obtain ⟨h1, h2⟩ := torusSet_of_windows (l := l) hM0 hc hC hHE hEs hEc hFs hFd
      (fun i => hcount _ (hJ (hEJ i)) l (hs _)) (fun j => hcount _ (hJ (hFJ j)) l (hs _))
    exact ⟨torusSet_mono (hk c hc) hq1 h1, torusSet_mono (hk c hc) hq2 h2⟩

/-- The regular scale (2.8) [eq:joint] at one `B`, on the plane and on tori with
`l ≥ e^{BM}`, from Theorem 1 [thm:bulk]. -/
private theorem corollaries_regular (h : BulkTheorem) {α β B : ℝ} (hαβ : α < β)
    (hI : (0 < α ∧ β < 4) ∨ (-4 < α ∧ β < 0)) (hB : 0 < B) :
    ∃ aI bI CI cI MI : ℝ, 0 < aI ∧ 0 < bI ∧ 0 < CI ∧ 0 < cI ∧ 1 < MI ∧ ∀ M : ℝ, MI ≤ M →
      planeSetBound M (Set.Icc α β)
        (fun _ ψ => planeHalfMassWithin ψ (Real.exp (bI * M)) ∨
          ¬planeHalfMassWithin ψ (Real.exp (CI * M))) cI (CI * Real.exp (-aI * M)) ∧
      ∀ (l : ℕ) [NeZero l], Real.exp (B * M) ≤ (l : ℝ) →
        torusSetBound l M (Set.Icc α β)
          (fun _ ψ => halfMassWithin ψ (Real.exp (bI * M)) ∨
            ¬halfMassWithin ψ (Real.exp (CI * M))) cI (CI * Real.exp (-aI * M)) := by
  obtain ⟨κ, δ, hκ, hκ4, hδ, hα, hβ, haway⟩ : ∃ κ δ : ℝ, 0 < κ ∧ κ < 4 ∧ 0 < δ ∧
      -4 + κ ≤ α ∧ β ≤ 4 - κ ∧ ∀ v ∈ Set.Icc α β, δ ≤ |v| := by
    rcases hI with ⟨h0, h4⟩ | ⟨h4, h0⟩
    · exact ⟨4 - β, α, by linarith, by linarith, h0, by linarith, by linarith,
        fun v hv => hv.1.trans (le_abs_self v)⟩
    · exact ⟨4 + α, -β, by linarith, by linarith, by linarith, by linarith, by linarith,
        fun v hv => (neg_le_neg hv.2).trans (neg_le_abs v)⟩
  obtain ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, -, hM₀, hbulk⟩ :=
    h κ (1 / 2) B hκ hκ4 (by norm_num) hB
  have hd : 0 < β - α := sub_pos.2 hαβ
  obtain ⟨M₁, -, hlen⟩ := corollaries_len hd
  set H := 1 + max (Real.log (1 / δ)) 0 with hH
  have hH0 : 0 < H := add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
  set D := max cHigh (10 * C * (4 * H / (Real.exp 1 * c))) with hD
  have hD0 : 0 < D := lt_max_of_lt_left (hl.trans hlh)
  refine ⟨c / (2 * H), cLow / H, D, c * (β - α) / (3 * H),
    max (max M₀ M₁) (3 * H / (β - α)), by positivity, by positivity, hD0, by positivity,
    lt_max_of_lt_left (lt_max_of_lt_left hM₀), fun M hM => ?_⟩
  have hMa : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMb : M₁ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMd : 3 * H / (β - α) ≤ M := (le_max_right _ _).trans hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hht : ∀ v ∈ Set.Icc α β, height M v ≤ H := fun v hv =>
    windowCover_height_away hM0 hδ (haway v hv)
  obtain ⟨N, k, E, F, hN, hk, hEJ, hEs, hEc, hFJ, hFs, hFd⟩ :=
    corollaries_windows hκ hM1 hα hβ (hlen M hMb) le_rfl hαβ le_rfl hht hMd
  obtain ⟨hcount, -, -, -, -, -, -, hplane⟩ := hbulk M hMa
  have hJ : Set.Icc α β ⊆ bulk κ := Set.Icc_subset_Icc hα hβ
  have hb : ∀ v ∈ Set.Icc α β, cLow / H * M ≤ cLow * scale M v := fun v hv => by
    have h1 : M / H ≤ scale M v :=
      div_le_div_of_nonneg_left hM0.le (zero_lt_one.trans_le (one_le_height M v)) (hht v hv)
    calc cLow / H * M = cLow * (M / H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hl.le
  have hD' : ∀ v ∈ Set.Icc α β, cHigh * scale M v ≤ D * M := fun v _ =>
    mul_le_mul (le_max_left _ _) (scale_bounds hM0 v).2 (scale_bounds hM0 v).1.le hD0.le
  have hq : (N : ℝ) * (C * Real.exp (-c * (M / H))) +
      N * (C * Real.exp (-Real.exp (c * (M / H)))) ≤ D * Real.exp (-(c / (2 * H)) * M) := by
    calc (N : ℝ) * (C * Real.exp (-c * (M / H))) + N * (C * Real.exp (-Real.exp (c * (M / H))))
        = N * (C * (Real.exp (-c * (M / H)) + Real.exp (-Real.exp (c * (M / H))))) := by ring
      _ ≤ 10 * M * (C * (Real.exp (-c * (M / H)) + Real.exp (-Real.exp (c * (M / H))))) := by
          gcongr
      _ = 10 * C * (M * (Real.exp (-c * (M / H)) + Real.exp (-Real.exp (c * (M / H))))) := by
          ring
      _ ≤ 10 * C * (4 * H / (Real.exp 1 * c) * Real.exp (-(c / (2 * H)) * M)) :=
          mul_le_mul_of_nonneg_left (corollaries_regular_rate hc hH0 hM0.le) (by positivity)
      _ = 10 * C * (4 * H / (Real.exp 1 * c)) * Real.exp (-(c / (2 * H)) * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hHE : ∀ i, height M (E i) ≤ H := fun i => hht _ (hEJ i)
  refine ⟨?_, fun l _ hside => ?_⟩
  · obtain ⟨h1, h2⟩ := planeSet_of_windows hM0 hc hC hHE hEs hEc hFs hFd
      (fun i => hplane _ (hJ (hEJ i))) (fun j => hplane _ (hJ (hFJ j)))
    exact planeSet_mono (hk c hc) hq
      (planeSet_radii hb hD' (by positivity) (by positivity) h1 h2)
  · have hs : ∀ v, Real.exp (B * scale M v) ≤ (l : ℝ) := fun v =>
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (scale_bounds hM0 v).2 hB.le)).trans hside
    obtain ⟨h1, h2⟩ := torusSet_of_windows (l := l) hM0 hc hC hHE hEs hEc hFs hFd
      (fun i => hcount _ (hJ (hEJ i)) l (hs _)) (fun j => hcount _ (hJ (hFJ j)) l (hs _))
    exact torusSet_mono (hk c hc) hq (torusSet_radii hM0 hb hD' h1 h2)

/-- The regular scale (2.8) [eq:joint] from Theorem 1 [thm:bulk]. -/
theorem regularScale_of_bulk (h : BulkTheorem) : RegularScaleTarget := by
  intro α β hαβ hI
  constructor
  · obtain ⟨aI, bI, CI, cI, MI, h1, h2, h3, h4, h5, h6⟩ :=
      corollaries_regular h hαβ hI one_pos
    exact ⟨aI, bI, CI, cI, MI, h1, h2, h3, h4, h5, fun M hM => (h6 M hM).1⟩
  · intro B hB
    obtain ⟨aI, bI, CI, cI, MI, h1, h2, h3, h4, h5, h6⟩ := corollaries_regular h hαβ hI hB
    exact ⟨aI, bI, CI, cI, MI, h1, h2, h3, h4, h5, fun M hM => (h6 M hM).2⟩

/-! ### Checks at concrete parameters -/

/-- Bounds of `e⁴`. -/
private theorem corollaries_exp_four : (54 : ℝ) < Real.exp 4 ∧ Real.exp 4 < 55 := by
  have h : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [h]
  constructor
  · calc (54 : ℝ) < 2.7182818283 ^ 4 := by norm_num
      _ < _ := by gcongr
  · calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
      _ < 55 := by norm_num

/-- `h(0) = 5` at `M = e⁴`. -/
private theorem corollaries_height_exp_four : height (Real.exp 4) 0 = 5 := by
  simp only [height, abs_zero, zero_add, one_div, inv_inv, Real.log_exp]
  norm_num

-- the rates at `c = 1`
example : ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
    M * Real.exp (-1 * scale M 0) ≤ Real.exp (-(1 / 2) * scale M 0) ∧
    M * Real.exp (-Real.exp (1 * scale M 0)) ≤ Real.exp (-Real.exp (1 / 2 * scale M 0)) :=
  corollaries_rate one_pos

-- the rate at the regular scale at `c = 1`, `h = 2`, `M = 10`
example : (10 : ℝ) * (Real.exp (-1 * (10 / 2)) + Real.exp (-Real.exp (1 * (10 / 2)))) ≤
    4 * 2 / (Real.exp 1 * 1) * Real.exp (-(1 / (2 * 2)) * 10) :=
  corollaries_regular_rate one_pos two_pos (by norm_num)

/- The windows at `κ = 1`, `M = e⁴`, `[α, β] = [-1/2, 1/2]`, `[α', β'] = [1/4, 1/2]`,
`H = 1 + log 4`: every premise holds, and both families of windows are nonempty. -/
example : ∃ (N k : ℕ) (E : Fin N → ℝ) (F : Fin k → ℝ), 0 < N ∧ 0 < k ∧
    (N : ℝ) ≤ 10 * Real.exp 4 ∧
    Set.Icc (-1 / 2) (1 / 2) ⊆ ⋃ i, energyWindow (Real.exp 4) (1 / 2) (E i) ∧
    (∀ j, energyWindow (Real.exp 4) (1 / 2) (F j) ⊆ Set.Icc (-1 / 2) (1 / 2)) ∧
    Pairwise fun i j => Disjoint (energyWindow (Real.exp 4) (1 / 2) (F i))
      (energyWindow (Real.exp 4) (1 / 2) (F j)) := by
  have h4 : Real.log (1 / (1 / 4)) = 2 * Real.log 2 := by
    rw [show (1 / (1 / 4) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h5 := corollaries_exp_four.1
  obtain ⟨N, k, E, F, hN, hk, -, -, hEc, -, hFs, hFd⟩ :=
    corollaries_windows (κ := 1) (M := Real.exp 4)
      (H := 1 + max (Real.log (1 / (1 / 4))) 0) (α := -1 / 2) (β := 1 / 2) (α' := 1 / 4)
      (β' := 1 / 2) one_pos (by linarith) (by norm_num) (by norm_num)
      (by
        rw [corollaries_height_exp_four, div_le_iff₀ (Real.exp_pos 4)]
        linarith)
      (by norm_num) (by norm_num) le_rfl
      (fun v hv => windowCover_height_away (Real.exp_pos 4) (by norm_num)
        (hv.1.trans (le_abs_self v)))
      (by
        rw [h4, max_eq_left (by linarith), div_le_iff₀ (by norm_num)]
        linarith)
  have hN0 : 0 < N := by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hEc (show (0 : ℝ) ∈ _ by constructor <;> norm_num))
    exact i.pos
  have hk0 : 0 < k := by
    have h6 := hk 1 one_pos
    have h7 : (0 : ℝ) < 1 * (1 / 2 - 1 / 4) / (3 * (1 + max (Real.log (1 / (1 / 4))) 0)) := by
      have : (0 : ℝ) < 1 + max (Real.log (1 / (1 / 4))) 0 :=
        add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
      exact div_pos (by norm_num) (by linarith)
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at h6
      exact absurd h6 (not_le.2 h7)
    · exact h0
  exact ⟨N, k, E, F, hN0, hk0, hN, hEc, hFs, hFd⟩

/- The premises of the passage from windows to intervals, on the plane and on a torus of side
`n > 1`, hold together at one `M ≥ e⁴` for `κ = B = 1`, `[α, β] = [-1/2, 1/2]`, with `N > 0`
windows in the cover and `k > 0` in the packing. -/
example (h : BulkTheorem) : ∃ (cLow cHigh c C M : ℝ) (n : ℕ) (_ : NeZero n) (N k : ℕ)
    (E : Fin N → ℝ) (F : Fin k → ℝ), 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < C ∧
      Real.exp 4 ≤ M ∧ 1 < n ∧ 0 < N ∧ 0 < k ∧ (∀ i, height M (E i) ≤ 1 + Real.log M) ∧
      (∀ i, energyWindow M (1 / 2) (E i) ⊆ Set.Icc (-1 / 2) (1 / 2)) ∧
      Set.Icc (-1 / 2) (1 / 2) ⊆ ⋃ i, energyWindow M (1 / 2) (E i) ∧
      (∀ j, energyWindow M (1 / 2) (F j) ⊆ Set.Icc (-1 / 2) (1 / 2)) ∧
      (Pairwise fun i j =>
        Disjoint (energyWindow M (1 / 2) (F i)) (energyWindow M (1 / 2) (F j))) ∧
      (∀ i, planeCountBound M (1 / 2) (E i) cLow cHigh c C) ∧
      (∀ j, planeCountBound M (1 / 2) (F j) cLow cHigh c C) ∧
      (∀ i, countBound n M (1 / 2) (E i) cLow cHigh c C) ∧
      ∀ j, countBound n M (1 / 2) (F j) cLow cHigh c C := by
  obtain ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, -, hM₀, hbulk⟩ :=
    h 1 (1 / 2) 1 one_pos (by norm_num) (by norm_num) one_pos
  obtain ⟨M₁, -, hlen⟩ := corollaries_len one_pos
  obtain ⟨α', β', hα', hβ', hd', haway⟩ :=
    corollaries_away (show (-1 / 2 : ℝ) < 1 / 2 by norm_num)
  set H := 1 + max (Real.log (1 / ((1 / 2 - -1 / 2) / 4))) 0 with hH
  have hH0 : 0 < H := add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)
  set M := max (max M₀ M₁) (max (Real.exp 4) (3 * H / (β' - α'))) with hMdef
  have hMa : M₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMb : M₁ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hMc : Real.exp 4 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMd : 3 * H / (β' - α') ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM1 : 1 ≤ M := by linarith [corollaries_exp_four.1]
  have hM0 : 0 < M := by linarith
  obtain ⟨N, k, E, F, -, hk, hEJ, hEs, hEc, hFJ, hFs, hFd⟩ :=
    corollaries_windows (κ := 1) one_pos hM1 (by norm_num) (by norm_num)
      ((hlen M hMb).trans (by norm_num)) hα' (by linarith) hβ'
      (fun v hv => windowCover_height_away hM0 (by norm_num) (haway v hv)) hMd
  obtain ⟨hcount, -, -, -, -, -, -, hplane⟩ := hbulk M hMa
  have hJ : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ bulk 1 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hn : 1 < ⌈Real.exp M⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one]
    exact Real.one_lt_exp_iff.2 hM0
  have hside : ∀ v, Real.exp (1 * scale M v) ≤ (⌈Real.exp M⌉₊ : ℝ) := fun v =>
    (Real.exp_le_exp.2 (by rw [one_mul]; exact (scale_bounds hM0 v).2)).trans (Nat.le_ceil _)
  have : NeZero ⌈Real.exp M⌉₊ := ⟨(zero_lt_one.trans hn).ne'⟩
  have hN : 0 < N := by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hEc (show (0 : ℝ) ∈ _ by constructor <;> norm_num))
    exact i.pos
  have hk0 : 0 < k := by
    have h1 := hk 1 one_pos
    have h2 : 0 < 1 * (β' - α') / (3 * H) := by rw [hd']; positivity
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at h1
      exact absurd h1 (not_le.2 h2)
    · exact h0
  exact ⟨cLow, cHigh, c, C, M, _, this, N, k, E, F, hl, hlh, hc, hC, hMc, hn, hN, hk0,
    fun i => height_le_one_add_log hM1 _, hEs, hEc, hFs, hFd,
    fun i => hplane _ (hJ (hEJ i)), fun j => hplane _ (hJ (hFJ j)),
    fun i => hcount _ (hJ (hEJ i)) _ (hside _), fun j => hcount _ (hJ (hFJ j)) _ (hside _)⟩

/- The fixed interval `[-1/2, 1/2]` at `κ = B = 1` and one `M ≥ e⁴`: the two bounds on the plane
and on a torus of side `n > 1`. -/
example (h : BulkTheorem) : ∃ (cLow cHigh c cJ CJ M : ℝ) (n : ℕ) (_ : NeZero n),
    0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < cJ ∧ 0 < CJ ∧ Real.exp 4 ≤ M ∧ 1 < n ∧
      planeSetBound M (Set.Icc (-1 / 2) (1 / 2))
        (fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow * scale M e)))
        cJ (CJ * Real.exp (-c * scale M 0)) ∧
      planeSetBound M (Set.Icc (-1 / 2) (1 / 2))
        (fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e)))
        cJ (CJ * Real.exp (-Real.exp (c * scale M 0))) ∧
      torusSetBound n M (Set.Icc (-1 / 2) (1 / 2))
        (fun e ψ => halfMassWithin ψ (Real.exp (cLow * scale M e)))
        cJ (CJ * Real.exp (-c * scale M 0)) ∧
      torusSetBound n M (Set.Icc (-1 / 2) (1 / 2))
        (fun e ψ => ¬halfMassWithin ψ (Real.exp (cHigh * scale M e)))
        cJ (CJ * Real.exp (-Real.exp (c * scale M 0))) := by
  obtain ⟨cLow, cHigh, c, hl, hlh, hc, hJ⟩ :=
    fixedInterval_of_bulk h 1 1 one_pos (by norm_num) one_pos
  obtain ⟨cJ, CJ, MJ, hcJ, hCJ, -, hM⟩ :=
    hJ (-1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  set M := max MJ (Real.exp 4) with hMdef
  have hMc : Real.exp 4 ≤ M := le_max_right _ _
  have hM0 : 0 < M := (Real.exp_pos 4).trans_le hMc
  have hn : 1 < ⌈Real.exp (1 * M)⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one, one_mul]
    exact Real.one_lt_exp_iff.2 hM0
  have : NeZero ⌈Real.exp (1 * M)⌉₊ := ⟨(zero_lt_one.trans hn).ne'⟩
  obtain ⟨⟨h1, h2⟩, htorus⟩ := hM M (le_max_left _ _)
  obtain ⟨h3, h4⟩ := htorus ⌈Real.exp (1 * M)⌉₊ (Nat.le_ceil _)
  exact ⟨cLow, cHigh, c, cJ, CJ, M, _, this, hl, hlh, hc, hcJ, hCJ, hMc, hn, h1, h2, h3, h4⟩

/- The regular scale on `I = [1, 2]`: the bound on the plane, and on a torus of side `n > 1` at
`B = 1`, each at one `M ≥ 4`. -/
example (h : BulkTheorem) :
    (∃ aI bI CI cI M : ℝ, 0 < aI ∧ 0 < bI ∧ 0 < CI ∧ 0 < cI ∧ 4 ≤ M ∧
      planeSetBound M (Set.Icc 1 2)
        (fun _ ψ => planeHalfMassWithin ψ (Real.exp (bI * M)) ∨
          ¬planeHalfMassWithin ψ (Real.exp (CI * M)))
        cI (CI * Real.exp (-aI * M))) ∧
    ∃ (aI bI CI cI M : ℝ) (n : ℕ) (_ : NeZero n),
      0 < aI ∧ 0 < bI ∧ 0 < CI ∧ 0 < cI ∧ 4 ≤ M ∧ 1 < n ∧
        torusSetBound n M (Set.Icc 1 2)
          (fun _ ψ => halfMassWithin ψ (Real.exp (bI * M)) ∨
            ¬halfMassWithin ψ (Real.exp (CI * M)))
          cI (CI * Real.exp (-aI * M)) := by
  obtain ⟨hp, ht⟩ :=
    regularScale_of_bulk h 1 2 (by norm_num) (Or.inl ⟨one_pos, by norm_num⟩)
  constructor
  · obtain ⟨aI, bI, CI, cI, MI, h1, h2, h3, h4, -, hM⟩ := hp
    exact ⟨aI, bI, CI, cI, max MI 4, h1, h2, h3, h4, le_max_right _ _, hM _ (le_max_left _ _)⟩
  · obtain ⟨aI, bI, CI, cI, MI, h1, h2, h3, h4, -, hM⟩ := ht 1 one_pos
    set M := max MI 4 with hMdef
    have hM4 : 4 ≤ M := le_max_right _ _
    have hn : 1 < ⌈Real.exp (1 * M)⌉₊ := by
      rw [Nat.lt_ceil, Nat.cast_one, one_mul]
      exact Real.one_lt_exp_iff.2 (by linarith)
    have : NeZero ⌈Real.exp (1 * M)⌉₊ := ⟨(zero_lt_one.trans hn).ne'⟩
    exact ⟨aI, bI, CI, cI, M, _, this, h1, h2, h3, h4, hM4, hn,
      hM M (le_max_left _ _) _ (Nat.le_ceil _)⟩

-- both corollaries from the two rows of Proposition 19 [prop:sharp]
example (hT : ∀ κ : ℝ, 0 < κ → κ < 4 → Native.SharpEntryHyp κ)
    (hS : ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a → SharpSpectralHyp κ a) :
    BulkTheorem ∧ FixedIntervalTarget ∧ RegularScaleTarget :=
  have h := bulkTheorem_of_sharp hT hS
  ⟨h, fixedInterval_of_bulk h, regularScale_of_bulk h⟩

#print axioms corollaries_rate
#print axioms corollaries_regular_rate
#print axioms corollaries_windows
#print axioms fixedInterval_of_bulk
#print axioms regularScale_of_bulk

end Anderson2D
