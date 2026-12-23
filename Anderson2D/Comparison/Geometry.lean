module

public import Anderson2D.Sampling.Exposed
public import Anderson2D.Transmission.Params

/-!
# The geometry of the comparison across one annulus, §46.1

Samples of the exposed law, the max-distance balls, the annulus about a probe and its two
parts, the probe-free translates, the tiles and their levels, the radial test, the cut ends,
the radii of the mask iteration, and the parameter rows of §46 for all large `M`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-- A sample of the exposed law: potential and strength vectors on the torus of side `N`. -/
abbrev Sample (N : ℕ) := (Site N → ℝ) × (Site N → ℝ)

section Geometry

variable {N : ℕ} [NeZero N]

/-- The closed max-distance ball `B_∞(i, h)` of §46.1. -/
def maxBall (i : Site N) (h : ℝ) : Finset (Site N) :=
  Finset.univ.filter fun o => (torusDist i o : ℝ) ≤ h

/-- The annulus `Z = {o ∈ O : 2h ≤ d(i, o) ≤ 4h}` of Lemma 28. -/
def annulus (P : ℕ) (c₀ i : Site N) (h : ℝ) : Finset (Site N) :=
  (candSet N P c₀).filter fun o => 2 * h ≤ (torusDist i o : ℝ) ∧ (torusDist i o : ℝ) ≤ 4 * h

/-- The inner part `Z_i = {o ∈ Z : d(i, o) < 3h}` of the annulus. -/
def annulusIn (P : ℕ) (c₀ i : Site N) (h : ℝ) : Finset (Site N) :=
  (annulus P c₀ i h).filter fun o => (torusDist i o : ℝ) < 3 * h

/-- The outer part `Z_o = Z \ Z_i` of the annulus. -/
def annulusOut (P : ℕ) (c₀ i : Site N) (h : ℝ) : Finset (Site N) :=
  annulus P c₀ i h \ annulusIn P c₀ i h

/-- Both probe sites lie outside every square of max radius `10 L_c + 1` about a candidate
(§46.1). -/
def probeFree (Lc P : ℕ) (c₀ i j : Site N) : Prop :=
  ∀ o ∈ candSet N P c₀, 10 * Lc + 1 < torusDist i o ∧ 10 * Lc + 1 < torusDist j o

/-- The centre `o(y)` of the tile `o + [-50 L_c, 50 L_c - 1]²` containing `y`, `o ∈ O`
(§46.1.2). -/
def tileCentre (Lc P : ℕ) (c₀ y : Site N) : Site N :=
  (y.1 + ((50 * Lc : ℕ) : ZMod N) -
      (((y.1 - c₀.1 + ((50 * Lc : ℕ) : ZMod N)).val % P : ℕ) : ZMod N),
    y.2 + ((50 * Lc : ℕ) : ZMod N) -
      (((y.2 - c₀.2 + ((50 * Lc : ℕ) : ZMod N)).val % P : ℕ) : ZMod N))

/-- The level `l(y) = d(i, o(y))` of a site (§46.1.2). -/
def tileLevel (Lc P : ℕ) (c₀ i y : Site N) : ℕ := torusDist i (tileCentre Lc P c₀ y)

/-- The radial test `f(v) = min{1, (2 - d(i, v)/h)₊}` of §46.1.1. -/
def radialTest (i : Site N) (h : ℝ) (v : Site N) : ℝ :=
  min 1 (max 0 (2 - (torusDist i v : ℝ) / h))

/-- The endpoints `W_c` of the bonds on which the cutoff `1{λ < t}` changes
(§46.1.2). -/
def cutEnds (lev : Site N → ℝ) (t : ℝ) : Finset (Site N) :=
  Finset.univ.filter fun y => ∃ x ∈ ({y + (1, 0), y - (1, 0), y + (0, 1), y - (0, 1)} :
    Finset (Site N)), (lev x < t ↔ ¬ lev y < t)

end Geometry

/-- The radii `h_k = 10^k ⌈N^{1/3}⌉` of the mask iteration of §46.2. -/
def annulusRadius (N k : ℕ) : ℝ := (10 : ℝ) ^ k * (⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ : ℝ)

/-- The parameter rows of §46 for all large `M`, uniformly in `Y ∈ [c_κ, C_κ log M]`: the
residues, the insertion square, (46.4), `s_* ≤ M²`, `M⁴ ≤ N`, `10^{26} ≤ N`,
`log N ≤ M²` and the hypotheses of the two cuts. -/
theorem comparison_scales_eventually {cκ Cκ CT CN : ℝ} (hcκ : 0 < cκ) (hCκ : 0 < Cκ)
    (hCT : 1 ≤ CT) (hCN : 100 * (4 + CT) ≤ CN) :
    ∀ᶠ M in atTop, ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      2 * (20 * (cellSide M : ℝ) + 3) < candPeriod M ∧
      80 * (cellSide M : ℝ) + 1 + (10 * cellSide M + 1) < candPeriod M ∧
      Real.log (refSide M CN (trialMass M / Y)) / 4 ≤
        Real.log (refSide M CN (trialMass M / Y)) / 3 - CT * (trialMass M / Y) -
          3 * transP M ∧
      passTime M CT CN (trialMass M / Y) ≤ M ^ 2 ∧
      M ^ 4 ≤ (refSide M CN (trialMass M / Y) : ℝ) ∧
      (10 : ℝ) ^ 26 ≤ (refSide M CN (trialMass M / Y) : ℝ) ∧
      Real.log (refSide M CN (trialMass M / Y)) ≤ M ^ 2 ∧
      9 * Real.log M ≤ trialMass M / Y ∧
      Real.exp (500 * (trialMass M / Y)) ≤ (refSide M CN (trialMass M / Y) : ℝ) := by
  have hCN500 : 500 ≤ CN := by linarith
  have hCN0 : 0 < CN := by linarith
  have hCT0 : 0 < CT := by linarith
  have h5 : Tendsto (fun M : ℝ => M ^ (1 / 5 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [gate_parameters_eventually hcκ hCκ, h5.eventually_ge_atTop 6,
    eventually_ge_atTop (max ((10 : ℝ) ^ 7) (10 ^ 5 * (CT + 2 * CN + 39) / cκ))] with M hgate ha hM
  have hM7 : (10 : ℝ) ^ 7 ≤ M := le_trans (le_max_left _ _) hM
  have hMC : 10 ^ 5 * (CT + 2 * CN + 39) / cκ ≤ M := le_trans (le_max_right _ _) hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  intro Y hcY hYB
  have hY : 0 < Y := lt_of_lt_of_le hcκ hcY
  obtain ⟨hm1, hm2, hlogP, hK9, hK1, -⟩ := hgate Y hcY hYB
  set K := trialMass M / Y with hK
  set a : ℝ := M ^ (1 / 5 : ℝ) with ha_def
  have hP : transP M = M ^ (1 - 5 / 10 ^ 9 : ℝ) := transP_eq_rpow hM0
  -- the cell side and the period
  have hLc : a ≤ (cellSide M : ℝ) := Nat.le_ceil a
  have hLc' : (cellSide M : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  have hPs : (candPeriod M : ℝ) = 100 * (cellSide M : ℝ) := by
    simp [candPeriod]
  have hPs0 : 0 < (candPeriod M : ℝ) := by rw [hPs]; linarith
  have ha4 : a ^ 4 = M ^ (4 / 5 : ℝ) := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    norm_num
  have hPsP : (candPeriod M : ℝ) ≤ transP M := by
    have h1 : M ^ (4 / 5 : ℝ) ≤ M ^ (1 - 5 / 10 ^ 9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have h3 : (216 : ℝ) ≤ a ^ 3 :=
      calc (216 : ℝ) = 6 ^ 3 := by norm_num
        _ ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
    have h2 : 200 * a ≤ a ^ 4 :=
      calc 200 * a ≤ a * a ^ 3 := by
            have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ a)
            linarith
        _ = a ^ 4 := by ring
    rw [hPs, hP]
    linarith
  have hKP : transP M ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  -- the reference side
  set x := Real.exp (CN * K) with hx
  have hx1 : 1 + CN * K ≤ x := by
    have := Real.add_one_le_exp (CN * K)
    linarith
  have hxK : K ≤ x := by
    have : K ≤ CN * K := le_mul_of_one_le_left hK0 (by linarith)
    linarith
  have hNdef : (refSide M CN K : ℝ) = (candPeriod M : ℝ) * (⌈x / (candPeriod M : ℝ)⌉₊ : ℝ) := by
    rw [refSide, Nat.cast_mul]
  have hNlo : x ≤ (refSide M CN K : ℝ) := by
    rw [hNdef]
    calc x = (candPeriod M : ℝ) * (x / (candPeriod M : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hPs0.le
  have hNup : (refSide M CN K : ℝ) ≤ 2 * x := by
    rw [hNdef]
    have h1 : (⌈x / (candPeriod M : ℝ)⌉₊ : ℝ) < x / (candPeriod M : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    calc (candPeriod M : ℝ) * (⌈x / (candPeriod M : ℝ)⌉₊ : ℝ)
        ≤ (candPeriod M : ℝ) * (x / (candPeriod M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h1.le hPs0.le
      _ = x + (candPeriod M : ℝ) := by field_simp
      _ ≤ 2 * x := by linarith
  have hx0 : 0 < x := Real.exp_pos _
  have hN0 : 0 < (refSide M CN K : ℝ) := lt_of_lt_of_le hx0 hNlo
  have hlogN_lo : CN * K ≤ Real.log (refSide M CN K : ℝ) := by
    calc CN * K = Real.log x := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log hx0 hNlo
  have hlogN_up : Real.log (refSide M CN K : ℝ) ≤ 1 + CN * K := by
    calc Real.log (refSide M CN K : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hN0 hNup
      _ = Real.log 2 + CN * K := by rw [Real.log_mul (by norm_num) hx0.ne', hx, Real.log_exp]
      _ ≤ 1 + CN * K := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
  have hKM : K ≤ M / cκ := div_le_div₀ hM0.le hm2 hcκ hcY
  -- the pass time
  have hpass : passTime M CT CN K ≤ M ^ 2 := by
    have hlog10 : Real.log 10 ≤ 9 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
      linarith
    have hlog : Real.log (10 * (refSide M CN K : ℝ) ^ 2) ≤ 11 + 2 * CN * K := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      linarith
    have h1 : passTime M CT CN K ≤ 10 ^ 5 * (CT + 2 * CN + 39) * K := by
      unfold passTime
      linarith
    have h2 : 10 ^ 5 * (CT + 2 * CN + 39) * K ≤ 10 ^ 5 * (CT + 2 * CN + 39) * (M / cκ) :=
      mul_le_mul_of_nonneg_left hKM (by positivity)
    have h3 : 10 ^ 5 * (CT + 2 * CN + 39) * (M / cκ) =
        10 ^ 5 * (CT + 2 * CN + 39) / cκ * M := by ring
    have h4 : 10 ^ 5 * (CT + 2 * CN + 39) / cκ * M ≤ M * M :=
      mul_le_mul_of_nonneg_right hMC hM0.le
    calc passTime M CT CN K ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
      _ ≤ M * M := h4
      _ = M ^ 2 := by ring
  have hrow9 : Real.exp (500 * K) ≤ (refSide M CN K : ℝ) :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCN500 hK0)) hNlo
  have hM4N : M ^ 4 ≤ (refSide M CN K : ℝ) := by
    have h1 : M ^ 4 = Real.exp (4 * Real.log M) := by
      rw [show (4 : ℝ) * Real.log M = ((4 : ℕ) : ℝ) * Real.log M by norm_num,
        Real.exp_natCast_mul, Real.exp_log hM0]
    have h2 : Real.exp (500 * K) ≤ (refSide M CN K : ℝ) := hrow9
    rw [h1]
    refine le_trans (Real.exp_le_exp.2 ?_) h2
    linarith
  have hrow6 : (10 : ℝ) ^ 26 ≤ (refSide M CN K : ℝ) := by
    have h1 : (10 : ℝ) ^ 26 ≤ M ^ 4 :=
      calc (10 : ℝ) ^ 26 ≤ ((10 : ℝ) ^ 7) ^ 4 := by norm_num
        _ ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM7 4
    exact le_trans h1 hM4N
  have hrow7 : Real.log (refSide M CN K : ℝ) ≤ M ^ 2 := by
    have hlogN0 : 0 ≤ Real.log (refSide M CN K : ℝ) := by
      have : (1 : ℝ) ≤ (refSide M CN K : ℝ) := le_trans (by linarith) hNlo
      exact Real.log_nonneg this
    have hlog10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have h1 : Real.log (10 * (refSide M CN K : ℝ) ^ 2) =
        Real.log 10 + 2 * Real.log (refSide M CN K : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    have h2 : 0 ≤ CT * K := by positivity
    have h3 : passTime M CT CN K = 1000 * 100 * (CT * K +
        Real.log (10 * (refSide M CN K : ℝ) ^ 2)) := rfl
    linarith
  have hrow3 : Real.log (refSide M CN K : ℝ) / 4 ≤
      Real.log (refSide M CN K : ℝ) / 3 - CT * K - 3 * transP M := by
    have h1 : 100 * (4 + CT) * K ≤ CN * K := mul_le_mul_of_nonneg_right hCN hK0
    have h2 : 0 ≤ CT * K := mul_nonneg hCT0.le hK0
    linarith
  exact ⟨by rw [hPs]; linarith, by rw [hPs]; linarith, hrow3, hpass, hM4N, hrow6, hrow7,
    by linarith [hlogP, hK9], hrow9⟩

/-- A site at cyclic distance at most `r` from `x` is `x + t` with `|t| ≤ r`. -/
private theorem exists_int_of_cyclicDist_le {N : ℕ} [NeZero N] {x o : ZMod N} {r : ℕ}
    (h : cyclicDist x o ≤ r) :
    ∃ t : ℤ, t ∈ Finset.Icc (-(r : ℤ)) (r : ℤ) ∧ o = x + (t : ZMod N) := by
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h1 | h1
  · refine ⟨-((x - o).val : ℤ), ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  · refine ⟨((o - x).val : ℤ), ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · push_cast
      rw [ZMod.natCast_zmod_val]
      ring

/-- A translate `O` avoiding both probe sites exists: they exclude at most `2(20 L_c + 3) < P`
first-coordinate residues (§46.1). -/
theorem probeFree_exists (N Lc P : ℕ) [NeZero N] (hP : P ∣ N) (hLc : 2 * (20 * Lc + 3) < P)
    (i j : Site N) : ∃ c₀ : Site N, probeFree Lc P c₀ i j := by
  have : NeZero P := ⟨by omega⟩
  let φ : ZMod N →+* ZMod P := ZMod.castHom hP (ZMod P)
  let bad : Site N → Finset (ZMod P) := fun x =>
    (Finset.Icc (-((10 * Lc + 1 : ℕ) : ℤ)) ((10 * Lc + 1 : ℕ) : ℤ)).image
      fun t : ℤ => φ x.1 + (t : ZMod P)
  have hcard : ∀ x, (bad x).card ≤ 20 * Lc + 3 := by
    intro x
    calc (bad x).card ≤ (Finset.Icc (-((10 * Lc + 1 : ℕ) : ℤ)) ((10 * Lc + 1 : ℕ) : ℤ)).card :=
          Finset.card_image_le
      _ = 20 * Lc + 3 := by
          rw [Int.card_Icc]
          omega
  have hunion : (bad i ∪ bad j).card < Fintype.card (ZMod P) := by
    rw [ZMod.card]
    calc (bad i ∪ bad j).card ≤ (bad i).card + (bad j).card := Finset.card_union_le _ _
      _ < P := by have := hcard i; have := hcard j; omega
  obtain ⟨a, ha⟩ : ∃ a : ZMod P, a ∉ bad i ∪ bad j := by
    by_contra hcon
    push Not at hcon
    have hall : bad i ∪ bad j = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [hall, Finset.card_univ] at hunion
    exact lt_irrefl _ hunion
  refine ⟨(((a.val : ℕ) : ZMod N), 0), ?_⟩
  intro o ho
  have hdvd : P ∣ (o.1 - ((a.val : ℕ) : ZMod N)).val := by
    simpa [candSet] using (Finset.mem_filter.1 ho).2.1
  have hφ : φ o.1 = a := by
    have h0 : φ (o.1 - ((a.val : ℕ) : ZMod N)) = 0 := by
      have : φ (o.1 - ((a.val : ℕ) : ZMod N)) = (((o.1 - ((a.val : ℕ) : ZMod N)).val : ℕ) :
          ZMod P) := by
        simp only [φ, ZMod.castHom_apply]
        exact ZMod.cast_eq_val _
      rw [this]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val] at h0
    exact sub_eq_zero.1 h0
  have key : ∀ x : Site N, a ∉ bad x → 10 * Lc + 1 < torusDist x o := by
    intro x hx
    by_contra hle
    push Not at hle
    have h1 : cyclicDist x.1 o.1 ≤ 10 * Lc + 1 := le_trans (le_max_left _ _) hle
    obtain ⟨t, ht, hto⟩ := exists_int_of_cyclicDist_le h1
    apply hx
    rw [Finset.mem_image]
    refine ⟨t, ?_, ?_⟩
    · simpa using ht
    · rw [← hφ, hto, map_add, map_intCast]
  exact ⟨key i fun h => ha (Finset.mem_union_left _ h),
    key j fun h => ha (Finset.mem_union_right _ h)⟩

/-- The radial test equals `1` on `B_∞(i, h)` and `0` at distance at least `2h`
(§46.1.1). -/
theorem radialTest_spec {N : ℕ} [NeZero N] (i : Site N) {h : ℝ} (hh : 0 < h) (v : Site N) :
    ((torusDist i v : ℝ) ≤ h → radialTest i h v = 1) ∧
      (2 * h ≤ (torusDist i v : ℝ) → radialTest i h v = 0) := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have h1 : (torusDist i v : ℝ) / h ≤ 1 := (div_le_one hh).2 hv
    unfold radialTest
    rw [max_eq_right (by linarith)]
    exact min_eq_left (by linarith)
  · have h1 : 2 ≤ (torusDist i v : ℝ) / h := (le_div_iff₀ hh).2 (by linarith)
    unfold radialTest
    rw [max_eq_left (by linarith)]
    exact min_eq_right zero_le_one

end Anderson2D.Comparison
