module

public import AndersonEdge.Dense.Kinetic
public import AndersonEdge.Dense.Decay
public import Anderson2D.Prob.McDiarmid
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dense transmission

Proposition 37 [up:dense]: the concentration of the localized energies averaged over a square, and
the three estimates of the proposition.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-! ### The square -/

/-- A square of side `n ≤ l` has `n²` sites; the average over the square in Proposition 37
[up:dense] is over all of them. -/
theorem sqBox_card {l : ℕ} [NeZero l] (a : Site l) {n : ℕ} (hn : n ≤ l) :
    (sqBox a n).card = n ^ 2 := by
  have key : ∀ i j : ℕ, i < n → j < n → (i : ZMod l) = (j : ZMod l) → i = j := by
    intro i j hi hj h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (hi.trans_le hn),
      ZMod.val_natCast_of_lt (hj.trans_le hn)] at h'
  rw [sqBox, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, sq]
  intro p hp q hq h
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hq
  have h' := add_left_cancel h
  exact Prod.ext (key _ _ hp.1 hq.1 (congrArg Prod.fst h'))
    (key _ _ hp.2 hq.2 (congrArg Prod.snd h'))

/-! ### Concentration of the localized energies -/

/-- The max distance `d_∞` on the torus, as in (2.3) [eq:radius], is symmetric. -/
private theorem main_dist_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The square of radius `r` around a site has at most `(2r+1)²` sites. -/
private theorem main_card_ball {l : ℕ} [NeZero l] (x : Site l) (r : ℕ) :
    (Finset.univ.filter fun y => torusDist y x ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  set I : Finset ℤ := Finset.Icc (-(r : ℤ)) r with hI
  have hsub : (Finset.univ.filter fun y => torusDist y x ≤ r) ⊆
      (I ×ˢ I).image fun p => x + ((p.1 : ZMod l), (p.2 : ZMod l)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    refine Finset.mem_image.2 ⟨((y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs), ?_, ?_⟩
    · have h1 : cyclicDist y.1 x.1 = (y.1 - x.1).valMinAbs.natAbs :=
        Anderson2D.Native.combesThomas_cyc_eq _ _
      have h2 : cyclicDist y.2 x.2 = (y.2 - x.2).valMinAbs.natAbs :=
        Anderson2D.Native.combesThomas_cyc_eq _ _
      have h3 : max (cyclicDist y.1 x.1) (cyclicDist y.2 x.2) ≤ r := hy.2
      rw [Finset.mem_product]
      simp only [hI, Finset.mem_Icc]
      omega
    · simp only [ZMod.coe_valMinAbs]
      exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have cI : I.card = 2 * r + 1 := by
    rw [hI, Int.card_Icc]
    omega
  rw [Finset.card_product, cI, sq]

/-- The concentration of the average of the localized energies over a square of side `n`, with the
exponent `t² η⁸ n² / r⁴`; proof of Proposition 37 [up:dense]. -/
theorem cutRow_concentration : ∃ c : ℝ, 0 < c ∧ ∀ (l : ℕ) [NeZero l] (M E η t : ℝ) (r n : ℕ),
    0 < η → η ≤ 1 → 1 ≤ r → 2 * r ≤ n → n ≤ l → 0 ≤ t → ∀ a : Site l,
    (noiseLaw l).real {ω | (∫ ω', (∑ x ∈ sqBox a n, cutRow M E η r ω' x) / (n : ℝ) ^ 2 ∂noiseLaw l)
        + t ≤ (∑ x ∈ sqBox a n, cutRow M E η r ω x) / (n : ℝ) ^ 2} ≤
      Real.exp (-(c * t ^ 2 * η ^ 8 * (n : ℝ) ^ 2 / (r : ℝ) ^ 4)) := by
  obtain ⟨CL, hCL, hL⟩ := cutRow_le
  refine ⟨2 / (81 * CL ^ 2), by positivity, fun l _ M E η t r n hη hη1 hr hrn hnl ht a => ?_⟩
  set B := sqBox a n with hB
  set K := CL * η ^ (-4 : ℤ) with hK
  have hK0 : 0 < K := mul_pos hCL (zpow_pos hη _)
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  -- the number of sites of the square whose localized energy sees the variable at `z`
  set N : Site l → ℕ := fun z => (B.filter fun x => torusDist z x ≤ r).card with hN
  set w : Site l → ℝ := fun z => K * N z / (n : ℝ) ^ 2 with hw
  have hf : Measurable fun ω => (∑ x ∈ B, cutRow M E η r ω x) / (n : ℝ) ^ 2 :=
    (Finset.measurable_sum _ fun x _ => (cutRow_local M E hη r x).2).div_const _
  have hbd : ∀ (z : Site l) (ω ω' : Site l → ℝ), (∀ j, j ≠ z → ω j = ω' j) →
      |(∑ x ∈ B, cutRow M E η r ω x) / (n : ℝ) ^ 2 -
        (∑ x ∈ B, cutRow M E η r ω' x) / (n : ℝ) ^ 2| ≤ w z := by
    intro z ω ω' h
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn0]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    have hterm : ∀ x ∈ B, |cutRow M E η r ω x - cutRow M E η r ω' x| ≤
        if torusDist z x ≤ r then K else 0 := by
      intro x _
      split_ifs with hx
      · have h1 := hL l M E η r hη hη1 ω x
        have h2 := hL l M E η r hη hη1 ω' x
        exact abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
      · have heq : cutRow M E η r ω x = cutRow M E η r ω' x :=
          (cutRow_local M E hη r x).1 ω ω' fun z' hz' => h z' fun e => hx (by rwa [← e])
        rw [heq, sub_self, abs_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hNle : ∀ z, N z ≤ (2 * r + 1) ^ 2 := by
    intro z
    refine le_trans (Finset.card_le_card fun x hx => ?_) (main_card_ball z r)
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (main_dist_comm x z).trans_le hx.2⟩
  have hsum : ∑ z, N z ≤ n ^ 2 * (2 * r + 1) ^ 2 := by
    calc ∑ z, N z = ∑ x ∈ B, (Finset.univ.filter fun z => torusDist z x ≤ r).card := by
          simp only [hN, Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ _x ∈ B, (2 * r + 1) ^ 2 := Finset.sum_le_sum fun x _ => main_card_ball x r
      _ = n ^ 2 * (2 * r + 1) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, hB, sqBox_card a hnl]
  have hsq : ∑ z, N z ^ 2 ≤ n ^ 2 * (81 * r ^ 4) := by
    calc ∑ z, N z ^ 2 ≤ ∑ z, (2 * r + 1) ^ 2 * N z :=
          Finset.sum_le_sum fun z _ => by rw [sq (N z)]; exact Nat.mul_le_mul_right _ (hNle z)
      _ = (2 * r + 1) ^ 2 * ∑ z, N z := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * r + 1) ^ 2 * (n ^ 2 * (2 * r + 1) ^ 2) := Nat.mul_le_mul_left _ hsum
      _ = n ^ 2 * (2 * r + 1) ^ 4 := by ring
      _ ≤ n ^ 2 * (81 * r ^ 4) := by
          refine Nat.mul_le_mul_left _ ?_
          calc (2 * r + 1) ^ 4 ≤ (3 * r) ^ 4 := Nat.pow_le_pow_left (by omega) 4
            _ = 81 * r ^ 4 := by ring
  have hS : ∑ z, w z ^ 2 ≤ K ^ 2 * (81 * (r : ℝ) ^ 4) / (n : ℝ) ^ 2 := by
    have h1 : ∑ z, w z ^ 2 = (K / (n : ℝ) ^ 2) ^ 2 * ((∑ z, N z ^ 2 : ℕ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by simp only [hw]; ring
    have h2 : ((∑ z, N z ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (81 * (r : ℝ) ^ 4) := by
      exact_mod_cast hsq
    rw [h1]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    field_simp
  have hS0 : 0 < ∑ z, w z ^ 2 := by
    refine Finset.sum_pos' (fun z _ => sq_nonneg _) ⟨a, Finset.mem_univ _, ?_⟩
    have haB : a ∈ B := by
      rw [hB, sqBox]
      exact Finset.mem_image.2 ⟨(0, 0), by simpa using hn, by simp⟩
    have haa : torusDist a a ≤ r := by simp [torusDist, cyclicDist]
    have hNa : (0 : ℝ) < N a := by
      exact_mod_cast Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨haB, haa⟩⟩
    exact pow_pos (div_pos (mul_pos hK0 hNa) hn0) 2
  have h := Anderson2D.mcdiarmid_upper (ν := ProbabilityTheory.gaussianReal 0 1) hf hbd ht
  unfold noiseLaw
  refine h.trans (Real.exp_le_exp.2 ?_)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have heq : 2 / (81 * CL ^ 2) * t ^ 2 * η ^ 8 * (n : ℝ) ^ 2 / (r : ℝ) ^ 4 =
      2 * t ^ 2 / (K ^ 2 * (81 * (r : ℝ) ^ 4) / (n : ℝ) ^ 2) := by
    rw [hK, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  rw [neg_mul, neg_div, neg_le_neg_iff, heq]
  exact div_le_div_of_nonneg_left (by positivity) hS0 hS

/-! ### The three estimates -/

/-- Powers of `M` times `e^{-kM}` are `O(M^{-D})` for every `D`; proof of Proposition 37
[up:dense]. -/
private theorem main_absorb (a : ℕ) {k : ℝ} (hk : 0 < k) (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 1 ≤ M → M ^ a * Real.exp (-(k * M)) ≤ K * M ^ (-D) := by
  set n : ℕ := a + ⌈D⌉₊
  refine ⟨n.factorial / k ^ n, by positivity, fun M hM => ?_⟩
  have hM0 : 0 < M := by linarith
  have h1 := Real.pow_div_factorial_le_exp (k * M) (by positivity) n
  have h2 : M ^ D ≤ M ^ ⌈D⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM (Nat.le_ceil D)
  have h3 : M ^ a * M ^ D ≤ n.factorial / k ^ n * Real.exp (k * M) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    calc M ^ a * M ^ D * k ^ n ≤ M ^ a * M ^ ⌈D⌉₊ * k ^ n := by gcongr
      _ = k ^ n * M ^ n := by rw [← pow_add]; ring
      _ ≤ _ := by linarith
  rw [Real.rpow_neg hM0.le, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  exact h3

/-- The mean of the positive excess of `f` over `m + t`, from a bounded approximation `g` of `f`
with a tail bound for `g` above its mean; proof of Proposition 37 [up:dense]. -/
private theorem main_excess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hg : Measurable g) {e K m t q : ℝ}
    (he : ∀ ω, |f ω - g ω| ≤ e) (hg0 : ∀ ω, 0 ≤ g ω) (hgK : ∀ ω, g ω ≤ K) (hm : 0 ≤ m)
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hf : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal m)
    (hq0 : 0 ≤ q) (hq : μ.real {ω | (∫ ω', g ω' ∂μ) + t ≤ g ω} ≤ q) :
    ∫⁻ ω, ENNReal.ofReal (f ω - (m + t)) ∂μ ≤ ENNReal.ofReal (2 * e + K * q) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := μ.nonempty_of_neZero
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he ω₀)
  have hgi : ∫ ω, g ω ∂μ ≤ m + e := by
    have h1 : ENNReal.ofReal (∫ ω, g ω ∂μ) ≤ ENNReal.ofReal (m + e) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound hg.aestronglyMeasurable K (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)]; exact hgK ω)) (ae_of_all _ hg0)]
      calc ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ
          ≤ ∫⁻ ω, (ENNReal.ofReal (f ω) + ENNReal.ofReal e) ∂μ := by
            refine lintegral_mono fun ω => ?_
            refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
            have := abs_le.1 (he ω); linarith [this.1]
        _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ + ENNReal.ofReal e := by
            rw [lintegral_add_right _ measurable_const]; simp
        _ ≤ _ := by rw [ENNReal.ofReal_add hm he0]; gcongr
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h1
  set S : Set Ω := {ω | (∫ ω', g ω' ∂μ) + t ≤ g ω} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const hg
  calc ∫⁻ ω, ENNReal.ofReal (f ω - (m + t)) ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal (2 * e) + S.indicator (fun _ => ENNReal.ofReal K) ω) ∂μ := by
        refine lintegral_mono fun ω => ?_
        have h1 := abs_le.1 (he ω)
        by_cases h : ω ∈ S
        · rw [Set.indicator_of_mem h, ← ENNReal.ofReal_add (by linarith) hK]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 := hgK ω
          linarith [h1.2]
        · rw [Set.indicator_of_notMem h, add_zero]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : g ω < (∫ ω', g ω' ∂μ) + t := not_le.1 h
          linarith [h1.2]
    _ = ENNReal.ofReal (2 * e) + ENNReal.ofReal K * μ S := by
        rw [lintegral_add_left measurable_const, lintegral_indicator_const hSm]; simp
    _ ≤ ENNReal.ofReal (2 * e) + ENNReal.ofReal K * ENNReal.ofReal q := by
        gcongr
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hq
    _ = _ := by rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add (by linarith) (by positivity)]

/-- The second moment of a row in Proposition 37 [up:dense] is a measurable function of the
sample. -/
private theorem main_row_meas {l : ℕ} [NeZero l] {M E η : ℝ} (hη : 0 < η) (x : Site l) :
    Measurable fun ω => rowMoment 2 M E η ω x := by
  unfold rowMoment
  refine Finset.measurable_sum _ fun y _ => (Measurable.pow_const ?_ 2).const_mul _
  refine Measurable.norm ?_
  have h : (fun ω : Site l → ℝ => scatter M E η ω x y) = fun ω =>
      (1 : Matrix (Site l) (Site l) ℂ) x y + (2 * Complex.I * η) * denseG M E η ω x y := by
    funext ω
    rw [(denseG_inv hη ω).2.2]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h]
  exact ((denseG_deriv hη x y).1.continuous.measurable.const_mul _).const_add _

/-- The mean of a sum of second moments over a set of sites is at most the number of sites times
the bound at each site. -/
private theorem main_sum {l : ℕ} [NeZero l] {M E η m : ℝ} (hη : 0 < η)
    (h : ∀ x : Site l, ∫⁻ ω, ENNReal.ofReal (rowMoment 2 M E η ω x) ∂noiseLaw l ≤
      ENNReal.ofReal m) (s : Finset (Site l)) :
    ∫⁻ ω, ENNReal.ofReal (∑ x ∈ s, rowMoment 2 M E η ω x) ∂noiseLaw l ≤
      ENNReal.ofReal (m * s.card) := by
  have h0 : ∀ (ω : Site l → ℝ) (x : Site l), 0 ≤ rowMoment 2 M E η ω x := fun ω x => by
    unfold rowMoment; positivity
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun x _ => h0 _ x]
  rw [lintegral_finsetSum _ fun x _ => (main_row_meas hη x).ennreal_ofReal]
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm m, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

/-- The two error terms of the estimate on the square, at `r = ⌈M²⌉`, `n = ⌈M¹⁰⌉`, `η = A₀ / M`,
`t = log M`, are bounded by powers of `M` times exponentials in `M`. -/
private theorem main_rates {CS CL c A₀ M : ℝ} (hCS : 0 < CS) (hCL : 0 < CL) (hc : 0 < c)
    (hA : 8 ≤ A₀) (hM : A₀ ≤ M) :
    2 * (CS * ((⌈M ^ 2⌉₊ : ℝ) ^ 5 * (A₀ / M)⁻¹ + (A₀ / M) ^ (-4 : ℤ)) *
        Real.exp (-(A₀ / M * ⌈M ^ 2⌉₊ / 16))) +
      CL * (A₀ / M) ^ (-4 : ℤ) * Real.exp (-(c * Real.log M ^ 2 * (A₀ / M) ^ 8 *
        (⌈M ^ 10⌉₊ : ℝ) ^ 2 / (⌈M ^ 2⌉₊ : ℝ) ^ 4)) ≤
    66 * CS * (M ^ 11 * Real.exp (-(1 / 16 * M))) +
      CL * (M ^ 4 * Real.exp (-(c / 16 * M))) := by
  have hM8 : 8 ≤ M := hA.trans hM
  have hM0 : 0 < M := by linarith
  have hA0 : 0 < A₀ := by linarith
  have hL : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]; linarith [Real.exp_one_lt_d9]
  have hr1 : M ^ 2 ≤ (⌈M ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ (by linarith)
  have hr2 : (⌈M ^ 2⌉₊ : ℝ) ≤ 2 * M ^ 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ M ^ 2 by positivity)]
  have hn1 : M ^ 10 ≤ (⌈M ^ 10⌉₊ : ℝ) := Nat.le_ceil _
  generalize (⌈M ^ 2⌉₊ : ℝ) = r at hr1 hr2 ⊢
  generalize (⌈M ^ 10⌉₊ : ℝ) = n at hn1 ⊢
  have hr0 : 0 < r := by linarith
  have hη : M⁻¹ ≤ A₀ / M := by rw [inv_eq_one_div]; gcongr; linarith
  have hη0 : 0 < A₀ / M := by positivity
  have hi : (A₀ / M)⁻¹ ≤ M := by
    have := inv_anti₀ (by positivity) hη
    rwa [inv_inv] at this
  have hi4 : (A₀ / M) ^ (-4 : ℤ) ≤ M ^ 4 := by
    have : (A₀ / M) ^ (-4 : ℤ) = ((A₀ / M)⁻¹) ^ 4 := by rw [zpow_neg, inv_pow]; rfl
    rw [this]; gcongr
  have h411 : M ^ 4 ≤ M ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : r ^ 5 * (A₀ / M)⁻¹ + (A₀ / M) ^ (-4 : ℤ) ≤ 33 * M ^ 11 := by
    have : r ^ 5 * (A₀ / M)⁻¹ ≤ (2 * M ^ 2) ^ 5 * M := by gcongr
    have h2 : (2 * M ^ 2) ^ 5 * M = 32 * M ^ 11 := by ring
    linarith
  have he1 : 1 / 16 * M ≤ A₀ / M * r / 16 := by
    have : M⁻¹ * M ^ 2 ≤ A₀ / M * r := by gcongr
    have h2 : M⁻¹ * M ^ 2 = M := by field_simp
    linarith
  have he2 : c / 16 * M ≤ c * Real.log M ^ 2 * (A₀ / M) ^ 8 * n ^ 2 / r ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    calc c / 16 * M * r ^ 4 ≤ c / 16 * M ^ 4 * (2 * M ^ 2) ^ 4 := by
          gcongr
          exact le_self_pow₀ (by linarith) (by norm_num)
      _ = c * 1 ^ 2 * (M⁻¹) ^ 8 * (M ^ 10) ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr
  refine add_le_add ?_ ?_
  · calc _ ≤ 2 * (CS * (33 * M ^ 11) * Real.exp (-(1 / 16 * M))) := by gcongr
      _ = _ := by ring
  · calc _ ≤ CL * M ^ 4 * Real.exp (-(c / 16 * M)) := by gcongr
      _ = _ := by ring

/-- `λ⁻³ ≤ M¹⁰` for `M = λ⁻² ≥ 1`. -/
private theorem main_cube_le {lam : ℝ} (h0 : 0 < lam) (hM : 1 ≤ invDisorder lam) :
    lam ^ (-3 : ℤ) ≤ invDisorder lam ^ 10 := by
  have hu : invDisorder lam = lam⁻¹ ^ 2 := by rw [invDisorder, inv_pow]
  have h1 : 1 ≤ lam⁻¹ := by
    rw [hu] at hM
    nlinarith [inv_pos.2 h0]
  have h2 : lam ^ (-3 : ℤ) = lam⁻¹ ^ 3 := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  rw [h2, hu, ← pow_mul]
  exact pow_le_pow_right₀ h1 (by norm_num)

/-- Proposition 37 [up:dense]. -/
theorem denseAbsorption : DenseTarget := by
  obtain ⟨CR, hCR, hR⟩ := rowMoment_le
  obtain ⟨A, C₁, hA, hC₁, hmean⟩ := dense_site_mean
  obtain ⟨CL, hCL, hL⟩ := cutRow_le
  obtain ⟨CS, hCS, hS⟩ := cutRow_sub_le
  obtain ⟨c, hc, hconc⟩ := cutRow_concentration
  refine ⟨A, CR + C₁ + 1, by linarith, by linarith, fun A₀ hA₀ => ?_⟩
  have hA8 : 8 ≤ A₀ := hA.trans hA₀
  -- below `λ₀ = A₀^(-1/2)` the height `η = A₀ λ² = A₀ / M` is at most one and `log M ≥ 1`
  have hsmall : ∀ lam : ℝ, 0 < lam → lam ≤ (Real.sqrt A₀)⁻¹ →
      A₀ * lam ^ 2 ≤ 1 ∧ A₀ ≤ invDisorder lam ∧
        A₀ * lam ^ 2 = A₀ / invDisorder lam ∧ 1 ≤ Real.log (invDisorder lam) := by
    intro lam h0 h1
    have h2 : A₀ * lam ^ 2 ≤ 1 := by
      have h3 : lam ^ 2 ≤ ((Real.sqrt A₀)⁻¹) ^ 2 := by gcongr
      rw [inv_pow, Real.sq_sqrt (by linarith)] at h3
      calc A₀ * lam ^ 2 ≤ A₀ * A₀⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (by linarith)
    have h3 : A₀ ≤ invDisorder lam := by
      rw [invDisorder, ← one_div, le_div_iff₀ (by positivity)]; exact h2
    refine ⟨h2, h3, by simp [invDisorder], ?_⟩
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨(Real.sqrt A₀)⁻¹, by positivity, ?_, ?_⟩
  · intro lam δ h0 h1 hδ sg hs l _ hl
    obtain ⟨h2, h3, h4, h5⟩ := hsmall lam h0 h1
    have hη : 0 < A₀ * lam ^ 2 := by positivity
    refine ⟨?_, fun ω x => ((hR l _ _ _ hη h2 ω x).1).trans ?_⟩
    · refine (main_sum hη (hmean A₀ hA₀ sg hs l lam δ h0 h2 hδ hl)
        Finset.univ).trans (ENNReal.ofReal_le_ofReal ?_)
      have : ((Finset.univ : Finset (Site l)).card : ℝ) = (l : ℝ) ^ 2 := by
        simp [Fintype.card_prod, ZMod.card, sq]
      rw [this]
      gcongr
      linarith
    · gcongr
      linarith
  · intro D _
    obtain ⟨K₁, hK₁, hk1⟩ := main_absorb 11 (k := 1 / 16) (by norm_num) D
    obtain ⟨K₂, hK₂, hk2⟩ := main_absorb 4 (k := c / 16) (by positivity) D
    refine ⟨66 * CS * K₁ + CL * K₂, fun lam δ h0 h1 hδ sg hs l _ hl a => ?_⟩
    obtain ⟨h2, h3, h4, h5⟩ := hsmall lam h0 h1
    have hη : 0 < A₀ * lam ^ 2 := by positivity
    set M := invDisorder lam with hMdef
    set η := A₀ * lam ^ 2 with hηdef
    set E := sg * (4 + δ)
    set n := ⌈M ^ 10⌉₊ with hn
    set r := ⌈M ^ 2⌉₊ with hr
    have hM8 : 8 ≤ M := by linarith
    have hn1 : M ^ 10 ≤ n := Nat.le_ceil _
    have hn2 : (n : ℝ) < M ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hr1 : M ^ 2 ≤ r := Nat.le_ceil _
    have hr2 : (r : ℝ) < M ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM10 : (1 : ℝ) ≤ M ^ 10 := one_le_pow₀ (by linarith)
    have hnl : n ≤ l := by
      have : (n : ℝ) ≤ l := by linarith
      exact_mod_cast this
    have hrpos : 1 ≤ r := by
      have : (1 : ℝ) ≤ r := (one_le_pow₀ (by linarith)).trans hr1
      exact_mod_cast this
    have hrn : 2 * r ≤ n := by
      have h6 : 4 * M ^ 2 ≤ M ^ 10 := by
        have : (4 : ℝ) ≤ M ^ 8 := by
          calc (4 : ℝ) ≤ 8 ^ 8 := by norm_num
            _ ≤ M ^ 8 := by gcongr
        calc 4 * M ^ 2 ≤ M ^ 8 * M ^ 2 := by gcongr
          _ = M ^ 10 := by ring
      have h7 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ (by linarith)
      have : ((2 * r : ℕ) : ℝ) ≤ n := by push_cast; linarith
      exact_mod_cast this
    have hl3 : lam ^ (-3 : ℤ) ≤ (l : ℝ) :=
      (main_cube_le h0 (show 1 ≤ M by linarith)).trans (by linarith)
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hsite := hmean A₀ hA₀ sg hs l lam δ h0 h2 hδ hl3
    have hcard : ((sqBox a n).card : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast sqBox_card a hnl
    have hlog : 0 ≤ C₁ * Real.log M := by positivity
    have : IsProbabilityMeasure (noiseLaw l) := by unfold noiseLaw; infer_instance
    have key := main_excess (μ := noiseLaw l)
      (f := fun ω => (∑ x ∈ sqBox a n, rowMoment 2 M E η ω x) / (n : ℝ) ^ 2)
      (g := fun ω => (∑ x ∈ sqBox a n, cutRow M E η r ω x) / (n : ℝ) ^ 2)
      (e := CS * ((r : ℝ) ^ 5 * η⁻¹ + η ^ (-4 : ℤ)) * Real.exp (-(η * r / 16)))
      (K := CL * η ^ (-4 : ℤ)) (m := C₁ * Real.log M) (t := Real.log M)
      ((Finset.measurable_sum _ fun x _ => (cutRow_local M E hη r x).2).div_const _)
      (fun ω => by
        rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn0, div_le_iff₀ hn0,
          mul_comm, ← hcard, ← nsmul_eq_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_card_nsmul _ _ _ fun x _ => hS l M E η r hη h2 hrpos ω x))
      (fun ω => div_nonneg (Finset.sum_nonneg fun x _ => (hL l M E η r hη h2 ω x).1) hn0.le)
      (fun ω => by
        rw [div_le_iff₀ hn0, mul_comm, ← hcard, ← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun x _ => (hL l M E η r hη h2 ω x).2)
      hlog (by linarith) (by positivity) (by
        simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hn0.le)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right (main_sum hη hsite (sqBox a n)) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hn0.le), hcard, mul_comm, mul_assoc,
          mul_inv_cancel₀ hn0.ne', mul_one]) (Real.exp_pos _).le
      (hconc l M E η (Real.log M) r n hη h2 hrpos hrn hnl (by linarith) a)
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans
      (key.trans (ENNReal.ofReal_le_ofReal ?_))
    · have : C₁ * Real.log M + Real.log M ≤ (CR + C₁ + 1) * Real.log M := by nlinarith
      linarith
    · have h8 := main_rates (c := c) hCS hCL hc hA8 h3
      rw [← h4] at h8
      refine h8.trans ?_
      have := hk1 M (by linarith)
      have := hk2 M (by linarith)
      calc _ ≤ 66 * CS * (K₁ * M ^ (-D)) + CL * (K₂ * M ^ (-D)) := by gcongr
        _ = _ := by ring

/-! ### Instances

The square of side `10` in the torus of side `65`; the concentration at `l = 65`, `M = 16`,
`E = -4`, `η = 1/2`, `r = 4`, `n = 16`; the values `l = 2⁴¹`, `n = 2⁴⁰`, `r = 256` of
`λ = 1/4`, `A₀ = 8`; and all the hypotheses of the three estimates at once, with `A₀` the threshold
of the proposition, `λ` below its `λ₀`, `δ = 1`, the lower sign, `D = 1` and a sample that is not
constant. -/

example := sqBox_card (l := 65) (60, 63) (n := 10) (by norm_num)

example := cutRow_concentration.choose_spec.2 65 16 (-4) (1 / 2) 1 4 16 (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one (60, 60)

example : invDisorder (1 / 4) = 16 ∧ (8 : ℝ) * (1 / 4) ^ 2 = 1 / 2 ∧
    (1 / 4 : ℝ) ^ (-3 : ℤ) = 64 ∧ 2 * invDisorder (1 / 4) ^ 10 = ((2 ^ 41 : ℕ) : ℝ) ∧
    ⌈invDisorder (1 / 4) ^ 10⌉₊ = 2 ^ 40 ∧ ⌈invDisorder (1 / 4) ^ 2⌉₊ = 256 := by
  have h : invDisorder (1 / 4) = 16 := by norm_num [invDisorder]
  refine ⟨h, by norm_num, by norm_num, by rw [h]; norm_num, ?_, ?_⟩
  · rw [h, show (16 : ℝ) ^ 10 = ((2 ^ 40 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  · rw [h, show (16 : ℝ) ^ 2 = ((256 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

example := sqBox_card (l := 2 ^ 41) (3, 5) (n := 2 ^ 40) (by norm_num)

example := cutRow_concentration.choose_spec.2 (2 ^ 41) 16 (-4) (1 / 2) (Real.log 16) 256 (2 ^ 40)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (Real.log_nonneg (by norm_num)) (3, 5)

/-- Below every `λ₀` there is a coupling `λ ≤ 1/4`, that is `M ≥ 16`, with a side `l` satisfying
the size conditions `2 M¹⁰ ≤ l` and `λ⁻³ ≤ l` of Proposition 37 [up:dense]. -/
private theorem main_range (lam₀ : ℝ) (h : 0 < lam₀) : ∃ (lam : ℝ) (l : ℕ), 0 < lam ∧
    lam ≤ lam₀ ∧ 16 ≤ invDisorder lam ∧ 0 < l ∧ 2 * invDisorder lam ^ 10 ≤ (l : ℝ) ∧
      lam ^ (-3 : ℤ) ≤ (l : ℝ) := by
  have h0 : 0 < min lam₀ (1 / 4) := lt_min h (by norm_num)
  have h4 : min lam₀ (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have h5 : min lam₀ (1 / 4) ≤ lam₀ := min_le_left _ _
  generalize min lam₀ (1 / 4) = lam at h0 h4 h5
  have hM : 16 ≤ invDisorder lam := by
    rw [invDisorder, show (16 : ℝ) = ((1 / 4 : ℝ) ^ 2)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (by gcongr)
  have hl : 2 * invDisorder lam ^ 10 ≤ (⌈2 * invDisorder lam ^ 10⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : 0 < 2 * invDisorder lam ^ 10 := by
    have : 0 < invDisorder lam := by linarith
    positivity
  refine ⟨lam, _, h0, h5, hM, Nat.ceil_pos.2 hpos, hl,
    (main_cube_le h0 (by linarith)).trans (le_trans ?_ hl)⟩
  linarith

example : True := by
  obtain ⟨A, C, -, -, h⟩ := denseAbsorption
  obtain ⟨lam₀, hlam₀, h1, h2⟩ := h A le_rfl
  obtain ⟨CD, h3⟩ := h2 1 one_pos
  obtain ⟨lam, l, h0, hle, -, hl0, hl, hl3⟩ := main_range lam₀ hlam₀
  have : NeZero l := ⟨hl0.ne'⟩
  have H := h1 lam 1 h0 hle zero_le_one (-1) (Or.inr rfl) l hl3
  have _Hmean := H.1
  have _Hfourth := H.2 (fun x => if x = 0 then 1 else -1 / 2) (1, 0)
  have _Hsquare := h3 lam 1 h0 hle zero_le_one (-1) (Or.inr rfl) l hl (0, 0)
  trivial

end AndersonEdge
