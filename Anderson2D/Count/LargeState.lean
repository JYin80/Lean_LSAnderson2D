module

public import Anderson2D.BallMass
public import Anderson2D.Count.Radius
public import Anderson2D.Count.WindowScales

/-!
# Large states

The expected count per site of states in the window whose half-mass radius exceeds
`exp (c_+ K_v)`, bounded through (2.7) [bulk:variation] on the window and the comparison of the
scales (48.1) [win:scales]: the numerator of (48.9) [win:largemass].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- The exponential sum over one cyclic factor, from any base point. -/
private theorem largeState_cyclic_sum_le {s : ℝ} (hs : 0 < s) (a : ZMod l) :
    ∑ i : ZMod l, Real.exp (-s * (cyclicDist a i : ℝ)) ≤ 1 + 2 / s := by
  set q := Real.exp (-s) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hpow : ∀ n : ℕ, Real.exp (-s * (n : ℝ)) = q ^ n := fun n => by
    rw [hq, ← Real.exp_natCast_mul, mul_comm]
  have hgeom : ∑ k : ZMod l, q ^ k.val ≤ 1 / (1 - q) := by
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 :=
      ⟨l - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne l)).symm⟩
    change ∑ k : Fin (n + 1), q ^ (k : ℕ) ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun j => q ^ j), le_div_iff₀ (sub_pos.mpr hq1),
      geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hq0 _)
  have hsum : ∑ i : ZMod l, Real.exp (-s * (cyclicDist a i : ℝ)) =
      ∑ k : ZMod l, Real.exp (-s * ((min k.val (-k).val : ℕ) : ℝ)) := by
    rw [← Equiv.sum_comp (Equiv.subLeft a)
      (fun k : ZMod l => Real.exp (-s * ((min k.val (-k).val : ℕ) : ℝ)))]
    simp [cyclicDist, neg_sub]
  have hterm : ∀ k : ZMod l, Real.exp (-s * ((min k.val (-k).val : ℕ) : ℝ)) ≤
      q ^ k.val + q ^ (-k).val - if k = 0 then 1 else 0 := by
    intro k
    rw [hpow]
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [ite_eq_right hk, sub_zero]
      rcases le_total k.val (-k).val with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg hq0 _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg hq0 _)
  have hneg : ∑ k : ZMod l, q ^ (-k).val = ∑ k : ZMod l, q ^ k.val :=
    Equiv.sum_comp (Equiv.neg (ZMod l)) (fun k => q ^ k.val)
  have hfrac : 1 / (1 - q) ≤ 1 + 1 / s := by
    have hqs : q * (1 + s) ≤ 1 := by
      have h1 : q * Real.exp s = 1 := by
        rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      refine (mul_le_mul_of_nonneg_left ?_ hq0).trans_eq h1
      linarith [Real.add_one_le_exp s]
    have h2 : 1 + 1 / s = (s + 1) / s := by rw [add_div, div_self hs.ne']
    rw [div_le_iff₀ (sub_pos.mpr hq1), h2, div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  have htwo : 2 / s = 2 * (1 / s) := by ring
  rw [hsum]
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hneg, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  linarith

/-- The exponential sum over the sites outside the closed ball of radius `X`, at length `R`. -/
private theorem largeState_tail_le {cv R X : ℝ} (hcv : 0 < cv) (hR : 0 < R) (x : Site l) :
    ∑ y ∈ Finset.univ \ torusBall x X, Real.exp (-cv * (torusDist x y : ℝ) / R) ≤
      (1 + 8 * R / cv) ^ 2 * Real.exp (-(cv / 2) * X / R) := by
  set s := cv / (4 * R) with hs
  have hs0 : 0 < s := div_pos hcv (mul_pos four_pos hR)
  set f : ZMod l → ℝ := fun i => Real.exp (-s * (cyclicDist x.1 i : ℝ)) with hf
  set g : ZMod l → ℝ := fun i => Real.exp (-s * (cyclicDist x.2 i : ℝ)) with hg
  have hterm : ∀ y ∈ Finset.univ \ torusBall x X,
      Real.exp (-cv * (torusDist x y : ℝ) / R) ≤
        Real.exp (-(cv / 2) * X / R) * (f y.1 * g y.2) := by
    intro y hy
    have hX : X < (torusDist x y : ℝ) := by
      have h : ¬(torusDist y x : ℝ) ≤ X := by simpa [torusBall] using hy
      have hsymm : torusDist x y = torusDist y x := by
        simp only [torusDist, cyclicDist, min_comm]
      rw [hsymm]
      exact not_le.mp h
    have h1 : (cyclicDist x.1 y.1 : ℝ) ≤ (torusDist x y : ℝ) :=
      Nat.cast_le.mpr (le_max_left _ _)
    have h2 : (cyclicDist x.2 y.2 : ℝ) ≤ (torusDist x y : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    simp only [hf, hg]
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hsplit : -cv * (torusDist x y : ℝ) / R =
        -(cv / 2) * (torusDist x y : ℝ) / R + -s * (2 * (torusDist x y : ℝ)) := by
      rw [hs]
      ring
    have hfar : -(cv / 2) * (torusDist x y : ℝ) / R ≤ -(cv / 2) * X / R :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonpos_left hX.le (by linarith)) hR.le
    have hsum := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hs0.le
    linarith
  have hnonneg : ∀ y : Site l, 0 ≤ Real.exp (-(cv / 2) * X / R) * (f y.1 * g y.2) := fun y =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have h8 : 1 + 2 / s = 1 + 8 * R / cv := by
    rw [hs, div_div_eq_mul_div]
    ring
  have hf1 : ∑ i, f i ≤ 1 + 8 * R / cv := (largeState_cyclic_sum_le hs0 x.1).trans_eq h8
  have hg1 : ∑ i, g i ≤ 1 + 8 * R / cv := (largeState_cyclic_sum_le hs0 x.2).trans_eq h8
  calc ∑ y ∈ Finset.univ \ torusBall x X, Real.exp (-cv * (torusDist x y : ℝ) / R)
      ≤ ∑ y ∈ Finset.univ \ torusBall x X, Real.exp (-(cv / 2) * X / R) * (f y.1 * g y.2) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ y : Site l, Real.exp (-(cv / 2) * X / R) * (f y.1 * g y.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hnonneg y
    _ = Real.exp (-(cv / 2) * X / R) * ((∑ i, f i) * ∑ i, g i) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ ≤ Real.exp (-(cv / 2) * X / R) * ((1 + 8 * R / cv) * (1 + 8 * R / cv)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul hf1 hg1 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_)
          (Real.exp_pos _).le
        exact add_nonneg zero_le_one
          (div_nonneg (mul_nonneg (by norm_num) hR.le) hcv.le)
    _ = (1 + 8 * R / cv) ^ 2 * Real.exp (-(cv / 2) * X / R) := by ring

/-- On one simple frame, if every state of the window is tested at a radius at least `X`, the
large count is at most twice the variation summed over the pairs at distance more than `X`. -/
private theorem largeState_frame_le {M a E cLow cHigh X : ℝ} {ω v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (hf : simpleFrame M ω v U)
    (hX : ∀ j, v j ∈ energyWindow M a E → X ≤ Real.exp (cHigh * scale M (v j))) :
    (frameCounts M a E cLow cHigh v U).large ≤
      2 * ∑ o : Site l, ∑ y ∈ Finset.univ \ torusBall o X,
        frameVariation (energyWindow M a E) v U o y := by
  classical
  have hcol : ∀ j, ∑ x, ‖U x j‖ ^ 2 = 1 := by
    intro j
    have h := congrArg (fun A : Matrix (Site l) (Site l) ℂ => A j j) hf.2.1
    apply Complex.ofReal_injective
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_one] using h
  have hle1 : ∀ x j, ‖U x j‖ ≤ 1 := fun x j => by
    have h := Finset.single_le_sum (fun y _ => sq_nonneg ‖U y j‖) (Finset.mem_univ x)
    rw [hcol j] at h
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h
  set large := Finset.univ.filter fun j => v j ∈ energyWindow M a E ∧
    ¬halfMassWithin (fun x => U x j) (Real.exp (cHigh * scale M (v j))) with hlarge
  set window := Finset.univ.filter fun j => v j ∈ energyWindow M a E with hwindow
  have hcount : (frameCounts M a E cLow cHigh v U).large = ∑ o, ∑ j ∈ large, ‖U o j‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp [hcol, frameCounts, tally, hlarge]
    congr
  rw [hcount, Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  have hsub : large ⊆ window := fun j hj => by
    simp only [hlarge, hwindow, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  have hsmallball : ∀ j ∈ large, ∑ x ∈ torusBall o X, ‖U x j‖ ^ 2 < 1 / 2 := by
    intro j hj
    simp only [hlarge, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine not_le.mp fun h => hj.2 (halfMassWithin_mono (hX j hj.1) ?_)
    exact (halfMassWithin_iff _ _).mpr ⟨o, h⟩
  refine (largeRadius_mass_le (m := fun j x => ‖U x j‖ ^ 2) o (Finset.subset_univ (torusBall o X))
    hsub (fun _ _ _ => sq_nonneg _) (fun j _ => hcol j) hsmallball).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) zero_le_two
  have hvar : frameVariation (energyWindow M a E) v U o y =
      ∑ j ∈ window, ‖atomEntry U o y j‖ := by
    simp only [frameVariation, hwindow, Finset.sum_filter]
  rw [hvar]
  refine Finset.sum_le_sum fun j _ => ?_
  have hentry : ‖atomEntry U o y j‖ = ‖U o j‖ * ‖U y j‖ := by
    rw [atomEntry, norm_mul, norm_star, mul_comm]
  rw [hentry, ← mul_pow]
  have hprod : ‖U o j‖ * ‖U y j‖ ≤ 1 :=
    (mul_le_mul (hle1 o j) (hle1 y j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact pow_le_of_le_one (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hprod two_ne_zero

/-- (48.9) [win:largemass] before division by the mean count: with `K_v ≍ K_E` on the window
(constant `A₀`, (48.1) [win:scales]) and (2.7) on the window for all pairs of sites, the
expected large count per site is at most
`4 a C_v √M K_E⁻¹ (1 + 8 R / c_v)² exp (-(c_v / 2) X / R)`, `R = e^{C₀ A₀ K_E}`,
`X = e^{c_+ K_E / A₀}`. -/
theorem largeState_density_le {l : ℕ} [NeZero l] {M a E cLow cHigh A₀ cv Cv C₀ : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hA₀ : 1 ≤ A₀) (hcHigh : 0 ≤ cHigh) (hcv : 0 < cv)
    (hCv : 0 ≤ Cv) (hC₀ : 0 ≤ C₀)
    (hA : ∀ v ∈ energyWindow M a E, scale M E / A₀ ≤ scale M v ∧ scale M v ≤ A₀ * scale M E)
    (hvar : ∀ x y : Site l, variationBound M cv Cv C₀ (energyWindow M a E) x y)
    {N : (Site l → ℝ) → Counts} (hN : realizesCounts M a E cLow cHigh N)
    (hint : Integrable (fun ω => (N ω).large) (noiseLaw l)) :
    (∫ ω, (N ω).large ∂noiseLaw l) / (l : ℝ) ^ 2 ≤
      4 * a * Cv * Real.sqrt M / scale M E *
        (1 + 8 * Real.exp (C₀ * A₀ * scale M E) / cv) ^ 2 *
        Real.exp (-(cv / 2) * Real.exp (cHigh / A₀ * scale M E) /
          Real.exp (C₀ * A₀ * scale M E)) := by
  have hK0 : 0 < scale M E := (scale_bounds hM E).1
  set K := scale M E with hK
  set R := Real.exp (C₀ * A₀ * K) with hR
  set X := Real.exp (cHigh / A₀ * K) with hXdef
  have hR0 : 0 < R := Real.exp_pos _
  have hX : ∀ u ∈ energyWindow M a E, X ≤ Real.exp (cHigh * scale M u) := fun u hu => by
    refine Real.exp_le_exp.mpr ?_
    calc cHigh / A₀ * K = cHigh * (K / A₀) := by ring
      _ ≤ cHigh * scale M u := mul_le_mul_of_nonneg_left (hA u hu).1 hcHigh
  choose D V _ hVint hae _ hVle using hvar
  -- the count is bounded by the variations, sample by sample
  have hall : ∀ᵐ ω ∂noiseLaw l, ∀ o y : Site l, ∀ v U, simpleFrame M ω v U →
      V o y ω = frameVariation (energyWindow M a E) v U o y :=
    ae_all_iff.2 fun o => ae_all_iff.2 fun y =>
      (hae o y).mono fun ω h v U hf => (h.2 v U hf).2.2
  have hpt : ∀ᵐ ω ∂noiseLaw l,
      (N ω).large ≤ 2 * ∑ o : Site l, ∑ y ∈ Finset.univ \ torusBall o X, V o y ω := by
    filter_upwards [hN, hall] with ω hω hVω
    obtain ⟨⟨v, U, hf⟩, hagree⟩ := hω
    rw [hagree v U hf]
    refine (largeState_frame_le hf fun j hj => hX _ hj).trans_eq ?_
    simp only [hVω _ _ v U hf]
  -- the mean of one variation
  have hmean : ∀ o y : Site l, ∫ ω, V o y ω ∂noiseLaw l ≤
      Cv * Real.sqrt M * (2 * a / K) * Real.exp (-cv * (torusDist o y : ℝ) / R) := by
    intro o y
    refine (hVle o y).trans ?_
    rw [mul_assoc (Cv * Real.sqrt M)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCv (Real.sqrt_nonneg M))
    have hfin : volume (energyWindow M a E) ≠ ⊤ := measure_Icc_lt_top.ne
    have hle : (∫ u in energyWindow M a E,
          Real.exp (-cv * (torusDist o y : ℝ) / Real.exp (C₀ * scale M u))) ≤
        ∫ _u in energyWindow M a E, Real.exp (-cv * (torusDist o y : ℝ) / R) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (integrableOn_const hfin) ?_
      have hW : MeasurableSet (energyWindow M a E) := measurableSet_Icc
      filter_upwards [ae_restrict_mem hW] with u hu
      have hlen : Real.exp (C₀ * scale M u) ≤ R := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hA u hu).2 hC₀
      rw [Real.exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (mul_nonneg hcv.le (Nat.cast_nonneg _))
        (Real.exp_pos _) hlen
    refine hle.trans_eq ?_
    have hKa : 0 ≤ a / K := div_nonneg ha.le hK0.le
    have hlen : volume.real (energyWindow M a E) = 2 * a / K := by
      rw [energyWindow, ← hK, Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [setIntegral_const, smul_eq_mul, hlen]
  -- sum the means over all pairs at distance more than `X`
  have hsum : Integrable
      (fun ω => 2 * ∑ o : Site l, ∑ y ∈ Finset.univ \ torusBall o X, V o y ω) (noiseLaw l) :=
    (integrable_finsetSum _ fun o _ => integrable_finsetSum _ fun y _ => hVint o y).const_mul 2
  have hE := integral_mono_ae hint hsum hpt
  rw [integral_const_mul, integral_finsetSum _ fun o _ =>
    integrable_finsetSum _ fun y _ => hVint o y] at hE
  simp only [integral_finsetSum _ fun y _ => hVint _ y] at hE
  set c := Cv * Real.sqrt M * (2 * a / K) with hc
  set T := (1 + 8 * R / cv) ^ 2 * Real.exp (-(cv / 2) * X / R) with hT
  have hc0 : 0 ≤ c :=
    mul_nonneg (mul_nonneg hCv (Real.sqrt_nonneg M)) (div_nonneg (by linarith) hK0.le)
  have hrow : ∀ o : Site l,
      ∑ y ∈ Finset.univ \ torusBall o X, ∫ ω, V o y ω ∂noiseLaw l ≤ c * T := by
    intro o
    refine (Finset.sum_le_sum fun y _ => hmean o y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (largeState_tail_le hcv hR0 o) hc0
  have htot := Finset.sum_le_sum fun o (_ : o ∈ (Finset.univ : Finset (Site l))) => hrow o
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    Nat.cast_mul] at htot
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
    exact pow_pos this 2
  rw [div_le_iff₀ hl]
  calc (∫ ω, (N ω).large ∂noiseLaw l)
      ≤ 2 * ((l : ℝ) * (l : ℝ) * (c * T)) := hE.trans (mul_le_mul_of_nonneg_left htot zero_le_two)
    _ = 4 * a * Cv * Real.sqrt M / K * (1 + 8 * R / cv) ^ 2 *
          Real.exp (-(cv / 2) * X / R) * (l : ℝ) ^ 2 := by
        rw [hc, hT]
        ring

end Anderson2D
