module

public import Anderson2D.Plane.Parseval
public import Anderson2D.Spectral.VariationPlane
public import Anderson2D.Count.WindowScales
public import Anderson2D.Plane.CountMeasurable
public import Anderson2D.Spectral.SimplePlane

/-!
# Large states on the plane

(48.9) [win:largemass] on the plane and the bound of the mean count of large states.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### One sample -/

/-- The variation of a Borel set under the plane spectral kernel is measurable in the sample. -/
private theorem largePlane_measurable_variation (M : ℝ) (y : Plane) {J : Set ℝ}
    (hJ : MeasurableSet J) : Measurable fun ω => (spectralKernel M ω y 0).variation J :=
  (Measure.measurable_coe hJ).comp <| Measurable.measure_of_isPiSystem
    (S := {s : Set ℝ | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen
    (fun _ hs => variationOpen_measurable M 0 y hs) (variationOpen_measurable M 0 y isOpen_univ)

/-- A unit vector that fails the half-mass test at radius `r ≥ X` has more than half of its mass
at distance more than `X` from the origin. -/
private theorem largePlane_outside_mass {ψ : Plane → ℂ} {r X : ℝ} (hu : IsUnitVec ψ)
    (hX : X ≤ r) (hψ : ¬planeHalfMassWithin ψ r) :
    1 ≤ 2 * ∑' y : Plane, if X < (planeDist 0 y : ℝ) then ENNReal.ofReal (‖ψ y‖ ^ 2) else 0 := by
  have hs : Summable fun y => ‖ψ y‖ ^ 2 := by
    simpa using hu.1.summable (by norm_num)
  have hin : ∑' y, (if (planeDist y 0 : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0) < 1 / 2 :=
    not_le.1 fun h => hψ ⟨0, h⟩
  have hins : Summable fun y => if (planeDist y 0 : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0 :=
    hs.of_nonneg_of_le (fun y => by split_ifs <;> positivity)
      fun y => by split_ifs <;> [exact le_rfl; positivity]
  have houts : Summable fun y => if X < (planeDist 0 y : ℝ) then ‖ψ y‖ ^ 2 else 0 :=
    hs.of_nonneg_of_le (fun y => by split_ifs <;> positivity)
      fun y => by split_ifs <;> [exact le_rfl; positivity]
  have hsum : ∑' y, ‖ψ y‖ ^ 2 ≤ (∑' y, if (planeDist y 0 : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0) +
      ∑' y, if X < (planeDist 0 y : ℝ) then ‖ψ y‖ ^ 2 else 0 := by
    rw [← hins.tsum_add houts]
    refine hs.tsum_le_tsum (fun y => ?_) (hins.add houts)
    have hd : planeDist y 0 = planeDist 0 y := by
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero]
      omega
    have h0 := sq_nonneg ‖ψ y‖
    rw [hd]
    split_ifs with h1 h2 h2 <;> linarith
  rw [hu.2] at hsum
  have hout : 1 / 2 ≤ ∑' y, if X < (planeDist 0 y : ℝ) then ‖ψ y‖ ^ 2 else 0 := by linarith
  have hcast : (∑' y : Plane, if X < (planeDist 0 y : ℝ) then ENNReal.ofReal (‖ψ y‖ ^ 2) else 0) =
      ENNReal.ofReal (∑' y, if X < (planeDist 0 y : ℝ) then ‖ψ y‖ ^ 2 else 0) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun y => by split_ifs <;> positivity) houts]
    refine tsum_congr fun y => ?_
    split_ifs <;> simp
  rw [hcast, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- (48.9) [win:largemass] at one sample with simple eigenvalues in `W`: the number of large
states anchored at the origin is at most twice the variation beyond distance `X`. -/
private theorem largePlane_count_le {M X : ℝ} {W : Set ℝ} {r : ℝ → ℝ}
    (hX : ∀ u ∈ W, X ≤ r u) {ω : Plane → ℝ} (hS : SimpleOn M ω W) :
    anchoredCount M W (fun e ψ => ¬planeHalfMassWithin ψ (r e)) ω ≤
      2 * ∑' y : Plane, if X < (planeDist 0 y : ℝ) then
        (spectralKernel M ω y 0).variation W else 0 := by
  unfold anchoredCount
  set S : Set ℝ := {e | e ∈ W ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧ IsUnitVec ψ ∧ AnchoredAtOrigin ψ ∧
    ¬planeHalfMassWithin ψ (r e)} with hSdef
  -- one state
  have hone : ∀ e : S, 1 ≤ 2 * ∑' y : Plane, if X < (planeDist 0 y : ℝ) then
      (spectralKernel M ω y 0).variation {(e : ℝ)} else 0 := by
    rintro ⟨e, heW, ψ, h1, h2, h3, h4⟩
    refine (largePlane_outside_mass h2 (hX e heW) h4).trans ?_
    gcongr 2 * ?_
    refine tsum_le_tsum fun y => ?_
    split_ifs
    · have hSe : SimpleOn M ω {e} := fun e' he' => by
        rw [Set.mem_singleton_iff.1 he']
        exact hS e heW
      refine le_trans ?_ ((spectralKernel M ω y 0).eNorm_measure_le_variation {e})
      rw [spectralKernel_atom_eq hSe h1 h2 0 y, ← ofReal_norm, norm_mul, norm_star, sq]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (h3.1 y) (norm_nonneg _))
    · exact le_rfl
  -- the atoms of the counted energies fit in the window
  have hatoms : ∀ y : Plane, ∑' e : S, (spectralKernel M ω y 0).variation {(e : ℝ)} ≤
      (spectralKernel M ω y 0).variation W := fun y => by
    refine (tsum_meas_le_meas_iUnion_of_disjoint _ (fun e : S => measurableSet_singleton (e : ℝ))
      fun e e' h => ?_).trans (measure_mono (Set.iUnion_subset fun e => ?_))
    · exact Set.disjoint_singleton.2 fun h' => h (Subtype.ext h')
    · obtain ⟨e, heW, -⟩ := e
      exact Set.singleton_subset_iff.2 heW
  rw [← ENNReal.tsum_set_one]
  refine (tsum_le_tsum hone).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_comm]
  gcongr 2 * ?_
  refine tsum_le_tsum fun y => ?_
  split_ifs
  · exact hatoms y
  · simp

/-- (48.9) [win:largemass], first step: a large state anchored at the origin has more than half
of its mass beyond distance `X`, so the mean count is at most twice the mean variation there. -/
theorem planeLarge_lintegral_le {M a E cHigh X : ℝ}
    (hX : ∀ u ∈ energyWindow M a E, X ≤ Real.exp (cHigh * scale M u))
    (hS : ∀ᵐ ω ∂planeLaw, SimpleOn M ω (energyWindow M a E)) :
    ∫⁻ ω, anchoredCount M (energyWindow M a E)
        (fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e))) ω ∂planeLaw ≤
      2 * ∑' y : Plane, if X < (planeDist 0 y : ℝ) then
        ∫⁻ ω, (spectralKernel M ω y 0).variation (energyWindow M a E) ∂planeLaw else 0 := by
  have hW : MeasurableSet (energyWindow M a E) := measurableSet_Icc
  have hm : ∀ y : Plane, Measurable fun ω => if X < (planeDist 0 y : ℝ) then
      (spectralKernel M ω y 0).variation (energyWindow M a E) else 0 := fun y => by
    split_ifs
    · exact largePlane_measurable_variation M y hW
    · exact measurable_const
  refine (lintegral_mono_ae (hS.mono fun ω hω => largePlane_count_le
    (r := fun e => Real.exp (cHigh * scale M e)) hX hω)).trans_eq ?_
  rw [lintegral_const_mul _ (Measurable.tsum hm), lintegral_tsum fun y => (hm y).aemeasurable]
  congr 1
  refine tsum_congr fun y => ?_
  split_ifs
  · rfl
  · exact lintegral_zero

/-! ### The exponential sum over the plane -/

/-- `Σ_n e^{-s |n|} ≤ 1 + 2/s` over the integers. -/
private theorem largePlane_int_sum {s : ℝ} (hs : 0 < s) :
    ∃ A : ℝ, HasSum (fun n : ℤ => Real.exp (-s * (n.natAbs : ℝ))) A ∧ A ≤ 1 + 2 / s := by
  set q := Real.exp (-s) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hpow : ∀ n : ℕ, Real.exp (-s * (n : ℝ)) = q ^ n := fun n => by
    rw [hq, ← Real.exp_natCast_mul, mul_comm]
  have hg := hasSum_geometric_of_lt_one hq0.le hq1
  have h1 : HasSum (fun n : ℕ => Real.exp (-s * (((n : ℤ)).natAbs : ℝ))) (1 - q)⁻¹ := by
    simpa only [Int.natAbs_natCast, hpow] using hg
  have h2 : HasSum (fun n : ℕ => Real.exp (-s * ((-((n : ℤ) + 1)).natAbs : ℝ)))
      (q * (1 - q)⁻¹) := by
    refine (hg.mul_left q).congr_fun fun n => ?_
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [this, hpow, pow_succ']
  refine ⟨_, HasSum.of_nat_of_neg_add_one h1 h2, ?_⟩
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hqs : q * (1 + s) ≤ 1 := by
    have h3 : q * Real.exp s = 1 := by rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine (mul_le_mul_of_nonneg_left ?_ hq0.le).trans_eq h3
    linarith [Real.add_one_le_exp s]
  have h4 : (1 - q)⁻¹ ≤ 1 + 1 / s := by
    rw [inv_le_iff_one_le_mul₀ h1q]
    have : (1 + 1 / s) * (1 - q) = (s + 1 - q * (1 + s)) / s := by field_simp; ring
    rw [this, le_div_iff₀ hs]
    linarith
  have h5 : q * (1 - q)⁻¹ = (1 - q)⁻¹ - 1 := by field_simp; ring
  have h6 : 2 / s = 2 * (1 / s) := by ring
  linarith

/-- The exponential sum of (48.9) [win:largemass] over the sites at distance more than `X` from
the origin, at length `R`. -/
private theorem largePlane_tail_le {c R X : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∑' y : Plane, (if X < (planeDist 0 y : ℝ) then
        ENNReal.ofReal (Real.exp (-c * (planeDist 0 y : ℝ) / R)) else 0) ≤
      ENNReal.ofReal ((1 + 8 * R / c) ^ 2 * Real.exp (-(c / 2) * X / R)) := by
  set s := c / (4 * R) with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨A, hA, hAle⟩ := largePlane_int_sum hs0
  have hA0 : 0 ≤ A := hA.nonneg fun _ => (Real.exp_pos _).le
  have h8 : 1 + 2 / s = 1 + 8 * R / c := by
    rw [hs, div_div_eq_mul_div]
    ring
  rw [h8] at hAle
  have hprod := (hA.mul hA (hA.summable.mul_of_nonneg hA.summable (fun _ => (Real.exp_pos _).le)
    fun _ => (Real.exp_pos _).le)).mul_left (Real.exp (-(c / 2) * X / R))
  calc _ ≤ ∑' y : Plane, ENNReal.ofReal (Real.exp (-(c / 2) * X / R) *
        (Real.exp (-s * (y.1.natAbs : ℝ)) * Real.exp (-s * (y.2.natAbs : ℝ)))) := by
        refine tsum_le_tsum fun y => ?_
        split_ifs with hX
        · refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (y.1.natAbs : ℝ) ≤ (planeDist 0 y : ℝ) := by
            refine Nat.cast_le.2 (le_trans (le_of_eq ?_) (le_max_left _ _))
            simp
          have h2 : (y.2.natAbs : ℝ) ≤ (planeDist 0 y : ℝ) := by
            refine Nat.cast_le.2 (le_trans (le_of_eq ?_) (le_max_right _ _))
            simp
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have hsplit : -c * (planeDist 0 y : ℝ) / R =
              -(c / 2) * (planeDist 0 y : ℝ) / R + -s * (2 * (planeDist 0 y : ℝ)) := by
            rw [hs]
            field_simp
            ring
          have hfar : -(c / 2) * (planeDist 0 y : ℝ) / R ≤ -(c / 2) * X / R :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hX.le (by linarith)) hR.le
          have hsum := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hs0.le
          linarith
        · exact zero_le
    _ = ENNReal.ofReal (Real.exp (-(c / 2) * X / R) * (A * A)) := by
        rw [← hprod.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hprod.summable]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm, ← sq]
        gcongr

/-! ### The mean variation and the final comparison -/

/-- (2.7) [bulk:variation] on a window whose scales are at most `A K_E`: the mean variation decays
at the common length `e^{C₀ A K_E}`. -/
private theorem largePlane_mean_le {M a E c C C₀ A : ℝ} (hM : 0 < M) (ha : 0 < a) (hc : 0 < c)
    (hC : 0 < C) (hC₀ : 0 < C₀) (hA : ∀ u ∈ energyWindow M a E, scale M u ≤ A * scale M E)
    {y : Plane}
    (hV : planeVariationBound M c C C₀ (spectralKernel M) (energyWindow M a E) 0 y) :
    ∫⁻ ω, (spectralKernel M ω y 0).variation (energyWindow M a E) ∂planeLaw ≤
      ENNReal.ofReal (C * Real.sqrt M * (2 * a / scale M E)) *
        ENNReal.ofReal (Real.exp (-c * (planeDist 0 y : ℝ) / Real.exp (C₀ * A * scale M E))) := by
  have hK : 0 < scale M E := (scale_bounds hM E).1
  refine hV.2.2.2.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (C * Real.sqrt M)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hfin : volume (energyWindow M a E) ≠ ⊤ := measure_Icc_lt_top.ne
  have hle : (∫ u in energyWindow M a E,
        Real.exp (-c * (planeDist 0 y : ℝ) / Real.exp (C₀ * scale M u))) ≤
      ∫ _u in energyWindow M a E,
        Real.exp (-c * (planeDist 0 y : ℝ) / Real.exp (C₀ * A * scale M E)) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (integrableOn_const hfin) ?_
    have hW : MeasurableSet (energyWindow M a E) := measurableSet_Icc
    filter_upwards [ae_restrict_mem hW] with u hu
    have hlen : Real.exp (C₀ * scale M u) ≤ Real.exp (C₀ * A * scale M E) := by
      refine Real.exp_le_exp.mpr ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA u hu) hC₀.le
    rw [Real.exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hlen
  refine hle.trans_eq ?_
  have hKa : 0 ≤ a / scale M E := by positivity
  have hlen : volume.real (energyWindow M a E) = 2 * a / scale M E := by
    rw [energyWindow, Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [setIntegral_const, smul_eq_mul, hlen]

/-- The last inequality of (48.9) [win:largemass]: the double exponential absorbs `√M` and the
powers of the length `e^{B K}`. -/
private theorem largePlane_final {M K B c : ℝ} (hM : 0 < M) (hc : 0 < c) (hB : 0 ≤ B)
    (hlog : Real.log M ≤ K) (hM₀ : 2 * (3 + 4 * B) / c ≤ M) :
    Real.sqrt M * Real.exp (B * K) ^ 2 * Real.exp (-(c / 2) * Real.exp (2 * K)) ≤
      Real.exp (-Real.exp K) := by
  have hsqrt : Real.sqrt M = Real.exp (Real.log M / 2) := by
    rw [← Real.log_sqrt hM.le, Real.exp_log (Real.sqrt_pos.2 hM)]
  have hMe : M ≤ Real.exp K := (Real.log_le_iff_le_exp hM).1 hlog
  have hKe : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have h2 : Real.exp (2 * K) = Real.exp K * Real.exp K := by rw [← Real.exp_add]; ring_nf
  rw [hsqrt, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, h2]
  have h3 : 2 * (3 + 4 * B) ≤ Real.exp K * c := (div_le_iff₀ hc).1 (hM₀.trans hMe)
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos K).le
  have h5 : B * K ≤ B * Real.exp K := mul_le_mul_of_nonneg_left hKe hB
  have h6 : 0 ≤ B * Real.exp K := by positivity
  have h7 := Real.exp_pos K
  push_cast
  linarith

/-- §48 [sec:window], large states on the plane: their mean anchored count is at most
`C exp(-e^{c K_E}) h(E)²/M`. -/
theorem largeMassPlane_of_variation (hV : PlaneVariationTarget) :
    ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a →
      ∃ cHigh c C M₀ : ℝ, 1 < cHigh ∧ 0 < c ∧ 0 < C ∧ 1 < M₀ ∧
        ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ,
          (∀ᵐ ω ∂planeLaw, SimpleOn M ω (energyWindow M a E)) →
          ∫⁻ ω, anchoredCount M (energyWindow M a E)
              (fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e))) ω ∂planeLaw ≤
            ENNReal.ofReal (C * Real.exp (-Real.exp (c * scale M E))) *
              ENNReal.ofReal (height M E ^ 2 / M) := by
  intro κ a hκ hκ4 ha
  obtain ⟨cv, Cv, C₀, Mv, hcv, hCv, hC₀, hMv, hvar⟩ := hV (κ / 2) (by linarith) (by linarith)
  obtain ⟨A₀, MA, hA₀, -, hcomp⟩ := scale_window_comparable ha
  obtain ⟨MW, -, hWin⟩ := energyWindow_subset_bulk hκ ha
  obtain ⟨M₁, -, hlog⟩ := log_le_mul_scale (ε := 1) one_pos
  have hA0 : 0 < A₀ := by linarith
  refine ⟨A₀ * (C₀ * A₀ + 2), 1, 4 * a * Cv * (1 + 8 / cv) ^ 2,
    max Mv (max MA (max MW (max M₁ (2 * (3 + 4 * (C₀ * A₀)) / cv)))), ?_, one_pos, by positivity,
    lt_of_lt_of_le hMv (le_max_left _ _), ?_⟩
  · have : 0 < C₀ * A₀ := by positivity
    nlinarith
  intro M hM E hE hsimple
  simp only [max_le_iff] at hM
  obtain ⟨hM1, hM2, hM3, hM4, hM5⟩ := hM
  have hM0 : 0 < M := by linarith
  have hK : 0 < scale M E := (scale_bounds hM0 E).1
  have hh1 := one_le_height M E
  -- the scales on the window
  have hscale : ∀ u ∈ energyWindow M a E,
      scale M E / A₀ ≤ scale M u ∧ scale M u ≤ A₀ * scale M E := fun u hu => by
    refine hcomp M hM2 E u ?_
    have h1 : |u - E| ≤ a / scale M E := by
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2]
    refine h1.trans ?_
    gcongr
    linarith
  set K := scale M E with hKdef
  set R := Real.exp (C₀ * A₀ * K) with hR
  set X := Real.exp ((C₀ * A₀ + 2) * K) with hXdef
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hX : ∀ u ∈ energyWindow M a E,
      X ≤ Real.exp (A₀ * (C₀ * A₀ + 2) * scale M u) := fun u hu => by
    refine Real.exp_le_exp.2 ?_
    have h1 := (div_le_iff₀ hA0).1 (hscale u hu).1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C₀ * A₀ + 2)
    linarith
  have hXR : -(cv / 2) * X / R = -(cv / 2) * Real.exp (2 * K) := by
    rw [mul_div_assoc, hXdef, hR, ← Real.exp_sub]
    ring_nf
  have hterm : ∀ y : Plane, (if X < (planeDist 0 y : ℝ) then
        ∫⁻ ω, (spectralKernel M ω y 0).variation (energyWindow M a E) ∂planeLaw else 0) ≤
      ENNReal.ofReal (Cv * Real.sqrt M * (2 * a / K)) * if X < (planeDist 0 y : ℝ) then
        ENNReal.ofReal (Real.exp (-cv * (planeDist 0 y : ℝ) / R)) else 0 := fun y => by
    split_ifs
    · exact largePlane_mean_le hM0 ha hcv hCv hC₀ (fun u hu => (hscale u hu).2)
        (hvar M hM1 0 y _ measurableSet_Icc (hWin M hM3 E hE))
    · exact zero_le
  refine (planeLarge_lintegral_le hX hsimple).trans ?_
  calc _ ≤ 2 * (ENNReal.ofReal (Cv * Real.sqrt M * (2 * a / K)) *
        ENNReal.ofReal ((1 + 8 * R / cv) ^ 2 * Real.exp (-(cv / 2) * X / R))) := by
        gcongr 2 * ?_
        refine (tsum_le_tsum hterm).trans ?_
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact largePlane_tail_le hcv (Real.exp_pos _)
    _ = ENNReal.ofReal (2 * (Cv * Real.sqrt M * (2 * a / K) *
          ((1 + 8 * R / cv) ^ 2 * Real.exp (-(cv / 2) * X / R)))) := by
        have h0 : 0 ≤ Cv * Real.sqrt M * (2 * a / K) := by positivity
        rw [← ENNReal.ofReal_mul h0, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfin := largePlane_final hM0 hcv (by positivity : 0 ≤ C₀ * A₀)
          (by simpa using hlog M hM4 E) hM5
        have hsum : 1 + 8 * R / cv ≤ (1 + 8 / cv) * R := by
          have : (1 + 8 / cv) * R = R + 8 * R / cv := by ring
          linarith
        have hinv : 1 / K ≤ height M E ^ 2 / M := by
          rw [hKdef, scale, one_div_div]
          gcongr
          exact le_self_pow₀ hh1 two_ne_zero
        rw [hXR, one_mul]
        calc _ ≤ 2 * (Cv * Real.sqrt M * (2 * a / K) *
              (((1 + 8 / cv) * R) ^ 2 * Real.exp (-(cv / 2) * Real.exp (2 * K)))) := by gcongr
          _ = 4 * a * Cv * (1 + 8 / cv) ^ 2 * (Real.sqrt M * R ^ 2 *
              Real.exp (-(cv / 2) * Real.exp (2 * K))) * (1 / K) := by ring
          _ ≤ 4 * a * Cv * (1 + 8 / cv) ^ 2 * Real.exp (-Real.exp K) *
              (height M E ^ 2 / M) := by gcongr

end Anderson2D
