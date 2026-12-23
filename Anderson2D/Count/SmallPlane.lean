module

public import Anderson2D.Count.DensityMass
public import Anderson2D.Count.PlaneAtom
public import Anderson2D.Count.WindowScales
public import Anderson2D.Count.Transport
public import Anderson2D.Spectral.SimplePlane
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small states on the plane

(48.8) [win:smallmass] on the plane and the bound of the mean count of small states.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### The energy net and the size of a ball -/

/-- A net of mesh `ζ` in the window `[c - w, c + w]` with at most `2 w / ζ + 1` points. -/
private theorem smallPlane_net (c : ℝ) {w ζ : ℝ} (hw : 0 ≤ w) (hζ : 0 < ζ) :
    ∃ n : ℕ, (n : ℝ) ≤ 2 * w / ζ ∧
      (∀ k ∈ Finset.range (n + 1), c - w + k * ζ ∈ Set.Icc (c - w) (c + w)) ∧
      ∀ v ∈ Set.Icc (c - w) (c + w), ∃ k ∈ Finset.range (n + 1),
        |v - (c - w + k * ζ)| ≤ ζ := by
  have h0 : 0 ≤ 2 * w / ζ := div_nonneg (by linarith) hζ.le
  refine ⟨⌊2 * w / ζ⌋₊, Nat.floor_le h0, fun k hk => ?_, fun v hv => ?_⟩
  · have hk' : (k : ℝ) ≤ 2 * w / ζ :=
      (Nat.le_floor_iff h0).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [le_div_iff₀ hζ] at hk'
    have : 0 ≤ (k : ℝ) * ζ := mul_nonneg (Nat.cast_nonneg _) hζ.le
    constructor <;> linarith
  · have hd0 : 0 ≤ (v - (c - w)) / ζ := div_nonneg (by linarith [hv.1]) hζ.le
    refine ⟨⌊(v - (c - w)) / ζ⌋₊, Finset.mem_range.2 (Nat.lt_succ_iff.2 ?_), ?_⟩
    · exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hv.2]) hζ.le)
    · have h1 := Nat.floor_le hd0
      have h2 := Nat.lt_floor_add_one ((v - (c - w)) / ζ)
      rw [le_div_iff₀ hζ] at h1
      rw [div_lt_iff₀ hζ] at h2
      rw [abs_le]
      constructor <;> linarith

/-- A closed max-distance ball of radius `r ≥ 0` in the plane lies in a set of at most
`(2 r + 1)²` sites. -/
private theorem smallPlane_ball_card (z : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ∃ S : Finset Plane, (∀ y, (planeDist y z : ℝ) ≤ r → y ∈ S) ∧
      (S.card : ℝ) ≤ (2 * r + 1) ^ 2 := by
  refine ⟨Finset.Icc (z.1 - ⌊r⌋₊) (z.1 + ⌊r⌋₊) ×ˢ Finset.Icc (z.2 - ⌊r⌋₊) (z.2 + ⌊r⌋₊),
    fun y hy => ?_, ?_⟩
  · have h := Nat.le_floor hy
    simp only [planeDist, max_le_iff] at h
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  · have hc : ∀ t : ℤ, (Finset.Icc (t - ⌊r⌋₊) (t + ⌊r⌋₊)).card = 2 * ⌊r⌋₊ + 1 := fun t => by
      rw [Int.card_Icc]
      omega
    have := Nat.floor_le hr
    rw [Finset.card_product, hc, hc, sq]
    push_cast
    gcongr

/-- The ball condition behind (48.8) [win:smallmass]: a closed ball of radius at most `e^P`
times `V^{-2/3}` is at most `1/6` when `L ≥ M⁴ e^{64 P}` and `M ≥ 3`. -/
private theorem smallPlane_ball_le {M P r L : ℝ} (hM : 3 ≤ M) (hP : 0 ≤ P) (hr0 : 0 ≤ r)
    (hr : r ≤ Real.exp P) (hL : M ^ 4 * Real.exp (64 * P) ≤ L) :
    (2 * r + 1) ^ 2 * (L ^ 2) ^ (-(2 / 3) : ℝ) ≤ 1 / 6 := by
  have he : 1 ≤ Real.exp P := Real.one_le_exp hP
  have hcard : (2 * r + 1) ^ 2 ≤ 9 * Real.exp P ^ 2 := by
    calc (2 * r + 1) ^ 2 ≤ (3 * Real.exp P) ^ 2 := by gcongr; linarith
      _ = 9 * Real.exp P ^ 2 := by ring
  have h81 : 81 * Real.exp P ^ 2 ≤ L := by
    refine le_trans ?_ hL
    have hM4 : (81 : ℝ) ≤ M ^ 4 := by
      calc (81 : ℝ) = 3 ^ 4 := by norm_num
        _ ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM 4
    have h64 : Real.exp P ^ 2 ≤ Real.exp (64 * P) := by
      rw [show (64 : ℝ) * P = ((64 : ℕ) : ℝ) * P by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_right₀ he (by norm_num)
    exact mul_le_mul hM4 h64 (by positivity) (by positivity)
  have hL1 : 1 ≤ L := le_trans (by nlinarith) h81
  have hL0 : 0 < L := by linarith
  have hLV : L ≤ (L ^ 2) ^ (2 / 3 : ℝ) := by
    calc L = (L ^ 2) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hL0.le]
      _ ≤ (L ^ 2) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hL1) (by norm_num)
  rw [Real.rpow_neg (sq_nonneg L), ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos (pow_pos hL0 2) _)]
  nlinarith

/-! ### The mass on bad sites -/

/-- A vector that passes the half-mass test at radius `r`, and has `|ψ(x)|² ≤ q` off a set
`S` with `(2 r + 1)² q ≤ 1/6`, has mass at least `1/3` on `S`. -/
private theorem smallPlane_bad_mass {ψ : Plane → ℂ} {r q : ℝ} (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hball : (2 * r + 1) ^ 2 * q ≤ 1 / 6) (hhalf : planeHalfMassWithin ψ r)
    {S : Set Plane} (hS : ∀ x ∉ S, ‖ψ x‖ ^ 2 ≤ q) :
    1 ≤ 3 * ∑' x, S.indicator (fun x => ENNReal.ofReal (‖ψ x‖ ^ 2)) x := by
  classical
  obtain ⟨z, hz⟩ := hhalf
  obtain ⟨T, hT, hcard⟩ := smallPlane_ball_card z hr
  have h1 : (1 : ℝ) / 2 ≤ ∑ y ∈ T, ‖ψ y‖ ^ 2 := by
    rw [tsum_eq_sum (s := T) fun y hy => ite_eq_right fun h => hy (hT y h)] at hz
    refine hz.trans (Finset.sum_le_sum fun y _ => ?_)
    split_ifs
    · exact le_rfl
    · positivity
  have h2 : ∑ y ∈ T, ‖ψ y‖ ^ 2 ≤ (∑ y ∈ T, S.indicator (fun x => ‖ψ x‖ ^ 2) y) + 1 / 6 := by
    calc ∑ y ∈ T, ‖ψ y‖ ^ 2 ≤ ∑ y ∈ T, (S.indicator (fun x => ‖ψ x‖ ^ 2) y + q) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : y ∈ S
          · rw [Set.indicator_of_mem hy]
            linarith
          · rw [Set.indicator_of_notMem hy, zero_add]
            exact hS y hy
      _ = (∑ y ∈ T, S.indicator (fun x => ‖ψ x‖ ^ 2) y) + T.card * q := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have : (T.card : ℝ) * q ≤ (2 * r + 1) ^ 2 * q := by gcongr
          linarith
  have h3 : 1 / 3 ≤ ∑ y ∈ T, S.indicator (fun x => ‖ψ x‖ ^ 2) y := by linarith
  have h4 : ENNReal.ofReal (1 / 3) ≤
      ∑' x, S.indicator (fun x => ENNReal.ofReal (‖ψ x‖ ^ 2)) x := by
    refine (ENNReal.ofReal_le_ofReal h3).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) y]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (sum_le_tsum T)
    by_cases hy : y ∈ S <;> simp [hy]
  calc (1 : ℝ≥0∞) = 3 * ENNReal.ofReal (1 / 3) := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ _ := by gcongr

/-! ### Counting by translation -/

/-- The half-mass test does not see a translation. -/
private theorem smallPlane_halfMass_shift (r : ℝ) (ψ : Plane → ℂ) (a : Plane) :
    planeHalfMassWithin (fun y => ψ (y + a)) r ↔ planeHalfMassWithin ψ r := by
  have key : ∀ z : Plane, (∑' y, if (planeDist y z : ℝ) ≤ r then ‖ψ (y + a)‖ ^ 2 else 0) =
      ∑' y, if (planeDist y (z + a) : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0 := fun z => by
    rw [← (Equiv.addRight a).tsum_eq fun y =>
      if (planeDist y (z + a) : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0]
    refine tsum_congr fun y => ?_
    simp only [Equiv.coe_addRight, planeDist, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
    split_ifs with h
    · exact ite_eq_left h
    · exact ite_eq_right h
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z + a, by rwa [← key]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z - a, by rwa [key, sub_add_cancel]⟩

/-- The square of the sample at `x + a` is the square at `x` of the translated sample. -/
private theorem smallPlane_square_shift (L : ℕ) [NeZero L] (ω : Plane → ℝ) (x a : Plane) :
    planeSquare L ω (x + a) = planeSquare L (fun z => ω (z + a)) x := by
  funext i
  simp only [planeSquare, add_right_comm x a]

/-- The counting step of (48.8) [win:smallmass]: a site is bad when the square of the sample at
it lies in `B`. If every counted state has mass at least `1/3` on the bad sites, the mean
anchored count is at most three times the probability of `B`. -/
private theorem smallPlane_transport {L : ℕ} [NeZero L] {B : Set (Site L → ℝ)}
    (hB : MeasurableSet B) {M : ℝ} {W : Set ℝ} (hW : IsClosed W)
    {test : ℝ → (Plane → ℂ) → Prop} (ht : AdmissibleTest test)
    (hshift : ∀ e ψ (a : Plane), (test e (fun y => ψ (y + a)) ↔ test e ψ))
    (hS : ∀ᵐ ω ∂planeLaw, SimpleOn M ω W)
    (hmass : ∀ ω, ∀ e ∈ W, ∀ ψ, IsPlaneEigen M ω e ψ → IsUnitVec ψ → test e ψ →
      1 ≤ 3 * ∑' x, {x | planeSquare L ω x ∈ B}.indicator
        (fun x => ENNReal.ofReal (‖ψ x‖ ^ 2)) x) :
    ∫⁻ ω, anchoredCount M W test ω ∂planeLaw ≤ 3 * noiseLaw L B := by
  have hprob : ∀ ω x, IsProbabilityMeasure (spectralKernel M ω x x).variation :=
    fun ω x => ⟨(spectralKernel_diag M ω x).1⟩
  set bad : Plane → Set (Plane → ℝ) := fun x => (fun ω => planeSquare L ω x) ⁻¹' B with hbad
  have hbadm : ∀ x, MeasurableSet (bad x) := fun x =>
    (measurePreserving_planeSquare L x).measurable hB
  set F : Plane → Plane → (Plane → ℝ) → ℝ≥0∞ :=
    fun x y => (bad x).indicator (densityMass_flow M W test x y) with hF
  have hFm : ∀ x y, Measurable (F x y) := fun x y =>
    (densityMass_measurable_flow M hW ht hshift x y).indicator (hbadm x)
  have hFcov : ∀ x y a ω, F (x + a) (y + a) ω = F x y fun z => ω (z + a) := by
    intro x y a ω
    have hiff : ω ∈ bad (x + a) ↔ (fun z => ω (z + a)) ∈ bad x := by
      simp only [hbad, Set.mem_preimage, smallPlane_square_shift]
    by_cases h : ω ∈ bad (x + a)
    · simp only [hF, Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h),
        densityMass_flow_shift hshift]
    · simp only [hF, Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (hiff.2 h')]
  -- the mass received at the origin
  have hin : ∀ ω, SimpleOn M ω W → anchoredCount M W test ω ≤ 3 * ∑' x, F x 0 ω := by
    intro ω hω
    have hswap : ∑' x, F x 0 ω = ∑' e : densityMass_energies M W test 0 ω, ∑' x,
        {x | planeSquare L ω x ∈ B}.indicator
          (fun x => (spectralKernel M ω x x).variation {(e : ℝ)}) x := by
      rw [tsum_comm]
      refine tsum_congr fun x => ?_
      by_cases h : ω ∈ bad x
      · have h' : x ∈ {x | planeSquare L ω x ∈ B} := h
        simp only [hF, Set.indicator_of_mem h, Set.indicator_of_mem h', densityMass_flow]
      · have h' : x ∉ {x | planeSquare L ω x ∈ B} := h
        simp only [hF, Set.indicator_of_notMem h, Set.indicator_of_notMem h', tsum_zero]
    rw [← densityMass_encard_zero, ← ENNReal.tsum_set_one, hswap, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum ?_
    rintro ⟨e, heW, ψ, h1, h2, -, h4⟩
    have hterm : ∀ x, (spectralKernel M ω x x).variation {e} = ENNReal.ofReal (‖ψ x‖ ^ 2) := by
      intro x
      have hSe : SimpleOn M ω {e} := fun e' he' => by
        rw [Set.mem_singleton_iff.1 he']
        exact hω e heW
      have h := (spectralKernel_diag M ω x).2 _ (measurableSet_singleton e)
      rw [spectralKernel_atom_eq hSe h1 h2 x x, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq] at h
      have := hprob ω x
      rw [Complex.ofReal_injective h, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp only [hterm]
    exact hmass ω e heW ψ h1 h2 h4
  -- the mass sent from the origin, by Bessel's inequality
  have hout : ∀ ω, SimpleOn M ω W → ∑' y, F 0 y ω ≤ (bad 0).indicator 1 ω := by
    intro ω hω
    by_cases h : ω ∈ bad 0
    · simp only [hF, Set.indicator_of_mem h, Pi.one_apply]
      have := hprob ω 0
      rw [densityMass_tsum_out hω, densityMass_tsum_atoms]
      exact prob_le_one
    · simp only [hF, Set.indicator_of_notMem h, tsum_zero, le_refl]
  calc ∫⁻ ω, anchoredCount M W test ω ∂planeLaw
      ≤ ∫⁻ ω, 3 * ∑' x, F x 0 ω ∂planeLaw := lintegral_mono_ae (hS.mono hin)
    _ = 3 * ∫⁻ ω, ∑' x, F x 0 ω ∂planeLaw :=
        lintegral_const_mul _ (Measurable.tsum fun x => hFm x 0)
    _ = 3 * ∫⁻ ω, ∑' y, F 0 y ω ∂planeLaw := by rw [lintegral_tsum_transport hFm hFcov]
    _ ≤ 3 * ∫⁻ ω, (bad 0).indicator 1 ω ∂planeLaw := by
        gcongr 3 * ?_
        exact lintegral_mono_ae (hS.mono hout)
    _ = 3 * noiseLaw L B := by
        rw [lintegral_indicator_one (hbadm 0),
          (measurePreserving_planeSquare L 0).measure_preimage hB.nullMeasurableSet]

/-! ### The density of small states -/

/-- (48.8) [win:smallmass] on the plane: the mean anchored small-state count is at most
`3 V^{-28}`. -/
theorem planeSmall_lintegral_le {a Ck : ℝ} (ha : 0 < a) (hCk : 0 < Ck) :
    ∃ V₀ : ℝ, ∀ {L : ℕ} [NeZero L] {M E cLow : ℝ}, 0 < M →
      V₀ ≤ (L : ℝ) ^ 2 → 1 ≤ scale M E →
      (∀ u ∈ energyWindow M a E,
        (2 * Real.exp (cLow * scale M u) + 1) ^ 2 * ((L : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) ≤ 1 / 6) →
      ∀ ℓ K : ℝ → ℝ, (∀ u, 1 ≤ K u) →
      (∀ u, 0 < ℓ u ∧ ℓ u ≤ ((L : ℝ) ^ 2) ^ (3 / 8 + 1 / 100 : ℝ)) →
      (∀ u ∈ energyWindow M a E,
        noiseLaw L {ω' | ¬ restriction_rowGood L M u (((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ))
          (ℓ u) (K u) Ck ω'} ≤ ENNReal.ofReal (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ))) →
      (∀ᵐ ω ∂planeLaw, SimpleOn M ω (energyWindow M a E)) →
      ∫⁻ ω, anchoredCount M (energyWindow M a E)
          (fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow * scale M e))) ω ∂planeLaw ≤
        ENNReal.ofReal (3 * ((L : ℝ) ^ 2) ^ (-28 : ℝ)) := by
  obtain ⟨V₁, hatom⟩ := planeAtom_sq_le hCk
  refine ⟨max V₁ (max (4 * a + 2) 1), ?_⟩
  intro L _ M E cLow hM hV hscale hball ℓ K hK hℓ hfail hsimple
  have hV1 : 1 ≤ (L : ℝ) ^ 2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hV
  have hVa : 4 * a + 2 ≤ (L : ℝ) ^ 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hV
  have hV0 : 0 < (L : ℝ) ^ 2 := by linarith
  set ζ : ℝ := ((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) with hζdef
  have hζ0 : 0 < ζ := Real.rpow_pos_of_pos hV0 _
  -- the deterministic net of the window
  have hw : 0 ≤ a / scale M E := div_nonneg ha.le (by linarith)
  obtain ⟨n, hn, hmem, hnet⟩ := smallPlane_net E hw hζ0
  set u : ℕ → ℝ := fun k => E - a / scale M E + k * ζ with hu
  set G : ℕ → Set (Site L → ℝ) :=
    fun k => {ω' | ¬ restriction_rowGood L M (u k) ζ (ℓ (u k)) (K (u k)) Ck ω'} with hG
  set B : Set (Site L → ℝ) := ⋃ k ∈ Finset.range (n + 1), G k with hB
  -- the union bound of (48.6) [win:bad]
  have hreal : ((n + 1 : ℕ) : ℝ) * (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ)) ≤
      ((L : ℝ) ^ 2) ^ (-28 : ℝ) := by
    have hζinv : 2 * (a / scale M E) / ζ ≤ 2 * a * ((L : ℝ) ^ 2) ^ (3 / 4 : ℝ) := by
      rw [hζdef, Real.rpow_neg hV0.le, div_inv_eq_mul]
      gcongr
      exact div_le_self ha.le hscale
    have h34 : 1 ≤ ((L : ℝ) ^ 2) ^ (3 / 4 : ℝ) := Real.one_le_rpow hV1 (by norm_num)
    have hcount : ((n + 1 : ℕ) : ℝ) * 2 ≤ ((L : ℝ) ^ 2) ^ (1 + 3 / 4 : ℝ) := by
      rw [Real.rpow_add hV0, Real.rpow_one]
      have h1 : (n : ℝ) ≤ 2 * a * ((L : ℝ) ^ 2) ^ (3 / 4 : ℝ) := hn.trans hζinv
      have h2 : (4 * a + 2) * ((L : ℝ) ^ 2) ^ (3 / 4 : ℝ) ≤
          (L : ℝ) ^ 2 * ((L : ℝ) ^ 2) ^ (3 / 4 : ℝ) := by gcongr
      push_cast
      nlinarith
    calc ((n + 1 : ℕ) : ℝ) * (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ))
        = (((n + 1 : ℕ) : ℝ) * 2) * ((L : ℝ) ^ 2) ^ (-60 : ℝ) := by ring
      _ ≤ ((L : ℝ) ^ 2) ^ (1 + 3 / 4 : ℝ) * ((L : ℝ) ^ 2) ^ (-60 : ℝ) := by
          gcongr
      _ = ((L : ℝ) ^ 2) ^ (1 + 3 / 4 + -60 : ℝ) := (Real.rpow_add hV0 _ _).symm
      _ ≤ ((L : ℝ) ^ 2) ^ (-28 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have hBprob : noiseLaw L B ≤ ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-28 : ℝ)) := by
    calc noiseLaw L B ≤ ∑ k ∈ Finset.range (n + 1), noiseLaw L (G k) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), ENNReal.ofReal (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ)) :=
          Finset.sum_le_sum fun k hk => hfail (u k) (hmem k hk)
      _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  -- the bad sites are read from a measurable hull of the failure event
  have hcount := smallPlane_transport (L := L) (M := M) (W := energyWindow M a E)
    (measurableSet_toMeasurable (noiseLaw L) B) isClosed_Icc
    (admissibleTest_halfMass (r := fun e => Real.exp (cLow * scale M e))
      (Real.continuous_exp.comp (continuous_const.mul (continuous_scale hM))))
    (fun _ ψ a => smallPlane_halfMass_shift _ ψ a) hsimple
    fun ω e he ψ h1 h2 h4 => by
      refine smallPlane_bad_mass (Real.exp_pos _).le (Real.rpow_nonneg hV0.le _)
        (hball e he) h4 fun x hx => ?_
      -- the atom bound (48.7) [win:atom] off the bad sites
      obtain ⟨k, hk, hkv⟩ := hnet e he
      have hgood : restriction_rowGood L M (u k) ζ (ℓ (u k)) (K (u k)) Ck
          (planeSquare L ω x) := by
        by_contra h
        exact hx (subset_toMeasurable _ _ (Set.mem_biUnion hk h))
      exact hatom ((le_max_left _ _).trans hV) M ω x (u k) e (ℓ (u k)) (K (u k)) ψ
        (hK _) (hℓ _).1 (hℓ _).2 hgood hkv h1 h2
  refine hcount.trans ?_
  rw [measure_toMeasurable, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  gcongr

/-- §48 [sec:window], small states on the plane: their mean anchored count is at most
`C e^{-c K_E} h(E)²/M`. -/
theorem smallMassPlane_of_row (hR : RowTarget) :
    ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a →
      ∃ cLow c C M₀ : ℝ, 0 < cLow ∧ cLow ≤ 1 ∧ 0 < c ∧ 0 < C ∧ 1 < M₀ ∧
        ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ,
          (∀ᵐ ω ∂planeLaw, SimpleOn M ω (energyWindow M a E)) →
          ∫⁻ ω, anchoredCount M (energyWindow M a E)
              (fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow * scale M e))) ω ∂planeLaw ≤
            ENNReal.ofReal (C * Real.exp (-c * scale M E)) *
              ENNReal.ofReal (height M E ^ 2 / M) := by
  intro κ a hκ hκ4 ha
  obtain ⟨b₀, Ck, CL, hb₀, hCk, -, hrow⟩ := hR κ a hκ hκ4 ha
  obtain ⟨A₀, MA, hA₀, -, hcomp⟩ := scale_window_comparable ha
  obtain ⟨V₀, hsmall⟩ := planeSmall_lintegral_le ha hCk
  obtain ⟨M₁, -, hlog⟩ := log_le_mul_scale (ε := 1) one_pos
  obtain ⟨b, hb, hbb₀, hb1⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ b₀ ∧ b ≤ 1 :=
    ⟨min b₀ 1, lt_min hb₀ one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨MR, -, hMR⟩ := hrow b hb hbb₀
  have hA0 : 0 < A₀ := by linarith
  refine ⟨b / (2 * A₀), b, 3, max MR (max MA (max M₁ (max V₀ 3))), by positivity, ?_, hb,
    by norm_num, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (by simp)
  intro M hM E hE hsimple
  simp only [max_le_iff] at hM
  obtain ⟨hM1, hM2, hM3, hM4, hM5⟩ := hM
  have hM0 : 0 < M := by linarith
  have hK1 : 1 ≤ scale M E := by
    have h1 := hlog M hM3 E
    have h2 : 1 ≤ Real.log M := by
      rw [Real.le_log_iff_exp_le hM0]
      linarith [Real.exp_one_lt_three]
    linarith
  obtain ⟨L, hLne, ℓ, K, hLlow, -, hK, hℓ, hfail⟩ := hMR M hM1 E hE
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = b * scale M E := ⟨_, rfl⟩
  have hP : 0 ≤ P := by rw [hPdef]; positivity
  have h64 : 64 * b * scale M E = 64 * P := by rw [hPdef]; ring
  rw [h64] at hLlow
  -- `M e^P ≤ L ≤ V`
  have hML : M * Real.exp P ≤ (L : ℝ) := by
    refine le_trans ?_ hLlow
    have h1 : M ≤ M ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : Real.exp P ≤ Real.exp (64 * P) := Real.exp_le_exp.2 (by linarith)
    gcongr
  have hMP : M ≤ M * Real.exp P := le_mul_of_one_le_right hM0.le (Real.one_le_exp hP)
  have hL1 : 1 ≤ (L : ℝ) := by linarith
  have hLV : (L : ℝ) ≤ (L : ℝ) ^ 2 := le_self_pow₀ hL1 two_ne_zero
  have hV1 : 1 ≤ (L : ℝ) ^ 2 := hL1.trans hLV
  refine (hsmall (L := L) (cLow := b / (2 * A₀)) hM0 (by linarith) hK1 (fun v hv => ?_) ℓ K hK hℓ
    hfail hsimple).trans ?_
  · -- the thresholds on the window are at most `e^P`
    have hdist : |v - E| ≤ 2 * (a + 1) / scale M E := by
      have h1 : |v - E| ≤ a / scale M E := by
        rw [abs_le]
        constructor <;> linarith [hv.1, hv.2]
      refine h1.trans ?_
      gcongr
      linarith
    have hKv := (hcomp M hM2 E v hdist).2
    refine smallPlane_ball_le hM5 hP (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) hLlow
    calc b / (2 * A₀) * scale M v ≤ b / (2 * A₀) * (A₀ * scale M E) := by gcongr
      _ = P / 2 := by rw [hPdef]; field_simp
      _ ≤ P := by linarith
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((L : ℝ) ^ 2) ^ (-28 : ℝ) ≤ (M * Real.exp P)⁻¹ := by
      calc ((L : ℝ) ^ 2) ^ (-28 : ℝ) ≤ ((L : ℝ) ^ 2) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
        _ = ((L : ℝ) ^ 2)⁻¹ := Real.rpow_neg_one _
        _ ≤ (M * Real.exp P)⁻¹ := by
            gcongr
            linarith
    have h2 : (M * Real.exp P)⁻¹ = Real.exp (-b * scale M E) * (1 / M) := by
      rw [show -b * scale M E = -P by rw [hPdef]; ring, Real.exp_neg, mul_inv, one_div, mul_comm]
    have h3 : 1 / M ≤ height M E ^ 2 / M := by
      gcongr
      exact one_le_pow₀ (one_le_height M E)
    calc 3 * ((L : ℝ) ^ 2) ^ (-28 : ℝ) ≤ 3 * (Real.exp (-b * scale M E) * (1 / M)) := by
          rw [← h2]
          gcongr
      _ ≤ 3 * (Real.exp (-b * scale M E) * (height M E ^ 2 / M)) := by gcongr
      _ = _ := by ring

end Anderson2D
