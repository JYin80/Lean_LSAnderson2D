module

public import Anderson2D.Profiles.KernelShift
public import Anderson2D.Profiles.StageAssembly
public import Anderson2D.Profiles.SpatialLower
public import Anderson2D.Profiles.ClipWeak
public import Anderson2D.Profiles.ApertureActive
public import Anderson2D.Profiles.ThresholdBound
public import Anderson2D.Profiles.PadBound
public import Anderson2D.Profiles.ReverseBound

/-!
# Moving weights

The moving weights `ω_b` of §45.2.2 form a probability, the derivative identity and the
lower bound of (45.15) [eq:FL6].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The weights -/

private theorem mw_cdf_nonneg {β : ℝ} (hβ : 0 < β) (v : ℝ) : 0 ≤ moveCdf β v := by
  unfold moveCdf
  split_ifs with h
  · positivity
  · have h' := not_le.mp h
    have : Real.exp (-(β * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith

private theorem mw_cdf_le_one {β : ℝ} (hβ : 0 < β) (v : ℝ) : moveCdf β v ≤ 1 := by
  unfold moveCdf
  split_ifs with h
  · have : Real.exp (β * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  · have : 0 < Real.exp (-(β * v)) := Real.exp_pos _
    linarith

/-- `Ψ` of §45.2.2 is nondecreasing for `β > 0`. -/
private theorem mw_cdf_mono {β : ℝ} (hβ : 0 < β) : Monotone (moveCdf β) := by
  intro v w hvw
  unfold moveCdf
  by_cases hv : v ≤ 0 <;> by_cases hw : w ≤ 0
  · simp only [hv, hw, ↓reduceIte]
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvw hβ.le)
    linarith
  · simp only [hv, hw, ↓reduceIte]
    have hw' := not_le.mp hw
    have h1 : Real.exp (β * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : Real.exp (-(β * w)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  · exact absurd (hvw.trans hw) hv
  · simp only [hv, hw, ↓reduceIte]
    have := Real.exp_le_exp.mpr (neg_le_neg_iff.mpr (mul_le_mul_of_nonneg_left hvw hβ.le))
    linarith

private theorem mw_cdfAt_nonneg {β : ℝ} (hβ : 0 < β) (m : ℕ) (b : ℝ) (j : ℕ) :
    0 ≤ moveCdfAt β m b j := by
  unfold moveCdfAt
  split_ifs
  · exact le_rfl
  · exact mw_cdf_nonneg hβ _
  · exact zero_le_one

private theorem mw_cdfAt_le_one {β : ℝ} (hβ : 0 < β) (m : ℕ) (b : ℝ) (j : ℕ) :
    moveCdfAt β m b j ≤ 1 := by
  unfold moveCdfAt
  split_ifs
  · exact zero_le_one
  · exact mw_cdf_le_one hβ _
  · exact le_rfl

/-- The collapsed distribution function of `ω_b` is nondecreasing in the index (§45.2.2). -/
private theorem mw_cdfAt_mono {β : ℝ} (hβ : 0 < β) (m : ℕ) (b : ℝ) (j : ℕ) :
    moveCdfAt β m b j ≤ moveCdfAt β m b (j + 1) := by
  by_cases hj : j = 0
  · subst hj
    have : moveCdfAt β m b 0 = 0 := by simp [moveCdfAt]
    rw [this]
    exact mw_cdfAt_nonneg hβ m b _
  · by_cases hjm : j + 1 ≤ m
    · have h1 : moveCdfAt β m b j = moveCdf β ((j : ℝ) - b) := by
        simp [moveCdfAt, hj, (by omega : j ≤ m)]
      have h2 : moveCdfAt β m b (j + 1) = moveCdf β (((j + 1 : ℕ) : ℝ) - b) := by
        simp [moveCdfAt, hjm]
      rw [h1, h2]
      refine mw_cdf_mono hβ ?_
      push_cast
      linarith
    · have h2 : moveCdfAt β m b (j + 1) = 1 := by simp [moveCdfAt, hjm]
      rw [h2]
      exact mw_cdfAt_le_one hβ m b j

/-- `ω_b` is a probability on `{0, …, m}` (§45.2.2). -/
theorem moveW_prob {β : ℝ} (hβ : 0 < β) (m : ℕ) (b : ℝ) :
    (∀ k, 0 ≤ moveW β m b k) ∧ ∑ k ∈ Finset.range (m + 1), moveW β m b k = 1 := by
  refine ⟨fun k => sub_nonneg.mpr (mw_cdfAt_mono hβ m b k), ?_⟩
  unfold moveW
  rw [Finset.sum_range_sub (fun j => moveCdfAt β m b j) (m + 1)]
  have h1 : moveCdfAt β m b (m + 1) = 1 := by simp [moveCdfAt]
  have h0 : moveCdfAt β m b 0 = 0 := by simp [moveCdfAt]
  rw [h1, h0]
  norm_num

/-! ### The derivative -/

private theorem mw_hasDerivAt_expl (β u : ℝ) :
    HasDerivAt (fun u => Real.exp (β * u) / 2) (β / 2 * Real.exp (β * u)) u := by
  have := (((hasDerivAt_id' u).const_mul β).exp).div_const 2
  convert this using 1
  ring

private theorem mw_hasDerivAt_expr (β u : ℝ) :
    HasDerivAt (fun u => 1 - Real.exp (-(β * u)) / 2) (β / 2 * Real.exp (-(β * u))) u := by
  have h1 := ((hasDerivAt_id' u).const_mul (-β)).exp
  have h2 := (h1.div_const 2).const_sub 1
  have e : (fun u => 1 - Real.exp (-(β * u)) / 2) = fun x => 1 - Real.exp (-β * x) / 2 := by
    funext x
    rw [neg_mul]
  rw [e]
  convert h2 using 1
  rw [neg_mul]
  ring

/-- `Ψ' = ψ` at every real point, for every real `β` (§45.2.2). -/
private theorem mw_hasDerivAt_cdf (β v : ℝ) : HasDerivAt (moveCdf β) (movePsi β v) v := by
  rcases lt_trichotomy v 0 with hv | hv | hv
  · have hev : (fun u => Real.exp (β * u) / 2) =ᶠ[𝓝 v] moveCdf β := by
      filter_upwards [Iio_mem_nhds hv] with u hu
      simp [moveCdf, le_of_lt (Set.mem_Iio.mp hu)]
    have h := (mw_hasDerivAt_expl β v).congr_of_eventuallyEq hev.symm
    convert h using 1
    simp [movePsi, abs_of_neg hv]
  · subst hv
    have h1 : HasDerivWithinAt (moveCdf β) (β / 2) (Set.Iic 0) 0 := by
      have := (mw_hasDerivAt_expl β 0).hasDerivWithinAt (s := Set.Iic 0)
      simp only [mul_zero, Real.exp_zero, mul_one] at this
      refine this.congr (fun u hu => ?_) (by simp [moveCdf])
      simp [moveCdf, Set.mem_Iic.mp hu]
    have h2 : HasDerivWithinAt (moveCdf β) (β / 2) (Set.Ici 0) 0 := by
      have := (mw_hasDerivAt_expr β 0).hasDerivWithinAt (s := Set.Ici 0)
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
      refine this.congr (fun u hu => ?_) (by simp [moveCdf]; norm_num)
      rcases (Set.mem_Ici.mp hu).eq_or_lt with h | h
      · subst h
        simp [moveCdf]
        norm_num
      · simp [moveCdf, not_le.mpr h]
    have h3 := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
    simpa [movePsi] using h3
  · have hev : (fun u => 1 - Real.exp (-(β * u)) / 2) =ᶠ[𝓝 v] moveCdf β := by
      filter_upwards [Ioi_mem_nhds hv] with u hu
      simp [moveCdf, not_le.mpr (Set.mem_Ioi.mp hu)]
    have h := (mw_hasDerivAt_expr β v).congr_of_eventuallyEq hev.symm
    convert h using 1
    simp [movePsi, abs_of_pos hv]

/-- The `b`-derivative of `Ψ(j − b)` with the tails collapsed to the endpoints. -/
private theorem mw_cdfAt_deriv (β : ℝ) (m : ℕ) (b : ℝ) (j : ℕ) :
    HasDerivAt (fun b' => moveCdfAt β m b' j)
      (if j = 0 ∨ m < j then 0 else -movePsi β ((j : ℝ) - b)) b := by
  by_cases h : j = 0 ∨ m < j
  · simp only [h, ↓reduceIte]
    have e : (fun b' : ℝ => moveCdfAt β m b' j) = fun _ => moveCdfAt β m b j := by
      funext b'
      rcases h with h | h
      · simp [moveCdfAt, h]
      · have hj : j ≠ 0 := by omega
        simp [moveCdfAt, hj, not_le.mpr h]
    rw [e]
    exact hasDerivAt_const b _
  · simp only [h, ↓reduceIte]
    push Not at h
    have hj : j ≠ 0 := h.1
    have hjm : j ≤ m := h.2
    have h1 := (mw_hasDerivAt_cdf β ((j : ℝ) - b)).comp b ((hasDerivAt_id' b).const_sub (j : ℝ))
    have e : (fun b' : ℝ => moveCdfAt β m b' j) = (moveCdf β ∘ fun b' => (j : ℝ) - b') := by
      funext b'
      simp [moveCdfAt, hj, hjm]
    rw [e]
    convert h1 using 1
    ring

/-- The `b`-derivative of `Σ_k ω_b(k) Q_k^y` at a fixed state (§45.2.2). -/
theorem move_deriv (N : ℕ) [NeZero N] (β : ℝ) (g : ℝ × ℝ → ℝ) (W : Site N → Site N → ℝ)
    (m : ℕ) (y : ℝ × ℝ) (b : ℝ) :
    HasDerivAt (fun b' => ∑ k ∈ Finset.range (m + 1), moveW β m b' k * moveQ N g W m k y)
      (moveDer N β g W m b y) b := by
  set d : ℕ → ℝ := fun j => if j = 0 ∨ m < j then 0 else -movePsi β ((j : ℝ) - b) with hd
  have hk : ∀ k ∈ Finset.range (m + 1), HasDerivAt
      (fun b' => moveW β m b' k * moveQ N g W m k y) ((d (k + 1) - d k) * moveQ N g W m k y) b :=
    fun k _ => (((mw_cdfAt_deriv β m b (k + 1)).sub (mw_cdfAt_deriv β m b k)).mul_const _)
  have hs := HasDerivAt.sum hk
  have hfun : (fun b' => ∑ k ∈ Finset.range (m + 1), moveW β m b' k * moveQ N g W m k y) =
      ∑ k ∈ Finset.range (m + 1), fun b' => moveW β m b' k * moveQ N g W m k y := by
    funext b'
    simp
  rw [hfun]
  convert hs using 1
  -- Abel summation
  have h0 : d 0 = 0 := by simp [hd]
  have hm : d (m + 1) = 0 := by simp [hd]
  calc moveDer N β g W m b y
      = ∑ k ∈ Finset.range m, movePsi β (((k + 1 : ℕ) : ℝ) - b) *
          (moveQ N g W m (k + 1) y - moveQ N g W m k y) := by
        unfold moveDer
        have : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        rw [this, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr (by simp) fun k _ => ?_
        simp [add_comm]
    _ = ∑ k ∈ Finset.range (m + 1), (d (k + 1) - d k) * moveQ N g W m k y := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_range_succ (fun k => d (k + 1) * moveQ N g W m k y), hm, zero_mul,
          add_zero, Finset.sum_range_succ' (fun k => d k * moveQ N g W m k y), h0, zero_mul,
          add_zero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk' => ?_
        have hk1 : ¬ (k + 1 = 0 ∨ m < k + 1) := by
          have := Finset.mem_range.mp hk'
          omega
        simp only [hd, hk1, ↓reduceIte]
        ring

/-! ### Analysis on the box -/

private theorem mw_measurableSet_box (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem mw_integrableOn (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem mw_box_ae (N : ℕ) :
    torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
  rw [torusBox, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

/-- A parametric integral over `[0, N)²` of a jointly continuous integrand is continuous. -/
private theorem mw_continuous_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (N : ℕ) {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set (mw_box_ae N)
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_Icc)

/-- Fubini on `[0, N)² × [0, N)²` for a jointly continuous integrand. -/
private theorem mw_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : IsCompact ((Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) ×ˢ
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  exact (hF.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))

private theorem mw_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem mw_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have hc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 :=
    ((((mw_continuous_chordVec N).comp continuous_fst).sub
      ((mw_continuous_chordVec N).comp continuous_snd)).norm).pow 2
  have hden : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 :=
    continuous_const.mul ((continuous_const.add (hc.div_const _)).pow 2)
  have hne : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 ≠ 0 := fun p => by
    positivity
  exact continuous_const.mul (continuous_const.div hden hne)

/-- A jointly continuous kernel composed with two continuous maps. -/
private theorem mw_cont2 {H : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hH : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => H p.1 p.2) {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => H (f x) (g x) := by
  have h := hH.comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

/-- The composition of two jointly continuous kernels is jointly continuous. -/
private theorem mw_comp_cont (N : ℕ) {A B : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hA : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => A p.1 p.2)
    (hB : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => B p.1 p.2) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => ∫ w in torusBox N, A p.1 w * B w p.2 := by
  refine mw_continuous_param N
    (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) w => A p.1 w * B w p.2) ?_
  exact (mw_cont2 hA (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) (f := fun q => q.1.1)
    (g := fun q => q.2) (by fun_prop) (by fun_prop)).mul
    (mw_cont2 hB (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) (f := fun q => q.2)
    (g := fun q => q.1.2) (by fun_prop) (by fun_prop))

private theorem mw_kerP_cont (N : ℕ) : ∀ n,
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2
  | 0 => mw_lam_cont N one_pos
  | n + 1 => mw_comp_cont N (mw_lam_cont N (by positivity)) (mw_kerP_cont N n)

private theorem mw_kerK_cont (N m : ℕ) : ∀ d,
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerK N m d p.1 p.2
  | 0 => continuous_const
  | 1 => mw_lam_cont N (by positivity)
  | d + 2 => mw_comp_cont N (mw_lam_cont N (by positivity)) (mw_kerK_cont N m (d + 1))

/-! ### The pair tests -/

private theorem mw_lam_right (N : ℕ) {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) :
    Continuous fun y => sphereLam N s y z :=
  mw_cont2 (mw_lam_cont N hs) (X := ℝ × ℝ) (f := fun y => y) (g := fun _ => z)
    continuous_id continuous_const

private theorem mw_kSph_cont (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (a c : Site N) :
    Continuous fun y => kSph N s y a c := by
  unfold kSph
  exact continuous_const.mul (Real.continuous_sqrt.comp
    ((mw_lam_right N hs _).mul (mw_lam_right N hs _)))

private theorem mw_op_cont (N : ℕ) {H : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hH : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => H p.1 p.2) {U : ℝ × ℝ → ℝ}
    (hU : Continuous U) : Continuous fun x => ∫ z in torusBox N, H x z * U z := by
  refine mw_continuous_param N (f := fun x z => H x z * U z) ?_
  exact (mw_cont2 hH (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.1)
    (g := fun q => q.2) (by fun_prop) (by fun_prop)).mul (hU.comp continuous_snd)

private theorem mw_convPrev_cont (N : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) :
    ∀ n, Continuous (convPrev N n u)
  | 0 => hu
  | n + 1 => mw_op_cont N (mw_kerP_cont N n) hu

/-- `K_{m,k}` applied to `U`, with `K_{m,m} = δ₀`: the inner function of `moveSmooth`. -/
def moving_inner (N : ℕ) (m k : ℕ) (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  if k < m then ∫ z in torusBox N, kerK N k (m - k) x z * U z else U x

private theorem mw_moveSmooth_eq (N : ℕ) (g : ℝ × ℝ → ℝ) (m k : ℕ) (U : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    moveSmooth N g m k U y = ∫ x in torusBox N, g (y - x) * moving_inner N m k U x := rfl

private theorem mw_inner_cont (N m k : ℕ) {U : ℝ × ℝ → ℝ} (hU : Continuous U) :
    Continuous (moving_inner N m k U) := by
  unfold moving_inner
  by_cases hk : k < m
  · simp only [hk, ↓reduceIte]
    exact mw_op_cont N (mw_kerK_cont N k (m - k)) hU
  · simp only [hk, ↓reduceIte]
    exact hU

/-- The pair test `q_k(x) = (P_{k−1} ∗ k_{2^k}(·; a, c))(x)`. -/
def moving_pair (N : ℕ) [NeZero N] (k : ℕ) (a c : Site N) : ℝ × ℝ → ℝ :=
  convPrev N k (fun y => kSph N (2 ^ k) y a c)

private theorem mw_q_cont (N : ℕ) [NeZero N] (k : ℕ) (a c : Site N) :
    Continuous (moving_pair N k a c) :=
  mw_convPrev_cont N (mw_kSph_cont N (by positivity) a c) k

/-! ### Kernel associativity -/

/-- `K_{k+d+2,k}(x, z) = ∫ K_{k+d+2,k+1}(x, y) λ_{2^{k+1}}(y, z) dy`: the kernel from level `k`
factors through the first sphere kernel and the kernel from level `k + 1` (§45.2.2). -/
private theorem mw_kerK_assoc (N : ℕ) [NeZero N] (k : ℕ) : ∀ d (x z : ℝ × ℝ),
    kerK N k (d + 2) x z =
      ∫ y in torusBox N, kerK N (k + 1) (d + 1) x y * sphereLam N (2 ^ (k + 1)) y z
  | 0, x, z => rfl
  | d + 1, x, z => by
    have hs : (0 : ℝ) < 2 ^ (k + (d + 1) + 2) := by positivity
    have hs' : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have h1 : kerK N k (d + 1 + 2) x z =
        ∫ y in torusBox N, sphereLam N (2 ^ (k + (d + 1) + 2)) x y * kerK N k (d + 2) y z := rfl
    rw [h1]
    simp_rw [mw_kerK_assoc N k d]
    have hF : Continuous (Function.uncurry fun (y : ℝ × ℝ) (w : ℝ × ℝ) =>
        sphereLam N (2 ^ (k + (d + 1) + 2)) x y *
          (kerK N (k + 1) (d + 1) y w * sphereLam N (2 ^ (k + 1)) w z)) := by
      refine (mw_cont2 (mw_lam_cont N hs) (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun _ => x)
        (g := fun q => q.1) (by fun_prop) (by fun_prop)).mul
        ((mw_cont2 (mw_kerK_cont N (k + 1) (d + 1)) (X := (ℝ × ℝ) × (ℝ × ℝ))
          (f := fun q => q.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)).mul
        (mw_cont2 (mw_lam_cont N hs') (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.2)
          (g := fun _ => z) (by fun_prop) (by fun_prop)))
    simp_rw [← integral_const_mul]
    rw [mw_swap N hF]
    refine setIntegral_congr_fun (mw_measurableSet_box N) fun w _ => ?_
    have h2 : kerK N (k + 1) (d + 2) x w =
        ∫ y in torusBox N,
          sphereLam N (2 ^ (k + (d + 1) + 2)) x y * kerK N (k + 1) (d + 1) y w := by
      change ∫ y in torusBox N, sphereLam N (2 ^ (k + 1 + d + 2)) x y *
        kerK N (k + 1) (d + 1) y w = _
      rw [show k + 1 + d + 2 = k + (d + 1) + 2 by omega]
    rw [show d + 1 + 1 = d + 2 from rfl, h2, ← integral_mul_const]
    refine setIntegral_congr_fun (mw_measurableSet_box N) fun y _ => ?_
    ring

/-- (42.10) [eq:LL4]: `λ_{2^{k+1}} ∗ q_k ≤ q_{k+1}` pointwise. -/
private theorem mw_po (N : ℕ) [NeZero N] (k : ℕ) (a c : Site N) (x : ℝ × ℝ) :
    ∫ z in torusBox N, kerK N k 1 x z * moving_pair N k a c z ≤ moving_pair N (k + 1) a c x := by
  have h := (pairwise_order a c).2 k (k + 1) (Nat.lt_succ_self k) x
  rwa [show k + 1 - k = 1 by omega] at h

private theorem mw_kerK_nonneg (N : ℕ) [NeZero N] (k d : ℕ) (hd : 0 < d) (x z : ℝ × ℝ) :
    0 ≤ kerK N k d x z := ((kerK_mass N).1 k d hd x z).1

/-- `K_{m,k} ∗ q_k ≤ K_{m,k+1} ∗ q_{k+1}` pointwise, by (42.10) [eq:LL4] and the factorization of
`K_{m,k}`. -/
private theorem mw_inner_mono (N : ℕ) [NeZero N] (m k : ℕ) (hk : k < m) (a c : Site N) (x : ℝ × ℝ) :
    moving_inner N m k (moving_pair N k a c) x ≤
      moving_inner N m (k + 1) (moving_pair N (k + 1) a c) x := by
  by_cases hk1 : k + 1 < m
  · unfold moving_inner
    simp only [hk, hk1, ↓reduceIte]
    obtain ⟨d, hd⟩ : ∃ d, m - k = d + 2 := ⟨m - k - 2, by omega⟩
    have hd' : m - (k + 1) = d + 1 := by omega
    rw [hd, hd']
    simp_rw [mw_kerK_assoc N k d x]
    have hs' : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hF : Continuous (Function.uncurry fun (z : ℝ × ℝ) (y : ℝ × ℝ) =>
        kerK N (k + 1) (d + 1) x y * sphereLam N (2 ^ (k + 1)) y z * moving_pair N k a c z) := by
      refine ((mw_cont2 (mw_kerK_cont N (k + 1) (d + 1)) (X := (ℝ × ℝ) × (ℝ × ℝ))
        (f := fun _ => x) (g := fun q => q.2) (by fun_prop) (by fun_prop)).mul
        (mw_cont2 (mw_lam_cont N hs') (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.2)
          (g := fun q => q.1) (by fun_prop) (by fun_prop))).mul
        ((mw_q_cont N k a c).comp continuous_fst)
    have e1 : ∫ z in torusBox N, (∫ y in torusBox N, kerK N (k + 1) (d + 1) x y *
          sphereLam N (2 ^ (k + 1)) y z) * moving_pair N k a c z =
        ∫ z in torusBox N, ∫ y in torusBox N, kerK N (k + 1) (d + 1) x y *
          sphereLam N (2 ^ (k + 1)) y z * moving_pair N k a c z := by
      refine setIntegral_congr_fun (mw_measurableSet_box N) fun z _ => ?_
      rw [← integral_mul_const]
    have e2 : ∀ y, ∫ z in torusBox N, kerK N (k + 1) (d + 1) x y *
          sphereLam N (2 ^ (k + 1)) y z * moving_pair N k a c z =
        kerK N (k + 1) (d + 1) x y * ∫ z in torusBox N, kerK N k 1 y z * moving_pair N k a c z := by
      intro y
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      rfl
    have hc1 : Continuous fun y => kerK N (k + 1) (d + 1) x y *
        ∫ z in torusBox N, kerK N k 1 y z * moving_pair N k a c z :=
      (mw_cont2 (mw_kerK_cont N (k + 1) (d + 1)) (X := ℝ × ℝ) (f := fun _ => x)
        (g := fun y => y) continuous_const continuous_id).mul
        (mw_op_cont N (mw_kerK_cont N k 1) (mw_q_cont N k a c))
    have hc2 : Continuous fun y => kerK N (k + 1) (d + 1) x y * moving_pair N (k + 1) a c y :=
      (mw_cont2 (mw_kerK_cont N (k + 1) (d + 1)) (X := ℝ × ℝ) (f := fun _ => x)
        (g := fun y => y) continuous_const continuous_id).mul (mw_q_cont N (k + 1) a c)
    rw [e1, mw_swap N hF]
    simp_rw [e2]
    exact integral_mono (mw_integrableOn N hc1) (mw_integrableOn N hc2) fun y =>
      mul_le_mul_of_nonneg_left (mw_po N k a c y) (mw_kerK_nonneg N (k + 1) (d + 1) (by omega) x y)
  · have hkm : m = k + 1 := by omega
    unfold moving_inner
    simp only [hk, hk1, ↓reduceIte]
    rw [show m - k = 1 by omega]
    exact mw_po N k a c x

/-! ### Monotonicity of the smoothed pair tests -/

private theorem mw_integrable_mul (N : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    {T : ℝ × ℝ → ℝ} (hT : Continuous T) (y : ℝ × ℝ) :
    Integrable (fun x => g (y - x) * T x) (volume.restrict (torusBox N)) := by
  refine Integrable.bdd_mul (c := C₀ / L ^ 2) (mw_integrableOn N hT) ?_ ?_
  · exact (hg.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hg.nonneg _)]
      exact hg.le _

/-- `Q_k^y ≤ Q_{k+1}^y` for the pair test, for a nonnegative density `g`. -/
private theorem mw_pair_mono (N : ℕ) [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g)
    (m k : ℕ) (hk : k < m) (a c : Site N) (y : ℝ × ℝ) :
    moveSmooth N g m k (moving_pair N k a c) y ≤
      moveSmooth N g m (k + 1) (moving_pair N (k + 1) a c) y := by
  rw [mw_moveSmooth_eq, mw_moveSmooth_eq]
  exact integral_mono (mw_integrable_mul N hg (mw_inner_cont N m k (mw_q_cont N k a c)) y)
    (mw_integrable_mul N hg (mw_inner_cont N m (k + 1) (mw_q_cont N (k + 1) a c)) y)
    fun x => mul_le_mul_of_nonneg_left (mw_inner_mono N m k hk a c x) (hg.nonneg _)

/-! ### Linearity in the weights -/

private theorem mw_convPrev_sum (N : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → ℝ × ℝ → ℝ)
    (hu : ∀ i, Continuous (u i)) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n (fun y => ∑ i ∈ s, c i * u i y) x = ∑ i ∈ s, c i * convPrev N n (u i) x := by
  cases n with
  | zero => rfl
  | succ n =>
    change ∫ y in torusBox N, kerP N n x y * ∑ i ∈ s, c i * u i y =
      ∑ i ∈ s, c i * ∫ y in torusBox N, kerP N n x y * u i y
    have hk : Continuous fun y => kerP N n x y :=
      mw_cont2 (mw_kerP_cont N n) (X := ℝ × ℝ) (f := fun _ => x) (g := fun y => y)
        continuous_const continuous_id
    have hi : ∀ i ∈ s, Integrable (fun y => kerP N n x y * (c i * u i y))
        (volume.restrict (torusBox N)) := fun i _ =>
      mw_integrableOn N (hk.mul (continuous_const.mul (hu i)))
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (mw_measurableSet_box N) fun y _ => ?_
    ring

private theorem mw_inner_sum (N m k : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → ℝ × ℝ → ℝ)
    (hu : ∀ i, Continuous (u i)) (x : ℝ × ℝ) :
    moving_inner N m k (fun z => ∑ i ∈ s, c i * u i z) x =
      ∑ i ∈ s, c i * moving_inner N m k (u i) x := by
  unfold moving_inner
  by_cases hk : k < m
  · simp only [hk, ↓reduceIte]
    have hK : Continuous fun z => kerK N k (m - k) x z :=
      mw_cont2 (mw_kerK_cont N k (m - k)) (X := ℝ × ℝ) (f := fun _ => x) (g := fun y => y)
        continuous_const continuous_id
    have hi : ∀ i ∈ s, Integrable (fun z => kerK N k (m - k) x z * (c i * u i z))
        (volume.restrict (torusBox N)) := fun i _ =>
      mw_integrableOn N (hK.mul (continuous_const.mul (hu i)))
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (mw_measurableSet_box N) fun y _ => ?_
    ring
  · simp [hk]

private theorem mw_moveSmooth_sum (N : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (m k : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → ℝ × ℝ → ℝ)
    (hu : ∀ i, Continuous (u i)) (y : ℝ × ℝ) :
    moveSmooth N g m k (fun z => ∑ i ∈ s, c i * u i z) y =
      ∑ i ∈ s, c i * moveSmooth N g m k (u i) y := by
  simp_rw [mw_moveSmooth_eq, mw_inner_sum N m k s c u hu, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (mw_measurableSet_box N) fun x _ => ?_
    ring
  · have := (mw_integrable_mul N hg (mw_inner_cont N m k (hu i)) y).const_mul (c i)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    ring

/-- The chordal identity `‖f_{R,x}(i) − f_{R,x}(j)‖² = k_R(x; i, j)` of (42.2) [eq:Y2]. -/
private theorem mw_chordal (N : ℕ) [NeZero N] {R : ℝ} (hR1 : 1 ≤ R) (hRN : R ≤ N) (x : ℝ × ℝ)
    (i j : Site N) : ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 = kSph N R x i j := by
  obtain ⟨C, _, hid⟩ := sphere_identities
  exact (hid N R hR1 hRN x i j).1

private theorem mw_F_eq (N : ℕ) [NeZero N] (W : Site N → Site N → ℝ) {k : ℕ} (hk : (2 : ℝ) ^ k ≤ N)
    (y : ℝ × ℝ) : ∑ i, rowEn W (sphereTest N (2 ^ k) y) i =
      ∑ p : Site N × Site N, W p.1 p.2 * kSph N (2 ^ k) y p.1 p.2 := by
  rw [Fintype.sum_prod_type fun p : Site N × Site N => W p.1 p.2 * kSph N (2 ^ k) y p.1 p.2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mw_chordal N (one_le_pow₀ (by norm_num)) hk]

/-- The test `Q_k` is the weighted sum of the pair tests (§42.1.2). -/
private theorem mw_testQ_eq (N : ℕ) [NeZero N] (W : Site N → Site N → ℝ) {k : ℕ}
    (hk : (2 : ℝ) ^ k ≤ N)
    (x : ℝ × ℝ) : testQ W k x = ∑ p : Site N × Site N, W p.1 p.2 * moving_pair N k p.1 p.2 x := by
  unfold testQ
  simp_rw [mw_F_eq N W hk]
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  exact mw_convPrev_sum N Finset.univ (fun p : Site N × Site N => W p.1 p.2)
    (fun (p : Site N × Site N) y => kSph N (2 ^ k) y p.1 p.2)
    (fun p => mw_kSph_cont N hpos p.1 p.2) k x

/-- `Q_k^y` is the `W`-weighted sum over pairs of the smoothed pair tests. -/
private theorem mw_moveQ_eq (N : ℕ) [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g)
    (W : Site N → Site N → ℝ) (m : ℕ) {k : ℕ} (hk : (2 : ℝ) ^ k ≤ N) (y : ℝ × ℝ) :
    moveQ N g W m k y = ∑ p : Site N × Site N, W p.1 p.2 *
      moveSmooth N g m k (moving_pair N k p.1 p.2) y := by
  have e : testQ W k = fun x => ∑ p : Site N × Site N, W p.1 p.2 * moving_pair N k p.1 p.2 x :=
    funext (mw_testQ_eq N W hk)
  have h := mw_moveSmooth_sum N hg m k (Finset.univ : Finset (Site N × Site N))
    (fun p => W p.1 p.2) (fun p => moving_pair N k p.1 p.2) (fun p => mw_q_cont N k p.1 p.2) y
  unfold moveQ
  rw [e]
  exact h

/-! ### `Q_k^y` increases in `k` -/

private theorem mw_two_pow_le (N m : ℕ) (hm : (2 : ℝ) ^ m ≤ N) {k : ℕ} (hk : k ≤ m) :
    (2 : ℝ) ^ k ≤ N := (pow_le_pow_right₀ (by norm_num) hk).trans hm

/-- `Q_k^y ≤ Q_{k+1}^y` for nonnegative weights (§45.2.2). -/
private theorem mw_moveQ_mono (N : ℕ) [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g)
    {W : Site N → Site N → ℝ} (hW : ∀ i j, 0 ≤ W i j) (m : ℕ) (hm : (2 : ℝ) ^ m ≤ N) (k : ℕ)
    (hk : k < m) (y : ℝ × ℝ) : moveQ N g W m k y ≤ moveQ N g W m (k + 1) y := by
  rw [mw_moveQ_eq N hg W m (mw_two_pow_le N m hm hk.le), mw_moveQ_eq N hg W m
    (mw_two_pow_le N m hm hk)]
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (mw_pair_mono N hg m k hk p.1 p.2 y) (hW _ _)

private theorem mw_moveQ_le (N : ℕ) [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g)
    {W : Site N → Site N → ℝ} (hW : ∀ i j, 0 ≤ W i j) (m : ℕ) (hm : (2 : ℝ) ^ m ≤ N) (y : ℝ × ℝ)
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ m) : moveQ N g W m k y ≤ moveQ N g W m l y := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    exact (ih (by omega)).trans (mw_moveQ_mono N hg hW m hm l (by omega) y)

private theorem mw_movePsi_nonneg {β : ℝ} (hβ : 0 < β) (v : ℝ) : 0 ≤ movePsi β v := by
  unfold movePsi
  positivity

/-- `𝒟_b ≥ 0` and the `b`-derivative is `≥ 0`, by (42.10) [eq:LL4] (§45.2.2). -/
theorem move_nonneg (N : ℕ) [NeZero N] {β C₀ L : ℝ} (hβ : 0 < β) (g : ℝ × ℝ → ℝ)
    (hg : TorusDensity N C₀ L g) (m : ℕ) (hm : (2 : ℝ) ^ m ≤ N)
    (S : Matrix (Site N) (Site N) ℂ) (hS : S ∈ unitaryGroup (Site N) ℂ) (hSs : Sᵀ = S)
    (b : ℝ) (y : ℝ × ℝ) :
    0 ≤ moveDer N β g (scatW S) m b y ∧ 0 ≤ moveD N β g (scatW S) m b y := by
  have _hS := hS
  have _hSs := hSs
  have hW : ∀ i j, 0 ≤ scatW S i j := fun i j => by unfold scatW; positivity
  refine ⟨Finset.sum_nonneg fun k hk => ?_, Finset.sum_nonneg fun k hk => ?_⟩
  · have hk' := Finset.mem_Icc.mp hk
    refine mul_nonneg (mw_movePsi_nonneg hβ _) (sub_nonneg.mpr ?_)
    have := mw_moveQ_mono N hg hW m hm (k - 1) (by omega) y
    rwa [Nat.sub_add_cancel hk'.1] at this
  · have hk' := Finset.mem_range.mp hk
    exact mul_nonneg ((moveW_prob hβ m b).1 k)
      (sub_nonneg.mpr (mw_moveQ_le N hg hW m hm y (by omega) le_rfl))

/-! ### The kernels `G_k` -/

/-- Fubini for a convolution with a continuous kernel. -/
private theorem mw_fubini (N : ℕ) {a : ℝ × ℝ → ℝ} (ha : Continuous a) {H : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hH : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => H p.1 p.2) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) :
    ∫ z in torusBox N, a z * ∫ w in torusBox N, H z w * u w =
      ∫ w in torusBox N, (∫ z in torusBox N, a z * H z w) * u w := by
  have hF : Continuous (Function.uncurry fun (z : ℝ × ℝ) (w : ℝ × ℝ) => a z * (H z w * u w)) := by
    refine (ha.comp continuous_fst).mul ?_
    exact (mw_cont2 hH (X := (ℝ × ℝ) × (ℝ × ℝ)) (f := fun q => q.1) (g := fun q => q.2)
      (by fun_prop) (by fun_prop)).mul (hu.comp continuous_snd)
  calc ∫ z in torusBox N, a z * ∫ w in torusBox N, H z w * u w
      = ∫ z in torusBox N, ∫ w in torusBox N, a z * (H z w * u w) := by
        refine setIntegral_congr_fun (mw_measurableSet_box N) fun z _ => ?_
        rw [integral_const_mul]
    _ = ∫ w in torusBox N, ∫ z in torusBox N, a z * (H z w * u w) := mw_swap N hF
    _ = _ := by
        refine setIntegral_congr_fun (mw_measurableSet_box N) fun w _ => ?_
        rw [← integral_mul_const]
        refine setIntegral_congr_fun (mw_measurableSet_box N) fun z _ => ?_
        ring

private theorem mw_moveGk_top (N : ℕ) (g : ℝ × ℝ → ℝ) (m : ℕ) (y x : ℝ × ℝ) :
    moveGk N g m m y x = gKer N m g y x := by
  simp [moveGk]

private theorem mw_moveGk_zero (N : ℕ) (g : ℝ × ℝ → ℝ) {m : ℕ} (hm : 0 < m) (y x : ℝ × ℝ) :
    moveGk N g m 0 y x = ∫ z in torusBox N, g (y - z) * kerK N 0 m z x := by
  simp [moveGk, hm]

private theorem mw_moveGk_succ (N : ℕ) (g : ℝ × ℝ → ℝ) {m k : ℕ} (hk : k + 1 < m) (y x : ℝ × ℝ) :
    moveGk N g m (k + 1) y x = ∫ z in torusBox N, g (y - z) *
      ∫ w in torusBox N, kerK N (k + 1) (m - (k + 1)) z w * kerP N k w x := by
  simp [moveGk, hk]

private theorem mw_gconv_cont (N : ℕ) {g : ℝ × ℝ → ℝ} (hgc : Continuous g) {H : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hH : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => H p.1 p.2) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => ∫ z in torusBox N, g (p.1 - z) * H z p.2 := by
  refine mw_continuous_param N
    (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) z => g (p.1 - z) * H z p.2) ?_
  refine (hgc.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)).mul ?_
  exact mw_cont2 hH (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) (f := fun q => q.2)
    (g := fun q => q.1.2) (by fun_prop) (by fun_prop)

/-- `Q_k^y` of one pair as an integral against `G_k`, for a continuous profile `g`. -/
private theorem mw_rep (N : ℕ) [NeZero N] {g : ℝ × ℝ → ℝ} (hgc : Continuous g) (m k : ℕ)
    (hk : k ≤ m)
    (a c : Site N) (y : ℝ × ℝ) :
    moveSmooth N g m k (moving_pair N k a c) y =
      ∫ x in torusBox N, moveGk N g m k y x * kSph N (2 ^ k) x a c := by
  have hga : Continuous fun x => g (y - x) := hgc.comp (continuous_const.sub continuous_id)
  have hu : Continuous fun w => kSph N (2 ^ k) w a c := mw_kSph_cont N (by positivity) a c
  rw [mw_moveSmooth_eq]
  rcases hk.eq_or_lt with rfl | hlt
  · cases k with
    | zero => simp [moving_inner, moving_pair, convPrev, moveGk, gKer]
    | succ k' =>
      have e : ∀ x, moving_inner N (k' + 1) (k' + 1) (moving_pair N (k' + 1) a c) x =
          ∫ w in torusBox N, kerP N k' x w * kSph N (2 ^ (k' + 1)) w a c := by
        intro x
        simp [moving_inner, moving_pair, convPrev]
      simp_rw [e, mw_moveGk_top]
      exact mw_fubini N hga (mw_kerP_cont N k') hu
  · have e : ∀ x, moving_inner N m k (moving_pair N k a c) x =
        ∫ z in torusBox N, kerK N k (m - k) x z * moving_pair N k a c z := by
      intro x
      simp [moving_inner, hlt]
    simp_rw [e]
    cases k with
    | zero =>
      have e0 : ∀ z, moving_pair N 0 a c z = kSph N (2 ^ 0) z a c := fun z => rfl
      simp_rw [e0, mw_moveGk_zero N g hlt, Nat.sub_zero]
      exact mw_fubini N hga (mw_kerK_cont N 0 m) hu
    | succ k' =>
      have e1 : ∀ z, moving_pair N (k' + 1) a c z =
          ∫ w in torusBox N, kerP N k' z w * kSph N (2 ^ (k' + 1)) w a c := fun z => rfl
      simp_rw [e1, mw_moveGk_succ N g hlt]
      have hc : ∀ x, ∫ z in torusBox N, kerK N (k' + 1) (m - (k' + 1)) x z *
          ∫ w in torusBox N, kerP N k' z w * kSph N (2 ^ (k' + 1)) w a c =
          ∫ w in torusBox N, (∫ z in torusBox N, kerK N (k' + 1) (m - (k' + 1)) x z *
            kerP N k' z w) * kSph N (2 ^ (k' + 1)) w a c := by
        intro x
        exact mw_fubini N (mw_cont2 (mw_kerK_cont N (k' + 1) (m - (k' + 1))) (X := ℝ × ℝ)
          (f := fun _ => x) (g := fun z => z) continuous_const continuous_id)
          (mw_kerP_cont N k') hu
      simp_rw [hc]
      exact mw_fubini N hga (mw_comp_cont N (mw_kerK_cont N (k' + 1) (m - (k' + 1)))
        (mw_kerP_cont N k')) hu

private theorem mw_moveGk_cont (N : ℕ) [NeZero N] {g : ℝ × ℝ → ℝ} (hgc : Continuous g) (m k : ℕ)
    (hk : k ≤ m) : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => moveGk N g m k p.1 p.2 := by
  rcases hk.eq_or_lt with rfl | hlt
  · simp_rw [mw_moveGk_top]
    cases k with
    | zero =>
      exact hgc.comp (continuous_fst.sub continuous_snd)
    | succ k' => exact mw_gconv_cont N hgc (mw_kerP_cont N k')
  · cases k with
    | zero =>
      simp_rw [mw_moveGk_zero N g hlt]
      exact mw_gconv_cont N hgc (mw_kerK_cont N 0 m)
    | succ k' =>
      simp_rw [mw_moveGk_succ N g hlt]
      exact mw_gconv_cont N hgc
        (H := fun z x => ∫ w in torusBox N, kerK N (k' + 1) (m - (k' + 1)) z w * kerP N k' w x)
        (mw_comp_cont N (mw_kerK_cont N (k' + 1) (m - (k' + 1))) (mw_kerP_cont N k'))

private theorem mw_moveG_cont (N : ℕ) [NeZero N] {g : ℝ × ℝ → ℝ} (hgc : Continuous g) (m : ℕ)
    (i : Site N) : Continuous fun y => moveG N g m y i :=
  mw_cont2 (H := fun y x => gKer N (m + 1) g y x) (mw_gconv_cont N hgc (mw_kerP_cont N m))
    (X := ℝ × ℝ) (f := fun y => y) (g := fun _ => siteEmb i) continuous_id continuous_const

private theorem mw_moveSmooth_cont (N : ℕ) {g : ℝ × ℝ → ℝ} (hgc : Continuous g) (m k : ℕ)
    {U : ℝ × ℝ → ℝ} (hU : Continuous U) : Continuous (moveSmooth N g m k U) := by
  have e : moveSmooth N g m k U = fun y => ∫ x in torusBox N, g (y - x) * moving_inner N m k U x :=
    funext fun y => mw_moveSmooth_eq N g m k U y
  rw [e]
  refine mw_continuous_param N (f := fun y x => g (y - x) * moving_inner N m k U x) ?_
  exact (hgc.comp (continuous_fst.sub continuous_snd)).mul
    ((mw_inner_cont N m k hU).comp continuous_snd)

private theorem mw_kSph_nonneg (N : ℕ) [NeZero N] (s : ℝ) (x : ℝ × ℝ) (i j : Site N) :
    0 ≤ kSph N s x i j := by
  unfold kSph
  exact mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

/-- `E_k^p(y) = ∫ |G_k(y, x) − G(y − a)| ‖Δ_k(x)‖² dx` for the pair `(a, c)`. -/
def moving_err (N : ℕ) [NeZero N] (g : ℝ × ℝ → ℝ) (m k : ℕ) (a c : Site N) (y : ℝ × ℝ) : ℝ :=
  ∫ x in torusBox N, |moveGk N g m k y x - moveG N g m y a| * kSph N (2 ^ k) x a c

private theorem mw_E_nonneg (N : ℕ) [NeZero N] (g : ℝ × ℝ → ℝ) (m k : ℕ) (a c : Site N)
    (y : ℝ × ℝ) :
    0 ≤ moving_err N g m k a c y :=
  setIntegral_nonneg (mw_measurableSet_box N) fun _ _ =>
    mul_nonneg (abs_nonneg _) (mw_kSph_nonneg N _ _ _ _)

private theorem mw_E_cont (N : ℕ) [NeZero N] {g : ℝ × ℝ → ℝ} (hgc : Continuous g) (m k : ℕ)
    (hk : k ≤ m)
    (a c : Site N) : Continuous (moving_err N g m k a c) := by
  unfold moving_err
  refine mw_continuous_param N
    (f := fun y x => |moveGk N g m k y x - moveG N g m y a| * kSph N (2 ^ k) x a c) ?_
  refine (((mw_moveGk_cont N hgc m k hk).sub ?_).abs).mul ?_
  · exact (mw_moveG_cont N hgc m a).comp (continuous_fst)
  · exact (mw_kSph_cont N (by positivity) a c).comp continuous_snd

/-- The replacement of `G_k` by `G(· − a)` at one state. -/
private theorem mw_pair_replace (N : ℕ) [NeZero N] {g : ℝ × ℝ → ℝ} (hgc : Continuous g) (m k : ℕ)
    (hk : k ≤ m) (a c : Site N) (y : ℝ × ℝ) :
    |moveSmooth N g m k (moving_pair N k a c) y -
        moveG N g m y a * ∫ x in torusBox N, kSph N (2 ^ k) x a c| ≤ moving_err N g m k a c y := by
  have hs : Continuous fun x => kSph N (2 ^ k) x a c := mw_kSph_cont N (by positivity) a c
  have hG : Continuous fun x => moveGk N g m k y x :=
    mw_cont2 (mw_moveGk_cont N hgc m k hk) (X := ℝ × ℝ) (f := fun _ => y) (g := fun x => x)
      continuous_const continuous_id
  have i1 : Integrable (fun x => moveGk N g m k y x * kSph N (2 ^ k) x a c)
      (volume.restrict (torusBox N)) := mw_integrableOn N (hG.mul hs)
  have i2 : Integrable (fun x => moveG N g m y a * kSph N (2 ^ k) x a c)
      (volume.restrict (torusBox N)) := mw_integrableOn N (continuous_const.mul hs)
  rw [mw_rep N hgc m k hk a c y, ← integral_const_mul, ← integral_sub i1 i2]
  unfold moving_err
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  refine setIntegral_congr_fun (mw_measurableSet_box N) fun x _ => ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (mw_kSph_nonneg N _ _ _ _)]

/-! ### The window of scales of one pair -/

private theorem mw_tele (f : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    ∑ k ∈ Finset.Ioc i j, (f k - f (k - 1)) = f j - f i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [Finset.sum_Ioc_succ_top hij, ih]
    simp

/-- The terms of `Σ_k ψ_k (P_k − P_{k−1})` with `a₁ < k ≤ a₂` telescope to `P_{a₂} − P_{a₁}` and
carry the weight `μ`. -/
private theorem mw_window_sum (P ψ : ℕ → ℝ) (m a1 a2 : ℕ) (μ : ℝ)
    (hmono : ∀ k < m, P k ≤ P (k + 1)) (hψ : ∀ k, 0 ≤ ψ k)
    (hwin : ∀ k, a1 < k → k ≤ a2 → μ ≤ ψ k) (h12 : a1 ≤ a2) (h2 : a2 ≤ m) :
    μ * (P a2 - P a1) ≤ ∑ k ∈ Finset.Icc 1 m, ψ k * (P k - P (k - 1)) := by
  have hnn : ∀ k ∈ Finset.Icc 1 m, 0 ≤ ψ k * (P k - P (k - 1)) := fun k hk => by
    have hk' := Finset.mem_Icc.mp hk
    have := hmono (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk'.1] at this
    exact mul_nonneg (hψ k) (sub_nonneg.mpr this)
  have hsub : Finset.Ioc a1 a2 ⊆ Finset.Icc 1 m := fun k hk => by
    have := Finset.mem_Ioc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc μ * (P a2 - P a1) = ∑ k ∈ Finset.Ioc a1 a2, μ * (P k - P (k - 1)) := by
        rw [← Finset.mul_sum, mw_tele P h12]
    _ ≤ ∑ k ∈ Finset.Ioc a1 a2, ψ k * (P k - P (k - 1)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_Ioc.mp hk
        have := hmono (k - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact mul_le_mul_of_nonneg_right (hwin k hk'.1 hk'.2) (sub_nonneg.mpr this)
    _ ≤ ∑ k ∈ Finset.Icc 1 m, ψ k * (P k - P (k - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnn k hk

/-- The two integrals of the pair test at the scales `2^{n+c₂}` and `2^{n−δ}` around
`r ≈ 2^n`, from (42.3). -/
private theorem mw_sphere_bounds (N : ℕ) [NeZero N] (m : ℕ) (hm : (2 : ℝ) ^ m ≤ N) {Cs : ℝ}
    (hCs : 0 < Cs) (a c : Site N) {r : ℝ}
    (hsp : ∀ R : ℝ, 1 ≤ R → R ≤ N →
      (∫ x in torusBox N, ‖sphereTest N R x a - sphereTest N R x c‖ ^ 2 ≤
        min (r ^ 2) (Cs * R ^ 2 * (1 + Real.posLog (r / R)))) ∧
      ∫ x in torusBox N, |‖sphereTest N R x a - sphereTest N R x c‖ ^ 2 -
        r ^ 2 * sphereLam N R x (siteEmb c)| ≤ Cs * min (r ^ 2) (r ^ 3 / R))
    {n c₂ δ : ℕ} (hr0 : 0 < r) (hn1 : r ≤ 2 ^ n) (hn2 : (2 : ℝ) ^ n < 2 * r)
    (hc₂ : 2 * Cs ≤ 2 ^ c₂) (hδ : 32 * Cs ≤ 2 ^ δ) (hg : δ < n ∧ n + c₂ ≤ m) :
    r ^ 2 / 2 ≤ ∫ x in torusBox N, kSph N (2 ^ (n + c₂)) x a c ∧
      ∫ x in torusBox N, kSph N (2 ^ (n - δ)) x a c ≤ r ^ 2 / 4 := by
  obtain ⟨hn, hnc⟩ := hg
  constructor
  · -- the large scale
    have hR1 : (1 : ℝ) ≤ 2 ^ (n + c₂) := one_le_pow₀ (by norm_num)
    have hRN : (2 : ℝ) ^ (n + c₂) ≤ N := mw_two_pow_le N m hm hnc
    have h2 := (hsp _ hR1 hRN).2
    simp_rw [mw_chordal N hR1 hRN] at h2
    have hk : Continuous fun x => kSph N (2 ^ (n + c₂)) x a c :=
      mw_kSph_cont N (by positivity) a c
    have hl : Continuous fun x => sphereLam N (2 ^ (n + c₂)) x (siteEmb c) :=
      mw_lam_right N (by positivity) _
    have hc1 : Continuous fun x => r ^ 2 * sphereLam N (2 ^ (n + c₂)) x (siteEmb c) :=
      continuous_const.mul hl
    have hi1 : Integrable (fun x => r ^ 2 * sphereLam N (2 ^ (n + c₂)) x (siteEmb c))
        (volume.restrict (torusBox N)) := mw_integrableOn N hc1
    have hi2 : Integrable (fun x => kSph N (2 ^ (n + c₂)) x a c)
        (volume.restrict (torusBox N)) := mw_integrableOn N hk
    have hint : ∫ x in torusBox N, r ^ 2 * sphereLam N (2 ^ (n + c₂)) x (siteEmb c) = r ^ 2 := by
      rw [integral_const_mul, sphereLam_integral N (by positivity), mul_one]
    have hdiff : r ^ 2 - ∫ x in torusBox N, kSph N (2 ^ (n + c₂)) x a c ≤
        ∫ x in torusBox N, |kSph N (2 ^ (n + c₂)) x a c -
          r ^ 2 * sphereLam N (2 ^ (n + c₂)) x (siteEmb c)| := by
      have e : r ^ 2 - ∫ x in torusBox N, kSph N (2 ^ (n + c₂)) x a c =
          ∫ x in torusBox N, (r ^ 2 * sphereLam N (2 ^ (n + c₂)) x (siteEmb c) -
            kSph N (2 ^ (n + c₂)) x a c) := by
        rw [integral_sub hi1 hi2, hint]
      rw [e]
      refine integral_mono (hi1.sub hi2) (mw_integrableOn N ((hk.sub hc1).abs)) fun x => ?_
      simp only
      rw [← abs_neg, neg_sub]
      exact le_abs_self _
    have hRr : 2 * Cs * r ≤ 2 ^ (n + c₂) := by
      rw [pow_add]
      calc 2 * Cs * r ≤ 2 ^ c₂ * 2 ^ n := by nlinarith
        _ = _ := mul_comm _ _
    have hq : Cs * min (r ^ 2) (r ^ 3 / 2 ^ (n + c₂)) ≤ r ^ 2 / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hCs.le).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg r, mul_pos hCs hr0]
    linarith
  · -- the small scale
    have hR1 : (1 : ℝ) ≤ 2 ^ (n - δ) := one_le_pow₀ (by norm_num)
    have hRN : (2 : ℝ) ^ (n - δ) ≤ N := mw_two_pow_le N m hm (by omega)
    have h1 := (hsp _ hR1 hRN).1
    simp_rw [mw_chordal N hR1 hRN] at h1
    have hmul : (2 : ℝ) ^ n = 2 ^ (n - δ) * 2 ^ δ := by
      rw [← pow_add, Nat.sub_add_cancel hn.le]
    set R := (2 : ℝ) ^ (n - δ) with hR
    set u := (2 : ℝ) ^ δ with hu
    have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
    have hRpos : 0 < R := by positivity
    have hlt : R * u < 2 * r := by rw [← hmul]; exact hn2
    have hrR : r / R ≤ u := by
      rw [div_le_iff₀ hRpos]
      calc r ≤ 2 ^ n := hn1
        _ = u * R := by rw [hmul]; ring
    have hpl : Real.posLog (r / R) ≤ u :=
      (Real.posLog_le_abs _).trans (by rw [abs_of_nonneg (by positivity)]; exact hrR)
    have hsq : R ^ 2 * u ^ 2 < 4 * r ^ 2 := by
      have h0 : 0 ≤ R * u := by positivity
      nlinarith
    have hfin : Cs * R ^ 2 * (1 + Real.posLog (r / R)) ≤ r ^ 2 / 4 := by
      have e1 : Cs * R ^ 2 * (1 + Real.posLog (r / R)) ≤ Cs * R ^ 2 * (1 + u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : Cs * (1 + u) ≤ u ^ 2 / 16 := by nlinarith
      have e3 : Cs * R ^ 2 * (1 + u) ≤ R ^ 2 * u ^ 2 / 16 := by
        calc Cs * R ^ 2 * (1 + u) = R ^ 2 * (Cs * (1 + u)) := by ring
          _ ≤ R ^ 2 * (u ^ 2 / 16) := mul_le_mul_of_nonneg_left e2 (by positivity)
          _ = _ := by ring
      linarith
    exact h1.trans ((min_le_right _ _).trans hfin)

/-! ### The weights `ψ(k − b)` -/

/-- `ψ(k − b) ≥ e⁻¹ ψ(t − b)` when `|k − t| ≤ Λ` and `β Λ ≤ 1` (§45.2.2). -/
private theorem mw_psi_window {β : ℝ} (hβ : 0 < β) {Λ : ℝ} (hΛ : β * Λ ≤ 1) {u v : ℝ}
    (huv : |u - v| ≤ Λ) (b : ℝ) :
    Real.exp (-1) * movePsi β (v - b) ≤ movePsi β (u - b) := by
  unfold movePsi
  have h1 : |u - b| ≤ |u - v| + |v - b| := by
    have := abs_add_le (u - v) (v - b)
    rwa [show u - v + (v - b) = u - b by ring] at this
  have h2 : -(β * |u - b|) ≥ -1 + -(β * |v - b|) := by
    have : β * |u - b| ≤ β * Λ + β * |v - b| := by
      calc β * |u - b| ≤ β * (|u - v| + |v - b|) := mul_le_mul_of_nonneg_left h1 hβ.le
        _ ≤ β * (Λ + |v - b|) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
        _ = β * Λ + β * |v - b| := by ring
    linarith
  calc Real.exp (-1) * (β / 2 * Real.exp (-(β * |v - b|)))
      = β / 2 * Real.exp (-1 + -(β * |v - b|)) := by rw [Real.exp_add]; ring
    _ ≤ β / 2 * Real.exp (-(β * |u - b|)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)

/-- `ψ(x) ≤ (β/2) e^{−βT}` when `T ≤ |x|`. -/
private theorem mw_psi_far {β : ℝ} (hβ : 0 < β) {x T : ℝ} (hx : T ≤ |x|) :
    movePsi β x ≤ β / 2 * Real.exp (-(β * T)) := by
  unfold movePsi
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have := mul_le_mul_of_nonneg_left hx hβ.le
  linarith

private theorem mw_psi_le {β : ℝ} (hβ : 0 < β) (x : ℝ) : movePsi β x ≤ β / 2 := by
  unfold movePsi
  have : Real.exp (-(β * |x|)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := abs_nonneg x
    nlinarith)
  nlinarith

/-! ### The pair decomposition of `moveDer` and `moveEnergy` -/

/-- `Σ_{k=1}^m ψ(k − b)(P_k^y − P_{k−1}^y)` for the pair `(a, c)`. -/
def moving_sum (N : ℕ) [NeZero N] (β : ℝ) (g : ℝ × ℝ → ℝ) (m : ℕ) (b : ℝ) (a c : Site N)
    (y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, movePsi β ((k : ℝ) - b) *
    (moveSmooth N g m k (moving_pair N k a c) y -
      moveSmooth N g m (k - 1) (moving_pair N (k - 1) a c) y)

private theorem mw_moveDer_eq (N : ℕ) [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g)
    (β : ℝ) (W : Site N → Site N → ℝ) (m : ℕ) (hm : (2 : ℝ) ^ m ≤ N) (b : ℝ) (y : ℝ × ℝ) :
    moveDer N β g W m b y = ∑ p : Site N × Site N, W p.1 p.2 * moving_sum N β g m b p.1 p.2 y := by
  unfold moveDer moving_sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_Icc.mp hk
  rw [mw_moveQ_eq N hg W m (mw_two_pow_le N m hm hk'.2), mw_moveQ_eq N hg W m
    (mw_two_pow_le N m hm (by omega)), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

private theorem mw_S_nonneg (N : ℕ) [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g)
    {β : ℝ} (hβ : 0 < β) (m : ℕ) (b : ℝ) (a c : Site N) (y : ℝ × ℝ) :
    0 ≤ moving_sum N β g m b a c y := by
  refine Finset.sum_nonneg fun k hk => ?_
  have hk' := Finset.mem_Icc.mp hk
  have := mw_pair_mono N hg m (k - 1) (by omega) a c y
  rw [Nat.sub_add_cancel hk'.1] at this
  exact mul_nonneg (mw_movePsi_nonneg hβ _) (sub_nonneg.mpr this)

private theorem mw_moveEnergy_eq (N : ℕ) [NeZero N] (β : ℝ) (g : ℝ × ℝ → ℝ)
    (S : Matrix (Site N) (Site N) ℂ) (m : ℕ) (b : ℝ) (y : ℝ × ℝ) :
    moveEnergy N β g S m b y = ∑ p : Site N × Site N, scatW S p.1 p.2 *
      (moveG N g m y p.1 * profU (movePsi β) b ‖siteVec N p.1 - siteVec N p.2‖) := by
  unfold moveEnergy wEnergy
  rw [Fintype.sum_prod_type fun p : Site N × Site N => scatW S p.1 p.2 *
      (moveG N g m y p.1 * profU (movePsi β) b ‖siteVec N p.1 - siteVec N p.2‖)]

private theorem mw_rowEn_eq (N : ℕ) [NeZero N] (W : Site N → Site N → ℝ) :
    ∑ j, rowEn W (siteVec N) j =
      ∑ p : Site N × Site N, W p.1 p.2 * ‖siteVec N p.1 - siteVec N p.2‖ ^ 2 := by
  rw [Fintype.sum_prod_type
    fun p : Site N × Site N => W p.1 p.2 * ‖siteVec N p.1 - siteVec N p.2‖ ^ 2]
  rfl

/-- The pointwise lower bound for a pair with `r ≈ 2^n` inside the range of scales. -/
private theorem mw_good_pointwise (N : ℕ) [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) (hgc : Continuous g) (m : ℕ) {β : ℝ} (hβ : 0 < β) (b : ℝ)
    (a c : Site N) {n c₂ δ : ℕ} {r : ℝ} (hgood : δ < n ∧ n + c₂ ≤ m)
    (hI1 : r ^ 2 / 2 ≤ ∫ x in torusBox N, kSph N (2 ^ (n + c₂)) x a c)
    (hI2 : ∫ x in torusBox N, kSph N (2 ^ (n - δ)) x a c ≤ r ^ 2 / 4)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ k : ℕ, n - δ < k → k ≤ n + c₂ → μ ≤ movePsi β ((k : ℝ) - b))
    (hG0 : ∀ y, 0 ≤ moveG N g m y a) (y : ℝ × ℝ) :
    μ * (moveG N g m y a * (r ^ 2 / 4) - moving_err N g m (n + c₂) a c y -
      moving_err N g m (n - δ) a c y) ≤
      moving_sum N β g m b a c y := by
  obtain ⟨hn, hnc⟩ := hgood
  have hw := mw_window_sum (fun k => moveSmooth N g m k (moving_pair N k a c) y)
    (fun k => movePsi β ((k : ℝ) - b)) m (n - δ) (n + c₂) μ
    (fun k hk => mw_pair_mono N hg m k hk a c y) (fun k => mw_movePsi_nonneg hβ _) hμ
    (by omega) hnc
  have h1 := mw_pair_replace N hgc m (n + c₂) hnc a c y
  have h2 := mw_pair_replace N hgc m (n - δ) (by omega) a c y
  have hG := hG0 y
  have hP1 : moveG N g m y a * (r ^ 2 / 2) - moving_err N g m (n + c₂) a c y ≤
      moveSmooth N g m (n + c₂) (moving_pair N (n + c₂) a c) y := by
    have := (abs_le.mp h1).1
    nlinarith [mul_le_mul_of_nonneg_left hI1 hG]
  have hP2 : moveSmooth N g m (n - δ) (moving_pair N (n - δ) a c) y ≤
      moveG N g m y a * (r ^ 2 / 4) + moving_err N g m (n - δ) a c y := by
    have := (abs_le.mp h2).2
    nlinarith [mul_le_mul_of_nonneg_left hI2 hG]
  unfold moving_sum
  refine le_trans ?_ hw
  exact mul_le_mul_of_nonneg_left (by linarith) hμ0

/-! ### The scale of a pair -/

private theorem mw_ceil_le {r : ℝ} (hr : 0 < r) : r ≤ 2 ^ ⌈Real.logb 2 r⌉₊ := by
  calc r = (2 : ℝ) ^ (Real.logb 2 r) := (Real.rpow_logb two_pos (by norm_num) hr).symm
    _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 r⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = 2 ^ ⌈Real.logb 2 r⌉₊ := Real.rpow_natCast 2 _

private theorem mw_ceil_lt {r : ℝ} (hr : 0 < r) (hn : 0 < ⌈Real.logb 2 r⌉₊) :
    (2 : ℝ) ^ ⌈Real.logb 2 r⌉₊ < 2 * r := by
  have ht : 0 ≤ Real.logb 2 r := (Nat.ceil_pos.mp hn).le
  have h1 : ((⌈Real.logb 2 r⌉₊ : ℕ) : ℝ) < Real.logb 2 r + 1 := Nat.ceil_lt_add_one ht
  calc (2 : ℝ) ^ ⌈Real.logb 2 r⌉₊ = (2 : ℝ) ^ ((⌈Real.logb 2 r⌉₊ : ℕ) : ℝ) :=
        (Real.rpow_natCast 2 _).symm
    _ < (2 : ℝ) ^ (Real.logb 2 r + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    _ = 2 * r := by
        rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hr, Real.rpow_one]
        ring

private theorem mw_E_int (N : ℕ) [NeZero N] {g : ℝ × ℝ → ℝ} (m k : ℕ) (hkN : (2 : ℝ) ^ k ≤ N)
    {ε : ℝ} (a c : Site N)
    (h : ∫ y in torusBox N, ∫ x in torusBox N,
      |moveGk N g m k y x - moveG N g m y a| *
        ‖sphereTest N (2 ^ k) x c - sphereTest N (2 ^ k) x a‖ ^ 2 ≤
      ε * ‖siteVec N c - siteVec N a‖ ^ 2) :
    ∫ y in torusBox N, moving_err N g m k a c y ≤ ε * ‖siteVec N a - siteVec N c‖ ^ 2 := by
  have e : ∀ x, ‖sphereTest N (2 ^ k) x c - sphereTest N (2 ^ k) x a‖ ^ 2 =
      kSph N (2 ^ k) x a c := fun x => by
    rw [norm_sub_rev]
    exact mw_chordal N (one_le_pow₀ (by norm_num)) hkN x a c
  simp_rw [e] at h
  rw [norm_sub_rev (siteVec N c)] at h
  exact h

/-! ### One pair -/

/-- Per pair `(a, c)`: the pair part of the left side of (45.15) [eq:FL6] is bounded by the pair
part of the `b`-derivative plus a continuous nonnegative error of small `L¹` mass. The error is the
replacement error of (45.16) [eq:FL7] when `r_{ac} ≈ 2^n` lies in the range of scales, and the
tail of `ψ` otherwise. -/
private theorem mw_pair (N : ℕ) [NeZero N] (m : ℕ) (hm : (2 : ℝ) ^ m ≤ N) {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (hgc : Continuous g) {Cs : ℝ} (hCs : 0 < Cs)
    (hsp : ∀ R : ℝ, 1 ≤ R → R ≤ N → ∀ i j : Site N,
      (∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
        min (‖siteVec N i - siteVec N j‖ ^ 2)
          (Cs * R ^ 2 * (1 + Real.posLog (‖siteVec N i - siteVec N j‖ / R)))) ∧
      ∫ x in torusBox N, |‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 -
        ‖siteVec N i - siteVec N j‖ ^ 2 * sphereLam N R x (siteEmb j)| ≤
          Cs * min (‖siteVec N i - siteVec N j‖ ^ 2) (‖siteVec N i - siteVec N j‖ ^ 3 / R))
    {ε : ℝ} (hrep : ∀ k, k ≤ m → ∀ i j : Site N,
      ∫ y in torusBox N, ∫ x in torusBox N,
        |moveGk N g m k y x - moveG N g m y j| *
          ‖sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j‖ ^ 2 ≤
        ε * ‖siteVec N i - siteVec N j‖ ^ 2)
    {c₂ δ : ℕ} (hc₂ : 2 * Cs ≤ 2 ^ c₂) (hδ : 32 * Cs ≤ 2 ^ δ)
    {H : ℝ} (hH : ((c₂ : ℝ) + δ + 1) ≤ H) {b : ℝ} (hb1 : 2 * H ^ 3 ≤ b)
    (hb2 : b ≤ m - 2 * H ^ 3) {B : ℝ} (hB1 : 1 / H * ε ≤ B)
    (hB2 : Real.exp (-1) / 4 *
      (1 / H / 2 * Real.exp (-(1 / H * (2 * H ^ 3 - ((c₂ : ℝ) + δ))))) ≤ B)
    (a c : Site N) :
    ∃ s : ℝ × ℝ → ℝ, Continuous s ∧ (∀ y, 0 ≤ s y) ∧
      (∫ y in torusBox N, s y) ≤ B * ‖siteVec N a - siteVec N c‖ ^ 2 ∧
      ∀ y, Real.exp (-1) / 4 *
        (moveG N g m y a * profU (movePsi (1 / H)) b ‖siteVec N a - siteVec N c‖) ≤
        moving_sum N (1 / H) g m b a c y + s y := by
  have hH1 : 1 ≤ H := by
    have : (0 : ℝ) ≤ c₂ + δ := by positivity
    linarith
  have hH0 : 0 < H := by linarith
  have hβ : 0 < 1 / H := by positivity
  have hβΛ : 1 / H * ((c₂ : ℝ) + δ + 1) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hH0]
    linarith
  set β : ℝ := 1 / H with hβdef
  set r : ℝ := ‖siteVec N a - siteVec N c‖ with hrdef
  have hr0' : 0 ≤ r := norm_nonneg _
  have hSk := isSpreadKernel_gKer hm hg
  have hG0 : ∀ y, 0 ≤ moveG N g m y a := fun y => hSk.nonneg y a
  have hGm : ∫ y in torusBox N, moveG N g m y a = 1 := hSk.mass a
  have hGc : Continuous fun y => moveG N g m y a := mw_moveG_cont N hgc m a
  by_cases hr0 : 0 < r
  swap
  · have hr : r = 0 := le_antisymm (not_lt.mp hr0) hr0'
    refine ⟨fun _ => 0, continuous_const, fun _ => le_rfl, by simp [hr], fun y => ?_⟩
    simp only [profU, hr, lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
    exact mw_S_nonneg N hg hβ m b a c y
  set n : ℕ := ⌈Real.logb 2 r⌉₊ with hn
  have hn1 : r ≤ 2 ^ n := mw_ceil_le hr0
  have hprofU : profU (movePsi β) b r = r ^ 2 * movePsi β (Real.logb 2 r - b) := by
    simp [profU, hr0]
  by_cases hgood : δ < n ∧ n + c₂ ≤ m
  · -- a good pair
    have hn2 : (2 : ℝ) ^ n < 2 * r := mw_ceil_lt hr0 (by omega)
    obtain ⟨hI1, hI2⟩ := mw_sphere_bounds N m hm hCs a c (r := r)
      (fun R h1 h2 => hsp R h1 h2 a c) hr0 hn1 hn2 hc₂ hδ hgood
    have ht1 : ((n : ℕ) : ℝ) < Real.logb 2 r + 1 :=
      Nat.ceil_lt_add_one (Nat.ceil_pos.mp (by omega : 0 < n)).le
    have ht2 : Real.logb 2 r ≤ n := Nat.le_ceil _
    set μ : ℝ := Real.exp (-1) * movePsi β (Real.logb 2 r - b) with hμ
    have hμ0 : 0 ≤ μ := mul_nonneg (Real.exp_pos _).le (mw_movePsi_nonneg hβ _)
    have hμk : ∀ k : ℕ, n - δ < k → k ≤ n + c₂ → μ ≤ movePsi β ((k : ℝ) - b) := by
      intro k hk1 hk2
      refine mw_psi_window hβ (Λ := (c₂ : ℝ) + δ + 1) hβΛ ?_ b
      have e1 : (n : ℝ) + 1 ≤ k + δ := by exact_mod_cast (by omega : n + 1 ≤ k + δ)
      have e2 : (k : ℝ) ≤ n + c₂ := by exact_mod_cast hk2
      rw [abs_le]
      constructor <;>
        nlinarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ), (Nat.cast_nonneg c₂ : (0 : ℝ) ≤ c₂)]
    have key := fun y => mw_good_pointwise N hg hgc m hβ b a c hgood hI1 hI2 hμ0 hμk hG0 y
    have hEk : ∀ k, k ≤ m → ∫ y in torusBox N, moving_err N g m k a c y ≤ ε * r ^ 2 := fun k hk =>
      mw_E_int N m k (mw_two_pow_le N m hm hk) a c (hrep k hk c a)
    refine ⟨fun y => β / 2 * (moving_err N g m (n + c₂) a c y + moving_err N g m (n - δ) a c y),
      ?_, fun y => ?_, ?_, fun y => ?_⟩
    · exact continuous_const.mul ((mw_E_cont N hgc m _ hgood.2 a c).add
        (mw_E_cont N hgc m _ (by omega) a c))
    · have := mw_E_nonneg N g m (n + c₂) a c y
      have := mw_E_nonneg N g m (n - δ) a c y
      positivity
    · rw [integral_const_mul, integral_add (mw_integrableOn N (mw_E_cont N hgc m _ hgood.2 a c))
        (mw_integrableOn N (mw_E_cont N hgc m _ (by omega) a c))]
      have h1 := hEk (n + c₂) hgood.2
      have h2 := hEk (n - δ) (by omega)
      have : β / 2 * (2 * (ε * r ^ 2)) ≤ B * r ^ 2 := by
        have := mul_le_mul_of_nonneg_right hB1 (sq_nonneg r)
        nlinarith
      nlinarith [hβ]
    · have hk := key y
      have hE1 := mw_E_nonneg N g m (n + c₂) a c y
      have hE2 := mw_E_nonneg N g m (n - δ) a c y
      rw [hprofU]
      have hψ1 : μ ≤ β / 2 := by
        calc μ ≤ 1 * movePsi β (Real.logb 2 r - b) := by
              rw [hμ]
              exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by norm_num))
                (mw_movePsi_nonneg hβ _)
          _ ≤ β / 2 := by rw [one_mul]; exact mw_psi_le hβ _
      have e : Real.exp (-1) / 4 * (moveG N g m y a * (r ^ 2 * movePsi β (Real.logb 2 r - b))) =
          μ * (moveG N g m y a * (r ^ 2 / 4)) := by rw [hμ]; ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right hψ1 (add_nonneg hE1 hE2)]
  · -- a pair outside the range of scales
    have hfar : 2 * H ^ 3 - ((c₂ : ℝ) + δ) ≤ |Real.logb 2 r - b| := by
      have hnt : Real.logb 2 r ≤ n := Nat.le_ceil _
      by_cases hnd : n ≤ δ
      · have : (n : ℝ) ≤ δ := by exact_mod_cast hnd
        have : (0 : ℝ) ≤ c₂ := by positivity
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · have hmn : m < n + c₂ := by omega
        have hmn' : (m : ℝ) + 1 ≤ n + c₂ := by exact_mod_cast hmn
        have hnpos : 0 < n := by omega
        have ht1 : ((n : ℕ) : ℝ) < Real.logb 2 r + 1 :=
          Nat.ceil_lt_add_one (Nat.ceil_pos.mp hnpos).le
        have : (0 : ℝ) ≤ δ := by positivity
        exact le_trans (by linarith) (le_abs_self _)
    have hψ : movePsi β (Real.logb 2 r - b) ≤
        β / 2 * Real.exp (-(β * (2 * H ^ 3 - ((c₂ : ℝ) + δ)))) := mw_psi_far hβ hfar
    set κ : ℝ := Real.exp (-1) / 4 * (β / 2 * Real.exp (-(β * (2 * H ^ 3 - ((c₂ : ℝ) + δ)))))
      with hκ
    have hκ0 : 0 ≤ κ := by positivity
    refine ⟨fun y => κ * r ^ 2 * moveG N g m y a, continuous_const.mul hGc, fun y => ?_, ?_,
      fun y => ?_⟩
    · exact mul_nonneg (by positivity) (hG0 y)
    · rw [integral_const_mul, hGm, mul_one]
      calc κ * r ^ 2 ≤ B * r ^ 2 := mul_le_mul_of_nonneg_right hB2 (sq_nonneg r)
        _ = _ := rfl
    · have hS0 := mw_S_nonneg N hg hβ m b a c y
      rw [hprofU]
      have : Real.exp (-1) / 4 * (moveG N g m y a * (r ^ 2 * movePsi β (Real.logb 2 r - b))) ≤
          κ * r ^ 2 * moveG N g m y a := by
        have h1 := mul_le_mul_of_nonneg_left hψ (Real.exp_pos (-1)).le
        have h2 : 0 ≤ moveG N g m y a * r ^ 2 := mul_nonneg (hG0 y) (sq_nonneg r)
        calc Real.exp (-1) / 4 * (moveG N g m y a * (r ^ 2 * movePsi β (Real.logb 2 r - b)))
            = Real.exp (-1) / 4 * (moveG N g m y a * r ^ 2) * movePsi β (Real.logb 2 r - b) := by
              ring
          _ ≤ Real.exp (-1) / 4 * (moveG N g m y a * r ^ 2) *
              (β / 2 * Real.exp (-(β * (2 * H ^ 3 - ((c₂ : ℝ) + δ))))) :=
              mul_le_mul_of_nonneg_left hψ (by positivity)
          _ = κ * r ^ 2 * moveG N g m y a := by rw [hκ]; ring
      linarith

/-! ### Integration against `φ ∈ [0, 1]` -/

/-- Integration of a pointwise inequality `c E ≤ D + s` against `φ ∈ [0, 1]`. -/
private theorem mw_integrate (N : ℕ) {φ : ℝ × ℝ → ℝ} (hφm : Measurable φ)
    (hφ : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) {c : ℝ} {E D s : ℝ × ℝ → ℝ}
    (hE : Continuous E) (hD : Continuous D) (hs : Continuous s) (hs0 : ∀ y, 0 ≤ s y)
    (h : ∀ y, c * E y ≤ D y + s y) :
    c * ∫ y in torusBox N, φ y * E y ≤
      (∫ y in torusBox N, φ y * D y) + ∫ y in torusBox N, s y := by
  have hb : ∀ᵐ y ∂(volume.restrict (torusBox N)), ‖φ y‖ ≤ 1 :=
    Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hφ y).1]
      exact (hφ y).2
  have iE : Integrable (fun y => φ y * E y) (volume.restrict (torusBox N)) :=
    Integrable.bdd_mul (mw_integrableOn N hE) hφm.aestronglyMeasurable hb
  have iD : Integrable (fun y => φ y * D y) (volume.restrict (torusBox N)) :=
    Integrable.bdd_mul (mw_integrableOn N hD) hφm.aestronglyMeasurable hb
  have iS : Integrable s (volume.restrict (torusBox N)) := mw_integrableOn N hs
  rw [← integral_const_mul, ← integral_add iD iS]
  refine integral_mono (iE.const_mul c) (iD.add iS) fun y => ?_
  simp only
  have h1 := h y
  have h2 := hφ y
  nlinarith [mul_le_mul_of_nonneg_left h1 h2.1, mul_le_mul_of_nonneg_right h2.2 (hs0 y)]

private theorem mw_S_cont (N : ℕ) [NeZero N] {g : ℝ × ℝ → ℝ} (hgc : Continuous g) (β : ℝ) (m : ℕ)
    (b : ℝ) (a c : Site N) : Continuous (moving_sum N β g m b a c) := by
  unfold moving_sum
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact (mw_moveSmooth_cont N hgc m k (mw_q_cont N k a c)).sub
    (mw_moveSmooth_cont N hgc m (k - 1) (mw_q_cont N (k - 1) a c))

private theorem mw_stageG_cont (N : ℕ) {R : ℝ} (hR : 0 < R) : Continuous (stageG N R) :=
  mw_lam_right N hR 0

/-- (45.15) [eq:FL6] at one state, weighted by any `φ ∈ [0, 1]`, for `2h³ ≤ b ≤ m − 2h³`. -/
theorem move_lower : ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℝ, ∀ (N : ℕ) [NeZero N] (m : ℕ) (Bs G₀ b : ℝ),
    0 < Bs → h₀ ≤ Real.log Bs → 500 ≤ G₀ → Bs ^ G₀ * 2 ^ m ≤ N →
    2 * Real.log Bs ^ 3 ≤ b → b ≤ m - 2 * Real.log Bs ^ 3 →
    ∀ S : Matrix (Site N) (Site N) ℂ, S ∈ unitaryGroup (Site N) ℂ → Sᵀ = S →
    ∀ φ : ℝ × ℝ → ℝ, Measurable φ → (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
    c * ∫ y in torusBox N, φ y *
        moveEnergy N (1 / Real.log Bs) (stageG N (Bs ^ G₀ * 2 ^ m)) S m b y ≤
      (∫ y in torusBox N, φ y *
        moveDer N (1 / Real.log Bs) (stageG N (Bs ^ G₀ * 2 ^ m)) (scatW S) m b y) +
      Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW S) (siteVec N) j := by
  obtain ⟨Cs, hCs, hsp⟩ := sphere_pair
  obtain ⟨Cr, hCr, hrep⟩ := kernel_shift_replace
  obtain ⟨c₂, hc₂⟩ := pow_unbounded_of_one_lt (2 * Cs) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨δ, hδ⟩ := pow_unbounded_of_one_lt (32 * Cs) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨Real.exp (-1) / 4, by positivity, (c₂ : ℝ) + δ + 1 + Cr + 10, ?_⟩
  intro N _ m Bs G₀ b hBs hh h500 hL hb1 hb2 S hS hSs φ hφm hφ
  have _hS := hS
  have _hSs := hSs
  set h : ℝ := Real.log Bs with hhdef
  have hc2 : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hh1 : 1 ≤ h := by linarith [hCr]
  have hBs2 : 2 ≤ Bs := by
    have h1 : Real.exp 1 ≤ Bs := (Real.le_log_iff_exp_le hBs).mp hh1
    have h2 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hBs1 : 1 ≤ Bs := by linarith
  have hBG : 1 ≤ Bs ^ G₀ := Real.one_le_rpow hBs1 (by linarith)
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hLpos : 0 < Bs ^ G₀ * 2 ^ m := by positivity
  have hm : (2 : ℝ) ^ m ≤ N := by
    refine le_trans ?_ hL
    calc (2 : ℝ) ^ m = 1 * 2 ^ m := (one_mul _).symm
      _ ≤ Bs ^ G₀ * 2 ^ m := by gcongr
  have hg := stageG_density N hLpos hL
  have hgc := mw_stageG_cont N hLpos
  set g := stageG N (Bs ^ G₀ * 2 ^ m) with hgdef
  have hrep' : ∀ k, k ≤ m → ∀ i j : Site N,
      ∫ y in torusBox N, ∫ x in torusBox N,
        |moveGk N g m k y x - moveG N g m y j| *
          ‖sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j‖ ^ 2 ≤
        (Cr * Bs ^ (-31 : ℝ)) * ‖siteVec N i - siteVec N j‖ ^ 2 := fun k hk i j => by
    have := hrep N m k Bs G₀ hk hBs2 (by linarith) hL i j
    linarith
  have hsp' : ∀ R : ℝ, 1 ≤ R → R ≤ N → ∀ i j : Site N,
      (∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
        min (‖siteVec N i - siteVec N j‖ ^ 2)
          (Cs * R ^ 2 * (1 + Real.posLog (‖siteVec N i - siteVec N j‖ / R)))) ∧
      ∫ x in torusBox N, |‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 -
        ‖siteVec N i - siteVec N j‖ ^ 2 * sphereLam N R x (siteEmb j)| ≤
          Cs * min (‖siteVec N i - siteVec N j‖ ^ 2) (‖siteVec N i - siteVec N j‖ ^ 3 / R) :=
    fun R h1 h2 i j => hsp N R h1 h2 i j
  have hrpow : ∀ x : ℝ, Bs ^ x = Real.exp (h * x) := fun x => Real.rpow_def_of_pos hBs x
  have hB1 : 1 / h * (Cr * Bs ^ (-31 : ℝ)) ≤ Bs ^ (-20 : ℝ) := by
    rw [hrpow, hrpow]
    have e1 : Real.exp (h * -31) ≤ Real.exp (h * -20) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have e2 : 1 / h * Cr ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by linarith)]
      linarith
    have e3 := Real.exp_pos (h * -31)
    calc 1 / h * (Cr * Real.exp (h * -31)) = (1 / h * Cr) * Real.exp (h * -31) := by ring
      _ ≤ 1 * Real.exp (h * -31) := mul_le_mul_of_nonneg_right e2 e3.le
      _ ≤ _ := by linarith
  have hB2 : Real.exp (-1) / 4 *
      (1 / h / 2 * Real.exp (-(1 / h * (2 * h ^ 3 - ((c₂ : ℝ) + δ))))) ≤ Bs ^ (-20 : ℝ) := by
    rw [hrpow]
    have hh0 : 0 < h := by linarith
    have e1 : 1 / h ≤ 1 := by rw [div_le_one hh0]; exact hh1
    have e2 : 2 * h ^ 2 - 1 ≤ 1 / h * (2 * h ^ 3 - ((c₂ : ℝ) + δ)) := by
      have : 1 / h * (2 * h ^ 3 - ((c₂ : ℝ) + δ)) = 2 * h ^ 2 - ((c₂ : ℝ) + δ) / h := by
        field_simp
      rw [this]
      have : ((c₂ : ℝ) + δ) / h ≤ 1 := by
        rw [div_le_one hh0]; linarith
      linarith
    have e3 : Real.exp (-(1 / h * (2 * h ^ 3 - ((c₂ : ℝ) + δ)))) ≤ Real.exp (-(2 * h ^ 2 - 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    have e4 : Real.exp (-2 * h ^ 2) ≤ Real.exp (h * -20) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have e5 : Real.exp (-1) * Real.exp (-(2 * h ^ 2 - 1)) = Real.exp (-2 * h ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-1) / 4 * (1 / h / 2 * Real.exp (-(1 / h * (2 * h ^ 3 - ((c₂ : ℝ) + δ)))))
        ≤ Real.exp (-1) / 4 * (1 / 2 * Real.exp (-(2 * h ^ 2 - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (by linarith) e3 (Real.exp_pos _).le (by norm_num)
      _ = Real.exp (-1) * Real.exp (-(2 * h ^ 2 - 1)) / 8 := by ring
      _ ≤ Real.exp (h * -20) := by
          rw [e5]
          have := Real.exp_pos (-2 * h ^ 2)
          linarith
  have hH : ((c₂ : ℝ) + δ + 1) ≤ h := by linarith [hCr]
  choose s hs_cont hs_nonneg hs_int hs_ineq using fun p : Site N × Site N =>
    mw_pair N m hm hg hgc hCs hsp' hrep' hc₂.le hδ.le hH hb1 hb2 hB1 hB2 p.1 p.2
  have hW : ∀ i j, 0 ≤ scatW S i j := fun i j => by unfold scatW; positivity
  set β : ℝ := 1 / h with hβ
  have hDeq : ∀ y, moveDer N β g (scatW S) m b y =
      ∑ p : Site N × Site N, scatW S p.1 p.2 * moving_sum N β g m b p.1 p.2 y :=
    fun y => mw_moveDer_eq N hg β (scatW S) m hm b y
  have hEc : Continuous fun y => moveEnergy N β g S m b y := by
    simp_rw [mw_moveEnergy_eq]
    exact continuous_finsetSum _ fun p _ =>
      continuous_const.mul ((mw_moveG_cont N hgc m p.1).mul continuous_const)
  have hDc : Continuous fun y => moveDer N β g (scatW S) m b y := by
    simp_rw [hDeq]
    exact continuous_finsetSum _ fun p _ => continuous_const.mul (mw_S_cont N hgc β m b p.1 p.2)
  have hsc : Continuous fun y => ∑ p : Site N × Site N, scatW S p.1 p.2 * s p y :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (hs_cont p)
  have hpt : ∀ y, Real.exp (-1) / 4 * moveEnergy N β g S m b y ≤
      moveDer N β g (scatW S) m b y + ∑ p : Site N × Site N, scatW S p.1 p.2 * s p y := by
    intro y
    rw [hDeq, mw_moveEnergy_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have := mul_le_mul_of_nonneg_left (hs_ineq p y) (hW p.1 p.2)
    nlinarith
  have hmain := mw_integrate N hφm hφ hEc hDc hsc
    (fun y => Finset.sum_nonneg fun p _ => mul_nonneg (hW _ _) (hs_nonneg p y)) hpt
  have hsi : ∫ y in torusBox N, ∑ p : Site N × Site N, scatW S p.1 p.2 * s p y ≤
      Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW S) (siteVec N) j := by
    have hi : ∀ p ∈ (Finset.univ : Finset (Site N × Site N)),
        Integrable (fun y => scatW S p.1 p.2 * s p y) (volume.restrict (torusBox N)) :=
      fun p _ => mw_integrableOn N (continuous_const.mul (hs_cont p))
    rw [integral_finsetSum _ hi, mw_rowEn_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [integral_const_mul]
    calc scatW S p.1 p.2 * ∫ y in torusBox N, s p y
        ≤ scatW S p.1 p.2 * (Bs ^ (-20 : ℝ) * ‖siteVec N p.1 - siteVec N p.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hs_int p) (hW _ _)
      _ = _ := by ring
  linarith

end Anderson2D.Variation
