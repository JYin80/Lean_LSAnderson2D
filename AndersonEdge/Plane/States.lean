module

public import AndersonEdge.Decay.Corr
public import AndersonEdge.Period.Radius
public import AndersonEdge.Plane.Transfer

/-!
# Whole states on the plane

The transfer of a condition on the whole state from tori of growing side to the plane, §6.1
[ext:5.1]. The condition is a Lipschitz function of the state in `ℓ²`, so that open conditions pass,
and the mass of the states on tori must not escape to infinity. No eigenvalue is followed through a
change of the volume.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- Tightness of the states on tori with energy in `G`, seen from the origin, uniformly in the side,
for every bounded Borel set of energies, §6.1 [ext:5.1]. -/
def ToriTight (M : ℝ) (G : Set ℝ) : Prop :=
  ∀ J ⊆ G, MeasurableSet J → Bornology.IsBounded J →
    Tendsto (fun R : ℕ => limsup (fun l : ℕ => ∫⁻ V, torusSum M J
      (fun _ (ψ : Site (l + 1) → ℂ) => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)) V
        ∂noiseLaw (l + 1)) atTop) atTop (𝓝 0)

/-- A mark of the whole state for the passage to the plane in §6.1 [ext:5.1]: with values in
`[0, 1]`, invariant under phases, and Lipschitz in `ℓ²`. -/
structure WholeMark (F : (Plane → ℂ) → ℝ) : Prop where
  /-- Measurability. -/
  meas : Measurable F
  /-- The range. -/
  mem : ∀ ψ, 0 ≤ F ψ ∧ F ψ ≤ 1
  /-- Invariance under phases. -/
  smul : ∀ (c : ℂ) ψ, ‖c‖ = 1 → F (c • ψ) = F ψ
  /-- The Lipschitz bound. -/
  lipschitz : ∃ C : ℝ, ∀ ψ φ, Memℓp ψ 2 → Memℓp φ 2 →
    |F ψ - F φ| ≤ C * Real.sqrt (mass fun x => ψ x - φ x)

/-! ### Sums over the states of a torus -/

/-- The sum over the states of a torus is monotone in the weight of the unit states. -/
private theorem states_mono {l : ℕ} [NeZero l] {M : ℝ} {J : Set ℝ}
    {g g' : ℝ → (Site l → ℂ) → ℝ≥0∞} (h : ∀ e ψ, ∑ y, ‖ψ y‖ ^ 2 = 1 → g e ψ ≤ g' e ψ)
    (V : Site l → ℝ) : torusSum M J g V ≤ torusSum M J g' V :=
  tsum_le_tsum fun e => iSup_mono fun ψ => iSup_mono fun hψ => h e ψ hψ.2.2

/-- The sum over the states of a torus is subadditive in the weight. -/
private theorem states_add {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ)
    (g g' : ℝ → (Site l → ℂ) → ℝ≥0∞) (V : Site l → ℝ) :
    torusSum M J (fun e ψ => g e ψ + g' e ψ) V ≤ torusSum M J g V + torusSum M J g' V := by
  rw [torusSum, torusSum, torusSum, ← tsum_add]
  exact tsum_le_tsum fun e => iSup₂_le fun ψ hψ =>
    add_le_add (le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M V e ψ) => g e ψ) ψ hψ)
      (le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M V e ψ) => g' e ψ) ψ hψ)

/-- The sum over the states of a torus is subadditive in the weight, for finite sums. -/
private theorem states_sum {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ) {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → (Site l → ℂ) → ℝ≥0∞) (V : Site l → ℝ) :
    torusSum M J (fun e ψ => ∑ i ∈ s, g i e ψ) V ≤ ∑ i ∈ s, torusSum M J (g i) V := by
  simp only [torusSum]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact tsum_le_tsum fun e => iSup₂_le fun ψ hψ => Finset.sum_le_sum fun i _ =>
    le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M V e ψ) => g i e ψ) ψ hψ

/-- A constant factor of the weight comes out of the sum over the states of a torus. -/
private theorem states_const {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ) (c : ℝ≥0∞)
    (g : ℝ → (Site l → ℂ) → ℝ≥0∞) (V : Site l → ℝ) :
    torusSum M J (fun e ψ => c * g e ψ) V = c * torusSum M J g V := by
  simp only [torusSum]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun e => by simp only [ENNReal.mul_iSup]

/-- The modulus in the extended half line does not depend on the phase. -/
private theorem states_enorm {ι : Type*} {c : ℂ} (hc : ‖c‖ = 1) (ψ : ι → ℂ) (x : ι) :
    ‖(c • ψ) x‖ₑ = ‖ψ x‖ₑ := by
  rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, ← ofReal_norm c, hc, ENNReal.ofReal_one, one_mul]

/-- On a torus `ν(J)` of (2.4) [eq:intensity] is the mean mass of the states at the origin. -/
private theorem states_total {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) {l : ℕ}
    [NeZero l] : ∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) => ‖ψ 0‖ₑ ^ 2) V ∂noiseLaw l =
      (Space.torus l (NeZero.pos l)).total M J fun _ => 1 := by
  have h := lintegral_torusSum_site (l := l) hM hJ (g := fun _ _ => 1) measurable_const
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) 0
  simp only [mul_one] at h
  exact h

/-- The tail of a torus state does not depend on the phase. -/
private theorem states_tail_smul {l : ℕ} [NeZero l] (R : ℕ) (ψ : Site l → ℂ) {c : ℂ}
    (hc : ‖c‖ = 1) : torusTail R (c • ψ) = torusTail R ψ := by
  simp only [torusTail, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

/-- The sum over the states of the mass at the origin times the tail is a.e. measurable. -/
private theorem states_tail_meas {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) {l : ℕ}
    [NeZero l] (R : ℕ) : AEMeasurable (torusSum M J fun _ (ψ : Site l → ℂ) =>
      ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)) (noiseLaw l) := by
  refine aemeasurable_torusSum hM hJ (Measurable.mul (by fun_prop) (Measurable.ennreal_ofReal ?_))
    fun e ψ c hc => by rw [states_enorm hc, states_tail_smul R ψ hc]
  unfold torusTail
  refine Finset.measurable_sum _ fun y _ => ?_
  split_ifs
  · fun_prop
  · exact measurable_const

/-- The values of a unit torus state are at most one. -/
private theorem states_le_one {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (h : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (y : Site l) : ‖ψ y‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  have h1 := Finset.single_le_sum (f := fun y => ‖ψ y‖ ^ 2) (fun y _ => sq_nonneg _)
    (Finset.mem_univ y)
  rw [h] at h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1

/-! ### Representatives of the sites -/

/-- The least representative of a site of the torus. -/
def states_rep {l : ℕ} (y : Site l) : Plane := (y.1.valMinAbs, y.2.valMinAbs)

/-- Different sites have different representatives. -/
private theorem states_rep_inj {l : ℕ} : Function.Injective (states_rep (l := l)) := fun _ _ h =>
  Prod.ext (ZMod.injective_valMinAbs (congrArg Prod.fst h))
    (ZMod.injective_valMinAbs (congrArg Prod.snd h))

/-- The periodic distance is the modulus of the least representative of the difference. -/
private theorem states_cyclic {l : ℕ} [NeZero l] (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The representative of a site has the same distance to the origin. -/
private theorem states_rep_dist {l : ℕ} [NeZero l] (y : Site l) :
    planeDist (states_rep y) 0 = torusDist y 0 := by
  simp only [planeDist, torusDist, states_cyclic, states_rep, Prod.fst_zero, Prod.snd_zero,
    sub_zero]

/-- The distance on the torus is symmetric. -/
private theorem states_symm {l : ℕ} [NeZero l] (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The distance on the plane is symmetric. -/
private theorem states_plane_symm (x y : Plane) : planeDist x y = planeDist y x := by
  simp only [planeDist]
  omega

/-- The centred lift at the representative of a site is the value at the site. -/
private theorem states_lift_rep {l : ℕ} [NeZero l] (ψ : Site l → ℂ) (y : Site l) :
    torusLift 1 0 ψ (states_rep y) = ψ y := by
  have h1 := ((ZMod.valMinAbs_spec y.1 _).1 rfl)
  have h2 := ((ZMod.valMinAbs_spec y.2 _).1 rfl)
  have hs : stagger 1 (states_rep y) = 1 := ite_eq_right fun h => by norm_num at h
  have hw : (-(l : ℤ) < 2 * (states_rep y).1 ∧ 2 * (states_rep y).1 ≤ l) ∧
      -(l : ℤ) < 2 * (states_rep y).2 ∧ 2 * (states_rep y).2 ≤ l := by
    have h3 := h1.2
    have h4 := h2.2
    simp only [Set.mem_Ioc] at h3 h4
    simp only [states_rep]
    omega
  rw [torusLift, ite_eq_left hw, hs, one_mul, zero_add]
  exact congrArg ψ (Prod.ext h1.1.symm h2.1.symm)

/-- A site of the window of the centred lift is the representative of its class. -/
private theorem states_window {l : ℕ} [NeZero l] (x : Plane)
    (h : (-(l : ℤ) < 2 * x.1 ∧ 2 * x.1 ≤ l) ∧ -(l : ℤ) < 2 * x.2 ∧ 2 * x.2 ≤ l) :
    states_rep (((x.1 : ZMod l), (x.2 : ZMod l)) : Site l) = x :=
  Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩)
    ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩)

/-- The lift vanishes at the sites that are not representatives. -/
private theorem states_lift_zero {l : ℕ} [NeZero l] (ψ : Site l → ℂ) {x : Plane}
    (h : x ∉ Set.range (states_rep (l := l))) : torusLift 1 0 ψ x = 0 :=
  ite_eq_right fun hw => h ⟨_, states_window x hw⟩

/-- Weighted sums over the plane of the masses of the centred lift are sums over the torus. -/
private theorem states_lift_sum {l : ℕ} [NeZero l] (ψ : Site l → ℂ) (w : Plane → ℝ) :
    Summable (fun x => w x * ‖torusLift 1 0 ψ x‖ ^ 2) ∧
      ∑' x, w x * ‖torusLift 1 0 ψ x‖ ^ 2 = ∑ y : Site l, w (states_rep y) * ‖ψ y‖ ^ 2 := by
  have h0 : ∀ x ∉ Set.range (states_rep (l := l)), w x * ‖torusLift 1 0 ψ x‖ ^ 2 = 0 := by
    intro x hx
    rw [states_lift_zero ψ hx]
    simp
  refine ⟨(states_rep_inj.summable_iff h0).1 Summable.of_finite, ?_⟩
  rw [← states_rep_inj.tsum_eq (Function.support_subset_iff'.2 h0), tsum_fintype]
  simp only [states_lift_rep]

/-- The centred lift of a unit torus state is a unit vector. -/
private theorem states_lift_unit {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (h : ∑ y, ‖ψ y‖ ^ 2 = 1) :
    IsUnitVec (torusLift 1 0 ψ) := by
  have h1 := states_lift_sum ψ fun _ => 1
  simp only [one_mul] at h1
  refine ⟨memℓp_gen ?_, h1.2.trans h⟩
  simpa using h1.1

/-! ### Tightness -/

/-- The sum over the distant sites of a summable function of the distance tends to zero. -/
private theorem states_far {f : ℕ → ℝ≥0∞} (hf : ∑' y : Plane, f (planeDist 0 y) ≠ ∞) :
    Tendsto (fun R : ℕ => ∑' y : Plane, if R < planeDist 0 y then f (planeDist 0 y) else 0) atTop
      (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := (Measure.count : Measure Plane))
    (F := fun (R : ℕ) y => if R < planeDist 0 y then f (planeDist 0 y) else 0) (f := fun _ => 0)
    (fun y => f (planeDist 0 y)) (fun _ => Measurable.of_discrete)
    (fun R => Eventually.of_forall fun y => by dsimp only; split_ifs <;> simp)
    (by rwa [lintegral_count])
    (Eventually.of_forall fun y => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (planeDist 0 y)] with R hR
      rw [ite_eq_right (not_lt.2 hR)]))
  simpa only [lintegral_count, tsum_zero] using h

/-- The mean of the mass at the origin times the tail, from a bound of the pairs of sites. -/
private theorem states_pairs {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) {l : ℕ}
    [NeZero l] {f : ℕ → ℝ≥0∞} (h : ∀ y : Site l,
      ∫⁻ V, torusSum M J (fun _ ψ => ‖ψ 0‖ₑ * ‖ψ y‖ₑ) V ∂noiseLaw l ≤ f (torusDist 0 y)) (R : ℕ) :
    ∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) =>
      ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)) V ∂noiseLaw l ≤
        ∑' y : Plane, if R < planeDist 0 y then f (planeDist 0 y) else 0 := by
  classical
  set s : Finset (Site l) := Finset.univ.filter fun y => R < torusDist y 0 with hs
  have hpt : ∀ (e : ℝ) (ψ : Site l → ℂ), ∑ y, ‖ψ y‖ ^ 2 = 1 →
      ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ) ≤ ∑ y ∈ s, ‖ψ 0‖ₑ * ‖ψ y‖ₑ := by
    intro _ ψ hψ
    rw [torusTail, ← Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, sq, sq]
    exact mul_le_mul' (mul_le_of_le_one_left' (states_le_one hψ 0))
      (mul_le_of_le_one_left' (states_le_one hψ y))
  have hm : ∀ y : Site l, AEMeasurable (torusSum M J fun _ (ψ : Site l → ℂ) =>
      ‖ψ 0‖ₑ * ‖ψ y‖ₑ) (noiseLaw l) := fun y =>
    aemeasurable_torusSum hM hJ (by fun_prop) fun e ψ c hc => by
      rw [states_enorm hc, states_enorm hc]
  calc _ ≤ ∫⁻ V, ∑ y ∈ s, torusSum M J (fun _ (ψ : Site l → ℂ) => ‖ψ 0‖ₑ * ‖ψ y‖ₑ) V
        ∂noiseLaw l := lintegral_mono fun V => (states_mono hpt V).trans (states_sum M J s _ V)
    _ = ∑ y ∈ s, ∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) => ‖ψ 0‖ₑ * ‖ψ y‖ₑ) V
        ∂noiseLaw l := lintegral_finsetSum' _ fun y _ => hm y
    _ ≤ ∑ y ∈ s, f (torusDist 0 y) := Finset.sum_le_sum fun y _ => h y
    _ = ∑' y : Site l, if R < planeDist 0 (states_rep y) then f (planeDist 0 (states_rep y))
          else 0 := by
        rw [tsum_fintype, hs, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [states_plane_symm, states_rep_dist, states_symm 0 y]
    _ ≤ _ := tsum_comp_le_tsum_of_injective states_rep_inj
        fun y => if R < planeDist 0 y then f (planeDist 0 y) else 0

/-- The value at a site is at most the norm on a ball about the site. -/
private theorem states_site_block {l : ℕ} [NeZero l] (ψ : Site l → ℂ) (x : Site l) (R : ℕ) :
    ‖ψ x‖ ≤ torusBlock ψ x R := by
  refine Real.le_sqrt_of_sq_le ?_
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y : Site l =>
    if torusDist y x ≤ R then ‖ψ y‖ ^ 2 else 0) (fun y _ => by positivity) (Finset.mem_univ x))
  simp [torusDist, cyclicDist]

/-- Tightness from a summable bound of the pairs of sites on all large tori, §6.1 [ext:5.1]. The
bound is (4.2) [fmm:corr] in the exterior region and (10.3) [disp:two-cuts:3] in the inward
region. -/
theorem tight_of_pairs {M : ℝ} (hM : 0 < M) {G : Set ℝ}
    (h : ∀ J ⊆ G, MeasurableSet J → Bornology.IsBounded J → ∃ f : ℕ → ℝ≥0∞,
      ∑' y : Plane, f (planeDist 0 y) ≠ ∞ ∧ ∃ l₀ : ℕ, ∀ (l : ℕ) [NeZero l], l₀ ≤ l →
        ∀ y : Site l, ∫⁻ V, torusSum M J (fun _ ψ => ‖ψ 0‖ₑ * ‖ψ y‖ₑ) V ∂noiseLaw l ≤
          f (torusDist 0 y)) : ToriTight M G := by
  intro J hJG hJ hb
  obtain ⟨f, hf, l₀, hl⟩ := h J hJG hJ hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (states_far hf)
    (fun _ => bot_le) fun R => limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop l₀] with l hll
  exact states_pairs hM hJ (hl (l + 1) (hll.trans l.le_succ)) R

/-- Tightness in the exterior region, from (4.2) [fmm:corr]. -/
theorem tori_tight {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ lam s : ℝ, 0 < lam → s₀ ≤ s →
    lam * Real.sqrt s ≤ 1 → ∀ sg, IsEdgeSign sg →
      ToriTight (invDisorder lam) {E | τ₀ * (lam ^ 2 * s) < sg * E - shiftedEdge lam} := by
  obtain ⟨s₀, c, C, hs₀, hc, hC, h⟩ := corr_torus hτ₀
  obtain ⟨C', -, hsum⟩ := exp_far_sum
  refine ⟨s₀, hs₀, fun lam s hlam hs hh sg hsg => ?_⟩
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  have hs1 : 0 < s := by linarith
  have hh0 : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 hs1)
  have hL : (0 : ℝ) < scaleLen lam s := Nat.cast_pos.2 (Nat.ceil_pos.2 (one_div_pos.2 hh0))
  refine tight_of_pairs hM fun J hJG hJ hb =>
    ⟨fun d => ENNReal.ofReal (C * (1 + s) ^ C * (scaleLen lam s : ℝ) ^ 2) * volume J *
      ENNReal.ofReal (Real.exp (-(c / scaleLen lam s * d))), ?_, 500 * scaleLen lam s,
        fun l _ hl y => ?_⟩
  · rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.measure_lt_top.ne) ?_
    have h1 := (hsum (c / scaleLen lam s) (-1) (div_pos hc hL)).1
    simp only [show ∀ y : Plane, (-1 : ℝ) < planeDist 0 y from fun y => by
      linarith [(Nat.cast_nonneg (planeDist 0 y) : (0 : ℝ) ≤ _)], ite_true] at h1
    exact (h1.trans_lt ENNReal.ofReal_lt_top).ne
  · refine le_trans (lintegral_mono fun V => states_mono (fun e ψ _ => ?_) V)
      ((h lam s hlam hs hh sg hsg J hJ (fun E hE => (hJG hE).le) l hl 0 y).trans_eq ?_)
    · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul (states_site_block _ _ _)
        (states_site_block _ _ _) (norm_nonneg _) (Real.sqrt_nonneg _))
    · dsimp only
      rw [mul_right_comm (ENNReal.ofReal _) (volume J), ← ENNReal.ofReal_mul (by positivity)]
      congr 4
      ring

/-! ### Restriction to a ball -/

/-- The ball of radius `R` about the origin of the plane, as a finite set. -/
def states_ball (R : ℕ) : Finset Plane :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

/-- Membership in the ball in terms of the distance. -/
private theorem states_mem_ball {R : ℕ} {x : Plane} : x ∈ states_ball R ↔ planeDist x 0 ≤ R := by
  simp only [states_ball, Finset.mem_product, Finset.mem_Icc, planeDist, Prod.fst_zero,
    Prod.snd_zero, sub_zero]
  omega

/-- The origin is in every ball. -/
private theorem states_zero_ball (R : ℕ) : (0 : Plane) ∈ states_ball R :=
  states_mem_ball.2 (by simp [planeDist])

/-- The restriction of a function on the plane to a ball about the origin, normalized,
for §6.1 [ext:5.1]. -/
def states_cut (R : ℕ) (ψ : Plane → ℂ) (x : Plane) : ℂ :=
  ((Real.sqrt (∑ y ∈ states_ball R, ‖ψ y‖ ^ 2))⁻¹ : ℂ) * if x ∈ states_ball R then ψ x else 0

/-- The squares of the values of a square-summable function are summable. -/
private theorem states_summable {ψ : Plane → ℂ} (h : Memℓp ψ 2) : Summable fun x => ‖ψ x‖ ^ 2 := by
  simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 h

/-- A function that vanishes outside a finite set is square-summable. -/
private theorem states_finite {ψ : Plane → ℂ} (s : Finset Plane) (h : ∀ x ∉ s, ψ x = 0) :
    Memℓp ψ 2 :=
  memℓp_gen (summable_of_ne_finset_zero (s := s) fun x hx => by simp [h x hx])

/-- The normalized restriction vanishes outside the ball. -/
private theorem states_cut_zero {R : ℕ} (ψ : Plane → ℂ) {x : Plane} (hx : x ∉ states_ball R) :
    states_cut R ψ x = 0 := by rw [states_cut, ite_eq_right hx, mul_zero]

/-- The normalized restriction is square-summable. -/
private theorem states_cut_mem (R : ℕ) (ψ : Plane → ℂ) : Memℓp (states_cut R ψ) 2 :=
  states_finite (states_ball R) fun _ hx => states_cut_zero ψ hx

/-- The normalized restriction depends on the values on the ball only. -/
private theorem states_cut_congr {R : ℕ} {ψ φ : Plane → ℂ} (h : ∀ x ∈ states_ball R, ψ x = φ x) :
    states_cut R ψ = states_cut R φ := by
  have h1 : ∑ y ∈ states_ball R, ‖ψ y‖ ^ 2 = ∑ y ∈ states_ball R, ‖φ y‖ ^ 2 :=
    Finset.sum_congr rfl fun y hy => by rw [h y hy]
  funext x
  rw [states_cut, states_cut, h1]
  split_ifs with hx
  · rw [h x hx]
  · rfl

/-- The mass on a ball about the origin is positive when the value at the origin is not zero. -/
private theorem states_ball_pos (R : ℕ) {ψ : Plane → ℂ} (h : ψ 0 ≠ 0) :
    0 < ∑ y ∈ states_ball R, ‖ψ y‖ ^ 2 :=
  Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨0, states_zero_ball R, pow_pos (norm_pos_iff.2 h) 2⟩

/-- The normalized restriction of `c ψ` is that of `ψ` times the phase of `c`. -/
private theorem states_cut_smul (R : ℕ) (c : ℂ) (ψ : Plane → ℂ) :
    states_cut R (c • ψ) = (((‖c‖ : ℝ) : ℂ)⁻¹ * c) • states_cut R ψ := by
  have h1 : Real.sqrt (∑ y ∈ states_ball R, ‖(c • ψ) y‖ ^ 2) =
      ‖c‖ * Real.sqrt (∑ y ∈ states_ball R, ‖ψ y‖ ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  funext x
  have h2 : ((((‖c‖ : ℝ) : ℂ)⁻¹ * c) • states_cut R ψ) x =
      (((‖c‖ : ℝ) : ℂ)⁻¹ * c) * states_cut R ψ x := rfl
  rw [h2, states_cut, h1, states_cut, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    rw [mul_inv]
    ring
  · simp

/-- The distance in `ℓ²` of a unit vector to its normalized restriction to a ball is at most
`√2` times the square root of the mass outside the ball, for §6.1 [ext:5.1]. -/
private theorem states_cut_dist (R : ℕ) {ψ : Plane → ℂ} (hψ : IsUnitVec ψ)
    (h : 0 < ∑ y ∈ states_ball R, ‖ψ y‖ ^ 2) :
    mass (fun x => states_cut R ψ x - ψ x) ≤ 2 * (1 - ∑ y ∈ states_ball R, ‖ψ y‖ ^ 2) := by
  have hs := states_summable hψ.1
  set m := ∑ y ∈ states_ball R, ‖ψ y‖ ^ 2 with hm
  have hm1 : m ≤ 1 := (hs.sum_le_tsum _ fun _ _ => sq_nonneg _).trans_eq hψ.2
  set r := Real.sqrt m with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 h
  have hrm : r ^ 2 = m := Real.sq_sqrt h.le
  have hr1 : r ≤ 1 := by nlinarith
  have hpt : ∀ x, ‖states_cut R ψ x - ψ x‖ ^ 2 = ‖ψ x‖ ^ 2 +
      if x ∈ states_ball R then ((r⁻¹ - 1) ^ 2 - 1) * ‖ψ x‖ ^ 2 else 0 := by
    intro x
    rw [states_cut]
    split_ifs with hx
    · have h1 : ((Real.sqrt (∑ y ∈ states_ball R, ‖ψ y‖ ^ 2))⁻¹ : ℂ) * ψ x - ψ x =
          ((r⁻¹ - 1 : ℝ) : ℂ) * ψ x := by
        rw [← hm, ← hr]
        push_cast
        ring
      rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    · rw [mul_zero, zero_sub, norm_neg, add_zero]
  have hf : ∀ x ∉ states_ball R, (if x ∈ states_ball R then
      ((r⁻¹ - 1) ^ 2 - 1) * ‖ψ x‖ ^ 2 else 0) = 0 := fun x hx => ite_eq_right hx
  rw [mass, tsum_congr hpt, hs.tsum_add (summable_of_ne_finset_zero hf), hψ.2,
    tsum_eq_sum hf, Finset.sum_congr rfl fun x hx => ite_eq_left hx, ← Finset.mul_sum, ← hm, ← hrm]
  have h2 : (r⁻¹ - 1) ^ 2 * r ^ 2 = (1 - r) ^ 2 := by
    field_simp
  nlinarith

/-- The Lipschitz constant of a mark can be taken nonnegative. -/
private theorem states_lipschitz {F : (Plane → ℂ) → ℝ} (hF : WholeMark F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ φ, Memℓp ψ 2 → Memℓp φ 2 →
      |F ψ - F φ| ≤ C * Real.sqrt (mass fun x => ψ x - φ x) := by
  obtain ⟨C, hC⟩ := hF.lipschitz
  exact ⟨max C 0, le_max_right _ _, fun ψ φ h1 h2 => (hC ψ φ h1 h2).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩

/-- The local mark of §6.1 [ext:5.1] made from a mark of the whole state: the mass at the origin
times the mark of the normalized restriction. -/
def states_local (F : (Plane → ℂ) → ℝ) (R : ℕ) (ψ : Plane → ℂ) : ℝ≥0∞ :=
  ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F (states_cut R ψ))

/-- The normalized restriction is Borel in the state. -/
private theorem states_cut_meas (R : ℕ) : Measurable (states_cut R) := by
  refine measurable_pi_iff.2 fun x => ?_
  unfold states_cut
  refine Measurable.mul (Measurable.inv (Complex.measurable_ofReal.comp (by fun_prop))) ?_
  split_ifs
  · fun_prop
  · exact measurable_const

/-- The mark of the normalized restriction is continuous where the state does not vanish at the
origin. -/
private theorem states_cut_continuous {F : (Plane → ℂ) → ℝ} (hF : WholeMark F) (R : ℕ)
    {ψ : Plane → ℂ} (h : ψ 0 ≠ 0) : ContinuousAt (fun φ => F (states_cut R φ)) ψ := by
  obtain ⟨C, -, hC⟩ := states_lipschitz hF
  have hx : ∀ x, ContinuousAt (fun φ : Plane → ℂ => states_cut R φ x) ψ := by
    intro x
    have h1 : ContinuousAt (fun φ : Plane → ℂ =>
        ((Real.sqrt (∑ y ∈ states_ball R, ‖φ y‖ ^ 2) : ℝ) : ℂ)) ψ :=
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_finsetSum _ fun y _ => (continuous_apply y).norm.pow 2))).continuousAt
    have h2 : ((Real.sqrt (∑ y ∈ states_ball R, ‖ψ y‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (states_ball_pos R h)).ne'
    unfold states_cut
    refine (h1.inv₀ h2).mul ?_
    split_ifs
    · exact (continuous_apply x).continuousAt
    · exact continuousAt_const
  have hmass : ∀ φ, mass (fun x => states_cut R φ x - states_cut R ψ x) =
      ∑ x ∈ states_ball R, ‖states_cut R φ x - states_cut R ψ x‖ ^ 2 := fun φ =>
    tsum_eq_sum fun x hx => by
      simp [states_cut_zero _ hx]
  have hlim : ContinuousAt (fun φ => C * Real.sqrt (∑ x ∈ states_ball R,
      ‖states_cut R φ x - states_cut R ψ x‖ ^ 2)) ψ :=
    continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
      (tendsto_finsetSum _ fun x _ => (((hx x).sub continuousAt_const).norm.pow 2)))
  have h0 : Tendsto (fun φ => C * Real.sqrt (∑ x ∈ states_ball R,
      ‖states_cut R φ x - states_cut R ψ x‖ ^ 2)) (𝓝 ψ) (𝓝 0) := by
    simpa using hlim.tendsto
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun φ => ?_) h0)
  rw [Real.norm_eq_abs, ← hmass]
  exact hC _ _ (states_cut_mem R φ) (states_cut_mem R ψ)

/-- The local mark is Borel in the state. -/
private theorem states_local_meas {F : (Plane → ℂ) → ℝ} (hF : WholeMark F) (R : ℕ) :
    Measurable (states_local F R) :=
  Measurable.mul (by fun_prop) (hF.meas.comp (states_cut_meas R)).ennreal_ofReal

/-- The mark made from the normalized restriction is a local mark. -/
private theorem states_local_mark {F : (Plane → ℂ) → ℝ} (hF : WholeMark F) (R : ℕ) :
    LocalMark (states_ball R) fun _ ψ => states_local F R ψ where
  meas := (states_local_meas hF R).comp measurable_snd
  congr _ _ ψ φ _ h := by
    rw [states_local, states_local, states_cut_congr h, h 0 (states_zero_ball R)]
  lsc _ ψ y hy := by
    have h0 : ψ 0 ≠ 0 := by
      intro h0
      simp [states_local, h0] at hy
    have h1 : ContinuousAt (fun φ : Plane → ℂ => states_local F R φ) ψ := by
      unfold states_local
      have h2 : Continuous fun φ : Plane → ℂ => ‖φ 0‖ₑ ^ 2 := by fun_prop
      refine ENNReal.Tendsto.mul h2.continuousAt (Or.inr ENNReal.ofReal_ne_top)
        (ENNReal.tendsto_ofReal (states_cut_continuous hF R h0)) (Or.inr ?_)
      exact ENNReal.pow_ne_top eNorm_ne_top
    exact h1.eventually (lt_mem_nhds hy)
  smul _ c ψ := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [states_local]
    have h0 := norm_pos_iff.2 hc
    have h1 : ‖((‖c‖ : ℝ) : ℂ)⁻¹ * c‖ = 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h0.ne']
    rw [states_local, states_local, states_cut_smul R c, hF.smul _ _ h1, Pi.smul_apply,
      smul_eq_mul, eNorm_mul, mul_pow, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_assoc]
  bound := ⟨1, fun _ ψ => by
    rw [ENNReal.coe_one, one_mul]
    refine le_trans (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (hF.mem _).2)) ?_
    exact Finset.single_le_sum (f := fun x => ‖ψ x‖ₑ ^ 2) (fun _ _ => bot_le) (states_zero_ball R)⟩

/-! ### The sum over the states of the plane -/

/-- The lower limit of a finite sum is at least the sum of the lower limits. -/
private theorem states_liminf_sum (s : Finset ℝ) (f : ℝ → ℕ → ℝ≥0∞) :
    ∑ e ∈ s, liminf (f e) atTop ≤ liminf (fun n => ∑ e ∈ s, f e n) atTop := by
  have h := lintegral_liminf_le (μ := (Measure.count : Measure s)) (u := atTop)
    (f := fun n (e : s) => f e n) fun _ => Measurable.of_discrete
  simp only [lintegral_count, tsum_fintype, Finset.univ_eq_attach] at h
  rw [Finset.sum_attach s fun e => liminf (f e) atTop] at h
  exact h.trans_eq (congrArg (fun u => liminf u atTop) (funext fun n =>
    Finset.sum_attach s fun e => f e n))

/-- Fatou's lemma for the mean of the sum over the states of the plane, §6.1 [ext:5.1]. -/
private theorem states_fatou {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {g : (Plane → ℂ) → ℝ≥0∞} {G : ℕ → (Plane → ℂ) → ℝ≥0∞} (hm : ∀ n, Measurable (G n))
    (hph : ∀ n ψ (c : ℂ), ‖c‖ = 1 → G n (c • ψ) = G n ψ)
    (h : ∀ ψ, IsUnitVec ψ → g ψ ≤ liminf (fun n => G n ψ) atTop) :
    ∫⁻ ω, planeSum M J (fun _ ψ => g ψ) ω ∂planeLaw ≤
      liminf (fun n => ∫⁻ ω, planeSum M J (fun _ ψ => G n ψ) ω ∂planeLaw) atTop := by
  refine le_trans (lintegral_mono fun ω => ?_) (lintegral_liminf_le' fun n =>
    planeSum_mark_aemeasurable hM hJ (m := fun _ _ ψ => G n ψ)
      ((hm n).comp (measurable_snd.comp measurable_snd)) fun _ _ ψ c hc => hph n ψ c hc)
  rw [planeSum, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans (Finset.sum_le_sum fun e _ => iSup₂_le fun ψ hψ => (h ψ hψ.2.2).trans
    (liminf_le_liminf (Eventually.of_forall fun n => le_iSup₂ (f := fun (ψ : Plane → ℂ)
      (_ : e ∈ J ∧ PlaneState M ω e ψ) => G n ψ) ψ hψ)))
    ((states_liminf_sum s fun e n => ⨆ (ψ : Plane → ℂ)
      (_ : e ∈ J ∧ PlaneState M ω e ψ), G n ψ).trans ?_)
  exact liminf_le_liminf (Eventually.of_forall fun n => sum_le_tsum s)

/-- On a unit vector of the plane the local marks converge to the mark of the whole state. -/
private theorem states_local_tendsto {F : (Plane → ℂ) → ℝ} (hF : WholeMark F) {ψ : Plane → ℂ}
    (hψ : IsUnitVec ψ) : Tendsto (fun R => states_local F R ψ) atTop
      (𝓝 (‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F ψ))) := by
  rcases eq_or_ne (ψ 0) 0 with h0 | h0
  · simp [states_local, h0]
  obtain ⟨C, hC0, hC⟩ := states_lipschitz hF
  have hs := states_summable hψ.1
  have hball : Tendsto states_ball atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab x hx => ?_) fun x =>
      ⟨planeDist x 0, states_mem_ball.2 le_rfl⟩
    exact states_mem_ball.2 ((states_mem_ball.1 hx).trans hab)
  have hm : Tendsto (fun R => ∑ y ∈ states_ball R, ‖ψ y‖ ^ 2) atTop (𝓝 1) := by
    have := hs.hasSum.comp hball
    rwa [hψ.2] at this
  have hlim : Tendsto (fun R => C * Real.sqrt (2 * (1 - ∑ y ∈ states_ball R, ‖ψ y‖ ^ 2))) atTop
      (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hm).const_mul 2 |>.sqrt.const_mul C
    simpa using this
  have h1 : Tendsto (fun R => F (states_cut R ψ)) atTop (𝓝 (F ψ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun R => ?_) hlim)
    rw [Real.norm_eq_abs]
    exact (hC _ _ (states_cut_mem R ψ) hψ.1).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (states_cut_dist R hψ (states_ball_pos R h0))) hC0)
  exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1)
    (Or.inr (ENNReal.pow_ne_top eNorm_ne_top))

/-! ### The comparison on a torus -/

/-- The mass of the centred lift on a ball about the origin is one minus the tail. -/
private theorem states_lift_ball {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (h : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (R : ℕ) : ∑ y ∈ states_ball R, ‖torusLift 1 0 ψ y‖ ^ 2 = 1 - torusTail R ψ := by
  have h1 := (states_lift_sum ψ fun x => if x ∈ states_ball R then 1 else 0).2
  rw [tsum_eq_sum (s := states_ball R) fun x hx => by rw [ite_eq_right hx, zero_mul],
    Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx, one_mul]] at h1
  rw [h1]
  conv_rhs => rw [← h, torusTail, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [states_mem_ball, states_rep_dist]
  split_ifs with h2 h3 h3
  · omega
  · ring
  · ring
  · omega

/-- On a ball of radius less than half of the side the periodic reading is the centred lift. -/
private theorem states_pull {l : ℕ} [NeZero l] (ψ : Site l → ℂ) {R : ℕ} (hR : 2 * R < l) :
    ∀ x ∈ states_ball R, pullOn ψ x = torusLift 1 0 ψ x := by
  intro x hx
  have h1 := states_mem_ball.1 hx
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at h1
  have h2 := states_lift_rep ψ (((x.1 : ZMod l), (x.2 : ZMod l)) : Site l)
  rw [states_window x (by omega)] at h2
  exact h2.symm

/-- The tail is nonnegative. -/
private theorem states_tail_nonneg {l : ℕ} [NeZero l] (R : ℕ) (ψ : Site l → ℂ) :
    0 ≤ torusTail R ψ :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- The local mark of a unit torus state is at most the mark of its centred lift, up to a small
constant and a multiple of the tail, §6.1 [ext:5.1]. -/
private theorem states_local_le {F : (Plane → ℂ) → ℝ} (hF : WholeMark F) {C θ : ℝ} (hC0 : 0 ≤ C)
    (hθ : 0 < θ) (hC : ∀ ψ φ, Memℓp ψ 2 → Memℓp φ 2 →
      |F ψ - F φ| ≤ C * Real.sqrt (mass fun x => ψ x - φ x))
    {l : ℕ} [NeZero l] {R : ℕ} (hR : 2 * R < l) {ψ : Site l → ℂ} (h : ∑ y, ‖ψ y‖ ^ 2 = 1) :
    states_local F R (pullOn ψ) ≤ ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F (torusLift 1 0 ψ)) +
      (ENNReal.ofReal (C * θ) * ‖ψ 0‖ₑ ^ 2 +
        ENNReal.ofReal (C / (2 * θ)) * (‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ))) := by
  have hz : pullOn ψ 0 = ψ 0 :=
    congrArg ψ (Prod.ext (Int.cast_zero (R := ZMod l)) (Int.cast_zero (R := ZMod l)))
  have hl0 : torusLift 1 0 ψ 0 = ψ 0 := by rw [← states_pull ψ hR 0 (states_zero_ball R), hz]
  rw [states_local, hz, states_cut_congr (states_pull ψ hR)]
  rcases eq_or_ne (ψ 0) 0 with h0 | h0
  · simp [h0]
  have ht := states_tail_nonneg R ψ
  have h1 := hC _ _ (states_cut_mem R (torusLift 1 0 ψ)) (states_lift_unit h).1
  have h2 := states_cut_dist R (states_lift_unit h) (states_ball_pos R (by rwa [hl0]))
  rw [states_lift_ball h, sub_sub_cancel] at h2
  have h3 : Real.sqrt (mass fun x => states_cut R (torusLift 1 0 ψ) x - torusLift 1 0 ψ x) ≤
      θ + torusTail R ψ / (2 * θ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h2.trans ?_⟩
    have h4 : (θ + torusTail R ψ / (2 * θ)) ^ 2 =
        2 * torusTail R ψ + (θ - torusTail R ψ / (2 * θ)) ^ 2 := by
      field_simp
      ring
    rw [h4]
    linarith [sq_nonneg (θ - torusTail R ψ / (2 * θ))]
  have h5 : F (states_cut R (torusLift 1 0 ψ)) ≤ F (torusLift 1 0 ψ) +
      (C * θ + C / (2 * θ) * torusTail R ψ) := by
    have h6 := (abs_le.1 (h1.trans (mul_le_mul_of_nonneg_left h3 hC0))).2
    have h7 : C * (θ + torusTail R ψ / (2 * θ)) = C * θ + C / (2 * θ) * torusTail R ψ := by ring
    linarith
  calc _ ≤ ‖ψ 0‖ₑ ^ 2 * (ENNReal.ofReal (F (torusLift 1 0 ψ)) + (ENNReal.ofReal (C * θ) +
        ENNReal.ofReal (C / (2 * θ)) * ENNReal.ofReal (torusTail R ψ))) := by
        refine mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (hF.mem _).1 (by positivity)]
        exact ENNReal.ofReal_le_ofReal h5
    _ = _ := by ring

/-- Tightness at one set of energies: for a large radius the mean of the tail is small on all large
tori. -/
private theorem states_tight {M : ℝ} {G : Set ℝ} (ht : ToriTight M G) {J : Set ℝ} (hJG : J ⊆ G)
    (hJ : MeasurableSet J) (hb : Bornology.IsBounded J) {κ : ℝ≥0∞} (hκ : 0 < κ) :
    ∃ R₁ : ℕ, ∀ R ≥ R₁, ∀ᶠ l : ℕ in atTop, ∫⁻ V, torusSum M J (fun _ (ψ : Site (l + 1) → ℂ) =>
      ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)) V ∂noiseLaw (l + 1) < κ := by
  obtain ⟨R₁, h⟩ := eventually_atTop.1 ((ht J hJG hJ hb).eventually (gt_mem_nhds hκ))
  exact ⟨R₁, fun R hR => eventually_lt_of_limsup_lt (h R hR)⟩

/-- The mean over a torus of a bound by three terms, §6.1 [ext:5.1]. -/
private theorem states_split {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) {l : ℕ}
    [NeZero l] {R : ℕ} {g g' : (Site l → ℂ) → ℝ≥0∞} {a b : ℝ≥0∞}
    (h : ∀ ψ : Site l → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 → g ψ ≤ g' ψ + (a * ‖ψ 0‖ₑ ^ 2 +
      b * (‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)))) :
    ∫⁻ V, torusSum M J (fun _ ψ => g ψ) V ∂noiseLaw l ≤
      ∫⁻ V, torusSum M J (fun _ ψ => g' ψ) V ∂noiseLaw l + (a +
        b * ∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) =>
          ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)) V ∂noiseLaw l) := by
  have hm1 : AEMeasurable (torusSum M J fun _ (ψ : Site l → ℂ) => ‖ψ 0‖ₑ ^ 2) (noiseLaw l) :=
    aemeasurable_torusSum hM hJ (by fun_prop) fun _ ψ c hc => by rw [states_enorm hc]
  have hm2 := states_tail_meas hM hJ (l := l) R
  calc _ ≤ ∫⁻ V, (torusSum M J (fun _ ψ => g' ψ) V +
        (a * torusSum M J (fun _ (ψ : Site l → ℂ) => ‖ψ 0‖ₑ ^ 2) V +
          b * torusSum M J (fun _ (ψ : Site l → ℂ) =>
            ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)) V)) ∂noiseLaw l := by
        refine lintegral_mono fun V => (states_mono (fun _ ψ hψ => h ψ hψ) V).trans ?_
        refine (states_add M J (fun _ ψ => g' ψ) _ V).trans (add_le_add le_rfl ?_)
        refine (states_add M J (fun _ (ψ : Site l → ℂ) => a * ‖ψ 0‖ₑ ^ 2) _ V).trans_eq ?_
        rw [states_const, states_const]
    _ = _ := by
        have h3 : AEMeasurable (fun V => a * torusSum M J (fun _ (ψ : Site l → ℂ) =>
            ‖ψ 0‖ₑ ^ 2) V + b * torusSum M J (fun _ (ψ : Site l → ℂ) =>
              ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (torusTail R ψ)) V) (noiseLaw l) :=
          (hm1.const_mul a).add (hm2.const_mul b)
        rw [lintegral_add_right' _ h3, lintegral_add_right' _ (hm2.const_mul b),
          lintegral_const_mul'' _ hm1, lintegral_const_mul'' _ hm2]
    _ ≤ _ := by
        refine add_le_add le_rfl (add_le_add (mul_le_of_le_one_right' ?_) le_rfl)
        rw [states_total hM hJ]
        exact Space.total_le_one _ _ _

/-- The transfer of a mark of the whole state, §6.1 [ext:5.1]: on a bounded open set of energies the
mean on the plane is at most the lower limit of the means on tori, where the mark is evaluated at
the lift centred at the origin. -/
theorem whole_mark_le_liminf {M : ℝ} (hM : 0 < M) {G : Set ℝ} (ht : ToriTight M G) {I : Set ℝ}
    (hI : IsOpen I) (hIG : I ⊆ G) (hIb : Bornology.IsBounded I) {F : (Plane → ℂ) → ℝ}
    (hF : WholeMark F) :
    ∫⁻ ω, planeSum M I (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F ψ)) ω ∂planeLaw ≤
      liminf (fun l : ℕ => ∫⁻ V, torusSum M I (fun _ (ψ : Site (l + 1) → ℂ) =>
        ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F (torusLift 1 0 ψ))) V ∂noiseLaw (l + 1)) atTop := by
  obtain ⟨C, hC0, hC⟩ := states_lipschitz hF
  set A := liminf (fun l : ℕ => ∫⁻ V, torusSum M I (fun _ (ψ : Site (l + 1) → ℂ) =>
    ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F (torusLift 1 0 ψ))) V ∂noiseLaw (l + 1)) atTop with hA
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε0 : (0 : ℝ) < ε := hε
  -- the two small constants
  set θ : ℝ := ε / (2 * (C + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  set κ : ℝ := ε * θ / (C + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hsmall : C * θ + C / (2 * θ) * κ ≤ ε := by
    have h1 : C * θ ≤ ε / 2 := by
      rw [hθ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h2 : C / (2 * θ) * κ ≤ ε / 2 := by
      have h3 : C / (2 * θ) * κ = C * ε / (2 * (C + 1)) := by
        rw [hκ]
        field_simp
      rw [h3, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith
  obtain ⟨R₁, hR₁⟩ := states_tight ht hIG hI.measurableSet hIb (ENNReal.ofReal_pos.2 hκ0)
  -- the bound for one large radius
  have hone : ∀ R ≥ R₁, ∫⁻ ω, planeSum M I (fun _ ψ => states_local F R ψ) ω ∂planeLaw ≤
      A + ε := by
    intro R hR
    refine (local_mark_le_liminf hM hI (states_local_mark hF R)).trans ?_
    rw [hA, ← liminf_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
    refine liminf_le_liminf ?_
    filter_upwards [hR₁ R hR, eventually_ge_atTop (2 * R)] with l h1 h2
    refine (states_split hM hI.measurableSet (R := R) fun ψ hψ =>
      states_local_le hF hC0 hθ0 hC (by omega) hψ).trans (add_le_add le_rfl ?_)
    refine (add_le_add le_rfl (mul_le_mul_right h1.le _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hsmall
  refine (states_fatou hM hI.measurableSet (G := fun R ψ => states_local F R ψ)
    (fun R => states_local_meas hF R) (fun R ψ c hc => ?_)
    fun ψ hψ => (states_local_tendsto hF hψ).liminf_eq.ge).trans ?_
  · have := (states_local_mark hF R).smul (fun _ => 0) c ψ
    simpa [hc] using this
  · refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
    obtain ⟨R, h1, h2⟩ := (hc.and (eventually_ge_atTop R₁)).exists
    exact h1.trans (hone R h2)

/-! ### The unmarked intensity of an interval -/

/-- On a torus `∫_J w dν` is monotone in the set and in the weight. -/
private theorem states_total_mono {l : ℕ} (hl : 0 < l) (M : ℝ) {J J' : Set ℝ} (hJ : J ⊆ J')
    {w w' : ℝ → ℝ≥0∞} (h : ∀ e ∈ J, w e ≤ w' e) :
    (Space.torus l hl).total M J w ≤ (Space.torus l hl).total M J' w' := by
  have : NeZero l := ⟨hl.ne'⟩
  refine ENNReal.div_le_div_right (lintegral_mono fun V => tsum_le_tsum fun e =>
    iSup₂_le fun ψ hψ => (h e hψ.1).trans ?_) _
  exact le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J' ∧ TorusState M V e ψ) => w' e) ψ
    ⟨hJ hψ.1, hψ.2⟩

/-- The intensity of an interval on large tori is at most that on the plane, up to a small constant;
the end points carry no mass, §6.1 [ext:5.1]. -/
private theorem states_total_le {M : ℝ} (hM : 0 < M) (a b : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, (Space.torus (l + 1) l.succ_pos).total M (Set.Ioo a b) (fun _ => 1) ≤
      (Space.plane.total M (Set.Ioo a b) fun _ => 1) + δ := by
  obtain ⟨ρ, hρm, -, hρ⟩ := Space.exists_density Space.plane hM
  set μ : Measure ℝ := volume.withDensity ρ with hμ
  have hset : ∀ A, MeasurableSet A → μ A = Space.plane.total M A fun _ => 1 := fun A hA => by
    rw [hρ A _ hA measurable_const, hμ, withDensity_apply _ hA]
    simp only [one_mul]
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [hset _ .univ]; exact (Space.total_le_one _ _ _).trans_lt ENNReal.one_lt_top⟩
  have hends : μ (Set.Icc a b) = μ (Set.Ioo a b) := by
    rw [hμ, withDensity_apply _ measurableSet_Icc, withDensity_apply _ measurableSet_Ioo]
    exact (setLIntegral_congr Ioo_ae_eq_Icc).symm
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hlim := tendsto_lintegral_thickenedIndicator_of_isClosed μ (isClosed_Icc (a := a) (b := b))
    hpos tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds
    (ENNReal.lt_add_right (measure_ne_top μ _) hδ.ne'))).exists
  set φ := thickenedIndicator (hpos n) (Set.Icc a b) with hφ
  have hplane : (Space.plane.total M Set.univ fun e => φ e) = ∫⁻ e, φ e ∂μ := by
    rw [hρ _ _ .univ (by fun_prop), Measure.restrict_univ, hμ,
      lintegral_withDensity_eq_lintegral_mul _ hρm (by fun_prop)]
    exact lintegral_congr fun e => mul_comm _ _
  rw [← hplane, hends, hset _ measurableSet_Ioo] at hn
  filter_upwards [(total_tendsto hM φ).eventually (gt_mem_nhds hn)] with l hl
  refine le_trans (states_total_mono l.succ_pos M (Set.subset_univ _) fun e he => ?_) hl.le
  rw [hφ, thickenedIndicator_one (hpos n) _ (Set.Ioo_subset_Icc_self he), ENNReal.coe_one]

/-- The transfer of a ratio, §6.1 [ext:5.1]: if the marks `N` on tori have ratio at most `q` on all
Borel subsets of an open set `G`, and the mark `F` of the centred lift is at most `N`, up to `ε`,
for states with little mass far from the origin, then `F` has ratio at most `q` on the plane, for
all Borel subsets of `G`. -/
theorem whole_mark_le {M : ℝ} (hM : 0 < M) {G : Set ℝ} (hG : IsOpen G) (ht : ToriTight M G)
    {F : (Plane → ℂ) → ℝ} (hF : WholeMark F) {N : ∀ (l : ℕ) [NeZero l], (Site l → ℂ) → ℝ≥0∞}
    (hN : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ R : ℕ, ∃ l₀ : ℕ, ∀ (l : ℕ) [NeZero l], l₀ ≤ l →
      ∀ ψ : Site l → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 → torusTail R ψ ≤ η →
        ENNReal.ofReal (F (torusLift 1 0 ψ)) ≤ N l ψ + ENNReal.ofReal ε)
    {q : ℝ≥0∞} (hq : q ≠ ∞) (l₀ : ℕ) (h : ∀ (l : ℕ) [NeZero l], l₀ ≤ l → ∀ J ⊆ G, MeasurableSet J →
      ∫⁻ V, torusSum M J (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * N l ψ) V ∂noiseLaw l ≤
        q * (Space.torus l (NeZero.pos l)).total M J fun _ => 1) {J : Set ℝ} (hJG : J ⊆ G)
    (hJ : MeasurableSet J) :
    ∫⁻ ω, planeSum M J (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F ψ)) ω ∂planeLaw ≤
      q * Space.plane.total M J fun _ => 1 := by
  obtain ⟨Λ, hΛ⟩ := exists_planeMark_measure hM
    (m := fun _ _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (F ψ))
    (Measurable.mul (by fun_prop)
      (hF.meas.comp (measurable_snd.comp measurable_snd)).ennreal_ofReal)
    fun _ _ ψ c hc => by rw [states_enorm hc, hF.smul c ψ hc]
  obtain ⟨ρ, -, -, hρ⟩ := Space.exists_density Space.plane hM
  set μ : Measure ℝ := q • volume.withDensity ρ with hμd
  have hμ : ∀ A, MeasurableSet A → μ A = q * Space.plane.total M A fun _ => 1 := fun A hA => by
    rw [hρ A _ hA measurable_const, hμd, smul_apply, smul_eq_mul, withDensity_apply _ hA]
    simp only [one_mul]
  rw [← hΛ J hJ, ← hμ J hJ]
  refine measure_le_of_Ioo hG (fun K hK _ => ?_) (fun a b _ hab => ?_) hJG hJ
  · rw [hμ K hK.measurableSet]
    exact ENNReal.mul_ne_top hq
      ((Space.total_le_one _ _ _).trans_lt ENNReal.one_lt_top).ne
  rw [hΛ _ measurableSet_Ioo, hμ _ measurableSet_Ioo]
  set ν := Space.plane.total M (Set.Ioo a b) fun _ => 1 with hν
  have hIG : Set.Ioo a b ⊆ G := Set.Ioo_subset_Icc_self.trans hab
  have hlim : Tendsto (fun δ : ℝ => q * (ν + ENNReal.ofReal δ) + ENNReal.ofReal δ) (𝓝[>] 0)
      (𝓝 (q * ν)) := by
    have h0 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [ENNReal.ofReal_zero] at this
    have := (ENNReal.Tendsto.const_mul (tendsto_const_nhds (x := ν) |>.add h0) (Or.inr hq)).add h0
    rwa [add_zero, add_zero] at this
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : 0 < δ := hδ
  -- the constants, in the order `ε`, `η`, `R`, `l`
  obtain ⟨η, hη, hNη⟩ := hN (δ / 2) (half_pos hδ0)
  obtain ⟨R, hR⟩ := states_tight ht hIG measurableSet_Ioo (Metric.isBounded_Ioo a b)
    (κ := ENNReal.ofReal (δ / 2 * η)) (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨l₁, hl₁⟩ := hNη R
  refine (whole_mark_le_liminf hM ht isOpen_Ioo hIG (Metric.isBounded_Ioo a b) hF).trans
    (liminf_le_of_le (by isBoundedDefault) fun c hc => ?_)
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := (hc.and ((hR R le_rfl).and
    ((states_total_le hM a b (ENNReal.ofReal_pos.2 hδ0)).and
      ((eventually_ge_atTop l₀).and (eventually_ge_atTop l₁))))).exists
  refine h1.trans ((states_split hM measurableSet_Ioo (R := R)
    (g' := fun ψ => ‖ψ 0‖ₑ ^ 2 * N (l + 1) ψ) (a := ENNReal.ofReal (δ / 2))
      (b := ENNReal.ofReal (1 / η)) fun ψ hψ => ?_).trans (add_le_add ?_ ?_))
  · have ht0 := states_tail_nonneg R ψ
    have h6 : ENNReal.ofReal (F (torusLift 1 0 ψ)) ≤ N (l + 1) ψ + (ENNReal.ofReal (δ / 2) +
        ENNReal.ofReal (1 / η) * ENNReal.ofReal (torusTail R ψ)) := by
      by_cases h7 : torusTail R ψ ≤ η
      · exact (hl₁ (l + 1) (h5.trans l.le_succ) ψ hψ h7).trans
          (add_le_add le_rfl le_self_add)
      · refine le_trans ?_ (le_add_self.trans le_add_self)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((hF.mem _).2.trans ?_)
        rw [one_div, inv_mul_eq_div, one_le_div hη]
        exact (not_le.1 h7).le
    calc _ ≤ ‖ψ 0‖ₑ ^ 2 * (N (l + 1) ψ + (ENNReal.ofReal (δ / 2) +
          ENNReal.ofReal (1 / η) * ENNReal.ofReal (torusTail R ψ))) := mul_le_mul_right h6 _
      _ = _ := by ring
  · exact (h (l + 1) (h4.trans l.le_succ) _ hIG measurableSet_Ioo).trans (mul_le_mul_right h3 _)
  · refine (add_le_add le_rfl (mul_le_mul_right h2.le _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    congr 1
    field_simp
    ring

/-! ### Marks for the radius -/

/-- The ball of real radius `R` about `z` in the plane, as in (2.3) [eq:radius], as a finite set. -/
def states_near (R : ℝ) (z : Plane) : Finset Plane :=
  (Finset.Icc (z.1 - ⌊R⌋₊) (z.1 + ⌊R⌋₊) ×ˢ Finset.Icc (z.2 - ⌊R⌋₊) (z.2 + ⌊R⌋₊)).filter
    fun y => (planeDist y z : ℝ) ≤ R

/-- Membership in the ball in terms of the distance. -/
private theorem states_mem_near {R : ℝ} {z y : Plane} :
    y ∈ states_near R z ↔ (planeDist y z : ℝ) ≤ R := by
  refine Finset.mem_filter.trans (and_iff_right_of_imp fun h => ?_)
  have h1 : planeDist y z ≤ ⌊R⌋₊ := Nat.le_floor h
  simp only [planeDist] at h1
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

/-- The norm of a function on the ball of radius `R` about `z`. -/
def states_norm (R : ℝ) (z : Plane) (ψ : Plane → ℂ) : ℝ :=
  Real.sqrt (∑ y ∈ states_near R z, ‖ψ y‖ ^ 2)

/-- Continuous marks from below for the condition that the radius (2.3) [eq:radius] is larger than
`R`, for §6.1 [ext:5.1]: `inf_z min(1, n (2^{-1/2} - ‖1_{B(z,R)} ψ‖)₊)`. -/
def states_radius (R : ℝ) (n : ℕ) (ψ : Plane → ℂ) : ℝ :=
  ⨅ z : Plane, min 1 (max 0 (n * (Real.sqrt (1 / 2) - states_norm R z ψ)))

/-- The terms of the infimum are bounded below. -/
private theorem states_radius_bdd (R : ℝ) (n : ℕ) (ψ : Plane → ℂ) : BddBelow (Set.range
    fun z : Plane => min 1 (max 0 (n * (Real.sqrt (1 / 2) - states_norm R z ψ)))) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact le_min zero_le_one (le_max_left _ _)⟩

/-- The norm on a ball is Lipschitz in `ℓ²`. -/
private theorem states_norm_sub (R : ℝ) (z : Plane) {ψ φ : Plane → ℂ} (hψ : Memℓp ψ 2)
    (hφ : Memℓp φ 2) : |states_norm R z ψ - states_norm R z φ| ≤
      Real.sqrt (mass fun x => ψ x - φ x) := by
  have hn : ∀ χ : Plane → ℂ, ‖WithLp.toLp 2 fun y : states_near R z => χ y‖ =
      Real.sqrt (∑ y ∈ states_near R z, ‖χ y‖ ^ 2) := fun χ => by
    rw [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_coe_sort (states_near R z) fun y => ‖χ y‖ ^ 2)
  have h1 := abs_norm_sub_norm_le (WithLp.toLp 2 fun y : states_near R z => ψ y)
    (WithLp.toLp 2 fun y : states_near R z => φ y)
  rw [hn, hn, ← WithLp.toLp_sub] at h1
  refine h1.trans ((hn fun x => ψ x - φ x).trans_le (Real.sqrt_le_sqrt ?_))
  exact (states_summable (hψ.sub hφ)).sum_le_tsum _ fun _ _ => sq_nonneg _

/-- The marks for the radius are Lipschitz, one side. -/
private theorem states_radius_sub (R : ℝ) (n : ℕ) {ψ φ : Plane → ℂ} {D : ℝ}
    (h : ∀ z, |states_norm R z ψ - states_norm R z φ| ≤ D) :
    states_radius R n ψ ≤ states_radius R n φ + n * D := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun z => ?_
  rw [sub_le_iff_le_add]
  refine (ciInf_le (states_radius_bdd R n ψ) z).trans ?_
  have h1 := (abs_le.1 (h z)).1
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : n * (Real.sqrt (1 / 2) - states_norm R z ψ) ≤
      n * (Real.sqrt (1 / 2) - states_norm R z φ) + n * D := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hn
  have h3 : 0 ≤ n * D := mul_nonneg hn ((abs_nonneg _).trans (h z))
  rw [← min_add_add_right, ← max_add_add_right]
  exact min_le_min (by linarith) (max_le_max (by linarith) h2)

/-- The marks for the radius are marks of the whole state. -/
private theorem states_radius_mark (R : ℝ) (n : ℕ) : WholeMark (states_radius R n) where
  meas := by
    unfold states_radius states_norm
    exact Measurable.iInf fun z => by fun_prop
  mem ψ := ⟨le_ciInf fun z => le_min zero_le_one (le_max_left _ _),
    (ciInf_le (states_radius_bdd R n ψ) 0).trans (min_le_left _ _)⟩
  smul c ψ hc := by
    simp only [states_radius, states_norm, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
  lipschitz := ⟨n, fun ψ φ hψ hφ => by
    have h1 := states_radius_sub R n fun z => states_norm_sub R z hψ hφ
    have h2 := states_radius_sub R n (ψ := φ) (φ := ψ) fun z => by
      rw [abs_sub_comm]
      exact states_norm_sub R z hψ hφ
    rw [abs_sub_le_iff]
    constructor <;> linarith⟩

/-- The mass on a ball in the half-mass test (2.3) [eq:radius] is a finite sum. -/
private theorem states_near_tsum (R : ℝ) (z : Plane) (ψ : Plane → ℂ) :
    (∑' y, if (planeDist y z : ℝ) ≤ R then ‖ψ y‖ ^ 2 else 0) =
      ∑ y ∈ states_near R z, ‖ψ y‖ ^ 2 := by
  rw [tsum_eq_sum (s := states_near R z) fun y hy => ite_eq_right fun h => hy (states_mem_near.2 h)]
  exact Finset.sum_congr rfl fun y hy => ite_eq_left (states_mem_near.1 hy)

/-- If no ball of radius `R` carries half of the mass of a unit vector, then the masses of these
balls are bounded away from one half. -/
private theorem states_near_gap {R : ℝ} {ψ : Plane → ℂ} (hψ : IsUnitVec ψ)
    (h : ∀ z, ∑ y ∈ states_near R z, ‖ψ y‖ ^ 2 < 1 / 2) :
    ∃ c < (1 : ℝ) / 2, ∀ z, ∑ y ∈ states_near R z, ‖ψ y‖ ^ 2 ≤ c := by
  classical
  have hs := states_summable hψ.1
  obtain ⟨S, hS⟩ := (hs.hasSum.eventually_const_lt
    (show (3 : ℝ) / 4 < ∑' y, ‖ψ y‖ ^ 2 by rw [hψ.2]; norm_num)).exists
  set T : Finset Plane := insert 0 (S.biUnion (states_near R)) with hT
  obtain ⟨z₀, -, hz₀⟩ := T.exists_max_image (fun z => ∑ y ∈ states_near R z, ‖ψ y‖ ^ 2)
    ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨max (1 / 4) (∑ y ∈ states_near R z₀, ‖ψ y‖ ^ 2), max_lt (by norm_num) (h z₀),
    fun z => ?_⟩
  by_cases hz : z ∈ T
  · exact (hz₀ z hz).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    have hd : Disjoint (states_near R z) S := Finset.disjoint_left.2 fun y hy hyS =>
      hz (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨y, hyS, states_mem_near.2 (by
        rw [states_plane_symm]
        exact states_mem_near.1 hy)⟩))
    have h1 := hs.sum_le_tsum (states_near R z ∪ S) fun _ _ => sq_nonneg _
    rw [Finset.sum_union hd, hψ.2] at h1
    linarith

/-- On a unit vector of radius larger than `R` the marks for the radius are eventually one. -/
private theorem states_radius_one {R : ℝ} {ψ : Plane → ℂ} (hψ : IsUnitVec ψ)
    (h : R < planeRadius ψ) : ∀ᶠ n : ℕ in atTop, states_radius R n ψ = 1 := by
  have h1 : ∀ z, ∑ y ∈ states_near R z, ‖ψ y‖ ^ 2 < 1 / 2 := fun z => by
    by_contra hz
    exact (planeRadius_tests hψ R).2.1 h ⟨z, by rw [states_near_tsum]; exact not_lt.1 hz⟩
  obtain ⟨c, hc, hz⟩ := states_near_gap hψ h1
  have hκ : 0 < Real.sqrt (1 / 2) - Real.sqrt c :=
    sub_pos.2 (Real.sqrt_lt_sqrt ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hz 0)) hc)
  filter_upwards [eventually_ge_atTop ⌈1 / (Real.sqrt (1 / 2) - Real.sqrt c)⌉₊] with n hn
  have h2 : ∀ z : Plane,
      min 1 (max 0 (n * (Real.sqrt (1 / 2) - states_norm R z ψ))) = 1 := fun z => by
    refine min_eq_left (le_trans ?_ (le_max_right _ _))
    have h3 : 1 ≤ n * (Real.sqrt (1 / 2) - Real.sqrt c) :=
      (div_le_iff₀ hκ).1 (Nat.ceil_le.1 hn)
    have h4 : states_norm R z ψ ≤ Real.sqrt c := Real.sqrt_le_sqrt (hz z)
    exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) n.cast_nonneg)
  rw [states_radius, iInf_congr h2, ciInf_const]

/-- Three classes of residues at small distances have representatives at the same distances. -/
private theorem states_coord {l : ℕ} [NeZero l] (a b c : ZMod l) {r R : ℕ} (hl : 2 * R + 4 * r < l)
    (h1 : cyclicDist a c ≤ r) (h2 : cyclicDist b c ≤ r) (h3 : cyclicDist b 0 ≤ R) :
    (a.valMinAbs - (b.valMinAbs + (c - b).valMinAbs)).natAbs ≤ r := by
  rw [cyclicDist, min_comm, ← cyclicDist] at h2
  rw [states_cyclic] at h1 h2 h3
  rw [sub_zero] at h3
  have h4 : a.valMinAbs = b.valMinAbs + (c - b).valMinAbs + (a - c).valMinAbs := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, by constructor <;> omega⟩
    push_cast
    ring
  omega

/-- A ball with half of the mass of a unit torus state, whose mass is near the origin, is a ball in
the centred lift, so the marks for the radius vanish on the lift, §6.1 [ext:5.1]. -/
private theorem states_radius_lift {l : ℕ} [NeZero l] {R : ℝ} {R' : ℕ}
    (hl : 2 * R' + 4 * ⌊R⌋₊ < l) (n : ℕ) {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (ht : torusTail R' ψ ≤ 1 / 4) (hr : (torusRadius ψ : ℝ) ≤ R) :
    states_radius R n (torusLift 1 0 ψ) = 0 := by
  set r := torusRadius ψ with hrd
  have hrR : r ≤ ⌊R⌋₊ := Nat.le_floor hr
  have hne : {m : ℕ | halfMassWithin ψ m}.Nonempty := by
    refine ⟨l, 0, ?_⟩
    have hd : ∀ y : Site l, (torusDist y 0 : ℝ) ≤ (l : ℝ) := fun y =>
      Nat.cast_le.2 (max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
        ((min_le_left _ _).trans (ZMod.val_lt _).le))
    simp only [ite_eq_left (hd _), hψ]
    norm_num
  obtain ⟨z, hz⟩ : halfMassWithin ψ (r : ℝ) := Nat.sInf_mem hne
  simp only [Nat.cast_le] at hz
  -- the ball meets the ball of radius `R'` about the origin
  obtain ⟨y₀, h1, h2⟩ : ∃ y₀ : Site l, torusDist y₀ z ≤ r ∧ torusDist y₀ 0 ≤ R' := by
    by_contra hcon
    push Not at hcon
    have h3 : ∑ y, (if torusDist y z ≤ r then ‖ψ y‖ ^ 2 else 0) ≤ torusTail R' ψ := by
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h4 h5 h5
      · exact le_rfl
      · exact absurd (hcon y h4) h5
      · positivity
      · exact le_rfl
    linarith
  set z' : Plane := states_rep y₀ + states_rep (z - y₀) with hz'
  have hball : ∀ y : Site l, torusDist y z ≤ r → states_rep y ∈ states_near R z' := by
    intro y hy
    have h3 := max_le_iff.1 hy
    have h4 := max_le_iff.1 h1
    have h5 := max_le_iff.1 h2
    refine states_mem_near.2 (le_trans (Nat.cast_le.2 (max_le ?_ ?_)) hr)
    · exact states_coord y.1 y₀.1 z.1 (by omega) h3.1 h4.1 h5.1
    · exact states_coord y.2 y₀.2 z.2 (by omega) h3.2 h4.2 h5.2
  have hhalf : 1 / 2 ≤ ∑ y ∈ states_near R z', ‖torusLift 1 0 ψ y‖ ^ 2 := by
    have h3 := (states_lift_sum ψ fun x => if x ∈ states_near R z' then 1 else 0).2
    rw [tsum_eq_sum (s := states_near R z') fun x hx => by rw [ite_eq_right hx, zero_mul],
      Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx, one_mul]] at h3
    rw [h3]
    refine hz.trans (Finset.sum_le_sum fun y _ => ?_)
    split_ifs with h4 h5 h5
    · rw [one_mul]
    · exact absurd (hball y h4) h5
    · positivity
    · rw [zero_mul]
  have h0 := (states_radius_mark R n).mem (torusLift 1 0 ψ)
  refine le_antisymm ((ciInf_le (states_radius_bdd R n _) z').trans ?_) h0.1
  refine (min_le_right _ _).trans (max_le le_rfl ?_)
  exact mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.2 (Real.sqrt_le_sqrt hhalf))

/-- An upper bound for the states of radius larger than `R` passes to the plane, §6.1 [ext:5.1]. The
condition is open, and no such statement holds for the states of radius at most `R`. -/
theorem plane_radius_le {M : ℝ} (hM : 0 < M) {G : Set ℝ} (hG : IsOpen G) (ht : ToriTight M G)
    {R : ℝ} {q : ℝ≥0∞} (hq : q ≠ ∞) (l₀ : ℕ)
    (h : ∀ (l : ℕ) (hl : 0 < l), l₀ ≤ l → ∀ J ⊆ G, MeasurableSet J →
      (Space.torus l hl).intensity M J (Space.ind fun _ r => R < r) ≤
        q * (Space.torus l hl).total M J fun _ => 1) {J : Set ℝ} (hJG : J ⊆ G)
    (hJ : MeasurableSet J) :
    Space.plane.intensity M J (Space.ind fun _ r => R < r) ≤
      q * Space.plane.total M J fun _ => 1 := by
  have hN : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ R' : ℕ, ∃ l₀ : ℕ, ∀ (l : ℕ) [NeZero l],
      l₀ ≤ l → ∀ ψ : Site l → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 → torusTail R' ψ ≤ η →
        ENNReal.ofReal (states_radius R n (torusLift 1 0 ψ)) ≤
          Space.ind (fun _ r => R < r) 0 (torusRadius ψ) + ENNReal.ofReal ε := by
    intro n ε _
    refine ⟨1 / 4, by norm_num, fun R' => ⟨2 * R' + 4 * ⌊R⌋₊ + 1, fun l _ hl ψ hψ ht => ?_⟩⟩
    refine le_trans ?_ le_self_add
    by_cases hr : R < torusRadius ψ
    · rw [Space.ind, ite_eq_left hr]
      exact ENNReal.ofReal_le_one.2 ((states_radius_mark R n).mem _).2
    · rw [states_radius_lift (by omega) n hψ ht (not_lt.1 hr), ENNReal.ofReal_zero]
      exact bot_le
  have hkey : ∀ n : ℕ, ∫⁻ ω, planeSum M J (fun _ ψ =>
      ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (states_radius R n ψ)) ω ∂planeLaw ≤
        q * Space.plane.total M J fun _ => 1 := fun n =>
    whole_mark_le hM hG ht (states_radius_mark R n)
      (N := fun _ _ ψ => Space.ind (fun _ r => R < r) 0 (torusRadius ψ)) (hN n) hq l₀
      (fun l _ hl J' hJ'G hJ' => by
        refine le_trans (le_of_eq ?_) (h l (NeZero.pos l) hl J' hJ'G hJ')
        exact lintegral_torusSum_site hM hJ'
          (g := fun _ ψ => Space.ind (fun _ r => R < r) 0 (torusRadius ψ))
          ((Measurable.of_discrete (f := Space.ind (fun _ r => R < r) 0)).comp
            (measurable_torusRadius.comp measurable_snd))
          (fun _ ψ c hc => by rw [torusRadius_smul ψ hc])
          (fun _ ψ a => by rw [torusRadius_shift ψ a]) 0) hJG hJ
  refine (states_fatou hM hJ
    (g := fun ψ => ‖ψ 0‖ₑ ^ 2 * Space.ind (fun _ r => R < r) 0 (planeRadius ψ))
    (G := fun n ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (states_radius R n ψ))
    (fun n => Measurable.mul (by fun_prop) (states_radius_mark R n).meas.ennreal_ofReal)
    (fun n ψ c hc => by rw [states_enorm hc, (states_radius_mark R n).smul c ψ hc])
    fun ψ hψ => ?_).trans (liminf_le_of_le (by isBoundedDefault) fun c hc => ?_)
  · by_cases hr : R < planeRadius ψ
    · refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [states_radius_one hψ hr] with n hn
      rw [hn, Space.ind, ite_eq_left hr, ENNReal.ofReal_one]
    · rw [Space.ind, ite_eq_right hr, mul_zero]
      exact bot_le
  · obtain ⟨n, hn⟩ := hc.exists
    exact hn.trans (hkey n)

end AndersonEdge
