module

public import AndersonEdge.Decay.Corr
public import AndersonEdge.High.Lower
public import AndersonEdge.High.Site
public import AndersonEdge.Period.Radius

/-!
# States on more than one site at far energies

(7.2) [high:rad] on tori: a state with positive radius has two different sites in `D_v` with a
product of masses that is not small. Near pairs are bounded by independence, far pairs by
(4.2) [fmm:corr] at the mesh one.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The torus distance and balls -/

/-- The cyclic distance is the absolute value of the least representative of the difference. -/
private theorem highPairs_cyclic {l : ℕ} [NeZero l] (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The distance of a site to itself is zero. -/
private theorem highPairs_self {l : ℕ} [NeZero l] (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- At most `(2 n + 1)²` sites are within distance `n` of a site, §7 [ext:6]. -/
private theorem highPairs_card {l : ℕ} [NeZero l] (x : Site l) (n : ℕ) :
    (Finset.univ.filter fun y => torusDist x y ≤ n).card ≤ (2 * n + 1) ^ 2 := by
  have h1 : (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).card = (2 * n + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc, sq]
    have h : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [h]
  rw [← h1]
  refine Finset.card_le_card_of_injOn
    (fun y => ((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs)) (fun y hy => ?_) fun y _ z _ h => ?_
  · have h2 : torusDist x y ≤ n := by simpa using hy
    rw [torusDist, highPairs_cyclic, highPairs_cyclic, max_le_iff] at h2
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    omega
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (sub_right_injective (ZMod.injective_valMinAbs h.1))
      (sub_right_injective (ZMod.injective_valMinAbs h.2))

/-! ### The sum over pairs -/

/-- If the radius (2.3) [eq:radius] of a state is positive, every site has mass below `1/2`. -/
private theorem highPairs_site_lt {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (hr : 0 < torusRadius ψ)
    (x : Site l) : ‖ψ x‖ ^ 2 < 1 / 2 := by
  by_contra! h
  have h0 : halfMassWithin ψ ((0 : ℕ) : ℝ) := by
    refine ⟨x, h.trans ?_⟩
    have h1 := Finset.single_le_sum
      (f := fun y => if (torusDist y x : ℝ) ≤ ((0 : ℕ) : ℝ) then ‖ψ y‖ ^ 2 else 0)
      (fun y _ => by split_ifs <;> positivity) (Finset.mem_univ x)
    simpa only [highPairs_self, le_refl, ite_true] using h1
  exact absurd (Nat.sInf_le (s := {m : ℕ | halfMassWithin ψ m}) h0) (not_le.2 hr)

open Classical in
/-- The sum over pairs of §7 [ext:6]: if the radius is positive, every site has mass below `1/2`,
and the ordered pairs in `D_v` have a sum of at least `3/16`. -/
theorem high_pairs {l : ℕ} [NeZero l] {sg lam e : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (he : 64 ≤ sg * e) {V : Site l → ℝ} {ψ : Site l → ℂ}
    (hψ : TorusState (invDisorder lam) (fun x => sg * V x) e ψ) (hr : 0 < torusRadius ψ) :
    3 / 16 ≤ ∑ x, ∑ y, if y ≠ x ∧ HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y then
      ‖ψ x‖ ^ 2 * ‖ψ y‖ ^ 2 else 0 := by
  have hmass := high_mass hsg hlam (by linarith) hψ
  set b : Site l → ℝ := fun x => if HighSite lam (sg * e) V x then ‖ψ x‖ ^ 2 else 0 with hb
  set p : ℝ := ∑ x, b x with hp
  have hb0 : ∀ x, 0 ≤ b x := fun x => by
    simp only [hb]
    split_ifs <;> positivity
  have hb1 : ∀ x, b x ≤ 1 / 2 := fun x => by
    simp only [hb]
    split_ifs
    · exact (highPairs_site_lt hr x).le
    · norm_num
  have hsplit : p + ∑ x, (if HighSite lam (sg * e) V x then 0 else ‖ψ x‖ ^ 2) = 1 := by
    rw [hp, ← Finset.sum_add_distrib, ← hψ.2]
    exact Finset.sum_congr rfl fun x _ => by simp only [hb]; split_ifs <;> simp
  have h16 : 16 / (sg * e) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hp1 : 3 / 4 ≤ p := by linarith
  have hrow : ∀ x, (∑ y, if y ≠ x ∧ HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y then
      ‖ψ x‖ ^ 2 * ‖ψ y‖ ^ 2 else 0) = b x * (p - b x) := by
    intro x
    rw [hp, ← Finset.sum_erase_eq_sub (Finset.mem_univ x), Finset.mul_sum,
      ← Finset.sum_erase Finset.univ (a := x) (by simp)]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyx := Finset.ne_of_mem_erase hy
    simp only [hb]
    split_ifs with h1 h2 h3 h2 h3 <;> simp_all
  calc (3 : ℝ) / 16 ≤ p * (p - 1 / 2) := by nlinarith
    _ = ∑ x, b x * (p - 1 / 2) := by rw [hp, Finset.sum_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hrow x]
      exact mul_le_mul_of_nonneg_left (by linarith [hb1 x]) (hb0 x)

/-! ### Sums over states -/

open Classical in
/-- A sum over states (2.4) [eq:intensity] of a finite sum of marks with cutoffs in the energy is
at most the sum of the sums over states in the cut energy sets, §7 [ext:6]. -/
private theorem highPairs_split {l : ℕ} [NeZero l] {ι : Type*} (s : Finset ι) {M : ℝ} {J : Set ℝ}
    {S : ι → Set ℝ} {g : ℝ → (Site l → ℂ) → ℝ≥0∞} {h : ι → ℝ → (Site l → ℂ) → ℝ≥0∞}
    {ω : Site l → ℝ} (hg : ∀ e ∈ J, ∀ ψ, TorusState M ω e ψ →
      g e ψ ≤ ∑ i ∈ s, if e ∈ S i then h i e ψ else 0) :
    torusSum M J g ω ≤ ∑ i ∈ s, torusSum M (S i ∩ J) (h i) ω := by
  simp only [torusSum]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => (hg e hψ.1 ψ hψ.2).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · exact le_iSup₂ (f := fun (φ : Site l → ℂ) (_ : e ∈ S i ∩ J ∧ TorusState M ω e φ) => h i e φ)
      ψ ⟨⟨hi, hψ.1⟩, hψ.2⟩
  · exact zero_le

/-- The sum over states of a mark of the energy, the potential and the state, on the sample `sg V`,
is a.e. measurable in `V`, (2.4) [eq:intensity]. -/
private theorem highPairs_aemeasurable {sg M : ℝ} (hsg : IsEdgeSign sg) (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) {l : ℕ} [NeZero l] {m : ℝ → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞}
    (hm : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => m p.1 p.2.1 p.2.2)
    (hph : ∀ e V ψ (c : ℂ), ‖c‖ = 1 → m e V (c • ψ) = m e V ψ) :
    AEMeasurable (fun V => torusSum M J (fun e ψ => m e V ψ) (fun y => sg * V y))
      (noiseLaw l) := by
  have hsq : ∀ a : ℝ, sg * (sg * a) = a := fun a => by rcases hsg with rfl | rfl <;> simp
  have hsign : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
      (p.1, (fun y => sg * p.2.1 y), p.2.2) := by fun_prop
  have h := torusSum_mark_aemeasurable (l := l) hM hJ (m := fun e W ψ => m e (fun y => sg * W y) ψ)
    (hm.comp hsign) fun e W ψ c hc => hph e _ ψ c hc
  refine (h.comp_quasiMeasurePreserving
    (noiseLaw_sign (l := l) hsg).quasiMeasurePreserving).congr (ae_of_all _ fun V => ?_)
  have hV : (fun y => sg * (sg * V y)) = V := funext fun y => hsq (V y)
  simp only [Function.comp_apply, hV]

/-- The mean of an a.e. measurable function of the sample is its mean on the sample `sg V`,
§4 [ext:3]. -/
private theorem highPairs_sign {sg : ℝ} (hsg : IsEdgeSign sg) {l : ℕ} [NeZero l]
    {f : (Site l → ℝ) → ℝ≥0∞} (hf : AEMeasurable f (noiseLaw l)) :
    ∫⁻ V, f (fun y => sg * V y) ∂noiseLaw l = ∫⁻ ω, f ω ∂noiseLaw l := by
  have hT := noiseLaw_sign (l := l) hsg
  have h1 := lintegral_map' (μ := noiseLaw l) (g := fun (V : Site l → ℝ) y => sg * V y)
    (f := f) (by rw [hT.map_eq]; exact hf) hT.measurable.aemeasurable
  rw [hT.map_eq] at h1
  exact h1.symm

/-- A phase does not change the mass at a site. -/
private theorem highPairs_phase {l : ℕ} (x : Site l) (ψ : Site l → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖(c • ψ) x‖ₑ ^ 2 = ‖ψ x‖ₑ ^ 2 := by
  have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]

/-- The mass at a site is a Borel function of the energy, the potential and the state. -/
private theorem highPairs_mass_meas {l : ℕ} (x : Site l) :
    Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => ‖p.2.2 x‖ₑ ^ 2 :=
  ((measurable_pi_apply x).comp measurable_snd.snd).eNorm.pow_const 2

/-- Membership in `D_v`, §7 [ext:6], is a Borel condition on the energy, the potential and the
state. -/
private theorem highPairs_site_meas {l : ℕ} (sg lam : ℝ) (x : Site l) :
    MeasurableSet {p : ℝ × (Site l → ℝ) × (Site l → ℂ) | HighSite lam (sg * p.1) p.2.1 x} :=
  measurableSet_le (f := fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => sg * p.1 - Real.sqrt (sg * p.1))
    (g := fun p => lam * p.2.1 x) (by fun_prop) (by fun_prop)

/-- The energy cutoff `K v² / λ²` of §7 [ext:6] is a Borel function. -/
private theorem highPairs_cut_meas (K lam : ℝ) :
    Measurable fun e : ℝ => K * (e ^ 2 / lam ^ 2) := by fun_prop

/-- The mass at a site of a unit vector is at most one. -/
private theorem highPairs_mass_le {l : ℕ} [NeZero l] {ψ : Site l → ℂ}
    (h : ∑ y, ‖ψ y‖ ^ 2 = 1) (y : Site l) : ‖ψ y‖ₑ ^ 2 ≤ 1 := by
  have h1 := Finset.single_le_sum (f := fun y => ‖ψ y‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ y)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_one.2 (h1.trans h.le)

/-! ### Near pairs -/

open Classical in
/-- The pairs at distance at most `K v² / λ²`, §7 [ext:6], per site. -/
theorem high_near {sg lam K : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (hK : 0 ≤ K) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : ∀ E ∈ J, 1 ≤ sg * E) {l : ℕ} [NeZero l] (x : Site l) :
    ∫⁻ V, torusSum (invDisorder lam) J (fun e ψ => ∑ y,
        if y ≠ x ∧ HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y ∧
          (torusDist x y : ℝ) ≤ K * (e ^ 2 / lam ^ 2) then ‖ψ x‖ₑ ^ 2 * ‖ψ y‖ₑ ^ 2 else 0)
          (fun y => sg * V y) ∂noiseLaw l ≤
      ∫⁻ E in J, ENNReal.ofReal ((2 * K * (E ^ 2 / lam ^ 2) + 1) ^ 2 * (highGauss lam (sg * E) *
        Real.exp (-((sg * E - Real.sqrt (sg * E)) ^ 2 / (2 * lam ^ 2))))) := by
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  set S : Site l → Set ℝ := fun y => {e | (torusDist x y : ℝ) ≤ K * (e ^ 2 / lam ^ 2)} with hS
  have hSm : ∀ y, MeasurableSet (S y) := fun y =>
    measurableSet_le measurable_const (highPairs_cut_meas K lam)
  set r : ℝ → ℝ := fun E => highGauss lam (sg * E) *
    Real.exp (-((sg * E - Real.sqrt (sg * E)) ^ 2 / (2 * lam ^ 2))) with hr
  have hr0 : ∀ E, 0 ≤ r E := fun E =>
    mul_nonneg (mul_nonneg (inv_nonneg.2 (mul_nonneg (Real.sqrt_nonneg _) hlam.le))
      (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hrm : Measurable fun E => ENNReal.ofReal (r E) := by
    simp only [hr, highGauss]
    fun_prop
  set m : Site l → ℝ → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞ := fun y e V ψ =>
    if HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y then ‖ψ x‖ₑ ^ 2 else 0 with hm
  have hmm : ∀ y, Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => m y p.1 p.2.1 p.2.2 :=
    fun y => Measurable.ite ((highPairs_site_meas sg lam x).inter (highPairs_site_meas sg lam y))
      (highPairs_mass_meas x) measurable_const
  -- One sum over states for each `y ≠ x`, on the energies for which `y` is near.
  have hpt : ∀ V : Site l → ℝ, torusSum (invDisorder lam) J (fun e ψ => ∑ y,
      if y ≠ x ∧ HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y ∧
        (torusDist x y : ℝ) ≤ K * (e ^ 2 / lam ^ 2) then ‖ψ x‖ₑ ^ 2 * ‖ψ y‖ₑ ^ 2 else 0)
        (fun y => sg * V y) ≤
      ∑ y ∈ Finset.univ.erase x, torusSum (invDisorder lam) (S y ∩ J) (fun e ψ => m y e V ψ)
        (fun y => sg * V y) := by
    intro V
    refine highPairs_split (S := S) (h := fun y e ψ => m y e V ψ) _ fun e _ ψ hψ => ?_
    rw [← Finset.sum_erase Finset.univ (a := x) (by simp)]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h : y ≠ x ∧ HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y ∧
        (torusDist x y : ℝ) ≤ K * (e ^ 2 / lam ^ 2)
    · have h1 : e ∈ S y := h.2.2.2
      simp only [hm]
      rw [ite_eq_left h, ite_eq_left h1, ite_eq_left ⟨h.2.1, h.2.2.1⟩]
      exact mul_le_of_le_one_right' (highPairs_mass_le hψ.2 y)
    · rw [ite_eq_right h]
      exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum' _ fun y _ => highPairs_aemeasurable hsg hM ((hSm y).inter hJ) (hmm y)
    fun e V ψ c hc => by simp only [hm, highPairs_phase x ψ hc]]
  have hterm : ∀ y ∈ Finset.univ.erase x,
      ∫⁻ V, torusSum (invDisorder lam) (S y ∩ J) (fun e ψ => m y e V ψ) (fun y => sg * V y)
        ∂noiseLaw l ≤ ∫⁻ E in J, (S y).indicator (fun E => ENNReal.ofReal (r E)) E := by
    intro y hy
    rw [setLIntegral_indicator (hSm y)]
    exact high_two_site hsg hlam ((hSm y).inter hJ) (fun E hE => hv E hE.2)
      (Finset.ne_of_mem_erase hy)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← lintegral_finsetSum' _ fun y _ => (hrm.indicator (hSm y)).aemeasurable]
  -- The number of near sites at the energy of integration.
  refine lintegral_mono fun E => ?_
  set t : ℝ := K * (E ^ 2 / lam ^ 2) with ht
  have ht0 : 0 ≤ t := by positivity
  have hcard : ((Finset.univ.filter fun y : Site l => E ∈ S y).card : ℝ) ≤
      (2 * K * (E ^ 2 / lam ^ 2) + 1) ^ 2 := by
    have h1 : (Finset.univ.filter fun y : Site l => E ∈ S y) ⊆
        Finset.univ.filter fun y => torusDist x y ≤ ⌊t⌋₊ := fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact Nat.le_floor hy
    have h2 : ((Finset.univ.filter fun y : Site l => E ∈ S y).card : ℝ) ≤
        (2 * (⌊t⌋₊ : ℝ) + 1) ^ 2 := by
      exact_mod_cast (Finset.card_le_card h1).trans (highPairs_card x ⌊t⌋₊)
    refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have h3 := Nat.floor_le ht0
    rw [mul_assoc, ← ht]
    linarith
  calc ∑ y ∈ Finset.univ.erase x, (S y).indicator (fun E => ENNReal.ofReal (r E)) E
      ≤ ∑ y, (S y).indicator (fun E => ENNReal.ofReal (r E)) E :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = ((Finset.univ.filter fun y : Site l => E ∈ S y).card : ℝ≥0∞) * ENNReal.ofReal (r E) := by
        simp only [Set.indicator_apply]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (hr0 E))

/-! ### Far pairs -/

/-- For `λ ≤ 1` the shifted edge (2.1) [eq:shift] is at most five. -/
private theorem highPairs_edge {lam : ℝ} (hlam : 0 < lam) : shiftedEdge lam ≤ 5 := by
  have h1 : Real.log (invDisorder lam) ≤ (lam ^ 2)⁻¹ :=
    Real.log_le_self (inv_nonneg.2 (sq_nonneg _))
  have h2 : 1 / (4 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have h3 : lam ^ 2 * Real.log (invDisorder lam) ≤ 1 := by
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg lam)
    rwa [mul_inv_cancel₀ (pow_pos hlam 2).ne'] at h4
  have h5 : 0 ≤ 1 / (4 * Real.pi) := by positivity
  rw [shiftedEdge, edgeShift]
  nlinarith [mul_le_mul_of_nonneg_left h3 h5]

/-- The mass at a site is at most the norm on a ball about it, for a unit vector; the norms are
those of (4.2) [fmm:corr]. -/
private theorem highPairs_block {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (h : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (x : Site l) (R : ℕ) : ‖ψ x‖ ^ 2 ≤ torusBlock ψ x R := by
  have h1 : ‖ψ x‖ ^ 2 ≤ ∑ z, if torusDist z x ≤ R then ‖ψ z‖ ^ 2 else 0 := by
    have h2 := Finset.single_le_sum (f := fun z => if torusDist z x ≤ R then ‖ψ z‖ ^ 2 else 0)
      (fun y _ => by split_ifs <;> positivity) (Finset.mem_univ x)
    simpa only [highPairs_self, Nat.zero_le, ite_true] using h2
  have h3 : ‖ψ x‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun y => ‖ψ y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ x)).trans h.le
  refine Real.le_sqrt_of_sq_le (le_trans ?_ h1)
  rw [sq (‖ψ x‖ ^ 2)]
  exact mul_le_of_le_one_left (sq_nonneg _) h3

open Classical in
/-- The pairs at distance larger than `K v² / λ²`, §7 [ext:6], per site, from (4.2) [fmm:corr] at
the mesh one. The cutoff depends on the energy. -/
theorem high_far : ∃ lam₀ c C : ℝ, 0 < lam₀ ∧ lam₀ ≤ 1 ∧ 0 < c ∧ 0 < C ∧ ∀ sg lam K : ℝ,
    IsEdgeSign sg → 0 < lam → lam ≤ lam₀ → 1 ≤ K → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, 6 ≤ sg * E) → ∀ (l : ℕ) [NeZero l], 500 ≤ l → ∀ x : Site l,
      ∫⁻ V, torusSum (invDisorder lam) J (fun e ψ => ∑ y,
          if K * (e ^ 2 / lam ^ 2) < torusDist x y then ‖ψ x‖ₑ ^ 2 * ‖ψ y‖ₑ ^ 2 else 0) V
          ∂noiseLaw l ≤
        ∫⁻ E in J, ENNReal.ofReal
          (C * (1 + (lam ^ 2)⁻¹) ^ C * Real.exp (-(c * K * (E ^ 2 / lam ^ 2)))) := by
  obtain ⟨s₀, c₁, C₀, hs₀, hc₁, hC₀, hcorr⟩ := corr_torus one_pos
  obtain ⟨C', hC', hfar⟩ := exp_far_sum
  set D : ℝ := C' * (1 + (c₁ ^ 2)⁻¹) with hD
  have hD0 : 0 < D := by positivity
  have hs0 : 0 < s₀ := by linarith
  have hsq1 : 1 ≤ Real.sqrt s₀ := Real.one_le_sqrt.2 hs₀
  refine ⟨(Real.sqrt s₀)⁻¹, c₁ / 2, max C₀ (C₀ * D), by positivity, inv_le_one_of_one_le₀ hsq1,
    by positivity, lt_max_of_lt_left hC₀, ?_⟩
  intro sg lam K hsg hlam hlam₀ hK J hJ hE l _ hl x
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  set s : ℝ := (lam ^ 2)⁻¹ with hs
  have hs00 : 0 < s := by positivity
  -- The parameters `s = λ⁻²` and `h = 1`.
  have hmesh : lam * Real.sqrt s = 1 := by
    rw [hs, Real.sqrt_inv, Real.sqrt_sq hlam.le, mul_inv_cancel₀ hlam.ne']
  have hs1 : s₀ ≤ s := by
    have h1 : lam ^ 2 ≤ s₀⁻¹ := by
      have h2 := pow_le_pow_left₀ hlam.le hlam₀ 2
      rwa [inv_pow, Real.sq_sqrt hs0.le] at h2
    exact (le_inv_comm₀ hs0 (pow_pos hlam 2)).2 h1
  have hlen : scaleLen lam s = 1 := by
    rw [scaleLen, hmesh, formLen, div_one, Nat.ceil_one]
  set S : Site l → Set ℝ := fun y => {e | K * (e ^ 2 / lam ^ 2) < torusDist x y} with hS
  have hSm : ∀ y, MeasurableSet (S y) := fun y =>
    measurableSet_lt (highPairs_cut_meas K lam) measurable_const
  set A : ℝ := C₀ * (1 + s) ^ C₀ with hA
  have hA0 : 0 ≤ A := by positivity
  set m : Site l → ℝ → (Site l → ℂ) → ℝ≥0∞ := fun y _ ψ => ‖ψ x‖ₑ ^ 2 * ‖ψ y‖ₑ ^ 2 with hm
  have hmm : ∀ y, Measurable fun p : ℝ × (Site l → ℂ) => m y p.1 p.2 := fun y =>
    (((measurable_pi_apply x).comp measurable_snd).eNorm.pow_const 2).mul
      (((measurable_pi_apply y).comp measurable_snd).eNorm.pow_const 2)
  have hpt : ∀ V : Site l → ℝ, torusSum (invDisorder lam) J (fun e ψ => ∑ y,
      if K * (e ^ 2 / lam ^ 2) < torusDist x y then ‖ψ x‖ₑ ^ 2 * ‖ψ y‖ₑ ^ 2 else 0) V ≤
      ∑ y, torusSum (invDisorder lam) (S y ∩ J) (m y) V := fun V =>
    highPairs_split (S := S) (h := m) _ fun e _ ψ _ => le_rfl
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum' _ fun y _ => aemeasurable_torusSum hM ((hSm y).inter hJ) (hmm y)
    fun e ψ c hc => by simp only [hm, highPairs_phase x ψ hc, highPairs_phase y ψ hc]]
  -- (4.2) for one pair, on the energies for which the pair is far.
  have hterm : ∀ y, ∫⁻ V, torusSum (invDisorder lam) (S y ∩ J) (m y) V ∂noiseLaw l ≤
      ∫⁻ E in J, (S y).indicator
        (fun _ => ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(c₁ * torusDist x y)))) E := by
    intro y
    have h1 := hcorr lam s hlam hs1 hmesh.le sg hsg (S y ∩ J) ((hSm y).inter hJ)
      (fun E hEJ => by
        have h2 : lam ^ 2 * s = 1 := mul_inv_cancel₀ (pow_pos hlam 2).ne'
        rw [h2, one_mul]
        linarith [hE E hEJ.2, highPairs_edge hlam]) l (by rw [hlen]; exact hl) x y
    rw [setLIntegral_indicator (hSm y), setLIntegral_const, ← ENNReal.ofReal_mul hA0]
    have hexp : C₀ * (1 + s) ^ C₀ * (scaleLen lam s : ℝ) ^ 2 *
        Real.exp (-c₁ * torusDist x y / scaleLen lam s) =
        A * Real.exp (-(c₁ * torusDist x y)) := by
      rw [hlen, Nat.cast_one, one_pow, mul_one, div_one, neg_mul]
    rw [hexp] at h1
    refine le_trans (lintegral_mono fun V => ?_) h1
    simp only [torusSum]
    refine tsum_le_tsum fun e => iSup₂_mono fun ψ hψ => ?_
    have hmass : ∀ z, ‖ψ z‖ₑ ^ 2 = ENNReal.ofReal (‖ψ z‖ ^ 2) := fun z => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [hm, hmass]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (highPairs_block hψ.2.2 x _)
      (highPairs_block hψ.2.2 y _) (sq_nonneg _) (Real.sqrt_nonneg _))
  refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
  rw [← lintegral_finsetSum' _ fun y _ => (measurable_const.indicator (hSm y)).aemeasurable]
  refine lintegral_mono fun E => ?_
  set t : ℝ := K * (E ^ 2 / lam ^ 2) with ht
  have hrow : ∑ y, (S y).indicator
      (fun _ => ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(c₁ * torusDist x y)))) E =
      ENNReal.ofReal A * ∑ y, if t < torusDist x y then
        ENNReal.ofReal (Real.exp (-(c₁ * torusDist x y))) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Set.indicator_apply, mul_ite, mul_zero]
    exact Eq.refl _
  rw [hrow]
  refine (mul_le_mul_right ((hfar c₁ t hc₁).2 l x) _).trans ?_
  rw [← ENNReal.ofReal_mul hA0, ← hD]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : -(c₁ * t / 2) = -(c₁ / 2 * K * (E ^ 2 / lam ^ 2)) := by
    rw [ht]
    ring
  have h1s : 1 ≤ 1 + s := by linarith
  rw [hexp, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  calc A * D = C₀ * D * (1 + s) ^ C₀ := by rw [hA]; ring
    _ ≤ max C₀ (C₀ * D) * (1 + s) ^ max C₀ (C₀ * D) :=
      mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow_of_exponent_le h1s (le_max_left _ _)) (by positivity) (by positivity)

/-! ### The weight in the density -/

open Classical in
/-- The sum over states (2.4) [eq:intensity] of a weight of the energy alone. -/
private theorem highPairs_weight {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ) (w : ℝ → ℝ≥0∞)
    (ω : Site l → ℝ) : torusSum M J (fun e _ => w e) ω =
      ∑' e : ℝ, if ∃ ψ : Site l → ℂ, e ∈ J ∧ TorusState M ω e ψ then w e else 0 := by
  refine tsum_congr fun e => ?_
  split_ifs with h
  · obtain ⟨ψ, hψ⟩ := h
    exact le_antisymm (iSup₂_le fun _ _ => le_rfl)
      (le_iSup₂ (f := fun (φ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M ω e φ) => w e) ψ hψ)
  · simp only [ENNReal.iSup_eq_zero]
    exact fun ψ hψ => absurd ⟨ψ, hψ⟩ h

/-- A lower bound of the measure `ν` of (2.4) [eq:intensity] on tori by a density, on all Borel
subsets of `J`, extends to weights of the energy. -/
private theorem highPairs_density {M : ℝ} {J : Set ℝ} {l : ℕ} (hl : 0 < l) {ρ : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ)
    (h : ∀ A, MeasurableSet A →
      ∫⁻ E in A ∩ J, ρ E ≤ (Space.torus l hl).total M (A ∩ J) fun _ => 1)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ E in J, w E * ρ E ≤ (Space.torus l hl).total M J w := by
  classical
  have : NeZero l := ⟨hl.ne'⟩
  refine Measurable.ennreal_induction
    (motive := fun w => ∫⁻ E in J, w E * ρ E ≤ (Space.torus l hl).total M J w)
    (fun c A hA => ?_) (fun f g _ hf hg hf' hg' => ?_) (fun f hf hmono hf' => ?_) hw
  · have h1 : ∀ E, A.indicator (fun _ => c) E * ρ E = A.indicator (fun E => c * ρ E) E := by
      intro E
      simp only [Set.indicator_apply]
      split_ifs <;> simp
    simp only [h1]
    rw [setLIntegral_indicator hA, lintegral_const_mul c hρ]
    refine (mul_le_mul_right (h A hA) c).trans ?_
    simp only [Space.total, Space.intensity]
    rw [← mul_div_assoc]
    refine ENNReal.div_le_div_right ((lintegral_const_mul_le _ _).trans
      (lintegral_mono fun ω => ?_)) _
    simp only [highPairs_weight, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun e => ?_
    split_ifs with h2 h3 h3
    · obtain ⟨ψ, hψ⟩ := h2
      rw [mul_one, Set.indicator_of_mem hψ.1.1]
    · obtain ⟨ψ, hψ⟩ := h2
      exact absurd ⟨ψ, hψ.1.2, hψ.2⟩ h3
    · rw [mul_zero]
      exact zero_le
    · rw [mul_zero]
  · simp only [Pi.add_apply, add_mul]
    have hfm : Measurable fun E => f E * ρ E := hf.mul hρ
    rw [lintegral_add_left hfm]
    refine (add_le_add hf' hg').trans ?_
    simp only [Space.total, Space.intensity]
    rw [← ENNReal.add_div]
    refine ENNReal.div_le_div_right ((le_lintegral_add _ _).trans
      (lintegral_mono fun ω => ?_)) _
    simp only [highPairs_weight]
    rw [← tsum_add]
    refine tsum_le_tsum fun e => ?_
    split_ifs <;> simp
  · simp only [ENNReal.iSup_mul]
    have hfm : ∀ n, Measurable fun E => f n E * ρ E := fun n => (hf n).mul hρ
    rw [lintegral_iSup hfm fun i j hij E => mul_le_mul_left (hmono hij E) _]
    refine iSup_le fun n => (hf' n).trans ?_
    simp only [Space.total, Space.intensity, torusSum]
    refine ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun e =>
      iSup₂_mono fun ψ _ => ?_) _
    exact le_iSup (fun n => f n e) n

/-! ### The exponents -/

/-- A power is below a small exponential for large arguments. -/
private theorem highPairs_poly (A s : ℝ) (hA : 0 ≤ A) :
    ∃ u₀ : ℝ, ∀ u, u₀ ≤ u → A * u ^ s ≤ Real.exp (u / 8) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop s (b := 1 / 8) (by norm_num)).bound
    (c := (A + 1)⁻¹) (by positivity)
  obtain ⟨u₀, hu⟩ := Filter.eventually_atTop.1 h
  refine ⟨u₀, fun u hu' => ?_⟩
  have h1 := hu u hu'
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), one_div_mul_eq_div] at h1
  have h2 : (A + 1) * u ^ s ≤ Real.exp (u / 8) := by
    have h3 := mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans h1)
      (by positivity : 0 ≤ A + 1)
    rwa [mul_inv_cancel_left₀ (by positivity)] at h3
  have h4 : A * u ^ s ≤ A * ‖u ^ s‖ := mul_le_mul_of_nonneg_left (Real.le_norm_self _) hA
  refine h4.trans ?_
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ A + 1)
  rw [mul_inv_cancel_left₀ (by positivity)] at h5
  nlinarith [norm_nonneg (u ^ s)]

/-- The comparison of exponents in §7 [ext:6]: for large `v` the densities of the near and of the
far pairs are at most `e^{-v²/(8λ²)}` times the lower bound in (7.1) [high:den]. -/
private theorem highPairs_exponents {C₁ C₂ c₂ K : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hK : 1 ≤ K) (hcK : 2 ≤ c₂ * K) : ∃ v₀ : ℝ, 64 ≤ v₀ ∧ ∀ lam v : ℝ, 0 < lam → lam ≤ 1 →
      v₀ ≤ v →
      16 / 3 * ((2 * K * (v ^ 2 / lam ^ 2) + 1) ^ 2 * (highGauss lam v *
          Real.exp (-((v - Real.sqrt v) ^ 2 / (2 * lam ^ 2)))) +
        C₂ * (1 + (lam ^ 2)⁻¹) ^ C₂ * Real.exp (-(c₂ * K * (v ^ 2 / lam ^ 2)))) ≤
      Real.exp (-(1 / 8 * (v ^ 2 / lam ^ 2))) *
        ((C₁ * lam)⁻¹ * Real.exp (-((v ^ 2 / 2 + C₁ * (v + 1)) / lam ^ 2))) := by
  obtain ⟨u₁, hu₁⟩ := highPairs_poly (32 / 3 * C₁ * (2 * K + 1) ^ 2) 2 (by positivity)
  obtain ⟨u₂, hu₂⟩ := highPairs_poly (32 / 3 * C₁ * C₂ * 2 ^ C₂) C₂ (by positivity)
  refine ⟨max 1024 (max (32 * C₁) (max u₁ u₂)), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro lam v hlam hlam1 hv
  simp only [max_le_iff] at hv
  obtain ⟨hv1, hvC, hvu1, hvu2⟩ := hv
  set u : ℝ := v ^ 2 / lam ^ 2 with hu
  have hl2 : 0 < lam ^ 2 := by positivity
  have hl1 : lam ^ 2 ≤ 1 := pow_le_one₀ hlam.le hlam1
  have huv : v ≤ u := by
    rw [hu, le_div_iff₀ hl2]
    nlinarith
  have hu1 : 1 ≤ u := by linarith
  have hinv : (lam ^ 2)⁻¹ ≤ u := by
    rw [hu, div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_nonneg.2 hl2.le) (one_le_pow₀ (by linarith))
  have hP1 : 32 / 3 * C₁ * (2 * K * u + 1) ^ 2 ≤ Real.exp (u / 8) := by
    refine le_trans ?_ (hu₁ u (hvu1.trans huv))
    rw [Real.rpow_two, mul_assoc _ ((2 * K + 1) ^ 2), ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
    linarith
  have hP2 : 32 / 3 * C₁ * C₂ * (1 + (lam ^ 2)⁻¹) ^ C₂ ≤ Real.exp (u / 8) := by
    refine le_trans ?_ (hu₂ u (hvu2.trans huv))
    rw [mul_assoc _ (2 ^ C₂), ← Real.mul_rpow zero_le_two (by linarith)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hC₂.le) (by positivity)
    linarith
  -- The lower bound (7.1) costs at most `9 u / 16`.
  have hlow : (v ^ 2 / 2 + C₁ * (v + 1)) / lam ^ 2 ≤ 9 / 16 * u := by
    rw [hu, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hl2.le
    nlinarith
  have hsqrt : Real.sqrt v ≤ v / 32 := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith
  have hnear : 15 / 16 * u ≤ (v - Real.sqrt v) ^ 2 / lam ^ 2 := by
    rw [hu, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hl2.le
    have h1 : (31 / 32 * v) ^ 2 ≤ (v - Real.sqrt v) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg v]
  set R : ℝ := Real.exp (-(1 / 8 * u)) *
    ((C₁ * lam)⁻¹ * Real.exp (-((v ^ 2 / 2 + C₁ * (v + 1)) / lam ^ 2))) with hR
  have hRlow : (C₁ * lam)⁻¹ * Real.exp (-(11 / 16 * u)) ≤ R := by
    rw [hR, mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have h2pi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three]))
  -- Near pairs.
  have hN : 16 / 3 * ((2 * K * u + 1) ^ 2 * (highGauss lam v *
      Real.exp (-((v - Real.sqrt v) ^ 2 / (2 * lam ^ 2))))) ≤ R / 2 := by
    have h1 : highGauss lam v * Real.exp (-((v - Real.sqrt v) ^ 2 / (2 * lam ^ 2))) ≤
        lam⁻¹ * Real.exp (-(15 / 16 * u)) := by
      rw [highGauss, mul_assoc, ← Real.exp_add, mul_inv]
      refine mul_le_mul (mul_le_of_le_one_left (by positivity) h2pi) (Real.exp_le_exp.2 ?_)
        (Real.exp_nonneg _) (by positivity)
      have h2 : -((v - Real.sqrt v) ^ 2 / (2 * lam ^ 2)) +
          -((v - Real.sqrt v) ^ 2 / (2 * lam ^ 2)) = -((v - Real.sqrt v) ^ 2 / lam ^ 2) := by
        field_simp
        ring
      rw [h2]
      linarith
    calc 16 / 3 * ((2 * K * u + 1) ^ 2 * (highGauss lam v *
          Real.exp (-((v - Real.sqrt v) ^ 2 / (2 * lam ^ 2)))))
        ≤ 16 / 3 * ((2 * K * u + 1) ^ 2 * (lam⁻¹ * Real.exp (-(15 / 16 * u)))) := by gcongr
      _ = 32 / 3 * C₁ * (2 * K * u + 1) ^ 2 *
          ((C₁ * lam)⁻¹ * Real.exp (-(15 / 16 * u))) / 2 := by
          field_simp
          ring
      _ ≤ Real.exp (u / 8) * ((C₁ * lam)⁻¹ * Real.exp (-(15 / 16 * u))) / 2 := by gcongr
      _ ≤ R / 2 := by
          refine div_le_div_of_nonneg_right (le_trans ?_ hRlow) zero_le_two
          rw [mul_left_comm, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  -- Far pairs.
  have hF : 16 / 3 * (C₂ * (1 + (lam ^ 2)⁻¹) ^ C₂ * Real.exp (-(c₂ * K * u))) ≤ R / 2 := by
    have h1 : Real.exp (-(c₂ * K * u)) ≤ lam⁻¹ * Real.exp (-(2 * u)) := by
      refine le_trans (Real.exp_le_exp.2 ?_)
        (le_mul_of_one_le_left (Real.exp_nonneg _) ((one_le_inv₀ hlam).2 hlam1))
      nlinarith
    calc 16 / 3 * (C₂ * (1 + (lam ^ 2)⁻¹) ^ C₂ * Real.exp (-(c₂ * K * u)))
        ≤ 16 / 3 * (C₂ * (1 + (lam ^ 2)⁻¹) ^ C₂ * (lam⁻¹ * Real.exp (-(2 * u)))) := by gcongr
      _ = 32 / 3 * C₁ * C₂ * (1 + (lam ^ 2)⁻¹) ^ C₂ *
          ((C₁ * lam)⁻¹ * Real.exp (-(2 * u))) / 2 := by
          field_simp
          ring
      _ ≤ Real.exp (u / 8) * ((C₁ * lam)⁻¹ * Real.exp (-(2 * u))) / 2 := by gcongr
      _ ≤ R / 2 := by
          refine div_le_div_of_nonneg_right (le_trans ?_ hRlow) zero_le_two
          rw [mul_left_comm, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  rw [mul_add]
  linarith

/-! ### The ratio (7.2) -/

/-- (7.2) [high:rad] on tori, as an inequality of measures. -/
theorem high_radius : ∃ v₀ lam₀ c : ℝ, 0 < v₀ ∧ 0 < lam₀ ∧ 0 < c ∧ ∀ sg lam : ℝ, IsEdgeSign sg →
    0 < lam → lam ≤ lam₀ → ∀ J : Set ℝ, MeasurableSet J → (∀ E ∈ J, v₀ ≤ sg * E) →
    ∀ (l : ℕ) (hl : 0 < l), 500 ≤ l →
      (Space.torus l hl).intensity (invDisorder lam) J (Space.ind fun _ r => 0 < r) ≤
        (Space.torus l hl).total (invDisorder lam) J fun E =>
          ENNReal.ofReal (Real.exp (-(c * (E ^ 2 / lam ^ 2)))) := by
  classical
  obtain ⟨C₁, hC₁, hlow⟩ := high_lower
  obtain ⟨lam₀, c₂, C₂, hlam₀, hlam₀1, hc₂, hC₂, hfar⟩ := high_far
  set K : ℝ := max 1 (2 / c₂) with hKdef
  have hK : 1 ≤ K := le_max_left _ _
  have hcK : 2 ≤ c₂ * K := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 1 (2 / c₂)) hc₂.le
    rwa [mul_div_cancel₀ _ hc₂.ne'] at h1
  obtain ⟨v₀, hv₀, hexp⟩ := highPairs_exponents hC₁ hC₂ hK hcK
  refine ⟨v₀, lam₀, 1 / 8, by linarith, hlam₀, by norm_num, ?_⟩
  intro sg lam hsg hlam hlam1 J hJ hE l hl hl500
  have : NeZero l := ⟨hl.ne'⟩
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  set N : ℝ → ℝ := fun E => (2 * K * (E ^ 2 / lam ^ 2) + 1) ^ 2 * (highGauss lam (sg * E) *
    Real.exp (-((sg * E - Real.sqrt (sg * E)) ^ 2 / (2 * lam ^ 2)))) with hN
  set F : ℝ → ℝ := fun E =>
    C₂ * (1 + (lam ^ 2)⁻¹) ^ C₂ * Real.exp (-(c₂ * K * (E ^ 2 / lam ^ 2))) with hF
  have hN0 : ∀ E, 0 ≤ N E := fun E => by
    simp only [hN, highGauss]
    positivity
  have hF0 : ∀ E, 0 ≤ F E := fun E => by positivity
  have hNm : Measurable fun E => ENNReal.ofReal (N E) := by
    simp only [hN, highGauss]
    fun_prop
  -- The marks of the near and of the far pairs at one site.
  set near : Site l → ℝ → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞ := fun x e V ψ => ∑ y,
    if y ≠ x ∧ HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y ∧
      (torusDist x y : ℝ) ≤ K * (e ^ 2 / lam ^ 2) then ‖ψ x‖ₑ ^ 2 * ‖ψ y‖ₑ ^ 2 else 0 with hnear
  set far : Site l → ℝ → (Site l → ℂ) → ℝ≥0∞ := fun x e ψ => ∑ y,
    if K * (e ^ 2 / lam ^ 2) < torusDist x y then ‖ψ x‖ₑ ^ 2 * ‖ψ y‖ₑ ^ 2 else 0 with hfard
  have hnearm : ∀ x, AEMeasurable (fun V => torusSum (invDisorder lam) J
      (fun e ψ => near x e V ψ) (fun y => sg * V y)) (noiseLaw l) := by
    intro x
    refine highPairs_aemeasurable hsg hM hJ (Finset.measurable_sum _ fun y _ => ?_)
      fun e V ψ c hc => ?_
    · refine Measurable.ite ?_ ((highPairs_mass_meas x).mul (highPairs_mass_meas y))
        measurable_const
      exact (MeasurableSet.const _).inter ((highPairs_site_meas sg lam x).inter
        ((highPairs_site_meas sg lam y).inter
          (measurableSet_le measurable_const ((highPairs_cut_meas K lam).comp measurable_fst))))
    · simp only [hnear, highPairs_phase _ ψ hc]
  have hfarm : ∀ x, AEMeasurable (torusSum (invDisorder lam) J (far x)) (noiseLaw l) := by
    intro x
    refine aemeasurable_torusSum hM hJ (Finset.measurable_sum _ fun y _ => ?_)
      fun e ψ c hc => ?_
    · refine Measurable.ite
        (measurableSet_lt ((highPairs_cut_meas K lam).comp measurable_fst) measurable_const)
        ?_ measurable_const
      exact (((measurable_pi_apply x).comp measurable_snd).eNorm.pow_const 2).mul
        (((measurable_pi_apply y).comp measurable_snd).eNorm.pow_const 2)
    · simp only [hfard, highPairs_phase _ ψ hc]
  set IN : ℝ≥0∞ := ∫⁻ E in J, ENNReal.ofReal (N E) with hIN
  set IF : ℝ≥0∞ := ∫⁻ E in J, ENNReal.ofReal (F E) with hIF
  have hNx : ∀ x, ∫⁻ V, torusSum (invDisorder lam) J (fun e ψ => near x e V ψ)
      (fun y => sg * V y) ∂noiseLaw l ≤ IN := fun x =>
    high_near hsg hlam (by linarith) hJ (fun E hEJ => by linarith [hE E hEJ]) x
  have hFx : ∀ x, ∫⁻ V, torusSum (invDisorder lam) J (far x) (fun y => sg * V y) ∂noiseLaw l ≤
      IF := fun x => by
    rw [highPairs_sign hsg (hfarm x)]
    exact hfar sg lam K hsg hlam hlam1 hK J hJ (fun E hEJ => by linarith [hE E hEJ]) l hl500 x
  -- A state with positive radius is counted by the near and the far pairs.
  set q : ℝ≥0∞ := ENNReal.ofReal (16 / 3) with hq
  have hstate : ∀ (V : Site l → ℝ), ∀ e ∈ J, ∀ ψ : Site l → ℂ,
      TorusState (invDisorder lam) (fun y => sg * V y) e ψ →
      Space.ind (fun _ r => 0 < r) e (torusRadius ψ) ≤ q * ∑ x, (near x e V ψ + far x e ψ) := by
    intro V e he ψ hψ
    rw [Space.ind]
    split_ifs with hr
    · have h1 := high_pairs hsg hlam (hv₀.trans (hE e he)) hψ hr
      have h2 : (1 : ℝ) ≤ 16 / 3 * ∑ x, ∑ y,
          if y ≠ x ∧ HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y then
            ‖ψ x‖ ^ 2 * ‖ψ y‖ ^ 2 else 0 := by linarith
      have h3 := ENNReal.ofReal_le_ofReal h2
      have h0 : ∀ x y : Site l,
          0 ≤ if y ≠ x ∧ HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y then
            ‖ψ x‖ ^ 2 * ‖ψ y‖ ^ 2 else 0 := fun x y => by split_ifs <;> positivity
      rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => h0 x y] at h3
      refine h3.trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => ?_) _)
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ => h0 x y]
      simp only [hnear, hfard]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have hmass : ∀ z, ENNReal.ofReal (‖ψ z‖ ^ 2) = ‖ψ z‖ₑ ^ 2 := fun z => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      by_cases h : y ≠ x ∧ HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y
      · rw [ite_eq_left h, ENNReal.ofReal_mul (sq_nonneg _), hmass, hmass]
        rcases le_or_gt (torusDist x y : ℝ) (K * (e ^ 2 / lam ^ 2)) with hd | hd
        · rw [ite_eq_left ⟨h.1, h.2.1, h.2.2, hd⟩]
          exact le_self_add
        · rw [ite_eq_left hd]
          exact le_add_self
      · rw [ite_eq_right h, ENNReal.ofReal_zero]
        exact zero_le
    · exact zero_le
  have hpt : ∀ V : Site l → ℝ, torusSum (invDisorder lam) J
      (fun e ψ => Space.ind (fun _ r => 0 < r) e (torusRadius ψ)) (fun y => sg * V y) ≤
      q * ∑ x, (torusSum (invDisorder lam) J (fun e ψ => near x e V ψ) (fun y => sg * V y) +
        torusSum (invDisorder lam) J (far x) (fun y => sg * V y)) := by
    intro V
    simp only [torusSum]
    simp only [← tsum_add]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ h => (hstate V e h.1 ψ h.2).trans ?_
    refine mul_le_mul_right (Finset.sum_le_sum fun x _ => add_le_add ?_ ?_) _
    · exact le_iSup₂ (f := fun (φ : Site l → ℂ)
        (_ : e ∈ J ∧ TorusState (invDisorder lam) (fun y => sg * V y) e φ) => near x e V φ) ψ h
    · exact le_iSup₂ (f := fun (φ : Site l → ℂ)
        (_ : e ∈ J ∧ TorusState (invDisorder lam) (fun y => sg * V y) e φ) => far x e φ) ψ h
  have hindm : AEMeasurable (torusSum (invDisorder lam) J
      (fun e ψ => Space.ind (fun _ r => 0 < r) e (torusRadius ψ))) (noiseLaw l) := by
    refine aemeasurable_torusSum hM hJ ?_ fun e ψ c hc => by simp only [torusRadius_smul ψ hc]
    have h1 : Measurable fun r : ℕ => Space.ind (fun _ r => 0 < r) (0 : ℝ) r :=
      Measurable.of_discrete
    exact h1.comp (measurable_torusRadius.comp measurable_snd)
  have hfars : ∀ x, AEMeasurable (fun V => torusSum (invDisorder lam) J (far x)
      (fun y => sg * V y)) (noiseLaw l) := fun x =>
    (hfarm x).comp_quasiMeasurePreserving (noiseLaw_sign (l := l) hsg).quasiMeasurePreserving
  have hadd : ∀ x ∈ (Finset.univ : Finset (Site l)), AEMeasurable (fun V =>
      torusSum (invDisorder lam) J (fun e ψ => near x e V ψ) (fun y => sg * V y) +
        torusSum (invDisorder lam) J (far x) (fun y => sg * V y)) (noiseLaw l) := fun x _ =>
    (hnearm x).add (hfars x)
  have hmean : ∫⁻ ω, torusSum (invDisorder lam) J
      (fun e ψ => Space.ind (fun _ r => 0 < r) e (torusRadius ψ)) ω ∂noiseLaw l ≤
      q * (IN + IF) * (l : ℝ≥0∞) ^ 2 := by
    rw [← highPairs_sign hsg hindm]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ hadd]
    have hx : ∀ x ∈ (Finset.univ : Finset (Site l)),
        ∫⁻ V, (torusSum (invDisorder lam) J (fun e ψ => near x e V ψ) (fun y => sg * V y) +
          torusSum (invDisorder lam) J (far x) (fun y => sg * V y)) ∂noiseLaw l ≤ IN + IF := by
      intro x _
      rw [lintegral_add_left' (hnearm x)]
      exact add_le_add (hNx x) (hFx x)
    refine (mul_le_mul_right (Finset.sum_le_sum hx) _).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  -- Division by the lower bound in (7.1).
  set ρ : ℝ → ℝ≥0∞ := fun E => ENNReal.ofReal
    ((C₁ * lam)⁻¹ * Real.exp (-((E ^ 2 / 2 + C₁ * (sg * E + 1)) / lam ^ 2))) with hρ
  have hρm : Measurable ρ := by fun_prop
  refine le_trans ?_ (highPairs_density hl hρm (fun A hA => hlow sg lam hsg hlam
    (hlam1.trans hlam₀1) (A ∩ J) (hA.inter hJ) (fun E hEJ => by linarith [hE E hEJ.2]) l hl
    (by omega)) (by fun_prop))
  simp only [Space.intensity]
  refine (ENNReal.div_le_of_le_mul hmean).trans ?_
  rw [hIN, hIF, ← lintegral_add_left hNm, hq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hJ fun E hEJ => ?_
  have hE2 : E ^ 2 = (sg * E) ^ 2 := by rcases hsg with h | h <;> rw [h] <;> ring
  have h1 := hexp lam (sg * E) hlam (hlam1.trans hlam₀1) (hE E hEJ)
  rw [← hE2] at h1
  rw [hρ, ← ENNReal.ofReal_add (hN0 E) (hF0 E), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h1

end AndersonEdge
