module

public import AndersonEdge.Decay.PlaneSpec
public import AndersonEdge.Period.Corr

/-!
# Passage to the plane

(10.3) [disp:two-cuts:3] and the spectral statement of §10.1 [ss:two-cuts:1] on the plane, from the
bound for pairs of blocks on all large tori, §10.5 [ss:two-cuts:5]. No bound off the window `J`
is assumed.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The bound for pairs of blocks holds on every torus of side at least `l₀`, for every Borel subset
of `J`; the hypothesis of the passage to the plane in §10.5 [ss:two-cuts:5]. -/
def ToriPairLe (sg lam : ℝ) (J : Set ℝ) (f : ℕ → ℝ≥0∞) (l₀ : ℕ) : Prop :=
  ∀ (l : ℕ) (hl : 0 < l), l₀ ≤ l → ∀ J' ⊆ J, MeasurableSet J' →
    (Space.torus l hl).PairLe sg lam J' f

/-! ### Balls and distances -/

/-- Membership in a ball of the plane is the bound on the max distance. -/
private theorem periodPlane_mem {x z : Plane} {r : ℕ} : z ∈ pball x r ↔ planeDist z x ≤ r := by
  simp only [pball, square, Finset.mem_product, Finset.mem_Ico, planeDist, max_le_iff]
  push_cast
  omega

/-- The max distance on the plane is symmetric. -/
private theorem periodPlane_symm (x y : Plane) : planeDist x y = planeDist y x := by
  simp only [planeDist]
  omega

section Torus

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the representative of least absolute value. -/
private theorem periodPlane_cyclic (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Integers at distance at most half the side keep their distance on the torus. -/
private theorem periodPlane_cast {a b : ℤ} (h : 2 * (a - b).natAbs ≤ l) :
    cyclicDist (a : ZMod l) (b : ZMod l) = (a - b).natAbs := by
  have hl : l ≠ 0 := NeZero.ne l
  rw [periodPlane_cyclic, ← Int.cast_sub]
  by_cases hk : 2 * (a - b) = -l
  · have h1 : ((a - b : ℤ) : ZMod l).valMinAbs = -(a - b) := by
      have h2 : (l : ℤ) ∣ -(a - b) - (a - b) := ⟨1, by omega⟩
      have h3 : -(a - b) * 2 ∈ Set.Ioc (-(l : ℤ)) l := ⟨by omega, by omega⟩
      exact (ZMod.valMinAbs_spec _ _).2
        ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h2, h3⟩
    rw [h1, Int.natAbs_neg]
  · have h1 : ((a - b : ℤ) : ZMod l).valMinAbs = a - b :=
      (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
    rw [h1]

/-- Sites of the plane at distance at most half the side keep their distance on the torus. -/
private theorem periodPlane_dist {x y : Plane} (h : 2 * planeDist x y ≤ l) :
    torusDist (((x.1 : ZMod l), (x.2 : ZMod l)) : Site l) ((y.1 : ZMod l), (y.2 : ZMod l)) =
      planeDist x y := by
  simp only [planeDist] at h ⊢
  rw [torusDist, periodPlane_cast (by omega), periodPlane_cast (by omega)]

/-- The ball of the torus is the image of the ball of the plane, when the ball embeds. -/
private theorem periodPlane_block {R : ℕ} (hR : 2 * R + 1 ≤ l) (ψ : Site l → ℂ) (x : Plane) :
    torusBlock ψ ((x.1 : ZMod l), (x.2 : ZMod l)) R =
      Real.sqrt (∑ z ∈ pball x R, ‖pullOn ψ z‖ ^ 2) := by
  rw [torusBlock, ← Finset.sum_filter]
  congr 1
  symm
  refine Finset.sum_bij (fun z _ => (((z.1 : ZMod l), (z.2 : ZMod l)) : Site l))
    (fun z hz => ?_) (fun a ha b hb hab => ?_) (fun w hw => ?_) fun z _ => rfl
  · have h := periodPlane_mem.1 hz
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rwa [periodPlane_dist (by omega)]
  · have h1 := periodPlane_mem.1 ha
    have h2 := periodPlane_mem.1 hb
    simp only [planeDist] at h1 h2
    have key : ∀ u v c : ℤ, (u - c).natAbs ≤ R → (v - c).natAbs ≤ R → (u : ZMod l) = v → u = v := by
      intro u v c hu hv huv
      have h3 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        ((ZMod.intCast_eq_intCast_iff_dvd_sub u v l).1 huv) (by omega)
      omega
    exact Prod.ext (key _ _ x.1 (by omega) (by omega) (congrArg Prod.fst hab))
      (key _ _ x.2 (by omega) (by omega) (congrArg Prod.snd hab))
  · have h := (Finset.mem_filter.1 hw).2
    rw [torusDist, max_le_iff, periodPlane_cyclic, periodPlane_cyclic] at h
    refine ⟨(x.1 + (w.1 - (x.1 : ZMod l)).valMinAbs, x.2 + (w.2 - (x.2 : ZMod l)).valMinAbs),
      periodPlane_mem.2 ?_, Prod.ext (by simp) (by simp)⟩
    simp only [planeDist, add_sub_cancel_left]
    exact max_le h.1 h.2

/-- The norm on a ball of a torus as a norm on a finite set. -/
private theorem periodPlane_vecOn (ψ : Site l → ℂ) (x : Site l) (R : ℕ) :
    torusBlock ψ x R = vecOn ψ (tball x R) := by
  rw [torusBlock, vecOn, tball, Finset.sum_filter]

/-! ### Sums over states and energies -/

/-- The sum over the states splits along a set of energies. -/
private theorem periodPlane_split (M : ℝ) (J S : Set ℝ) (g : ℝ → (Site l → ℂ) → ℝ≥0∞)
    (V : Site l → ℝ) : torusSum M J g V ≤ torusSum M (J ∩ S) g V + torusSum M (J \ S) g V := by
  unfold torusSum
  rw [← tsum_add]
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
  by_cases he : e ∈ S
  · exact le_add_of_le_left (le_iSup₂_of_le (f := fun (ψ : Site l → ℂ)
      (_ : e ∈ J ∩ S ∧ TorusState M V e ψ) => g e ψ) ψ ⟨⟨hψ.1, he⟩, hψ.2⟩ le_rfl)
  · exact le_add_of_le_right (le_iSup₂_of_le (f := fun (ψ : Site l → ℂ)
      (_ : e ∈ J \ S ∧ TorusState M V e ψ) => g e ψ) ψ ⟨⟨hψ.1, he⟩, hψ.2⟩ le_rfl)

/-- The sum over the states of the product of two block norms is measurable in the sample. -/
private theorem periodPlane_aemeasurable {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (x y : Site l) (R R' : ℕ) : AEMeasurable (torusSum M J fun _ ψ =>
      ENNReal.ofReal (torusBlock ψ x R * torusBlock ψ y R')) (noiseLaw l) := by
  simp only [periodPlane_vecOn]
  exact torusSum_block_aemeasurable hM hJ (tball x R) (tball y R')
    (g := fun q => ENNReal.ofReal (q.1 * q.2)) (by fun_prop)

end Torus

/-- The scaled energy of the energy with parameter `v` is `v`, §2.1 [sec:intro]. -/
private theorem periodPlane_energy {sg lam : ℝ} (hsg : IsEdgeSign sg) (h : 0 < lam) (v : ℝ) :
    invDisorder lam * (shiftedEdge lam - sg * branchEnergy sg lam v) = v := by
  have hsq : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  rw [branchEnergy, invDisorder, ← mul_assoc sg sg, hsq, one_mul, sub_sub_cancel,
    inv_mul_cancel_left₀ (pow_ne_zero 2 h.ne')]

/-- A bound for pairs on a set of the parameter `u`, as a bound on the set of energies with the
density divided by `λ²`. -/
private theorem periodPlane_density {sg lam : ℝ} (hsg : IsEdgeSign sg) (h : 0 < lam) (b : ℝ≥0∞)
    (I : Set ℝ) :
    b * volume I = b * (ENNReal.ofReal (lam ^ 2))⁻¹ * volume (branchSet sg lam I) := by
  have h0 : ENNReal.ofReal (lam ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos h 2)).ne'
  rw [volume_branchSet hsg h, mul_assoc, ← mul_assoc _ (ENNReal.ofReal _),
    ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]

/-- The integral of a density with two values. -/
private theorem periodPlane_two {S : Set ℝ} (hS : MeasurableSet S) (a b : ℝ≥0∞) (J : Set ℝ) :
    ∫⁻ E in J, (S.indicator (fun _ => a) E + Sᶜ.indicator (fun _ => b) E) =
      a * volume (J ∩ S) + b * volume (J \ S) := by
  rw [lintegral_add_left (measurable_const.indicator hS), lintegral_indicator_const hS,
    lintegral_indicator_const hS.compl, Measure.restrict_apply hS, Measure.restrict_apply hS.compl,
    Set.inter_comm S, Set.inter_comm Sᶜ, Set.sdiff_eq]

/-! ### The passage to the plane -/

/-- Balls and distances on a torus of large side are those of the plane, before the passage to the
plane in §10.5 [ss:two-cuts:5]. -/
theorem block_pullOn {l : ℕ} [NeZero l] (ψ : Site l → ℂ) (φ : Plane → ℂ) (x y : Plane) (R : ℕ) :
    (2 * R + 1 ≤ l → torusBlock ψ ((x.1 : ZMod l), (x.2 : ZMod l)) R =
        Real.sqrt (∑ z ∈ pball x R, ‖pullOn ψ z‖ ^ 2)) ∧
      planeBlock φ x R = Real.sqrt (∑ z ∈ pball x R, ‖φ z‖ ^ 2) ∧
      (2 * planeDist x y ≤ l → torusDist ((x.1 : ZMod l), (x.2 : ZMod l))
        ((y.1 : ZMod l), (y.2 : ZMod l)) = planeDist x y) := by
  refine ⟨fun h => periodPlane_block h ψ x, ?_, fun h => periodPlane_dist h⟩
  rw [planeBlock,
    tsum_eq_sum (s := pball x R) fun z hz => ite_eq_right (mt periodPlane_mem.2 hz)]
  exact congrArg Real.sqrt
    (Finset.sum_congr rfl fun z hz => ite_eq_left (periodPlane_mem.1 hz))

/-- The variation of the block spectral measure on the plane, §10.5 [ss:two-cuts:5]: the bound of
the tori holds on `J`, by regularity and the local bound off `J`. -/
theorem plane_variation_le {sg lam T : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 4) {J : Set ℝ} (hJ : MeasurableSet J) (hT : ∀ u ∈ J, 1 + |u| ≤ T)
    {f : ℕ → ℝ≥0∞} (hf : ∀ d, f d ≠ ∞) {l₀ : ℕ} (h : ToriPairLe sg lam J f l₀) (x y : Plane) :
    AEMeasurable (fun ω => (blockMeasure (planeKernel (invDisorder lam) ω)
        (pball x (10 * scaleLen lam 1)) (pball y (10 * scaleLen lam 1))).variation
          (branchSet sg lam J)) planeLaw ∧
      ∫⁻ ω, (blockMeasure (planeKernel (invDisorder lam) ω) (pball x (10 * scaleLen lam 1))
          (pball y (10 * scaleLen lam 1))).variation (branchSet sg lam J) ∂planeLaw ≤
        f (planeDist x y) * volume J := by
  obtain ⟨C, _, hnear⟩ := pair_near
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  set S : Set ℝ := branchSet sg lam J with hS
  have hSm : MeasurableSet S := (measurableSet_branchSet_iff hsg hlam J).2 hJ
  set R : ℕ := 10 * scaleLen lam 1 with hR
  set c : ℝ≥0∞ := (ENNReal.ofReal (lam ^ 2))⁻¹ with hc
  have hc' : c ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (pow_pos hlam 2)).ne'
  set b : ℝ≥0∞ := ENNReal.ofReal (C * (T + 2)) with hb
  set G : Set ℝ := {E | |invDisorder lam * (shiftedEdge lam - sg * E)| < T + 1} with hG
  have hGo : IsOpen G := isOpen_lt (by fun_prop) continuous_const
  have hSG : S ⊆ G := by
    rintro _ ⟨u, hu, rfl⟩
    change |invDisorder lam * (shiftedEdge lam - sg * branchEnergy sg lam u)| < T + 1
    rw [periodPlane_energy hsg hlam]
    linarith [hT u hu]
  have hfin : ∀ K : Set ℝ, IsCompact K → K ⊆ G → ∫⁻ E in K, (S.indicator
      (fun _ => f (planeDist x y) * c) E + Sᶜ.indicator (fun _ => b * c) E) ≠ ∞ := by
    intro K hK _
    rw [periodPlane_two hSm]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (hf _) hc') ?_,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc') ?_⟩
    · exact ne_top_of_le_ne_top hK.measure_ne_top (measure_mono Set.inter_subset_left)
    · exact ne_top_of_le_ne_top hK.measure_ne_top (measure_mono Set.sdiff_subset)
  have key := blockMeasure_lintegral_le hM (pball x R) (pball y R) hGo
    ((measurable_const.indicator hSm).add (measurable_const.indicator hSm.compl)) hfin
    (max l₀ (max (500 * scaleLen lam 1) (max (2 * planeDist x y) 1)))
    (fun l _ hl J' hJ' hJG => ?_) hSm hSG
  · refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
    simp only [Pi.add_apply]
    rw [periodPlane_two hSm, Set.inter_self, Set.sdiff_self, measure_empty, mul_zero,
      add_zero, periodPlane_density hsg hlam _ J]
  -- the bound on a large torus, on both parts of the set of energies
  simp only [max_le_iff] at hl
  obtain ⟨hl0, hlL, hld, hl1⟩ := hl
  simp only [Pi.add_apply]
  rw [periodPlane_two hSm]
  simp only [← periodPlane_block (l := l) (R := R) (by omega)]
  have hd := periodPlane_dist (l := l) hld
  have hpre : ∀ s : Set ℝ, MeasurableSet s →
      MeasurableSet (branchEnergy sg lam ⁻¹' s) := fun s hs =>
    (measurableSet_branchSet_iff hsg hlam _).1 (by rwa [branchSet_preimage hsg hlam])
  have h1 := h l hl1 hl0 (branchEnergy sg lam ⁻¹' (J' ∩ S)) (fun u hu => by
    have := (mem_branchSet_iff hsg hlam J _).1 hu.2
    rwa [periodPlane_energy hsg hlam] at this) (hpre _ (hJ'.inter hSm))
    ((x.1 : ZMod l), (x.2 : ZMod l)) ((y.1 : ZMod l), (y.2 : ZMod l))
  have h2 := hnear sg lam (T + 2) hsg hlam hlam' (branchEnergy sg lam ⁻¹' (J' \ S))
    (hpre _ (hJ'.diff hSm)) (fun u hu => by
      have h3 : |invDisorder lam * (shiftedEdge lam - sg * branchEnergy sg lam u)| < T + 1 :=
        hJG hu.1
      rw [periodPlane_energy hsg hlam] at h3
      linarith) l hl1 hlL
    ((x.1 : ZMod l), (x.2 : ZMod l)) ((y.1 : ZMod l), (y.2 : ZMod l))
  rw [periodPlane_density hsg hlam, branchSet_preimage hsg hlam] at h1 h2
  rw [hd] at h1
  refine (lintegral_mono fun V => periodPlane_split _ _ S _ V).trans ?_
  rw [lintegral_add_left' (periodPlane_aemeasurable hM (hJ'.inter hSm) _ _ _ _)]
  exact add_le_add h1 h2

/-- The mean variation of `μ_yx` is at most that of the block measure on balls about `y` and
`x`. -/
private theorem periodPlane_entry (M : ℝ) (R : ℕ) (x y : Plane) (S : Set ℝ) :
    ∫⁻ ω, (planeKernel M ω y x).variation S ∂planeLaw ≤
      ∫⁻ ω, (blockMeasure (planeKernel M ω) (pball y R) (pball x R)).variation S ∂planeLaw := by
  refine lintegral_mono fun ω => ?_
  refine VectorMeasure.variation_le_of_forall_eNorm_le (fun E _ => ?_) S
  refine le_trans ?_ (VectorMeasure.eNorm_measure_le_variation _ E)
  have h := PiLp.norm_apply_le (blockMeasure (planeKernel M ω) (pball y R) (pball x R) E)
    (⟨y, periodPlane_mem.2 (by simp [planeDist])⟩, ⟨x, periodPlane_mem.2 (by simp [planeDist])⟩)
  rw [blockMeasure_apply] at h
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- The spectral statement of §10.1 [ss:two-cuts:1] on the plane, from an exponential bound for the
pairs on tori. -/
theorem plane_localized {sg lam T : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 4) {J : Set ℝ} (hJ : MeasurableSet J) (hT : ∀ u ∈ J, 1 + |u| ≤ T)
    {f : ℕ → ℝ≥0∞} {A a : ℝ} (ha : 0 < a)
    (hf : ∀ d, f d ≤ ENNReal.ofReal (A * Real.exp (-(a * d)))) {l₀ : ℕ}
    (h : ToriPairLe sg lam J f l₀) : PlaneLocalized (invDisorder lam) (branchSet sg lam J) := by
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  have hSm : MeasurableSet (branchSet sg lam J) := (measurableSet_branchSet_iff hsg hlam J).2 hJ
  have hvol : volume J ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_Icc_lt_top (a := -T) (b := T)).ne
      (measure_mono fun u hu => ?_)
    have := hT u hu
    exact abs_le.1 (by linarith)
  have hf' : ∀ d, f d ≠ ∞ := fun d => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf d)
  rw [← Set.iUnion_const (ι := ℕ) (branchSet sg lam J)]
  refine planeLocalized_of_variation hM (fun _ => hSm) fun _ => ⟨a / 2, half_pos ha, fun x => ?_⟩
  have hs : Summable fun y : Plane => A * Real.exp (-(a / 2) * planeDist x y) :=
    (Anderson2D.purePoint_summable_exp_planeDist (half_pos ha) x).mul_left A
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hs.tsum_ofReal_ne_top hvol) ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun y => ?_
  have h1 := (periodPlane_entry (invDisorder lam) (10 * scaleLen lam 1) x y
    (branchSet sg lam J)).trans (plane_variation_le hsg hlam hlam' hJ hT hf' h y x).2
  rw [periodPlane_symm y x] at h1
  refine (mul_le_mul' le_rfl (h1.trans (mul_le_mul' (hf _) le_rfl))).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
  congr 4
  ring

/-- (10.3) [disp:two-cuts:3] on the plane, from the same bound on tori. -/
theorem plane_pairLe {sg lam T : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 4) {J : Set ℝ} (hJ : MeasurableSet J) (hT : ∀ u ∈ J, 1 + |u| ≤ T)
    {f : ℕ → ℝ≥0∞} {A a : ℝ} (ha : 0 < a)
    (hf : ∀ d, f d ≤ ENNReal.ofReal (A * Real.exp (-(a * d)))) {l₀ : ℕ}
    (h : ToriPairLe sg lam J f l₀) : Space.plane.PairLe sg lam J f := by
  intro x y
  have hs : ∀ᵐ ω ∂planeLaw, SimpleOn (invDisorder lam) ω (branchSet sg lam J) :=
    (plane_localized hsg hlam hlam' hJ hT ha hf h).mono fun _ hω => hω.2.1
  refine (lintegral_mono_ae (hs.mono fun ω hω => ?_)).trans (plane_variation_le hsg hlam hlam' hJ hT
    (fun d => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf d)) h x y).2
  have hb : ∀ (ψ : Plane → ℂ) (z : Plane), planeBlock ψ z (10 * scaleLen lam 1) =
      Real.sqrt (∑ w ∈ pball z (10 * scaleLen lam 1), ‖ψ w‖ ^ 2) := fun ψ z =>
    (block_pullOn (l := 1) (fun _ => 0) ψ z z _).2.1
  simp only [hb]
  exact planeSum_block_le ((measurableSet_branchSet_iff hsg hlam J).2 hJ) hω _ _

end AndersonEdge
