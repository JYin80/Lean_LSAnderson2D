module

public import AndersonEdge.Count.Branch
public import AndersonEdge.Count.MarkLaw

/-!
# Small radii on a window near the free edge

The bound (68.8) [disp:lower:7] on strips of width two as a proposition, the window
`±(4 + δ + λ² J)` of Theorem 34 [up:thm] in the linear coordinate, and the resulting bound on the
window.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The first bound of (68.8) [disp:lower:7] with the constant `c = c_*` and the cutoffs `lam₀`,
`u₀`, `d₀`: with `T = c u` the states with `λ r ≤ e^{.29 T}` have intensity at most
`λ² |I| e^{-39 T}` in every Borel window `I` of the strip `[u - 1, u + 1]`, on tori of either
parity with `λ l ≥ 3 e^{6 c (u + 1)}` and on the plane, for both signs. The condition
`λ² (u - c_λ) ≤ d₀` is the region of Theorem 1 [th:scales] (i) at the centre of the strip. -/
def SmallRadiusAt (c lam₀ u₀ d₀ : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ u : ℝ, u₀ ≤ u →
    lam ^ 2 * (u - edgeShift lam) ≤ d₀ → ∀ I ⊆ Set.Icc (u - 1) (u + 1), MeasurableSet I →
    ∀ X : Space, X.SideGE (3 * Real.exp (6 * (c * (u + 1))) / lam) →
      X.intensity (invDisorder lam) (branchSet sg lam I)
          (Space.ind fun _ r => lam * r ≤ Real.exp (0.29 * (c * u))) ≤
        ENNReal.ofReal (lam ^ 2 * Real.exp (-39 * (c * u))) * volume I

/-- The first bound of (68.8) [disp:lower:7] with fixed constants; `c_* < 1/10` as in
§68 [lower]. -/
def SmallRadiusBound : Prop :=
  ∃ c lam₀ u₀ d₀ : ℝ, 0 < c ∧ c < 1 / 10 ∧ 0 < lam₀ ∧ 0 < d₀ ∧ SmallRadiusAt c lam₀ u₀ d₀

/-- The window `±(4 + δ + λ² J)` of Theorem 34 [up:thm] is the image of `s - J` on the branch, with
`s = c_λ - δ/λ²`; its width is `λ² |J|`, and it is Borel if `J` is. -/
theorem freeWindow_branch {sg lam δ : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (J : Set ℝ) :
    freeWindow sg lam δ J =
        branchSet sg lam ((fun t => edgeShift lam - δ / lam ^ 2 - t) '' J) ∧
      volume (freeWindow sg lam δ J) = ENNReal.ofReal (lam ^ 2) * volume J ∧
      (MeasurableSet J → MeasurableSet (freeWindow sg lam δ J)) := by
  have h1 : freeWindow sg lam δ J =
      branchSet sg lam ((fun t => edgeShift lam - δ / lam ^ 2 - t) '' J) := by
    rw [freeWindow, branchSet, Set.image_image]
    refine Set.image_congr fun t _ => ?_
    rw [branchEnergy, shiftedEdge]
    field_simp
    ring
  have h2 : (fun t => edgeShift lam - δ / lam ^ 2 - t) '' J =
      (fun t => edgeShift lam - δ / lam ^ 2 - t) ⁻¹' J :=
    congrFun (Set.image_eq_preimage_of_inverse (fun t => sub_sub_cancel _ t)
      fun t => sub_sub_cancel _ t) J
  refine ⟨h1, ?_, fun hJ => ?_⟩
  · rw [h1, volume_branchSet hsg hlam, h2,
      ((Homeomorph.subLeft _).toMeasurableEquiv.measurableEmbedding |>
        (Measure.measurePreserving_sub_left volume _).measure_preimage_emb)]
  · rw [h1, measurableSet_branchSet_iff hsg hlam, h2]
    exact measurable_const.sub measurable_id hJ

/-- The intensity (2.4) [eq:intensity] is monotone in the window and in the mark. -/
theorem Space.intensity_mono (X : Space) (M : ℝ) {J J' : Set ℝ} (hJ : J ⊆ J')
    {m m' : ℝ → ℕ → ℝ≥0∞} (hm : ∀ e ∈ J, ∀ r, m e r ≤ m' e r) :
    X.intensity M J m ≤ X.intensity M J' m' := by
  cases X with
  | plane =>
    refine lintegral_mono fun ω => tsum_le_tsum fun e => iSup_mono fun ψ => ?_
    exact iSup_le fun h => le_iSup_of_le ⟨hJ h.1, h.2⟩ (mul_le_mul' le_rfl (hm e h.1 _))
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    refine ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun e =>
      iSup_mono fun ψ => ?_) _
    exact iSup_le fun h => le_iSup_of_le ⟨hJ h.1, h.2⟩ (hm e h.1 _)

/-- The intensity (2.4) [eq:intensity] is subadditive over finitely many Borel windows. -/
theorem Space.intensity_biUnion_le (X : Space) {M : ℝ} (hM : 0 < M) {n : ℕ} {J : ℕ → Set ℝ}
    (hJ : ∀ k < n, MeasurableSet (J k)) {m : ℝ → ℕ → ℝ≥0∞} (hm : ∀ r, Measurable fun e => m e r) :
    X.intensity M (⋃ k ∈ Finset.range n, J k) m ≤ ∑ k ∈ Finset.range n, X.intensity M (J k) m := by
  classical
  have hU : MeasurableSet (⋃ k ∈ Finset.range n, J k) :=
    Finset.measurableSet_biUnion _ fun k hk => hJ k (Finset.mem_range.1 hk)
  obtain ⟨Λ, -, hΛ, h⟩ := X.exists_markLaw hM hU
  have hi : ∀ k ∈ Finset.range n, ∀ r, Measurable fun e => (J k).indicator (fun e => m e r) e :=
    fun k hk r => (hm r).indicator (hJ k (Finset.mem_range.1 hk))
  calc X.intensity M (⋃ k ∈ Finset.range n, J k) m = ∫⁻ p, m p.1 p.2 ∂Λ := h m hm
    _ ≤ ∫⁻ p, ∑ k ∈ Finset.range n, (J k).indicator (fun e => m e p.2) p.1 ∂Λ := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hΛ] with p hp
        obtain ⟨k, hk, hpk⟩ := Set.mem_iUnion₂.1 (not_not.1 hp)
        exact (Set.indicator_of_mem hpk _).ge.trans
          (Finset.single_le_sum (f := fun k => (J k).indicator (fun e => m e p.2) p.1)
            (fun _ _ => zero_le) hk)
    _ = ∑ k ∈ Finset.range n, ∫⁻ p, (J k).indicator (fun e => m e p.2) p.1 ∂Λ :=
        lintegral_finsetSum' _ fun k hk =>
          (measurable_from_prod_countable_left
            (f := fun p : ℝ × ℕ => (J k).indicator (fun e => m e p.2) p.1) (hi k hk)).aemeasurable
    _ ≤ _ := Finset.sum_le_sum fun k hk => by
        rw [← h _ (hi k hk)]
        cases X with
        | plane =>
          refine lintegral_mono fun ω => tsum_le_tsum fun e => iSup_mono fun ψ =>
            iSup_le fun hψ => ?_
          by_cases he : e ∈ J k
          · exact le_iSup_of_le ⟨he, hψ.2⟩ (by
              dsimp only
              rw [Set.indicator_of_mem he])
          · dsimp only
            rw [Set.indicator_of_notMem he, mul_zero]
            exact zero_le
        | torus l hl =>
          have : NeZero l := ⟨hl.ne'⟩
          refine ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun e =>
            iSup_mono fun ψ => iSup_le fun hψ => ?_) _
          by_cases he : e ∈ J k
          · exact le_iSup_of_le ⟨he, hψ.2⟩ (by
              dsimp only
              rw [Set.indicator_of_mem he])
          · dsimp only
            rw [Set.indicator_of_notMem he]
            exact zero_le

/-- The strips in the proof of Theorem 34 [up:thm]: `s - J`, for `J` in `[-B, B]`, is a finite union
of Borel sets in strips of width two with centres in `[s - B + 1, s + B + 1]`. The number of strips
is at most `B + 1`, and the total length is `|J|`; a piece may be a null set. -/
theorem exists_strips {B : ℝ} (hB : 0 < B) (s : ℝ) {J : Set ℝ} (hJB : J ⊆ Set.Icc (-B) B)
    (hJ : MeasurableSet J) : ∃ (n : ℕ) (u : ℕ → ℝ) (I : ℕ → Set ℝ), (n : ℝ) ≤ B + 1 ∧
      (fun t => s - t) '' J = ⋃ k ∈ Finset.range n, I k ∧
      (∀ k < n, MeasurableSet (I k) ∧ I k ⊆ Set.Icc (u k - 1) (u k + 1) ∧ s - B + 1 ≤ u k ∧
        u k ≤ s + B + 1) ∧
      ∑ k ∈ Finset.range n, volume (I k) = volume J := by
  have h2 : (fun t => s - t) '' J = (fun t => s - t) ⁻¹' J :=
    congrFun (Set.image_eq_preimage_of_inverse (fun t => sub_sub_cancel _ t)
      fun t => sub_sub_cancel _ t) J
  have hm : MeasurableSet ((fun t => s - t) '' J) := by
    rw [h2]
    exact measurable_const.sub measurable_id hJ
  have hv : volume ((fun t => s - t) '' J) = volume J := by
    rw [h2, ((Homeomorph.subLeft _).toMeasurableEquiv.measurableEmbedding |>
      (Measure.measurePreserving_sub_left volume _).measure_preimage_emb)]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ k, u k = s - B + 1 + 2 * k := ⟨_, fun _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℕ → Set ℝ, ∀ k, I k =
      (fun t => s - t) '' J ∩ Set.Ico (u k - 1) (u k + 1) := ⟨_, fun _ => rfl⟩
  have hfl := Nat.floor_le hB.le
  have hfl' := Nat.lt_floor_add_one B
  have hIm : ∀ k, MeasurableSet (I k) := fun k => by
    rw [hI]
    exact hm.inter measurableSet_Ico
  have hdis : ∀ i j : ℕ, i < j → Disjoint (I i) (I j) := fun i j hij => by
    rw [hI, hI, Set.disjoint_left]
    intro x hx hy
    have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h4 := hx.2.2
    have h5 := hy.2.1
    rw [hu] at h4 h5
    linarith
  have hun : (fun t => s - t) '' J = ⋃ k ∈ Finset.range (⌊B⌋₊ + 1), I k := by
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion₂_subset fun k _ => ?_)
    · obtain ⟨t, ht, rfl⟩ := hx
      have h3 := hJB ht
      have h4 : 0 ≤ (B - t) / 2 := by linarith [h3.2]
      have h5 := Nat.floor_le h4
      have h6 := Nat.lt_floor_add_one ((B - t) / 2)
      refine Set.mem_iUnion₂.2 ⟨⌊(B - t) / 2⌋₊, Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.floor_le_floor (by linarith [h3.1]))), ?_⟩
      rw [hI, hu]
      exact ⟨⟨t, ht, rfl⟩, by linarith, by linarith⟩
    · rw [hI]
      exact Set.inter_subset_left
  refine ⟨⌊B⌋₊ + 1, u, I, by push_cast; linarith, hun, fun k hk => ⟨hIm k, ?_, ?_, ?_⟩, ?_⟩
  · rw [hI]
    exact Set.inter_subset_right.trans Set.Ico_subset_Icc_self
  · rw [hu]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have : (k : ℝ) ≤ ⌊B⌋₊ := by exact_mod_cast Nat.lt_succ_iff.1 hk
    rw [hu]
    linarith
  · rw [← hv, hun, measure_biUnion_finset (fun i _ j _ hij => ?_) fun k _ => hIm k]
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdis i j h
    · exact (hdis j i h).symm

/-- The hypotheses of (68.8) [disp:lower:7] on the strips of Theorem 34 [up:thm]: for
`s = c_λ - δ/λ²` large and `δ ≥ 0`, `λ` is small, every centre `u` in `[s - B + 1, s + B + 1]` is
in the allowed region, and the side `λ⁻³` is larger than the sides required by (68.8) and by
(5.10) [pt:smallcores]. -/
theorem radius_scales {c lam₀ u₀ d₀ r₀ B : ℝ} (hc : c < 1 / 10) (hl₀ : 0 < lam₀) (hd₀ : 0 < d₀) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → 0 ≤ δ → s₀ ≤ edgeShift lam - δ / lam ^ 2 →
      lam ≤ lam₀ ∧ r₀ / lam ≤ lam ^ (-3 : ℤ) ∧
      ∀ u : ℝ, edgeShift lam - δ / lam ^ 2 - B + 1 ≤ u →
        u ≤ edgeShift lam - δ / lam ^ 2 + B + 1 → u₀ ≤ u ∧ lam ^ 2 * (u - edgeShift lam) ≤ d₀ ∧
          3 * Real.exp (6 * (c * (u + 1))) / lam ≤ lam ^ (-3 : ℤ) := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = 2 + |u₀| + 2 * |B| + 1 / lam₀ + (|B| + 1) / d₀ + |r₀| := ⟨_, rfl⟩
  have p1 := abs_nonneg u₀
  have p2 := abs_nonneg B
  have p3 := abs_nonneg r₀
  have p4 : 0 < 1 / lam₀ := by positivity
  have p5 : 0 < (|B| + 1) / d₀ := by positivity
  refine ⟨s₀, by rw [hs₀]; linarith, fun lam δ hlam hδ hs => ?_⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = edgeShift lam - δ / lam ^ 2 := ⟨_, rfl⟩
  rw [← hsd] at hs ⊢
  have hδ' : 0 ≤ δ / lam ^ 2 := by positivity
  have hsc : s ≤ edgeShift lam := by linarith
  have hs1 : 2 ≤ s := by linarith
  have hπ := Real.pi_gt_three
  -- `λ ≤ e^{-2πs}`
  have hle : lam ≤ Real.exp (-(2 * Real.pi * s)) := by
    rw [edgeShift, invDisorder, Real.log_inv, Real.log_pow] at hsc
    rw [← Real.log_le_iff_le_exp hlam]
    have : 1 / (4 * Real.pi) * -(((2 : ℕ) : ℝ) * Real.log lam) =
        -(Real.log lam) / (2 * Real.pi) := by push_cast; field_simp; ring
    rw [this, le_div_iff₀ (by positivity)] at hsc
    linarith
  have h6s : lam ≤ Real.exp (-(6 * s)) := hle.trans (Real.exp_le_exp.2 (by nlinarith))
  -- `λ s ≤ 1`
  have hls : lam * s ≤ 1 := by
    have h1 : s ≤ Real.exp (6 * s) := by linarith [Real.add_one_le_exp (6 * s)]
    calc lam * s ≤ Real.exp (-(6 * s)) * Real.exp (6 * s) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have hl1 : lam ≤ 1 := by nlinarith
  have h2 : lam ^ 2 ≤ lam := by nlinarith
  have hcube : lam ^ (-3 : ℤ) = 1 / lam ^ 2 / lam := by
    rw [zpow_neg, zpow_ofNat]
    field_simp
  refine ⟨?_, ?_, fun u hu1 hu2 => ⟨?_, ?_, ?_⟩⟩
  · have h3 : lam * (1 / lam₀) ≤ 1 := (by gcongr; linarith : _ ≤ lam * s).trans hls
    rwa [mul_one_div, div_le_one hl₀] at h3
  · rw [hcube]
    refine div_le_div_of_nonneg_right ?_ hlam.le
    rw [le_div_iff₀ (by positivity)]
    have h3 : |r₀| * lam ^ 2 ≤ s * lam := by gcongr; linarith
    nlinarith [le_abs_self r₀, sq_nonneg lam]
  · linarith [le_abs_self u₀, le_abs_self B]
  · have h3 : lam * ((|B| + 1) / d₀) ≤ 1 := (by gcongr; linarith : _ ≤ lam * s).trans hls
    rw [mul_div_assoc', div_le_one hd₀] at h3
    have h4 : lam ^ 2 * (u - edgeShift lam) ≤ lam ^ 2 * (|B| + 1) := by
      gcongr
      linarith [le_abs_self B]
    nlinarith
  · rw [hcube]
    refine div_le_div_of_nonneg_right ?_ hlam.le
    rw [le_div_iff₀ (by positivity)]
    have h3 : lam ^ 2 ≤ Real.exp (-(6 * s)) ^ 2 := pow_le_pow_left₀ hlam.le h6s 2
    have h4 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hu0 : 0 ≤ u + 1 := by linarith [le_abs_self B]
    have h5 : 6 * (c * (u + 1)) ≤ 0.6 * (u + 1) := by nlinarith
    calc 3 * Real.exp (6 * (c * (u + 1))) * lam ^ 2
        ≤ Real.exp 2 * Real.exp (0.6 * (u + 1)) * Real.exp (-(6 * s)) ^ 2 := by gcongr
      _ = Real.exp (2 + 0.6 * (u + 1) + 2 * -(6 * s)) := by
          rw [Real.exp_add, Real.exp_add, two_mul (-(6 * s)), Real.exp_add]
          ring
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith [le_abs_self B]

/-- The middle range of (74.3) [up:radius] and the mass in (74.4) [flow:radius]: the first bound of
(68.8) [disp:lower:7], applied on finitely many strips to the window `±(4 + δ + λ² J)`. The
threshold depends on `B`, not on `J`. -/
theorem window_small_radius {c lam₀ u₀ d₀ B : ℝ} (hc : 0 < c) (hc' : c < 1 / 10) (hl₀ : 0 < lam₀)
    (hd₀ : 0 < d₀) (hB : 0 < B) (h : SmallRadiusAt c lam₀ u₀ d₀) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → 0 ≤ δ → s₀ ≤ edgeShift lam - δ / lam ^ 2 →
      ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B, MeasurableSet J →
      ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) → ∀ R : ℝ,
        lam * R ≤ Real.exp (0.29 * (c * (edgeShift lam - δ / lam ^ 2 - B + 1))) →
        X.intensity (invDisorder lam) (freeWindow sg lam δ J) (Space.ind fun _ r => r ≤ R) ≤
          ENNReal.ofReal (lam ^ 2 * (Real.exp (39 * (c * (B - 1))) *
            Real.exp (-39 * (c * (edgeShift lam - δ / lam ^ 2))))) * volume J := by
  classical
  obtain ⟨s₀, hs₀, hsc⟩ := radius_scales (u₀ := u₀) (r₀ := 1) (B := B) hc' hl₀ hd₀
  refine ⟨s₀, hs₀, fun lam δ hlam hδ hs sg hsg J hJB hJ X hX R hR => ?_⟩
  obtain ⟨h1, -, h2⟩ := hsc lam δ hlam hδ hs
  obtain ⟨s, hsd⟩ : ∃ s, s = edgeShift lam - δ / lam ^ 2 := ⟨_, rfl⟩
  rw [← hsd] at hR h2 ⊢
  obtain ⟨n, u, I, -, hun, hI, hvol⟩ := exists_strips hB s hJB hJ
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hW : freeWindow sg lam δ J = ⋃ k ∈ Finset.range n, branchSet sg lam (I k) := by
    rw [(freeWindow_branch hsg hlam J).1, ← hsd, hun]
    exact Set.image_iUnion₂ _ _
  have hmeas : ∀ F : ℕ → Prop, ∀ r, Measurable fun e : ℝ => Space.ind (fun _ r => F r) e r :=
    fun F r => by unfold Space.ind; exact measurable_const
  rw [hW]
  refine (X.intensity_biUnion_le hM (fun k hk =>
    (measurableSet_branchSet_iff hsg hlam _).2 (hI k hk).1) (hmeas fun r => (r : ℝ) ≤ R)).trans ?_
  rw [← hvol, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hIm, hIu, hu1, hu2⟩ := hI k (Finset.mem_range.1 hk)
  obtain ⟨h3, h4, h5⟩ := h2 (u k) hu1 hu2
  have hside : X.SideGE (3 * Real.exp (6 * (c * (u k + 1))) / lam) := by
    cases X with
    | plane => exact trivial
    | torus l hl => exact h5.trans hX
  refine (X.intensity_mono _ subset_rfl fun e _ r => ?_).trans
    ((h lam hlam h1 sg hsg (u k) h3 h4 (I k) hIu hIm X hside).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
  · unfold Space.ind
    by_cases hr : (r : ℝ) ≤ R
    · rw [ite_eq_left hr, ite_eq_left]
      refine (mul_le_mul_of_nonneg_left hr hlam.le).trans (hR.trans (Real.exp_le_exp.2 ?_))
      gcongr
    · rw [ite_eq_right hr]
      exact zero_le
  · rw [← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg lam)
    nlinarith

end AndersonEdge
