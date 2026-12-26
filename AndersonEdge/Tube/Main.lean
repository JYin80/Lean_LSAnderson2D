module

public import AndersonEdge.Tube.Lower
public import AndersonEdge.Tube.Tail
public import AndersonEdge.Tube.Upper

/-!
# Arbitrary windows between the two edges

(73.3) [tube:relative] and Theorem 31 [tube:thm].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {sg lam : ℝ}

/-- A window with a point `u > 1` below `c_λ` forces `λ ≤ 1`, §73 [tube:thm]. -/
private theorem tubeMain_lam_le_one (h0 : 0 < lam) {u : ℝ} (hu : 1 < u)
    (h : u ≤ edgeShift lam) : lam ≤ 1 := by
  by_contra hc
  push Not at hc
  have h1 : Real.log (invDisorder lam) ≤ 0 := by
    apply Real.log_nonpos (by unfold invDisorder; positivity)
    unfold invDisorder
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hc.le)
  have h2 : edgeShift lam ≤ 0 := by
    unfold edgeShift
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
  linarith

/-- The exponents `3/4 - 3/20 = 3/5` of (73.3) [tube:relative]. -/
private theorem tubeMain_pow_split {u : ℝ} (hu : 0 < u) :
    u ^ (3 / 4 : ℝ) = u ^ (3 / 5 : ℝ) * Real.sqrt (u ^ (3 / 10 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]; norm_num

/-- The intensity is monotone in the mark on the window, §73 [tube:thm]. -/
private theorem tubeMain_mark_mono {m m' : ℝ → ℕ → ℝ≥0∞} {J : Set ℝ} (X : Space) (M : ℝ)
    (h1 : ∀ e ∈ J, ∀ r, m e r ≤ m' e r) : X.intensity M J m ≤ X.intensity M J m' := by
  cases X with
  | plane =>
    exact lintegral_mono fun ω => tsum_le_tsum fun e => iSup₂_mono fun ψ hψ =>
      mul_le_mul_right (h1 e hψ.1 _) _
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    refine ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun e =>
      iSup₂_mono fun ψ hψ => h1 e hψ.1 _) _

/-- Monotonicity in the condition on energy and radius, §73 [tube:thm]. -/
private theorem tubeMain_ind_mono {F F' : ℝ → ℕ → Prop} {J : Set ℝ} (X : Space) (M : ℝ)
    (h : ∀ e ∈ J, ∀ r, F e r → F' e r) :
    X.intensity M J (Space.ind F) ≤ X.intensity M J (Space.ind F') := by
  refine tubeMain_mark_mono X M fun e he r => ?_
  unfold Space.ind
  split_ifs with a b
  · exact le_rfl
  · exact absurd (h e he r a) b
  · exact zero_le_one
  · exact le_rfl

/-- On a part of the window the intensity is that of the mark cut to the part, (73.3)
[tube:relative]. -/
private theorem tubeMain_ind_restrict {F : ℝ → ℕ → Prop} {J J' : Set ℝ} (X : Space) (M : ℝ) :
    X.intensity M J (Space.ind fun e r => e ∈ J' ∧ F e r) ≤ X.intensity M J' (Space.ind F) := by
  have h1 : ∀ e r, e ∉ J' → Space.ind (fun e r => e ∈ J' ∧ F e r) e r = 0 := by
    intro e r he; simp [Space.ind, he]
  have h2 : ∀ e r, Space.ind (fun e r => e ∈ J' ∧ F e r) e r ≤ Space.ind F e r := by
    intro e r
    unfold Space.ind
    split_ifs with a b
    · exact le_rfl
    · exact absurd a.2 b
    · exact zero_le_one
    · exact le_rfl
  cases X with
  | plane =>
    refine lintegral_mono fun ω => tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
    by_cases he : e ∈ J'
    · exact le_iSup₂_of_le ψ ⟨he, hψ.2⟩ (mul_le_mul_right (h2 e _) _)
    · simp only [h1 e _ he, mul_zero]; exact zero_le
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    refine ENNReal.div_le_div_right (lintegral_mono fun ω => tsum_le_tsum fun e =>
      iSup₂_le fun ψ hψ => ?_) _
    by_cases he : e ∈ J'
    · exact le_iSup₂_of_le ψ ⟨he, hψ.2⟩ (h2 e _)
    · simp only [h1 e _ he]; exact zero_le

/-- An empty window carries no states, §73 [tube:thm]. -/
private theorem tubeMain_intensity_empty (X : Space) (M : ℝ) (m : ℝ → ℕ → ℝ≥0∞) :
    X.intensity M ∅ m = 0 := by
  cases X with
  | plane => simp [Space.intensity, planeSum]
  | torus l hl => simp [Space.intensity, torusSum]

/-- (73.3) [tube:relative]: the radius is compared with the energy of each state. -/
theorem tube_relative : ∀ Q > (0 : ℝ), ∃ dQ u₁ : ℝ, 0 < dQ ∧ 1 < u₁ ∧ ∀ lam : ℝ, 0 < lam →
    ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc u₁ (edgeShift lam), MeasurableSet I →
    ∀ X : Space, (∀ u ∈ I, X.SideGE (4 * Real.sqrt u / lam)) →
      X.intensity (invDisorder lam) (branchSet sg lam I)
          (Space.ind fun e r => (r : ℝ) ≤ dQ / lam * scaledEnergy lam e ^ (3 / 10 : ℝ)) ≤
        X.total (invDisorder lam) (branchSet sg lam I) fun e =>
          ENNReal.ofReal (Real.exp (-Q * scaledEnergy lam e ^ (3 / 5 : ℝ))) := by
  obtain ⟨C₁, uL, hC₁, huL, hL⟩ := tube_lower
  obtain ⟨ds, c, C, uT, hds, hc, hC, huT, hT⟩ := tube_tail
  intro Q hQ
  obtain ⟨d, hd, hd1⟩ : ∃ d : ℝ, 0 < d ∧ (Q + C₁ + 1) * Real.sqrt d ≤ c := by
    refine ⟨(c / (Q + C₁ + 1)) ^ 2, by positivity, ?_⟩
    rw [Real.sqrt_sq (by positivity)]
    exact (mul_div_cancel₀ _ (by positivity)).le
  -- the threshold
  have e1 : ∀ᶠ u : ℝ in Filter.atTop, 2 ≤ d * u ^ (3 / 10 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).const_mul_atTop hd).eventually_ge_atTop 2
  have e2 : ∀ᶠ u : ℝ in Filter.atTop, C * Real.exp (-u ^ (3 / 5 : ℝ)) ≤ 1 := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5))).const_mul C
    rw [mul_zero] at h
    exact h.eventually_le_const one_pos
  have e3 : ∀ᶠ u : ℝ in Filter.atTop,
      d * u ^ (3 / 10 : ℝ) ≤ ds * Real.sqrt u / Real.log u ^ 2 := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).bound
      (Real.sqrt_pos.2 (div_pos hds hd))
    filter_upwards [h, Filter.eventually_gt_atTop 1] with u hu h1
    have hu0 : 0 < u := by linarith
    have hl : 0 < Real.log u := Real.log_pos h1
    rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by positivity)] at hu
    have h2 : Real.log u ^ 2 ≤ ds / d * u ^ (1 / 5 : ℝ) := by
      calc Real.log u ^ 2 ≤ (Real.sqrt (ds / d) * u ^ (1 / 10 : ℝ)) ^ 2 := by gcongr
        _ = ds / d * u ^ (1 / 5 : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
          norm_num
    rw [le_div_iff₀ (by positivity)]
    calc d * u ^ (3 / 10 : ℝ) * Real.log u ^ 2
        ≤ d * u ^ (3 / 10 : ℝ) * (ds / d * u ^ (1 / 5 : ℝ)) := by gcongr
      _ = ds * (u ^ (3 / 10 : ℝ) * u ^ (1 / 5 : ℝ)) := by field_simp
      _ = ds * Real.sqrt u := by rw [← Real.rpow_add hu0, Real.sqrt_eq_rpow]; norm_num
  obtain ⟨u₁, h1⟩ := Filter.eventually_atTop.1 (e1.and (e2.and e3))
  refine ⟨c * d / 2, max u₁ (max uL uT), by positivity,
    lt_max_of_lt_right (lt_max_of_lt_left huL), ?_⟩
  intro lam h0 sg hs I hI hIm X hX
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have ge1 : ∀ u ∈ I, u₁ ≤ u := fun u hu => (le_max_left _ _).trans (hI hu).1
  have geL : ∀ u ∈ I, uL ≤ u := fun u hu =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hI hu).1
  have geT : ∀ u ∈ I, uT ≤ u := fun u hu =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hI hu).1
  have hJ : ∀ {I : Set ℝ}, MeasurableSet I → MeasurableSet (branchSet sg lam I) :=
    fun h => (measurableSet_branchSet_iff hs h0 _).2 h
  have hsc : ∀ u ∈ I, scaledEnergy lam (branchEnergy sg lam u) = u := fun u hu =>
    scaledEnergy_branch hs h0 (by
      have := mul_le_mul_of_nonneg_left (hI hu).2 (sq_nonneg lam)
      unfold shiftedEdge; linarith)
  -- the pieces on which `n` is fixed
  let N : ℝ → ℕ := fun u => ⌊d * u ^ (3 / 10 : ℝ) / lam⌋₊
  have hN : Measurable N := by fun_prop
  let P : ℕ → Set ℝ := fun n => I ∩ N ⁻¹' {n}
  have hPm : ∀ n, MeasurableSet (P n) := fun n => hIm.inter (hN (measurableSet_singleton n))
  have hPu : ⋃ n, P n = I := by ext u; simp [P]
  have hPd : Pairwise (Function.onFun Disjoint P) := fun a b hab =>
    Set.disjoint_left.2 fun u hu hu' => hab (hu.2.symm.trans hu'.2)
  let F : ℝ → ℕ → Prop := fun e r =>
    (r : ℝ) ≤ c * d / 2 / lam * scaledEnergy lam e ^ (3 / 10 : ℝ)
  -- the density
  obtain ⟨ρ, hρm, -, hρ⟩ := X.exists_density hM
  let w : ℝ → ℝ≥0∞ := fun e => ENNReal.ofReal (Real.exp (-Q * scaledEnergy lam e ^ (3 / 5 : ℝ)))
  have hsm : Measurable (scaledEnergy lam) := by unfold scaledEnergy; fun_prop
  have hw : Measurable w := by fun_prop
  have hbm : Measurable (branchEnergy sg lam) := by unfold branchEnergy; fun_prop
  have ae : ∀ᵐ u ∂volume.restrict I,
      ENNReal.ofReal (Real.exp (-C₁ * u ^ (3 / 5 : ℝ))) ≤ ρ (branchEnergy sg lam u) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop) fun S hS _ => ?_
    rw [Measure.restrict_restrict hS]
    have h2 := hL lam h0 sg hs (S ∩ I) (fun u hu => ⟨geL u hu.2, (hI hu.2).2⟩) (hS.inter hIm) X
      fun u hu => hX u hu.2
    rw [hρ _ _ (hJ (hS.inter hIm)) measurable_const, lintegral_branchSet hs h0] at h2
    simp only [one_mul] at h2
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top).1 h2
  have piece : ∀ n, X.intensity (invDisorder lam) (branchSet sg lam (P n)) (Space.ind F) ≤
      ∫⁻ e in branchSet sg lam (P n), w e * ρ e := by
    intro n
    rcases (P n).eq_empty_or_nonempty with he | ⟨v, hv⟩
    · have : branchSet sg lam (P n) = ∅ := by rw [he]; exact Set.image_empty _
      rw [this, tubeMain_intensity_empty]; exact zero_le
    have bn : ∀ u ∈ P n,
        lam * n ≤ d * u ^ (3 / 10 : ℝ) ∧ d * u ^ (3 / 10 : ℝ) / 2 ≤ lam * n := by
      intro u hu
      have hn : ⌊d * u ^ (3 / 10 : ℝ) / lam⌋₊ = n := hu.2
      have h2 := (h1 u (ge1 u hu.1)).1
      have h3 := Nat.floor_le (a := d * u ^ (3 / 10 : ℝ) / lam) (by positivity)
      have h4 := Nat.lt_floor_add_one (d * u ^ (3 / 10 : ℝ) / lam)
      rw [hn] at h3 h4
      rw [le_div_iff₀ h0] at h3
      rw [div_lt_iff₀ h0] at h4
      have h5 := tubeMain_lam_le_one h0 (huL.trans_le (geL u hu.1)) (hI hu.1).2
      constructor <;> nlinarith
    have b1 : 1 ≤ lam * n := by
      have := (h1 v (ge1 v hv.1)).1
      linarith [(bn v hv).2]
    have hb : 0 < lam * n := by linarith
    have t1 := hT lam h0 sg hs (P n) (fun u hu => ⟨geT u hu.1, (hI hu.1).2⟩) (hPm n) X
      (fun u hu => hX u hu.1) n b1
      (fun u hu => (bn u hu).1.trans (h1 u (ge1 u hu.1)).2.2)
    refine (tubeMain_ind_mono X _ ?_).trans (t1.trans ?_)
    · rintro _ ⟨u, hu, rfl⟩ r hr
      refine hr.trans ?_
      rw [hsc u hu.1]
      have := (bn u hu).2
      rw [div_mul_eq_mul_div, div_le_iff₀ h0]
      nlinarith
    · rw [lintegral_branchSet hs h0]
      gcongr ENNReal.ofReal (lam ^ 2) * ?_
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left ae,
        ae_restrict_mem (hPm n)] with u hu hu'
      have hu0 : 0 < u := by linarith [geL u hu'.1]
      refine le_trans ?_ (mul_le_mul_right hu _)
      simp only [w]
      rw [hsc u hu'.1, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := (h1 u (ge1 u hu'.1)).2.1
      have h3 : (Q + C₁ + 1) * u ^ (3 / 5 : ℝ) ≤ c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n) := by
        rw [le_div_iff₀ (Real.sqrt_pos.2 hb), tubeMain_pow_split hu0]
        have h4 : Real.sqrt (lam * n) ≤ Real.sqrt d * Real.sqrt (u ^ (3 / 10 : ℝ)) := by
          rw [← Real.sqrt_mul hd.le]; exact Real.sqrt_le_sqrt (bn u hu').1
        calc (Q + C₁ + 1) * u ^ (3 / 5 : ℝ) * Real.sqrt (lam * n)
            ≤ (Q + C₁ + 1) * u ^ (3 / 5 : ℝ) *
                (Real.sqrt d * Real.sqrt (u ^ (3 / 10 : ℝ))) := by gcongr
          _ = (Q + C₁ + 1) * Real.sqrt d *
                (u ^ (3 / 5 : ℝ) * Real.sqrt (u ^ (3 / 10 : ℝ))) := by ring
          _ ≤ c * (u ^ (3 / 5 : ℝ) * Real.sqrt (u ^ (3 / 10 : ℝ))) := by gcongr
      calc C * Real.exp (-c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))
          ≤ C * Real.exp (-u ^ (3 / 5 : ℝ) + (-Q * u ^ (3 / 5 : ℝ) + -C₁ * u ^ (3 / 5 : ℝ))) := by
            gcongr
            rw [neg_mul, neg_div]; linarith
        _ = C * Real.exp (-u ^ (3 / 5 : ℝ)) *
              (Real.exp (-Q * u ^ (3 / 5 : ℝ)) * Real.exp (-C₁ * u ^ (3 / 5 : ℝ))) := by
            rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ 1 * (Real.exp (-Q * u ^ (3 / 5 : ℝ)) * Real.exp (-C₁ * u ^ (3 / 5 : ℝ))) := by gcongr
        _ = _ := one_mul _
  -- the sum of the pieces
  obtain ⟨Λ, -, -, hΛ⟩ := X.exists_markLaw hM (hJ hIm)
  have hFm : ∀ r : ℕ, Measurable fun e =>
      c * d / 2 / lam * scaledEnergy lam e ^ (3 / 10 : ℝ) := fun _ => by fun_prop
  have hbr : ∀ n, branchSet sg lam (P n) ⊆ branchSet sg lam I := fun n =>
    Set.image_mono Set.inter_subset_left
  have hGm : ∀ n r, Measurable fun e => Space.ind (fun e r => e ∈ branchSet sg lam (P n) ∧ F e r)
      e r := by
    intro n r
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hJ (hPm n)).inter (measurableSet_le measurable_const (hFm r))
  have hdis : Pairwise (Function.onFun Disjoint fun n => branchSet sg lam (P n)) := by
    intro a b hab
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', he⟩
    have : u' = u := by rw [← hsc u' hu'.1, he, hsc u hu.1]
    subst this
    exact Set.disjoint_left.1 (hPd hab) hu hu'
  have hun : ⋃ n, branchSet sg lam (P n) = branchSet sg lam I := by
    unfold branchSet; rw [← Set.image_iUnion, hPu]
  calc X.intensity (invDisorder lam) (branchSet sg lam I) (Space.ind F)
      ≤ X.intensity (invDisorder lam) (branchSet sg lam I) (fun e r => ∑' n,
          Space.ind (fun e r => e ∈ branchSet sg lam (P n) ∧ F e r) e r) := by
        refine tubeMain_mark_mono X _ ?_
        rintro _ ⟨u, hu, rfl⟩ r
        refine le_trans ?_ (le_tsum _ (N u))
        have : branchEnergy sg lam u ∈ branchSet sg lam (P (N u)) := ⟨u, ⟨hu, rfl⟩, rfl⟩
        unfold Space.ind
        simp [this]
    _ = ∑' n, X.intensity (invDisorder lam) (branchSet sg lam I)
          (Space.ind fun e r => e ∈ branchSet sg lam (P n) ∧ F e r) := by
        rw [hΛ _ fun r => Measurable.tsum fun n => hGm n r]
        rw [lintegral_tsum fun n =>
          (measurable_from_prod_countable_left (hGm n)).aemeasurable]
        exact tsum_congr fun n => (hΛ _ (hGm n)).symm
    _ ≤ ∑' n, ∫⁻ e in branchSet sg lam (P n), w e * ρ e :=
        tsum_le_tsum fun n => (tubeMain_ind_restrict X _).trans (piece n)
    _ = ∫⁻ e in branchSet sg lam I, w e * ρ e := by
        rw [← lintegral_iUnion (fun n => hJ (hPm n)) hdis, hun]
    _ = _ := (hρ _ _ (hJ hIm) hw).symm

/-- Theorem 31 [tube:thm]. -/
theorem tube_holds : TubeTarget := by
  obtain ⟨C₁, u₁, hC₁, hu₁, hL⟩ := tube_lower
  obtain ⟨C₂, u₂, hC₂, hu₂, hU⟩ := tube_upper
  obtain ⟨ds, c, C₃, u₃, hds, hc, hC₃, hu₃, hT⟩ := tube_tail
  refine ⟨max u₁ (max u₂ u₃), ds, c, max C₁ (max C₂ C₃), 1, lt_max_of_lt_left hu₁, hds, hc,
    lt_max_of_lt_left hC₁, one_pos, ?_, ?_⟩
  · intro lam h0 _ sg hs I hI hIm X hX
    have sub : ∀ v, v ≤ max u₁ (max u₂ u₃) → I ⊆ Set.Icc v (edgeShift lam) :=
      fun v hv u hu => ⟨hv.trans (hI hu).1, (hI hu).2⟩
    have pos : ∀ u ∈ I, 1 < u := fun u hu =>
      (hu₁.trans_le (le_max_left _ _)).trans_le (hI hu).1
    refine ⟨?_, ?_, fun n hn hr => ?_⟩
    · refine le_trans ?_ (hL lam h0 sg hs I (sub _ (le_max_left _ _)) hIm X hX)
      gcongr ENNReal.ofReal (lam ^ 2) * ?_
      refine setLIntegral_mono' hIm fun u hu => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : 0 ≤ u ^ (3 / 5 : ℝ) := Real.rpow_nonneg (by linarith [pos u hu]) _
      have := mul_le_mul_of_nonneg_right (le_max_left C₁ (max C₂ C₃)) h1
      linarith
    · refine (hU lam h0 sg hs I (sub _ ((le_max_left _ _).trans (le_max_right _ _))) hIm X
        hX).trans ?_
      gcongr ENNReal.ofReal (lam ^ 2) * ?_
      refine setLIntegral_mono' hIm fun u hu => ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 ≤ u ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith [pos u hu]) _
      have h2 : C₂ ≤ max C₁ (max C₂ C₃) := (le_max_left _ _).trans (le_max_right _ _)
      gcongr
    · refine (hT lam h0 sg hs I (sub _ ((le_max_right _ _).trans (le_max_right _ _))) hIm X hX n hn
        hr).trans ?_
      gcongr ENNReal.ofReal (lam ^ 2) * ?_
      refine setLIntegral_mono' hIm fun u hu => ENNReal.ofReal_le_ofReal ?_
      have h2 : C₃ ≤ max C₁ (max C₂ C₃) := (le_max_right _ _).trans (le_max_right _ _)
      gcongr
  · intro Q hQ
    obtain ⟨dQ, u, hd, hu, h⟩ := tube_relative Q hQ
    exact ⟨dQ, u, 1, hd, hu, one_pos,
      fun lam h0 _ sg hs I hI hIm X hX => h lam h0 sg hs I hI hIm X hX⟩

end AndersonEdge
