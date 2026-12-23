module

public import Anderson2D.Forest.Traversal
public import Anderson2D.Return.JointSteps
public import Mathlib.Probability.Process.Filtration

/-!
# The tree cutoff and the union over the forest

The integrated form of the joint failure bound (29.3), its backward integration over the
levels, the tree cutoff (29.9) and the union over levels, roots and sizes (29.10).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Anderson2D.Forest

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-- Adapter for (29.3): a joint failure bound `e^{-c₁ q(i)}` for each value `i` of an
incoming-measurable prescription gives the integrated bound with the random rate. -/
theorem stepBound_of_joint {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Finite ι] (P : Measure Ω)
    (Finc : MeasurableSpace Ω) (hle : Finc ≤ mΩ) (presc : Ω → ι)
    (hpresc : ∀ i, MeasurableSet[Finc] (presc ⁻¹' {i})) (Fail : Set Ω) (q : ι → ℝ) (c₁ : ℝ)
    (hjoint : ∀ i, @Return.JointFailureBound Ω mΩ P Finc (Fail ∩ presc ⁻¹' {i})
      (Real.exp (-(c₁ * q i)))) (E : Set Ω) (hE : MeasurableSet[Finc] E) :
    P (E ∩ Fail) ≤ ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-(c₁ * q (presc ω)))) ∂P := by
  have hA : ∀ i, MeasurableSet[mΩ] (presc ⁻¹' {i}) := fun i => hle _ (hpresc i)
  have hEm : MeasurableSet[mΩ] E := hle _ hE
  have hcover : E ∩ Fail = ⋃ i, (E ∩ presc ⁻¹' {i}) ∩ (Fail ∩ presc ⁻¹' {i}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨presc ω, ⟨h1, rfl⟩, h2, rfl⟩
    · rintro ⟨i, ⟨h1, _⟩, h2, _⟩
      exact ⟨h1, h2⟩
  have hunion : E = ⋃ i, E ∩ presc ⁻¹' {i} := by
    ext ω
    simp
  have hdisj : Pairwise (Function.onFun Disjoint fun i => E ∩ presc ⁻¹' {i}) := by
    intro i j hij
    exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      ((Set.disjoint_singleton.2 hij).preimage presc)
  calc P (E ∩ Fail) ≤ ∑' i, P ((E ∩ presc ⁻¹' {i}) ∩ (Fail ∩ presc ⁻¹' {i})) := by
        rw [hcover]
        exact measure_iUnion_le _
    _ ≤ ∑' i, ∫⁻ ω in E ∩ presc ⁻¹' {i},
          ENNReal.ofReal (Real.exp (-(c₁ * q (presc ω)))) ∂P := by
        refine tsum_le_tsum fun i => ?_
        refine (hjoint i _ (hE.inter (hpresc i))).trans_eq ?_
        rw [← setLIntegral_const]
        refine setLIntegral_congr_fun (hEm.inter (hA i)) fun ω hω => ?_
        have hω' : presc ω = i := hω.2
        simp only [hω']
    _ = ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-(c₁ * q (presc ω)))) ∂P := by
        rw [← lintegral_iUnion (μ := P) (fun i => hEm.inter (hA i)) hdisj, ← hunion]

/-- Backward integration of (29.3), §29.3: if at each level `h` the
failure event `Fail h ⊆ Adm h` (measurable at `h + 1`) has conditional probability at most
`e^{-c₁ Q_h}` on admissible incoming events, with `Q_h` measurable at level `0`, then for every
event `E` of level `0`, `P(E ∩ ⋂_{h<r} Fail h) ≤ ∫_E e^{-c₁ Σ_{h<r} Q_h}`. -/
theorem failure_tower {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (Adm Fail : ℕ → Set Ω) (Q : ℕ → Ω → ℝ) (c₁ : ℝ)
    (hAdm : ∀ h, MeasurableSet[ℱ h] (Adm h)) (hFailAdm : ∀ h, Fail h ⊆ Adm h)
    (hFail : ∀ h, MeasurableSet[ℱ (h + 1)] (Fail h)) (hQ : ∀ h, Measurable[ℱ 0] (Q h))
    (hstep : ∀ h, ∀ E, MeasurableSet[ℱ h] E → E ⊆ Adm h →
      P (E ∩ Fail h) ≤ ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-(c₁ * Q h ω))) ∂P)
    (r : ℕ) (E : Set Ω) (hE : MeasurableSet[ℱ 0] E) :
    P (E ∩ ⋂ h ∈ Finset.range r, Fail h) ≤
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-(c₁ * ∑ h ∈ Finset.range r, Q h ω))) ∂P := by
  have hm : ℱ 0 ≤ mΩ := ℱ.le 0
  have he : ∀ h, Measurable[ℱ 0] fun ω => ENNReal.ofReal (Real.exp (-(c₁ * Q h ω))) :=
    fun h => ((hQ h).const_mul c₁).neg.exp.ennreal_ofReal
  have step : ∀ h (F : Set Ω), MeasurableSet[ℱ h] F → F ⊆ Adm h → ∀ g : Ω → ℝ≥0∞,
      Measurable[ℱ 0] g → ∫⁻ ω in F ∩ Fail h, g ω ∂P ≤
        ∫⁻ ω in F, ENNReal.ofReal (Real.exp (-(c₁ * Q h ω))) * g ω ∂P := by
    intro h F hF hFA g hg
    have hle : (P.restrict (F ∩ Fail h)).trim hm ≤
        ((P.restrict F).withDensity
          fun ω => ENNReal.ofReal (Real.exp (-(c₁ * Q h ω)))).trim hm := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
        Measure.restrict_apply (hm s hs), withDensity_apply _ (hm s hs),
        Measure.restrict_restrict (hm s hs), ← Set.inter_assoc]
      exact hstep h (s ∩ F) ((ℱ.mono (Nat.zero_le h) s hs).inter hF)
        (Set.inter_subset_right.trans hFA)
    calc ∫⁻ ω in F ∩ Fail h, g ω ∂P = ∫⁻ ω, g ω ∂((P.restrict (F ∩ Fail h)).trim hm) :=
          (lintegral_trim hm hg).symm
      _ ≤ ∫⁻ ω, g ω ∂(((P.restrict F).withDensity
            fun ω => ENNReal.ofReal (Real.exp (-(c₁ * Q h ω)))).trim hm) :=
          lintegral_mono' hle le_rfl
      _ = ∫⁻ ω, g ω ∂((P.restrict F).withDensity
            fun ω => ENNReal.ofReal (Real.exp (-(c₁ * Q h ω)))) := lintegral_trim hm hg
      _ = ∫⁻ ω in F, ENNReal.ofReal (Real.exp (-(c₁ * Q h ω))) * g ω ∂P :=
          lintegral_withDensity_eq_lintegral_mul _ ((he h).mono hm le_rfl) (hg.mono hm le_rfl)
  have hGm : ∀ r, MeasurableSet[ℱ r] (⋂ h ∈ Finset.range r, Fail h) := fun r =>
    Finset.measurableSet_biInter _ fun h hh => ℱ.mono (Finset.mem_range.1 hh) _ (hFail h)
  have key : ∀ r, ∀ g : Ω → ℝ≥0∞, Measurable[ℱ 0] g → ∀ E, MeasurableSet[ℱ 0] E →
      ∫⁻ ω in E ∩ ⋂ h ∈ Finset.range r, Fail h, g ω ∂P ≤
        ∫⁻ ω in E, g ω *
          ENNReal.ofReal (Real.exp (-(c₁ * ∑ h ∈ Finset.range r, Q h ω))) ∂P := by
    intro r
    induction r with
    | zero =>
      intro g _ E _
      simp
    | succ r ih =>
      intro g hg E hE
      have hGs : E ∩ ⋂ h ∈ Finset.range (r + 1), Fail h =
          (E ∩ (⋂ h ∈ Finset.range r, Fail h) ∩ Adm r) ∩ Fail r := by
        ext ω
        simp only [Finset.range_add_one, Finset.mem_insert, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨hω, hω'⟩
          exact ⟨⟨⟨hω, fun h hh => hω' h (Or.inr hh)⟩, hFailAdm r (hω' r (Or.inl rfl))⟩,
            hω' r (Or.inl rfl)⟩
        · rintro ⟨⟨⟨hω, hω'⟩, _⟩, hf⟩
          refine ⟨hω, fun h hh => ?_⟩
          rcases hh with rfl | hh
          · exact hf
          · exact hω' h hh
      have hF : MeasurableSet[ℱ r] (E ∩ (⋂ h ∈ Finset.range r, Fail h) ∩ Adm r) :=
        ((ℱ.mono (Nat.zero_le r) _ hE).inter (hGm r)).inter (hAdm r)
      calc ∫⁻ ω in E ∩ ⋂ h ∈ Finset.range (r + 1), Fail h, g ω ∂P
          = ∫⁻ ω in (E ∩ (⋂ h ∈ Finset.range r, Fail h) ∩ Adm r) ∩ Fail r, g ω ∂P := by
            rw [hGs]
        _ ≤ ∫⁻ ω in E ∩ (⋂ h ∈ Finset.range r, Fail h) ∩ Adm r,
              ENNReal.ofReal (Real.exp (-(c₁ * Q r ω))) * g ω ∂P :=
            step r _ hF Set.inter_subset_right g hg
        _ ≤ ∫⁻ ω in E ∩ ⋂ h ∈ Finset.range r, Fail h,
              ENNReal.ofReal (Real.exp (-(c₁ * Q r ω))) * g ω ∂P :=
            lintegral_mono_set Set.inter_subset_left
        _ ≤ ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-(c₁ * Q r ω))) * g ω *
              ENNReal.ofReal (Real.exp (-(c₁ * ∑ h ∈ Finset.range r, Q h ω))) ∂P :=
            ih _ ((he r).mul hg) E hE
        _ = ∫⁻ ω in E, g ω *
              ENNReal.ofReal (Real.exp (-(c₁ * ∑ h ∈ Finset.range (r + 1), Q h ω))) ∂P := by
            refine lintegral_congr fun ω => ?_
            rw [Finset.sum_range_succ, mul_add, neg_add, Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_pos _).le]
            ring
  have := key r (fun _ => 1) measurable_const E hE
  simpa only [one_mul, setLIntegral_one] using this

/-- (29.9): with the sparse moment (29.1) on a warm event `Good`, the
integrated failure bound on warm events, `Inc ⊆ Good`, and `4 𝒟 ≤ A_r` on `Good`, where
`A_r = a B + c₁ F + λ s`, one has `P(Inc, A_r > u) ≤ exp(-𝒟 - u / 2 - λ s / 4)`. -/
theorem tree_cutoff {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : MeasurableSpace Ω) (hW : W ≤ mΩ) (Bs F : Ω → ℝ) (Good Inc : Set Ω)
    {a c₁ lam s D u : ℝ} (ha : 0 ≤ a) (hc₁ : 0 ≤ c₁)
    (hBs : Measurable[W] Bs) (hF : Measurable[W] F) (hGood : MeasurableSet[W] Good)
    (hBs0 : ∀ ω, 0 ≤ Bs ω) (hF0 : ∀ ω, 0 ≤ F ω)
    (hsparse : ∫⁻ ω in Good, ENNReal.ofReal (Real.exp (a * Bs ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (-(lam * s))))
    (hjoint : ∀ E, MeasurableSet[W] E →
      P (Inc ∩ E) ≤ ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-(c₁ * F ω))) ∂P)
    (hInc : Inc ⊆ Good) (htree : ∀ ω ∈ Good, 4 * D ≤ a * Bs ω + c₁ * F ω + lam * s) :
    P (Inc ∩ {ω | u < a * Bs ω + c₁ * F ω + lam * s}) ≤
      ENNReal.ofReal (Real.exp (-D - u / 2 - lam * s / 4)) := by
  have hAm : Measurable[W] fun ω => a * Bs ω + c₁ * F ω + lam * s :=
    ((hBs.const_mul a).add (hF.const_mul c₁)).add_const _
  have hEW : MeasurableSet[W] (Good ∩ {ω | u < a * Bs ω + c₁ * F ω + lam * s}) :=
    hGood.inter (hAm measurableSet_Ioi)
  have hset : Inc ∩ {ω | u < a * Bs ω + c₁ * F ω + lam * s} =
      Inc ∩ (Good ∩ {ω | u < a * Bs ω + c₁ * F ω + lam * s}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hInc h1, h2⟩
    · rintro ⟨h1, _, h2⟩
      exact ⟨h1, h2⟩
  have hBsm : Measurable[mΩ] Bs := hBs.mono hW le_rfl
  have hpt : ∀ ω ∈ Good ∩ {ω | u < a * Bs ω + c₁ * F ω + lam * s},
      ENNReal.ofReal (Real.exp (-(c₁ * F ω))) ≤ ENNReal.ofReal (Real.exp (a * Bs ω)) *
        ENNReal.ofReal (Real.exp (lam * s) * Real.exp (-D - u / 2 - lam * s / 4)) := by
    rintro ω ⟨hG, hu⟩
    have hu' : u < a * Bs ω + c₁ * F ω + lam * s := hu
    have h4 := htree ω hG
    have hB := mul_nonneg ha (hBs0 ω)
    have hFF := mul_nonneg hc₁ (hF0 ω)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    linarith
  calc P (Inc ∩ {ω | u < a * Bs ω + c₁ * F ω + lam * s})
      = P (Inc ∩ (Good ∩ {ω | u < a * Bs ω + c₁ * F ω + lam * s})) := by rw [hset]
    _ ≤ ∫⁻ ω in Good ∩ {ω | u < a * Bs ω + c₁ * F ω + lam * s},
          ENNReal.ofReal (Real.exp (-(c₁ * F ω))) ∂P := hjoint _ hEW
    _ ≤ ∫⁻ ω in Good ∩ {ω | u < a * Bs ω + c₁ * F ω + lam * s},
          ENNReal.ofReal (Real.exp (a * Bs ω)) *
            ENNReal.ofReal (Real.exp (lam * s) * Real.exp (-D - u / 2 - lam * s / 4)) ∂P :=
        setLIntegral_mono ((hBsm.const_mul a).exp.ennreal_ofReal.mul_const _) hpt
    _ = (∫⁻ ω in Good ∩ {ω | u < a * Bs ω + c₁ * F ω + lam * s},
          ENNReal.ofReal (Real.exp (a * Bs ω)) ∂P) *
            ENNReal.ofReal (Real.exp (lam * s) * Real.exp (-D - u / 2 - lam * s / 4)) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ (∫⁻ ω in Good, ENNReal.ofReal (Real.exp (a * Bs ω)) ∂P) *
            ENNReal.ofReal (Real.exp (lam * s) * Real.exp (-D - u / 2 - lam * s / 4)) :=
        mul_le_mul_left (lintegral_mono_set Set.inter_subset_left) _
    _ ≤ ENNReal.ofReal (Real.exp (-(lam * s))) *
            ENNReal.ofReal (Real.exp (lam * s) * Real.exp (-D - u / 2 - lam * s / 4)) :=
        mul_le_mul_left hsparse _
    _ = ENNReal.ofReal (Real.exp (-D - u / 2 - lam * s / 4)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, one_mul]

/-- The sum over nonempty sets of `e^{-𝒟(S) - u/2 - λ|S|/4}` is at most
`2 n₁ n₂ e^{-λ/4} e^{-u/2}` when `2 C_3² e^{-λ/4} ≤ 1`, §29.3. -/
theorem cutoff_sum_le {lam u : ℝ} (hlam : 2 * walkConst ^ 2 * Real.exp (-(lam / 4)) ≤ 1) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (TileIndex n₁ n₂) => S.Nonempty),
        Real.exp (-treeCost S - u / 2 - lam * S.card / 4) ≤
      2 * n₁ * n₂ * Real.exp (-(lam / 4)) * Real.exp (-(u / 2)) := by
  classical
  set f : Finset (TileIndex n₁ n₂) → ℝ :=
    fun S => Real.exp (-treeCost S - u / 2 - lam * S.card / 4) with hf
  set M := Fintype.card (TileIndex n₁ n₂) with hM
  set e := Real.exp (-(lam / 4)) with he
  set ρ := walkConst ^ 2 * e with hρ
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hρ0 : 0 ≤ ρ := mul_nonneg (sq_nonneg _) he0
  have hρ2 : ρ ≤ 1 / 2 := by rw [hρ]; linarith
  have hgeom : ∀ n, ∑ k ∈ Finset.range n, ρ ^ k ≤ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ', pow_zero]
      have : ∑ k ∈ Finset.range n, ρ ^ (k + 1) = ρ * ∑ k ∈ Finset.range n, ρ ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => pow_succ' ρ k
      rw [this]
      nlinarith
  have hx : ∀ x : TileIndex n₁ n₂,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (TileIndex n₁ n₂) => x ∈ S), f S ≤
        2 * e * Real.exp (-(u / 2)) := by
    intro x
    have hmaps : ∀ S ∈ Finset.univ.filter (fun S : Finset (TileIndex n₁ n₂) => x ∈ S),
        S.card - 1 ∈ Finset.range M := by
      intro S hS
      have hxS : x ∈ S := (Finset.mem_filter.1 hS).2
      have h1 := Finset.card_pos.2 ⟨x, hxS⟩
      have h2 : S.card ≤ M := Finset.card_le_univ S
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ k, (Finset.univ.filter (fun S : Finset (TileIndex n₁ n₂) => x ∈ S)).filter
        (fun S => S.card - 1 = k) =
          Finset.univ.filter (fun S : Finset (TileIndex n₁ n₂) => x ∈ S ∧ S.card = k + 1) := by
      intro k
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxS, hk⟩
        have := Finset.card_pos.2 ⟨x, hxS⟩
        exact ⟨hxS, by omega⟩
      · rintro ⟨hxS, hk⟩
        exact ⟨hxS, by omega⟩
    calc ∑ k ∈ Finset.range M, ∑ S ∈ (Finset.univ.filter
            (fun S : Finset (TileIndex n₁ n₂) => x ∈ S)).filter (fun S => S.card - 1 = k), f S
        = ∑ k ∈ Finset.range M, (∑ S ∈ Finset.univ.filter
            (fun S : Finset (TileIndex n₁ n₂) => x ∈ S ∧ S.card = k + 1),
              Real.exp (-treeCost S)) * (Real.exp (-(u / 2)) * (e * e ^ k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hfib k, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hc : S.card = k + 1 := ((Finset.mem_filter.1 hS).2).2
          simp only [hf, hc, he]
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
      _ ≤ ∑ k ∈ Finset.range M, walkConst ^ (2 * k) * (Real.exp (-(u / 2)) * (e * e ^ k)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right (sum_exp_neg_treeCost_le x k) (by positivity)
      _ = Real.exp (-(u / 2)) * e * ∑ k ∈ Finset.range M, ρ ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hρ, mul_pow, pow_mul]
          ring
      _ ≤ Real.exp (-(u / 2)) * e * 2 :=
          mul_le_mul_of_nonneg_left (hgeom M) (by positivity)
      _ = 2 * e * Real.exp (-(u / 2)) := by ring
  have hcard : (M : ℝ) = n₁ * n₂ := by
    rw [hM, Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    ring
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset (TileIndex n₁ n₂) => S.Nonempty), f S
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (TileIndex n₁ n₂) => S.Nonempty),
          ∑ x ∈ S, f S := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : (1 : ℝ) ≤ S.card := by
          exact_mod_cast Finset.card_pos.2 (Finset.mem_filter.1 hS).2
        have := (Real.exp_pos (-treeCost S - u / 2 - lam * S.card / 4)).le
        nlinarith
    _ = ∑ x : TileIndex n₁ n₂,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (TileIndex n₁ n₂) => x ∈ S), f S := by
        refine Finset.sum_comm' fun S x => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h.2, trivial⟩, fun h => ⟨⟨x, h.1⟩, h.1⟩⟩
    _ ≤ ∑ _x : TileIndex n₁ n₂, 2 * e * Real.exp (-(u / 2)) := Finset.sum_le_sum fun x _ => hx x
    _ = 2 * n₁ * n₂ * Real.exp (-(lam / 4)) * Real.exp (-(u / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hM, hcard, he]
        ring

/-- Union over levels, roots and sizes, §29.3: if each pair `(r, S)` obeys the bound
of (29.9) and `2 C_3² e^{-λ/4} ≤ 1`, the union over `r < R` and nonempty `S` has
probability at most `2 R n₁ n₂ e^{-λ/4} e^{-u/2}`. -/
theorem forest_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : ℕ)
    (Inc : ℕ → Finset (TileIndex n₁ n₂) → Set Ω) (A : ℕ → Finset (TileIndex n₁ n₂) → Ω → ℝ)
    {lam u : ℝ} (hlam : 2 * walkConst ^ 2 * Real.exp (-(lam / 4)) ≤ 1)
    (hcut : ∀ r < R, ∀ S : Finset (TileIndex n₁ n₂), S.Nonempty →
      P (Inc r S ∩ {ω | u < A r S ω}) ≤
        ENNReal.ofReal (Real.exp (-treeCost S - u / 2 - lam * S.card / 4))) :
    P (⋃ r ∈ Finset.range R, ⋃ S ∈ {S : Finset (TileIndex n₁ n₂) | S.Nonempty},
        Inc r S ∩ {ω | u < A r S ω}) ≤
      ENNReal.ofReal (2 * R * n₁ * n₂ * Real.exp (-(lam / 4)) * Real.exp (-(u / 2))) := by
  classical
  have hU : (⋃ r ∈ Finset.range R, ⋃ S ∈ {S : Finset (TileIndex n₁ n₂) | S.Nonempty},
        Inc r S ∩ {ω | u < A r S ω}) =
      ⋃ r ∈ Finset.range R, ⋃ S ∈ Finset.univ.filter
        (fun S : Finset (TileIndex n₁ n₂) => S.Nonempty), Inc r S ∩ {ω | u < A r S ω} := by
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hU]
  calc _ ≤ ∑ r ∈ Finset.range R, P (⋃ S ∈ Finset.univ.filter
        (fun S : Finset (TileIndex n₁ n₂) => S.Nonempty), Inc r S ∩ {ω | u < A r S ω}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ Finset.range R, ∑ S ∈ Finset.univ.filter
          (fun S : Finset (TileIndex n₁ n₂) => S.Nonempty),
          ENNReal.ofReal (Real.exp (-treeCost S - u / 2 - lam * S.card / 4)) := by
        refine Finset.sum_le_sum fun r hr => (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun S hS => hcut r (Finset.mem_range.1 hr) S
            (Finset.mem_filter.1 hS).2)
    _ = ENNReal.ofReal (R * ∑ S ∈ Finset.univ.filter
          (fun S : Finset (TileIndex n₁ n₂) => S.Nonempty),
          Real.exp (-treeCost S - u / 2 - lam * S.card / 4)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg fun S _ => (Real.exp_pos _).le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (R : ℝ) * ∑ S ∈ Finset.univ.filter
              (fun S : Finset (TileIndex n₁ n₂) => S.Nonempty),
              Real.exp (-treeCost S - u / 2 - lam * S.card / 4)
            ≤ R * (2 * n₁ * n₂ * Real.exp (-(lam / 4)) * Real.exp (-(u / 2))) :=
              mul_le_mul_of_nonneg_left (cutoff_sum_le hlam) (Nat.cast_nonneg _)
          _ = _ := by ring

/-- (29.10) at power `D₀`: with `u = 4 (D₀ + 3) p`, `p = 1 + log V` and
`n₁ n₂ ≤ V`, the union of the violations has probability at most `R V^{-(2 D₀ + 5)}`. -/
theorem forest_union_rpow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : ℕ)
    (Inc : ℕ → Finset (TileIndex n₁ n₂) → Set Ω) (A : ℕ → Finset (TileIndex n₁ n₂) → Ω → ℝ)
    {lam V D₀ : ℝ} (hV : (n₁ : ℝ) * n₂ ≤ V) (hD₀ : 0 ≤ D₀)
    (hlam : 2 * walkConst ^ 2 * Real.exp (-(lam / 4)) ≤ 1)
    (hcut : ∀ r < R, ∀ S : Finset (TileIndex n₁ n₂), S.Nonempty →
      P (Inc r S ∩ {ω | 4 * (D₀ + 3) * (1 + Real.log V) < A r S ω}) ≤
        ENNReal.ofReal (Real.exp
          (-treeCost S - 2 * (D₀ + 3) * (1 + Real.log V) - lam * S.card / 4))) :
    P (⋃ r ∈ Finset.range R, ⋃ S ∈ {S : Finset (TileIndex n₁ n₂) | S.Nonempty},
        Inc r S ∩ {ω | 4 * (D₀ + 3) * (1 + Real.log V) < A r S ω}) ≤
      ENNReal.ofReal (R * V ^ (-(2 * D₀ + 5))) := by
  have h1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n₁)
  have h2 : (1 : ℝ) ≤ n₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n₂)
  have hVpos : 0 < V := by nlinarith
  have h := forest_union P R Inc A (u := 4 * (D₀ + 3) * (1 + Real.log V)) hlam
    (fun r hr S hS => by
      rw [show 4 * (D₀ + 3) * (1 + Real.log V) / 2 = 2 * (D₀ + 3) * (1 + Real.log V) by ring]
      exact hcut r hr S hS)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hC : 1 ≤ walkConst := walkConst_bounds.1
  have hC2 : 1 ≤ walkConst ^ 2 := one_le_pow₀ hC
  have hexp := (Real.exp_pos (-(lam / 4))).le
  have h2e : 2 * Real.exp (-(lam / 4)) ≤ 1 := by nlinarith
  have hn : (n₁ : ℝ) * n₂ ≤ Real.exp (Real.log V) := by rw [Real.exp_log hVpos]; exact hV
  have hkey : Real.exp (Real.log V) * Real.exp (-(4 * (D₀ + 3) * (1 + Real.log V) / 2)) ≤
      V ^ (-(2 * D₀ + 5)) := by
    rw [Real.rpow_def_of_pos hVpos, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : Real.log V * -(2 * D₀ + 5) -
        (Real.log V + -(4 * (D₀ + 3) * (1 + Real.log V) / 2)) = 2 * (D₀ + 3) := by ring
    linarith
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hE2 := (Real.exp_pos (-(4 * (D₀ + 3) * (1 + Real.log V) / 2))).le
  calc 2 * (R : ℝ) * n₁ * n₂ * Real.exp (-(lam / 4)) *
        Real.exp (-(4 * (D₀ + 3) * (1 + Real.log V) / 2))
      = R * (2 * Real.exp (-(lam / 4))) *
          ((n₁ * n₂) * Real.exp (-(4 * (D₀ + 3) * (1 + Real.log V) / 2))) := by ring
    _ ≤ R * 1 * (Real.exp (Real.log V) *
          Real.exp (-(4 * (D₀ + 3) * (1 + Real.log V) / 2))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h2e hR)
          (mul_le_mul_of_nonneg_right hn hE2) (by positivity) (by positivity)
    _ ≤ R * V ^ (-(2 * D₀ + 5)) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hkey hR

end Anderson2D.Forest
