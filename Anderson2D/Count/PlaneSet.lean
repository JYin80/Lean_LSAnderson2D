module

public import Anderson2D.Plane.HalfMassTest
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# The plane densities over an interval

From windows to an interval on the plane, §2. The count over `[α, β]` is at most the sum of the
counts over a cover by windows, and at least the sum of the counts over disjoint windows inside
`[α, β]`; the ratios of (2.5) [bulk:counts] at the centers of the windows then give ratios over
`[α, β]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### Counts over unions of energy sets -/

/-- The count over a set covered by finitely many sets is at most the sum of their counts. -/
private theorem planeSet_count_le_sum {ι : Type*} [Fintype ι] {M : ℝ} {W : Set ℝ}
    {V : ι → Set ℝ} (hcov : W ⊆ ⋃ i, V i) (test : ℝ → (Plane → ℂ) → Prop) (ω : Plane → ℝ) :
    anchoredCount M W test ω ≤ ∑ i, anchoredCount M (V i) test ω := by
  refine (ENat.toENNReal_le.2 ((Set.encard_le_encard fun e he => ?_).trans
    (Set.encard_iUnion_le_of_fintype fun i => {e | e ∈ V i ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧
      IsUnitVec ψ ∧ AnchoredAtOrigin ψ ∧ test e ψ}))).trans_eq
    (map_sum ENat.toENNRealRingHom _ _)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov he.1)
  exact Set.mem_iUnion.2 ⟨i, hi, he.2⟩

/-- The counts over finitely many disjoint subsets of `W` add up to at most the count over
`W`. -/
private theorem planeSet_sum_le_count {ι : Type*} [Fintype ι] {M : ℝ} {W : Set ℝ}
    {V : ι → Set ℝ} (hV : ∀ i, V i ⊆ W) (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (test : ℝ → (Plane → ℂ) → Prop) (ω : Plane → ℝ) :
    ∑ i, anchoredCount M (V i) test ω ≤ anchoredCount M W test ω := by
  set S : ι → Set ℝ := fun i => {e | e ∈ V i ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧
    IsUnitVec ψ ∧ AnchoredAtOrigin ψ ∧ test e ψ} with hS
  have hSd : Pairwise (Function.onFun Disjoint S) := fun i j hij =>
    (hd hij).mono (fun _ h => h.1) (fun _ h => h.1)
  have h1 : (⋃ i, S i).encard = ∑ i, (S i).encard := by
    rw [Set.encard_iUnion_of_finite hSd, finsum_eq_sum_of_fintype]
  have h2 : ∑ i, (S i).encard ≤ ({e | e ∈ W ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧
      IsUnitVec ψ ∧ AnchoredAtOrigin ψ ∧ test e ψ} : Set ℝ).encard := by
    rw [← h1]
    refine Set.encard_le_encard (Set.iUnion_subset fun i e he => ?_)
    exact ⟨hV i he.1, he.2⟩
  exact (map_sum ENat.toENNRealRingHom (fun i => (S i).encard) Finset.univ).symm.trans_le
    (ENat.toENNReal_le.2 h2)

/-- A unit vector passing the half-mass test of (2.2) [eq:radius] at a radius passes it at every
larger radius. -/
private theorem planeSet_halfMassWithin_mono {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) {r r' : ℝ}
    (hr : r ≤ r') (h : planeHalfMassWithin ψ r) : planeHalfMassWithin ψ r' := by
  have hsum : Summable fun y => ‖ψ y‖ ^ 2 := by
    by_contra hns
    have h1 := hψ.2
    rw [tsum_eq_zero_of_not_summable hns] at h1
    exact zero_ne_one h1
  have hball : ∀ (s : ℝ) (z : Plane),
      Summable fun y => if (planeDist y z : ℝ) ≤ s then ‖ψ y‖ ^ 2 else 0 := by
    intro s z
    refine Summable.of_nonneg_of_le (fun y => ?_) (fun y => ?_) hsum
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  obtain ⟨z, hz⟩ := h
  refine ⟨z, hz.trans (Summable.tsum_le_tsum (fun y => ?_) (hball r z) (hball r' z))⟩
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hr) h2
  · positivity
  · exact le_rfl

/-- The bound over `[α, β]` for one test: a cover by `N` subsets with ratio at most `q` on each,
and a lower bound for the total density over `[α, β]`. -/
private theorem planeSet_of_cover {M α β c₀ q : ℝ} {N : ℕ} {W : Fin N → Set ℝ}
    {test : ℝ → (Plane → ℂ) → Prop} (hW : ∀ i, W i ⊆ Set.Icc α β)
    (hcov : Set.Icc α β ⊆ ⋃ i, W i)
    (hn : Measurable (anchoredCount M (Set.Icc α β) fun _ _ => True))
    (ht : Measurable (anchoredCount M (Set.Icc α β) test))
    (hnW : ∀ i, AEMeasurable (anchoredCount M (W i) fun _ _ => True) planeLaw)
    (htW : ∀ i, AEMeasurable (anchoredCount M (W i) test) planeLaw)
    (hfin : ∀ i, (∫⁻ ω, anchoredCount M (W i) (fun _ _ => True) ω ∂planeLaw) < ∞)
    (hrat : ∀ i, (∫⁻ ω, anchoredCount M (W i) test ω ∂planeLaw) ≤
      ENNReal.ofReal q * ∫⁻ ω, anchoredCount M (W i) (fun _ _ => True) ω ∂planeLaw)
    (hlo : ENNReal.ofReal c₀ ≤
      ∫⁻ ω, anchoredCount M (Set.Icc α β) (fun _ _ => True) ω ∂planeLaw) :
    planeSetBound M (Set.Icc α β) test c₀ (N * q) := by
  have hsub : ∀ (t : ℝ → (Plane → ℂ) → Prop),
      (∀ i, AEMeasurable (anchoredCount M (W i) t) planeLaw) →
      (∫⁻ ω, anchoredCount M (Set.Icc α β) t ω ∂planeLaw) ≤
        ∑ i, ∫⁻ ω, anchoredCount M (W i) t ω ∂planeLaw := fun t h => by
    rw [← lintegral_finsetSum' _ fun i _ => h i]
    exact lintegral_mono fun ω => planeSet_count_le_sum hcov t ω
  refine ⟨hn.aemeasurable, ht.aemeasurable, hlo,
    (hsub _ hnW).trans_lt (ENNReal.sum_lt_top.2 fun i _ => hfin i), ?_⟩
  refine (hsub _ htW).trans ?_
  calc ∑ i, ∫⁻ ω, anchoredCount M (W i) test ω ∂planeLaw
      ≤ ∑ _i : Fin N, ENNReal.ofReal q *
          ∫⁻ ω, anchoredCount M (Set.Icc α β) (fun _ _ => True) ω ∂planeLaw := by
        refine Finset.sum_le_sum fun i _ => (hrat i).trans (mul_le_mul' le_rfl ?_)
        refine lintegral_mono fun ω => ENat.toENNReal_le.2 (Set.encard_le_encard fun e he => ?_)
        exact ⟨hW i he.1, he.2⟩
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]

/-! ### The bounds over an interval -/

/-- `planeSetBound` weakens as the lower density decreases and the ratio increases. -/
theorem planeSet_mono {M : ℝ} {W : Set ℝ} {test : ℝ → (Plane → ℂ) → Prop} {c₀ c₀' q q' : ℝ}
    (hc : c₀' ≤ c₀) (hq : q ≤ q') (h : planeSetBound M W test c₀ q) :
    planeSetBound M W test c₀' q' :=
  ⟨h.1, h.2.1, (ENNReal.ofReal_le_ofReal hc).trans h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hq) le_rfl)⟩

/-- Fixed intervals on the plane, §2 [sec:intro]: from (2.5) [bulk:counts] at the centers of a
cover by `N` windows inside `[α, β]` and of `k` disjoint windows inside `[α, β]`. -/
theorem planeSet_of_windows {M a H cLow cHigh c C α β : ℝ} {N k : ℕ} {E : Fin N → ℝ}
    {F : Fin k → ℝ} (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hH : ∀ i, height M (E i) ≤ H)
    (hE : ∀ i, energyWindow M a (E i) ⊆ Set.Icc α β)
    (hcov : Set.Icc α β ⊆ ⋃ i, energyWindow M a (E i))
    (hF : ∀ j, energyWindow M a (F j) ⊆ Set.Icc α β)
    (hdisj : Pairwise fun i j => Disjoint (energyWindow M a (F i)) (energyWindow M a (F j)))
    (hEb : ∀ i, planeCountBound M a (E i) cLow cHigh c C)
    (hFb : ∀ j, planeCountBound M a (F j) cLow cHigh c C) :
    planeSetBound M (Set.Icc α β)
        (fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow * scale M e)))
        (k * (c / M)) (N * (C * Real.exp (-c * (M / H)))) ∧
      planeSetBound M (Set.Icc α β)
        (fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e)))
        (k * (c / M)) (N * (C * Real.exp (-Real.exp (c * (M / H))))) := by
  have hr : ∀ d : ℝ, Continuous fun e => Real.exp (d * scale M e) := fun d =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_scale hM))
  have hn : Measurable (anchoredCount M (Set.Icc α β) fun _ _ => True) :=
    measurable_anchoredCount M isClosed_Icc admissibleTest_true
  have hheight : ∀ v, 1 ≤ height M v := fun v => le_add_of_nonneg_right (le_max_right _ _)
  have hscale : ∀ i, M / H ≤ scale M (E i) := fun i =>
    div_le_div_of_nonneg_left hM.le (zero_lt_one.trans_le (hheight _)) (hH i)
  have hfin : ∀ i,
      (∫⁻ ω, anchoredCount M (energyWindow M a (E i)) (fun _ _ => True) ω ∂planeLaw) < ∞ :=
    fun i => (hEb i).2.2.2.2.1.trans_lt ENNReal.ofReal_lt_top
  have hlo : ENNReal.ofReal (k * (c / M)) ≤
      ∫⁻ ω, anchoredCount M (Set.Icc α β) (fun _ _ => True) ω ∂planeLaw := by
    have hj : ∀ j, ENNReal.ofReal (c / M) ≤
        ∫⁻ ω, anchoredCount M (energyWindow M a (F j)) (fun _ _ => True) ω ∂planeLaw := by
      intro j
      refine (ENNReal.ofReal_le_ofReal ?_).trans (hFb j).2.2.2.1
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right hc.le (one_le_pow₀ (hheight _))) hM.le
    calc ENNReal.ofReal (k * (c / M))
        = ∑ _j : Fin k, ENNReal.ofReal (c / M) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ∑ j,
            ∫⁻ ω, anchoredCount M (energyWindow M a (F j)) (fun _ _ => True) ω ∂planeLaw :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ∫⁻ ω, ∑ j,
            anchoredCount M (energyWindow M a (F j)) (fun _ _ => True) ω ∂planeLaw :=
          (lintegral_finsetSum' _ fun j _ => (hFb j).1).symm
      _ ≤ _ := lintegral_mono fun ω => planeSet_sum_le_count hF hdisj _ ω
  constructor
  · refine planeSet_of_cover hE hcov hn
      (measurable_anchoredCount M isClosed_Icc (admissibleTest_halfMass (hr cLow)))
      (fun i => (hEb i).1) (fun i => (hEb i).2.1) hfin (fun i => ?_) hlo
    refine (hEb i).2.2.2.2.2.1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hscale i) hc.le)
  · refine planeSet_of_cover hE hcov hn
      (measurable_anchoredCount M isClosed_Icc (admissibleTest_not_halfMass (hr cHigh)))
      (fun i => (hEb i).1) (fun i => (hEb i).2.2.1) hfin (fun i => ?_) hlo
    refine (hEb i).2.2.2.2.2.2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC.le
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hscale i) hc.le)

/-- From the state-dependent tests of (2.4) [bulk:tests] to the fixed radii of (2.8) [eq:joint],
on the plane. -/
theorem planeSet_radii {M cLow cHigh b D c₀ q₁ q₂ α β : ℝ}
    (hb : ∀ v ∈ Set.Icc α β, b * M ≤ cLow * scale M v)
    (hD : ∀ v ∈ Set.Icc α β, cHigh * scale M v ≤ D * M) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : planeSetBound M (Set.Icc α β)
      (fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow * scale M e))) c₀ q₁)
    (h₂ : planeSetBound M (Set.Icc α β)
      (fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e))) c₀ q₂) :
    planeSetBound M (Set.Icc α β)
      (fun _ ψ => planeHalfMassWithin ψ (Real.exp (b * M)) ∨
        ¬planeHalfMassWithin ψ (Real.exp (D * M))) c₀ (q₁ + q₂) := by
  obtain ⟨hn, hm₁, hlo, hfin, hrat₁⟩ := h₁
  obtain ⟨-, -, -, -, hrat₂⟩ := h₂
  refine ⟨hn, (measurable_anchoredCount M isClosed_Icc
    ((admissibleTest_halfMass continuous_const).or
      (admissibleTest_not_halfMass continuous_const))).aemeasurable, hlo, hfin, ?_⟩
  rw [ENNReal.ofReal_add hq₁ hq₂, add_mul]
  refine le_trans ?_ (add_le_add hrat₁ hrat₂)
  rw [← lintegral_add_left' hm₁]
  refine lintegral_mono fun ω => ?_
  refine (ENat.toENNReal_le.2 ((Set.encard_le_encard fun e he => ?_).trans
    (Set.encard_union_le
      {e | e ∈ Set.Icc α β ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧ IsUnitVec ψ ∧ AnchoredAtOrigin ψ ∧
        planeHalfMassWithin ψ (Real.exp (cLow * scale M e))}
      {e | e ∈ Set.Icc α β ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧ IsUnitVec ψ ∧ AnchoredAtOrigin ψ ∧
        ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e))}))).trans_eq
    (map_add ENat.toENNRealRingHom _ _)
  obtain ⟨heW, ψ, hev, hunit, hanch, ht⟩ := he
  rcases ht with ht | ht
  · exact Or.inl ⟨heW, ψ, hev, hunit, hanch,
      planeSet_halfMassWithin_mono hunit (Real.exp_le_exp.2 (hb e heW)) ht⟩
  · exact Or.inr ⟨heW, ψ, hev, hunit, hanch, fun hw =>
      ht (planeSet_halfMassWithin_mono hunit (Real.exp_le_exp.2 (hD e heW)) hw)⟩

end Anderson2D
