module

public import AndersonEdge.Count.SecondMoment
public import AndersonEdge.Count.Support
public import AndersonEdge.Decay.PlaneSpec
public import AndersonEdge.Period.Plane
public import AndersonEdge.Period.Corr

/-!
# The mean total variation of the spectral kernel on the two kinds of space

One notation for `E |μ_yx|(J)` on tori and on the plane, and the operations of the proof of
Corollary 9 [cor:global]: unions of energy sets, the trivial bound, and the passage from the pairs
of patch norms of (67.1) [eq:commonblock].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- `E |μ_yx|(J) ≤ f(d_∞(x, y))` for all sites, with the total variation of (2.18)
[main:variation], on a torus or on the plane; the form of Corollary 9 [cor:global]. -/
def Space.VarLe (X : Space) (M : ℝ) (J : Set ℝ) (f : ℕ → ℝ≥0∞) : Prop :=
  match X with
  | .plane => ∀ x y : Plane,
    ∫⁻ ω, (planeKernel M ω y x).variation J ∂planeLaw ≤ f (planeDist x y)
  | .torus l hl =>
    haveI : NeZero l := ⟨hl.ne'⟩
    ∀ x y : Site l, ∫⁻ ω, torusVar M J x y ω ∂noiseLaw l ≤ f (torusDist x y)

/-- The product of two moduli does not depend on the phase. -/
private theorem var_phase {l : ℕ} (x y : Site l) (_e : ℝ) (ψ : Site l → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖(c • ψ) x‖ₑ * ‖(c • ψ) y‖ₑ = ‖ψ x‖ₑ * ‖ψ y‖ₑ := by
  have hc' : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, hc', one_mul]

/-- The total variation on a torus is a.e. measurable. -/
private theorem var_meas {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (x y : Site l) : AEMeasurable (torusVar M J x y) (noiseLaw l) :=
  aemeasurable_torusSum hM hJ (by fun_prop) (var_phase x y)

/-- The bound passes to subsets and to larger functions of the distance. -/
theorem Space.VarLe.mono {X : Space} {M : ℝ} {J J' : Set ℝ} {f f' : ℕ → ℝ≥0∞} (h : X.VarLe M J f)
    (hJ : J' ⊆ J) (hf : ∀ d, f d ≤ f' d) : X.VarLe M J' f' := by
  cases X with
  | plane =>
    exact fun x y => (lintegral_mono fun ω => measure_mono hJ).trans ((h x y).trans (hf _))
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    refine fun x y => (lintegral_mono fun ω => ?_).trans ((h x y).trans (hf _))
    exact tsum_le_tsum fun e => iSup₂_le fun ψ hψ =>
      le_iSup₂_of_le ψ ⟨hJ hψ.1, hψ.2⟩ le_rfl

/-- The sum over the regions of energies in the proof of Corollary 9 [cor:global]. -/
theorem Space.VarLe.union {X : Space} {M : ℝ} (hM : 0 < M) {J J' : Set ℝ} (hJ : MeasurableSet J)
    {f f' : ℕ → ℝ≥0∞} (h : X.VarLe M J f) (h' : X.VarLe M J' f') :
    X.VarLe M (J ∪ J') fun d => f d + f' d := by
  cases X with
  | plane =>
    intro x y
    refine (lintegral_mono fun ω => measure_union_le J J').trans ?_
    rw [lintegral_add_left (measurable_planeKernel_variation M x y hJ)]
    exact add_le_add (h x y) (h' x y)
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    intro x y
    refine (lintegral_mono fun ω => ?_).trans
      ((lintegral_add_left' (var_meas hM hJ x y) (torusVar M J' x y)).trans_le
        (add_le_add (h x y) (h' x y)))
    unfold torusVar torusSum
    rw [← tsum_add]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
    rcases hψ.1 with k | k
    · exact le_add_right (le_iSup₂_of_le ψ ⟨k, hψ.2⟩ le_rfl)
    · exact le_add_left (le_iSup₂_of_le ψ ⟨k, hψ.2⟩ le_rfl)

/-- Finitely many energy sets with one bound: the unit strips of the proof of
Corollary 9 [cor:global]. -/
theorem Space.VarLe.biUnion {X : Space} {M : ℝ} (hM : 0 < M) {n : ℕ} {J : ℕ → Set ℝ}
    (hJ : ∀ i, MeasurableSet (J i)) {f : ℕ → ℝ≥0∞} (h : ∀ i < n, X.VarLe M (J i) f) :
    X.VarLe M (⋃ i ∈ Finset.range n, J i) fun d => n * f d := by
  induction n with
  | zero =>
    cases X with
    | plane => intro x y; simp
    | torus l hl =>
      have : NeZero l := ⟨hl.ne'⟩
      intro x y
      simp [torusVar, torusSum]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert]
    have hs := ih fun i hi => h i (hi.trans n.lt_succ_self)
    refine ((h n n.lt_succ_self).union hM (hJ n) hs).mono subset_rfl fun d => le_of_eq ?_
    push_cast
    ring

/-- "Total variation is at most one", in the proof of Corollary 9 [cor:global]. -/
theorem Space.varLe_one (X : Space) (M : ℝ) (hM : 0 < M) (J : Set ℝ) :
    X.VarLe M J fun _ => 1 := by
  cases X with
  | plane =>
    intro x y
    have : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
    refine (lintegral_mono (g := fun _ => 1) fun ω => ?_).trans_eq (by simp)
    have h1 : ∀ z, (planeKernel M ω z z).variation Set.univ ≤ 1 := fun z => by
      rw [planeKernel_eq]
      exact (Anderson2D.spectralKernel_diag M ω z).1.le
    have h2 := planeKernel_variation_sq_le M ω x y (J := Set.univ) .univ
    have h3 : (planeKernel M ω y x).variation Set.univ ^ 2 ≤ 1 :=
      h2.trans (mul_le_one' (h1 x) (h1 y))
    refine (measure_mono (Set.subset_univ J)).trans ?_
    by_contra hc
    exact absurd h3 (not_le.2 (one_lt_pow₀ (not_le.1 hc) two_ne_zero))
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
    intro x y
    refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans_eq (by simp)
    filter_upwards [Anderson2D.ae_exists_simpleFrame (l := l) hM] with ω hω
    obtain ⟨v, U, h⟩ := hω
    have h' : simpleFrame M ω v U := by rw [bridge_simpleFrame]; exact h
    rw [torusVar, torusSum_eq_frame h' J (var_phase x y)]
    have hU : U * U.conjTranspose = 1 := mul_eq_one_comm.1 h'.2.1
    have hrow : ∀ z, ∑ j, ‖U z j‖ ^ 2 = 1 := fun z => by
      have h1 := congrFun (congrFun hU z) z
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have h2 : ((∑ j, ‖U z j‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← h1]
        push_cast
        exact Finset.sum_congr rfl fun j _ => by
          rw [Matrix.conjTranspose_apply, ← Complex.mul_conj', starRingEnd_apply]
      exact_mod_cast h2
    calc _ ≤ ∑ j, ENNReal.ofReal ((‖U x j‖ ^ 2 + ‖U y j‖ ^ 2) / 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖U x j‖ - ‖U y j‖)])
          · exact zero_le
      _ = 1 := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.sum_div,
            Finset.sum_add_distrib, hrow, hrow]
          norm_num

/-- A pair of site moduli is at most the product of the patch norms: from the pairs of patches on a
torus to the total variation, in the proof of Corollary 9 [cor:global]. -/
theorem varLe_of_pairs {l : ℕ} (hl : 0 < l) {sg lam : ℝ} {J : Set ℝ} {f : ℕ → ℝ≥0∞}
    (h : (Space.torus l hl).PairLe sg lam J f) :
    (Space.torus l hl).VarLe (invDisorder lam) (branchSet sg lam J) fun d => f d * volume J := by
  have : NeZero l := ⟨hl.ne'⟩
  intro x y
  refine (lintegral_mono fun ω => ?_).trans (h x y)
  refine tsum_le_tsum fun e => iSup₂_mono fun ψ _ => ?_
  have key : ∀ (z : Site l) (R : ℕ), ‖ψ z‖ ≤ torusBlock ψ z R := fun z R => by
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun w => if torusDist w z ≤ R then ‖ψ w‖ ^ 2
      else 0) (fun w _ => by split_ifs <;> positivity) (Finset.mem_univ z))
    simp [torusDist, cyclicDist]
  dsimp only
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul (key x _) (key y _) (norm_nonneg _) ((norm_nonneg _).trans (key x _)))

/-- The same on the plane, from the pairs of patches on all large tori: the passage of
§10.5 [ss:two-cuts:5]. -/
theorem varLe_plane_of_pairs {sg lam T : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (hlam' : lam ≤ 1 / 4) {J : Set ℝ} (hJ : MeasurableSet J) (hT : ∀ u ∈ J, 1 + |u| ≤ T)
    {f : ℕ → ℝ≥0∞} (hf : ∀ d, f d ≠ ∞) {l₀ : ℕ} (h : ToriPairLe sg lam J f l₀) :
    Space.plane.VarLe (invDisorder lam) (branchSet sg lam J) fun d => f d * volume J := by
  intro x y
  have h1 := (plane_variation_le hsg hlam hlam' hJ hT hf h y x).2
  have hs : planeDist y x = planeDist x y := by simp only [planeDist]; omega
  rw [hs] at h1
  refine le_trans (lintegral_mono fun ω => ?_) h1
  refine VectorMeasure.variation_le_of_forall_eNorm_le (fun E _ => ?_) _
  refine le_trans ?_ (VectorMeasure.eNorm_measure_le_variation _ E)
  have hm : ∀ (z : Plane) (r : ℕ), z ∈ pball z r := fun z r => by
    simp only [pball, square, Finset.mem_product, Finset.mem_Ico]
    push_cast
    omega
  have h2 := PiLp.norm_apply_le (blockMeasure (planeKernel (invDisorder lam) ω)
    (pball y (10 * scaleLen lam 1)) (pball x (10 * scaleLen lam 1)) E) (⟨y, hm _ _⟩, ⟨x, hm _ _⟩)
  rw [blockMeasure_apply] at h2
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h2

end AndersonEdge
