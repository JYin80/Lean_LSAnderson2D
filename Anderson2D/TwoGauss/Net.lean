module

public import Anderson2D.TwoGauss.SingularValues
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Nets of balls and real protected subspaces

A `δ`-net of the `r`-ball of a real finite-dimensional inner product space with at most
`(3r/δ)^d` points, and the real Gram step of §31.4: a complex matrix with `s_q(M) ≥ s` is
bounded below by `s/√2` on a real subspace of dimension at least `q`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.TwoGauss

/-- A `δ`-separated finite subset of the closed `r`-ball has at most `(3r/δ)^d` points, by
comparing the volumes of the disjoint balls of radius `δ/2`. -/
private theorem card_separated_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (r δ : ℝ) (hδ : 0 < δ) (hδr : δ ≤ r) (S : Finset E)
    (hS : ∀ y ∈ S, ‖y‖ ≤ r) (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ < ‖y - z‖) :
    (S.card : ℝ) ≤ (3 * r / δ) ^ Module.finrank ℝ E := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  set d := Module.finrank ℝ E with hd
  have hh : 0 < δ / 2 := by positivity
  have hr : 0 < r + δ / 2 := by linarith
  have hc0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.isOpen_ball.measure_pos μ ⟨0, by simp⟩).ne'
  have hct : μ (Metric.ball 0 1) ≠ ⊤ := (Metric.isBounded_ball.measure_lt_top).ne
  have hdisj : (↑S : Set E).PairwiseDisjoint fun y => Metric.ball y (δ / 2) := by
    intro y hy z hz hyz
    refine Set.disjoint_left.mpr fun w hw1 hw2 => ?_
    have h1 := hsep y hy z hz hyz
    have h2 := norm_sub_le_norm_sub_add_norm_sub y w z
    rw [Metric.mem_ball, dist_eq_norm] at hw1 hw2
    rw [norm_sub_rev] at hw1
    linarith
  have hsub : (⋃ y ∈ S, Metric.ball y (δ / 2)) ⊆ Metric.ball 0 (r + δ / 2) := by
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨y, hy, hw⟩ := hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    have := hS y hy
    calc ‖w‖ = ‖(w - y) + y‖ := by simp
      _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
      _ < _ := by linarith
  have hmeas := MeasureTheory.measure_biUnion_finset (μ := μ) hdisj (fun y _ => measurableSet_ball)
  have hle : ∑ y ∈ S, μ (Metric.ball y (δ / 2)) ≤ μ (Metric.ball 0 (r + δ / 2)) := by
    rw [← hmeas]; exact MeasureTheory.measure_mono hsub
  simp only [MeasureTheory.Measure.addHaar_ball_of_pos μ _ hh,
    MeasureTheory.Measure.addHaar_ball_of_pos μ _ hr, Finset.sum_const, nsmul_eq_mul] at hle
  rw [← mul_assoc] at hle
  have hle2 := (ENNReal.mul_le_mul_iff_left hc0 hct).mp (by
    simpa only [mul_comm _ (μ (Metric.ball 0 1))] using hle)
  have h3 : (S.card : ℝ) * (δ / 2) ^ d ≤ (r + δ / 2) ^ d := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle2
    exact hle2
  have h4 : (r + δ / 2) / (δ / 2) ≤ 3 * r / δ := by
    rw [div_le_div_iff₀ hh hδ]
    nlinarith
  calc (S.card : ℝ) ≤ (r + δ / 2) ^ d / (δ / 2) ^ d := by
        rw [le_div_iff₀ (by positivity)]; exact h3
    _ = ((r + δ / 2) / (δ / 2)) ^ d := (div_pow _ _ _).symm
    _ ≤ (3 * r / δ) ^ d := pow_le_pow_left₀ (by positivity) h4 d

/-- A ball of radius `r` in a real inner product space of dimension `d` has a `δ`-net of
cardinality at most `(3r/δ)^d` when `δ ≤ r`. -/
theorem exists_ball_net {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (r δ : ℝ) (hδ : 0 < δ) (hδr : δ ≤ r) :
    ∃ N : Finset E, (N.card : ℝ) ≤ (3 * r / δ) ^ Module.finrank ℝ E ∧
      ∀ x : E, ‖x‖ ≤ r → ∃ y ∈ N, ‖x - y‖ ≤ δ := by
  classical
  let B : ℕ := ⌈(3 * r / δ) ^ Module.finrank ℝ E⌉₊
  let P : ℕ → Prop := fun k => ∃ S : Finset E, S.card = k ∧ (∀ y ∈ S, ‖y‖ ≤ r) ∧
    ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ < ‖y - z‖
  have hPB : ∀ k, P k → k ≤ B := by
    rintro k ⟨S, hk, h1, h2⟩
    have := card_separated_le r δ hδ hδr S h1 h2
    rw [hk] at this
    exact Nat.cast_le.mp (this.trans (Nat.le_ceil _))
  have hP0 : P 0 := ⟨∅, by simp⟩
  obtain ⟨S, hS, h1, h2⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le B) hP0
  refine ⟨S, card_separated_le r δ hδ hδr S h1 h2, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxS : x ∉ S := fun h => by
    have := hcon x h
    simp at this
    linarith
  have hP : P (S.card + 1) := by
    refine ⟨insert x S, Finset.card_insert_of_notMem hxS, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact h1 y hy
    · intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with hyx | hyS <;>
        rcases Finset.mem_insert.mp hz with hzx | hzS
      · exact absurd (hyx.trans hzx.symm) hyz
      · rw [hyx]; exact hcon z hzS
      · rw [hzx, norm_sub_rev]; exact hcon y hyS
      · exact h2 y hyS z hzS hyz
  have h5 := Nat.le_findGreatest (hPB _ hP) hP
  omega

/-- The inclusion of real vectors in complex vectors. -/
def net_realEmbed (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun a := WithLp.toLp 2 fun i => (a i : ℂ)
  map_add' a b := by ext i; simp
  map_smul' c a := by ext i; simp

/-- The coordinates of the embedded vector. -/
private theorem net_realEmbed_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    net_realEmbed n a i = (a i : ℂ) := rfl

/-- The complex inner product of two embedded real vectors is their real inner product. -/
private theorem inner_net_realEmbed {n : ℕ} (c a : EuclideanSpace ℝ (Fin n)) :
    inner ℂ (net_realEmbed n c) (net_realEmbed n a) = ((inner ℝ c a : ℝ) : ℂ) := by
  simp [PiLp.inner_apply, net_realEmbed_apply, mul_comm]

/-- The squared norm of a complex vector is the sum of the squares of the real and imaginary
parts of its coordinates. -/
private theorem norm_sq_complex {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The squared norm of a real vector is the sum of the squares of its coordinates. -/
private theorem norm_sq_real {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- The matrix `M` restricted to real inputs, as a real linear map. -/
def net_realT {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin m) :=
  (Matrix.toEuclideanLin M).restrictScalars ℝ ∘ₗ net_realEmbed n

/-- Finitely many linear functionals have a common kernel of codimension at most their number. -/
private theorem finrank_le_ker_add {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype ι] (φ : ι → E →ₗ[K] K) :
    ∃ W : Submodule K E, (∀ v ∈ W, ∀ l, φ l v = 0) ∧
      Module.finrank K E ≤ Module.finrank K W + Fintype.card ι := by
  refine ⟨LinearMap.ker (LinearMap.pi φ), fun v hv l => ?_, ?_⟩
  · exact congrFun (LinearMap.mem_ker.mp hv) l
  · have h := (LinearMap.pi φ).finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range (LinearMap.pi φ))
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega

/-- The quadratic form `a ↦ ‖M a‖²` of real inputs is diagonal in an orthonormal eigenbasis of the
real symmetric operator `Tᵀ T`, `T = net_realT M`. -/
private theorem norm_sq_net_realT {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (a : EuclideanSpace ℝ (Fin n)) :
    let T := net_realT M
    let hS := LinearMap.isSymmetric_adjoint_comp_self T
    let b := hS.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
    ‖T a‖ ^ 2 = ∑ l, hS.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) l *
      (b.repr a l) ^ 2 := by
  intro T hS b
  have h1 : ‖T a‖ ^ 2 = inner ℝ ((LinearMap.adjoint T ∘ₗ T) a) a := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [h1, ← b.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hS.eigenvectorBasis_apply_self_apply]
  simp
  ring


/-- The real Gram step of §31.4: if `s_q(M) ≥ s`, then `M` restricted to real
inputs has a real subspace of dimension at least `q` on which it is bounded below by
`s/√2`. -/
theorem real_protected_of_sv {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (q : ℕ) (s : ℝ)
    (hs : 0 < s) (hq : 1 ≤ q) (hsv : s ≤ sv M (q - 1)) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), q ≤ Module.finrank ℝ W ∧
      ∀ v ∈ W, s / √2 * ‖v‖ ≤ ‖toEuclideanLin M (WithLp.toLp 2 fun i => (v i : ℂ))‖ := by
  classical
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set T := net_realT M with hT
  have hS := LinearMap.isSymmetric_adjoint_comp_self T
  set b := hS.eigenvectorBasis hn with hb
  set μ := hS.eigenvalues hn with hμ
  have hquad : ∀ a, ‖T a‖ ^ 2 = ∑ l, μ l * (b.repr a l) ^ 2 := fun a => norm_sq_net_realT M a
  have hnorm : ∀ a : EuclideanSpace ℝ (Fin n), ‖a‖ ^ 2 = ∑ l, (b.repr a l) ^ 2 := by
    intro a
    rw [← b.repr.norm_map, norm_sq_real]
  set P : Fin n → Prop := fun l => s ^ 2 / 2 ≤ μ l with hP
  have hcard : q ≤ Fintype.card {l // P l} := by
    by_contra hlt
    push Not at hlt
    have hk : q - 1 < n := by
      by_contra hk
      push Not at hk
      have h0 := (toEuclideanLin M).singularValues_of_finrank_le
        (i := q - 1) (by simpa using hk)
      have : sv M (q - 1) = 0 := h0
      linarith
    obtain ⟨K, hvK, hKdim⟩ := finrank_le_ker_add (K := ℂ) (E := EuclideanSpace ℂ (Fin n))
      (ι := {l // P l}) fun l => (innerSL ℂ (net_realEmbed n (b l))).toLinearMap
    have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
    obtain ⟨v, hvK', hv0, hvge⟩ := singularValues_exists_ge (toEuclideanLin M) (k := q - 1)
      (by rw [hfr]; exact hk) K (by omega)
    set a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (v i).re with ha
    set c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (v i).im with hc
    have hvdec : v = net_realEmbed n a + Complex.I • net_realEmbed n c := by
      ext i
      apply Complex.ext <;> simp [ha, hc, net_realEmbed_apply]
    have hperp : ∀ l, P l → b.repr a l = 0 ∧ b.repr c l = 0 := by
      intro l hl
      have h := hvK v hvK' ⟨l, hl⟩
      simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] at h
      rw [hvdec, inner_add_right, inner_smul_right, inner_net_realEmbed, inner_net_realEmbed] at h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.zero_re,
        Complex.zero_im] at h1 h2
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
      constructor <;> linarith
    have hMv : toEuclideanLin M v = T a + Complex.I • T c := by
      conv_lhs => rw [hvdec]
      rw [map_add, map_smul]
      rfl
    have hbound : ‖toEuclideanLin M v‖ ^ 2 ≤ 2 * (‖T a‖ ^ 2 + ‖T c‖ ^ 2) := by
      have h := norm_add_le (T a) (Complex.I • T c)
      rw [norm_smul, Complex.norm_I, one_mul] at h
      rw [hMv]
      nlinarith [sq_nonneg (‖T a‖ - ‖T c‖), norm_nonneg (T a), norm_nonneg (T c),
        norm_nonneg (T a + Complex.I • T c)]
    have hvn : ‖v‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
      rw [norm_sq_complex, norm_sq_real, norm_sq_real, ← Finset.sum_add_distrib]
    have hq1 : ‖T a‖ ^ 2 + ‖T c‖ ^ 2 = ∑ l, μ l * ((b.repr a l) ^ 2 + (b.repr c l) ^ 2) := by
      rw [hquad, hquad, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hvn' : ‖v‖ ^ 2 = ∑ l, ((b.repr a l) ^ 2 + (b.repr c l) ^ 2) := by
      rw [hvn, hnorm, hnorm, ← Finset.sum_add_distrib]
    have hpos : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv0; positivity
    have hlt : ∑ l, μ l * ((b.repr a l) ^ 2 + (b.repr c l) ^ 2) <
        ∑ l, s ^ 2 / 2 * ((b.repr a l) ^ 2 + (b.repr c l) ^ 2) := by
      apply Finset.sum_lt_sum
      · intro l _
        by_cases hl : P l
        · obtain ⟨h1, h2⟩ := hperp l hl
          simp [h1, h2]
        · exact mul_le_mul_of_nonneg_right (not_le.mp hl).le (by positivity)
      · obtain ⟨l, hl⟩ : ∃ l, 0 < (b.repr a l) ^ 2 + (b.repr c l) ^ 2 := by
          by_contra hall
          push Not at hall
          have : ‖v‖ ^ 2 = 0 := by
            rw [hvn']
            exact Finset.sum_eq_zero fun l _ => le_antisymm (hall l) (by positivity)
          linarith
        refine ⟨l, Finset.mem_univ _, ?_⟩
        have hnP : ¬ P l := fun hPl => by
          obtain ⟨h1, h2⟩ := hperp l hPl
          simp [h1, h2] at hl
        exact mul_lt_mul_of_pos_right (not_le.mp hnP) hl
    have hfin : ∑ l, s ^ 2 / 2 * ((b.repr a l) ^ 2 + (b.repr c l) ^ 2) =
        s ^ 2 / 2 * ‖v‖ ^ 2 := by
      rw [hvn', Finset.mul_sum]
    have h5 : s * ‖v‖ ≤ ‖toEuclideanLin M v‖ :=
      calc s * ‖v‖ ≤ (toEuclideanLin M).singularValues (q - 1) * ‖v‖ := by gcongr; exact hsv
        _ ≤ _ := hvge
    have h6 : (s * ‖v‖) ^ 2 ≤ ‖toEuclideanLin M v‖ ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    rw [mul_pow] at h6
    linarith
  obtain ⟨W, hW, hWdim⟩ := finrank_le_ker_add (K := ℝ) (E := EuclideanSpace ℝ (Fin n))
    (ι := {l // ¬ P l}) fun l => (innerSL ℝ (b l)).toLinearMap
  refine ⟨W, ?_, fun v hv => ?_⟩
  · have h1 := Fintype.card_subtype_compl P
    have h2 := Fintype.card_subtype_le P
    rw [Fintype.card_fin] at h1 h2
    rw [hn] at hWdim
    omega
  · have hc : ∀ l, ¬ P l → b.repr v l = 0 := fun l hl => by
      have := hW v hv ⟨l, hl⟩
      simpa [OrthonormalBasis.repr_apply_apply] using this
    have hge : s ^ 2 / 2 * ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
      rw [hquad, hnorm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : P l
      · exact mul_le_mul_of_nonneg_right hl (sq_nonneg _) |>.trans_eq (by ring)
      · simp [hc l hl]
    have h2 : (s / √2 * ‖v‖) ^ 2 = s ^ 2 / 2 * ‖v‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    change s / √2 * ‖v‖ ≤ ‖T v‖
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp (h2 ▸ hge)

end Anderson2D.TwoGauss
