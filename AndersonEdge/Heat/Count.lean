module

public import AndersonEdge.Cuts.Inputs
public import AndersonEdge.Heat.Total

/-!
# The count per unit scaled area on tori

The second half of (9.3) [disp:density:3] on tori, with all moments of the normalized count, for
both signs of the energy.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- Every site of the torus of side `l` is in the ball of radius `l`, §4 [ext:3]. -/
private theorem count_tball {l : ℕ} [NeZero l] (x : Site l) : Finset.univ ⊆ tball x l := by
  intro z _
  have h : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
    (min_le_left _ _).trans (ZMod.val_lt _).le
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (h _ _) (h _ _)⟩

/-- The weight of §4.1 [ext:3.1] does not depend on the labels of the indices. -/
private theorem count_weight_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {K : Matrix n n ℂ} (hK : K.IsHermitian) (e : m ≃ n)
    (hK' : (K.submatrix e e).IsHermitian) : opWeight hK' = opWeight hK := by
  have hr : (K.submatrix e e).charpoly = K.charpoly := Matrix.charpoly_reindex e.symm K
  have hm : Finset.univ.val.map hK'.eigenvalues = Finset.univ.val.map hK.eigenvalues := by
    have h := hK'.roots_charpoly_eq_eigenvalues
    rw [hr, hK.roots_charpoly_eq_eigenvalues, ← Multiset.map_map, ← Multiset.map_map] at h
    exact (Multiset.map_injective Complex.ofReal_injective h).symm
  have hc : ∀ T, specCount hK' T = specCount hK T := fun T => by
    have h := congrArg (Multiset.countP (· ≤ T)) hm
    rw [Multiset.countP_map, Multiset.countP_map] at h
    exact h
  have hrange : Set.range hK'.eigenvalues = Set.range hK.eigenvalues := by
    ext x
    have h := Iff.of_eq (congrArg (x ∈ ·) hm)
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at h
    exact h
  have hsup : (⨆ i, max (-hK'.eigenvalues i) 0) = ⨆ i, max (-hK.eigenvalues i) 0 := by
    have h := congrArg (fun s : Set ℝ => sSup ((fun x => max (-x) 0) '' s)) hrange
    simp only [← Set.range_comp, sSup_range, Function.comp_def] at h
    exact h
  simp only [opWeight, hc, hsup]

/-- Moments of the weight of the whole torus at the scale `h`: linear in the scaled area,
§9.1 [ss:density:1]. -/
theorem torusWeight_moment : ∃ C : ℕ → ℝ, ∀ sg h : ℝ, IsEdgeSign sg → 0 < h → h ≤ 1 →
    ∀ (l : ℕ) [NeZero l], 2 * formLen h ≤ l → ∀ k : ℕ,
      ∫⁻ V, ENNReal.ofReal
          (opWeight (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) ^ k)
          ∂noiseLaw l ≤ ENNReal.ofReal (C k * ((l * h) ^ 2) ^ k) := by
  obtain ⟨C, hC⟩ := dirWeight_moment
  refine ⟨fun k => max (C k) 0, fun sg h hsg hh h1 l _ hl k => ?_⟩
  have hs : h * Real.sqrt 1 = h := by rw [Real.sqrt_one, mul_one]
  have hlen : scaleLen h 1 = formLen h := by rw [scaleLen, hs]
  have hL : 1 / h ≤ (formLen h : ℝ) := Nat.le_ceil _
  have hS : IsScale h 1 (h ^ 2)⁻¹ := by
    refine ⟨hh, h1, le_rfl, by rwa [hs], ?_, ?_⟩
    · rw [hs, inv_mul_cancel₀ (by positivity)]
    · rw [hs, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by positivity) hL 2
  have h0 := hC sg h 1 (h ^ 2)⁻¹ (shiftedEdge h) 1 hsg hS le_rfl
    (by rw [sub_self, zero_mul, add_zero]) l (by rwa [hlen]) 0 l (by rw [hlen]; omega)
    Finset.univ (count_tball 0) k
  have hw : ∀ V : Site l → ℝ,
      opWeight (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) =
        boxWeight sg h (h ^ 2)⁻¹ (shiftedEdge h) Finset.univ V := fun V =>
    (count_weight_reindex (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) V)
      (Equiv.subtypeUnivEquiv Finset.mem_univ)
      (compress_isHermitian (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) V)
        Finset.univ)).symm
  rw [lintegral_congr fun V => congrArg (fun x => ENNReal.ofReal (x ^ k)) (hw V)]
  refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hlen, mul_one]
  have hr : (l : ℝ) / formLen h ≤ l * h := by
    have hL0 : (0 : ℝ) < formLen h := lt_of_lt_of_le (by positivity) hL
    have h2 : 1 ≤ (formLen h : ℝ) * h := (div_le_iff₀ hh).1 hL
    rw [div_le_iff₀ hL0]
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) l)
    linarith
  exact mul_le_mul (le_max_left _ _)
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hr 2) k)
    (by positivity) (le_max_right _ _)

/-- The fixed `L^p` bounds of the normalized count, after (9.3) [disp:density:3]: every moment, on
every torus of scaled side at least four. -/
theorem torusCount_moment : ∃ C : ℕ → ℝ, ∀ sg h : ℝ, IsEdgeSign sg → 0 < h → h ≤ 1 →
    ∀ (l : ℕ) [NeZero l], 2 * formLen h ≤ l → ∀ w : ℝ, 0 ≤ w → ∀ k : ℕ,
      ∫⁻ V, (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) w : ℝ≥0∞) ^ k
          ∂noiseLaw l ≤ ENNReal.ofReal (C k * ((1 + w) * (l * h) ^ 2) ^ k) := by
  obtain ⟨C, hC⟩ := torusWeight_moment
  refine ⟨C, fun sg h hsg hh h1 l _ hl w hw k => ?_⟩
  have h2 : ∀ V : Site l → ℝ,
      (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) w : ℝ≥0∞) ^ k ≤
        ENNReal.ofReal ((1 + w) ^ k) * ENNReal.ofReal
          (opWeight (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) ^ k) := by
    intro V
    have h3 := (opWeight_spec (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V)).2.1
      w hw
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k)
    rw [mul_comm]
    exact h3
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hC sg h hsg hh h1 l hl k) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [mul_pow (1 + w)]; ring))

/-- The sum of `f` over the eigenvalues, with multiplicity, in any orthonormal frame of
eigenvectors, §9 [density]. -/
private theorem count_eigen_sum {n : Type*} [Fintype n] [DecidableEq n] {K W : Matrix n n ℂ}
    (hK : K.IsHermitian) (hW : W.conjTranspose * W = 1) {d : n → ℝ}
    (hKW : K * W = W * Matrix.diagonal fun j => (d j : ℂ)) (f : ℝ → ℝ≥0∞) :
    ∑ i, f (hK.eigenvalues i) = ∑ i, f (d i) := by
  have hW' : W * W.conjTranspose = 1 := mul_eq_one_comm.1 hW
  have hK' : K = W * (Matrix.diagonal (fun j => (d j : ℂ)) * W.conjTranspose) := by
    rw [← Matrix.mul_assoc, ← hKW, Matrix.mul_assoc, hW', Matrix.mul_one]
  have hc : K.charpoly = (Matrix.diagonal fun j => (d j : ℂ)).charpoly := by
    rw [hK', Matrix.charpoly_mul_comm, Matrix.mul_assoc, hW, Matrix.mul_one]
  have hr := hK.roots_charpoly_eq_eigenvalues
  have h0 : ∏ j, (Polynomial.X - Polynomial.C (d j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Polynomial.X_sub_C_ne_zero _
  rw [hc, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _ h0] at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  have hm := congrArg (fun s : Multiset ℂ => (s.map fun z => f z.re).sum) hr
  simpa [Multiset.map_map] using hm.symm

/-- An eigenframe of `H(ω)` is an eigenframe of the matrix `K` at the reflected sample `sg ω`, with
the eigenvalues in the linear coordinate of §9 [density]. -/
private theorem count_frame {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {ω v : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    (hU : hamiltonian (invDisorder h) ω * U = U * Matrix.diagonal fun j => (v j : ℂ)) :
    (torusK sg h (h ^ 2)⁻¹ (shiftedEdge h) fun x => sg * ω x) * U =
      U * Matrix.diagonal fun j => (edgeCoord sg h (v j) : ℂ) := by
  have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hs' : (sg : ℂ) * sg = 1 := by exact_mod_cast hs
  have hB : shiftedEdge h = sg * (sg * shiftedEdge h) := by rw [← mul_assoc, hs, one_mul]
  have hω : (fun x => sg * (sg * ω x)) = ω := by
    funext x
    rw [← mul_assoc, hs, one_mul]
  rw [hB, torusK_eq_pencil hsg hh, hω, pencil, Matrix.smul_mul, Matrix.sub_mul, hU,
    Matrix.smul_mul, Matrix.one_mul]
  ext x j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, smul_eq_mul, edgeCoord,
    invDisorder]
  push_cast
  linear_combination ((h : ℂ) ^ 2)⁻¹ * U x j * shiftedEdge h * hs'

/-- The count of eigenvalues up to `w` is the sum of the indicator of the half line over the
eigenvalues, §4.1 [ext:3.1]. -/
private theorem count_indicator_sum {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (w : ℝ) :
    (specCount hK w : ℝ≥0∞) = ∑ i, (Set.Iic w).indicator 1 (hK.eigenvalues i) := by
  rw [specCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : hK.eigenvalues i ≤ w
  · rw [Set.indicator_of_mem (Set.mem_Iic.2 hi)]
    simp [hi]
  · rw [Set.indicator_of_notMem (fun hc => hi (Set.mem_Iic.1 hc))]
    simp [hi]

/-- The same bounds for the number of eigenvalues of the model, in the form used in
§74 [pow:sec]. -/
theorem torusSum_moment : ∃ C : ℕ → ℝ, ∀ sg h : ℝ, IsEdgeSign sg → 0 < h → h ≤ 1 →
    ∀ (l : ℕ) [NeZero l], 2 * formLen h ≤ l → ∀ w : ℝ, 0 ≤ w → ∀ k : ℕ,
      ∫⁻ ω, torusSum (l := l) (invDisorder h) {E | edgeCoord sg h E ≤ w} (fun _ _ => 1) ω ^ k
          ∂noiseLaw l ≤ ENNReal.ofReal (C k * ((1 + w) * (l * h) ^ 2) ^ k) := by
  obtain ⟨C, hC⟩ := torusCount_moment
  refine ⟨C, fun sg h hsg hh h1 l _ hl w hw k => ?_⟩
  refine le_trans (le_of_eq ?_) (hC sg h hsg hh h1 l hl w hw k)
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  -- The reflected sample `sg ω` turns the levels of `H(ω)` into the eigenvalues of `K`.
  have hae : ∀ᵐ ω ∂noiseLaw l,
      torusSum (invDisorder h) {E | edgeCoord sg h E ≤ w} (fun _ _ => 1) ω ^ k =
        (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h)
          fun x => sg * ω x) w : ℝ≥0∞) ^ k := by
    filter_upwards [Anderson2D.ae_exists_simpleFrame (l := l) hM] with ω ⟨v, U, hvU⟩
    have hF : simpleFrame (invDisorder h) ω v U := hvU
    refine congrArg (· ^ k) ?_
    rw [torusSum_eq_frame hF _ fun _ _ _ _ => rfl, count_indicator_sum,
      count_eigen_sum _ hF.2.1 (count_frame hsg hh hF.2.2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : edgeCoord sg h (v j) ≤ w <;> simp [hj]
  have hemb : MeasurableEmbedding fun (V : Site l → ℝ) x => sg * V x := by
    have hm : Measurable fun (V : Site l → ℝ) x => sg * V x := by fun_prop
    have hi : Function.LeftInverse (fun (V : Site l → ℝ) x => sg * V x)
        fun (V : Site l → ℝ) x => sg * V x := fun V => by
      funext x
      simp only [← mul_assoc, hs, one_mul]
    exact (MeasurableEquiv.mk ⟨_, _, hi, hi⟩ hm hm).measurableEmbedding
  rw [lintegral_congr_ae hae]
  exact (noiseLaw_sign (l := l) hsg).lintegral_comp_emb hemb fun V =>
    (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) w : ℝ≥0∞) ^ k

/-- The second half of (9.3) [disp:density:3] on tori. -/
theorem edgeTotal_count_le : ∃ C : ℝ, 0 < C ∧ ∀ sg h : ℝ, IsEdgeSign sg → 0 < h → h ≤ 1 →
    ∀ (l : ℕ) (hl : 0 < l), 2 * formLen h ≤ l → ∀ w : ℝ, 0 ≤ w →
      edgeTotal (Space.torus l hl) sg h ((Set.Iic w).indicator 1) ≤
        ENNReal.ofReal (C * (1 + w)) := by
  obtain ⟨C, hC⟩ := torusCount_moment
  refine ⟨max (C 1) 1, by positivity, fun sg h hsg hh h1 l hl hll w hw => ?_⟩
  have : NeZero l := ⟨hl.ne'⟩
  have hA : (0 : ℝ) < (l * h) ^ 2 := by positivity
  have h2 := hC sg h hsg hh h1 l hll w hw 1
  simp only [pow_one] at h2
  rw [edgeTotal_torus hl hsg hh (measurable_one.indicator measurableSet_Iic)]
  simp only [← count_indicator_sum]
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show ((l * h) ^ 2)⁻¹ * (C 1 * ((1 + w) * (l * h) ^ 2)) = C 1 * (1 + w) by
    rw [← mul_assoc (C 1), mul_comm, mul_assoc, mul_inv_cancel₀ hA.ne', mul_one]]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

end AndersonEdge
