module

public import AndersonEdge.Shift.DiskCompare
public import AndersonEdge.Shift.MeshGlue
public import AndersonEdge.Shift.PointSplit
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The inverse at the contacts on two meshes

(62.1) [disp:point-bridge:1]: the restrictions of the inverses of the two meshes to the contacts
differ by the scalar `(2π)⁻¹ log (q/q')` up to a power of the side, in operator norm.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

/-- `F_h` of §62.1 [ss:point-bridge:1]: the inverse of `E - H` at the mesh `a` and the shifted
energy `u`, restricted to the centres of the tiles of `100` units. -/
def contactInv (q m : ℕ) [NeZero q] [NeZero m] (a u : ℝ) (V : Site (100 * m * q) → ℝ) :
    Matrix (Site m) (Site m) ℝ :=
  (sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u) V)⁻¹.submatrix (centreSite 100 q m)
    (centreSite 100 q m)

/-! ### Operator norms -/

section Norms

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private theorem pointCompare_mulVec_sq (A : Matrix m n 𝕜) (x : n → 𝕜) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (WithLp.toLp 2 x)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simpa using h

private theorem pointCompare_norm_le {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → 𝕜, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖x i‖ ^ 2) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [Matrix.toLpLin_apply] using h (WithLp.ofLp x)

/-- A matrix with at most `k` entries in each row and columns of norm at most `t`. -/
private theorem pointCompare_sparse {A : Matrix m n 𝕜} {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hk : ∀ i, (Finset.univ.filter fun j => A i j ≠ 0).card ≤ k)
    (h : ∀ j, ∑ i, ‖A i j‖ ^ 2 ≤ t ^ 2) : ‖A‖ ≤ Real.sqrt k * t := by
  refine pointCompare_norm_le (by positivity) fun x => ?_
  have h1 : ∀ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ k * ∑ j, ‖A i j‖ ^ 2 * ‖x j‖ ^ 2 := by
    intro i
    have e : (A *ᵥ x) i = ∑ j with A i j ≠ 0, A i j * x j := by
      rw [mulVec, dotProduct, Finset.sum_filter_of_ne]
      intro j _ hj h0
      exact hj (by rw [h0, zero_mul])
    have h2 : ‖(A *ᵥ x) i‖ ≤ ∑ j with A i j ≠ 0, ‖A i j‖ * ‖x j‖ := by
      rw [e]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
    calc ‖(A *ᵥ x) i‖ ^ 2 ≤ (∑ j with A i j ≠ 0, ‖A i j‖ * ‖x j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ (Finset.univ.filter fun j => A i j ≠ 0).card *
            ∑ j with A i j ≠ 0, (‖A i j‖ * ‖x j‖) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ k * ∑ j, (‖A i j‖ * ‖x j‖) ^ 2 := by
          refine mul_le_mul (by exact_mod_cast hk i)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Nat.cast_nonneg _)
      _ = _ := by simp only [mul_pow]
  calc ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ∑ i, k * ∑ j, ‖A i j‖ ^ 2 * ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = k * ∑ j, (∑ i, ‖A i j‖ ^ 2) * ‖x j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ k * ∑ j, t ^ 2 * ‖x j‖ ^ 2 := by
        gcongr with j _
        exact h j
    _ = _ := by rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]

/-- The operator norm is at most the Hilbert–Schmidt norm. -/
private theorem pointCompare_norm_le_hs {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ c ^ 2) : ‖A‖ ≤ c := by
  refine pointCompare_norm_le hc fun x => ?_
  calc ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h2 : ‖(A *ᵥ x) i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
        exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    _ = (∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := by rw [Finset.sum_mul]
    _ ≤ _ := by gcongr

/-- The norm on all indices is at least the operator norm. -/
private theorem pointCompare_le_opOn (G : Matrix m n ℂ) :
    ‖G‖ ≤ opOn G Finset.univ Finset.univ := by
  classical
  let e : (Finset.univ : Finset m) ≃ m := Equiv.subtypeUnivEquiv Finset.mem_univ
  let f : (Finset.univ : Finset n) ≃ n := Equiv.subtypeUnivEquiv Finset.mem_univ
  have h : opOn G Finset.univ Finset.univ = ‖G.submatrix e f‖ := rfl
  rw [h]
  refine pointCompare_norm_le (norm_nonneg _) fun x => ?_
  have h1 := pointCompare_mulVec_sq (G.submatrix e f) (x ∘ f)
  have h2 : ∀ i, (G.submatrix e f *ᵥ (x ∘ f)) i = (G *ᵥ x) (e i) := fun i => by
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact Equiv.sum_comp f fun j => G (e i) j * x j
  simp only [h2, Function.comp_apply] at h1
  rwa [Equiv.sum_comp e fun i => ‖(G *ᵥ x) i‖ ^ 2, Equiv.sum_comp f fun j => ‖x j‖ ^ 2] at h1

/-- A real matrix and its complexification have the same operator norm. -/
private theorem pointCompare_norm_map (A : Matrix m n ℝ) :
    ‖A.map fun r => (r : ℂ)‖ = ‖A‖ := by
  refine le_antisymm (pointCompare_norm_le (norm_nonneg _) fun x => ?_)
    (pointCompare_norm_le (norm_nonneg _) fun x => ?_)
  · have hsplit : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hre : ∀ i, ((A.map fun r => (r : ℂ)) *ᵥ x) i =
        ((A *ᵥ fun j => (x j).re) i : ℂ) + ((A *ᵥ fun j => (x j).im) i : ℂ) * Complex.I := by
      intro i
      simp only [mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← Complex.re_add_im (x j)]
      ring
    have h1 := pointCompare_mulVec_sq A fun j => (x j).re
    have h2 := pointCompare_mulVec_sq A fun j => (x j).im
    simp only [Real.norm_eq_abs, sq_abs] at h1 h2
    simp only [hsplit, hre, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, Finset.sum_add_distrib]
    linarith
  · have h1 := pointCompare_mulVec_sq (A.map fun r => (r : ℂ)) fun j => (x j : ℂ)
    have h2 : ∀ i, ((A.map fun r => (r : ℂ)) *ᵥ fun j => (x j : ℂ)) i = ((A *ᵥ x) i : ℂ) := by
      intro i
      simp only [mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    simpa only [h2, Complex.norm_real] using h1

/-- An isometry has norm at most one. -/
private theorem pointCompare_iso_le {J : Matrix m n ℂ} (hJ : Jᴴ * J = 1) : ‖J‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [hJ] at h2
  nlinarith [norm_nonneg J]

/-- The difference of two pairings `s⁻² P* R P`, after (62.2) [disp:point-bridge:2]. -/
private theorem pointCompare_pairing [DecidableEq m] {P P' : Matrix m n ℂ} {R R' : Matrix m m ℂ}
    {s s' p d Γ ε : ℝ} (hs' : 0 < s') (hs : s' ≤ s) (hP : ‖P‖ ≤ p) (hP' : ‖P'‖ ≤ p)
    (hd : ‖P - P'‖ ≤ d) (hR : ‖R‖ ≤ Γ) (hR' : ‖R'‖ ≤ Γ) (hε : ‖R - R'‖ ≤ ε) :
    ‖((s ^ 2)⁻¹ : ℝ) • (Pᴴ * R * P) - ((s' ^ 2)⁻¹ : ℝ) • (P'ᴴ * R' * P')‖ ≤
      (s' ^ 2)⁻¹ * (p ^ 2 * ε + 2 * (d * Γ * p) + 2 * p ^ 2 * (Γ * ((s - s') / s'))) := by
  have hp : 0 ≤ p := (norm_nonneg _).trans hP
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans hR
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hs0 : 0 < s := hs'.trans_le hs
  have tri : ∀ (X Y : Matrix m n ℂ) (Z : Matrix m m ℂ) {x y z : ℝ}, 0 ≤ x → 0 ≤ z → ‖X‖ ≤ x →
      ‖Z‖ ≤ z → ‖Y‖ ≤ y → ‖Xᴴ * Z * Y‖ ≤ x * z * y := by
    intro X Y Z x y z hx hz h1 h2 h3
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ h3 (norm_nonneg _) (by positivity))
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ h2 (norm_nonneg _) hx)
    rwa [Matrix.l2_opNorm_conjTranspose]
  have key : ((s ^ 2)⁻¹ : ℝ) • (Pᴴ * R * P) - ((s' ^ 2)⁻¹ : ℝ) • (P'ᴴ * R' * P') =
      ((s' ^ 2)⁻¹ : ℝ) • (Pᴴ * (R - R') * P + (P - P')ᴴ * R' * P + P'ᴴ * R' * (P - P')) -
        ((s' ^ 2)⁻¹ - (s ^ 2)⁻¹ : ℝ) • (Pᴴ * R * P) := by
    have e : Pᴴ * (R - R') * P + (P - P')ᴴ * R' * P + P'ᴴ * R' * (P - P') =
        Pᴴ * R * P - P'ᴴ * R' * P' := by
      rw [conjTranspose_sub]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [e, smul_sub, sub_smul]
    abel
  have hc : 0 ≤ (s' ^ 2)⁻¹ - (s ^ 2)⁻¹ :=
    sub_nonneg.2 (inv_anti₀ (by positivity) (pow_le_pow_left₀ hs'.le hs 2))
  have hc2 : (s' ^ 2)⁻¹ - (s ^ 2)⁻¹ ≤ (s' ^ 2)⁻¹ * (2 * ((s - s') / s')) := by
    have h1 : (s' ^ 2)⁻¹ - (s ^ 2)⁻¹ = (s' ^ 2)⁻¹ * ((s - s') * (s + s') / s ^ 2) := by
      field_simp
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hs']
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (mul_nonneg hs0.le (sub_nonneg.2 hs)),
      mul_nonneg (sub_nonneg.2 hs) (mul_nonneg (add_pos hs0 hs').le (sub_nonneg.2 hs)),
      mul_nonneg (sub_nonneg.2 hs) (mul_nonneg hs'.le (sub_nonneg.2 hs))]
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg (by positivity)]
  have h1 := tri P P (R - R') hp hε0 hP hε hP
  have h2 := tri (P - P') P R' hd0 hΓ hd hR' hP
  have h3 := tri P' (P - P') R' hp hΓ hP' hR' hd
  have h4 := tri P P R hp hΓ hP hR hP
  have h5 : ‖Pᴴ * (R - R') * P + (P - P')ᴴ * R' * P + P'ᴴ * R' * (P - P')‖ ≤
      p * ε * p + d * Γ * p + p * Γ * d :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  calc _ ≤ (s' ^ 2)⁻¹ * (p * ε * p + d * Γ * p + p * Γ * d) +
        (s' ^ 2)⁻¹ * (2 * ((s - s') / s')) * (p * Γ * p) :=
        add_le_add (mul_le_mul_of_nonneg_left h5 (by positivity))
          (mul_le_mul hc2 h4 (norm_nonneg _) (hc.trans hc2))
    _ = _ := by ring

end Norms

/-! ### Distances on two tori -/

section Distance

/-- The periodic distance in terms of the representatives in `[0, N)`. -/
private theorem pointCompare_cyclic {N : ℕ} [NeZero N] {a b : ZMod N} (h : b.val ≤ a.val) :
    cyclicDist a b = min (a.val - b.val) (N - (a.val - b.val)) := by
  rw [cyclicDist, ← neg_sub a b, ZMod.neg_val, ZMod.val_sub h]
  by_cases h0 : a - b = 0
  · have : a.val - b.val = 0 := by rw [← ZMod.val_sub h, h0, ZMod.val_zero]
    simp [h0, this]
  · rw [ite_eq_right h0]

private theorem pointCompare_cyclic_comm {N : ℕ} (a b : ZMod N) :
    cyclicDist a b = cyclicDist b a := min_comm _ _

/-- Points with the same coordinate in the unit interval have the same distance there. -/
private theorem pointCompare_cyclic_eq {N N' : ℕ} [NeZero N] [NeZero N'] {a b : ZMod N}
    {a' b' : ZMod N'} (ha : a.val * N' = a'.val * N) (hb : b.val * N' = b'.val * N) :
    cyclicDist a b * N' = cyclicDist a' b' * N := by
  have hN := Nat.pos_of_neZero N
  have hN' := Nat.pos_of_neZero N'
  have key : ∀ {a b : ZMod N} {a' b' : ZMod N'}, a.val * N' = a'.val * N →
      b.val * N' = b'.val * N → b.val ≤ a.val → cyclicDist a b * N' = cyclicDist a' b' * N := by
    intro a b a' b' ha hb h
    have h' : b'.val ≤ a'.val := by
      refine Nat.le_of_mul_le_mul_right ?_ hN
      rw [← ha, ← hb]
      exact Nat.mul_le_mul_right _ h
    rw [pointCompare_cyclic h, pointCompare_cyclic h',
      min_mul_of_nonneg _ _ (Nat.zero_le _), min_mul_of_nonneg _ _ (Nat.zero_le _), Nat.sub_mul,
      Nat.sub_mul, Nat.sub_mul, Nat.sub_mul,
      Nat.sub_mul, Nat.sub_mul, ha, hb, mul_comm N N']
  rcases le_total b.val a.val with h | h
  · exact key ha hb h
  · rw [pointCompare_cyclic_comm a, pointCompare_cyclic_comm a']
    exact key hb ha h

private theorem pointCompare_dist_eq {N N' : ℕ} [NeZero N] [NeZero N'] {x y : Site N}
    {x' y' : Site N'}
    (hx : (x.1.val : ℝ) / N = x'.1.val / N' ∧ (x.2.val : ℝ) / N = x'.2.val / N')
    (hy : (y.1.val : ℝ) / N = y'.1.val / N' ∧ (y.2.val : ℝ) / N = y'.2.val / N') :
    (torusDist x y : ℝ) * N' = torusDist x' y' * N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN' : (N' : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N'
  have cast : ∀ {a a' : ℕ}, (a : ℝ) / N = a' / N' → a * N' = a' * N := by
    intro a a' h
    rw [div_eq_div_iff hN hN'] at h
    exact_mod_cast h
  have h1 := pointCompare_cyclic_eq (cast hx.1) (cast hy.1)
  have h2 := pointCompare_cyclic_eq (cast hx.2) (cast hy.2)
  have h3 : torusDist x y * N' = torusDist x' y' * N := by
    rw [torusDist, torusDist, max_mul_of_nonneg _ _ (Nat.zero_le _),
      max_mul_of_nonneg _ _ (Nat.zero_le _), h1, h2]
  exact_mod_cast h3

/-- The distance is at most the length of the representative of least absolute value. -/
private theorem pointCompare_len {N : ℕ} [NeZero N] (x z : Site N) :
    (torusDist x z : ℝ) ≤ Readings.latLen (Packet.cen (z - x)) := by
  have hc (a b : ZMod N) : (cyclicDist a b : ℝ) = |(((b - a).valMinAbs : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    refine congrArg _ ?_
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub b a, ZMod.neg_val]
    by_cases h : b - a = 0
    · simp [h]
    · rw [ite_eq_right h, min_comm]
  have h1 (w : Plane) : |(w.1 : ℝ)| ≤ Readings.latLen w :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (w.2 : ℝ)])
  have h2 (w : Plane) : |(w.2 : ℝ)| ≤ Readings.latLen w :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (w.1 : ℝ)])
  simp only [torusDist, Nat.cast_max, hc]
  exact max_le (h1 (Packet.cen (z - x))) (h2 (Packet.cen (z - x)))

private theorem pointCompare_tri {N : ℕ} [NeZero N] (x y z : Site N) :
    torusDist x y ≤ torusDist x z + torusDist y z := by
  have h (a b : ZMod N) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    by_cases h : a - b = 0
    · simp [h]
    · rw [ite_eq_right h]
  have h' (a b c : ZMod N) : cyclicDist a b ≤ cyclicDist a c + cyclicDist b c := by
    have h1 := ZMod.natAbs_valMinAbs_add_le (a - c) (c - b)
    rw [sub_add_sub_cancel] at h1
    rw [pointCompare_cyclic_comm b c]
    simp only [h]
    exact h1.trans (Int.natAbs_add_le _ _)
  have h1 := h' x.1 y.1 z.1
  have h2 := h' x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The disks of two contacts at distance `2 ρ` have no common site. -/
private theorem pointCompare_disjoint {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {N : ℕ} [NeZero N]
    {ρ : ℝ} (hρ : 3 ≤ ρ) (hN : 2 * ρ ≤ N) {x y z : Site N} (h : 2 * ρ ≤ torusDist x y)
    (hx : diskSrc χ ρ x z ≠ 0) (hy : diskSrc χ ρ y z ≠ 0) : False := by
  have far : ∀ w : Site N, diskSrc χ ρ w z ≠ 0 → (torusDist w z : ℝ) < 2 * ρ / 3 + 1 :=
    fun w hw => (pointCompare_len w z).trans_lt
      (lt_of_not_ge fun h' => hw (diskSrc_supp hχ hρ hN w z (Or.inr h')))
  have h1 : (torusDist x y : ℝ) ≤ torusDist x z + torusDist y z := by
    exact_mod_cast pointCompare_tri x y z
  linarith [far x hx, far y hy]

end Distance

/-! ### The pencil and `K` -/

section Pencil

variable {N : ℕ} [NeZero N] {h : ℝ}

/-- `K = h⁻² (E - H)`, §62.1 [ss:point-bridge:1]. -/
private theorem pointCompare_meshK (hh : 0 < h) (u : ℝ) (V : Site N → ℝ) :
    meshK h u V = (((h ^ 2)⁻¹ : ℝ) : ℂ) •
      (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V).map fun r => (r : ℂ) := by
  have hhop : ∀ x y : Site N, (((Anderson2D.hopping N x y).re : ℝ) : ℂ) = hopping N x y := by
    intro x y
    have hre (p : Prop) [Decidable p] :
        (((if p then (1 : ℂ) else 0).re : ℝ) : ℂ) = if p then (1 : ℂ) else 0 := by
      split_ifs <;> simp
    simp only [Anderson2D.hopping, hopping, Matrix.of_apply, Complex.add_re, Complex.ofReal_add,
      hre]
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [(meshK_eq hh u V).1]
  generalize Real.log (1 / h) / (2 * Real.pi) - u = d
  ext x y
  simp only [sitePencil, Anderson2D.Sampling.torusHam, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, hhop]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    push_cast
    field_simp
    ring
  · simp only [Matrix.one_apply_ne hxy, Matrix.diagonal_apply_ne _ hxy]
    push_cast
    ring

/-- `K` and the pencil are invertible together. -/
private theorem pointCompare_unit (hh : 0 < h) (u : ℝ) (V : Site N → ℝ) :
    IsUnit (meshK h u V).det ↔
      IsUnit (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V).det := by
  have e : ((sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V).map
      fun r => (r : ℂ)).det =
        ((sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  have hc : ((((h ^ 2)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (inv_pos.2 (pow_pos hh 2)).ne'
  rw [pointCompare_meshK hh, Matrix.det_smul, e, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
    mul_ne_zero_iff, Complex.ofReal_ne_zero]
  exact and_iff_right (pow_ne_zero _ hc)

/-- `K⁻¹ = h² (E - H)⁻¹`. -/
private theorem pointCompare_inv (hh : 0 < h) (u : ℝ) (V : Site N → ℝ)
    (hu : IsUnit (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V).det) :
    (meshK h u V)⁻¹ = ((h ^ 2 : ℝ) : ℂ) •
      ((sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V)⁻¹).map fun r => (r : ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  have e : ((sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V).map fun r => (r : ℂ)) *
      ((sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V)⁻¹).map (fun r => (r : ℂ)) = 1 := by
    have h1 := Matrix.map_mul (L := sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V)
      (M := (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V)⁻¹) (f := Complex.ofRealHom)
    rw [Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)] at h1
    exact h1.symm
  rw [pointCompare_meshK hh, Matrix.smul_mul, Matrix.mul_smul, e, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_pos hh 2).ne', Complex.ofReal_one, one_smul]

/-- The scaled norm of the inverse is the norm of `K⁻¹`. -/
private theorem pointCompare_inv_norm (hh : 0 < h) (u : ℝ) (V : Site N → ℝ)
    (hu : IsUnit (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V).det) :
    ‖(meshK h u V)⁻¹‖ =
      h ^ 2 * ‖(sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V)⁻¹‖ := by
  rw [pointCompare_inv hh u V hu, norm_smul, pointCompare_norm_map, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

end Pencil

/-! ### The regular parts on the pieces -/

section Regular

variable {χ : ℝ → ℝ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ} [NeZero N]

/-- The sources `j_x` of the contacts as the columns of a matrix. -/
def pointCompare_col (χ : ℝ → ℝ) (ρ : ℝ) (x : κ → Site N) : Matrix (Site N) κ ℝ :=
  Matrix.of fun z i => diskSrc χ ρ (x i) z

/-- The columns `j_x` as densities on the pieces of the unit square, in the basis of `meshIso`. -/
def pointCompare_step {ι : Type*} (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (χ : ℝ → ℝ) (ρ : ℝ)
    (x : κ → Site N) : Matrix ι κ ℂ :=
  (N : ℂ) • (meshIso S c * (pointCompare_col χ ρ x).map fun r => (r : ℂ))

omit [Fintype κ] [DecidableEq κ] in
private theorem pointCompare_step_apply {ι : Type*} (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (ρ : ℝ)
    (x : κ → Site N) (i : ι) (y : κ) : pointCompare_step S c χ ρ x i y =
      ((Real.sqrt (pieceArea S i) * ((N : ℝ) ^ 2 * diskSrc χ ρ (x y) (c i)) : ℝ) : ℂ) := by
  simp only [pointCompare_step, pointCompare_col, Matrix.smul_apply, Matrix.mul_apply, meshIso,
    Matrix.of_apply, Matrix.map_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, smul_eq_mul]
  push_cast
  ring

/-- The sources of separated contacts have disjoint supports, so their matrix has the norm of one
column. -/
private theorem pointCompare_col_norm (hχ : IsDiskCutoff χ) {ρ Cj : ℝ} (hρ : 3 ≤ ρ)
    (hN : 2 * ρ ≤ N) (hCj : 0 < Cj) (H : ∀ x : Site N, (∀ z, |diskSrc χ ρ x z| ≤ Cj / ρ ^ 2) ∧
      ∑ z, |diskSrc χ ρ x z| ≤ Cj) {x : κ → Site N}
    (hx : ∀ i j, i ≠ j → 2 * ρ ≤ torusDist (x i) (x j)) :
    ‖(pointCompare_col χ ρ x).map fun r => (r : ℂ)‖ ≤ Cj / ρ := by
  have hρ0 : 0 < ρ := by linarith
  rw [pointCompare_norm_map]
  refine (pointCompare_sparse (k := 1) (t := Cj / ρ) (by positivity) (fun z => ?_)
    fun i => ?_).trans_eq (by rw [Nat.cast_one, Real.sqrt_one, one_mul])
  · refine Finset.card_le_one.2 fun i hi j hj => ?_
    by_contra hij
    exact pointCompare_disjoint hχ hρ hN (hx i j hij) (Finset.mem_filter.1 hi).2
      (Finset.mem_filter.1 hj).2
  · obtain ⟨h1, h2⟩ := H (x i)
    calc ∑ z, ‖pointCompare_col χ ρ x z i‖ ^ 2
        ≤ ∑ z, Cj / ρ ^ 2 * |diskSrc χ ρ (x i) z| := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [pointCompare_col, Matrix.of_apply, Real.norm_eq_abs, pow_two |diskSrc χ ρ (x i) z|]
          exact mul_le_mul_of_nonneg_right (h1 z) (abs_nonneg _)
      _ ≤ Cj / ρ ^ 2 * Cj := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (Cj / ρ) ^ 2 := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- The pairings `⟨j_x, B⁻¹ j_y⟩` as pairings of densities on the pieces. -/
private theorem pointCompare_regular {ι : Type*} [Fintype ι] {S : ι → Set (ℝ × ℝ)}
    {c : ι → Site N} (hS : IsPieces S) (hc : IsRefined N S c) {h : ℝ} (hh : 0 < h) (u ρ : ℝ)
    (V : Site N → ℝ) (hu : IsUnit (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V).det)
    (x : κ → Site N) :
    (Matrix.of fun i j => diskSrc χ ρ (x i) ⬝ᵥ
        (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V)⁻¹ *ᵥ diskSrc χ ρ (x j)).map
          (fun r => (r : ℂ)) =
      (((N * h) ^ 2)⁻¹ : ℝ) • ((pointCompare_step S c χ ρ x)ᴴ * meshLift S c (meshK h u V)⁻¹ *
        pointCompare_step S c χ ρ x) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [pointCompare_inv hh u V hu]
  generalize (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V)⁻¹ = A
  set J := pointCompare_col χ ρ x with hJ
  have hJJ := meshIso_isometry hS hc
  have hre : (J.map fun r => (r : ℂ))ᴴ = Jᵀ.map fun r => (r : ℂ) := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply,
      Complex.star_def, Complex.conj_ofReal]
  have h1 : (Matrix.of fun i j => diskSrc χ ρ (x i) ⬝ᵥ A *ᵥ diskSrc χ ρ (x j)) = Jᵀ * (A * J) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [dotProduct, mulVec, Matrix.mul_apply, hJ, pointCompare_col, Matrix.of_apply,
      Matrix.transpose_apply]
  have h2 : (Jᵀ * (A * J)).map (fun r => (r : ℂ)) =
      (J.map fun r => (r : ℂ))ᴴ * ((A.map fun r => (r : ℂ)) * J.map fun r => (r : ℂ)) := by
    rw [hre]
    have e1 := Matrix.map_mul (L := Jᵀ) (M := A * J) (f := Complex.ofRealHom)
    have e2 := Matrix.map_mul (L := A) (M := J) (f := Complex.ofRealHom)
    rw [e2] at e1
    exact e1
  have h3 : (pointCompare_step S c χ ρ x)ᴴ * meshLift S c (((h ^ 2 : ℝ) : ℂ) •
      A.map fun r => (r : ℂ)) * pointCompare_step S c χ ρ x = (((N * h) ^ 2 : ℝ) : ℂ) •
        ((J.map fun r => (r : ℂ))ᴴ * ((A.map fun r => (r : ℂ)) * J.map fun r => (r : ℂ))) := by
    unfold pointCompare_step meshLift
    rw [← hJ]
    set I := meshIso S c
    set Jc := J.map fun r => (r : ℂ)
    set Ac := A.map fun r => (r : ℂ)
    have e : (I * Jc)ᴴ * (I * (((h ^ 2 : ℝ) : ℂ) • Ac) * Iᴴ) * (I * Jc) =
        ((h ^ 2 : ℝ) : ℂ) • (Jcᴴ * (Ac * Jc)) := by
      calc (I * Jc)ᴴ * (I * (((h ^ 2 : ℝ) : ℂ) • Ac) * Iᴴ) * (I * Jc)
          = Jcᴴ * (Iᴴ * I) * (((h ^ 2 : ℝ) : ℂ) • Ac) * (Iᴴ * I) * Jc := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hJJ, Matrix.mul_one, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, e,
      smul_smul, smul_smul]
    refine congrArg (fun z : ℂ => z • (Jcᴴ * (Ac * Jc))) ?_
    simp only [Complex.star_def, Complex.conj_natCast]
    push_cast
    ring
  have hr : ∀ (a : ℝ) (X : Matrix κ κ ℂ), a • X = (a : ℂ) • X := fun a X => by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hNh : (((N * h) ^ 2)⁻¹ : ℝ) * (N * h) ^ 2 = 1 := by
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact inv_mul_cancel₀ (pow_ne_zero 2 (mul_ne_zero hN' hh.ne'))
  rw [h1, h2, h3, hr, smul_smul, ← Complex.ofReal_mul, hNh, Complex.ofReal_one, one_smul]

end Regular

/-- The regular parts of (62.2) [disp:point-bridge:2] on two meshes, §62.1 [ss:point-bridge:1]: `ε`
bounds the difference (8.2) [disp:proxy:2], `Γ` the inverses, `r` is the radius of the disks in the
unit square, and the scaled sides `N h` and `N' h'` may differ. -/
theorem regular_compare {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) : ∃ C : ℝ, 0 < C ∧
    ∀ (N N' : ℕ) [NeZero N] [NeZero N'] (h h' u r Γ ε δ : ℝ), N' ≤ N → 0 < h → 0 < h' →
    (N' : ℝ) * h' ≤ N * h → (N : ℝ) * h ≤ 2 * (N' * h') → 0 < r → r ≤ 1 / 2 → 3 ≤ r * N' →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N') (g : ι → ℝ) (x : κ → Site N)
      (x' : κ → Site N'),
      IsPieces S → IsRefined N S c → IsRefined N' S c' → MeshClose S c c' h h' u ε δ g →
      (∀ i, ((x i).1.val : ℝ) / N = (x' i).1.val / N' ∧
        ((x i).2.val : ℝ) / N = (x' i).2.val / N') →
      (∀ i j, i ≠ j → 2 * (r * N) ≤ torusDist (x i) (x j)) →
      let B := sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) (meshField S c g)
      let B' := sitePencil h' (Real.log (1 / h') / (2 * Real.pi) - u) (meshField S c' g)
      h ^ 2 * ‖B⁻¹‖ ≤ Γ → h' ^ 2 * ‖B'⁻¹‖ ≤ Γ →
        ‖Matrix.of fun i j => diskSrc χ (r * N) (x i) ⬝ᵥ B⁻¹ *ᵥ diskSrc χ (r * N) (x j) -
            diskSrc χ (r * N') (x' i) ⬝ᵥ B'⁻¹ *ᵥ diskSrc χ (r * N') (x' j)‖ ≤
          C / (r * (N' * h')) ^ 2 *
            (ε + Γ * ((N * h - N' * h') / (N' * h')) + Γ / (r * N')) := by
  obtain ⟨Cj, hCj, Hj⟩ := diskSrc_le hχ
  obtain ⟨Cd, hCd, Hd⟩ := disk_step hχ
  refine ⟨2 * Cj ^ 2 + 4 * Real.sqrt Cd * Cj, by positivity, ?_⟩
  intro N N' _ _ h h' u r Γ ε δ hNN hh hh' hs _ hr hr2 hrN ι κ _ _ _ _ S c c' g x x' hS hc hc' hg
    hx hsep B B' hB hB'
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hN' : (0 : ℝ) < N' := by exact_mod_cast Nat.pos_of_neZero N'
  have hle : (N' : ℝ) ≤ N := by exact_mod_cast hNN
  have hrN0 : 3 ≤ r * N := hrN.trans (mul_le_mul_of_nonneg_left hle hr.le)
  have h2N : 2 * (r * N) ≤ N := by nlinarith
  have h2N' : 2 * (r * N') ≤ N' := by nlinarith
  -- the contacts are separated on the coarse mesh too
  have hsep' : ∀ i j, i ≠ j → 2 * (r * N') ≤ torusDist (x' i) (x' j) := by
    intro i j hij
    have h1 := pointCompare_dist_eq (hx i) (hx j)
    have h2 := mul_le_mul_of_nonneg_right (hsep i j hij) hN'.le
    rw [h1] at h2
    refine le_of_mul_le_mul_right ?_ hN
    linarith
  have hu : IsUnit B.det := (pointCompare_unit hh u _).1 hg.fst
  have hu' : IsUnit B'.det := (pointCompare_unit hh' u _).1 hg.snd
  set P := pointCompare_step S c χ (r * N) x with hP
  set P' := pointCompare_step S c' χ (r * N') x' with hP'
  have hPn : ∀ (M : ℕ) [NeZero M] (d : ι → Site M) (y : κ → Site M), IsRefined M S d →
      3 ≤ r * M → 2 * (r * M) ≤ M → (∀ i j, i ≠ j → 2 * (r * M) ≤ torusDist (y i) (y j)) →
      ‖pointCompare_step S d χ (r * M) y‖ ≤ Cj / r := by
    intro M _ d y hd h3 h2 hy
    have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
    have h4 := pointCompare_col_norm hχ h3 h2 hCj
      (fun z => ⟨(Hj M (r * M) h3 h2 z).1, (Hj M (r * M) h3 h2 z).2.1⟩) hy
    have h5 : ‖meshIso S d * (pointCompare_col χ (r * M) y).map fun r => (r : ℂ)‖ ≤
        1 * (Cj / (r * M)) :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (pointCompare_iso_le (meshIso_isometry hS hd))
        h4 (norm_nonneg _) zero_le_one)
    rw [pointCompare_step, norm_smul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left h5 hM.le).trans_eq ?_
    field_simp
  -- the two sources on one piece
  have hΔ : ‖P - P'‖ ≤ 2 * (Real.sqrt Cd / (r ^ 2 * N')) := by
    refine (pointCompare_sparse (k := 2) (t := Real.sqrt Cd / (r ^ 2 * N')) (by positivity)
      (fun i => ?_) fun y => ?_).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    · have hsub : (Finset.univ.filter fun y => (P - P') i y ≠ 0) ⊆
          (Finset.univ.filter fun y => diskSrc χ (r * N) (x y) (c i) ≠ 0) ∪
            Finset.univ.filter fun y => diskSrc χ (r * N') (x' y) (c' i) ≠ 0 := by
        intro y hy
        by_contra h0
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
          not_not] at h0
        refine (Finset.mem_filter.1 hy).2 ?_
        rw [Matrix.sub_apply, hP, hP', pointCompare_step_apply, pointCompare_step_apply, h0.1, h0.2]
        simp
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (b := 1) (d := 1) ?_ ?_))
      · refine Finset.card_le_one.2 fun a ha b hb => ?_
        by_contra hab
        exact pointCompare_disjoint hχ hrN0 h2N (hsep a b hab) (Finset.mem_filter.1 ha).2
          (Finset.mem_filter.1 hb).2
      · refine Finset.card_le_one.2 fun a ha b hb => ?_
        by_contra hab
        exact pointCompare_disjoint hχ hrN h2N' (hsep' a b hab) (Finset.mem_filter.1 ha).2
          (Finset.mem_filter.1 hb).2
    · have h1 := Hd N N' r hNN hr hr2 hrN S c c' hS hc hc' (x y) (x' y) (hx y).1 (hx y).2
      have e : (Real.sqrt Cd / (r ^ 2 * N')) ^ 2 = Cd / (r ^ 2 * N') ^ 2 := by
        rw [div_pow, Real.sq_sqrt hCd.le]
      rw [e]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h1
      rw [Matrix.sub_apply, hP, hP', pointCompare_step_apply, pointCompare_step_apply,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow,
        Real.sq_sqrt (show 0 ≤ pieceArea S i from ENNReal.toReal_nonneg)]
    · rw [Real.sqrt_le_left (by norm_num)]
      norm_num
  -- the two lifts
  have hL : ∀ (M : ℕ) [NeZero M] (d : ι → Site M) (T : Matrix (Site M) (Site M) ℂ),
      IsRefined M S d → ‖meshLift S d T‖ ≤ ‖T‖ := by
    intro M _ d T hd
    have h1 := pointCompare_iso_le (meshIso_isometry hS hd)
    have h2 : ‖(meshIso S d)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    calc ‖meshLift S d T‖ ≤ ‖meshIso S d * T‖ * ‖(meshIso S d)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖meshIso S d * T‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ ‖meshIso S d‖ * ‖T‖ := by rw [mul_one]; exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖T‖ := one_mul _
  have hR : ‖meshLift S c (meshK h u (meshField S c g))⁻¹‖ ≤ Γ :=
    (hL N c _ hc).trans ((pointCompare_inv_norm hh u _ hu).trans_le hB)
  have hR' : ‖meshLift S c' (meshK h' u (meshField S c' g))⁻¹‖ ≤ Γ :=
    (hL N' c' _ hc').trans ((pointCompare_inv_norm hh' u _ hu').trans_le hB')
  have hRR : ‖meshLift S c (meshK h u (meshField S c g))⁻¹ -
      meshLift S c' (meshK h' u (meshField S c' g))⁻¹‖ ≤ ε :=
    (pointCompare_le_opOn _).trans hg.op
  have hs' : 0 < (N' : ℝ) * h' := by positivity
  have key := pointCompare_pairing hs' hs (hPn N c x hc hrN0 h2N hsep)
    (hPn N' c' x' hc' hrN h2N' hsep') hΔ hR hR' hRR
  have e1 := pointCompare_regular (χ := χ) hS hc hh u (r * N) _ hu x
  have e2 := pointCompare_regular (χ := χ) hS hc' hh' u (r * N') _ hu' x'
  rw [← hP, ← hP', ← e1, ← e2, ← Matrix.map_sub _ (fun a b => Complex.ofReal_sub a b),
    pointCompare_norm_map] at key
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · exact congrArg _ (Matrix.ext fun i j => by
      simp only [Matrix.sub_apply, Matrix.of_apply, B, B'])
  · have hΓ : 0 ≤ Γ := (norm_nonneg _).trans hR
    have hε : 0 ≤ ε := (norm_nonneg _).trans hRR
    have hD : 0 ≤ (N * h - N' * h') / (N' * h') := div_nonneg (sub_nonneg.2 hs) hs'.le
    set D := (N * h - N' * h') / (N' * h')
    have hE : 0 ≤ Γ / (r * N') := by positivity
    have e : ((N' * h') ^ 2)⁻¹ * ((Cj / r) ^ 2 * ε +
        2 * (2 * (Real.sqrt Cd / (r ^ 2 * N')) * Γ * (Cj / r)) + 2 * (Cj / r) ^ 2 * (Γ * D)) =
        (Cj ^ 2 * ε + 4 * Real.sqrt Cd * Cj * (Γ / (r * N')) + 2 * Cj ^ 2 * (Γ * D)) /
          (r * (N' * h')) ^ 2 := by
      field_simp
      ring
    rw [e, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have a1 : 0 ≤ Cj ^ 2 := by positivity
    have a2 : 0 ≤ 4 * Real.sqrt Cd * Cj := by positivity
    have a3 : 0 ≤ Γ * D := mul_nonneg hΓ hD
    nlinarith [mul_nonneg a1 hε, mul_nonneg a2 hε, mul_nonneg a2 a3, mul_nonneg a1 hE]

/-! ### The inverse on one mesh under a law of tiles -/

section Moment

variable {q m : ℕ} [NeZero q] [NeZero m]

/-- The cells of one mesh as pieces, and the tiles of `100` units, §8.1 [ss:proxy:1]. -/
private theorem pointCompare_cells : IsPieces (meshCell (100 * m * q)) ∧
    IsTiling 100 ((100 * m : ℕ) : ℝ) (meshCell (100 * m * q)) (tileOf 100 q m) := by
  have h : ∀ (n : ℕ) [NeZero n], n = q * 1 → IsPieces (meshCell (100 * m * n)) ∧
      IsTiling 100 ((100 * m : ℕ) : ℝ) (meshCell (100 * m * n)) (tileOf 100 n m) := by
    rintro _ _ rfl
    exact ⟨refine_pieces.1, refine_pieces.2.2.2⟩
  exact h q (mul_one q).symm

/-- Independent tiles of density at most `3/2` are a tile law on the cells of the mesh. -/
private theorem pointCompare_law {μ : Measure (TileField (100 * q))} (hμ : IsProbabilityMeasure μ)
    (h : μ ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * q)) : MeshTileLaw (tileOf 100 q m)
      ((Measure.pi fun _ : Site m => μ).map (gluePot 100 q m 1)) := by
  have key : ∀ (n : ℕ) [NeZero n], n = q * 1 → ∀ μ : Measure (TileField (100 * n)),
      IsProbabilityMeasure μ → μ ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * n) →
      MeshTileLaw (tileOf 100 n m)
        ((Measure.pi fun _ : Site m => μ).map (gluePot 100 n m 1)) := by
    rintro _ _ rfl μ hμ h
    exact (refine_law hμ h).1
  exact key q (mul_one q).symm μ hμ h

/-- On its own cells the field of a mesh is the sample. -/
private theorem pointCompare_field {N : ℕ} [NeZero N] (g : Site N → ℝ) :
    meshField (meshCell N) id g = g := by
  funext x
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h (a : ℝ) : volume (Set.Ico (a / N) ((a + 1) / N)) = ENNReal.ofReal (N : ℝ)⁻¹ := by
    rw [Real.volume_Ico, show (a + 1) / N - a / N = (N : ℝ)⁻¹ by ring]
  have h1 : Real.sqrt (pieceArea (meshCell N) x) = (N : ℝ)⁻¹ := by
    unfold pieceArea meshCell
    rw [Measure.volume_eq_prod, Measure.prod_prod, h, h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul_self (by positivity)]
  rw [meshField]
  simp only [id_eq]
  rw [Finset.filter_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x), Finset.sum_singleton, h1,
    mul_inv_cancel_left₀ hN]

omit [NeZero m] in
private theorem pointCompare_glue_meas : Measurable (gluePot 100 q m 1 :
    (Site m → TileField (100 * q)) → Site (100 * m * q) → ℝ) :=
  Measurable.of_eval fun _ =>
    ((measurable_pi_apply _).comp (measurable_pi_apply _)).div_const _

/-- The powers of the norm of the inverse are measurable in the field, §8.5 [ss:proxy:5]. -/
private theorem pointCompare_hs_meas {N : ℕ} [NeZero N] (h u q : ℝ) :
    Measurable fun V : Site N → ℝ =>
      ENNReal.ofReal (hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ ^ q) := by
  have hK : ∀ x y : Site N, Measurable fun V : Site N → ℝ => meshK h u V x y := by
    intro x y
    simp only [meshK, torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.diagonal_apply_eq]
      fun_prop
    · simp only [Matrix.diagonal_apply_ne _ hxy]
      fun_prop
  refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ q)
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun b _ => (matrix_inv_measurable hK a b).norm.pow_const 2)

/-- `2 + log R ≤ R` on the sides in use. -/
private theorem pointCompare_log {R : ℝ} (hR : 100 ≤ R) : 2 + Real.log R ≤ R := by
  have h0 : 0 < R := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h0)
  rw [Real.log_sqrt h0.le] at h1
  have h2 := Real.sq_sqrt h0.le
  have h3 : 2 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith

/-- A constant is absorbed in a power of the side. -/
private theorem pointCompare_absorb {R C : ℝ} (hR : 100 ≤ R) : C ≤ R ^ C := by
  have h0 : 0 < R := by linarith
  have h1 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le h0]
    linarith [Real.exp_one_lt_d9]
  rcases le_total C 0 with hC | hC
  · exact hC.trans (Real.rpow_pos_of_pos h0 _).le
  · rw [Real.rpow_def_of_pos h0]
    nlinarith [Real.add_one_le_exp (Real.log R * C)]

private theorem pointCompare_side : (100 : ℝ) ≤ ((100 * m : ℕ) : ℝ) := by
  have : 1 ≤ m := Nat.pos_of_neZero m
  exact_mod_cast (by omega : 100 ≤ 100 * m)

end Moment

/-- The inverse of `D` is at most a power of the side `R = 100 m` outside a small probability, by
(8.11) [disp:proxy:11] (§62.1 [ss:point-bridge:1]). -/
theorem pencil_inverse_prob (δ : ℝ) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q m : ℕ) [NeZero q] [NeZero m]
    (h u : ℝ) (μ : Measure (TileField (100 * q))), IsProbabilityMeasure μ →
    μ ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * q) → 0 < h → h ≤ 1 → 1 ≤ q * h → q * h ≤ 2 →
    |u| ≤ (1 + Real.log ((100 * m : ℕ) : ℝ)) ^ 2 →
      (Measure.pi fun _ : Site m => μ) {w |
        let B := sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) (gluePot 100 q m 1 w)
        ¬ (IsUnit B.det ∧ h ^ 2 * ‖B⁻¹‖ ≤ ((100 * m : ℕ) : ℝ) ^ C₁)} ≤
        ENNReal.ofReal (((100 * m : ℕ) : ℝ) ^ (-δ)) := by
  obtain ⟨C, hC, H⟩ := mesh_inverse_moment (A := 100) (q := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨2 * (|δ| + 5 + C), by positivity, ?_⟩
  intro q m _ _ h u μ hμ hμle hh hh1 hqh hqh2 hu
  have hR := pointCompare_side (m := m)
  have hNR : ((100 * m * q : ℕ) : ℝ) * h = ((100 * m : ℕ) : ℝ) * (q * h) := by
    push_cast
    ring
  set R : ℝ := ((100 * m : ℕ) : ℝ) with hRdef
  have hR0 : 0 < R := by linarith
  obtain ⟨hS, hT⟩ := pointCompare_cells (q := q) (m := m)
  have hν := pointCompare_law (m := m) hμ hμle
  set ν := (Measure.pi fun _ : Site m => μ).map (gluePot 100 q m 1) with hνdef
  have hmesh : IsMesh 100 R h (100 * m * q) := by
    refine ⟨by linarith, hh, hh1, ?_, ?_⟩
    · rw [hNR]
      nlinarith
    · rw [hNR]
      nlinarith
  have hc : IsRefined (100 * m * q) (meshCell (100 * m * q)) id := fun i => subset_rfl
  have hmom := H R h (100 * m * q) hmesh (meshCell (100 * m * q)) id (tileOf 100 q m) ν hS hc hT
    hν u
  have hae := mesh_ae_isUnit hS hc hν hh u
  simp only [pointCompare_field] at hmom hae
  have hcast : ENNReal.ofReal (C * R ^ 4 * (1 + |u|) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (C * R ^ (5 : ℝ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 + |u|) ^ (1 / 2 : ℝ) ≤ R := by
      rw [← Real.sqrt_eq_rpow]
      refine (Real.sqrt_le_left hR0.le).2 ?_
      have h2 := pointCompare_log hR
      have h3 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
      calc 1 + |u| ≤ (2 + Real.log R) ^ 2 := by nlinarith
        _ ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have h4 : R ^ (5 : ℝ) = R ^ 4 * R := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [h4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  set T : ℝ := R ^ (|δ| + 5 + C) with hTdef
  have hT0 : 0 < T := Real.rpow_pos_of_pos hR0 _
  have hmarkov : ν {V | ENNReal.ofReal T ≤
      ENNReal.ofReal (hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ ^ (1 / 2 : ℝ))} ≤
        ENNReal.ofReal (R ^ (-δ)) := by
    have h1 := (mul_meas_ge_le_lintegral (μ := ν) (pointCompare_hs_meas h u (1 / 2))
      (ENNReal.ofReal T)).trans (hmom.trans hcast)
    have h2 : C * R ^ (5 : ℝ) ≤ T * R ^ (-δ) := by
      calc C * R ^ (5 : ℝ) ≤ R ^ C * R ^ (5 : ℝ) :=
            mul_le_mul_of_nonneg_right (pointCompare_absorb hR) (Real.rpow_pos_of_pos hR0 _).le
        _ = R ^ (C + 5) := (Real.rpow_add hR0 _ _).symm
        _ ≤ R ^ (|δ| + 5 + C + -δ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [le_abs_self δ])
        _ = T * R ^ (-δ) := Real.rpow_add hR0 _ _
    have h3 := h1.trans (ENNReal.ofReal_le_ofReal h2)
    rw [ENNReal.ofReal_mul hT0.le] at h3
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hT0).ne' ENNReal.ofReal_ne_top).1 h3
  refine (Measure.le_map_apply (μ := Measure.pi fun _ : Site m => μ)
    (pointCompare_glue_meas (q := q) (m := m)).aemeasurable {V |
      let B := sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V
      ¬ (IsUnit B.det ∧ h ^ 2 * ‖B⁻¹‖ ≤ R ^ (2 * (|δ| + 5 + C)))}).trans ?_
  rw [← hνdef]
  have hsub : {V : Site (100 * m * q) → ℝ |
      let B := sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V
      ¬ (IsUnit B.det ∧ h ^ 2 * ‖B⁻¹‖ ≤ R ^ (2 * (|δ| + 5 + C)))} ⊆
        {V | ¬ IsUnit (meshK h u V).det} ∪ {V | ENNReal.ofReal T ≤
          ENNReal.ofReal (hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ ^ (1 / 2 : ℝ))} := by
    intro V hV
    by_cases hU : IsUnit (meshK h u V).det
    swap
    · exact Or.inl hU
    refine Or.inr (ENNReal.ofReal_le_ofReal ?_)
    have hU' := (pointCompare_unit hh u V).1 hU
    by_contra hlt
    refine hV ⟨hU', ?_⟩
    rw [← pointCompare_inv_norm hh u V hU']
    have h0 : 0 ≤ hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ := Real.sqrt_nonneg _
    refine (pointCompare_norm_le_hs h0 ?_).trans ?_
    · rw [hsOn, Real.sq_sqrt (by positivity)]
    · rw [not_le, ← Real.sqrt_eq_rpow, Real.sqrt_lt' hT0] at hlt
      refine hlt.le.trans_eq ?_
      rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
      refine congrArg _ ?_
      push_cast
      ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h0 : ν {V | ¬ IsUnit (meshK h u V).det} = 0 := hae
  rw [h0, zero_add]
  exact hmarkov

/-! ### The contacts of one mesh -/

section Contacts

variable {q m : ℕ} [NeZero q] [NeZero m]

private theorem pointCompare_centre_val (a : ZMod m) :
    ((a.val * (100 * q) + 100 / 2 * q : ℕ) : ZMod (100 * m * q)).val =
      a.val * (100 * q) + 50 * q := by
  have hq : 0 < q := Nat.pos_of_neZero q
  have h1 := Nat.mul_le_mul_right (100 * q) (Nat.succ_le_of_lt (ZMod.val_lt a))
  have h2 : 100 * m * q = m * (100 * q) := by ring
  have h3 : (a.val).succ * (100 * q) = a.val * (100 * q) + 100 * q := by
    rw [Nat.succ_mul]
  rw [ZMod.val_natCast_of_lt (by omega)]

/-- The centres of two tiles are at least `100` units apart. -/
private theorem pointCompare_centre_dist {i j : Site m} (hij : i ≠ j) :
    100 * q ≤ torusDist (centreSite 100 q m i) (centreSite 100 q m j) := by
  have key : ∀ a b : ZMod m, a ≠ b → 100 * q ≤
      cyclicDist ((a.val * (100 * q) + 100 / 2 * q : ℕ) : ZMod (100 * m * q))
        ((b.val * (100 * q) + 100 / 2 * q : ℕ) : ZMod (100 * m * q)) := by
    have aux : ∀ a b : ZMod m, b.val < a.val → 100 * q ≤
        cyclicDist ((a.val * (100 * q) + 100 / 2 * q : ℕ) : ZMod (100 * m * q))
          ((b.val * (100 * q) + 100 / 2 * q : ℕ) : ZMod (100 * m * q)) := by
      intro a b hab
      have h1 := Nat.mul_le_mul_right (100 * q) (Nat.succ_le_of_lt hab)
      have h2 := Nat.mul_le_mul_right (100 * q) (Nat.succ_le_of_lt (ZMod.val_lt a))
      have h3 : 100 * m * q = m * (100 * q) := by ring
      rw [Nat.succ_mul] at h1 h2
      rw [pointCompare_cyclic (by rw [pointCompare_centre_val, pointCompare_centre_val]; omega),
        pointCompare_centre_val, pointCompare_centre_val, h3]
      refine le_min ?_ ?_ <;> omega
    intro a b hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · rw [pointCompare_cyclic_comm]
      exact aux b a h
    · exact absurd (ZMod.val_injective m h) hab
    · exact aux a b h
  rw [torusDist]
  by_cases h : i.1 = j.1
  · exact (key _ _ fun h' => hij (Prod.ext h h')).trans (le_max_right _ _)
  · exact (key _ _ h).trans (le_max_left _ _)

private theorem pointCompare_centre_inj : Function.Injective (centreSite 100 q m) := by
  intro i j h
  by_contra hij
  have h1 := pointCompare_centre_dist (q := q) hij
  have h2 : torusDist (centreSite 100 q m j) (centreSite 100 q m j) = 0 := by
    simp [torusDist, cyclicDist]
  rw [h, h2] at h1
  have := Nat.pos_of_neZero q
  omega

/-- The centre of a tile in the unit square does not depend on the mesh. -/
private theorem pointCompare_centre_coord (a : ZMod m) :
    (((a.val * (100 * q) + 100 / 2 * q : ℕ) : ZMod (100 * m * q)).val : ℝ) /
      ((100 * m * q : ℕ) : ℝ) = (a.val * 100 + 50) / (100 * m) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [pointCompare_centre_val]
  push_cast
  field_simp

private theorem pointCompare_card : (Fintype.card (Site m) : ℝ) = (m : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]

/-- The shift `c_h - u` against the square of the size of the forms. -/
private theorem pointCompare_shift {h u L p : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hqh : 1 ≤ q * h)
    (hL : 0 ≤ L) (hp : L ≤ p) (hu : |u| ≤ (1 + L) ^ 2) :
    |Real.log (1 / h) / (2 * Real.pi) - u| ≤ (1 + Real.log q + p) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have h1 : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((one_le_div hh).2 hh1)
  have h2 : Real.log (1 / h) ≤ Real.log q :=
    Real.log_le_log (by positivity) ((div_le_iff₀ hh).2 hqh)
  have h3 : Real.log (1 / h) / (2 * Real.pi) ≤ Real.log (1 / h) :=
    div_le_self h1 (by linarith [Real.pi_gt_three])
  have h4 : 0 ≤ Real.log (1 / h) / (2 * Real.pi) := by positivity
  have h5 : |Real.log (1 / h) / (2 * Real.pi) - u| ≤ Real.log q + (1 + L) ^ 2 := by
    refine (abs_sub _ _).trans (add_le_add ?_ hu)
    rw [abs_of_nonneg h4]
    exact h3.trans h2
  have h6 : 0 ≤ Real.log q := h1.trans h2
  refine h5.trans ?_
  calc Real.log q + (1 + L) ^ 2 ≤ (1 + Real.log q + L) ^ 2 := by nlinarith
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- (62.2) [disp:point-bridge:2] on all contacts of one mesh in operator norm, with one number on
the diagonal. The disk has the radius `r₀` in units of the mesh `1/q`. -/
private theorem pointCompare_mesh {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ c C : ℝ, 0 < C ∧ ∀ (q m : ℕ) [NeZero q] [NeZero m] (h u r₀ k Γ : ℝ)
      (V : Site (100 * m * q) → ℝ), 0 < h → 1 ≤ q * h → q * h ≤ 2 → 0 < r₀ → 2 * r₀ ≤ 1 →
      3 ≤ r₀ * q → 1 + Real.log q ≤ k → |Real.log (1 / h) / (2 * Real.pi) - u| ≤ k ^ 2 →
      FormGood h (r₀ * (q * h)) k C₀ (Finset.univ.image (centreSite 100 q m)) V → 1 ≤ Γ →
      let B := sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V
      IsUnit B.det → h ^ 2 * ‖B⁻¹‖ ≤ Γ →
        ‖contactInv q m h u V -
            (Matrix.of fun i j => diskSrc χ (r₀ * q) (centreSite 100 q m i) ⬝ᵥ
              B⁻¹ *ᵥ diskSrc χ (r₀ * q) (centreSite 100 q m j)) -
            ((2 * Real.pi)⁻¹ * Real.log (r₀ * q) + c) • (1 : Matrix (Site m) (Site m) ℝ)‖ ≤
          (m : ℝ) ^ 2 * (C * (Γ * r₀ * k ^ 8 + 1 / (r₀ * q))) := by
  obtain ⟨Cp, hCp, Hp⟩ := point_split hχ hC₀
  obtain ⟨c, Cm, hCm, Hm⟩ := disk_middle hχ
  refine ⟨c, 2 * Cp + Cm, by positivity, ?_⟩
  intro q m _ _ h u r₀ k Γ V hh hqh hqh2 hr₀ hr₁ hrq hk hd hform hΓ B hB hBΓ
  have hq1 : 1 ≤ q := Nat.pos_of_neZero q
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hm1 : 1 ≤ m := Nat.pos_of_neZero m
  have hqN : q ≤ 100 * m * q := Nat.le_mul_of_pos_left q (by omega)
  have hNq : ((100 * m * q : ℕ) : ℝ) = 100 * m * q := by push_cast; ring
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hN100 : 100 * (q : ℝ) ≤ ((100 * m * q : ℕ) : ℝ) := by
    rw [hNq]
    nlinarith
  have hrh : r₀ * (q * h) / h = r₀ * q := by field_simp
  have hdisk : 2 * (r₀ * q) ≤ ((100 * m * q : ℕ) : ℝ) := by nlinarith
  set X := Finset.univ.image (centreSite 100 q m) with hX
  have hmem : ∀ i, centreSite 100 q m i ∈ X := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 * (r₀ * (q * h)) ≤ h * torusDist x y := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have h1 := pointCompare_centre_dist (q := q) (i := i) (j := j) fun h' => hxy (by rw [h'])
    have h2 : 100 * (q : ℝ) ≤ torusDist (centreSite 100 q m i) (centreSite 100 q m j) := by
      exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_left h2 hh.le
    nlinarith [mul_pos hq hh]
  have hent := Hp (100 * m * q) q h (r₀ * (q * h)) k _ Γ X V hq1 hqN hh hqh
    (by nlinarith) (by nlinarith) (by nlinarith [mul_pos hq hh]) hk hd hform hsep hΓ hB hBΓ
  rw [hrh] at hent
  set e : ℝ := (2 * Cp + Cm) * (Γ * r₀ * k ^ 8 + 1 / (r₀ * q)) with he
  have hk8 : 0 ≤ k ^ 8 := by positivity
  have hG : 0 ≤ Γ * r₀ * k ^ 8 := by positivity
  have hI : 0 ≤ 1 / (r₀ * q) := by positivity
  have he0 : 0 ≤ e := by positivity
  refine pointCompare_norm_le_hs (by positivity) ?_
  have hentry : ∀ i j : Site m, ‖(contactInv q m h u V -
      (Matrix.of fun i j => diskSrc χ (r₀ * q) (centreSite 100 q m i) ⬝ᵥ
        B⁻¹ *ᵥ diskSrc χ (r₀ * q) (centreSite 100 q m j)) -
      ((2 * Real.pi)⁻¹ * Real.log (r₀ * q) + c) • (1 : Matrix (Site m) (Site m) ℝ)) i j‖ ^ 2 ≤
        e ^ 2 := by
    intro i j
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := hent _ (hmem i) _ (hmem j)
    have h2 : Cp * Γ * (r₀ * (q * h)) * k ^ 8 ≤ 2 * Cp * (Γ * r₀ * k ^ 8) := by
      calc Cp * Γ * (r₀ * (q * h)) * k ^ 8 = q * h * (Cp * (Γ * r₀ * k ^ 8)) := by ring
        _ ≤ 2 * (Cp * (Γ * r₀ * k ^ 8)) := mul_le_mul_of_nonneg_right hqh2 (by positivity)
        _ = _ := by ring
    rw [Real.norm_eq_abs, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      contactInv, Matrix.submatrix_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl] at h1
      rw [Matrix.one_apply_eq, mul_one]
      have h3 := Hm (100 * m * q) (r₀ * q) hrq hdisk (centreSite 100 q m i)
      have h4 := (abs_add_le _ _).trans (add_le_add h1 h3)
      have h5 : Cm / (r₀ * q) = Cm * (1 / (r₀ * q)) := by ring
      rw [sub_add_sub_cancel] at h4
      refine h4.trans ?_
      rw [he, h5]
      nlinarith [mul_nonneg hCm.le hG, mul_nonneg hCp.le hI]
    · rw [ite_eq_right fun h' => hij (pointCompare_centre_inj h'), sub_zero] at h1
      rw [Matrix.one_apply_ne hij, mul_zero, sub_zero]
      refine h1.trans ?_
      rw [he]
      nlinarith [mul_nonneg hCm.le hG, mul_nonneg hCp.le hI, mul_nonneg hCm.le hI]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j).trans_eq ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
    pointCompare_card]
  ring

/-- The sum of the errors against a power of the side. -/
private theorem pointCompare_budget {R C C' K C₁ δ₀ B B' M k k' D y y' : ℝ} (hR : 100 ≤ R)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hC₁ : 0 < C₁) (hδ : 1 ≤ δ₀)
    (hB : B = C₁ + δ₀ + 14) (hB' : C₁ + 3 * B + δ₀ + 3 ≤ B') (hM0 : 0 ≤ M) (hM : M ≤ R)
    (hk0 : 0 ≤ k) (hk : k ≤ K * R) (hk0' : 0 ≤ k') (hk' : k' ≤ K * R) (hy : R ^ B' ≤ y)
    (hyy : y ≤ y') (hD : D ≤ y⁻¹) (hbig : 2 * (C * (K ^ 8 + 1)) + 3 * C' ≤ R) :
    M ^ 2 * (C * (R ^ C₁ * R ^ (-B) * k ^ 8 + 1 / (R ^ (-B) * y'))) +
      M ^ 2 * (C * (R ^ C₁ * R ^ (-B) * k' ^ 8 + 1 / (R ^ (-B) * y))) +
      C' / (R ^ (-B)) ^ 2 * (R ^ (-(2 * B + δ₀ + 3)) + R ^ C₁ * D + R ^ C₁ / (R ^ (-B) * y)) ≤
        R ^ (-δ₀) := by
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hpos : ∀ x : ℝ, 0 < R ^ x := fun x => Real.rpow_pos_of_pos hR0 x
  have hmono : ∀ {x y : ℝ}, x ≤ y → R ^ x ≤ R ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hR1 h
  have hy0 : 0 < y := (hpos _).trans_le hy
  have hyi : y⁻¹ ≤ R ^ (-B') := by
    rw [Real.rpow_neg hR0.le]
    exact inv_anti₀ (hpos _) hy
  have hMP : M ^ 2 ≤ R ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ hM0 hM 2
  have hinv : ∀ {z : ℝ}, y ≤ z → 1 / (R ^ (-B) * z) ≤ R ^ (B - B') := by
    intro z hz
    have hz0 : 0 < z := hy0.trans_le hz
    have e : 1 / (R ^ (-B) * z) = R ^ B * z⁻¹ := by
      rw [Real.rpow_neg hR0.le]
      field_simp
    rw [e, sub_eq_add_neg, Real.rpow_add hR0]
    exact mul_le_mul_of_nonneg_left ((inv_anti₀ hy0 hz).trans hyi) (hpos _).le
  set E := R ^ (-δ₀ - 1) with hE
  -- the two errors of the contacts on one mesh
  have hone : ∀ {k z : ℝ}, 0 ≤ k → k ≤ K * R → y ≤ z →
      M ^ 2 * (C * (R ^ C₁ * R ^ (-B) * k ^ 8 + 1 / (R ^ (-B) * z))) ≤ C * (K ^ 8 + 1) * E := by
    intro k z hk0 hk hz
    have h1 : k ^ 8 ≤ K ^ 8 * R ^ (8 : ℝ) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ hk0 hk 8
    have h2 : R ^ (2 : ℝ) * (R ^ C₁ * R ^ (-B) * R ^ (8 : ℝ)) ≤ E := by
      rw [← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
      exact hmono (by linarith)
    have h3 : R ^ (2 : ℝ) * R ^ (B - B') ≤ E := by
      rw [← Real.rpow_add hR0]
      exact hmono (by linarith)
    have h4 : R ^ C₁ * R ^ (-B) * k ^ 8 + 1 / (R ^ (-B) * z) ≤
        K ^ 8 * (R ^ C₁ * R ^ (-B) * R ^ (8 : ℝ)) + R ^ (B - B') := by
      refine add_le_add ?_ (hinv hz)
      refine (mul_le_mul_of_nonneg_left h1 (mul_pos (hpos _) (hpos _)).le).trans_eq ?_
      ring
    have hz0 : 0 < z := hy0.trans_le hz
    calc M ^ 2 * (C * (R ^ C₁ * R ^ (-B) * k ^ 8 + 1 / (R ^ (-B) * z)))
        ≤ R ^ (2 : ℝ) * (C * (K ^ 8 * (R ^ C₁ * R ^ (-B) * R ^ (8 : ℝ)) + R ^ (B - B'))) := by
          have a1 := hpos C₁
          have a2 := hpos (-B)
          exact mul_le_mul hMP (mul_le_mul_of_nonneg_left h4 hC) (by positivity) (hpos _).le
      _ = C * (K ^ 8 * (R ^ (2 : ℝ) * (R ^ C₁ * R ^ (-B) * R ^ (8 : ℝ))) +
            R ^ (2 : ℝ) * R ^ (B - B')) := by ring
      _ ≤ C * (K ^ 8 * E + E) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) h3)
            hC
      _ = _ := by ring
  have hreg : C' / (R ^ (-B)) ^ 2 * (R ^ (-(2 * B + δ₀ + 3)) + R ^ C₁ * D +
      R ^ C₁ / (R ^ (-B) * y)) ≤ 3 * C' * E := by
    have e : C' / (R ^ (-B)) ^ 2 = C' * R ^ (2 * B) := by
      have : (R ^ (-B)) ^ 2 = R ^ (-(2 * B)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
        refine congrArg _ ?_
        push_cast
        ring
      rw [this, Real.rpow_neg hR0.le, div_inv_eq_mul]
    have h1 : R ^ (2 * B) * R ^ (-(2 * B + δ₀ + 3)) ≤ E := by
      rw [← Real.rpow_add hR0]
      exact hmono (by linarith)
    have h2 : R ^ (2 * B) * (R ^ C₁ * D) ≤ E := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD.trans hyi) (hpos _).le)
        (hpos _).le).trans ?_
      rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
      exact hmono (by linarith)
    have h3 : R ^ (2 * B) * (R ^ C₁ / (R ^ (-B) * y)) ≤ E := by
      rw [div_eq_mul_one_div]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hinv le_rfl) (hpos _).le)
        (hpos _).le).trans ?_
      rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
      exact hmono (by linarith)
    rw [e]
    calc _ = C' * (R ^ (2 * B) * R ^ (-(2 * B + δ₀ + 3)) + R ^ (2 * B) * (R ^ C₁ * D) +
          R ^ (2 * B) * (R ^ C₁ / (R ^ (-B) * y))) := by ring
      _ ≤ C' * (E + E + E) := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hC'
      _ = _ := by ring
  have hlast : R * E = R ^ (-δ₀) := by
    rw [hE]
    nth_rewrite 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0]
    exact congrArg _ (by ring)
  rw [← hlast]
  refine (add_le_add (add_le_add (hone hk0 hk hyy) (hone hk0' hk' le_rfl)) hreg).trans ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hbig (hpos (-δ₀ - 1)).le)
  ring

end Contacts

/-! ### The comparison under a law of independent tiles -/

private theorem pointCompare_avg_meas (P Q r : ℕ) : Measurable (cellAvg P Q r) := by
  refine Measurable.of_eval fun x => ?_
  refine (Finset.measurable_sum _ fun y _ => ?_).const_mul _
  split_ifs <;> fun_prop

private theorem pointCompare_avg_prob {P Q r : ℕ} {μ : Measure (TileField P)}
    (hμ : IsProbabilityMeasure μ) : IsProbabilityMeasure (μ.map (cellAvg P Q r)) :=
  (Measure.isProbabilityMeasure_map_iff (pointCompare_avg_meas P Q r).aemeasurable).2 hμ

/-- An event on the averages of independent tiles under the law of the averages. -/
private theorem pointCompare_transport {P Q r m : ℕ} [NeZero m] {μ : Measure (TileField P)}
    (hμ : IsProbabilityMeasure μ) (s : Set (Site m → TileField Q)) :
    (Measure.pi fun _ : Site m => μ) {g | (fun c => cellAvg P Q r (g c)) ∈ s} ≤
      (Measure.pi fun _ : Site m => μ.map (cellAvg P Q r)) s := by
  have h1 := pointCompare_avg_meas P Q r
  have h2 : IsProbabilityMeasure (μ.map (cellAvg P Q r)) := pointCompare_avg_prob hμ
  have h3 : Measurable fun (g : Site m → TileField P) c => cellAvg P Q r (g c) :=
    Measurable.of_eval fun c => h1.comp (measurable_pi_apply c)
  rw [← Measure.pi_map_pi fun _ => h1.aemeasurable]
  exact Measure.le_map_apply h3.aemeasurable s

/-- A smooth radial cutoff exists, §62.1 [ss:point-bridge:1]. -/
private theorem pointCompare_cutoff : ∃ χ : ℝ → ℝ, IsDiskCutoff χ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, fun t ht => b.one_of_mem_closedBall ?_,
    fun t ht => b.zero_of_le_dist ?_, fun t => ⟨b.nonneg, b.le_one⟩⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact ht
  · rw [Real.dist_eq, sub_zero]
    exact ht

/-- The spacing `a` with `q = ⌈1/a⌉` against a coarser mesh `1/q'`. -/
private theorem pointCompare_geometry {q q' : ℕ} [NeZero q'] {a : ℝ} (ha : 0 < a)
    (hqa : q = ⌈1 / a⌉₊) (hq'a : (q' : ℝ) * a ≤ 1) :
    a ≤ 1 ∧ 1 ≤ q * a ∧ q * a ≤ 1 + a ∧ a ≤ (q' : ℝ)⁻¹ ∧ (q' : ℝ) ≤ q ∧
      Real.log q ≤ 1 + Real.log (1 / a) := by
  have hq'1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.pos_of_neZero q'
  have hq'0 : (0 : ℝ) < q' := by linarith
  have ha1 : a ≤ 1 := by nlinarith
  have h1a : 1 ≤ 1 / a := (one_le_div ha).2 ha1
  have hqle : 1 / a ≤ q := by rw [hqa]; exact Nat.le_ceil _
  have hqlt : (q : ℝ) < 1 / a + 1 := by rw [hqa]; exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨ha1, (div_le_iff₀ ha).1 hqle, ?_, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hqlt.le ha.le
    have h2 : (1 / a + 1) * a = 1 + a := by field_simp
    linarith
  · rw [← one_div, le_div_iff₀ hq'0]
    linarith
  · refine le_trans ?_ hqle
    rwa [le_div_iff₀ ha]
  · have h1 : Real.log q ≤ Real.log (2 * (1 / a)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul two_ne_zero (by positivity)] at h1
    linarith [Real.log_two_lt_d9]

/-- The scaled sides of the two meshes. -/
private theorem pointCompare_sides {q q' m : ℕ} [NeZero q'] {a R : ℝ}
    (hR : R = ((100 * m : ℕ) : ℝ)) : ((100 * m * q : ℕ) : ℝ) * a = R * (q * a) ∧
      ((100 * m * q' : ℕ) : ℝ) * (q' : ℝ)⁻¹ = R := by
  have hq' : (q' : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q'
  constructor
  · rw [hR]
    push_cast
    ring
  · rw [Nat.cast_mul (100 * m) q', mul_assoc, mul_inv_cancel₀ hq', mul_one, hR]

/-- The two meshes satisfy (8.1) [disp:proxy:1]. -/
private theorem pointCompare_pair {q q' m : ℕ} [NeZero q'] {a R : ℝ}
    (hR : R = ((100 * m : ℕ) : ℝ)) (hR100 : 100 ≤ R) (ha : 0 < a) (ha1 : a ≤ 1)
    (hqa1 : 1 ≤ q * a) (hqa2 : q * a ≤ 1 + a) (ha' : a ≤ (q' : ℝ)⁻¹) :
    IsMeshPair 100 R a (q' : ℝ)⁻¹ (100 * m * q) (100 * m * q') := by
  have hq'1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.pos_of_neZero q'
  have hh'0 : 0 < (q' : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hR0 : 0 < R := by linarith
  obtain ⟨e1, e2⟩ := pointCompare_sides (q := q) (q' := q') (m := m) (a := a) hR
  have h0 : R ≤ R * (q * a) := le_mul_of_one_le_right hR0.le hqa1
  have h1 : R * (q * a) ≤ R * 2 := mul_le_mul_of_nonneg_left (by linarith) hR0.le
  refine ⟨⟨by linarith, ha, ha1, ?_, ?_⟩,
    ⟨by linarith, hh'0, inv_le_one_of_one_le₀ hq'1, ?_, ?_⟩, ha', ?_⟩
  · rw [e1]; linarith
  · rw [e1]; linarith
  · rw [e2]; linarith
  · rw [e2]; linarith
  · rw [e1, e2, abs_of_nonneg (by linarith)]
    have h2 : R * (q * a) ≤ R * (1 + a) := mul_le_mul_of_nonneg_left hqa2 hR0.le
    have h3 : R * a ≤ R * (q' : ℝ)⁻¹ := mul_le_mul_of_nonneg_left ha' hR0.le
    have h4 : 0 < R * (q' : ℝ)⁻¹ := mul_pos hR0 hh'0
    linarith

/-- (62.1) [disp:point-bridge:1] for one sample, with the errors of (62.2) [disp:point-bridge:2] on
the two meshes and the one of the regular parts. -/
private theorem pointCompare_sample {χ : ℝ → ℝ} (hχ : IsDiskCutoff χ) {CF : ℝ} (hCF : 0 < CF) :
    ∃ C Cr : ℝ, 0 < C ∧ 0 < Cr ∧ ∀ (q q' m : ℕ) [NeZero q] [NeZero q'] [NeZero m]
      (a u r₀ k k' Γ ε R : ℝ) (g : Site m → TileField (100 * (q * q'))),
      R = ((100 * m : ℕ) : ℝ) → 100 ≤ R → 0 < a → a ≤ 1 → 1 ≤ q * a → q * a ≤ 1 + a →
      a ≤ (q' : ℝ)⁻¹ → (q' : ℝ) ≤ q → 0 < r₀ → 2 * r₀ ≤ 1 → 3 ≤ r₀ * q' → 1 + Real.log q ≤ k →
      1 + Real.log q' ≤ k' → |Real.log (1 / a) / (2 * Real.pi) - u| ≤ k ^ 2 →
      |Real.log (1 / (q' : ℝ)⁻¹) / (2 * Real.pi) - u| ≤ k' ^ 2 → 1 ≤ Γ →
      let V := gluePot 100 q m 1 fun c => cellAvg (100 * (q * q')) (100 * q) q' (g c)
      let V' := gluePot 100 q' m 1 fun c => cellAvg (100 * (q * q')) (100 * q') q (g c)
      let B := sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u) V
      let B' := sitePencil (q' : ℝ)⁻¹ (Real.log (1 / (q' : ℝ)⁻¹) / (2 * Real.pi) - u) V'
      MeshClose (meshCell (100 * m * (q * q')))
        (cellDiv (100 * m * (q * q')) (100 * m * q) q')
        (cellDiv (100 * m * (q * q')) (100 * m * q') q) a (q' : ℝ)⁻¹ u ε ε
        (gluePot 100 (q * q') m 1 g) →
      FormGood a (r₀ * (q * a)) k CF (Finset.univ.image (centreSite 100 q m)) V →
      FormGood (q' : ℝ)⁻¹ (r₀ * (q' * (q' : ℝ)⁻¹)) k' CF
        (Finset.univ.image (centreSite 100 q' m)) V' →
      IsUnit B.det → a ^ 2 * ‖B⁻¹‖ ≤ Γ → IsUnit B'.det → (q' : ℝ)⁻¹ ^ 2 * ‖B'⁻¹‖ ≤ Γ →
        ‖contactInv q m a u V - contactInv q' m (q' : ℝ)⁻¹ u V' -
            ((2 * Real.pi)⁻¹ * Real.log (q / q')) • 1‖ ≤
          (m : ℝ) ^ 2 * (C * (Γ * r₀ * k ^ 8 + 1 / (r₀ * q))) +
            (m : ℝ) ^ 2 * (C * (Γ * r₀ * k' ^ 8 + 1 / (r₀ * q'))) +
            Cr / r₀ ^ 2 * (ε + Γ * (q * a - 1) + Γ / (r₀ * q')) := by
  obtain ⟨c₀, C, hC, HM⟩ := pointCompare_mesh hχ hCF
  obtain ⟨Cr, hCr, HR⟩ := regular_compare hχ
  refine ⟨C, Cr, hC, hCr, ?_⟩
  intro q q' m _ _ _ a u r₀ k k' Γ ε R g hRdef hR ha ha1 hqa1 hqa2 ha' hqq hr0 hr1 hrq' hk hk' hd
    hd' hΓ1 V V' B B' g₁ g₄ g₅ u₂ n₂ u₃ n₃
  have hR0 : 0 < R := by linarith
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_neZero q'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hh'0 : 0 < (q' : ℝ)⁻¹ := inv_pos.2 hq'0
  have hqh' : (q' : ℝ) * (q' : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hq'0.ne'
  have hrq : r₀ * q' ≤ r₀ * q := mul_le_mul_of_nonneg_left hqq hr0.le
  have hqh'2 : (q' : ℝ) * (q' : ℝ)⁻¹ ≤ 2 := by rw [hqh']; norm_num
  have a₁ := HM q m a u r₀ k Γ V ha hqa1 (by linarith) hr0 hr1 (hrq'.trans hrq) hk hd g₄ hΓ1 u₂ n₂
  have a₂ := HM q' m (q' : ℝ)⁻¹ u r₀ k' Γ V' hh'0 hqh'.ge hqh'2 hr0 hr1 hrq' hk' hd' g₅ hΓ1 u₃ n₃
  -- the regular parts
  obtain ⟨hS, hrc, hrc', -⟩ := refine_pieces (q := q) (q' := q') (m := m)
  obtain ⟨f₁, f₂⟩ := refine_field (q := q) (q' := q') (m := m) g
  obtain ⟨e1, e2⟩ := pointCompare_sides (q := q) (q' := q') (m := m) (a := a) hRdef
  have e3 : r₀ / R * ((100 * m * q : ℕ) : ℝ) = r₀ * q := by
    rw [Nat.cast_mul (100 * m) q, ← hRdef]
    field_simp
  have e4 : r₀ / R * ((100 * m * q' : ℕ) : ℝ) = r₀ * q' := by
    rw [Nat.cast_mul (100 * m) q', ← hRdef]
    field_simp
  have h0 : R ≤ R * (q * a) := le_mul_of_one_le_right hR0.le hqa1
  have h1 : R * (q * a) ≤ 2 * R := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) hR0.le
  have hsep : ∀ i j : Site m, i ≠ j → 2 * (r₀ / R * ((100 * m * q : ℕ) : ℝ)) ≤
      torusDist (centreSite 100 q m i) (centreSite 100 q m j) := by
    intro i j hij
    have h1 : ((100 * q : ℕ) : ℝ) ≤
        torusDist (centreSite 100 q m i) (centreSite 100 q m j) := by
      exact_mod_cast pointCompare_centre_dist hij
    rw [e3]
    refine le_trans ?_ h1
    push_cast
    nlinarith
  have a₃ := HR (100 * m * q) (100 * m * q') a (q' : ℝ)⁻¹ u (r₀ / R) Γ ε ε
    (Nat.mul_le_mul_left _ (by exact_mod_cast hqq)) ha hh'0 (by rwa [e1, e2])
    (by rwa [e1, e2]) (by positivity)
    ((div_le_self hr0.le (by linarith)).trans (by linarith)) (by rwa [e4])
    (meshCell (100 * m * (q * q'))) (cellDiv (100 * m * (q * q')) (100 * m * q) q')
    (cellDiv (100 * m * (q * q')) (100 * m * q') q) (gluePot 100 (q * q') m 1 g)
    (centreSite 100 q m) (centreSite 100 q' m) hS hrc hrc' g₁
    (fun i => ⟨(pointCompare_centre_coord i.1).trans (pointCompare_centre_coord i.1).symm,
      (pointCompare_centre_coord i.2).trans (pointCompare_centre_coord i.2).symm⟩) hsep
    (by rw [f₁]; exact n₂) (by rw [f₂]; exact n₃)
  rw [f₁, f₂] at a₃
  simp only [e1, e2, e3, e4] at a₃
  have e5 : (R * (q * a) - R) / R = q * a - 1 := by field_simp
  rw [div_mul_cancel₀ _ hR0.ne', e5] at a₃
  set G₁ : Matrix (Site m) (Site m) ℝ := Matrix.of fun i j =>
    diskSrc χ (r₀ * q) (centreSite 100 q m i) ⬝ᵥ B⁻¹ *ᵥ
      diskSrc χ (r₀ * q) (centreSite 100 q m j) with hG₁
  set G₂ : Matrix (Site m) (Site m) ℝ := Matrix.of fun i j =>
    diskSrc χ (r₀ * q') (centreSite 100 q' m i) ⬝ᵥ B'⁻¹ *ᵥ
      diskSrc χ (r₀ * q') (centreSite 100 q' m j) with hG₂
  have a₃' : ‖G₁ - G₂‖ ≤ Cr / r₀ ^ 2 * (ε + Γ * (q * a - 1) + Γ / (r₀ * q')) := a₃
  have hlogs : (2 * Real.pi)⁻¹ * Real.log (q / q') =
      ((2 * Real.pi)⁻¹ * Real.log (r₀ * q) + c₀) -
        ((2 * Real.pi)⁻¹ * Real.log (r₀ * q') + c₀) := by
    rw [Real.log_div hq0.ne' hq'0.ne', Real.log_mul hr0.ne' hq0.ne',
      Real.log_mul hr0.ne' hq'0.ne']
    ring
  rw [hlogs, sub_smul]
  generalize contactInv q m a u V = F₁ at a₁ ⊢
  generalize contactInv q' m (q' : ℝ)⁻¹ u V' = F₂ at a₂ ⊢
  generalize ((2 * Real.pi)⁻¹ * Real.log (r₀ * q) + c₀) • (1 : Matrix (Site m) (Site m) ℝ) = I₁
    at a₁ ⊢
  generalize ((2 * Real.pi)⁻¹ * Real.log (r₀ * q') + c₀) • (1 : Matrix (Site m) (Site m) ℝ) = I₂
    at a₂ ⊢
  have hdec : F₁ - F₂ - (I₁ - I₂) = (F₁ - G₁ - I₁) - (F₂ - G₂ - I₂) + (G₁ - G₂) := by abel
  rw [hdec]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add a₁ a₂)) a₃')

/-- The probability that the form bounds of §62.1 [ss:point-bridge:1] fail, at
`p = (δ₀ + 5) log R`. -/
private theorem pointCompare_forms {CF δ₀ R : ℝ} {n m : ℕ} [NeZero m] (hCF : 0 < CF)
    (hRdef : R = ((100 * m : ℕ) : ℝ)) (hR : 100 ≤ R) (f : Site m → Site n) :
    ENNReal.ofReal (CF * (((100 * m : ℕ) : ℝ) ^ 2 + (Finset.univ.image f).card) *
      Real.exp (-((δ₀ + 5) * Real.log R))) ≤ ENNReal.ofReal (2 * CF * R ^ (-(δ₀ + 3))) := by
  have hR0 : 0 < R := by linarith
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ((Finset.univ.image f).card : ℝ) ≤ R ^ 2 := by
    have h2 : ((Finset.univ.image f).card : ℝ) ≤ (m : ℝ) ^ 2 := by
      rw [← pointCompare_card (m := m)]
      exact_mod_cast Finset.card_image_le.trans_eq Finset.card_univ
    refine h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2)
    rw [hRdef]
    push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2 : Real.exp (-((δ₀ + 5) * Real.log R)) = R ^ (-(δ₀ + 5)) := by
    rw [Real.rpow_def_of_pos hR0]
    exact congrArg _ (by ring)
  have h3 : R ^ 2 * R ^ (-(δ₀ + 5)) = R ^ (-(δ₀ + 3)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR0]
    refine congrArg _ ?_
    push_cast
    ring
  rw [h2, ← h3, ← hRdef]
  have h4 := Real.rpow_pos_of_pos hR0 (-(δ₀ + 5))
  calc CF * (R ^ 2 + (Finset.univ.image f).card) * R ^ (-(δ₀ + 5))
      ≤ CF * (R ^ 2 + R ^ 2) * R ^ (-(δ₀ + 5)) := by gcongr
    _ = _ := by ring

/-- The sum of the probabilities of the five events. -/
private theorem pointCompare_union {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    {E₁ E₂ E₃ E₄ E₅ : Set Ω} {R δ₀ CF : ℝ} (hR : 100 ≤ R) (hCF : 0 < CF)
    (hbig : 3 + 4 * CF ≤ R)
    (p₁ : π E₁ ≤ ENNReal.ofReal (R ^ (-(δ₀ + 2)))) (p₂ : π E₂ ≤ ENNReal.ofReal (R ^ (-(δ₀ + 2))))
    (p₃ : π E₃ ≤ ENNReal.ofReal (R ^ (-(δ₀ + 2))))
    (p₄ : π E₄ ≤ ENNReal.ofReal (2 * CF * R ^ (-(δ₀ + 3))))
    (p₅ : π E₅ ≤ ENNReal.ofReal (2 * CF * R ^ (-(δ₀ + 3)))) :
    π (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) ≤ ENNReal.ofReal (R ^ (-δ₀)) := by
  have hR0 : 0 < R := by linarith
  have hsum : π (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) ≤ π E₁ + π E₂ + π E₃ + π E₄ + π E₅ :=
    (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)
  refine hsum.trans ((add_le_add (add_le_add (add_le_add (add_le_add p₁ p₂) p₃) p₄) p₅).trans ?_)
  have h2 := Real.rpow_pos_of_pos hR0 (-(δ₀ + 2))
  have h3 := Real.rpow_pos_of_pos hR0 (-(δ₀ + 3))
  rw [← ENNReal.ofReal_add h2.le h2.le, ← ENNReal.ofReal_add (by positivity) h2.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : R ^ (-(δ₀ + 3)) ≤ R ^ (-(δ₀ + 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h5 : R * R ^ (-(δ₀ + 2)) ≤ R ^ (-δ₀) := by
    nth_rewrite 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hbig h2.le).trans h5)
  have h6 := mul_le_mul_of_nonneg_left h4 hCF.le
  linarith

/-- (62.1) [disp:point-bridge:1] with the side `R = 100 m`, for every mesh `a` with
`log(1/a) ≤ A κ`, `q = ⌈1/a⌉`, and every coarser mesh `1/q'` below the power `R^{-B'}`. The two
fields are the cell averages of one field of independent tiles of density at most `3/2`. The unit of
the fine mesh differs from the coarse one by the dilation `a q`. -/
theorem contactInv_compare (A D₀ : ℝ) (hA : 1 ≤ A) : ∃ B' κ₀ : ℝ, ∀ κ a u : ℝ, κ₀ ≤ κ →
    ∀ (q q' m : ℕ) [NeZero q] [NeZero q'] [NeZero m] (μ : Measure (TileField (100 * (q * q')))),
      0 < a → q = ⌈1 / a⌉₊ → Real.log (1 / a) ≤ A * κ → (q' : ℝ) * a ≤ 1 → κ ≤ (100 * m : ℕ) →
      B' * Real.log ((100 * m : ℕ) : ℝ) ≤ Real.log q' →
      |u| ≤ (1 + Real.log ((100 * m : ℕ) : ℝ)) ^ 2 → IsProbabilityMeasure μ →
      μ ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * (q * q')) →
      (Measure.pi fun _ : Site m => μ) {g |
        let V := gluePot 100 q m 1 fun c => cellAvg (100 * (q * q')) (100 * q) q' (g c)
        let V' := gluePot 100 q' m 1 fun c => cellAvg (100 * (q * q')) (100 * q') q (g c)
        ¬ (IsUnit (sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u) V).det ∧
          IsUnit (sitePencil (q' : ℝ)⁻¹ (Real.log (1 / (q' : ℝ)⁻¹) / (2 * Real.pi) - u) V').det ∧
          ‖(contactInv q m a u V - contactInv q' m (q' : ℝ)⁻¹ u V' -
              ((2 * Real.pi)⁻¹ * Real.log (q / q')) • 1).map fun r => (r : ℂ)‖ ≤
            ((100 * m : ℕ) : ℝ) ^ (-D₀))} ≤
        ENNReal.ofReal (((100 * m : ℕ) : ℝ) ^ (-D₀)) := by
  obtain ⟨χ, hχ⟩ := pointCompare_cutoff
  obtain ⟨CF, hCF, HF⟩ := form_event
  obtain ⟨C, Cr, hC, hCr, HS⟩ := pointCompare_sample hχ hCF
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ℝ, δ₀ = max D₀ 1 := ⟨_, rfl⟩
  have hδ1 : 1 ≤ δ₀ := hδ₀ ▸ le_max_right _ _
  have hδD : D₀ ≤ δ₀ := hδ₀ ▸ le_max_left _ _
  obtain ⟨C₁, hC₁, HI⟩ := pencil_inverse_prob (δ₀ + 2)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C₁ + δ₀ + 14 := ⟨_, rfl⟩
  obtain ⟨aJ, haJ, HC⟩ := mesh_compare_power (A := 100) (b := δ₀ + 2) (J := 2 * B + δ₀ + 3)
    (by norm_num) (by linarith) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A + δ₀ + 7 := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = max aJ (C₁ + 3 * B + δ₀ + 3) := ⟨_, rfl⟩
  have hB'a : aJ ≤ B' := hB' ▸ le_max_left _ _
  have hB'b : C₁ + 3 * B + δ₀ + 3 ≤ B' := hB' ▸ le_max_right _ _
  refine ⟨B', max (2 * (C * (K ^ 8 + 1)) + 3 * Cr) (3 + 4 * CF), ?_⟩
  intro κ a u hκ q q' m _ _ _ μ ha hqa hlog hq'a hκR hBlog hu hμ hμle
  have hR := pointCompare_side (m := m)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ((100 * m : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hRdef] at hR hκR hBlog hu ⊢
  have hbig : 2 * (C * (K ^ 8 + 1)) + 3 * Cr ≤ R := (le_max_left _ _).trans (hκ.trans hκR)
  have hbig2 : 3 + 4 * CF ≤ R := (le_max_right _ _).trans (hκ.trans hκR)
  clear hκ
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hpos : ∀ x : ℝ, 0 < R ^ x := fun x => Real.rpow_pos_of_pos hR0 x
  have hmono : ∀ {x y : ℝ}, x ≤ y → R ^ x ≤ R ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hR1 h
  -- the two meshes
  have hq'1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.pos_of_neZero q'
  have hq'0 : (0 : ℝ) < q' := by linarith
  obtain ⟨ha1, hqa1, hqa2, ha', hqq, hlqa⟩ := pointCompare_geometry ha hqa hq'a
  have hqa3 : q * a ≤ 2 := by linarith
  have hh'0 : 0 < (q' : ℝ)⁻¹ := inv_pos.2 hq'0
  have hh'1 : (q' : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq'1
  have hqh' : (q' : ℝ) * (q' : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hq'0.ne'
  have hqh'2 : (q' : ℝ) * (q' : ℝ)⁻¹ ≤ 2 := by rw [hqh']; norm_num
  -- the powers of the side
  have hL0 : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hLR := pointCompare_log hR
  have hL1 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR0]
    linarith [Real.exp_one_lt_d9]
  have hq'P : R ^ B' ≤ q' := by
    rw [Real.rpow_def_of_pos hR0, ← Real.le_log_iff_exp_le hq'0, mul_comm]
    exact hBlog
  have hr0 : 0 < R ^ (-B) := hpos _
  have hrR : R ^ (-B) * R ≤ 1 := by
    have h1 : R ^ (-B) * R = R ^ (-B + 1) := by rw [Real.rpow_add hR0, Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  have hr1 : 2 * R ^ (-B) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hR hr0.le
    linarith
  have hrq' : 3 ≤ R ^ (-B) * q' := by
    have h1 : R ^ (1 : ℝ) ≤ R ^ (-B) * R ^ B' := by
      rw [← Real.rpow_add hR0]
      exact hmono (by linarith)
    rw [Real.rpow_one] at h1
    have h2 := mul_le_mul_of_nonneg_left hq'P hr0.le
    linarith
  have hrq : 3 ≤ R ^ (-B) * q := hrq'.trans (mul_le_mul_of_nonneg_left hqq hr0.le)
  have hΓ1 : 1 ≤ R ^ C₁ := Real.one_le_rpow hR1 hC₁.le
  -- the size of the forms
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (δ₀ + 5) * Real.log R := ⟨_, rfl⟩
  have hpL : Real.log R ≤ p := by
    rw [hp]
    exact le_mul_of_one_le_left hL0 (by linarith)
  have hp1 : 1 ≤ p := hL1.trans hpL
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hlq' : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have hlqq : Real.log q' ≤ Real.log q := Real.log_le_log hq'0 hqq
  have hkR : 1 + Real.log q + p ≤ K * R := by
    have h1 : p ≤ (δ₀ + 5) * R := by
      rw [hp]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : A * κ ≤ A * R := mul_le_mul_of_nonneg_left hκR (by linarith)
    have h3 : K * R = A * R + (δ₀ + 5) * R + 2 * R := by rw [hK]; ring
    linarith
  have hkR' : 1 + Real.log q' + p ≤ K * R := by linarith
  -- the laws
  obtain ⟨hS, hrc, hrc', hT⟩ := refine_pieces (q := q) (q' := q') (m := m)
  rw [← hRdef] at hT
  obtain ⟨hν, hμ1, hμ2⟩ := refine_law (m := m) hμ hμle
  have hprob1 := pointCompare_avg_prob (Q := 100 * q) (r := q') hμ
  have hprob2 := pointCompare_avg_prob (Q := 100 * q') (r := q) hμ
  -- the five events
  have p₁ := (Measure.le_map_apply (μ := Measure.pi fun _ : Site m => μ)
    (pointCompare_glue_meas (q := q * q') (m := m)).aemeasurable
    {g | ¬ MeshClose (meshCell (100 * m * (q * q')))
      (cellDiv (100 * m * (q * q')) (100 * m * q) q')
      (cellDiv (100 * m * (q * q')) (100 * m * q') q) a (q' : ℝ)⁻¹ u
      (R ^ (-(2 * B + δ₀ + 3))) (R ^ (-(2 * B + δ₀ + 3))) g}).trans
    (HC R a (q' : ℝ)⁻¹ u (100 * m * q) (100 * m * q')
      (pointCompare_pair hRdef hR ha ha1 hqa1 hqa2 ha')
      (by
        rw [Real.rpow_neg hR0.le]
        exact inv_anti₀ (hpos _) ((hmono hB'a).trans hq'P))
      (hu.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))
      (meshCell (100 * m * (q * q'))) (cellDiv (100 * m * (q * q')) (100 * m * q) q')
      (cellDiv (100 * m * (q * q')) (100 * m * q') q) (tileOf 100 (q * q') m) _ hS hrc hrc' hT hν)
  have p₂ := (pointCompare_transport (Q := 100 * q) (r := q') hμ _).trans
    (HI q m a u _ hprob1 hμ1 ha ha1 hqa1 hqa3 (by rwa [← hRdef]))
  have p₃ := (pointCompare_transport (Q := 100 * q') (r := q) hμ _).trans
    (HI q' m (q' : ℝ)⁻¹ u _ hprob2 hμ2 hh'0 hh'1 hqh'.ge hqh'2 (by rwa [← hRdef]))
  have p₄ := (pointCompare_transport (Q := 100 * q) (r := q') hμ _).trans
    ((HF q m a (R ^ (-B) * (q * a)) p (Finset.univ.image (centreSite 100 q m)) _ hprob1 hμ1 ha
      hqa1 hqa3 (by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left ha.le (by linarith))
      ((mul_le_mul_of_nonneg_left hqa3 hr0.le).trans (by linarith)) hp1).trans
        (hp ▸ pointCompare_forms hCF hRdef hR (centreSite 100 q m)))
  have p₅ := (pointCompare_transport (Q := 100 * q') (r := q) hμ _).trans
    ((HF q' m (q' : ℝ)⁻¹ (R ^ (-B) * (q' * (q' : ℝ)⁻¹)) p
      (Finset.univ.image (centreSite 100 q' m)) _ hprob2 hμ2 hh'0 hqh'.ge hqh'2 (by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left hh'0.le (by linarith)) (by rw [hqh']; linarith) hp1).trans
          (hp ▸ pointCompare_forms hCF hRdef hR (centreSite 100 q' m)))
  rw [← hRdef] at p₂ p₃
  have hDD : R ^ (-δ₀) ≤ R ^ (-D₀) := hmono (neg_le_neg hδD)
  refine (measure_mono ?_).trans ((pointCompare_union hR hCF hbig2 p₁ p₂ p₃ p₄ p₅).trans
    (ENNReal.ofReal_le_ofReal hDD))
  -- off the five events
  intro g hg
  by_contra hgood
  rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union] at hgood
  simp only [not_or] at hgood
  obtain ⟨⟨⟨⟨g₁, g₂⟩, g₃⟩, g₄⟩, g₅⟩ := hgood
  obtain ⟨u₂, n₂⟩ := not_not.1 g₂
  obtain ⟨u₃, n₃⟩ := not_not.1 g₃
  refine hg ⟨u₂, u₃, ?_⟩
  have hd := pointCompare_shift (q := q) ha ha1 hqa1 hL0 hpL hu
  have hd' := pointCompare_shift (q := q') hh'0 hh'1 hqh'.ge hL0 hpL hu
  have key := HS q q' m a u (R ^ (-B)) (1 + Real.log q + p) (1 + Real.log q' + p) (R ^ C₁)
    (R ^ (-(2 * B + δ₀ + 3))) R g hRdef hR ha ha1 hqa1 hqa2 ha' hqq hr0 hr1 hrq' (by linarith)
    (by linarith) hd hd' hΓ1 (not_not.1 g₁) (not_not.1 g₄) (not_not.1 g₅) u₂ n₂ u₃ n₃
  rw [pointCompare_norm_map]
  refine key.trans ((pointCompare_budget (K := K) hR hC.le hCr.le hC₁ hδ1 hB hB'b
    (Nat.cast_nonneg m) ?_ (by positivity) hkR (by positivity) hkR' hq'P hqq
    (by linarith) hbig).trans hDD)
  rw [hRdef]
  push_cast
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

end AndersonEdge
