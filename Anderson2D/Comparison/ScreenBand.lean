module

public import Anderson2D.Comparison.Pass
public import Anderson2D.Comparison.CutBond

/-!
# Screening inside the annulus, §46.1.2

The far-side absorption of an input across the tile levels, the one-step screening inequality
(46.4) at the start of the passes, and the band traversal: the absorption at the cuts
`l = 2.75h` from the inputs, `l = 3.25h` from `j`, and `l = 2.9h` throughout the outer clock.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

section Absorb

variable {N : ℕ} [NeZero N]

/-- The far-side absorption `F(t)` of §46.1.2 for the input `U_k`, with signed
level `ν`, regularization `δ` and probes `γ`: `δ |v_y|² + |U_yᵀ v|²` summed over `ν(y) ≥ t`. -/
def farAbsorb (law : Measure (Sample N)) (E δ : ℝ) (γ ν : Site N → ℝ) (k : Site N) (t : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y => t ≤ ν y),
    (δ + (w.2 + γ) y) * ‖(scatResolvent (torusHam N w.1) (w.2 + γ) E δ *ᵥ
      Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) y‖ ^ 2) ∂law

end Absorb

/-! ### The current across a cut of the levels -/

section Current

variable {N : ℕ} [NeZero N]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem screenBand_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem screenBand_ham_transpose (v : Site N → ℝ) :
    (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, screenBand_hop_transpose, Matrix.diagonal_transpose]

/-- The imaginary part of the quadratic form of `Ĥ − E − iD − iξ` with `Ĥ` real symmetric:
`Im ⟨u, A u⟩ = −Σ_k (a_k + ξ) |u_k|²`. -/
private theorem screenBand_im_quad {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    (a : Site N → ℝ) (E ξ : ℝ) (u : Site N → ℂ) :
    (star u ⬝ᵥ (scatArg H a E ξ *ᵥ u)).im = -∑ k, (a k + ξ) * ‖u k‖ ^ 2 := by
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    ext i j
    have := congrFun (congrFun hH j) i
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have him' : (star u ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ u).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm u u)
  have hs : star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have ht : star u ⬝ᵥ (Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) *ᵥ u) =
      ((∑ x, a x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hs, ht]
  simp only [Complex.sub_im, him', smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The response `v = G_δ f` solves `(Ĥ − E − iD − iδ) v = f` when `D ≥ 0` and `δ > 0`. -/
private theorem screenBand_arg_resolvent (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (f : Site N → ℂ) :
    scatArg (torusHam N v) a E δ *ᵥ (scatResolvent (torusHam N v) a E δ *ᵥ f) = f := by
  have hU := scatArg_isUnit (screenBand_ham_transpose v) ha E hδ
  rw [scatResolvent_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]

/-- The total absorption of the response to the column `√a_j e_j` is at most one:
`Σ_x (a_x + δ) |v_x|² = √a_j Im v_j ≤ 1` (§39.3.4). -/
private theorem screenBand_absorb_le (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (j : Site N) :
    ∑ x, (a x + δ) *
      ‖(scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ)) x‖ ^ 2 ≤ 1 := by
  set u := scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ) with hu
  have hAu : scatArg (torusHam N v) a E δ *ᵥ u = Pi.single j (Real.sqrt (a j) : ℂ) :=
    screenBand_arg_resolvent v a ha E hδ _
  have h := screenBand_im_quad (screenBand_ham_transpose v) a E δ u
  rw [hAu, dotProduct_single, Pi.star_apply] at h
  set T := ∑ k, (a k + δ) * ‖u k‖ ^ 2 with hT
  have hsj : 0 ≤ Real.sqrt (a j) := Real.sqrt_nonneg _
  have h1 : T = Real.sqrt (a j) * (u j).im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero, zero_add] at h
    linarith
  have h2 : (u j).im ≤ ‖u j‖ := Complex.im_le_norm _
  have h3 : a j * ‖u j‖ ^ 2 ≤ T := by
    have hle : (a j + δ) * ‖u j‖ ^ 2 ≤ T :=
      Finset.single_le_sum (f := fun k => (a k + δ) * ‖u k‖ ^ 2)
        (fun k _ => mul_nonneg (by linarith [ha k]) (sq_nonneg _)) (Finset.mem_univ j)
    nlinarith [sq_nonneg ‖u j‖]
  have hs2 : Real.sqrt (a j) ^ 2 = a j := Real.sq_sqrt (ha j)
  set s := Real.sqrt (a j) * ‖u j‖ with hs
  have hs0 : 0 ≤ s := mul_nonneg hsj (norm_nonneg _)
  have hTs : T ≤ s := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 hsj
  have hsT : s ^ 2 ≤ T := by rw [hs, mul_pow, hs2]; exact h3
  nlinarith

/-- The row of `Ĥ − E − iD − iξ` at `y`: the four directed steps and the diagonal term. -/
private theorem screenBand_arg_mulVec (v a : Site N → ℝ) (E ξ : ℝ) (u : Site N → ℂ)
    (y : Site N) :
    (scatArg (torusHam N v) a E ξ *ᵥ u) y =
      u (y + (1, 0)) + u (y - (1, 0)) + u (y + (0, 1)) + u (y - (0, 1)) +
        ((v y : ℂ) - E - Complex.I * a y - Complex.I * ξ) * u y := by
  have hrow : ∀ z, scatArg (torusHam N v) a E ξ y z = ((hopping N y z).re : ℂ) +
      if y = z then (v y : ℂ) - E - Complex.I * a y - Complex.I * ξ else 0 := fun z => by
    simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · subst h; push_cast; ring
    · push_cast; ring
  have hre : ∀ z, ((hopping N y z).re : ℂ) = hopping N y z := fun z => by
    simp only [hopping, Matrix.of_apply]
    split_ifs <;> simp
  simp only [Matrix.mulVec, dotProduct, hrow, hre, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  simp only [hopping, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `Im(ū_q u_p) = −Im(ū_p u_q)`. -/
private theorem screenBand_im_swap (p q : ℂ) : (star q * p).im = -(star p * q).im := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The current identity of §46.1.2 for a weight `φ` vanishing on the support of the source:
`Σ_y φ_y (a_y + ξ) |u_y|² = Σ_x Σ_e (φ_x − φ_{x+e}) Im(ū_x u_{x+e})`, the two directed steps
`e = (1, 0), (0, 1)`, for `(Ĥ − E − iD − iξ) u = f`. -/
private theorem screenBand_current (v a : Site N → ℝ) (E ξ : ℝ) (u f : Site N → ℂ)
    (hAu : scatArg (torusHam N v) a E ξ *ᵥ u = f) (φ : Site N → ℝ)
    (hφf : ∀ y, (φ y : ℂ) * f y = 0) :
    ∑ y, φ y * ((a y + ξ) * ‖u y‖ ^ 2) =
      ∑ x, ((φ x - φ (x + (1, 0))) * (star (u x) * u (x + (1, 0))).im +
        (φ x - φ (x + (0, 1))) * (star (u x) * u (x + (0, 1))).im) := by
  set g : Site N → Site N → ℝ := fun p q => (star (u p) * u q).im with hg
  have h0 : ∑ y, (φ y : ℂ) * (star (u y) * (scatArg (torusHam N v) a E ξ *ᵥ u) y) = 0 := by
    rw [hAu]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [mul_left_comm, hφf y, mul_zero]
  have hterm : ∀ y, ((φ y : ℂ) * (star (u y) * (scatArg (torusHam N v) a E ξ *ᵥ u) y)).im =
      φ y * (g y (y + (1, 0)) + g y (y - (1, 0)) + g y (y + (0, 1)) + g y (y - (0, 1))) -
        φ y * ((a y + ξ) * ‖u y‖ ^ 2) := by
    intro y
    rw [screenBand_arg_mulVec]
    have hn : star (u y) * u y = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    have e1 : star (u y) * (u (y + (1, 0)) + u (y - (1, 0)) + u (y + (0, 1)) + u (y - (0, 1)) +
        ((v y : ℂ) - E - Complex.I * a y - Complex.I * ξ) * u y) =
        star (u y) * u (y + (1, 0)) + star (u y) * u (y - (1, 0)) +
          star (u y) * u (y + (0, 1)) + star (u y) * u (y - (0, 1)) +
          ((v y : ℂ) - E - Complex.I * a y - Complex.I * ξ) * (star (u y) * u y) := by ring
    rw [e1, hn]
    simp only [hg, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  have h1 : ∑ y, (φ y * (g y (y + (1, 0)) + g y (y - (1, 0)) + g y (y + (0, 1)) +
      g y (y - (0, 1))) - φ y * ((a y + ξ) * ‖u y‖ ^ 2)) = 0 := by
    rw [← Finset.sum_congr rfl fun y _ => hterm y, ← Complex.im_sum, h0, Complex.zero_im]
  have hshift : ∀ e : Site N, ∑ y, φ y * g y (y - e) = -∑ x, φ (x + e) * g x (x + e) := by
    intro e
    rw [← Fintype.sum_equiv (Equiv.addRight e) (fun x => φ (x + e) * g (x + e) x)
      (fun y => φ y * g y (y - e)) (fun x => by simp), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hg]
    rw [screenBand_im_swap]
    ring
  have h2 := hshift (1, 0)
  have h3 := hshift (0, 1)
  simp only [Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib] at h1
  simp only [sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [hg] at h1 h2 h3 ⊢
  linarith

/-- A weight difference times a current is at most the absolute current on a crossing pair. -/
private theorem screenBand_cross_le (p q : Prop) [Decidable p] [Decidable q] (g : ℝ) :
    ((if p then (1 : ℝ) else 0) - (if q then 1 else 0)) * g ≤ if ¬(p ↔ q) then |g| else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, le_abs_self, neg_le_abs]

end Current

/-! ### Distances, tiles and balls on the torus -/

section TorusGeom

variable {L : ℕ} [NeZero L]

/-- The value of `-a`: `0` at `a = 0`, `L - a.val` otherwise. -/
private theorem screenBand_neg_val (a : ZMod L) :
    (a.val = 0 ∧ (-a).val = 0) ∨ (0 < a.val ∧ (-a).val = L - a.val) := by
  rw [ZMod.neg_val]
  by_cases h : a = 0
  · left; simp [h]
  · right
    simp only [h, ite_false]
    exact ⟨Nat.pos_of_ne_zero (fun h' => h ((ZMod.val_eq_zero a).1 h')), trivial⟩

/-- The value of a sum: `a.val + b.val`, reduced once modulo `L`. -/
private theorem screenBand_add_val (a b : ZMod L) :
    (a.val + b.val < L ∧ (a + b).val = a.val + b.val) ∨
      (L ≤ a.val + b.val ∧ (a + b).val = a.val + b.val - L) := by
  rcases lt_or_ge (a.val + b.val) L with h | h
  · exact Or.inl ⟨h, ZMod.val_add_of_lt h⟩
  · exact Or.inr ⟨h, ZMod.val_add_of_le h⟩

omit [NeZero L] in
/-- The cyclic distance is symmetric. -/
private theorem screenBand_cyc_comm (x y : ZMod L) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist, min_comm]

/-- The triangle inequality of the cyclic distance. -/
private theorem screenBand_cyc_triangle (x y z : ZMod L) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have hxz : x - z = (x - y) + (y - z) := by ring
  have hzx : z - x = -((x - y) + (y - z)) := by ring
  have hyx : y - x = -(x - y) := by ring
  have hzy : z - y = -(y - z) := by ring
  simp only [cyclicDist, hxz, hzx, hyx, hzy]
  have h1 := screenBand_neg_val (x - y)
  have h2 := screenBand_neg_val (y - z)
  have h3 := screenBand_neg_val ((x - y) + (y - z))
  have h4 := screenBand_add_val (x - y) (y - z)
  have l1 := ZMod.val_lt (x - y)
  have l2 := ZMod.val_lt (y - z)
  omega

omit [NeZero L] in
/-- Translation invariance of the cyclic distance. -/
private theorem screenBand_cyc_add (o a b : ZMod L) :
    cyclicDist (o + a) (o + b) = cyclicDist a b := by
  simp only [cyclicDist, add_sub_add_left_eq_sub]

omit [NeZero L] in
/-- The cyclic distance of `d` from `0` is at most `|d|`. -/
private theorem screenBand_cyc_int_le (d : ℤ) :
    min ((d : ZMod L).val) ((-(d : ZMod L)).val) ≤ d.natAbs := by
  rcases d with n | n
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  · rw [Int.cast_negSucc, neg_neg]
    refine (min_le_right _ _).trans ?_
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by simp [Int.natAbs_negSucc])

omit [NeZero L] in
/-- The cyclic distance of two integers is at most their distance. -/
private theorem screenBand_cyc_intCast_le (a b : ℤ) :
    cyclicDist (a : ZMod L) (b : ZMod L) ≤ (a - b).natAbs := by
  have h := screenBand_cyc_int_le (L := L) (a - b)
  have e1 : ((a - b : ℤ) : ZMod L) = (a : ZMod L) - b := by push_cast; ring
  have e2 : -((a : ZMod L) - b) = (b : ZMod L) - a := by ring
  rw [e1, e2] at h
  exact h

omit [NeZero L] in
/-- A displacement by `d` moves a residue by at most `|d|`. -/
private theorem screenBand_cyc_shift (u : ZMod L) (d : ℤ) :
    cyclicDist u (u + (d : ZMod L)) ≤ d.natAbs := by
  have h := screenBand_cyc_add u ((0 : ℤ) : ZMod L) (d : ZMod L)
  rw [Int.cast_zero, add_zero] at h
  rw [h]
  have := screenBand_cyc_intCast_le (L := L) 0 d
  simpa using this

omit [NeZero L] in
/-- Residues at cyclic distance `0` are equal. -/
private theorem screenBand_cyc_eq_zero {x y : ZMod L} (h : cyclicDist x y = 0) : x = y := by
  simp only [cyclicDist] at h
  rcases Nat.min_eq_zero_iff.1 h with h | h
  · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
  · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm

omit [NeZero L] in
/-- The max distance is symmetric. -/
private theorem screenBand_dist_comm (x y : Site L) : torusDist x y = torusDist y x := by
  simp only [torusDist, screenBand_cyc_comm x.1, screenBand_cyc_comm x.2]

/-- The triangle inequality of the max distance. -/
private theorem screenBand_dist_triangle (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  simp only [torusDist]
  exact max_le ((screenBand_cyc_triangle x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((screenBand_cyc_triangle x.2 y.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

omit [NeZero L] in
/-- A site displaced by `(a, b)` lies within `max |a| |b|`. -/
private theorem screenBand_dist_add (x : Site L) (a b : ℤ) :
    torusDist (x + ((a : ZMod L), (b : ZMod L))) x ≤ max a.natAbs b.natAbs := by
  rw [screenBand_dist_comm]
  simp only [torusDist, Prod.fst_add, Prod.snd_add]
  exact max_le_max (screenBand_cyc_shift _ _) (screenBand_cyc_shift _ _)

/-- Distinct candidates `c₀ + (P ℤ)²` lie at distance at least `P` when `P ∣ L`. -/
private theorem screenBand_cand_sep {P : ℕ} (hPL : P ∣ L) {c₀ o o' : Site L}
    (ho : o ∈ candSet L P c₀) (ho' : o' ∈ candSet L P c₀) (hne : o ≠ o') :
    P ≤ torusDist o o' := by
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho ho'
  have hcast : ∀ x : ZMod L, ZMod.castHom hPL (ZMod P) x = (x.val : ZMod P) := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hdv : ∀ a b c : ZMod L, P ∣ (a - c).val → P ∣ (b - c).val → P ∣ (a - b).val := by
    intro a b c ha hb
    rw [← ZMod.natCast_eq_zero_iff, ← hcast,
      show a - b = (a - c) - (b - c) by ring, map_sub, hcast, hcast,
      (ZMod.natCast_eq_zero_iff _ _).2 ha, (ZMod.natCast_eq_zero_iff _ _).2 hb, sub_zero]
  have key : ∀ u u' c : ZMod L, P ∣ (u - c).val → P ∣ (u' - c).val → cyclicDist u u' < P →
      u = u' := by
    intro u u' c hu hu' hlt
    have h1 := hdv u u' c hu hu'
    have h2 := hdv u' u c hu' hu
    have hmin : P ∣ cyclicDist u u' := by
      unfold cyclicDist
      rcases min_choice (u - u').val (u' - u).val with h | h <;> rw [h]
      · exact h1
      · exact h2
    exact screenBand_cyc_eq_zero (Nat.eq_zero_of_dvd_of_lt hmin hlt)
  by_contra hlt
  rw [not_le] at hlt
  simp only [torusDist, max_lt_iff] at hlt
  exact hne (Prod.ext (key _ _ _ ho.1 ho'.1 hlt.1) (key _ _ _ ho.2 ho'.2 hlt.2))

omit [NeZero L] in
/-- The step `x ↦ x + e`, `e = (1, 0), (0, 1)`, moves by at most `1`. -/
private theorem screenBand_dist_step (x : Site L) (e : Site L)
    (he : e = (1, 0) ∨ e = (0, 1)) : torusDist (x + e) x ≤ 1 := by
  rcases he with rfl | rfl
  · have := screenBand_dist_add x 1 0
    simpa using this
  · have := screenBand_dist_add x 0 1
    simpa using this

/-- The sites of `bondNbhd` lie within `2` of `x` and within `3` of `y`. -/
private theorem screenBand_bnd_near {x y z : Site L} (hy : y = x + (1, 0) ∨ y = x + (0, 1))
    (hz : z ∈ bondNbhd L x y) : torusDist z x ≤ 2 ∧ torusDist z y ≤ 3 := by
  have hxy : torusDist y x ≤ 1 := by
    rcases hy with rfl | rfl
    · exact screenBand_dist_step x _ (Or.inl rfl)
    · exact screenBand_dist_step x _ (Or.inr rfl)
  have hzx : torusDist z x ≤ 2 := by
    have key : ∀ a b : ℤ, max a.natAbs b.natAbs ≤ 2 →
        z = x + ((a : ZMod L), (b : ZMod L)) → torusDist z x ≤ 2 :=
      fun a b hab h => by rw [h]; exact (screenBand_dist_add x a b).trans hab
    simp only [bondNbhd, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hy with hy | hy <;> subst hy
    · rcases hz with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact key 0 0 (by decide) (by ext <;> simp)
      · exact key 1 0 (by decide) (by ext <;> simp)
      · exact key 1 0 (by decide) (by ext <;> simp)
      · exact key (-1) 0 (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 0 1 (by decide) (by ext <;> simp)
      · exact key 0 (-1) (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 2 0 (by decide) (by ext <;> simp; ring)
      · exact key 0 0 (by decide) (by ext <;> simp)
      · exact key 1 1 (by decide) (by ext <;> simp)
      · exact key 1 (-1) (by decide) (by ext <;> simp [sub_eq_add_neg])
    · rcases hz with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact key 0 0 (by decide) (by ext <;> simp)
      · exact key 0 1 (by decide) (by ext <;> simp)
      · exact key 1 0 (by decide) (by ext <;> simp)
      · exact key (-1) 0 (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 0 1 (by decide) (by ext <;> simp)
      · exact key 0 (-1) (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 1 1 (by decide) (by ext <;> simp)
      · exact key (-1) 1 (by decide) (by ext <;> simp [sub_eq_add_neg])
      · exact key 0 2 (by decide) (by ext <;> simp; ring)
      · exact key 0 0 (by decide) (by ext <;> simp)
  refine ⟨hzx, ?_⟩
  have := screenBand_dist_triangle z x y
  rw [screenBand_dist_comm x y] at this
  omega

/-- The tile centre `o(y)` of §46.1.2 is a candidate. -/
private theorem screenBand_tc_mem (Lc P : ℕ) (c₀ y : Site L) :
    tileCentre Lc P c₀ y ∈ candSet L P c₀ := by
  have key : ∀ u c : ZMod L, P ∣ (u + ((50 * Lc : ℕ) : ZMod L) -
      (((u - c + ((50 * Lc : ℕ) : ZMod L)).val % P : ℕ) : ZMod L) - c).val := by
    intro u c
    set w := u - c + ((50 * Lc : ℕ) : ZMod L) with hw
    have e : u + ((50 * Lc : ℕ) : ZMod L) - ((w.val % P : ℕ) : ZMod L) - c =
        ((w.val - w.val % P : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (Nat.mod_le _ _), ZMod.natCast_zmod_val, hw]
      ring
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt w))]
    exact Nat.dvd_sub_mod _
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, tileCentre]
  exact ⟨key _ _, key _ _⟩

omit [NeZero L] in
/-- Every site lies within `50 L_c` of its tile centre, `P_* = 100 L_c`. -/
private theorem screenBand_tc_dist {Lc : ℕ} (hLc : 1 ≤ Lc) (c₀ y : Site L) :
    torusDist y (tileCentre Lc (100 * Lc) c₀ y) ≤ 50 * Lc := by
  have key : ∀ u c : ZMod L, cyclicDist u (u + ((50 * Lc : ℕ) : ZMod L) -
      (((u - c + ((50 * Lc : ℕ) : ZMod L)).val % (100 * Lc) : ℕ) : ZMod L)) ≤ 50 * Lc := by
    intro u c
    set r := (u - c + ((50 * Lc : ℕ) : ZMod L)).val % (100 * Lc) with hr
    have hr1 : r < 100 * Lc := Nat.mod_lt _ (by omega)
    have e : u + ((50 * Lc : ℕ) : ZMod L) - ((r : ℕ) : ZMod L) =
        u + (((50 * Lc : ℕ) : ℤ) - (r : ℤ) : ℤ) := by
      push_cast; ring
    rw [e]
    refine (screenBand_cyc_shift _ _).trans ?_
    omega
  simp only [torusDist, tileCentre]
  exact max_le (key _ _) (key _ _)

/-- A candidate is its own tile centre when `P_* = 100 L_c` divides the side. -/
private theorem screenBand_tc_self {Lc : ℕ} (hLc : 1 ≤ Lc) (hPL : 100 * Lc ∣ L) {c₀ o : Site L}
    (ho : o ∈ candSet L (100 * Lc) c₀) : tileCentre Lc (100 * Lc) c₀ o = o := by
  by_contra hne
  have h1 := screenBand_cand_sep hPL (screenBand_tc_mem Lc (100 * Lc) c₀ o) ho hne
  have h2 := screenBand_tc_dist hLc c₀ o
  rw [screenBand_dist_comm] at h2
  omega

/-- The residue `z - o` has an integer lift whose absolute value is the cyclic distance. -/
private theorem screenBand_lift_spec (z o : ZMod L) :
    ∃ k : ℤ, o + (k : ZMod L) = z ∧ k.natAbs = cyclicDist z o := by
  by_cases h : (z - o).val ≤ (o - z).val
  · refine ⟨((z - o).val : ℤ), ?_, ?_⟩
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · simp only [Int.natAbs_natCast, cyclicDist]; omega
  · refine ⟨-((o - z).val : ℤ), ?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · simp only [Int.natAbs_neg, Int.natAbs_natCast, cyclicDist]; omega

/-- The max-distance ball of radius `r` has at most `(2r + 1)²` sites. -/
private theorem screenBand_ball_card (o : Site L) (r : ℕ) :
    (Finset.univ.filter fun x : Site L => torusDist x o ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have hcard : (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).card = (2 * r + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  rw [← hcard]
  choose g hg using @screenBand_lift_spec L
  refine Finset.card_le_card_of_injOn (fun x => (g x.1 o.1, g x.2 o.2)) ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    have h1 := (hg x.1 o.1).2
    have h2 := (hg x.2 o.2).2
    have h3 : cyclicDist x.1 o.1 ≤ r := le_trans (le_max_left _ _) hx
    have h4 : cyclicDist x.2 o.2 ≤ r := le_trans (le_max_right _ _) hx
    omega
  · intro x _ x' _ he
    simp only [Prod.mk.injEq] at he
    have a1 := (hg x.1 o.1).1
    have a2 := (hg x.2 o.2).1
    have b1 := (hg x'.1 o.1).1
    have b2 := (hg x'.2 o.2).1
    rw [he.1] at a1
    rw [he.2] at a2
    exact Prod.ext (a1.symm.trans b1) (a2.symm.trans b2)

/-- The far endpoint `z` of a bond crossing the cut `ν = t`, with near endpoint `z'`, has its tile
centre `o` at signed level `t ≤ sg · d(i, o) < t + 2r + 1` when every site lies within `r` of
its tile centre (§46.1.2). -/
private theorem screenBand_far_mem (tc : Site L → Site L) {r : ℕ}
    (htc : ∀ z, torusDist z (tc z) ≤ r) (i : Site L) {sg t : ℝ} (hsg : |sg| ≤ 1)
    {z z' : Site L} (hzz : torusDist z z' ≤ 1) (hz : t ≤ sg * (torusDist i (tc z) : ℝ))
    (hz' : sg * (torusDist i (tc z') : ℝ) < t) :
    t ≤ sg * (torusDist i (tc z) : ℝ) ∧
      sg * (torusDist i (tc z) : ℝ) < t + ((2 * r + 1 : ℕ) : ℝ) := by
  refine ⟨hz, ?_⟩
  have hoo : torusDist (tc z) (tc z') ≤ 2 * r + 1 := by
    have h1 := screenBand_dist_triangle (tc z) z (tc z')
    have h2 := screenBand_dist_triangle z z' (tc z')
    have h3 := htc z
    have h4 := htc z'
    rw [screenBand_dist_comm (tc z) z] at h1
    omega
  have t1 := screenBand_dist_triangle i (tc z) (tc z')
  have t2 := screenBand_dist_triangle i (tc z') (tc z)
  rw [screenBand_dist_comm (tc z') (tc z)] at t2
  have r1 : (torusDist i (tc z) : ℝ) ≤ torusDist i (tc z') + torusDist (tc z) (tc z') := by
    exact_mod_cast t2
  have r2 : (torusDist i (tc z') : ℝ) ≤ torusDist i (tc z) + torusDist (tc z) (tc z') := by
    exact_mod_cast t1
  have r3 : (torusDist (tc z) (tc z') : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast hoo
  have habs : |(torusDist i (tc z) : ℝ) - torusDist i (tc z')| ≤ ((2 * r + 1 : ℕ) : ℝ) :=
    abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hmul : sg * ((torusDist i (tc z) : ℝ) - torusDist i (tc z')) ≤ ((2 * r + 1 : ℕ) : ℝ) :=
    calc sg * ((torusDist i (tc z) : ℝ) - torusDist i (tc z'))
        ≤ |sg * ((torusDist i (tc z) : ℝ) - torusDist i (tc z'))| := le_abs_self _
      _ = |sg| * |(torusDist i (tc z) : ℝ) - torusDist i (tc z')| := abs_mul _ _
      _ ≤ 1 * ((2 * r + 1 : ℕ) : ℝ) := mul_le_mul hsg habs (abs_nonneg _) zero_le_one
      _ = ((2 * r + 1 : ℕ) : ℝ) := one_mul _
  linarith

/-- The eight sites of a bond whose endpoints lie in different tiles are farther than
`10 L_c + 1` from every candidate, `P_* = 100 L_c` (§46.1.2). -/
private theorem screenBand_bnd_far {Lc P : ℕ} (hP : P = 100 * Lc) (hLc : 1 ≤ Lc) (hPL : P ∣ L)
    (c₀ x e : Site L) (he : e = (1, 0) ∨ e = (0, 1))
    (hne : tileCentre Lc P c₀ x ≠ tileCentre Lc P c₀ (x + e)) :
    ∀ z ∈ bondNbhd L x (x + e), ∀ o' ∈ candSet L P c₀, 10 * Lc + 1 < torusDist z o' := by
  subst hP
  intro z hz o' ho'
  have hxe : x + e = x + (1, 0) ∨ x + e = x + (0, 1) := by
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb := screenBand_bnd_near hxe hz
  by_cases h : o' = tileCentre Lc (100 * Lc) c₀ x
  · have hne' : tileCentre Lc (100 * Lc) c₀ (x + e) ≠ o' := fun h' => hne (h ▸ h'.symm)
    have h1 := screenBand_cand_sep hPL (screenBand_tc_mem Lc (100 * Lc) c₀ (x + e)) ho' hne'
    have h2 := screenBand_tc_dist hLc c₀ (x + e)
    have h3 := screenBand_dist_triangle (tileCentre Lc (100 * Lc) c₀ (x + e)) (x + e) o'
    have h4 := screenBand_dist_triangle (x + e) z o'
    rw [screenBand_dist_comm (tileCentre Lc (100 * Lc) c₀ (x + e)) (x + e)] at h3
    rw [screenBand_dist_comm (x + e) z] at h4
    omega
  · have hne' : tileCentre Lc (100 * Lc) c₀ x ≠ o' := fun h' => h h'.symm
    have h1 := screenBand_cand_sep hPL (screenBand_tc_mem Lc (100 * Lc) c₀ x) ho' hne'
    have h2 := screenBand_tc_dist hLc c₀ x
    have h3 := screenBand_dist_triangle (tileCentre Lc (100 * Lc) c₀ x) x o'
    have h4 := screenBand_dist_triangle x z o'
    rw [screenBand_dist_comm (tileCentre Lc (100 * Lc) c₀ x) x] at h3
    rw [screenBand_dist_comm x z] at h4
    omega

/-- A centre `o` of the annulus `2h ≤ d(i, o) ≤ 4h`, with `d(i, j) ≥ 10h` and `10⁶ L_c ≤ h`, is
farther than `80 L_c + 1` from `i`, from `j`, and from an input `k` with `d(i, k) ≤ h` or
`k = j`. -/
private theorem screenBand_far_src {Lc : ℕ} {h : ℝ} (hh : (10 : ℝ) ^ 6 * Lc ≤ h)
    (hLc : 1 ≤ Lc) {i j k o : Site L} (hij : 10 * h ≤ torusDist i j)
    (hio1 : 2 * h ≤ torusDist i o) (hio2 : (torusDist i o : ℝ) ≤ 4 * h)
    (hk : (torusDist i k : ℝ) ≤ h ∨ k = j) :
    80 * Lc + 1 < torusDist k o ∧ 80 * Lc + 1 < torusDist i o ∧ 80 * Lc + 1 < torusDist j o := by
  have hL1 : (1 : ℝ) ≤ Lc := by exact_mod_cast hLc
  have hjo : (6 : ℝ) * h ≤ torusDist j o := by
    have t1 := screenBand_dist_triangle i o j
    rw [screenBand_dist_comm o j] at t1
    have : (torusDist i j : ℝ) ≤ torusDist i o + torusDist j o := by exact_mod_cast t1
    linarith
  have key : ∀ m : ℕ, (80 * (Lc : ℝ) + 1 < m) → 80 * Lc + 1 < m := fun m hm => by
    exact_mod_cast hm
  refine ⟨?_, key _ (by linarith), key _ (by linarith)⟩
  rcases hk with hk | rfl
  · have t1 := screenBand_dist_triangle i k o
    have : (torusDist i o : ℝ) ≤ torusDist i k + torusDist k o := by exact_mod_cast t1
    exact key _ (by linarith)
  · exact key _ (by linarith)

/-- The level `l(y) = d(i, o(y))` is within `50 L_c` of `d(i, y)`, `P_* = 100 L_c`. -/
private theorem screenBand_level {Lc P : ℕ} (hP : P = 100 * Lc) (hLc : 1 ≤ Lc) (c₀ i y : Site L) :
    (torusDist i y : ℝ) - 50 * Lc ≤ tileLevel Lc P c₀ i y ∧
      (tileLevel Lc P c₀ i y : ℝ) ≤ torusDist i y + 50 * Lc := by
  subst hP
  have h0 := screenBand_tc_dist hLc c₀ y
  have t1 := screenBand_dist_triangle i y (tileCentre Lc (100 * Lc) c₀ y)
  have t2 := screenBand_dist_triangle i (tileCentre Lc (100 * Lc) c₀ y) y
  rw [screenBand_dist_comm (tileCentre Lc (100 * Lc) c₀ y) y] at t2
  unfold tileLevel
  constructor
  · have : (torusDist i y : ℝ) ≤ torusDist i (tileCentre Lc (100 * Lc) c₀ y) + 50 * Lc := by
      exact_mod_cast t2.trans (by omega)
    linarith
  · exact_mod_cast t1.trans (by omega)

/-- The cuts from an input `k` with `d(i, k) ≤ h` (§46.1.2, `ν = l`): for `t ≥ 2.1h`, `k` lies
below the cut, and every centre `o` with `t ≤ d(i, o) < t + P_* + 1` has `2h ≤ d(i, o) < u`
(when `t + P_* + 1 ≤ u ≤ 4h`) and lies farther than `80 L_c + 1` from `k`, `i` and `j`. -/
private theorem screenBand_validX {Lc P : ℕ} (hP : P = 100 * Lc) (hLc : 1 ≤ Lc) {h t u : ℝ}
    (hhL : (10 : ℝ) ^ 6 * Lc ≤ h) (c₀ : Site L) {i j k : Site L} (hij : 10 * h ≤ torusDist i j)
    (hk : (torusDist i k : ℝ) ≤ h) (ht : 21 / 10 * h ≤ t) (htu : t + P + 1 ≤ u)
    (hu : u ≤ 4 * h) :
    1 * (tileLevel Lc P c₀ i k : ℝ) < t ∧ ∀ o : Site L, t ≤ 1 * (torusDist i o : ℝ) →
      1 * (torusDist i o : ℝ) < t + P + 1 → 2 * h ≤ torusDist i o ∧ (torusDist i o : ℝ) < u ∧
        80 * Lc + 1 < torusDist k o ∧ 80 * Lc + 1 < torusDist i o ∧
        80 * Lc + 1 < torusDist j o := by
  have hL1 : (1 : ℝ) ≤ Lc := by exact_mod_cast hLc
  have hlev := screenBand_level hP hLc c₀ i k
  refine ⟨by linarith [hlev.2], fun o h1 h2 => ?_⟩
  have hio1 : 2 * h ≤ torusDist i o := by linarith
  have hio2 : (torusDist i o : ℝ) < u := by linarith
  exact ⟨hio1, hio2, screenBand_far_src hhL hLc hij hio1 (by linarith) (Or.inl hk)⟩

/-- The cuts from the input `j` (§46.1.2, `ν = -l`): for `-3.9h ≤ t ≤ -2.1h`, `j` lies below
the cut, and every centre `o` with `t ≤ -d(i, o) < t + P_* + 1` has `2h ≤ d(i, o) ≤ 4h` and lies
farther than `80 L_c + 1` from `j` and `i`. -/
private theorem screenBand_validJ {Lc P : ℕ} (hP : P = 100 * Lc) (hLc : 1 ≤ Lc) {h t : ℝ}
    (hhL : (10 : ℝ) ^ 6 * Lc ≤ h) (c₀ : Site L) {i j : Site L} (hij : 10 * h ≤ torusDist i j)
    (ht1 : -(39 / 10 * h) ≤ t) (ht2 : t ≤ -(21 / 10 * h)) :
    -1 * (tileLevel Lc P c₀ i j : ℝ) < t ∧ ∀ o : Site L, t ≤ -1 * (torusDist i o : ℝ) →
      -1 * (torusDist i o : ℝ) < t + P + 1 → 2 * h ≤ torusDist i o ∧
        (torusDist i o : ℝ) ≤ 4 * h ∧
        80 * Lc + 1 < torusDist j o ∧ 80 * Lc + 1 < torusDist i o ∧
        80 * Lc + 1 < torusDist j o := by
  have hL1 : (1 : ℝ) ≤ Lc := by exact_mod_cast hLc
  have hP' : (P : ℝ) = 100 * Lc := by rw [hP]; push_cast; ring
  have hlev := screenBand_level hP hLc c₀ i j
  refine ⟨by linarith [hlev.1], fun o h1 h2 => ?_⟩
  have hio1 : 2 * h ≤ torusDist i o := by linarith
  have hio2 : (torusDist i o : ℝ) ≤ 4 * h := by linarith
  exact ⟨hio1, hio2, screenBand_far_src hhL hLc hij hio1 hio2 (Or.inr rfl)⟩

end TorusGeom

/-! ### Measurability and the exposed law -/

section Meas

/-- `(M v_j)_x = M_{xj} c` for `v = c e_j`. -/
private theorem screenBand_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (Mt : Matrix n n ℂ) (j x : n) (c : ℂ) : (Mt *ᵥ Pi.single j c) x = Mt x j * c := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem screenBand_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem screenBand_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (screenBand_meas_det hA).inv.mul (screenBand_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem screenBand_meas_arg {L : ℕ} [NeZero L] (γ : Site L → ℝ) (E ξ : ℝ)
    (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatArg (torusHam L w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of `G_ξ √a_j e_j` are measurable in (potential, strength). -/
private theorem screenBand_meas_vec {L : ℕ} [NeZero L] (γ : Site L → ℝ) (E ξ : ℝ)
    (j x : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      (scatResolvent (torusHam L w.1) (w.2 + γ) E ξ *ᵥ
        Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x := by
  simp only [screenBand_mulVec_single]
  refine (screenBand_meas_inv (screenBand_meas_arg γ E ξ) x j).mul ?_
  fun_prop

/-- Under the exposed law with relative strengths `t ≥ 0` at every candidate and `σ ≥ 0`, all
strengths are nonnegative almost surely. -/
private theorem screenBand_ae_str {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M σ : ℝ)
    (hσ0 : 0 ≤ σ) (μ : Measure (Bool × CellCoord Lc)) [SigmaFinite μ]
    (st : Site L → Measure (ℝ × ℝ)) [∀ z, IsProbabilityMeasure (st z)]
    (hst : ∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) :
    ∀ᵐ w ∂exposedLaw L Lc P c₀ M σ μ st, ∀ z, 0 ≤ w.2 z := by
  have : ∀ c, SigmaFinite (cellStateLaw μ (st c)) := fun c => by
    unfold cellStateLaw; infer_instance
  have hcell : ∀ c : Site L, ∀ᵐ cs ∂cellStateLaw μ (st c), 0 ≤ cs.2.1 := by
    intro c
    rw [cellStateLaw, ae_add_measure_iff]
    constructor
    · exact (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = true})
        (ν := st c)).ae (hst c)
    · refine (Measure.quasiMeasurePreserving_snd (μ := μ.restrict {p | p.1 = false})
        (ν := Measure.dirac ((0 : ℝ), (0 : ℝ)))).ae (p := fun q : ℝ × ℝ => 0 ≤ q.1) ?_
      rw [ae_dirac_eq]
      simp
  have hpi : ∀ᵐ c ∂(Measure.pi fun c : candSet L P c₀ => cellStateLaw μ (st c)),
      ∀ i, 0 ≤ (c i).2.1 :=
    Measure.ae_pi_le_pi (Filter.eventually_pi fun i : candSet L P c₀ => hcell i)
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun c : candSet L P c₀ =>
    cellStateLaw μ (st c)) (ν := Measure.pi fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal M⁻¹))).ae hpi
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z =>
      measurableSet_le measurable_const ((measurable_pi_apply z).comp measurable_snd)
  rw [exposedLaw, ae_map_iff (exposedMap_measurable L Lc P c₀ σ).aemeasurable hS]
  filter_upwards [hprod] with x hx z
  simp only [exposedMap]
  split_ifs with h1 h2
  · exact mul_nonneg hσ0 (hx _)
  · exact le_rfl
  · exact le_rfl

end Meas

/-! ### Constants -/

section Constants

/-- `K Mⁿ ≤ e^{εP/2}` for large `M`, `P = M^{1 - 5·10⁻⁹}`. -/
private theorem screenBand_poly_exp (ε K : ℝ) (n : ℕ) (hε : 0 < ε) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → K * M ^ n ≤ Real.exp (ε * transP M / 2) := by
  refine ⟨max 1 (K * (Nat.factorial (2 * n + 2) : ℝ) / (ε / 2) ^ (2 * n + 2)), fun M hM => ?_⟩
  have hM1 : 1 ≤ M := le_of_max_le_left hM
  have hMK : K * (Nat.factorial (2 * n + 2) : ℝ) / (ε / 2) ^ (2 * n + 2) ≤ M :=
    le_of_max_le_right hM
  have hM0 : 0 < M := by linarith
  have hsq : Real.sqrt M ≤ transP M := by
    rw [transP_eq_rpow hM0, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hy : ε * Real.sqrt M / 2 ≤ ε * transP M / 2 := by gcongr
  have hy0 : 0 ≤ ε * Real.sqrt M / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hy0 (2 * n + 2)
  have h10 : (ε * Real.sqrt M / 2) ^ (2 * n + 2) = (ε / 2) ^ (2 * n + 2) * M ^ (n + 1) := by
    have : Real.sqrt M ^ (2 * n + 2) = M ^ (n + 1) := by
      rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, Real.sq_sqrt hM0.le]
    rw [show ε * Real.sqrt M / 2 = ε / 2 * Real.sqrt M by ring, mul_pow, this]
  rw [h10] at h1
  have hf : (0 : ℝ) < (Nat.factorial (2 * n + 2) : ℝ) := by positivity
  have he : (0 : ℝ) < (ε / 2) ^ (2 * n + 2) := by positivity
  have h2 : K * (Nat.factorial (2 * n + 2) : ℝ) ≤ (ε / 2) ^ (2 * n + 2) * M := by
    rw [div_le_iff₀ he] at hMK; linarith
  have h3 : K * M ^ n ≤ (ε / 2) ^ (2 * n + 2) * M ^ (n + 1) /
      (Nat.factorial (2 * n + 2) : ℝ) := by
    rw [le_div_iff₀ hf]
    have hMn : 0 ≤ M ^ n := by positivity
    calc K * M ^ n * (Nat.factorial (2 * n + 2) : ℝ) =
        (K * (Nat.factorial (2 * n + 2) : ℝ)) * M ^ n := by ring
      _ ≤ ((ε / 2) ^ (2 * n + 2) * M) * M ^ n := mul_le_mul_of_nonneg_right h2 hMn
      _ = (ε / 2) ^ (2 * n + 2) * M ^ (n + 1) := by ring
  exact h3.trans (h1.trans (Real.exp_le_exp.2 hy))

/-- The band recursion after (46.4): from `f_{r+1} ≤ A (f_r - f_{r+1}) + e` for `r < m`,
`f_m ≤ (A/(1 + A))^m f_0 + e`. -/
private theorem screenBand_iter (f : ℕ → ℝ) {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) (m : ℕ)
    (hf : ∀ r < m, f (r + 1) ≤ A * (f r - f (r + 1)) + e) :
    f m ≤ (A / (1 + A)) ^ m * f 0 + e := by
  have hA1 : 0 < 1 + A := by linarith
  have key : ∀ r ≤ m, f r ≤ (A / (1 + A)) ^ r * f 0 + e * (1 - (A / (1 + A)) ^ r) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hf r (by omega)
      have hstep : f (r + 1) ≤ A / (1 + A) * f r + e / (1 + A) := by
        have e1 : A / (1 + A) * f r + e / (1 + A) = (A * f r + e) / (1 + A) := by
          field_simp
        rw [e1, le_div_iff₀ hA1]
        nlinarith
      have hρ0 : 0 ≤ A / (1 + A) := div_nonneg hA hA1.le
      calc f (r + 1) ≤ A / (1 + A) * f r + e / (1 + A) := hstep
        _ ≤ A / (1 + A) * ((A / (1 + A)) ^ r * f 0 + e * (1 - (A / (1 + A)) ^ r)) +
            e / (1 + A) := by gcongr
        _ = (A / (1 + A)) ^ (r + 1) * f 0 + e * (1 - (A / (1 + A)) ^ (r + 1)) := by
            have hρe : e / (1 + A) = e * (1 - A / (1 + A)) := by
              field_simp
              ring
            rw [hρe]
            ring
  have hρ0 : 0 ≤ A / (1 + A) := div_nonneg hA hA1.le
  have hρ1 : A / (1 + A) ≤ 1 := (div_le_one hA1).2 (by linarith)
  have hp : 0 ≤ (A / (1 + A)) ^ m := pow_nonneg hρ0 m
  have hp1 : (A / (1 + A)) ^ m ≤ 1 := pow_le_one₀ hρ0 hρ1
  have := key m le_rfl
  nlinarith

/-- `10⁶ L_c ≤ M` for `M ≥ 40⁵`, `L_c = ⌈M^{1/5}⌉`. -/
private theorem screenBand_big : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → (10 : ℝ) ^ 6 * cellSide M ≤ M := by
  refine ⟨40 ^ 5, fun M hM => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  set a := M ^ (1 / 5 : ℝ) with ha
  have ha5 : a ^ 5 = M := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have ha40 : 40 ≤ a := by
    have h1 : ((40 : ℝ) ^ 5) ^ (1 / 5 : ℝ) ≤ M ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hM (by norm_num)
    have h2 : ((40 : ℝ) ^ 5) ^ (1 / 5 : ℝ) = 40 := by
      rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    linarith
  have hLc : (cellSide M : ℝ) < a + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le _)
  have h4 : (2560000 : ℝ) ≤ a ^ 4 := by
    have : (40 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha40 4
    norm_num at this ⊢; linarith
  have h5 : a * 2560000 ≤ a * a ^ 4 := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : a ^ 5 = a * a ^ 4 := by ring
  have h7 : (10 : ℝ) ^ 6 * cellSide M ≤ a ^ 5 := by nlinarith
  linarith

/-- The setting of §46 at `M ≥ 2` with `9 log M ≤ K`: `T ≥ 0`, `0 ≤ τ < 1`, `P_* ∣ N`,
`L_c ≥ 1` and `n ≥ 1`. -/
private theorem screenBand_setting {κ C₀ C c M Y CT CN τ T : ℝ} {cc : CellChoice (cellSide M)}
    {n N : ℕ} [NeZero N] (hM : 2 ≤ M) (hCT : 1 ≤ CT)
    (hS : CompSetting κ C₀ C c M Y CT CN τ T cc n N)
    (hK9 : 9 * Real.log M ≤ trialMass M / Y) :
    0 ≤ T ∧ 0 ≤ τ ∧ τ < 1 ∧ candPeriod M ∣ N ∧ 1 ≤ cellSide M ∧ 1 ≤ n := by
  obtain ⟨-, hn, -, hN, hT, hτ⟩ := hS
  have hM0 : 0 < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hKpos : 0 < trialMass M / Y := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  refine ⟨by rw [hT]; exact mul_nonneg (by linarith) hKpos.le,
    by rw [hτ]; exact (Real.exp_pos _).le,
    ?_, by rw [hN]; unfold refSide; exact dvd_mul_right _ _,
    Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _), hn⟩
  rw [hτ, Real.exp_lt_one_iff, neg_lt_zero]
  unfold passTime
  rw [← hN]
  have h1 : 0 ≤ Real.log (10 * (N : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have h2 : 0 < CT * (trialMass M / Y) := mul_pos (by linarith) hKpos
  positivity

/-- The band contraction after (46.4): with `A ≤ e^{2.5P + T}`, `h ≥ e^{T + 3P}`,
`m ≥ h/(8 P_*)`, `P_* ≤ M`, `2·10⁸ M³ ≤ e^{P/2}` and `log N ≤ M²`,
`2 (A/(1 + A))^m + N^{-9·10⁷} ≤ N^{-10⁷}`. -/
private theorem screenBand_band_num {h Ps P T A M N : ℝ} {m : ℕ} (hA0 : 0 ≤ A)
    (hA : A ≤ Real.exp (5 / 2 * P + T)) (hPT : 0 ≤ 5 / 2 * P + T)
    (hh : Real.exp (T + 3 * P) ≤ h) (hm : h / (8 * Ps) ≤ m) (hPs0 : 0 < Ps) (hPsM : Ps ≤ M)
    (hpoly : 2 * 10 ^ 8 * M ^ 3 ≤ Real.exp (1 * P / 2)) (hlogN : Real.log N ≤ M ^ 2)
    (hM : 2 ≤ M) (hN : 2 ≤ N) :
    2 * (A / (1 + A)) ^ m + N ^ (-(90000000 : ℝ)) ≤ N ^ (-(10000000 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hA1 : 0 < 1 + A := by linarith
  set E := Real.exp (5 / 2 * P + T) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hPT
  -- `(A/(1 + A))^m ≤ exp(-m/(1 + A))`
  have hρ : A / (1 + A) ≤ Real.exp (-(1 / (1 + A))) := by
    have h1 := Real.add_one_le_exp (-(1 / (1 + A)))
    have h2 : A / (1 + A) = -(1 / (1 + A)) + 1 := by field_simp; ring
    linarith
  have hρm : (A / (1 + A)) ^ m ≤ Real.exp (-((m : ℝ) / (1 + A))) := by
    calc (A / (1 + A)) ^ m ≤ Real.exp (-(1 / (1 + A))) ^ m :=
          pow_le_pow_left₀ (div_nonneg hA0 hA1.le) hρ m
      _ = Real.exp ((m : ℝ) * (-(1 / (1 + A)))) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (-((m : ℝ) / (1 + A))) := by congr 1; ring
  -- `m/(1 + A) ≥ 10⁷ log N + 2`
  have hB : 10000000 * Real.log N + 2 ≤ (m : ℝ) / (1 + A) := by
    have hexp : Real.exp (T + 3 * P) = E * Real.exp (1 * P / 2) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    have hhE : 2 * 10 ^ 8 * M ^ 3 * E ≤ h := by
      calc 2 * 10 ^ 8 * M ^ 3 * E ≤ Real.exp (1 * P / 2) * E :=
            mul_le_mul_of_nonneg_right hpoly (by linarith)
        _ = Real.exp (T + 3 * P) := by rw [hexp]; ring
        _ ≤ h := hh
    have hM0 : 0 < M := by linarith
    have hB1 : 10000000 * Real.log N + 2 ≤ 12500000 * M ^ 2 := by nlinarith
    have h16 : 16 * Ps * (12500000 * M ^ 2) * E ≤ h := by
      have : 16 * Ps * (12500000 * M ^ 2) * E ≤ 16 * M * (12500000 * M ^ 2) * E := by gcongr
      nlinarith
    rw [le_div_iff₀ hA1]
    have hmh : 2 * (12500000 * M ^ 2) * E ≤ (m : ℝ) := by
      refine le_trans ?_ hm
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hBpos : 0 ≤ 10000000 * Real.log N + 2 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ N by linarith)
      linarith
    calc (10000000 * Real.log N + 2) * (1 + A) ≤ (12500000 * M ^ 2) * (2 * E) := by
          apply mul_le_mul hB1 (by linarith) (by linarith) (by positivity)
      _ = 2 * (12500000 * M ^ 2) * E := by ring
      _ ≤ m := hmh
  -- conclusion
  have hpow : ∀ y : ℝ, N ^ y = Real.exp (Real.log N * y) := fun y => Real.rpow_def_of_pos hN0 y
  have he2 : Real.exp (-2) ≤ 1 / 4 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
    nlinarith
  have hmain : (A / (1 + A)) ^ m ≤ N ^ (-(10000000 : ℝ)) / 4 := by
    refine hρm.trans ?_
    calc Real.exp (-((m : ℝ) / (1 + A))) ≤ Real.exp (-(10000000 * Real.log N + 2)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = N ^ (-(10000000 : ℝ)) * Real.exp (-2) := by
          rw [hpow, ← Real.exp_add]; congr 1; ring
      _ ≤ N ^ (-(10000000 : ℝ)) * (1 / 4) :=
          mul_le_mul_of_nonneg_left he2 (Real.rpow_nonneg hN0.le _)
      _ = N ^ (-(10000000 : ℝ)) / 4 := by ring
  have herr : N ^ (-(90000000 : ℝ)) ≤ N ^ (-(10000000 : ℝ)) / 2 := by
    have h1 : N ^ (-(90000000 : ℝ)) = N ^ (-(10000000 : ℝ)) * N ^ (-(80000000 : ℝ)) := by
      rw [← Real.rpow_add hN0]; norm_num
    have h2 : N ^ (-(80000000 : ℝ)) ≤ N ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : N ^ (-(1 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one, inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
    have h0 : 0 ≤ N ^ (-(10000000 : ℝ)) := Real.rpow_nonneg hN0.le _
    rw [h1]
    nlinarith
  linarith

/-- `M ≤ h` when `M ≥ 1`, `M⁴ ≤ N` and `N^{1/3} ≤ h`. -/
private theorem screenBand_h_ge {M h : ℝ} {N : ℕ} (hM : 1 ≤ M) (hM4N : M ^ 4 ≤ (N : ℝ))
    (hh : (N : ℝ) ^ (1 / 3 : ℝ) ≤ h) : M ≤ h := by
  have hM0 : 0 ≤ M := by linarith
  have h3 : M ^ 3 ≤ (N : ℝ) := le_trans (pow_le_pow_right₀ hM (by norm_num)) hM4N
  have h1 : (M ^ 3) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  have h2 : (M ^ 3) ^ (1 / 3 : ℝ) = M := by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hM0 (by norm_num)
  linarith

end Constants

/-! ### One screening step at given statuses -/

section Core

/-- The screening step (46.4) of §46.1.2 at per-candidate statuses (probability laws with
`t ≥ 0`), for an input `U_k` and a signed level `ν = sg · l`, `|sg| ≤ 1`: the far-side absorption
is at most `2`, antitone in the cut, and
`F(t) ≤ (e^{εP}/q) (F(t - 2P_*) - F(t + 2P_*)) + N^{-9·10⁷}` whenever `k` lies below the cut and
every candidate `o` with `t ≤ sg · d(i, o) < t + P_* + 1` has the time-`T` clock status and lies
farther than `80 L_c + 1` from `k`, `i` and `j`. -/
private theorem screenBand_core {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ ε : ℝ, 0 < ε →
      ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ →
      ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N →
      ∀ (c₀ i j : Site N) (st : Site N → Measure (ℝ × ℝ)), (∀ z, IsProbabilityMeasure (st z)) →
      (∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) → ∀ (k : Site N) (sg : ℝ), |sg| ≤ 1 →
      (∀ t : ℝ, farAbsorb (stdExposed χ M D₁ D₂ Db cc N c₀ st) cc.E
          ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
          (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k t ≤ 2) ∧
      (∀ t t' : ℝ, t ≤ t' →
        farAbsorb (stdExposed χ M D₁ D₂ Db cc N c₀ st) cc.E
            ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
            (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k t' ≤
          farAbsorb (stdExposed χ M D₁ D₂ Db cc N c₀ st) cc.E
            ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
            (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k t) ∧
      ∀ t : ℝ, sg * (tileLevel (cellSide M) (candPeriod M) c₀ i k : ℝ) < t →
        (∀ o ∈ candSet N (candPeriod M) c₀, t ≤ sg * (torusDist i o : ℝ) →
          sg * (torusDist i o : ℝ) < t + candPeriod M + 1 →
          st o = clockStatus χ (shiftCut M) (markProb M) τ n T ∧
          80 * cellSide M + 1 < torusDist k o ∧ 80 * cellSide M + 1 < torusDist i o ∧
          80 * cellSide M + 1 < torusDist j o) →
        farAbsorb (stdExposed χ M D₁ D₂ Db cc N c₀ st) cc.E
            ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
            (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k t ≤
          ENNReal.ofReal (Real.exp (ε * transP M) /
              (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T)))) *
            (farAbsorb (stdExposed χ M D₁ D₂ Db cc N c₀ st) cc.E
                ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
                (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k
                (t - 2 * candPeriod M) -
              farAbsorb (stdExposed χ M D₁ D₂ Db cc N c₀ st) cc.E
                ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
                (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k
                (t + 2 * candPeriod M)) +
          ENNReal.ofReal ((N : ℝ) ^ (-(90000000 : ℝ))) := by
  obtain ⟨D₂₀, hbc⟩ := bond_current hK
  obtain ⟨hχ, hκ, hC₀, hC, hc, hD₁, hDb, -, -, -⟩ := hK
  refine ⟨max D₂₀ (2 * C₀ + 5), fun D₂ hD₂ ε hε CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hbc D₂ (le_of_max_le_left hD₂) (ε / 2) 1000000 90000003 (by positivity)
    (by norm_num) (by norm_num) CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hdom⟩ := exposed_dominated hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁
    (le_of_max_le_right hD₂) hDb
  obtain ⟨M₃, hpoly⟩ := screenBand_poly_exp ε 84050 2 hε
  obtain ⟨M₄, hcs⟩ := Filter.eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  refine ⟨max (max M₁ M₂) (max M₃ (max M₄ 2)), fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ i j st hstp
    hst0 k sg hsg => ?_⟩
  obtain ⟨⟨hM1', hM2⟩, hM3, hM4, hM5⟩ := by simpa only [max_le_iff] using hM
  obtain ⟨-, -, -, -, -, h26, -, hK9, -⟩ := hcs M hM4 Y hY1 hY2
  obtain ⟨hT0, hτ0, hτ1, hPL, hLc, -⟩ := screenBand_setting hM5 hCT hS hK9
  have hS' := hS
  obtain ⟨hadm, -, -, hN, -, -⟩ := hS'
  rw [← hN] at h26
  have hM0 : 0 < M := by linarith
  have hPs : candPeriod M = 100 * cellSide M := rfl
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN2 : (2 : ℝ) ≤ N := le_trans (by norm_num) h26
  have hσ0 : 0 < markProb M := Real.exp_pos _
  have hLcM : (cellSide M : ℝ) ≤ 2 * M := by
    have h1 : (cellSide M : ℝ) < M ^ (1 / 5 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le _)
    have h2 : M ^ (1 / 5 : ℝ) ≤ M := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    linarith
  -- the law
  have := hstp
  obtain ⟨-, hdomx⟩ := hdom M hM2 cc hadm N hPL c₀ st hstp
  have hμ2 : stdExposed χ M D₁ D₂ Db cc N c₀ st Set.univ ≤ 2 := by
    obtain ⟨ν, hνf, hν, hle⟩ := hdomx k
    refine (hle Set.univ).trans ?_
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := gaussianReal (0 : ℝ) (Real.toNNReal M⁻¹)), mul_one]
    exact hν.trans (by norm_num)
  have hstd : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw; infer_instance
  have hae : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, ∀ z, 0 ≤ w.2 z :=
    screenBand_ae_str (P := candPeriod M) c₀ M (markProb M) hσ0.le _ st hst0
  -- notation
  set μ := stdExposed χ M D₁ D₂ Db cc N c₀ st with hμ
  set δ : ℝ := (N : ℝ) ^ (-(1000000 : ℝ)) with hδdef
  set γ : Site N → ℝ := probeVec i j ((N : ℝ) ^ (-(2 : ℝ))) with hγdef
  set ν : Site N → ℝ := fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y with hνdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos hN0 _
  have hγ0 : ∀ z, 0 ≤ γ z := fun z => by
    simp only [hγdef, probeVec]
    split_ifs
    · exact (Real.rpow_pos_of_pos hN0 _).le
    · exact le_rfl
  have hγz : ∀ z, γ z ≠ 0 → z = i ∨ z = j := fun z h => by
    by_contra hcon
    simp [hγdef, probeVec, hcon] at h
  set V : Sample N → Site N → ℂ := fun w => scatResolvent (torusHam N w.1) (w.2 + γ) cc.E δ *ᵥ
    Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ) with hVdef
  set G : ℝ → Sample N → ℝ := fun s w => ∑ y ∈ Finset.univ.filter (fun y => s ≤ ν y),
    (δ + (w.2 + γ) y) * ‖V w y‖ ^ 2 with hGdef
  have hF : ∀ s, farAbsorb μ cc.E δ γ ν k s = ∫⁻ w, ENNReal.ofReal (G s w) ∂μ := fun s => rfl
  simp only [hF]
  -- measurability
  have hmV : ∀ x, Measurable fun w : Sample N => V w x := fun x =>
    screenBand_meas_vec γ cc.E δ k x
  have hmIm : ∀ x y, Measurable fun w : Sample N =>
      ENNReal.ofReal |(star (V w x) * V w y).im| := fun x y =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (Complex.measurable_im.comp
      ((continuous_star.measurable.comp (hmV x)).mul (hmV y))))
  have hmI : ∀ o, Measurable fun w : Sample N => ENNReal.ofReal (w.2 o * ‖V w o‖ ^ 2) := fun o =>
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply o).comp measurable_snd).mul
      ((hmV o).norm.pow_const 2))
  -- pointwise facts
  have hpos : ∀ w : Sample N, (∀ z, 0 ≤ w.2 z) → ∀ z, 0 ≤ (w.2 + γ) z := fun w hw z =>
    add_nonneg (hw z) (hγ0 z)
  have hG0 : ∀ s w, (∀ z, 0 ≤ w.2 z) → 0 ≤ G s w := fun s w hw =>
    Finset.sum_nonneg fun y _ => mul_nonneg (by linarith [hpos w hw y]) (sq_nonneg _)
  have hG1 : ∀ s w, (∀ z, 0 ≤ w.2 z) → G s w ≤ 1 := by
    intro s w hw
    refine le_trans ?_ (screenBand_absorb_le w.1 (w.2 + γ) (hpos w hw) cc.E hδ k)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
      mul_nonneg (by linarith [hpos w hw y]) (sq_nonneg _)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [add_comm δ]
  have hGmono : ∀ s s' w, s ≤ s' → (∀ z, 0 ≤ w.2 z) → G s' w ≤ G s w := by
    intro s s' w hss hw
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ =>
      mul_nonneg (by linarith [hpos w hw y]) (sq_nonneg _)
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    linarith
  have hF2 : ∀ s, ∫⁻ w, ENNReal.ofReal (G s w) ∂μ ≤ 2 := by
    intro s
    calc ∫⁻ w, ENNReal.ofReal (G s w) ∂μ ≤ ∫⁻ _, 1 ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with w hw
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hG1 s w hw)
      _ = μ Set.univ := lintegral_one
      _ ≤ 2 := hμ2
  have hFmono : ∀ s s', s ≤ s' →
      ∫⁻ w, ENNReal.ofReal (G s' w) ∂μ ≤ ∫⁻ w, ENNReal.ofReal (G s w) ∂μ := by
    intro s s' hss
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with w hw
    exact ENNReal.ofReal_le_ofReal (hGmono s s' w hss hw)
  refine ⟨hF2, hFmono, fun t hkt hcent => ?_⟩
  -- the directed steps
  set dir : Fin 2 → Site N := ![(1, 0), (0, 1)] with hdir_def
  have hdir : ∀ b, dir b = (1, 0) ∨ dir b = (0, 1) := by
    intro b; fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdir' : ∀ x b, x + dir b = x + (1, 0) ∨ x + dir b = x + (0, 1) := by
    intro x b
    rcases hdir b with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htc : ∀ z, torusDist z (tileCentre (cellSide M) (candPeriod M) c₀ z) ≤ 50 * cellSide M :=
    fun z => screenBand_tc_dist hLc c₀ z
  have hself : ∀ o ∈ candSet N (candPeriod M) c₀,
      tileCentre (cellSide M) (candPeriod M) c₀ o = o := fun o ho =>
    screenBand_tc_self hLc hPL ho
  set S := (candSet N (candPeriod M) c₀).filter (fun o => t ≤ sg * (torusDist i o : ℝ) ∧
    sg * (torusDist i o : ℝ) < t + candPeriod M + 1) with hSdef
  set I : Site N → ℝ≥0∞ := fun o => ∫⁻ w, ENNReal.ofReal (w.2 o * ‖V w o‖ ^ 2) ∂μ with hIdef
  set A' : ℝ := Real.exp (ε / 2 * transP M) / (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T)))
    with hA'
  set η : ℝ := (N : ℝ) ^ (-(90000003 : ℝ)) with hη
  set r : ℕ := 50 * cellSide M + 2 with hr
  -- step 1: the current identity, pointwise
  have hP4 : ∀ w : Sample N, (∀ z, 0 ≤ w.2 z) → G t w ≤ ∑ x, ∑ b : Fin 2,
      (if ¬((t ≤ ν x) ↔ (t ≤ ν (x + dir b))) then
        |(star (V w x) * V w (x + dir b)).im| else 0) := by
    intro w hw
    have hAu := screenBand_arg_resolvent w.1 (w.2 + γ) (hpos w hw) cc.E hδ
      (Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ))
    have hk' : ¬ (t ≤ ν k) := not_le.2 hkt
    have hφf : ∀ y, (((if t ≤ ν y then (1 : ℝ) else 0) : ℝ) : ℂ) *
        (Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ) : Site N → ℂ) y = 0 := by
      intro y
      by_cases hy : y = k
      · subst hy; simp [hk']
      · rw [Pi.single_eq_of_ne hy]; simp
    have hcur := screenBand_current w.1 (w.2 + γ) cc.E δ (V w) _ hAu _ hφf
    have hGeq : G t w = ∑ y, (if t ≤ ν y then (1 : ℝ) else 0) *
        (((w.2 + γ) y + δ) * ‖V w y‖ ^ 2) := by
      simp only [hGdef, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [hGeq, hcur]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Fin.sum_univ_two]
    exact add_le_add (screenBand_cross_le _ _ _) (screenBand_cross_le _ _ _)
  have hmT : ∀ x b, Measurable fun w : Sample N =>
      (if ¬((t ≤ ν x) ↔ (t ≤ ν (x + dir b))) then
        ENNReal.ofReal |(star (V w x) * V w (x + dir b)).im| else 0) := by
    intro x b
    by_cases hc : ¬((t ≤ ν x) ↔ (t ≤ ν (x + dir b)))
    · simp only [ite_eq_left hc]; exact hmIm _ _
    · simp only [ite_eq_right hc]; exact measurable_const
  have hint1 : ∫⁻ w, ENNReal.ofReal (G t w) ∂μ ≤ ∑ x, ∑ b : Fin 2,
      (if ¬((t ≤ ν x) ↔ (t ≤ ν (x + dir b))) then
        ∫⁻ w, ENNReal.ofReal |(star (V w x) * V w (x + dir b)).im| ∂μ else 0) := by
    calc ∫⁻ w, ENNReal.ofReal (G t w) ∂μ ≤ ∫⁻ w, ∑ x, ∑ b : Fin 2,
        (if ¬((t ≤ ν x) ↔ (t ≤ ν (x + dir b))) then
          ENNReal.ofReal |(star (V w x) * V w (x + dir b)).im| else 0) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with w hw
          refine (ENNReal.ofReal_le_ofReal (hP4 w hw)).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun b _ => by
            split_ifs <;> positivity)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => by split_ifs <;> positivity)]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
      _ = _ := by
          rw [lintegral_finsetSum _ fun x _ => Finset.measurable_sum _ fun b _ => hmT x b]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [lintegral_finsetSum _ fun b _ => hmT x b]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hc : ¬((t ≤ ν x) ↔ (t ≤ ν (x + dir b)))
          · simp only [ite_eq_left hc]
          · simp only [ite_eq_right hc, lintegral_zero]
  -- step 2: the far-side centre of a crossing bond
  have hgeo : ∀ x b, ¬((t ≤ ν x) ↔ (t ≤ ν (x + dir b))) →
      ∃ o ∈ S, torusDist o x ≤ r := by
    intro x b hcr
    have hxy := screenBand_dist_step x _ (hdir b)
    have hPs' : ((2 * (50 * cellSide M) + 1 : ℕ) : ℝ) = (candPeriod M : ℝ) + 1 := by
      rw [hPs]; push_cast; ring
    by_cases hx : t ≤ ν x
    · have hy : ν (x + dir b) < t := not_le.1 fun hy => hcr ⟨fun _ => hy, fun _ => hx⟩
      have hm := screenBand_far_mem (tileCentre (cellSide M) (candPeriod M) c₀) htc i hsg
        (z := x) (z' := x + dir b) (by rw [screenBand_dist_comm]; exact hxy) hx hy
      rw [hPs'] at hm
      refine ⟨tileCentre (cellSide M) (candPeriod M) c₀ x, Finset.mem_filter.2
        ⟨screenBand_tc_mem _ _ _ _, hm.1, by linarith [hm.2]⟩, ?_⟩
      have := htc x
      rw [screenBand_dist_comm]
      omega
    · have hy : t ≤ ν (x + dir b) := by
        by_contra hy
        exact hcr ⟨fun h => absurd h hx, fun h => absurd h hy⟩
      have hm := screenBand_far_mem (tileCentre (cellSide M) (candPeriod M) c₀) htc i hsg
        (z := x + dir b) (z' := x) hxy hy (not_le.1 hx)
      rw [hPs'] at hm
      refine ⟨tileCentre (cellSide M) (candPeriod M) c₀ (x + dir b), Finset.mem_filter.2
        ⟨screenBand_tc_mem _ _ _ _, hm.1, by linarith [hm.2]⟩, ?_⟩
      have h1 := htc (x + dir b)
      have h2 := screenBand_dist_triangle (tileCentre (cellSide M) (candPeriod M) c₀ (x + dir b))
        (x + dir b) x
      rw [screenBand_dist_comm (tileCentre (cellSide M) (candPeriod M) c₀ (x + dir b))
        (x + dir b)] at h2
      omega
  -- step 3: (39.13) on each crossing bond
  have hcross : ∀ x b, ¬((t ≤ ν x) ↔ (t ≤ ν (x + dir b))) →
      ∫⁻ w, ENNReal.ofReal |(star (V w x) * V w (x + dir b)).im| ∂μ ≤
        ENNReal.ofReal A' * (∑ o ∈ S, (if torusDist x o ≤ r then I o else 0)) +
          ENNReal.ofReal η := by
    intro x b hcr
    obtain ⟨o, hoS, hox⟩ := hgeo x b hcr
    have hoS' := Finset.mem_filter.1 hoS
    obtain ⟨hsto, hko, hio, hjo⟩ := hcent o hoS'.1 hoS'.2.1 hoS'.2.2
    have hne : tileCentre (cellSide M) (candPeriod M) c₀ x ≠
        tileCentre (cellSide M) (candPeriod M) c₀ (x + dir b) := by
      intro he
      apply hcr
      have : ν x = ν (x + dir b) := by
        simp only [hνdef, tileLevel, he]
      rw [this]
    have hQ := screenBand_bnd_far hPs hLc hPL c₀ x (dir b) (hdir b) hne
    have hkγ : ∀ z, k = z ∨ γ z ≠ 0 → 80 * cellSide M + 1 < torusDist z o := by
      rintro z (rfl | hz)
      · exact hko
      · rcases hγz z hz with rfl | rfl
        · exact hio
        · exact hjo
    have hb := hM₁ M hM1' Y hY1 hY2 cc τ T n N hS c₀ st hstp hst0 o hoS'.1 hsto x (x + dir b)
      (hdir' x b) (by omega) hQ k γ 0 hγ0 hkγ (Or.inl rfl)
    simp only [add_zero] at hb
    refine hb.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le) le_rfl)
    have hox' : torusDist x o ≤ r := by rw [screenBand_dist_comm]; exact hox
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun o' => if torusDist x o' ≤ r then I o' else 0) (fun _ _ => zero_le) hoS)
    rw [ite_eq_left hox']
  -- step 4: the centres between the cuts carry the absorption between `t - 2P_*` and `t + 2P_*`
  have hP5 : (∑ o ∈ S, I o) + ∫⁻ w, ENNReal.ofReal (G (t + 2 * candPeriod M) w) ∂μ ≤
      ∫⁻ w, ENNReal.ofReal (G (t - 2 * candPeriod M) w) ∂μ := by
    have hPs1 : (1 : ℝ) ≤ candPeriod M := by
      have : 1 ≤ candPeriod M := by rw [hPs]; omega
      exact_mod_cast this
    have hSD : S ⊆ Finset.univ.filter (fun y => t - 2 * candPeriod M ≤ ν y) \
        Finset.univ.filter (fun y => t + 2 * candPeriod M ≤ ν y) := by
      intro o ho
      have ho' := Finset.mem_filter.1 ho
      have hνo : ν o = sg * (torusDist i o : ℝ) := by
        change sg * (torusDist i (tileCentre (cellSide M) (candPeriod M) c₀ o) : ℝ) = _
        rw [hself o ho'.1]
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      rw [hνo]
      constructor <;> linarith [ho'.2.1, ho'.2.2]
    have hsub : Finset.univ.filter (fun y => t + 2 * candPeriod M ≤ ν y) ⊆
        Finset.univ.filter (fun y => t - 2 * candPeriod M ≤ ν y) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      linarith
    have hIsum : ∑ o ∈ S, I o = ∫⁻ w, ∑ o ∈ S, ENNReal.ofReal (w.2 o * ‖V w o‖ ^ 2) ∂μ :=
      (lintegral_finsetSum _ fun o _ => hmI o).symm
    rw [hIsum]
    refine (le_lintegral_add _ _).trans (lintegral_mono_ae ?_)
    filter_upwards [hae] with w hw
    rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => mul_nonneg (hw o) (sq_nonneg _)),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun o _ => mul_nonneg (hw o) (sq_nonneg _))
        (hG0 _ w hw)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hf0 : ∀ y, 0 ≤ (δ + (w.2 + γ) y) * ‖V w y‖ ^ 2 := fun y =>
      mul_nonneg (by linarith [hpos w hw y]) (sq_nonneg _)
    have h1 : ∑ o ∈ S, w.2 o * ‖V w o‖ ^ 2 ≤ ∑ o ∈ S, (δ + (w.2 + γ) o) * ‖V w o‖ ^ 2 :=
      Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_right
        (by simp only [Pi.add_apply]; linarith [hγ0 o]) (sq_nonneg _)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hSD (fun y _ _ => hf0 y)
    have h3 := Finset.sum_sdiff hsub (f := fun y => (δ + (w.2 + γ) y) * ‖V w y‖ ^ 2)
    simp only [hGdef]
    linarith
  -- step 5: each centre receives at most `2 (2r + 1)²` bonds
  have hball : ∀ o, ∑ x, (if torusDist x o ≤ r then I o else 0) ≤
      (((2 * r + 1) ^ 2 : ℕ) : ℝ≥0∞) * I o := by
    intro o
    have e : ∀ x, (if torusDist x o ≤ r then I o else 0) =
        (if torusDist x o ≤ r then (1 : ℝ≥0∞) else 0) * I o := fun x => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_mul, Finset.sum_boole]
    gcongr
    exact_mod_cast screenBand_ball_card o r
  have hsumS : ∑ x, ∑ b : Fin 2, (if ¬((t ≤ ν x) ↔ (t ≤ ν (x + dir b))) then
        ∫⁻ w, ENNReal.ofReal |(star (V w x) * V w (x + dir b)).im| ∂μ else 0) ≤
      ENNReal.ofReal A' * (2 * (((2 * r + 1) ^ 2 : ℕ) : ℝ≥0∞)) * (∑ o ∈ S, I o) +
        ((N * N : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal η) := by
    calc _ ≤ ∑ x, ∑ b : Fin 2, (ENNReal.ofReal A' *
          (∑ o ∈ S, (if torusDist x o ≤ r then I o else 0)) + ENNReal.ofReal η) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b _ => ?_
          by_cases hc : ¬((t ≤ ν x) ↔ (t ≤ ν (x + dir b)))
          · rw [ite_eq_left hc]; exact hcross x b hc
          · rw [ite_eq_right hc]; exact zero_le
      _ = ENNReal.ofReal A' * (2 * ∑ o ∈ S, ∑ x, (if torusDist x o ≤ r then I o else 0)) +
          ((N * N : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal η) := by
          have hc : ∑ x : Site N, ∑ o ∈ S, (if torusDist x o ≤ r then I o else 0) =
              ∑ o ∈ S, ∑ x, (if torusDist x o ≤ r then I o else 0) := Finset.sum_comm
          have hη' : ∑ _x : Site N, ENNReal.ofReal η =
              ((N * N : ℕ) : ℝ≥0∞) * ENNReal.ofReal η := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          simp only [Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.mul_sum, hc, hη']
          ring
      _ ≤ ENNReal.ofReal A' * (2 * ∑ o ∈ S, (((2 * r + 1) ^ 2 : ℕ) : ℝ≥0∞) * I o) +
          ((N * N : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal η) := by
          gcongr with o ho
          exact hball o
      _ = _ := by rw [← Finset.mul_sum]; ring
  -- step 6: the constants
  have hfin : ∫⁻ w, ENNReal.ofReal (G (t + 2 * candPeriod M) w) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofNat_ne_top (hF2 _)
  have hSle := ENNReal.le_sub_of_add_le_right hfin hP5
  have hq : 0 ≤ markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T)) := by
    have : 0 ≤ (1 - τ) * Real.exp (-T) := mul_nonneg (by linarith) (Real.exp_pos _).le
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hC : ENNReal.ofReal A' * (2 * (((2 * r + 1) ^ 2 : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal (Real.exp (ε * transP M) /
        (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T)))) := by
    have hA'0 : 0 ≤ A' := div_nonneg (Real.exp_pos _).le hq
    have h2C : (2 * (((2 * r + 1) ^ 2 : ℕ) : ℝ≥0∞)) =
        ENNReal.ofReal (2 * (((2 * r + 1) ^ 2 : ℕ) : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; norm_num
    rw [h2C, ← ENNReal.ofReal_mul hA'0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hCM : 2 * (((2 * r + 1) ^ 2 : ℕ) : ℝ) ≤ 84050 * M ^ 2 := by
      rw [hr]; push_cast
      have hL1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hLc
      nlinarith
    have hp := hpoly M hM3
    rw [hA', div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hq
    calc Real.exp (ε / 2 * transP M) * (2 * (((2 * r + 1) ^ 2 : ℕ) : ℝ)) ≤
        Real.exp (ε / 2 * transP M) * Real.exp (ε * transP M / 2) := by gcongr; linarith
      _ = Real.exp (ε * transP M) := by rw [← Real.exp_add]; congr 1; ring
  have herr : ((N * N : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal η) ≤
      ENNReal.ofReal ((N : ℝ) ^ (-(90000000 : ℝ))) := by
    have hη0 : 0 ≤ η := Real.rpow_nonneg hN0.le _
    have e0 : ((N * N : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal η) =
        ENNReal.ofReal (((N * N : ℕ) : ℝ) * (2 * η)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [e0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : η = (N : ℝ) ^ (-(90000000 : ℝ)) * ((N : ℝ) ^ 3)⁻¹ := by
      rw [hη, ← Real.rpow_natCast, ← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]
      norm_num
    rw [e1]
    push_cast
    have hX : 0 ≤ (N : ℝ) ^ (-(90000000 : ℝ)) := Real.rpow_nonneg hN0.le _
    have e2 : (N : ℝ) * N * (2 * ((N : ℝ) ^ (-(90000000 : ℝ)) * ((N : ℝ) ^ 3)⁻¹)) =
        (N : ℝ) ^ (-(90000000 : ℝ)) * (2 / N) := by
      field_simp
    rw [e2]
    have : 2 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact hN2
    nlinarith
  calc ∫⁻ w, ENNReal.ofReal (G t w) ∂μ ≤ _ := hint1
    _ ≤ _ := hsumS
    _ ≤ _ := add_le_add (mul_le_mul' hC hSle) herr

end Core

/-- (46.4), first line, at the start of the passes:
`F(t) ≤ A_M (F(t - p₀) - F(t + p₀)) + N^{-9·10⁵ B}`, `A_M = e^{εP}/q`, `p₀ = 2P_*`, for the
inputs in `X` with `ν = l`, `2.1h ≤ t ≤ 3.9h`, and for `j` with `ν = -l`, `-3.9h ≤ t ≤ -2.1h`,
`δ = N^{-10⁴B}`. -/
theorem screen_step {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ ε : ℝ, 0 < ε →
      ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ →
      ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j →
      ∀ h : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) ≤ h → h ≤ N / 10 ^ 4 → 10 * h ≤ torusDist i j →
      ∀ P' ⊆ candSet N (candPeriod M) c₀ ∩ maxBall i h,
      ∀ (k : Site N) (sg t : ℝ), (k ∈ insert i P' ∧ sg = 1 ∧ 2.1 * h ≤ t ∧ t ≤ 3.9 * h) ∨
          (k = j ∧ sg = -1 ∧ -(3.9 * h) ≤ t ∧ t ≤ -(2.1 * h)) →
        farAbsorb (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h))
            cc.E ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
            (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k t ≤
          ENNReal.ofReal (Real.exp (ε * transP M) /
              (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T)))) *
            (farAbsorb (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h))
                cc.E ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
                (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k
                (t - 2 * candPeriod M) -
              farAbsorb (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h))
                cc.E ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
                (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k
                (t + 2 * candPeriod M)) +
          ENNReal.ofReal ((N : ℝ) ^ (-(90000000 : ℝ))) := by
  obtain ⟨D₂₀, hcore⟩ := screenBand_core hK
  obtain ⟨hχ, -, -, -, -, -, -, -, -, -⟩ := hK
  refine ⟨D₂₀, fun D₂ hD₂ ε hε CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hcore D₂ hD₂ ε hε CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hcs⟩ := Filter.eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  obtain ⟨M₃, hbig⟩ := screenBand_big
  refine ⟨max (max M₁ M₂) (max M₃ 2), fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ i j _ h hh1 _ hij
    P' hP' k sg t hcase => ?_⟩
  obtain ⟨⟨hM1, hM2⟩, hM3, hM4⟩ := by simpa only [max_le_iff] using hM
  obtain ⟨-, -, -, -, hM4N, -, -, hK9, -⟩ := hcs M hM2 Y hY1 hY2
  obtain ⟨hT0, hτ0, hτ1, -, hLc, hn⟩ := screenBand_setting hM4 hCT hS hK9
  have hS' := hS
  obtain ⟨-, -, -, hN, -, -⟩ := hS'
  rw [← hN] at hM4N
  have hM0 : 0 < M := by linarith
  have hhL : (10 : ℝ) ^ 6 * cellSide M ≤ h :=
    (hbig M hM3).trans (screenBand_h_ge (by linarith) hM4N hh1)
  have hL1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hLc
  have hPs : ((candPeriod M : ℕ) : ℝ) = 100 * cellSide M := by
    simp only [candPeriod]; push_cast; ring
  have hstp : ∀ z, IsProbabilityMeasure
      (maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) z) := fun z =>
    (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ ∅ le_rfl z).1
  have hst0 : ∀ z, ∀ᵐ p ∂maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) z,
      0 ≤ p.1 := fun z =>
    (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ ∅ le_rfl z).2
  have hmask : ∀ o ∈ candSet N (candPeriod M) c₀, 2 * h ≤ torusDist i o →
      (torusDist i o : ℝ) ≤ 4 * h →
      maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) o =
        clockStatus χ (shiftCut M) (markProb M) τ n T := by
    intro o ho h1 h2
    have hmem : o ∈ P' ∪ annulus (candPeriod M) c₀ i h :=
      Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ho, h1, h2⟩)
    simp [maskStatus, stageStatus, hmem]
  have hsg : |sg| ≤ 1 := by
    rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num
  obtain ⟨-, -, hstep⟩ := hM₁ M hM1 Y hY1 hY2 cc τ T n N hS c₀ i j _ hstp hst0 k sg hsg
  have hPs' : (candPeriod M : ℝ) + 1 ≤ h / 100 := by rw [hPs]; linarith
  rcases hcase with ⟨hk, rfl, ht1, ht2⟩ | ⟨rfl, rfl, ht1, ht2⟩
  · norm_num at ht1 ht2
    have hik : (torusDist i k : ℝ) ≤ h := by
      rcases Finset.mem_insert.1 hk with rfl | hk
      · simp [torusDist, cyclicDist]; linarith [(Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 3 : ℝ))]
      · exact (Finset.mem_filter.1 (Finset.mem_inter.1 (hP' hk)).2).2
    have hv := screenBand_validX (P := candPeriod M) rfl hLc hhL c₀ hij hik (t := t)
      (by linarith) (u := 4 * h) (by linarith) le_rfl
    refine hstep t hv.1 fun o ho h1 h2 => ?_
    obtain ⟨hio1, hio2, hfar⟩ := hv.2 o h1 h2
    exact ⟨hmask o ho hio1 hio2.le, hfar⟩
  · norm_num at ht1 ht2
    have hv := screenBand_validJ (P := candPeriod M) rfl hLc hhL c₀ hij (t := t)
      (by linarith) (by linarith)
    refine hstep t hv.1 fun o ho h1 h2 => ?_
    obtain ⟨hio1, hio2, hfar⟩ := hv.2 o h1 h2
    exact ⟨hmask o ho hio1 hio2, hfar⟩

/-- The band traversal after (46.4): mean absorption at most `N^{-10⁵B}` at the cut
`l = 2.75h` from `X` and `l = 3.25h` from `j` at the start, and at `l ≥ 2.9h` from `X` at every
deterministic time `s ∈ [0, s_*]` of the outer clock. -/
theorem screen_band {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN →
      0 < cκ → 0 < Cκ → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y →
      Y ≤ Cκ * Real.log M → ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N → ∀ c₀ i j : Site N,
      probeFree (cellSide M) (candPeriod M) c₀ i j →
      ∀ h : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) ≤ h → h ≤ N / 10 ^ 4 → 10 * h ≤ torusDist i j →
      ∀ P' ⊆ candSet N (candPeriod M) c₀ ∩ maxBall i h,
        (∀ k ∈ insert i P',
          farAbsorb (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h))
              cc.E ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
              (fun y => tileLevel (cellSide M) (candPeriod M) c₀ i y) k (2.75 * h) ≤
            ENNReal.ofReal ((N : ℝ) ^ (-(10000000 : ℝ)))) ∧
        farAbsorb (maskLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulus (candPeriod M) c₀ i h))
            cc.E ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
            (fun y => -(tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) j (-(3.25 * h)) ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(10000000 : ℝ))) ∧
        ∀ s ∈ Set.Icc 0 (passTime M CT CN (trialMass M / Y)), ∀ k ∈ insert i P',
          farAbsorb (stageLaw χ M D₁ D₂ Db cc N c₀ τ T n (P' ∪ annulusIn (candPeriod M) c₀ i h)
              (annulusOut (candPeriod M) c₀ i h) s)
              cc.E ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
              (fun y => tileLevel (cellSide M) (candPeriod M) c₀ i y) k (2.9 * h) ≤
            ENNReal.ofReal ((N : ℝ) ^ (-(10000000 : ℝ))) := by
  obtain ⟨D₂₀, hcore⟩ := screenBand_core hK
  obtain ⟨hχ, -, -, -, -, -, -, -, -, -⟩ := hK
  refine ⟨D₂₀, fun D₂ hD₂ CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hcore D₂ hD₂ (1 / 2) (by norm_num) CT CN cκ Cκ hCT hCN hcκ hCκ
  obtain ⟨M₂, hcs⟩ := Filter.eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  obtain ⟨M₃, hbig⟩ := screenBand_big
  obtain ⟨M₄, hpoly⟩ := screenBand_poly_exp 1 (2 * 10 ^ 8) 3 one_pos
  refine ⟨max (max M₁ M₂) (max M₃ (max M₄ 2)), fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ i j _ h hh1
    _ hij P' hP' => ?_⟩
  obtain ⟨⟨hM1, hM2⟩, hM3, hM4, hM5⟩ := by simpa only [max_le_iff] using hM
  obtain ⟨-, -, hrow3, -, hM4N, h26, hlogN, hK9, -⟩ := hcs M hM2 Y hY1 hY2
  obtain ⟨hT0, hτ0, hτ1, -, hLc, hn⟩ := screenBand_setting hM5 hCT hS hK9
  have hS' := hS
  obtain ⟨-, -, -, hN, hT, -⟩ := hS'
  rw [← hN] at hM4N h26 hlogN hrow3
  rw [← hT] at hrow3
  have hM0 : 0 < M := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN2 : (2 : ℝ) ≤ N := le_trans (by norm_num) h26
  have hhL : (10 : ℝ) ^ 6 * cellSide M ≤ h :=
    (hbig M hM3).trans (screenBand_h_ge (by linarith) hM4N hh1)
  have hL1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hLc
  have hPs : ((candPeriod M : ℕ) : ℝ) = 100 * cellSide M := by
    simp only [candPeriod]; push_cast; ring
  have hPs0 : (0 : ℝ) < candPeriod M := by rw [hPs]; linarith
  have hPs' : (candPeriod M : ℝ) + 1 ≤ h / 100 := by rw [hPs]; linarith
  have hh0 : 0 < h := by linarith
  -- the constants of the band
  set q : ℝ := markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T)) with hq
  set A : ℝ := Real.exp (1 / 2 * transP M) / q with hA
  have hP0 : 0 ≤ transP M := by rw [transP_eq_rpow hM0]; exact Real.rpow_nonneg hM0.le _
  have hqlo : Real.exp (-(2 * transP M) - T) ≤ q := by
    have h1 : Real.exp (-T) ≤ τ + (1 - τ) * Real.exp (-T) := by
      have : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    have h2 : markProb M ^ 2 = Real.exp (-(2 * transP M)) := by
      rw [markProb, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hq, h2, Real.exp_sub]
    rw [Real.exp_neg T, ← div_eq_mul_inv] at h1 ⊢
    have h3 : 0 < Real.exp (-(2 * transP M)) := Real.exp_pos _
    calc Real.exp (-(2 * transP M)) / Real.exp T =
        Real.exp (-(2 * transP M)) * (1 / Real.exp T) := by ring
      _ ≤ Real.exp (-(2 * transP M)) * (τ + (1 - τ) * (1 / Real.exp T)) := by
          gcongr; simpa [div_eq_mul_inv] using h1
      _ = _ := by ring
  have hq0 : 0 < q := lt_of_lt_of_le (Real.exp_pos _) hqlo
  have hA0 : 0 ≤ A := div_nonneg (Real.exp_pos _).le hq0.le
  have hAup : A ≤ Real.exp (5 / 2 * transP M + T) := by
    rw [hA, div_le_iff₀ hq0]
    calc Real.exp (1 / 2 * transP M) =
        Real.exp (5 / 2 * transP M + T) * Real.exp (-(2 * transP M) - T) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (5 / 2 * transP M + T) * q := by gcongr
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hhexp : Real.exp (T + 3 * transP M) ≤ h := by
    refine le_trans ?_ hh1
    rw [Real.rpow_def_of_pos hN0]
    exact Real.exp_le_exp.2 (by linarith)
  set m : ℕ := ⌊13 / 20 * h / (4 * (candPeriod M : ℝ))⌋₊ with hm
  have hm1 : 4 * (m : ℝ) * candPeriod M ≤ 13 / 20 * h := by
    have := Nat.floor_le (show 0 ≤ 13 / 20 * h / (4 * (candPeriod M : ℝ)) by positivity)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hm2 : h / (8 * (candPeriod M : ℝ)) ≤ m := by
    have h1 := Nat.lt_floor_add_one (13 / 20 * h / (4 * (candPeriod M : ℝ)))
    have h2 : h / (8 * (candPeriod M : ℝ)) + 1 ≤ 13 / 20 * h / (4 * (candPeriod M : ℝ)) := by
      rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hnum := screenBand_band_num (m := m) hA0 hAup (by linarith) hhexp hm2 hPs0
    (by rw [hPs]; linarith [hbig M hM3]) (hpoly M hM4) hlogN hM5 hN2
  clear_value m q A
  -- the band traversal at given statuses
  have hband : ∀ (st : Site N → Measure (ℝ × ℝ)), (∀ z, IsProbabilityMeasure (st z)) →
      (∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) → ∀ (k : Site N) (sg t₀ : ℝ), |sg| ≤ 1 →
      (∀ t : ℝ, t₀ ≤ t → t ≤ t₀ + 13 / 20 * h →
        sg * (tileLevel (cellSide M) (candPeriod M) c₀ i k : ℝ) < t ∧
        ∀ o ∈ candSet N (candPeriod M) c₀, t ≤ sg * (torusDist i o : ℝ) →
          sg * (torusDist i o : ℝ) < t + candPeriod M + 1 →
          st o = clockStatus χ (shiftCut M) (markProb M) τ n T ∧
          80 * cellSide M + 1 < torusDist k o ∧ 80 * cellSide M + 1 < torusDist i o ∧
          80 * cellSide M + 1 < torusDist j o) →
      ∀ cut : ℝ, t₀ + 13 / 20 * h ≤ cut →
        farAbsorb (stdExposed χ M D₁ D₂ Db cc N c₀ st) cc.E
            ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
            (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k cut ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(10000000 : ℝ))) := by
    intro st hstp hst0 k sg t₀ hsg hvalid cut hcut
    obtain ⟨hF2, hmono, hstep⟩ := hM₁ M hM1 Y hY1 hY2 cc τ T n N hS c₀ i j st hstp hst0 k sg hsg
    set Fv := farAbsorb (stdExposed χ M D₁ D₂ Db cc N c₀ st) cc.E
      ((N : ℝ) ^ (-(1000000 : ℝ))) (probeVec i j ((N : ℝ) ^ (-(2 : ℝ))))
      (fun y => sg * tileLevel (cellSide M) (candPeriod M) c₀ i y) k with hFv
    have hfin : ∀ s, Fv s ≠ ⊤ := fun s => ne_top_of_le_ne_top ENNReal.ofNat_ne_top (hF2 s)
    set f : ℕ → ℝ := fun r => (Fv (t₀ + 4 * (r : ℝ) * candPeriod M)).toReal with hf
    have he0 : 0 ≤ (N : ℝ) ^ (-(90000000 : ℝ)) := Real.rpow_nonneg hN0.le _
    have hrec : ∀ r < m, f (r + 1) ≤ A * (f r - f (r + 1)) + (N : ℝ) ^ (-(90000000 : ℝ)) := by
      intro r hr
      have hr' : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hr
      have ht1 : t₀ ≤ t₀ + (4 * (r : ℝ) + 2) * candPeriod M := by
        have : (0 : ℝ) ≤ (4 * (r : ℝ) + 2) * candPeriod M := by positivity
        linarith
      have ht2 : t₀ + (4 * (r : ℝ) + 2) * candPeriod M ≤ t₀ + 13 / 20 * h := by
        have : (4 * (r : ℝ) + 2) * candPeriod M ≤ 4 * (m : ℝ) * candPeriod M := by
          push_cast at hr'
          have := mul_le_mul_of_nonneg_right hr' hPs0.le
          linarith
        linarith
      obtain ⟨hk, hc⟩ := hvalid _ ht1 ht2
      have hs := hstep _ hk hc
      have e1 : t₀ + (4 * (r : ℝ) + 2) * candPeriod M - 2 * candPeriod M =
          t₀ + 4 * (r : ℝ) * candPeriod M := by ring
      have e2 : t₀ + (4 * (r : ℝ) + 2) * candPeriod M + 2 * candPeriod M =
          t₀ + 4 * ((r + 1 : ℕ) : ℝ) * candPeriod M := by push_cast; ring
      rw [e1, e2, ← hq, ← hA] at hs
      have hm1' : Fv (t₀ + 4 * ((r + 1 : ℕ) : ℝ) * candPeriod M) ≤
          Fv (t₀ + (4 * (r : ℝ) + 2) * candPeriod M) := hmono _ _ (by push_cast; linarith)
      have hm2' : Fv (t₀ + 4 * ((r + 1 : ℕ) : ℝ) * candPeriod M) ≤
          Fv (t₀ + 4 * (r : ℝ) * candPeriod M) := hmono _ _ (by push_cast; linarith)
      have hrhs : ENNReal.ofReal A * (Fv (t₀ + 4 * (r : ℝ) * candPeriod M) -
          Fv (t₀ + 4 * ((r + 1 : ℕ) : ℝ) * candPeriod M)) +
          ENNReal.ofReal ((N : ℝ) ^ (-(90000000 : ℝ))) ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top (hfin _) tsub_le_self), ENNReal.ofReal_ne_top⟩
      have h1 := ENNReal.toReal_mono hrhs (hm1'.trans hs)
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top (hfin _) tsub_le_self)) ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0, ENNReal.toReal_sub_of_le hm2' (hfin _),
        ENNReal.toReal_ofReal he0] at h1
      exact h1
    have hiter := screenBand_iter f hA0 he0 m hrec
    have hf0 : f 0 ≤ 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofNat_ne_top
        (hF2 (t₀ + 4 * ((0 : ℕ) : ℝ) * candPeriod M))
      rw [ENNReal.toReal_ofNat] at h1
      exact h1
    have hf00 : 0 ≤ f 0 := ENNReal.toReal_nonneg
    have hρ : 0 ≤ (A / (1 + A)) ^ m := pow_nonneg (div_nonneg hA0 (by linarith)) m
    have hfm : f m ≤ (N : ℝ) ^ (-(10000000 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hf0 hρ
      linarith
    calc Fv cut ≤ Fv (t₀ + 4 * (m : ℝ) * candPeriod M) := hmono _ _ (by linarith)
      _ = ENNReal.ofReal (f m) := (ENNReal.ofReal_toReal (hfin _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hfm
  -- the statuses
  have hmaskp : ∀ z, IsProbabilityMeasure
      (maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) z) := fun z =>
    (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ ∅ le_rfl z).1
  have hmask0 : ∀ z, ∀ᵐ p ∂maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) z,
      0 ≤ p.1 := fun z =>
    (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ ∅ le_rfl z).2
  have hmask : ∀ o ∈ candSet N (candPeriod M) c₀, 2 * h ≤ torusDist i o →
      (torusDist i o : ℝ) ≤ 4 * h →
      maskStatus χ M τ T n (P' ∪ annulus (candPeriod M) c₀ i h) o =
        clockStatus χ (shiftCut M) (markProb M) τ n T := by
    intro o ho h1 h2
    have hmem : o ∈ P' ∪ annulus (candPeriod M) c₀ i h :=
      Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ho, h1, h2⟩)
    simp [maskStatus, stageStatus, hmem]
  have hik : ∀ k ∈ insert i P', (torusDist i k : ℝ) ≤ h := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simp [torusDist, cyclicDist]; linarith
    · exact (Finset.mem_filter.1 (Finset.mem_inter.1 (hP' hk)).2).2
  have hone : (fun y => (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) =
      fun y => 1 * (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ) := by
    funext y; ring
  refine ⟨fun k hk => ?_, ?_, fun s hs k hk => ?_⟩
  · -- the cut `2.75h` from an input at the start
    rw [hone]
    refine hband _ hmaskp hmask0 k 1 (21 / 10 * h) (by norm_num) (fun t ht1 ht2 => ?_) _
      (by norm_num; linarith)
    have hv := screenBand_validX (P := candPeriod M) rfl hLc hhL c₀ hij (hik k hk) (t := t)
      ht1 (u := 4 * h) (by linarith) le_rfl
    refine ⟨hv.1, fun o ho h1 h2 => ?_⟩
    obtain ⟨hio1, hio2, hfar⟩ := hv.2 o h1 h2
    exact ⟨hmask o ho hio1 hio2.le, hfar⟩
  · -- the cut `3.25h` from `j` at the start
    have hneg : (fun y => -(tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ)) =
        fun y => -1 * (tileLevel (cellSide M) (candPeriod M) c₀ i y : ℝ) := by
      funext y; ring
    rw [hneg]
    refine hband _ hmaskp hmask0 j (-1) (-(39 / 10 * h)) (by norm_num) (fun t ht1 ht2 => ?_) _
      (by norm_num; linarith)
    have hv := screenBand_validJ (P := candPeriod M) rfl hLc hhL c₀ hij (t := t) ht1
      (by linarith)
    refine ⟨hv.1, fun o ho h1 h2 => ?_⟩
    obtain ⟨hio1, hio2, hfar⟩ := hv.2 o h1 h2
    exact ⟨hmask o ho hio1 hio2, hfar⟩
  · -- the cut `2.9h` from an input during the outer clock
    have hs0 : 0 ≤ s := hs.1
    have hstp : ∀ z, IsProbabilityMeasure (stageStatus χ M τ T n
        (P' ∪ annulusIn (candPeriod M) c₀ i h) (annulusOut (candPeriod M) c₀ i h) s z) :=
      fun z => (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ _ hs0 z).1
    have hst0 : ∀ z, ∀ᵐ p ∂stageStatus χ M τ T n (P' ∪ annulusIn (candPeriod M) c₀ i h)
        (annulusOut (candPeriod M) c₀ i h) s z, 0 ≤ p.1 :=
      fun z => (stageStatus_prob hχ hM0 hτ0 hτ1 hn hT0 _ _ hs0 z).2
    rw [hone]
    refine hband _ hstp hst0 k 1 (21 / 10 * h) (by norm_num) (fun t ht1 ht2 => ?_) _
      (by norm_num; linarith)
    have hv := screenBand_validX (P := candPeriod M) rfl hLc hhL c₀ hij (hik k hk) (t := t)
      ht1 (u := 3 * h) (by linarith) (by linarith)
    refine ⟨hv.1, fun o ho h1 h2 => ?_⟩
    obtain ⟨hio1, hio2, hfar⟩ := hv.2 o h1 h2
    have hmem : o ∈ P' ∪ annulusIn (candPeriod M) c₀ i h :=
      Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨ho, hio1, by linarith⟩, hio2⟩)
    refine ⟨?_, hfar⟩
    simp [stageStatus, hmem]

end Anderson2D.Comparison
