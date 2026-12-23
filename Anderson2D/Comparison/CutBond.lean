module

public import Anderson2D.Comparison.MaskLaw
public import Anderson2D.Sampling.Insertion
public import Anderson2D.Sampling.EightSite
public import Anderson2D.Sampling.SpecAvg

/-!
# The current across a bond near a tested centre, §46.1.2

The bound (39.13) in the general form of §46.1.2: per-candidate statuses, the tested centre at
the clock status of time `T`, damping `δ = N^{-C_δ}`, error `N^{-κ_e}`, also with unit damping
on the eight sites of the bond.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-! ### The torus Hamiltonian and the resolvent -/

section Resolvent

variable {N : ℕ} [NeZero N]

/-- The real hopping matrix of the torus is symmetric. -/
private theorem cutBond_hop_transpose :
    ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian `Ĥ = Adj + diag(v)` is symmetric. -/
private theorem cutBond_ham_transpose (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam N v := by
  simp only [torusHam, Matrix.transpose_add, cutBond_hop_transpose, Matrix.diagonal_transpose]


/-- The imaginary part of the quadratic form of `Ĥ − E − iD − iξ` with `Ĥ` real symmetric:
`Im ⟨u, A u⟩ = −Σ_k (a_k + ξ) |u_k|²`. -/
private theorem cutBond_im_quad {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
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

/-- The total absorption of the response to the column `√a_j e_j` is at most one:
`Σ_x (a_x + δ) |v_x|² = Im(√a_j v_j) ≤ 1` (§39.3.4). -/
private theorem cutBond_absorb_le (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (j : Site N) :
    ∑ x, (a x + δ) *
      ‖(scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ)) x‖ ^ 2 ≤ 1 := by
  set u := scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ) with hu
  have hU := scatArg_isUnit (cutBond_ham_transpose v) ha E hδ
  have hAu : scatArg (torusHam N v) a E δ *ᵥ u = Pi.single j (Real.sqrt (a j) : ℂ) := by
    rw [hu, scatResolvent_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU,
      Matrix.one_mulVec]
  have h := cutBond_im_quad (cutBond_ham_transpose v) a E δ u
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


end Resolvent

/-! ### Distances on the torus -/

section TorusGeom

/-- The value of `-a`: `0` at `a = 0`, `L - a.val` otherwise. -/
private theorem cutBond_neg_val {L : ℕ} [NeZero L] (a : ZMod L) :
    (a.val = 0 ∧ (-a).val = 0) ∨ (0 < a.val ∧ (-a).val = L - a.val) := by
  rw [ZMod.neg_val]
  by_cases h : a = 0
  · left; simp [h]
  · right
    simp only [h, ite_false]
    exact ⟨Nat.pos_of_ne_zero (fun h' => h ((ZMod.val_eq_zero a).1 h')), trivial⟩

/-- The value of a sum: `a.val + b.val`, reduced once modulo `L`. -/
private theorem cutBond_add_val {L : ℕ} [NeZero L] (a b : ZMod L) :
    (a.val + b.val < L ∧ (a + b).val = a.val + b.val) ∨
      (L ≤ a.val + b.val ∧ (a + b).val = a.val + b.val - L) := by
  rcases lt_or_ge (a.val + b.val) L with h | h
  · exact Or.inl ⟨h, ZMod.val_add_of_lt h⟩
  · exact Or.inr ⟨h, ZMod.val_add_of_le h⟩

private theorem cutBond_cyc_comm {L : ℕ} (x y : ZMod L) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist, min_comm]

private theorem cutBond_cyc_triangle {L : ℕ} [NeZero L] (x y z : ZMod L) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have hxz : x - z = (x - y) + (y - z) := by ring
  have hzx : z - x = -((x - y) + (y - z)) := by ring
  have hyx : y - x = -(x - y) := by ring
  have hzy : z - y = -(y - z) := by ring
  simp only [cyclicDist, hxz, hzx, hyx, hzy]
  have h1 := cutBond_neg_val (x - y)
  have h2 := cutBond_neg_val (y - z)
  have h3 := cutBond_neg_val ((x - y) + (y - z))
  have h4 := cutBond_add_val (x - y) (y - z)
  have l1 := ZMod.val_lt (x - y)
  have l2 := ZMod.val_lt (y - z)
  omega

/-- Translation invariance of the cyclic distance. -/
private theorem cutBond_cyc_add {L : ℕ} (o a b : ZMod L) :
    cyclicDist (o + a) (o + b) = cyclicDist a b := by
  simp only [cyclicDist, add_sub_add_left_eq_sub]

/-- The cyclic distance of `d` from `0` is at most `|d|`. -/
private theorem cutBond_cyc_int_le {L : ℕ} (d : ℤ) :
    min ((d : ZMod L).val) ((-(d : ZMod L)).val) ≤ d.natAbs := by
  rcases d with n | n
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast]
    refine (min_le_left _ _).trans ?_
    rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  · rw [Int.cast_negSucc, neg_neg]
    refine (min_le_right _ _).trans ?_
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by simp [Int.natAbs_negSucc])

/-- The cyclic distance of two integers is at most their distance. -/
private theorem cutBond_cyc_intCast_le {L : ℕ} (a b : ℤ) :
    cyclicDist (a : ZMod L) (b : ZMod L) ≤ (a - b).natAbs := by
  have h := cutBond_cyc_int_le (L := L) (a - b)
  have e1 : ((a - b : ℤ) : ZMod L) = (a : ZMod L) - b := by push_cast; ring
  have e2 : -((a : ZMod L) - b) = (b : ZMod L) - a := by ring
  rw [e1, e2] at h
  exact h

private theorem cutBond_cyc_eq_zero {L : ℕ} {x y : ZMod L} (h : cyclicDist x y = 0) : x = y := by
  simp only [cyclicDist] at h
  rcases Nat.min_eq_zero_iff.1 h with h | h
  · exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)
  · exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm

private theorem cutBond_dist_comm {L : ℕ} (x y : Site L) : torusDist x y = torusDist y x := by
  simp only [torusDist, cutBond_cyc_comm x.1, cutBond_cyc_comm x.2]

private theorem cutBond_dist_triangle {L : ℕ} [NeZero L] (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  simp only [torusDist]
  exact max_le ((cutBond_cyc_triangle x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((cutBond_cyc_triangle x.2 y.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- The centred lift of a residue difference: an integer with residue `z - o` and absolute value
the cyclic distance. -/
private theorem cutBond_lift {L : ℕ} [NeZero L] (z o : ZMod L) :
    ∃ d : ℤ, (o + (d : ZMod L) = z) ∧ d.natAbs = cyclicDist z o := by
  by_cases h : (z - o).val ≤ (o - z).val
  · refine ⟨((z - o).val : ℤ), ?_, ?_⟩
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · simp only [Int.natAbs_natCast, cyclicDist]; omega
  · refine ⟨-((o - z).val : ℤ), ?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · simp only [Int.natAbs_neg, Int.natAbs_natCast, cyclicDist]; omega

/-- Every site is the image of a displacement from `o` of plane norm `torusDist z o`. -/
private theorem cutBond_emb_rep {L : ℕ} [NeZero L] (o z : Site L) :
    ∃ p : Plane, cellEmb L o p = z ∧ planeDist p 0 = torusDist z o := by
  obtain ⟨d₁, h₁, e₁⟩ := cutBond_lift z.1 o.1
  obtain ⟨d₂, h₂, e₂⟩ := cutBond_lift z.2 o.2
  refine ⟨(d₁, d₂), ?_, ?_⟩
  · simp only [cellEmb]
    exact Prod.ext h₁ h₂
  · simp only [planeDist, torusDist, Prod.fst_zero, Prod.snd_zero, sub_zero, e₁, e₂]

/-- The embedding of the plane about `o` does not increase distances. -/
private theorem cutBond_emb_dist {L : ℕ} [NeZero L] (o : Site L) (p p' : Plane) :
    torusDist (cellEmb L o p) (cellEmb L o p') ≤ planeDist p p' := by
  simp only [torusDist, cellEmb, planeDist, Prod.fst_add, Prod.snd_add, cutBond_cyc_add]
  exact max_le_max (cutBond_cyc_intCast_le _ _) (cutBond_cyc_intCast_le _ _)


/-- `cellEmb` turns plane translations into torus translations. -/
private theorem cutBond_emb_add {L : ℕ} [NeZero L] (o : Site L) (p q : Plane) :
    cellEmb L o (p + q) = cellEmb L o p + ((q.1 : ZMod L), (q.2 : ZMod L)) := by
  simp only [cellEmb, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ext <;> simp <;> ring

end TorusGeom

/-- Distinct candidates `c₀ + (P ℤ)²` lie at distance at least `P` when `P ∣ L`. -/
private theorem cutBond_cand_sep {L P : ℕ} [NeZero L] (hPL : P ∣ L) {c₀ o o' : Site L}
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
    exact cutBond_cyc_eq_zero (Nat.eq_zero_of_dvd_of_lt hmin hlt)
  by_contra hlt
  rw [not_le] at hlt
  simp only [torusDist, max_lt_iff] at hlt
  exact hne (Prod.ext (key _ _ _ ho.1 ho'.1 hlt.1) (key _ _ _ ho.2 ho'.2 hlt.2))

section Meas

/-- `(M v_j)_x = M_{xj} c` for `v = c e_j`. -/
private theorem cutBond_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (Mt : Matrix n n ℂ) (j x : n) (c : ℂ) : (Mt *ᵥ Pi.single j c) x = Mt x j * c := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem cutBond_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem cutBond_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (cutBond_meas_det hA).inv.mul (cutBond_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ - E - iD - iξ` are measurable in (potential, strength). -/
private theorem cutBond_meas_arg {L : ℕ} [NeZero L] (γ : Site L → ℝ) (E ξ : ℝ) (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatArg (torusHam L w.1) (w.2 + γ) E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
  split_ifs <;> fun_prop

/-- The entries of `G_ξ √a_j e_j` are measurable in (potential, strength). -/
private theorem cutBond_meas_vec {L : ℕ} [NeZero L] (γ' γ : Site L → ℝ) (E ξ : ℝ)
    (j x : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      (scatResolvent (torusHam L w.1) (w.2 + γ') E ξ *ᵥ
        Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) x := by
  simp only [cutBond_mulVec_single]
  refine (cutBond_meas_inv (cutBond_meas_arg γ' E ξ) x j).mul ?_
  fun_prop

end Meas



/-! ### Elimination of the exterior (§39.2.2) -/

section Schur

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Extension by zero along an injective map preserves the quadratic form and the norm. -/
private theorem cutBond_ext_quad (A : Matrix ι ι ℂ) {g : κ → ι} (hg : Function.Injective g)
    (v : κ → ℂ) :
    star (fun z => ∑ a, if g a = z then v a else 0) ⬝ᵥ
        (A *ᵥ fun z => ∑ a, if g a = z then v a else 0) =
      star v ⬝ᵥ (A.submatrix g g *ᵥ v) ∧
    vecSq (fun z => ∑ a, if g a = z then v a else 0) = vecSq v := by
  have hW : ∀ a, (∑ b, if g b = g a then v b else 0) = v a := by
    intro a
    rw [Finset.sum_eq_single a (fun b _ hb => by
      simp only [ite_eq_right_iff]; exact fun h => absurd (hg h) hb) (by simp)]
    simp
  have hW0 : ∀ z, z ∉ Set.range g → (∑ b, if g b = z then v b else 0) = 0 := by
    intro z hz
    exact Finset.sum_eq_zero fun b _ => by
      simp only [ite_eq_right_iff]; exact fun h => absurd ⟨b, h⟩ hz
  constructor
  · have h1 : ∀ z, (∑ z', A z z' * ∑ b, if g b = z' then v b else 0) =
        ∑ b, A z (g b) * v b := by
      intro z
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, h1, star_sum,
      apply_ite star, star_zero, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  · unfold vecSq
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) (fun z _ hz => by
      dsimp only
      rw [hW0 z (fun ⟨a, ha⟩ => hz (by
        rw [← ha]; exact Finset.mem_image_of_mem g (Finset.mem_univ a)))]; simp),
      Finset.sum_image (fun a _ b _ h => hg h)]
    simp only [hW]

omit [DecidableEq κ] in
/-- Extension by zero along an injective map preserves weighted squared norms. -/
private theorem cutBond_ext_wsq {g : κ → ι} (hg : Function.Injective g) (d : ι → ℝ)
    (v : κ → ℂ) :
    ∑ z, d z * ‖(fun z => ∑ a, if g a = z then v a else 0) z‖ ^ 2 =
      ∑ a, d (g a) * ‖v a‖ ^ 2 := by
  have hW : ∀ a, (∑ b, if g b = g a then v b else 0) = v a := by
    intro a
    rw [Finset.sum_eq_single a (fun b _ hb => by
      simp only [ite_eq_right_iff]; exact fun h => absurd (hg h) hb) (by simp)]
    simp
  have hW0 : ∀ z, z ∉ Set.range g → (∑ b, if g b = z then v b else 0) = 0 := by
    intro z hz
    exact Finset.sum_eq_zero fun b _ => by
      simp only [ite_eq_right_iff]; exact fun h => absurd ⟨b, h⟩ hz
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) (fun z _ hz => by
    dsimp only
    rw [hW0 z (fun ⟨a, ha⟩ => hz (by
      rw [← ha]; exact Finset.mem_image_of_mem g (Finset.mem_univ a)))]; simp),
    Finset.sum_image (fun a _ b _ h => hg h)]
  simp only [hW]

omit [DecidableEq κ] [DecidableEq ι] in
/-- An absorbing matrix restricts to an absorbing matrix along an injective map. -/
private theorem cutBond_sub_absorb {A : Matrix ι ι ℂ} {δ : ℝ}
    (hA : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) {g : κ → ι}
    (hg : Function.Injective g) (v : κ → ℂ) :
    δ * vecSq v ≤ -(star v ⬝ᵥ (A.submatrix g g *ᵥ v)).im := by
  classical
  obtain ⟨h1, h2⟩ := cutBond_ext_quad A hg v
  rw [← h1, ← h2]
  exact hA _

omit [DecidableEq κ] in
/-- Cauchy–Schwarz: `|v* w|² ≤ ‖v‖² ‖w‖²`. -/
private theorem cutBond_cs (v w : κ → ℂ) :
    ‖star v ⬝ᵥ w‖ ^ 2 ≤ vecSq v * vecSq w := by
  have h1 : ‖star v ⬝ᵥ w‖ ≤ ∑ i, ‖v i‖ * ‖w i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖)
  calc ‖star v ⬝ᵥ w‖ ^ 2 ≤ (∑ i, ‖v i‖ * ‖w i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- An absorbing matrix (`δ > 0`) is invertible and `δ² ‖A⁻¹ f‖² ≤ ‖f‖²`. -/
private theorem cutBond_absorb_inv {A : Matrix κ κ ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ v : κ → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) :
    IsUnit A.det ∧ ∀ f : κ → ℂ, δ ^ 2 * vecSq (A⁻¹ *ᵥ f) ≤ vecSq f := by
  have hinj : ∀ v, A *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h := hA v
    rw [hv, dotProduct_zero, Complex.zero_im, neg_zero] at h
    have hv0 : 0 ≤ vecSq v := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h0 : vecSq v = 0 := le_antisymm (by nlinarith) hv0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).1 h0 i
      (Finset.mem_univ i)
    simpa using this
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro hd
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    exact hv0 (hinj v hv)
  refine ⟨hdet, fun f => ?_⟩
  set u := A⁻¹ *ᵥ f with hu
  have hAu : A *ᵥ u = f := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 := hA u
  rw [hAu] at h1
  have h2 : -(star u ⬝ᵥ f).im ≤ ‖star u ⬝ᵥ f‖ := by
    have := Complex.abs_im_le_norm (star u ⬝ᵥ f)
    linarith [neg_abs_le (star u ⬝ᵥ f).im, le_abs_self (-(star u ⬝ᵥ f).im), abs_neg
      (star u ⬝ᵥ f).im]
  have h3 := cutBond_cs u f
  have hu0 : 0 ≤ vecSq u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hf0 : 0 ≤ vecSq f := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : (δ * vecSq u) ^ 2 ≤ vecSq u * vecSq f := by
    have h5 : 0 ≤ δ * vecSq u := by positivity
    calc (δ * vecSq u) ^ 2 ≤ ‖star u ⬝ᵥ f‖ ^ 2 := pow_le_pow_left₀ h5 (h1.trans h2) 2
      _ ≤ _ := h3
  rcases hu0.lt_or_eq with hpos | hzero
  · have : δ ^ 2 * vecSq u * vecSq u ≤ vecSq f * vecSq u := by nlinarith
    nlinarith
  · rw [← hzero]; simpa using hf0

omit [DecidableEq κ] in
/-- The Schur correction `A_{ℬe} A_{ee}⁻¹ A_{eℬ}` has nonnegative imaginary quadratic form when
`A_{ℬe}` is real and `A_{ee}` is absorbing. -/
private theorem cutBond_schur_im {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Abe : Matrix κ μ ℂ) (Aee : Matrix μ μ ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hreal : ∀ q e, star (Abe q e) = Abe q e)
    (hA : ∀ v : μ → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (Aee *ᵥ v)).im) (v : κ → ℂ) :
    0 ≤ (star v ⬝ᵥ ((Abe * Aee⁻¹ * Abeᵀ) *ᵥ v)).im := by
  obtain ⟨hdet, -⟩ := cutBond_absorb_inv hδ hA
  set y := Abeᵀ *ᵥ v with hy
  set w := Aee⁻¹ *ᵥ y with hw
  have hAw : Aee *ᵥ w = y := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have e1 : (Abe * Aee⁻¹ * Abeᵀ) *ᵥ v = Abe *ᵥ w := by
    rw [hw, hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have e2 : star v ⬝ᵥ (Abe *ᵥ w) = star y ⬝ᵥ w := by
    simp only [hy, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.transpose_apply, star_sum,
      star_mul', hreal, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have e3 : star y ⬝ᵥ w = star (star w ⬝ᵥ (Aee *ᵥ w)) := by
    rw [hAw]
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [e1, e2, e3, Complex.star_def, Complex.conj_im]
  have h := hA w
  have : 0 ≤ vecSq w := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

end Schur

section SchurMain

variable {ι D B : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype B]

/-- Splitting a sum over the torus into the image of `emb` and its complement. -/
private theorem cutBond_split_sum {emb : D ⊕ B → ι} (hemb : Function.Injective emb)
    (F : ι → ℂ) :
    ∑ z, F z = (∑ a, F (emb a)) + ∑ e : {z // z ∉ Finset.univ.image emb}, F e := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.image emb) F,
    Finset.sum_image (fun a _ b _ h => hemb h)]
  congr 1
  exact Finset.sum_subtype _ (fun x => Finset.mem_compl) F

/-- Elimination of the exterior: the restriction of `A⁻¹ f` to `𝒟 ⊕ ℬ` solves the local system
with the Schur-corrected `ℬ` block and source `k = -A_{ℬe} A_{ee}⁻¹ f_e`. -/
private theorem cutBond_schur {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) (hsym : Aᵀ = A)
    {emb : D ⊕ B → ι} (hemb : Function.Injective emb)
    (hD : ∀ d, ∀ e : {z // z ∉ Finset.univ.image emb}, A (emb (Sum.inl d)) e = 0)
    (f : ι → ℂ) (hf : ∀ a, f (emb a) = 0)
    (Lm : Matrix (D ⊕ B) (D ⊕ B) ℂ)
    (hL1 : ∀ d a, Lm (Sum.inl d) a = A (emb (Sum.inl d)) (emb a))
    (hL2 : ∀ q d, Lm (Sum.inr q) (Sum.inl d) = A (emb (Sum.inr q)) (emb (Sum.inl d)))
    (hL3 : ∀ q q', Lm (Sum.inr q) (Sum.inr q') = A (emb (Sum.inr q)) (emb (Sum.inr q')) -
      (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) => A (emb (Sum.inr q)) e) *
        (A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *
        (Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
          A (emb (Sum.inr q)) e)ᵀ : Matrix B B ℂ) q q')) :
    Lm *ᵥ (fun a => (A⁻¹ *ᵥ f) (emb a)) = Sum.elim (0 : D → ℂ)
      (-((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) => A (emb (Sum.inr q)) e) *ᵥ
        ((A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *ᵥ
            fun e : {z // z ∉ Finset.univ.image emb} => f e))) := by
  set Ex := {z // z ∉ Finset.univ.image emb}
  set Abe : Matrix B Ex ℂ := Matrix.of fun q e => A (emb (Sum.inr q)) e with hAbe
  set Aee : Matrix Ex Ex ℂ := A.submatrix Subtype.val Subtype.val with hAee
  obtain ⟨hdetA, -⟩ := cutBond_absorb_inv hδ hA
  obtain ⟨hdetE, -⟩ := cutBond_absorb_inv hδ
    (cutBond_sub_absorb hA (Subtype.val_injective (p := fun z => z ∉ Finset.univ.image emb)))
  set u := A⁻¹ *ᵥ f with hu
  have hAu : A *ᵥ u = f := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mulVec]
  have hrow : ∀ z, (∑ a, A z (emb a) * u (emb a)) + ∑ e : Ex, A z e * u e = f z := by
    intro z
    rw [← cutBond_split_sum hemb (fun z' => A z z' * u z')]
    exact congrFun hAu z
  have hsymm : ∀ x y, A x y = A y x := fun x y => by
    rw [← Matrix.transpose_apply A y x, hsym]
  -- the exterior rows
  set uB : B → ℂ := fun q => u (emb (Sum.inr q)) with huB
  set ue : Ex → ℂ := fun e => u e with hue
  have hext : Aee *ᵥ ue = (fun e : Ex => f e) - Abeᵀ *ᵥ uB := by
    funext e
    have h := hrow e
    rw [Fintype.sum_sum_type] at h
    have h0 : ∑ d, A e (emb (Sum.inl d)) * u (emb (Sum.inl d)) = 0 :=
      Finset.sum_eq_zero fun d _ => by rw [hsymm, hD d e, zero_mul]
    rw [h0, zero_add] at h
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, hAee, hAbe, Matrix.submatrix_apply,
      Matrix.transpose_apply, Matrix.of_apply, huB, hue]
    have h1 : ∑ q, A (emb (Sum.inr q)) e * u (emb (Sum.inr q)) =
        ∑ q, A e (emb (Sum.inr q)) * u (emb (Sum.inr q)) :=
      Finset.sum_congr rfl fun q _ => by rw [hsymm]
    rw [h1]
    linear_combination h
  have hue' : ue = Aee⁻¹ *ᵥ ((fun e : Ex => f e) - Abeᵀ *ᵥ uB) := by
    rw [← hext, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetE, Matrix.one_mulVec]
  funext a
  rcases a with d | q
  · have h := hrow (emb (Sum.inl d))
    have h0 : ∑ e : Ex, A (emb (Sum.inl d)) e * u e = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [hD d e, zero_mul]
    rw [h0, add_zero, hf] at h
    simp only [Matrix.mulVec, dotProduct, hL1, Sum.elim_inl, Pi.zero_apply]
    exact h
  · have h := hrow (emb (Sum.inr q))
    rw [hf] at h
    have hBe : ∑ e : Ex, A (emb (Sum.inr q)) e * u e = (Abe *ᵥ ue) q := rfl
    rw [hBe, hue'] at h
    have hS : (Abe *ᵥ (Aee⁻¹ *ᵥ ((fun e : Ex => f e) - Abeᵀ *ᵥ uB))) q =
        (Abe *ᵥ (Aee⁻¹ *ᵥ fun e : Ex => f e)) q - ((Abe * Aee⁻¹ * Abeᵀ) *ᵥ uB) q := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.sub_apply]
    have hL : (Lm *ᵥ fun a => u (emb a)) (Sum.inr q) =
        (∑ a, A (emb (Sum.inr q)) (emb a) * u (emb a)) - ((Abe * Aee⁻¹ * Abeᵀ) *ᵥ uB) q := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hL2, hL3, sub_mul,
        Finset.sum_sub_distrib, huB]
      ring
    rw [hL]
    simp only [Sum.elim_inr, Pi.neg_apply]
    linear_combination h - hS

/-- The local matrix of the elimination is absorbing: `-Im w* L w ≥ δ ‖w‖²`. -/
private theorem cutBond_Lm_absorb {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im)
    (hreal : ∀ x y, x ≠ y → star (A x y) = A x y)
    {emb : D ⊕ B → ι} (hemb : Function.Injective emb)
    (Lm : Matrix (D ⊕ B) (D ⊕ B) ℂ)
    (hL1 : ∀ d a, Lm (Sum.inl d) a = A (emb (Sum.inl d)) (emb a))
    (hL2 : ∀ q d, Lm (Sum.inr q) (Sum.inl d) = A (emb (Sum.inr q)) (emb (Sum.inl d)))
    (hL3 : ∀ q q', Lm (Sum.inr q) (Sum.inr q') = A (emb (Sum.inr q)) (emb (Sum.inr q')) -
      (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) => A (emb (Sum.inr q)) e) *
        (A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *
        (Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
          A (emb (Sum.inr q)) e)ᵀ : Matrix B B ℂ) q q'))
    (w : D ⊕ B → ℂ) : δ * vecSq w ≤ -(star w ⬝ᵥ (Lm *ᵥ w)).im := by
  classical
  set Ex := {z // z ∉ Finset.univ.image emb}
  set Abe : Matrix B Ex ℂ := Matrix.of fun q e => A (emb (Sum.inr q)) e with hAbe
  set Aee : Matrix Ex Ex ℂ := A.submatrix Subtype.val Subtype.val with hAee
  have hLm : Lm = A.submatrix emb emb - Matrix.fromBlocks 0 0 0 (Abe * Aee⁻¹ * Abeᵀ) := by
    ext a b
    rcases a with d | q <;> rcases b with d' | q' <;>
      simp [hL1, hL2, hL3, Matrix.fromBlocks]
  have hsplit : star w ⬝ᵥ (Lm *ᵥ w) = star w ⬝ᵥ (A.submatrix emb emb *ᵥ w) -
      star (fun q => w (Sum.inr q)) ⬝ᵥ ((Abe * Aee⁻¹ * Abeᵀ) *ᵥ fun q => w (Sum.inr q)) := by
    rw [hLm, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp [dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec, Function.comp_def]
  have h1 := cutBond_sub_absorb hA hemb w
  have hreal' : ∀ q e, star (Abe q e) = Abe q e := by
    intro q e
    refine hreal _ _ fun h => e.property ?_
    rw [← h]; exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
  have h2 := cutBond_schur_im Abe Aee hδ hreal'
    (cutBond_sub_absorb hA (Subtype.val_injective (p := fun z => z ∉ Finset.univ.image emb)))
    (fun q => w (Sum.inr q))
  rw [hsplit, Complex.sub_im]
  linarith

/-- The Schur-corrected `ℬ` block is symmetric and absorbing. -/
private theorem cutBond_T_props {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ v : ι → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) (hsym : Aᵀ = A)
    (hreal : ∀ x y, x ≠ y → star (A x y) = A x y)
    {emb : D ⊕ B → ι} (hemb : Function.Injective emb) [DecidableEq B] (β : B → ℝ)
    (T : Matrix B B ℂ)
    (hT : ∀ q q', T q q' = A (emb (Sum.inr q)) (emb (Sum.inr q')) -
      (if q = q' then (β q : ℂ) else 0) -
      (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) => A (emb (Sum.inr q)) e) *
        (A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *
        (Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
          A (emb (Sum.inr q)) e)ᵀ : Matrix B B ℂ) q q')) :
    Tᵀ = T ∧ AbsorbsOn T 1 δ := by
  set Ex := {z // z ∉ Finset.univ.image emb}
  set Abe : Matrix B Ex ℂ := Matrix.of fun q e => A (emb (Sum.inr q)) e with hAbe
  set Aee : Matrix Ex Ex ℂ := A.submatrix Subtype.val Subtype.val with hAee
  have hsymm : ∀ x y, A x y = A y x := fun x y => by
    rw [← Matrix.transpose_apply A y x, hsym]
  have hAeeT : Aeeᵀ = Aee := by
    ext e e'; simp only [hAee, Matrix.transpose_apply, Matrix.submatrix_apply, hsymm]
  have hST : (Abe * Aee⁻¹ * Abeᵀ)ᵀ = Abe * Aee⁻¹ * Abeᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hAeeT, Matrix.mul_assoc]
  constructor
  · ext q q'
    rw [Matrix.transpose_apply, hT, hT, hsymm (emb (Sum.inr q')),
      ← Matrix.transpose_apply (Abe * Aee⁻¹ * Abeᵀ) q' q, hST]
    by_cases h : q = q'
    · subst h; rfl
    · simp [h, Ne.symm h]
  · intro v
    rw [Matrix.one_mulVec]
    have hreal' : ∀ q e, star (Abe q e) = Abe q e := by
      intro q e
      refine hreal _ _ fun h => e.property ?_
      rw [← h]; exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
    have h2 := cutBond_schur_im Abe Aee hδ hreal'
      (cutBond_sub_absorb hA (Subtype.val_injective (p := fun z => z ∉ Finset.univ.image emb)))
      v
    have hB : Function.Injective (fun q : B => emb (Sum.inr q)) :=
      fun q q' h => Sum.inr_injective (hemb h)
    have h1 := cutBond_sub_absorb hA hB v
    have hsplit : star v ⬝ᵥ (T *ᵥ v) =
        star v ⬝ᵥ (A.submatrix (fun q => emb (Sum.inr q)) (fun q => emb (Sum.inr q)) *ᵥ v) -
        (∑ q, star (v q) * ((β q : ℂ) * v q)) -
        star v ⬝ᵥ ((Abe * Aee⁻¹ * Abeᵀ) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, hT, Matrix.submatrix_apply, sub_mul,
        Finset.sum_sub_distrib, mul_sub, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Pi.star_apply]
    have h3 : (∑ q, star (v q) * ((β q : ℂ) * v q)).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun q _ => ?_
      have : star (v q) * ((β q : ℂ) * v q) = ((β q * ‖v q‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, Complex.star_def, Complex.conj_mul']; push_cast; ring
      rw [this, Complex.ofReal_im]
    rw [hsplit, Complex.sub_im, Complex.sub_im, h3]
    linarith

/-- The source of the eliminated system: `δ ‖k‖² ≤ |ℬ| R²` when the rows of `A_{ℬe}` have `ℓ¹`
norm at most `R`, `A` absorbs with weights `d ≥ δ`, and the source is one entry `f_j`, `j`
outside the window, with `|f_j|² ≤ d_j`. -/
private theorem cutBond_k_bound {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ) (d : ι → ℝ)
    (hd : ∀ z, δ ≤ d z) (hA : ∀ v : ι → ℂ, ∑ z, d z * ‖v z‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im)
    {emb : D ⊕ B → ι} {R : ℝ}
    (hR : ∀ q, ∑ e : {z // z ∉ Finset.univ.image emb}, ‖A (emb (Sum.inr q)) e‖ ≤ R)
    (f : ι → ℂ) (j : ι) (hj : j ∉ Finset.univ.image emb) (hf : ∀ z, z ≠ j → f z = 0)
    (hfj : ‖f j‖ ^ 2 ≤ d j) :
    δ * vecSq (-((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
        A (emb (Sum.inr q)) e) *ᵥ
        ((A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *ᵥ
            fun e : {z // z ∉ Finset.univ.image emb} => f e))) ≤
      Fintype.card B * R ^ 2 := by
  classical
  set Ex := {z // z ∉ Finset.univ.image emb}
  set Abe : Matrix B Ex ℂ := Matrix.of fun q e => A (emb (Sum.inr q)) e with hAbe
  set Aee : Matrix Ex Ex ℂ := A.submatrix Subtype.val Subtype.val with hAee
  have hval : Function.Injective (Subtype.val : Ex → ι) := Subtype.val_injective
  have hd0 : ∀ z, 0 ≤ d z := fun z => hδ.le.trans (hd z)
  have hAw : ∀ v : Ex → ℂ, ∑ e : Ex, d e * ‖v e‖ ^ 2 ≤ -(star v ⬝ᵥ (Aee *ᵥ v)).im := by
    intro v
    obtain ⟨h1, -⟩ := cutBond_ext_quad A hval v
    rw [← cutBond_ext_wsq hval d v, hAee, ← h1]
    exact hA _
  have hAδ : ∀ v : Ex → ℂ, δ * vecSq v ≤ -(star v ⬝ᵥ (Aee *ᵥ v)).im := by
    intro v
    refine le_trans ?_ (hAw v)
    unfold vecSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hd e) (sq_nonneg _)
  obtain ⟨hdet, -⟩ := cutBond_absorb_inv hδ hAδ
  set w := Aee⁻¹ *ᵥ fun e : Ex => f e with hw
  have hAw' : Aee *ᵥ w = fun e : Ex => f e := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  set j' : Ex := ⟨j, hj⟩ with hj'
  set S := ∑ e : Ex, d e * ‖w e‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => mul_nonneg (hd0 _) (sq_nonneg _)
  have hdot : star w ⬝ᵥ (fun e : Ex => f e) = star (w j') * f j := by
    rw [dotProduct, Finset.sum_eq_single j' (fun e _ he => by
      rw [hf e (fun h => he (Subtype.ext h)), mul_zero]) (by simp)]
    rfl
  have h1 : S ≤ ‖w j'‖ * ‖f j‖ := by
    have h := hAw w
    rw [hAw', hdot] at h
    refine h.trans ?_
    calc -(star (w j') * f j).im ≤ ‖star (w j') * f j‖ := by
          linarith [Complex.abs_im_le_norm (star (w j') * f j),
            neg_abs_le (star (w j') * f j).im]
      _ = ‖w j'‖ * ‖f j‖ := by rw [norm_mul, norm_star]
  have h2 : d j * ‖w j'‖ ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun e : Ex => d e * ‖w e‖ ^ 2)
      (fun e _ => mul_nonneg (hd0 _) (sq_nonneg _)) (Finset.mem_univ j')
  have hS1 : S ≤ 1 := by
    have h3 : S ^ 2 ≤ S := by
      calc S ^ 2 ≤ (‖w j'‖ * ‖f j‖) ^ 2 := pow_le_pow_left₀ hS0 h1 2
        _ = ‖w j'‖ ^ 2 * ‖f j‖ ^ 2 := by ring
        _ ≤ ‖w j'‖ ^ 2 * d j := mul_le_mul_of_nonneg_left hfj (sq_nonneg _)
        _ = d j * ‖w j'‖ ^ 2 := by ring
        _ ≤ S := h2
    nlinarith
  have hw1 : δ * vecSq w ≤ 1 := by
    refine le_trans ?_ hS1
    unfold vecSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hd e) (sq_nonneg ‖w e‖)
  have hw0 : 0 ≤ vecSq w := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hent : ∀ e, ‖w e‖ ≤ Real.sqrt (vecSq w) := by
    intro e
    rw [Real.le_sqrt (norm_nonneg _) hw0]
    exact Finset.single_le_sum (f := fun e => ‖w e‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ e)
  have hq : ∀ q, ‖(Abe *ᵥ w) q‖ ^ 2 ≤ R ^ 2 * vecSq w := by
    intro q
    have h1 : ‖(Abe *ᵥ w) q‖ ≤ R * Real.sqrt (vecSq w) := by
      calc ‖(Abe *ᵥ w) q‖ ≤ ∑ e, ‖Abe q e‖ * ‖w e‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun e _ => norm_mul _ _
        _ ≤ ∑ e, ‖Abe q e‖ * Real.sqrt (vecSq w) :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hent e) (norm_nonneg _)
        _ = (∑ e, ‖Abe q e‖) * Real.sqrt (vecSq w) := by rw [Finset.sum_mul]
        _ ≤ R * Real.sqrt (vecSq w) :=
            mul_le_mul_of_nonneg_right (hR q) (Real.sqrt_nonneg _)
    calc ‖(Abe *ᵥ w) q‖ ^ 2 ≤ (R * Real.sqrt (vecSq w)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = R ^ 2 * vecSq w := by rw [mul_pow, Real.sq_sqrt hw0]
  have hk : vecSq (-(Abe *ᵥ w)) ≤ Fintype.card B * (R ^ 2 * vecSq w) := by
    change ∑ q, ‖(-(Abe *ᵥ w)) q‖ ^ 2 ≤ _
    simp only [Pi.neg_apply, norm_neg]
    calc ∑ q, ‖(Abe *ᵥ w) q‖ ^ 2 ≤ ∑ _q : B, R ^ 2 * vecSq w :=
          Finset.sum_le_sum fun q _ => hq q
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc δ * vecSq (-(Abe *ᵥ w)) ≤ δ * (Fintype.card B * (R ^ 2 * vecSq w)) :=
        mul_le_mul_of_nonneg_left hk hδ.le
    _ = Fintype.card B * R ^ 2 * (δ * vecSq w) := by ring
    _ ≤ Fintype.card B * R ^ 2 * 1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
    _ = Fintype.card B * R ^ 2 := mul_one _

end SchurMain

/-! ### The matrix `Ĥ - E - iD - iδ` on the torus -/

section TorusArg

variable {L : ℕ} [NeZero L]

/-- The entries of `Ĥ - E - iD - iδ`. -/
private theorem cutBond_arg_apply (v a : Site L → ℝ) (E δ : ℝ) (x y : Site L) :
    scatArg (torusHam L v) a E δ x y = ((hopping L x y).re : ℂ) +
      if x = y then (v x : ℂ) - E - Complex.I * a x - Complex.I * δ else 0 := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- No site is its own neighbour on a torus of side at least `2`. -/
private theorem cutBond_hop_diag (hL : 2 ≤ L) (x : Site L) : hopping L x x = 0 := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero
  have e1 : x ≠ x + (1, 0) := fun h => h1 (by
    have := congrArg Prod.fst (add_eq_left.1 h.symm); simpa using this)
  have e2 : x ≠ x - (1, 0) := fun h => h1 (by
    have := congrArg Prod.fst (sub_eq_self.1 h.symm); simpa using this)
  have e3 : x ≠ x + (0, 1) := fun h => h1 (by
    have := congrArg Prod.snd (add_eq_left.1 h.symm); simpa using this)
  have e4 : x ≠ x - (0, 1) := fun h => h1 (by
    have := congrArg Prod.snd (sub_eq_self.1 h.symm); simpa using this)
  simp [hopping, e1, e2, e3, e4]

/-- The hopping entries are nonnegative reals with row sums `4`. -/
private theorem cutBond_hop_row (x : Site L) :
    (∀ z, ((hopping L x z).re : ℂ) = hopping L x z ∧ 0 ≤ (hopping L x z).re) ∧
      ∑ z, (hopping L x z).re = 4 := by
  refine ⟨fun z => ?_, ?_⟩
  · simp only [hopping, Matrix.of_apply]
    constructor
    · split_ifs <;> simp
    · split_ifs <;> simp <;> norm_num
  · simp only [hopping, Matrix.of_apply, Complex.add_re, Finset.sum_add_distrib]
    simp only [apply_ite Complex.re, Complex.one_re, Complex.zero_re, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    norm_num

/-- `Ĥ - E - iD - iδ` is symmetric, real off the diagonal, and absorbing with rate `δ` when
`D ≥ 0`; its exterior rows have `ℓ¹` norm at most `4`. -/
private theorem cutBond_arg_props (hL : 2 ≤ L) (v a : Site L → ℝ) (ha : ∀ z, 0 ≤ a z)
    (E δ : ℝ) :
    (scatArg (torusHam L v) a E δ)ᵀ = scatArg (torusHam L v) a E δ ∧
    (∀ x y, x ≠ y → star (scatArg (torusHam L v) a E δ x y) = scatArg (torusHam L v) a E δ x y) ∧
    (∀ u : Site L → ℂ, δ * vecSq u ≤ -(star u ⬝ᵥ (scatArg (torusHam L v) a E δ *ᵥ u)).im) ∧
    (∀ x y, x ≠ y → scatArg (torusHam L v) a E δ x y = ((hopping L x y).re : ℂ)) ∧
    (∀ x, scatArg (torusHam L v) a E δ x x =
      (v x : ℂ) - E - Complex.I * a x - Complex.I * δ) ∧
    (∀ x (p : Site L → Prop) [DecidablePred p], (∀ z, p z → z ≠ x) →
      ∑ e : {z // p z}, ‖scatArg (torusHam L v) a E δ x e‖ ≤ 4) := by
  have hoff : ∀ x y, x ≠ y → scatArg (torusHam L v) a E δ x y = ((hopping L x y).re : ℂ) :=
    fun x y h => by rw [cutBond_arg_apply]; simp [h]
  refine ⟨?_, fun x y h => ?_, fun u => ?_, hoff, fun x => ?_, fun x p _ hp => ?_⟩
  · ext x y
    rw [Matrix.transpose_apply, cutBond_arg_apply, cutBond_arg_apply]
    by_cases h : x = y
    · subst h; rfl
    · simp only [h, Ne.symm h, ↓reduceIte, add_zero]
      have := congrFun (congrFun (cutBond_hop_transpose (N := L)) x) y
      simp only [Matrix.transpose_apply, Matrix.map_apply] at this
      rw [this]
  · rw [hoff x y h, Complex.star_def, Complex.conj_ofReal]
  · have h := cutBond_im_quad (cutBond_ham_transpose v) a E δ u
    rw [h, neg_neg]
    unfold vecSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by linarith [ha k])
      (sq_nonneg _)
  · rw [cutBond_arg_apply, cutBond_hop_diag hL]
    simp
  · obtain ⟨hre, hsum⟩ := cutBond_hop_row (L := L) x
    calc ∑ e : {z // p z}, ‖scatArg (torusHam L v) a E δ x e‖
        = ∑ e : {z // p z}, (hopping L x e).re := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hoff x e (hp e e.property).symm, Complex.norm_real, Real.norm_of_nonneg (hre e).2]
      _ = ∑ z ∈ Finset.univ.filter p, (hopping L x z).re :=
          (Finset.sum_subtype (Finset.univ.filter p) (fun z => by simp)
            (fun z => (hopping L x z).re)).symm
      _ ≤ ∑ z, (hopping L x z).re :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun z _ _ => (hre z).2
      _ = 4 := hsum

end TorusArg

/-! ### The window `𝒟 ∪ ℬ` about a candidate (§39.2.2) -/

/-- The lattice points of `𝒟 ∪ ℬ` (§39.2.2) about the origin: the clipped square of radius
`80 L_c` and its outer layer. -/
def cutBond_locPlane (Lc : ℕ) : SqIdx (8 * Lc) ⊕ LayerIdx (80 * (8 * Lc) - 12) → Plane :=
  Sum.elim (sqPlane (8 * Lc)) (layerSite (8 * Lc))

section LocGeom

private theorem cutBond_mem_cell (L : ℕ) (x : Plane) : x ∈ cellSet L ↔
    x.1.natAbs ≤ 10 * L ∧ x.2.natAbs ≤ 10 * L ∧ ¬ (x.1.natAbs = 10 * L ∧ x.2.natAbs = 10 * L) := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The layer of `cellSet L` lies at max distance `10L` or `10L + 1` from the origin. -/
private theorem cutBond_layer_bd {L : ℕ} (hL : 1 ≤ L) (q : LayerIdx (80 * L - 12)) :
    layerSite L q ∉ cellSet L ∧ 10 * L ≤ planeDist (layerSite L q) 0 ∧
      planeDist (layerSite L q) 0 ≤ 10 * L + 1 := by
  have hL' := layerSite_spec L hL
  have : layerSite L q ∈ Set.range (layerSite L) := ⟨q, rfl⟩
  rw [hL'.2] at this
  obtain ⟨hy, x, hxc, hadj⟩ := this
  rw [cutBond_mem_cell] at hy hxc
  unfold planeAdj at hadj
  refine ⟨by rw [cutBond_mem_cell]; exact hy, ?_, ?_⟩ <;>
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] <;> omega

/-- The plane points of the cell slots are distinct. -/
private theorem cutBond_slotPlane_inj (Lc : ℕ) (hLc : 1 ≤ Lc) :
    Function.Injective (slotPlane Lc) := by
  have hL := layerSite_spec Lc hLc
  have h0 : (0 : Plane) ∈ cellSet Lc := by
    rw [cutBond_mem_cell]; simp; omega
  have hlay : ∀ q, layerSite Lc q ∉ cellSet Lc := fun q => (cutBond_layer_bd hLc q).1
  have hx : ∀ x : punctSet Lc, (x : Plane) ∈ cellSet Lc ∧ (x : Plane) ≠ 0 := fun x =>
    ⟨(Finset.mem_erase.1 x.property).2, (Finset.mem_erase.1 x.property).1⟩
  rintro (_ | (x | q)) (_ | (x' | q')) h <;> simp only [slotPlane] at h
  · rfl
  · exact absurd h.symm (hx x').2
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (hx x).2
  · exact congrArg (fun z => some (Sum.inl z)) (Subtype.ext h)
  · exact absurd (h ▸ (hx x).1) (hlay q')
  · exact absurd (h ▸ h0 : layerSite Lc q ∈ cellSet Lc) (hlay q)
  · exact absurd (h.symm ▸ (hx x').1) (hlay q)
  · exact congrArg (fun z => some (Sum.inr z)) (hL.1 h)

/-- The cell slots lie within max distance `10 L_c + 1` of the candidate. -/
private theorem cutBond_slot_dist (Lc : ℕ) (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    planeDist (slotPlane Lc s) 0 ≤ 10 * Lc + 1 := by
  rcases s with _ | (x | q)
  · simp [slotPlane, planeDist]
  · have hc := (Finset.mem_erase.1 x.property).2
    rw [cutBond_mem_cell] at hc
    simp only [slotPlane, planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
    omega
  · exact (cutBond_layer_bd hLc q).2.2

/-- The points of `𝒟 ∪ ℬ` are distinct. -/
private theorem cutBond_loc_inj (Lc : ℕ) (hLc : 1 ≤ Lc) :
    Function.Injective (cutBond_locPlane Lc) := by
  have h8 : 1 ≤ 8 * Lc := by omega
  have hL := layerSite_spec (8 * Lc) h8
  have hne : ∀ y : punctSet (8 * Lc), (y : Plane) ≠ 0 := fun y h => by
    have := y.property; rw [h] at this; simp [punctSet] at this
  have hsq : ∀ i, sqPlane (8 * Lc) i ∈ cellSet (8 * Lc) := by
    rintro (_ | x)
    · simp only [sqPlane]; rw [cutBond_mem_cell]; simp; omega
    · exact (Finset.mem_erase.1 x.property).2
  rintro (i | q) (i' | q') h <;> simp only [cutBond_locPlane, Sum.elim_inl, Sum.elim_inr] at h
  · congr 1
    rcases i with _ | a <;> rcases i' with _ | b
    · rfl
    · exact absurd h.symm (hne b)
    · exact absurd h (hne a)
    · exact congrArg some (Subtype.ext h)
  · exact absurd (h ▸ hsq i) (cutBond_layer_bd h8 q').1
  · exact absurd (h.symm ▸ hsq i') (cutBond_layer_bd h8 q).1
  · exact congrArg Sum.inr (hL.1 h)

/-- Bounds on `𝒟 ∪ ℬ`: `𝒟` within `80 L_c`, `ℬ` at distance `80 L_c` or `80 L_c + 1`. -/
private theorem cutBond_loc_dist (Lc : ℕ) (hLc : 1 ≤ Lc) :
    (∀ i, sqPlane (8 * Lc) i ∈ cellSet (8 * Lc) ∧ planeDist (sqPlane (8 * Lc) i) 0 ≤ 80 * Lc) ∧
    (∀ q, 80 * Lc ≤ planeDist (layerSite (8 * Lc) q) 0 ∧
      planeDist (layerSite (8 * Lc) q) 0 ≤ 80 * Lc + 1) := by
  have h8 : 1 ≤ 8 * Lc := by omega
  refine ⟨fun i => ?_, fun q => ?_⟩
  · have hc : sqPlane (8 * Lc) i ∈ cellSet (8 * Lc) := by
      rcases i with _ | x
      · simp only [sqPlane]; rw [cutBond_mem_cell]; simp; omega
      · exact (Finset.mem_erase.1 x.property).2
    refine ⟨hc, ?_⟩
    rw [cutBond_mem_cell] at hc
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
    omega
  · have := cutBond_layer_bd h8 q
    omega

/-- Every point of `𝒟 ∪ ℬ` lies in `cellSet (8 L_c + 1)`. -/
private theorem cutBond_loc_mem (Lc : ℕ) (hLc : 1 ≤ Lc) (a) :
    cutBond_locPlane Lc a ∈ cellSet (8 * Lc + 1) := by
  obtain ⟨h1, h2⟩ := cutBond_loc_dist Lc hLc
  rw [cutBond_mem_cell]
  rcases a with i | q
  · have := (h1 i).2
    simp only [cutBond_locPlane, Sum.elim_inl, planeDist, Prod.fst_zero, Prod.snd_zero,
      sub_zero] at this ⊢
    omega
  · have := (h2 q).2
    simp only [cutBond_locPlane, Sum.elim_inr, planeDist, Prod.fst_zero, Prod.snd_zero,
      sub_zero] at this ⊢
    omega

/-- A plane neighbour of a point of `𝒟` lies in `𝒟 ∪ ℬ`. -/
private theorem cutBond_loc_closed (Lc : ℕ) (hLc : 1 ≤ Lc) (i : SqIdx (8 * Lc)) (p : Plane)
    (hp : planeAdj (sqPlane (8 * Lc) i) p) : ∃ b, cutBond_locPlane Lc b = p := by
  have h8 : 1 ≤ 8 * Lc := by omega
  have hL := layerSite_spec (8 * Lc) h8
  have hi := ((cutBond_loc_dist Lc hLc).1 i).1
  by_cases hpc : p ∈ cellSet (8 * Lc)
  · by_cases hp0 : p = 0
    · exact ⟨Sum.inl none, by simp [cutBond_locPlane, sqPlane, hp0]⟩
    · exact ⟨Sum.inl (some ⟨p, Finset.mem_erase.2 ⟨hp0, hpc⟩⟩), rfl⟩
  · have : p ∈ Set.range (layerSite (8 * Lc)) := by
      rw [hL.2]; exact ⟨hpc, _, hi, hp⟩
    obtain ⟨q, hq⟩ := this
    exact ⟨Sum.inr q, hq⟩

/-- Every cell slot of the candidate is a point of `𝒟`. -/
private theorem cutBond_slot_in (Lc : ℕ) (hLc : 1 ≤ Lc) (s : CellSlot Lc) :
    ∃ i, sqPlane (8 * Lc) i = slotPlane Lc s := by
  have hd := cutBond_slot_dist Lc hLc s
  by_cases h0 : slotPlane Lc s = 0
  · exact ⟨none, by simp [sqPlane, h0]⟩
  · refine ⟨some ⟨slotPlane Lc s, Finset.mem_erase.2 ⟨h0, ?_⟩⟩, rfl⟩
    rw [cutBond_mem_cell]
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at hd
    omega

/-- On a torus of side `L ≥ 160 L_c + 23` the window embeds injectively about any site. -/
private theorem cutBond_locEmb_inj {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc)
    (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (o : Site L) :
    Function.Injective fun a => cellEmb L o (cutBond_locPlane Lc a) := by
  intro a b h
  exact cutBond_loc_inj Lc hLc (cellEmb_injOn L (8 * Lc + 1) hL o
    (cutBond_loc_mem Lc hLc a) (cutBond_loc_mem Lc hLc b) h)

/-- The torus hopping inside the window is the plane adjacency. -/
private theorem cutBond_locEmb_hop {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc)
    (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (o : Site L) (a b) :
    hopping L (cellEmb L o (cutBond_locPlane Lc a)) (cellEmb L o (cutBond_locPlane Lc b)) =
      if planeAdj (cutBond_locPlane Lc a) (cutBond_locPlane Lc b) then 1 else 0 :=
  hopping_cellEmb L (8 * Lc + 1) hL o _ _ (cutBond_loc_mem Lc hLc a)
    (cutBond_loc_mem Lc hLc b)

/-- `𝒟` has no torus neighbour outside the window. -/
private theorem cutBond_locEmb_closed {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc)
    (o : Site L) (i : SqIdx (8 * Lc)) (z : Site L)
    (hz : z ∉ Finset.univ.image fun a => cellEmb L o (cutBond_locPlane Lc a)) :
    hopping L (cellEmb L o (sqPlane (8 * Lc) i)) z = 0 := by
  have key : ∀ e : Plane, (e.1 - 0).natAbs + (e.2 - 0).natAbs = 1 →
      z ≠ cellEmb L o (sqPlane (8 * Lc) i) + ((e.1 : ZMod L), (e.2 : ZMod L)) := by
    intro e he hze
    obtain ⟨b, hb⟩ := cutBond_loc_closed Lc hLc i (sqPlane (8 * Lc) i + e) (by
      unfold planeAdj; simp only [Prod.fst_add, Prod.snd_add]
      have : ∀ x y : ℤ, (x - (x + y)).natAbs = y.natAbs := fun x y => by
        rw [sub_add_cancel_left, Int.natAbs_neg]
      rw [this, this]; simpa using he)
    apply hz
    rw [Finset.mem_image]
    exact ⟨b, Finset.mem_univ _, by rw [hb, cutBond_emb_add, hze]⟩
  have k1 := key (1, 0) (by norm_num)
  have k2 := key (-1, 0) (by norm_num)
  have k3 := key (0, 1) (by norm_num)
  have k4 := key (0, -1) (by norm_num)
  simp only [Int.cast_one, Int.cast_zero, Int.cast_neg] at k1 k2 k3 k4
  have e2 : ((-1 : ZMod L), (0 : ZMod L)) = -(1, 0) := by simp
  have e4 : ((0 : ZMod L), (-1 : ZMod L)) = -(0, 1) := by simp
  rw [e2, ← sub_eq_add_neg] at k2
  rw [e4, ← sub_eq_add_neg] at k4
  simp [hopping, k1, k2, k3, k4]

/-- The window entries of `Ĥ - E - iD - iδ` are those of the local matrix of §39.2.2. -/
private theorem cutBond_localMat_match {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc)
    (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (o : Site L) (v a : Site L → ℝ) (ha : ∀ z, 0 ≤ a z)
    (E δ : ℝ) (x D : SqIdx (8 * Lc) → ℝ) (β : LayerIdx (80 * (8 * Lc) - 12) → ℝ)
    (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
    (hx : ∀ i, v (cellEmb L o (sqPlane (8 * Lc) i)) = x i)
    (hD : ∀ i, a (cellEmb L o (sqPlane (8 * Lc) i)) + δ = D i) :
    (∀ i b, localMat (8 * Lc) x E D T β (Sum.inl i) b =
      scatArg (torusHam L v) a E δ (cellEmb L o (cutBond_locPlane Lc (Sum.inl i)))
        (cellEmb L o (cutBond_locPlane Lc b))) ∧
    (∀ q i, localMat (8 * Lc) x E D T β (Sum.inr q) (Sum.inl i) =
      scatArg (torusHam L v) a E δ (cellEmb L o (cutBond_locPlane Lc (Sum.inr q)))
        (cellEmb L o (cutBond_locPlane Lc (Sum.inl i)))) ∧
    (∀ q q', localMat (8 * Lc) x E D T β (Sum.inr q) (Sum.inr q') =
      T q q' + if q = q' then (β q : ℂ) else 0) := by
  have hL2 : 2 ≤ L := by omega
  obtain ⟨-, -, -, hoff, hdiag, -⟩ := cutBond_arg_props hL2 v a ha E δ
  have hinj := cutBond_locEmb_inj hLc hL o
  have hoff' : ∀ b b', b ≠ b' → scatArg (torusHam L v) a E δ
      (cellEmb L o (cutBond_locPlane Lc b)) (cellEmb L o (cutBond_locPlane Lc b')) =
        if planeAdj (cutBond_locPlane Lc b) (cutBond_locPlane Lc b') then 1 else 0 := by
    intro b b' h
    rw [hoff _ _ (fun h' => h (hinj h')), cutBond_locEmb_hop hLc hL o]
    split_ifs <;> simp
  have hsymm : ∀ p p' : Plane, planeAdj p p' ↔ planeAdj p' p := by
    intro p p'; unfold planeAdj; omega
  have hlay0 : ∀ q, ¬ planeAdj 0 (layerSite (8 * Lc) q) := by
    intro q h
    have := ((cutBond_loc_dist Lc hLc).2 q).1
    unfold planeAdj at h
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_sub,
      Int.natAbs_neg] at h this
    omega
  refine ⟨fun i b => ?_, fun q i => ?_, fun q q' => ?_⟩
  · rcases b with i' | q
    · by_cases h : i = i'
      · subst h
        rw [hdiag]
        simp only [localMat, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.map_apply,
          Matrix.diagonal_apply_eq, sqAdj, cutBond_locPlane, Sum.elim_inl]
        have hp : ¬ planeAdj (sqPlane (8 * Lc) i) (sqPlane (8 * Lc) i) := by
          unfold planeAdj; simp
        simp only [hp, ↓reduceIte, hx, ← hD]
        push_cast; ring
      · rw [hoff' _ _ (fun h' => h (Sum.inl_injective h'))]
        simp only [localMat, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.map_apply,
          Matrix.diagonal_apply_ne _ h, add_zero, sqAdj, cutBond_locPlane, Sum.elim_inl]
        split_ifs with hh <;> simp [hh]
    · rw [hoff' _ _ Sum.inl_ne_inr]
      simp only [localMat, Matrix.fromBlocks_apply₁₂, Matrix.map_apply, sqCoupling,
        cutBond_locPlane, Sum.elim_inl, Sum.elim_inr]
      rcases i with _ | p
      · simp [sqPlane, hlay0 q]
      · simp only [Option.elim, layerCoupling, sqPlane]
        split_ifs with hh <;> simp [hh]
  · rw [hoff' _ _ Sum.inr_ne_inl]
    simp only [localMat, Matrix.fromBlocks_apply₂₁, Matrix.map_apply, Matrix.transpose_apply,
      sqCoupling, cutBond_locPlane, Sum.elim_inl, Sum.elim_inr]
    rcases i with _ | p
    · have : ¬ planeAdj (layerSite (8 * Lc) q) 0 := fun h => hlay0 q ((hsymm _ _).1 h)
      simp [sqPlane, this]
    · simp only [Option.elim, layerCoupling, sqPlane, hsymm (layerSite (8 * Lc) q)]
      split_ifs <;> simp
  · simp only [localMat, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply]

/-- Elimination of the exterior on the torus (§39.2.2): for a source vanishing on `𝒟 ∪ ℬ`, the
window values of `G_δ f` are the local solution with the Schur-corrected `T` and source `k`;
`T` is symmetric and absorbing and `δ ‖k‖² ≤ 16 |ℬ|` for a source at one site `j` with
`|f_j|² ≤ a_j + δ`. -/
private theorem cutBond_local_sol {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc)
    (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (o : Site L) (v a : Site L → ℝ) (ha : ∀ z, 0 ≤ a z)
    (E : ℝ) {δ : ℝ} (hδ : 0 < δ) (x D : SqIdx (8 * Lc) → ℝ)
    (β : LayerIdx (80 * (8 * Lc) - 12) → ℝ)
    (hx : ∀ i, v (cellEmb L o (sqPlane (8 * Lc) i)) = x i)
    (hD : ∀ i, a (cellEmb L o (sqPlane (8 * Lc) i)) + δ = D i)
    (f : Site L → ℂ) (hf : ∀ b, f (cellEmb L o (cutBond_locPlane Lc b)) = 0) (j : Site L)
    (hj : ∀ b, cellEmb L o (cutBond_locPlane Lc b) ≠ j) (hfj0 : ∀ z, z ≠ j → f z = 0)
    (hfj : ‖f j‖ ^ 2 ≤ a j + δ)
    (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
    (hT : ∀ q q', T q q' =
      scatArg (torusHam L v) a E δ (cellEmb L o (cutBond_locPlane Lc (Sum.inr q)))
        (cellEmb L o (cutBond_locPlane Lc (Sum.inr q'))) - (if q = q' then (β q : ℂ) else 0) -
      (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
          fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
            scatArg (torusHam L v) a E δ (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e) *
        ((scatArg (torusHam L v) a E δ).submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)}
            {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)} ℂ)⁻¹ *
        (Matrix.of fun q (e : {z // z ∉ Finset.univ.image
          fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
            scatArg (torusHam L v) a E δ (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e)ᵀ :
          Matrix _ _ ℂ) q q'))
    (k : LayerIdx (80 * (8 * Lc) - 12) → ℂ)
    (hk : k = -((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
          fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
            scatArg (torusHam L v) a E δ (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e) *ᵥ
        (((scatArg (torusHam L v) a E δ).submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)}
            {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)} ℂ)⁻¹ *ᵥ
          fun e => f e))) :
    (∀ b, (scatResolvent (torusHam L v) a E δ *ᵥ f) (cellEmb L o (cutBond_locPlane Lc b)) =
      localSol (8 * Lc) x E D T β k b) ∧ Tᵀ = T ∧ AbsorbsOn T 1 δ ∧
    δ * vecSq k ≤ Fintype.card (LayerIdx (80 * (8 * Lc) - 12)) * 4 ^ 2 := by
  have hL2 : 2 ≤ L := by omega
  obtain ⟨hsym, hreal, habs, hoff, -, hrow⟩ := cutBond_arg_props hL2 v a ha E δ
  set A := scatArg (torusHam L v) a E δ with hA
  set emb : SqIdx (8 * Lc) ⊕ LayerIdx (80 * (8 * Lc) - 12) → Site L :=
    fun b => cellEmb L o (cutBond_locPlane Lc b) with hemb_def
  have hemb : Function.Injective emb := cutBond_locEmb_inj hLc hL o
  obtain ⟨hM1, hM2, hM3⟩ := cutBond_localMat_match hLc hL o v a ha E δ x D β T hx hD
  have hDe : ∀ i, ∀ e : {z // z ∉ Finset.univ.image emb}, A (emb (Sum.inl i)) e = 0 := by
    intro i e
    have hne : emb (Sum.inl i) ≠ e := fun h => e.property (by
      rw [← h]; exact Finset.mem_image_of_mem emb (Finset.mem_univ _))
    rw [hoff _ _ hne]
    have := cutBond_locEmb_closed hLc o i e e.property
    simp only [hemb_def, cutBond_locPlane, Sum.elim_inl] at this ⊢
    rw [this, Complex.zero_re, Complex.ofReal_zero]
  have hL3 : ∀ q q', localMat (8 * Lc) x E D T β (Sum.inr q) (Sum.inr q') = A (emb (Sum.inr q))
      (emb (Sum.inr q')) - (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
        A (emb (Sum.inr q)) e) * (A.submatrix Subtype.val Subtype.val :
          Matrix {z // z ∉ Finset.univ.image emb} {z // z ∉ Finset.univ.image emb} ℂ)⁻¹ *
        (Matrix.of fun q (e : {z // z ∉ Finset.univ.image emb}) =>
          A (emb (Sum.inr q)) e)ᵀ : Matrix _ _ ℂ) q q') := by
    intro q q'
    rw [hM3, hT]
    ring
  have hsol := cutBond_schur hδ habs hsym hemb hDe f hf _ hM1 hM2 hL3
  have hLabs := cutBond_Lm_absorb hδ habs hreal hemb _ hM1 hM2 hL3
  obtain ⟨hLdet, -⟩ := cutBond_absorb_inv hδ hLabs
  obtain ⟨hTs, hTa⟩ := cutBond_T_props hδ habs hsym hreal hemb β T hT
  rw [← hk] at hsol
  refine ⟨fun b => ?_, hTs, hTa, ?_⟩
  · rw [localSol, ← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLdet,
      Matrix.one_mulVec, scatResolvent_eq]
  · have hR : ∀ q, ∑ e : {z // z ∉ Finset.univ.image emb}, ‖A (emb (Sum.inr q)) e‖ ≤ 4 := by
      intro q
      refine hrow _ (fun z => z ∉ Finset.univ.image emb) fun z hz h => hz ?_
      rw [h]; exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
    have hAw : ∀ u : Site L → ℂ, ∑ z, (a z + δ) * ‖u z‖ ^ 2 ≤ -(star u ⬝ᵥ (A *ᵥ u)).im := by
      intro u
      rw [hA, cutBond_im_quad (cutBond_ham_transpose v) a E δ u, neg_neg]
    have hjW : j ∉ Finset.univ.image emb := by
      intro h
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
      exact hj b hb
    have := cutBond_k_bound hδ (fun z => a z + δ) (fun z => by linarith [ha z]) hAw hR f j hjW
      hfj0 hfj
    rw [← hk] at this
    exact this

end LocGeom

/-! ### The placement map near a candidate -/

section Placement

variable {L Lc P : ℕ} [NeZero L] {c₀ : Site L}

/-- A slot point is within `10 L_c + 1` of its candidate on the torus. -/
private theorem cutBond_slot_near (hLc : 1 ≤ Lc) (c : Site L) (s : CellSlot Lc) :
    torusDist (cellEmb L c (slotPlane Lc s)) c ≤ 10 * Lc + 1 := by
  have h := cutBond_emb_dist c (slotPlane Lc s) 0
  have e0 : cellEmb L c 0 = c := by simp [cellEmb]
  rw [e0] at h
  exact h.trans (cutBond_slot_dist Lc hLc s)

/-- Slots of distinct candidates are disjoint, and the slots of a candidate are distinct. -/
private theorem cutBond_slot_unique (hLc : 1 ≤ Lc) (hP : 22 * Lc + 3 ≤ P) (hPL : P ∣ L)
    (hL : 20 * (Lc + 1) + 3 ≤ L) {c c' : Site L} (hc : c ∈ candSet L P c₀)
    (hc' : c' ∈ candSet L P c₀) {s s' : CellSlot Lc}
    (h : cellEmb L c (slotPlane Lc s) = cellEmb L c' (slotPlane Lc s')) : c = c' ∧ s = s' := by
  have hcc : c = c' := by
    by_contra hne
    have h1 := cutBond_cand_sep hPL hc hc' hne
    have h2 := cutBond_dist_triangle c (cellEmb L c (slotPlane Lc s)) c'
    have h3 := cutBond_slot_near hLc c s
    have h4 := cutBond_slot_near hLc c' s'
    rw [cutBond_dist_comm] at h3
    rw [h] at h2 h3
    omega
  subst hcc
  have hmem : ∀ s : CellSlot Lc, slotPlane Lc s ∈ cellSet (Lc + 1) := by
    intro s
    have := cutBond_slot_dist Lc hLc s
    rw [cutBond_mem_cell]
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at this
    omega
  exact ⟨rfl, cutBond_slotPlane_inj Lc hLc (cellEmb_injOn L (Lc + 1) hL c (hmem s) (hmem s') h)⟩

/-- The potential of the placement at a slot point. -/
private theorem cutBond_em_slot (hLc : 1 ≤ Lc) (hP : 22 * Lc + 3 ≤ P) (hPL : P ∣ L)
    (hL : 20 * (Lc + 1) + 3 ≤ L) (σ : ℝ)
    (w : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ))
    (c : candSet L P c₀) (s : CellSlot Lc) :
    (exposedMap L Lc P c₀ σ w).1 (cellEmb L c (slotPlane Lc s)) =
      (w.1 c).1.2 s + if s = none ∧ (w.1 c).1.1 = true then (w.1 c).2.2 else 0 := by
  have key : ∀ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = cellEmb L c (slotPlane Lc s) →
      (w.1 p.1).1.2 p.2 + (if p.2 = none ∧ (w.1 p.1).1.1 = true then (w.1 p.1).2.2 else 0) =
        (w.1 c).1.2 s + if s = none ∧ (w.1 c).1.1 = true then (w.1 c).2.2 else 0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := cutBond_slot_unique hLc hP hPL hL p.1.property c.property hp
    have : p = (c, s) := Prod.ext (Subtype.ext h1) h2
    rw [this]
  unfold exposedMap
  simp only
  rw [dite_eq_left_of_eq_true (eq_true ⟨(c, s), rfl⟩)]
  exact key _ (Exists.choose_spec (p := fun p : candSet L P c₀ × CellSlot Lc =>
    cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = cellEmb L c (slotPlane Lc s)) ⟨(c, s), rfl⟩)

/-- The potential of the placement off the slot points is the street value. -/
private theorem cutBond_em_street (σ : ℝ)
    (w : (candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) × (Site L → ℝ)) (z : Site L)
    (hz : ¬ ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z) :
    (exposedMap L Lc P c₀ σ w).1 z = w.2 z := by
  unfold exposedMap
  simp only
  rw [dite_eq_right_of_eq_false (eq_false hz)]

/-- A slot point in the window about the candidate `o` is a slot of `o` itself. -/
private theorem cutBond_window_slot (hLc : 1 ≤ Lc) (hP : 90 * Lc + 3 ≤ P) (hPL : P ∣ L)
    (hL : 20 * (8 * Lc + 1) + 3 ≤ L) {o c : Site L} (ho : o ∈ candSet L P c₀)
    (hc : c ∈ candSet L P c₀) {p : Plane} (hp : p ∈ cellSet (8 * Lc + 1))
    (hpd : planeDist p 0 ≤ 80 * Lc + 1) {s : CellSlot Lc}
    (h : cellEmb L c (slotPlane Lc s) = cellEmb L o p) : c = o ∧ slotPlane Lc s = p := by
  have hco : c = o := by
    by_contra hne
    have h1 := cutBond_cand_sep hPL hc ho hne
    have h2 := cutBond_dist_triangle c (cellEmb L o p) o
    have h3 := cutBond_slot_near hLc c s
    rw [h, cutBond_dist_comm] at h3
    have h4 : torusDist (cellEmb L o p) o ≤ planeDist p 0 := by
      have := cutBond_emb_dist o p 0
      have e0 : cellEmb L o 0 = o := by simp [cellEmb]
      rwa [e0] at this
    omega
  subst hco
  refine ⟨rfl, cellEmb_injOn L (8 * Lc + 1) hL c ?_ hp h⟩
  have := cutBond_slot_dist Lc hLc s
  rw [Finset.mem_coe, cutBond_mem_cell]
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at this
  omega

end Placement

/-- The configuration with its window values replaced (§39.2.2): potential `x` on `𝒟`, `β` on
`ℬ` and strength `a` at the centre `o`; all other values are those of `w`. -/
def cutBond_place (L Lc : ℕ) [NeZero L] (o : Site L) (w : (Site L → ℝ) × (Site L → ℝ))
    (ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ) :
    (Site L → ℝ) × (Site L → ℝ) := by
  classical
  exact (fun z => if h : ∃ b, cellEmb L o (cutBond_locPlane Lc b) = z then
      Sum.elim ℓ.1 ℓ.2.1 h.choose else w.1 z,
    fun z => if z = o then ℓ.2.2 else w.2 z)

/-- The local data of a cell state and window streets (the maps of `insertLaw`): potential
`sqPot` on `𝒟` (root shifted on the marked branch), streets on `ℬ`, strength `σ t` or `0`. -/
def cutBond_local (Lc : ℕ) (σ : ℝ) (t : (Bool × CellCoord Lc) × (ℝ × ℝ))
    (g : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ)) :
    (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ :=
  if t.1.1 = true then (sqPot Lc (rootShift Lc t.2.2 t.1.2) g.1, g.2, σ * t.2.1)
  else (sqPot Lc t.1.2 g.1, g.2, 0)

section PlaceLemmas

variable {L Lc : ℕ} [NeZero L]

private theorem cutBond_place_loc (hLc : 1 ≤ Lc) (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (o : Site L)
    (w : (Site L → ℝ) × (Site L → ℝ))
    (ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ) (b) :
    (cutBond_place L Lc o w ℓ).1 (cellEmb L o (cutBond_locPlane Lc b)) =
      Sum.elim ℓ.1 ℓ.2.1 b := by
  have hinj := cutBond_locEmb_inj hLc hL o
  unfold cutBond_place
  simp only
  rw [dite_eq_left_of_eq_true (eq_true ⟨b, rfl⟩)]
  congr 1
  exact hinj (Exists.choose_spec (p := fun b' => cellEmb L o (cutBond_locPlane Lc b') =
    cellEmb L o (cutBond_locPlane Lc b)) ⟨b, rfl⟩)

private theorem cutBond_place_out (o : Site L) (w : (Site L → ℝ) × (Site L → ℝ))
    (ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ) (z : Site L)
    (hz : z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)) :
    (cutBond_place L Lc o w ℓ).1 z = w.1 z := by
  unfold cutBond_place
  simp only
  rw [dite_eq_right_of_eq_false (eq_false fun ⟨b, hb⟩ => hz (by
    rw [Finset.mem_image]; exact ⟨b, Finset.mem_univ _, hb⟩))]

private theorem cutBond_upd_pos {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (S : Finset ι)
    (y : S → ℝ) {i : ι} (h : i ∈ S) : Function.updateFinset x S y i = y ⟨i, h⟩ := by
  rw [Function.updateFinset, dite_eq_left_of_eq_true (eq_true h)]

private theorem cutBond_upd_neg {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (S : Finset ι)
    (y : S → ℝ) {i : ι} (h : i ∉ S) : Function.updateFinset x S y i = x i := by
  rw [Function.updateFinset, dite_eq_right_of_eq_false (eq_false h)]

/-- The potential on `𝒟` at a cell slot is the cell coordinate. -/
private theorem cutBond_sqPot_slot (hLc : 1 ≤ Lc) (y : CellCoord Lc)
    (g : SqIdx (8 * Lc) → ℝ) (s : CellSlot Lc) (i : SqIdx (8 * Lc))
    (h : slotPlane Lc s = sqPlane (8 * Lc) i) : sqPot Lc y g i = y s := by
  have hinj := cutBond_slotPlane_inj Lc hLc
  unfold sqPot
  split_ifs with h'
  · exact congrArg y (hinj (h'.choose_spec.trans h.symm))
  · exact absurd ⟨s, h⟩ h'

/-- The potential on `𝒟` off the cell slots is the street value. -/
private theorem cutBond_sqPot_street (y : CellCoord Lc) (g : SqIdx (8 * Lc) → ℝ)
    (i : SqIdx (8 * Lc)) (h : ¬ ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i) :
    sqPot Lc y g i = g i := by
  unfold sqPot
  split_ifs
  rfl

/-- Resampling the cell of `o` and the window streets changes the placement only in the window
(§39.2.2): the result is `cutBond_place` of the local data. -/
private theorem cutBond_em_window {P : ℕ} {c₀ : Site L} (hLc : 1 ≤ Lc)
    (hP : 90 * Lc + 3 ≤ P) (hPL : P ∣ L) (hL : 20 * (8 * Lc + 1) + 3 ≤ L) (σ : ℝ)
    (o : candSet L P c₀) (c : candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ))
    (s : Site L → ℝ) (t : (Bool × CellCoord Lc) × (ℝ × ℝ))
    (y : ↥(Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)) → ℝ) :
    exposedMap L Lc P c₀ σ (Function.update c o t, Function.updateFinset s _ y) =
      cutBond_place L Lc o (exposedMap L Lc P c₀ σ (c, s))
        (cutBond_local Lc σ t
          (fun i => y ⟨cellEmb L o (cutBond_locPlane Lc (Sum.inl i)),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
          fun q => y ⟨cellEmb L o (cutBond_locPlane Lc (Sum.inr q)),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)) := by
  classical
  have hP' : 22 * Lc + 3 ≤ P := by omega
  have hL' : 20 * (Lc + 1) + 3 ≤ L := by omega
  have hdist := cutBond_loc_dist Lc hLc
  have hmem := cutBond_loc_mem Lc hLc
  have hpd : ∀ b, planeDist (cutBond_locPlane Lc b) 0 ≤ 80 * Lc + 1 := by
    rintro (i | q)
    · exact ((hdist.1 i).2).trans (by omega)
    · exact (hdist.2 q).2
  have hupd : ∀ c' : candSet L P c₀, c' ≠ o → Function.update c o t c' = c c' :=
    fun c' h => Function.update_of_ne h _ _
  ext z
  · -- the potential
    by_cases hzw : z ∈ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hzw
      rw [cutBond_place_loc hLc hL]
      have hslot : ∀ p : candSet L P c₀ × CellSlot Lc,
          cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = cellEmb L o (cutBond_locPlane Lc b) →
          p.1 = o ∧ slotPlane Lc p.2 = cutBond_locPlane Lc b := by
        intro p hp
        obtain ⟨h1, h2⟩ := cutBond_window_slot hLc hP hPL hL o.property p.1.property (hmem b)
          (hpd b) hp
        exact ⟨Subtype.ext h1, h2⟩
      by_cases hs : ∃ p : candSet L P c₀ × CellSlot Lc,
          cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = cellEmb L o (cutBond_locPlane Lc b)
      · obtain ⟨p, hp⟩ := hs
        obtain ⟨h1, h2⟩ := hslot p hp
        rcases b with i | q
        · rw [← hp, cutBond_em_slot hLc hP' hPL hL']
          simp only [h1, Function.update_self, Sum.elim_inl, cutBond_local]
          have h2' : slotPlane Lc p.2 = sqPlane (8 * Lc) i := h2
          rcases ht : t.1.1 with _ | _
          · simp only [Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
            rw [cutBond_sqPot_slot hLc _ _ p.2 i h2']
          · simp only [↓reduceIte]
            rw [cutBond_sqPot_slot hLc _ _ p.2 i h2']
            rcases hp2 : p.2 with _ | s'
            · simp [rootShift]
            · simp [rootShift]
        · exfalso
          have := (cutBond_layer_bd (by omega : 1 ≤ 8 * Lc) q).2.1
          have h3 := cutBond_slot_dist Lc hLc p.2
          have h2' : slotPlane Lc p.2 = layerSite (8 * Lc) q := h2
          rw [h2'] at h3
          omega
      · rw [cutBond_em_street σ _ _ hs]
        dsimp only
        rw [cutBond_upd_pos s _ y hzw]
        rcases b with i | q
        · have hns : ¬ ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i := by
            rintro ⟨s₁, hs₁⟩
            exact hs ⟨(o, s₁), by rw [hs₁]; rfl⟩
          unfold cutBond_local
          split_ifs
          · dsimp only [Sum.elim_inl]; rw [cutBond_sqPot_street _ _ i hns]
          · dsimp only [Sum.elim_inl]; rw [cutBond_sqPot_street _ _ i hns]
        · unfold cutBond_local
          split_ifs
          · dsimp only [Sum.elim_inr]
          · dsimp only [Sum.elim_inr]
    · rw [cutBond_place_out (Lc := Lc) (o : Site L) (exposedMap L Lc P c₀ σ (c, s)) _ z hzw]
      by_cases hs : ∃ p : candSet L P c₀ × CellSlot Lc,
          cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z
      · obtain ⟨p, hp⟩ := hs
        have hpo : p.1 ≠ o := by
          intro h
          obtain ⟨i, hi⟩ := cutBond_slot_in Lc hLc p.2
          apply hzw
          rw [← hp, h, Finset.mem_image]
          exact ⟨Sum.inl i, Finset.mem_univ _, by simp [cutBond_locPlane, hi]⟩
        rw [← hp, cutBond_em_slot hLc hP' hPL hL', cutBond_em_slot hLc hP' hPL hL']
        simp only [hupd _ hpo]
      · rw [cutBond_em_street σ _ _ hs, cutBond_em_street σ _ _ hs]
        exact cutBond_upd_neg s _ y hzw
  · -- the strength
    simp only [exposedMap, cutBond_place]
    by_cases hz : z = o
    · subst hz
      simp only [↓reduceIte, Subtype.coe_eta, o.property, dite_true, Function.update_self,
        cutBond_local]
      split_ifs <;> rfl
    · simp only [hz, ↓reduceIte]
      by_cases h1 : z ∈ candSet L P c₀
      · have hne : (⟨z, h1⟩ : candSet L P c₀) ≠ o := fun h => hz (congrArg Subtype.val h)
        simp only [h1, dite_true, hupd _ hne]
      · simp only [h1, dite_false]

end PlaceLemmas

/-! ### The bond neighbourhood (§39.3.4) -/

section BondGeom

variable {L : ℕ} [NeZero L]

private theorem cutBond_near (x : Site L) (p : Plane) :
    torusDist (cellEmb L x p) x ≤ planeDist p 0 := by
  have h := cutBond_emb_dist x p 0
  have e0 : cellEmb L x 0 = x := by simp [cellEmb]
  rwa [e0] at h

private theorem cutBond_near' (x : Site L) (a b : ℤ) (z : Site L)
    (hz : z = x + ((a : ZMod L), (b : ZMod L))) : torusDist z x ≤ max a.natAbs b.natAbs := by
  have h := cutBond_near x (a, b)
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  rw [hz]; exact h

/-- The sites of `bondNbhd` lie within `2` of `x` and within `3` of `y`. -/
private theorem cutBond_bnd_near {x y z : Site L} (hy : y = x + (1, 0) ∨ y = x + (0, 1))
    (hz : z ∈ bondNbhd L x y) : torusDist z x ≤ 2 ∧ torusDist z y ≤ 3 := by
  have hxy : torusDist y x ≤ 1 := by
    rcases hy with rfl | rfl
    · exact (cutBond_near' x 1 0 _ (by simp)).trans (by simp)
    · exact (cutBond_near' x 0 1 _ (by simp)).trans (by simp)
  have hzx : torusDist z x ≤ 2 := by
    have key : ∀ a b : ℤ, max a.natAbs b.natAbs ≤ 2 →
        z = x + ((a : ZMod L), (b : ZMod L)) → torusDist z x ≤ 2 :=
      fun a b hab h => (cutBond_near' x a b z h).trans hab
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
  have := cutBond_dist_triangle z x y
  rw [cutBond_dist_comm x y] at this
  omega

/-- A site within `60 L_c` of `o` is a site of the square `𝒟` about `o`. -/
private theorem cutBond_win_rep {Lc : ℕ} (hLc : 1 ≤ Lc) (o z : Site L)
    (h : torusDist z o ≤ 60 * Lc) :
    ∃ i : SqIdx (8 * Lc), cellEmb L o (cutBond_locPlane Lc (Sum.inl i)) = z ∧
      planeDist (sqPlane (8 * Lc) i) 0 = torusDist z o := by
  obtain ⟨p, hp, hd⟩ := cutBond_emb_rep o z
  by_cases h0 : p = 0
  · refine ⟨none, ?_, ?_⟩
    · rw [← hp, h0]; rfl
    · rw [← hd, h0]; rfl
  · have hmem : p ∈ punctSet (8 * Lc) := by
      refine Finset.mem_erase.2 ⟨h0, (cutBond_mem_cell _ p).2 ?_⟩
      have h' : planeDist p 0 ≤ 60 * Lc := hd ▸ h
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at h'
      omega
    exact ⟨some ⟨p, hmem⟩, hp, hd⟩

end BondGeom

/-! ### Product laws and marginals -/

section Marginals

/-- Resampling the coordinates in `B` of a fixed vector `w₀` from `ν`: the law is the product of
`ν` on `B` and Dirac masses off `B`. -/
private theorem cutBond_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (B : Finset ι) (w₀ : ι → ℝ) :
    Measure.map (fun y => Function.updateFinset w₀ B y) (Measure.pi fun _ : B => ν) =
      Measure.pi fun z => if z ∈ B then ν else Measure.dirac (w₀ z) := by
  classical
  have : ∀ z, SigmaFinite (if z ∈ B then ν else Measure.dirac (w₀ z)) := fun z => by
    split_ifs <;> infer_instance
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_updateFinset (MeasurableSet.univ_pi hs)]
  have hprod : ∏ z, (if z ∈ B then ν else Measure.dirac (w₀ z)) (s z) =
      (∏ i : B, ν (s i)) * if ∀ z ∉ B, w₀ z ∈ s z then 1 else 0 := by
    have e : ∀ z, (if z ∈ B then ν else Measure.dirac (w₀ z)) (s z) =
        if z ∈ B then ν (s z) else Measure.dirac (w₀ z) (s z) := fun z => by
      split_ifs <;> rfl
    rw [Finset.prod_congr rfl fun z _ => e z, Finset.prod_ite]
    congr 1
    · rw [Finset.filter_univ_mem, Finset.prod_coe_sort B (fun z => ν (s z))]
    · split_ifs with h
      · exact Finset.prod_eq_one fun z hz => by
          rw [Measure.dirac_apply' _ (hs z), Set.indicator_of_mem
            (h z (Finset.mem_filter.1 hz).2)]
          rfl
      · obtain ⟨z, hzB, hz⟩ : ∃ z, z ∉ B ∧ w₀ z ∉ s z := by
          by_contra h'
          exact h fun z hz => by_contra fun h'' => h' ⟨z, hz, h''⟩
        exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ z, hzB⟩) (by
          rw [Measure.dirac_apply' _ (hs z), Set.indicator_of_notMem hz])
  rw [hprod]
  split_ifs with h
  · have hpre : (fun y => Function.updateFinset w₀ B y) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : B => s i := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hy i
        have := hy i
        rwa [cutBond_upd_pos w₀ B y i.property] at this
      · intro hy z
        by_cases hz : z ∈ B
        · rw [cutBond_upd_pos w₀ B y hz]; exact hy ⟨z, hz⟩
        · rw [cutBond_upd_neg w₀ B y hz]; exact h z hz
    rw [hpre, Measure.pi_pi, mul_one]
  · obtain ⟨z, hzB, hz⟩ : ∃ z, z ∉ B ∧ w₀ z ∉ s z := by
      by_contra h'
      exact h fun z hz => by_contra fun h'' => h' ⟨z, hz, h''⟩
    have hpre : (fun y => Function.updateFinset w₀ B y) ⁻¹' Set.univ.pi s = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false]
      intro hy
      have := hy z
      rw [cutBond_upd_neg w₀ B y hzB] at this
      exact hz this
    rw [hpre, measure_empty, mul_zero]

/-- Integrating out the coordinates in `S` of a probability product does not change the
integral. -/
private theorem cutBond_lint_marg {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (S : Finset ι) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂Measure.pi (fun _ : ι => ν) =
      ∫⁻ s, ∫⁻ y, f (Function.updateFinset s S y) ∂Measure.pi (fun _ : S => ν)
        ∂Measure.pi (fun _ : ι => ν) := by
  have hg : Measurable (∫⋯∫⁻_S, f ∂fun _ => ν) := hf.lmarginal _
  refine lintegral_eq_of_lmarginal_eq S hf hg ?_
  funext x
  change (∫⋯∫⁻_S, f ∂fun _ => ν) x = ∫⁻ y, (∫⋯∫⁻_S, f ∂fun _ => ν)
    (Function.updateFinset x S y) ∂Measure.pi (fun _ : S => ν)
  have hc : ∀ y : S → ℝ, (∫⋯∫⁻_S, f ∂fun _ => ν) (Function.updateFinset x S y) =
      (∫⋯∫⁻_S, f ∂fun _ => ν) x := fun y =>
    lmarginal_congr _ _ fun i hi => by rw [cutBond_upd_neg x S y hi]
  simp only [hc, lintegral_const, measure_univ, mul_one]

/-- Integrating out the street coordinates in `S` inside a product with the cells. -/
private theorem cutBond_marg_eq {κ α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] (Mc : Measure (κ → α)) [SigmaFinite Mc] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (S : Finset ι)
    {G : (κ → α) × (ι → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun p : (κ → α) × (ι → ℝ) =>
      ∫⁻ y, G (p.1, Function.updateFinset p.2 S y) ∂Measure.pi (fun _ : S => ν)) ∧
    ∫⁻ p, G p ∂Mc.prod (Measure.pi fun _ : ι => ν) = ∫⁻ p, ∫⁻ y,
      G (p.1, Function.updateFinset p.2 S y) ∂Measure.pi (fun _ : S => ν)
        ∂Mc.prod (Measure.pi fun _ : ι => ν) := by
  have hm : Measurable (fun p : (κ → α) × (ι → ℝ) =>
      ∫⁻ y, G (p.1, Function.updateFinset p.2 S y) ∂Measure.pi (fun _ : S => ν)) := by
    refine Measurable.lintegral_prod_right' (f := fun q : ((κ → α) × (ι → ℝ)) × (S → ℝ) =>
      G (q.1.1, Function.updateFinset q.1.2 S q.2)) ?_
    exact hG.comp (measurable_fst.fst.prodMk
      (measurable_updateFinset'.comp (measurable_fst.snd.prodMk measurable_snd)))
  refine ⟨hm, ?_⟩
  rw [lintegral_prod _ hG.aemeasurable, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun c => ?_
  exact cutBond_lint_marg ν S (hG.comp (measurable_const.prodMk measurable_id))

/-- Comparison through the marginal in one cell `o` and the street coordinates `S`, for cell
laws `m c` that may differ from cell to cell. -/
private theorem cutBond_dm_le {κ α ι : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι] (m : κ → Measure α) [∀ c, SigmaFinite (m c)] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (o : κ) (S : Finset ι)
    {H H' : (κ → α) × (ι → ℝ) → ℝ≥0∞} (hH : Measurable H) (hH' : Measurable H')
    (hle : ∀ c s, ∫⁻ t, ∫⁻ y, H (Function.update c o t, Function.updateFinset s S y)
        ∂Measure.pi (fun _ : S => ν) ∂m o ≤
      ∫⁻ t, ∫⁻ y, H' (Function.update c o t, Function.updateFinset s S y)
        ∂Measure.pi (fun _ : S => ν) ∂m o) :
    ∫⁻ p, H p ∂(Measure.pi m).prod (Measure.pi fun _ : ι => ν) ≤
      ∫⁻ p, H' p ∂(Measure.pi m).prod (Measure.pi fun _ : ι => ν) := by
  obtain ⟨hm, e⟩ := cutBond_marg_eq (Measure.pi m) ν S hH
  obtain ⟨hm', e'⟩ := cutBond_marg_eq (Measure.pi m) ν S hH'
  rw [e, e', lintegral_prod_symm _ hm.aemeasurable, lintegral_prod_symm _ hm'.aemeasurable]
  refine lintegral_mono fun s => ?_
  refine lintegral_le_of_lmarginal_le {o} (hm.comp (measurable_id.prodMk measurable_const))
    (hm'.comp (measurable_id.prodMk measurable_const)) ?_
  intro c
  rw [lmarginal_singleton, lmarginal_singleton]
  exact hle c s

/-- The product law on the image of an injective `emb : D ⊕ B → ι`, read through `emb`, is the
product of the laws on `D` and on `B`. -/
private theorem cutBond_pi_window {ι D B : Type*} [DecidableEq ι] [Fintype D]
    [Fintype B] (ν : Measure ℝ) [IsProbabilityMeasure ν] {emb : D ⊕ B → ι}
    (hemb : Function.Injective emb) (F : (D → ℝ) × (B → ℝ) → ℝ≥0∞) :
    ∫⁻ y, F (fun i => y ⟨emb (Sum.inl i), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        fun q => y ⟨emb (Sum.inr q), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        ∂Measure.pi (fun _ : ↥(Finset.univ.image emb) => ν) =
      ∫⁻ p, F p ∂(Measure.pi fun _ : D => ν).prod (Measure.pi fun _ : B => ν) := by
  let e : D ⊕ B ≃ ↥(Finset.univ.image emb) := Equiv.ofBijective
    (fun a => ⟨emb a, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun a b h => hemb (congrArg Subtype.val h), fun ⟨z, hz⟩ => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz; exact ⟨a, rfl⟩⟩
  have h1 := measurePreserving_piCongrLeft (fun _ : ↥(Finset.univ.image emb) => ν) e
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : D ⊕ B => ν)
  rw [← h1.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    ← h2.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun z => ?_
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e z (Sum.inl i)
  · exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e z (Sum.inr q)

end Marginals

section Transfer

variable {L Lc P : ℕ} [NeZero L] {c₀ : Site L}

/-- Resampling street values off the cell slots changes only the potential there. -/
private theorem cutBond_em_bnd (σ : ℝ) (B : Finset (Site L))
    (hB : ∀ z ∈ B, ¬ ∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z)
    (c : candSet L P c₀ → (Bool × CellCoord Lc) × (ℝ × ℝ)) (s : Site L → ℝ) (y : B → ℝ) :
    exposedMap L Lc P c₀ σ (c, Function.updateFinset s B y) =
      (Function.updateFinset (exposedMap L Lc P c₀ σ (c, s)).1 B y,
        (exposedMap L Lc P c₀ σ (c, s)).2) := by
  refine Prod.ext (funext fun z => ?_) rfl
  dsimp only
  by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z
  · have hzB : z ∉ B := fun h => hB z h hz
    rw [cutBond_upd_neg _ B y hzB]
    unfold exposedMap
    simp only
    rw [dite_eq_left_of_eq_true (eq_true hz), dite_eq_left_of_eq_true (eq_true hz)]
  · rw [cutBond_em_street σ _ z hz]
    dsimp only
    by_cases hzB : z ∈ B
    · rw [cutBond_upd_pos _ B y hzB, cutBond_upd_pos _ B y hzB]
    · rw [cutBond_upd_neg _ B y hzB, cutBond_upd_neg _ B y hzB,
        cutBond_em_street σ _ z hz]

/-- Transfer of a bound in the street values on `B` (off the cell slots) to the exposed law. -/
private theorem cutBond_transfer (σ : ℝ)
    (m : candSet L P c₀ → Measure ((Bool × CellCoord Lc) × (ℝ × ℝ)))
    [∀ c, SigmaFinite (m c)] (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : Finset (Site L))
    (hB : ∀ z ∈ B, ¬ ∃ p : candSet L P c₀ × CellSlot Lc,
      cellEmb L (p.1 : Site L) (slotPlane Lc p.2) = z)
    {H H' : (Site L → ℝ) × (Site L → ℝ) → ℝ≥0∞} (hH : Measurable H) (hH' : Measurable H')
    (K : ℝ≥0∞)
    (hle : ∀ w : (Site L → ℝ) × (Site L → ℝ),
      ∫⁻ v, H (v, w.2) ∂Measure.pi (fun z => if z ∈ B then ν else Measure.dirac (w.1 z)) ≤
        K * ∫⁻ v, H' (v, w.2) ∂Measure.pi (fun z => if z ∈ B then ν else Measure.dirac (w.1 z))) :
    ∫⁻ w, H w ∂((Measure.pi m).prod
        (Measure.pi fun _ : Site L => ν)).map (exposedMap L Lc P c₀ σ) ≤
      K * ∫⁻ w, H' w ∂((Measure.pi m).prod
        (Measure.pi fun _ : Site L => ν)).map (exposedMap L Lc P c₀ σ) := by
  have hem := exposedMap_measurable L Lc P c₀ σ
  rw [lintegral_map hH hem, lintegral_map hH' hem]
  obtain ⟨hm, e⟩ := cutBond_marg_eq (Measure.pi m) ν B (hH.comp hem)
  obtain ⟨hm', e'⟩ := cutBond_marg_eq (Measure.pi m) ν B (hH'.comp hem)
  simp only [Function.comp_def] at e e' hm'
  rw [e, e', ← lintegral_const_mul _ hm']
  refine lintegral_mono fun p => ?_
  have key : ∀ G : (Site L → ℝ) × (Site L → ℝ) → ℝ≥0∞, Measurable G →
      ∫⁻ y, G (exposedMap L Lc P c₀ σ (p.1, Function.updateFinset p.2 B y))
        ∂Measure.pi (fun _ : B => ν) =
      ∫⁻ v, G (v, (exposedMap L Lc P c₀ σ p).2) ∂Measure.pi (fun z => if z ∈ B then ν else
        Measure.dirac ((exposedMap L Lc P c₀ σ p).1 z)) := by
    intro G hG
    rw [← cutBond_pi_update, lintegral_map
      (f := fun v => G (v, (exposedMap L Lc P c₀ σ p).2))
      (hG.comp (measurable_id.prodMk measurable_const)) measurable_updateFinset]
    refine lintegral_congr fun y => ?_
    rw [cutBond_em_bnd σ B hB p.1 p.2 y]
  rw [key H hH, key H' hH']
  exact hle _

end Transfer

section WindowSol

variable {L : ℕ} [NeZero L] {Lc : ℕ}

/-- Entries of `Ĥ - E - iD - iδ` depend on the potential and damping only on the diagonal. -/
private theorem cutBond_arg_congr {v v' a a' : Site L → ℝ} {E δ : ℝ} {z z' : Site L}
    (h : z = z' → v z = v' z ∧ a z = a' z) :
    scatArg (torusHam L v) a E δ z z' = scatArg (torusHam L v') a' E δ z z' := by
  rw [cutBond_arg_apply, cutBond_arg_apply]
  by_cases hz : z = z'
  · obtain ⟨h1, h2⟩ := h hz
    simp only [hz, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2]
  · simp only [hz, ↓reduceIte]

/-- The exterior blocks of `Ĥ - E - iD - iδ` (§39.2.2) depend only on the exterior data. -/
private theorem cutBond_sdata_congr (o : Site L) {v v' a a' : Site L → ℝ} (E δ : ℝ)
    (hv : ∀ z, z ∉ Finset.univ.image (fun b => cellEmb L o (cutBond_locPlane Lc b)) →
      v z = v' z ∧ a z = a' z) :
    (Matrix.of fun q (e : {z // z ∉ Finset.univ.image
        fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
      scatArg (torusHam L v) a E δ (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e) =
      (Matrix.of fun q (e : {z // z ∉ Finset.univ.image
          fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
        scatArg (torusHam L v') a' E δ (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e) ∧
    ((scatArg (torusHam L v) a E δ).submatrix Subtype.val Subtype.val :
      Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)}
        {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)} ℂ) =
      (scatArg (torusHam L v') a' E δ).submatrix Subtype.val Subtype.val := by
  constructor
  · ext q e
    simp only [Matrix.of_apply]
    refine cutBond_arg_congr fun h => absurd ?_ e.property
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · ext e e'
    simp only [Matrix.submatrix_apply]
    exact cutBond_arg_congr fun h => hv e e.property

/-- The window values of `G_δ` for the placement of local data into a fixed exterior `w₀`
(§39.2.2): they are the local solutions with `T` and `k` fixed by the exterior, and
`δ ‖k‖² ≤ 16 |ℬ|`. -/
private theorem cutBond_window_sol (hLc : 1 ≤ Lc) (hL : 20 * (8 * Lc + 1) + 3 ≤ L)
    (o : Site L) (w₀ : (Site L → ℝ) × (Site L → ℝ)) (γ : Site L → ℝ) (hγ : ∀ z, 0 ≤ γ z)
    (hw₀ : ∀ z, z ≠ o → 0 ≤ w₀.2 z)
    (hw₀' : ∀ i, i ≠ none → w₀.2 (cellEmb L o (sqPlane (8 * Lc) i)) = 0)
    (E : ℝ) {δ : ℝ} (hδ : 0 < δ) (j : Site L)
    (hj : ∀ b, cellEmb L o (cutBond_locPlane Lc b) ≠ j) :
    ∃ (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
      (k : LayerIdx (80 * (8 * Lc) - 12) → ℂ), Tᵀ = T ∧ AbsorbsOn T 1 δ ∧
      δ * vecSq k ≤ Fintype.card (LayerIdx (80 * (8 * Lc) - 12)) * 4 ^ 2 ∧
      ∀ (ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ)
        (Z : Finset (Site L)), 0 ≤ ℓ.2.2 →
        (∀ z ∈ Z, ∃ i, cellEmb L o (sqPlane (8 * Lc) i) = z) → ∀ b,
        (scatResolvent (torusHam L (cutBond_place L Lc o w₀ ℓ).1)
          ((cutBond_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ *ᵥ
          Pi.single j (Real.sqrt (w₀.2 j + γ j) : ℂ)) (cellEmb L o (cutBond_locPlane Lc b)) =
        localSol (8 * Lc) ℓ.1 E (fun i => δ + γ (cellEmb L o (sqPlane (8 * Lc) i)) +
          (if i = none then ℓ.2.2 else 0) +
          (if cellEmb L o (sqPlane (8 * Lc) i) ∈ Z then 1 else 0)) T ℓ.2.1 k b := by
  classical
  have hinj := cutBond_locEmb_inj hLc hL o
  have ho : cellEmb L o (cutBond_locPlane Lc (Sum.inl none)) = o := by
    simp [cutBond_locPlane, sqPlane, cellEmb]
  have hjo : j ≠ o := fun h => hj (Sum.inl none) (ho.trans h.symm)
  have hWmem : ∀ b, cellEmb L o (cutBond_locPlane Lc b) ∈
      Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b) :=
    fun b => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hoW' : o ∈ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b) := by
    have := hWmem (Sum.inl none)
    rwa [ho] at this
  have hoW : ∀ z, z ∉ (Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)) →
      z ≠ o := fun z hz h => hz (by subst h; exact hoW')
  have hpl2 : ∀ ℓ z, (cutBond_place L Lc o w₀ ℓ).2 z = if z = o then ℓ.2.2 else w₀.2 z :=
    fun ℓ z => rfl
  have hf : ∀ b, Pi.single (M := fun _ => ℂ) j (Real.sqrt (w₀.2 j + γ j) : ℂ)
      (cellEmb L o (cutBond_locPlane Lc b)) = 0 := fun b => Pi.single_eq_of_ne (hj b) _
  set ℓ₀ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ := (0, 0, 0)
    with hℓ₀
  -- the step for given `T`, `k` built from the reference placement `ℓ₀`
  have gen : ∀ (ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ)
      (Z : Finset (Site L)), 0 ≤ ℓ.2.2 →
      (∀ z ∈ Z, ∃ i, cellEmb L o (sqPlane (8 * Lc) i) = z) →
      ∀ (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
        (k : LayerIdx (80 * (8 * Lc) - 12) → ℂ),
      (∀ q q', T q q' =
        scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ₀).1)
          ((cutBond_place L Lc o w₀ ℓ₀).2 + γ) E δ
          (cellEmb L o (cutBond_locPlane Lc (Sum.inr q)))
          (cellEmb L o (cutBond_locPlane Lc (Sum.inr q'))) -
          (if q = q' then ((ℓ₀.2.1 q : ℝ) : ℂ) else 0) -
        (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
              scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ₀).1)
                ((cutBond_place L Lc o w₀ ℓ₀).2 + γ) E δ
                (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e) *
          ((scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ₀).1)
              ((cutBond_place L Lc o w₀ ℓ₀).2 + γ) E δ).submatrix Subtype.val Subtype.val :
            Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)}
              {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)} ℂ)⁻¹ *
          (Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
              scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ₀).1)
                ((cutBond_place L Lc o w₀ ℓ₀).2 + γ) E δ
                (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e)ᵀ : Matrix _ _ ℂ) q q')) →
      k = -((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
              scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ₀).1)
                ((cutBond_place L Lc o w₀ ℓ₀).2 + γ) E δ
                (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e) *ᵥ
          (((scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ₀).1)
              ((cutBond_place L Lc o w₀ ℓ₀).2 + γ) E δ).submatrix Subtype.val Subtype.val :
            Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)}
              {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)} ℂ)⁻¹ *ᵥ
            fun e => Pi.single (M := fun _ => ℂ) j (Real.sqrt (w₀.2 j + γ j) : ℂ) e)) →
      (∀ b, (scatResolvent (torusHam L (cutBond_place L Lc o w₀ ℓ).1)
          ((cutBond_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ *ᵥ
          Pi.single j (Real.sqrt (w₀.2 j + γ j) : ℂ)) (cellEmb L o (cutBond_locPlane Lc b)) =
        localSol (8 * Lc) ℓ.1 E (fun i => δ + γ (cellEmb L o (sqPlane (8 * Lc) i)) +
          (if i = none then ℓ.2.2 else 0) +
          (if cellEmb L o (sqPlane (8 * Lc) i) ∈ Z then 1 else 0)) T ℓ.2.1 k b) ∧
      Tᵀ = T ∧ AbsorbsOn T 1 δ ∧
      δ * vecSq k ≤ Fintype.card (LayerIdx (80 * (8 * Lc) - 12)) * 4 ^ 2 := by
    intro ℓ Z hℓ hZ T k hT hk
    have hZW : ∀ z ∈ Z, z ∈ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b) := by
      intro z hz
      obtain ⟨i, rfl⟩ := hZ z hz
      exact hWmem (Sum.inl i)
    have ha : ∀ z, 0 ≤ ((cutBond_place L Lc o w₀ ℓ).2 + γ +
        fun z => if z ∈ Z then (1 : ℝ) else 0) z := by
      intro z
      simp only [Pi.add_apply, hpl2]
      have h1 : 0 ≤ if z = o then ℓ.2.2 else w₀.2 z := by
        split_ifs with h
        · exact hℓ
        · exact hw₀ z h
      have h2 : (0 : ℝ) ≤ if z ∈ Z then 1 else 0 := by split_ifs <;> norm_num
      linarith [hγ z]
    have hv : ∀ z, z ∉ Finset.univ.image (fun b => cellEmb L o (cutBond_locPlane Lc b)) →
        (cutBond_place L Lc o w₀ ℓ).1 z = (cutBond_place L Lc o w₀ ℓ₀).1 z ∧
        ((cutBond_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then (1 : ℝ) else 0) z =
          ((cutBond_place L Lc o w₀ ℓ₀).2 + γ) z := by
      intro z hz
      refine ⟨by rw [cutBond_place_out o w₀ ℓ z hz, cutBond_place_out o w₀ ℓ₀ z hz], ?_⟩
      have hzZ : z ∉ Z := fun h => hz (hZW z h)
      simp only [Pi.add_apply, hpl2, hoW z hz, hzZ, ↓reduceIte, add_zero]
    obtain ⟨e1, e2⟩ := cutBond_sdata_congr (Lc := Lc) o E δ hv
    have hT' : ∀ q q', T q q' =
        scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ).1)
          ((cutBond_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ
          (cellEmb L o (cutBond_locPlane Lc (Sum.inr q)))
          (cellEmb L o (cutBond_locPlane Lc (Sum.inr q'))) -
          (if q = q' then ((ℓ.2.1 q : ℝ) : ℂ) else 0) -
        (((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
              scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ).1)
                ((cutBond_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ
                (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e) *
          ((scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ).1)
              ((cutBond_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E
                δ).submatrix Subtype.val Subtype.val :
            Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)}
              {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)} ℂ)⁻¹ *
          (Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
              scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ).1)
                ((cutBond_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ
                (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e)ᵀ : Matrix _ _ ℂ) q q') := by
      intro q q'
      rw [hT q q', e1, e2]
      refine congrArg (fun t : ℂ => t - _) ?_
      have hq : ∀ q, cellEmb L o (cutBond_locPlane Lc (Sum.inr q)) ≠ o := by
        intro q h
        have := hinj (h.trans ho.symm)
        exact Sum.inr_ne_inl this
      have hqZ : ∀ q, cellEmb L o (cutBond_locPlane Lc (Sum.inr q)) ∉ Z := by
        intro q h
        obtain ⟨i, hi⟩ := hZ _ h
        exact Sum.inl_ne_inr (hinj hi)
      by_cases hqq : q = q'
      · subst hqq
        rw [cutBond_arg_apply, cutBond_arg_apply]
        simp only [↓reduceIte, Pi.add_apply, hpl2, hq, hqZ, add_zero,
          cutBond_place_loc hLc hL, Sum.elim_inr, hℓ₀, Pi.zero_apply]
        push_cast
        ring
      · simp only [hqq, ↓reduceIte, sub_zero]
        exact cutBond_arg_congr fun h => absurd (Sum.inr_injective (hinj h)) hqq
    have hk' : k = -((Matrix.of fun q (e : {z // z ∉ Finset.univ.image
            fun b => cellEmb L o (cutBond_locPlane Lc b)}) =>
              scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ).1)
                ((cutBond_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E δ
                (cellEmb L o (cutBond_locPlane Lc (Sum.inr q))) e) *ᵥ
          (((scatArg (torusHam L (cutBond_place L Lc o w₀ ℓ).1)
              ((cutBond_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then 1 else 0) E
                δ).submatrix Subtype.val Subtype.val :
            Matrix {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)}
              {z // z ∉ Finset.univ.image fun b => cellEmb L o (cutBond_locPlane Lc b)} ℂ)⁻¹ *ᵥ
            fun e => Pi.single (M := fun _ => ℂ) j (Real.sqrt (w₀.2 j + γ j) : ℂ) e)) := by
      rw [hk, e1, e2]
    have hx : ∀ i, (cutBond_place L Lc o w₀ ℓ).1 (cellEmb L o (sqPlane (8 * Lc) i)) = ℓ.1 i :=
      fun i => cutBond_place_loc hLc hL o w₀ ℓ (Sum.inl i)
    have hD : ∀ i, ((cutBond_place L Lc o w₀ ℓ).2 + γ +
        fun z => if z ∈ Z then (1 : ℝ) else 0) (cellEmb L o (sqPlane (8 * Lc) i)) + δ =
        δ + γ (cellEmb L o (sqPlane (8 * Lc) i)) + (if i = none then ℓ.2.2 else 0) +
          (if cellEmb L o (sqPlane (8 * Lc) i) ∈ Z then 1 else 0) := by
      intro i
      simp only [Pi.add_apply, hpl2]
      rcases i with _ | i
      · have : cellEmb L o (sqPlane (8 * Lc) none) = o := ho
        simp only [this, ↓reduceIte]
        ring
      · have hne : cellEmb L o (sqPlane (8 * Lc) (some i)) ≠ o := by
          intro h
          have h' : cellEmb L o (cutBond_locPlane Lc (Sum.inl (some i))) =
              cellEmb L o (cutBond_locPlane Lc (Sum.inl none)) := h.trans ho.symm
          have := hinj h'
          simp at this
        simp only [hne, ↓reduceIte, hw₀' (some i) (by simp), reduceCtorEq]
        ring
    have hjZ : j ∉ Z := fun h => by
      obtain ⟨i, hi⟩ := hZ j h
      exact hj (Sum.inl i) hi
    have hfj : ‖(Pi.single (M := fun _ => ℂ) j (Real.sqrt (w₀.2 j + γ j) : ℂ)) j‖ ^ 2 ≤
        ((cutBond_place L Lc o w₀ ℓ).2 + γ + fun z => if z ∈ Z then (1 : ℝ) else 0) j + δ := by
      have hx0 : 0 ≤ w₀.2 j + γ j := add_nonneg (hw₀ j hjo) (hγ j)
      simp only [Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hx0, Pi.add_apply, hpl2, hjo, hjZ, ↓reduceIte, add_zero]
      linarith
    exact cutBond_local_sol hLc hL o _ _ ha E hδ ℓ.1 _ ℓ.2.1 hx hD _ hf j hj
      (fun z hz => Pi.single_eq_of_ne hz _) hfj T hT' k hk'
  obtain ⟨-, hTs, hTa, hkb⟩ := gen ℓ₀ ∅ le_rfl (by simp) _ _ (fun q q' => rfl) rfl
  exact ⟨_, _, hTs, hTa, hkb, fun ℓ Z hℓ hZ b => (gen ℓ Z hℓ hZ _ _ (fun q q' => rfl) rfl).1 b⟩

end WindowSol

section CellIns

/-- The potential on `𝒟` is measurable jointly in the cell and the streets. -/
private theorem cutBond_sqPot_comp {α : Type*} [MeasurableSpace α] (Lc : ℕ)
    {y : α → CellCoord Lc} {g : α → SqIdx (8 * Lc) → ℝ} (hy : Measurable y)
    (hg : Measurable g) : Measurable fun a => sqPot Lc (y a) (g a) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i
  · have : (fun a => sqPot Lc (y a) (g a) i) = fun a => y a h.choose := by
      funext a; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp hy
  · have : (fun a => sqPot Lc (y a) (g a) i) = fun a => g a i := by
      funext a; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp hg

/-- The local data of a cell state and window streets are measurable in both. -/
private theorem cutBond_local_meas (Lc : ℕ) (σ : ℝ) :
    Measurable fun x : ((Bool × CellCoord Lc) × (ℝ × ℝ)) ×
        ((SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ)) =>
      cutBond_local Lc σ x.1 x.2 := by
  unfold cutBond_local
  refine Measurable.ite ?_ ?_ ?_
  · exact measurable_fst.fst.fst (measurableSet_singleton true)
  · exact (cutBond_sqPot_comp Lc ((density_rootShift_meas Lc).comp
      (measurable_fst.fst.snd.prodMk measurable_fst.snd.snd)) measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk (measurable_fst.snd.fst.const_mul σ))
  · exact (cutBond_sqPot_comp Lc measurable_fst.fst.snd measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk measurable_const)

/-- The restriction of a cell law `δ_b ⊗ W + δ_{¬b} ⊗ W'` to the branch `b`. -/
private theorem cutBond_restrict_branch {X : Type*} [MeasurableSpace X] (W W' : Measure X)
    [SFinite W] [SFinite W'] (b : Bool) :
    ((Measure.dirac b).prod W + (Measure.dirac (!b)).prod W').restrict {p | p.1 = b} =
      W.map (Prod.mk b) := by
  have hs : MeasurableSet {p : Bool × X | p.1 = b} :=
    measurable_fst (measurableSet_singleton b)
  rw [Measure.restrict_add, Measure.dirac_prod, Measure.dirac_prod,
    Measure.restrict_map measurable_prodMk_left hs,
    Measure.restrict_map measurable_prodMk_left hs]
  have h1 : Prod.mk b ⁻¹' {p : Bool × X | p.1 = b} = Set.univ := by ext; simp
  have h2 : Prod.mk (!b) ⁻¹' {p : Bool × X | p.1 = b} = ∅ := by ext; simp
  rw [h1, h2, Measure.restrict_univ, Measure.restrict_empty, Measure.map_zero, add_zero]

/-- The exposed cell of `o` with i.i.d. window streets has, through `cutBond_local`, the
law `insertLaw` of §39.2.2. -/
private theorem cutBond_cell_ins {χ : ℝ → ℝ} {M D₁ D₂ Db : ℝ} {cc : CellChoice (cellSide M)}
    {st : Measure (ℝ × ℝ)} [IsProbabilityMeasure st]
    {F : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ →
      ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, ∫⁻ g, F (cutBond_local (cellSide M) (markProb M) t g)
        ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) => gaussianReal 0 (Real.toNNReal M⁻¹)).prod
          (gaussLayer (80 * (8 * cellSide M) - 12) M)
        ∂cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) st =
      ∫⁻ ℓ, F ℓ ∂insertLaw χ M D₁ D₂ Db cc st := by
  have : IsProbabilityMeasure (gaussLayer (80 * (8 * (cellSide M)) - 12) M) := by
    unfold gaussLayer; infer_instance
  have hloc := cutBond_local_meas (cellSide M) (markProb M)
  have hΦ : Measurable fun t => ∫⁻ g, F (cutBond_local (cellSide M) (markProb M) t g)
      ∂(Measure.pi fun _ : SqIdx (8 * (cellSide M)) => gaussianReal 0 (Real.toNNReal M⁻¹)).prod
        (gaussLayer (80 * (8 * (cellSide M)) - 12) M) :=
    (hF.comp hloc).lintegral_prod_right'
  set W₁ := volume.withDensity fun y : CellCoord (cellSide M) =>
    ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y) with hW₁
  set W₀ := volume.withDensity fun y : CellCoord (cellSide M) => ENNReal.ofReal (gaussDens M y -
    markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y) with hW₀
  have hstd : stdCellLaw χ M D₁ D₂ Db cc =
      (Measure.dirac true).prod W₁ + (Measure.dirac (!true)).prod W₀ := rfl
  have hstd' : stdCellLaw χ M D₁ D₂ Db cc =
      (Measure.dirac false).prod W₀ + (Measure.dirac (!false)).prod W₁ := by
    rw [hstd, add_comm]; rfl
  have hφ₁ : Measurable fun p : ((CellCoord (cellSide M) × (ℝ × ℝ)) ×
      ((SqIdx (8 * (cellSide M)) → ℝ) × (LayerIdx (80 * (8 * (cellSide M)) - 12) → ℝ))) =>
      (sqPot (cellSide M) (rootShift (cellSide M) p.1.2.2 p.1.1) p.2.1, p.2.2,
        markProb M * p.1.2.1) :=
    (cutBond_sqPot_comp (cellSide M) ((density_rootShift_meas (cellSide M)).comp
      (measurable_fst.fst.prodMk measurable_fst.snd.snd)) measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk (measurable_fst.snd.fst.const_mul _))
  have hφ₀ : Measurable fun p : CellCoord (cellSide M) ×
      ((SqIdx (8 * (cellSide M)) → ℝ) × (LayerIdx (80 * (8 * (cellSide M)) - 12) → ℝ)) =>
      (sqPot (cellSide M) p.1 p.2.1, p.2.2, (0 : ℝ)) :=
    (cutBond_sqPot_comp (cellSide M) measurable_fst measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk measurable_const)
  rw [cellStateLaw, lintegral_add_measure, insertLaw, lintegral_add_measure]
  congr 1
  · conv_lhs => rw [hstd, cutBond_restrict_branch]
    have hm : (W₁.map (Prod.mk true)).prod st = (W₁.prod st).map (Prod.map (Prod.mk true) id) := by
      rw [← Measure.map_prod_map _ _ measurable_prodMk_left measurable_id, Measure.map_id]
    rw [hm, lintegral_map hΦ (measurable_prodMk_left.prodMap measurable_id),
      lintegral_map hF hφ₁]
    exact (lintegral_prod _ (hF.comp hφ₁).aemeasurable).symm
  · conv_lhs => rw [hstd', cutBond_restrict_branch]
    rw [Measure.prod_dirac, Measure.map_map measurable_prodMk_right
      measurable_prodMk_left, lintegral_map hΦ (measurable_prodMk_right.comp
      measurable_prodMk_left), lintegral_map hF hφ₀]
    exact (lintegral_prod _ (hF.comp hφ₀).aemeasurable).symm

/-- The local solution is measurable in the local data when the damping is. -/
private theorem cutBond_meas_lsol (Lc : ℕ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * (8 * Lc) - 12)) (LayerIdx (80 * (8 * Lc) - 12)) ℂ)
    (k : LayerIdx (80 * (8 * Lc) - 12) → ℂ)
    (D : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ → SqIdx (8 * Lc) → ℝ)
    (hD : ∀ i, Measurable fun ℓ => D ℓ i) (b : SqIdx (8 * Lc) ⊕ LayerIdx (80 * (8 * Lc) - 12)) :
    Measurable fun ℓ : (SqIdx (8 * Lc) → ℝ) × (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ =>
      localSol (8 * Lc) ℓ.1 E (D ℓ) T ℓ.2.1 k b := by
  have hA : ∀ i j, Measurable fun ℓ : (SqIdx (8 * Lc) → ℝ) ×
      (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ => localMat (8 * Lc) ℓ.1 E (D ℓ) T ℓ.2.1 i j := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [localMat, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.map_apply,
        Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        have h1 : Measurable fun ℓ : (SqIdx (8 * Lc) → ℝ) ×
            (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ => ℓ.1 i := by fun_prop
        exact measurable_const.add ((Complex.measurable_ofReal.comp (h1.sub_const E)).sub
          (measurable_const.mul (Complex.measurable_ofReal.comp (hD i))))
      · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · simp only [localMat, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        have h1 : Measurable fun ℓ : (SqIdx (8 * Lc) → ℝ) ×
            (LayerIdx (80 * (8 * Lc) - 12) → ℝ) × ℝ => ℓ.2.1 i := by fun_prop
        exact measurable_const.add (Complex.measurable_ofReal.comp h1)
      · exact measurable_const
  unfold localSol
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun b' _ => (cutBond_meas_inv hA b b').mul_const _

end CellIns

section Status

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem cutBond_chi_mem {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (y : ℝ) :
    0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem cutBond_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The law `ν_b` of (37.3) [ph:shift] with cutoff `A > 0` is a probability measure. -/
private theorem cutBond_shiftLaw_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) : IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(A / 2)) (A / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact cutBond_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (cutBond_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- The law `ν_0` of (37.3) [ph:shift] is the point mass at `0`. -/
private theorem cutBond_shiftLaw_zero {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A : ℝ) :
    shiftLaw χ A 0 = Measure.dirac 0 := by
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (χ (y / A)) := by
    obtain ⟨K, hK⟩ := hχ.2.1
    exact ENNReal.measurable_ofReal.comp (hK.continuous.measurable.comp (measurable_div_const A))
  unfold shiftLaw
  simp only [cauchyMeasure_zero_scale, dirac_withDensity' hm, zero_div,
    hχ.2.2.2.1 0 (by norm_num), ENNReal.ofReal_one, one_smul, measure_univ, inv_one]

/-- The status hypothesis of the insertion lemma (39.5) for the time-`s` status of a marked
cell (§46.1.2): the used shift satisfies `|d| ≤ 1` with conditional probability at least `1/2`,
by the tail bound (38.26) once `C σ ≤ 1/2`. -/
private theorem cutBond_clock_hit {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Astar σ τ : ℝ}, 0 < Astar → 0 < σ → σ ≤ Astar → C * σ ≤ 1 / 2 →
      0 ≤ τ → τ < 1 → ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ}, 0 ≤ s →
      (∫ p, p.1 ∂clockStatus χ Astar σ τ n s) / 2 ≤
        ∫ p, (if |p.2| ≤ 1 then p.1 else 0) ∂clockStatus χ Astar σ τ n s := by
  obtain ⟨C, hC, htail⟩ := shift_sum_tail hχ
  refine ⟨C, hC, fun {Astar σ τ} hA hσ hσA hCσ hτ0 hτ1 {n} hn {s} hs => ?_⟩
  have hw : ∀ A : Finset (Fin n), 0 ≤ clockWeight n s A := fun A => by
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    unfold clockWeight
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)
  set f : Finset (Fin n) → (Fin n → ℝ) → ℝ × ℝ := fun A y =>
    (τ + (1 - τ) / n * ((n : ℝ) - A.card), ∑ k, y k) with hf
  have hfm : ∀ A, Measurable (f A) := fun A =>
    measurable_const.prodMk (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : ∀ A : Finset (Fin n), 0 ≤ τ + (1 - τ) / n * ((n : ℝ) - A.card) := fun A => by
    have : (A.card : ℝ) ≤ n := by
      have := A.card_le_univ
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have : 0 ≤ (1 - τ) / n * ((n : ℝ) - A.card) :=
      mul_nonneg (div_nonneg (by linarith) hn0.le) (by linarith)
    linarith
  -- the state law as a product of truncated Cauchy laws
  set b : Finset (Fin n) → Fin n → ℝ≥0 := fun A k =>
    if k ∈ A then (copyStrengths σ τ n k).toNNReal else 0 with hb
  have hstate : ∀ A, stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A =
      Measure.pi fun k => shiftLaw χ Astar (b A k) := fun A => by
    unfold stateLaw
    congr 1
    funext k
    simp only [hb]
    split_ifs
    · rfl
    · exact (cutBond_shiftLaw_zero hχ Astar).symm
  have hpr : ∀ A, IsProbabilityMeasure (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A) :=
    fun A => by
      rw [hstate A]
      have := fun k => cutBond_shiftLaw_prob hχ hA (b A k)
      infer_instance
  have hbs : ∀ A, (∑ k, (b A k : ℝ)) ≤ σ := fun A => by
    have h1 : ∀ k : Fin n, (b A k : ℝ) ≤ σ * (1 - τ) / n := fun k => by
      have hc : copyStrengths σ τ n k = σ * (1 - τ) / n := by simp [copyStrengths, k.2]
      have h0 : 0 ≤ σ * (1 - τ) / n := div_nonneg (mul_nonneg hσ.le (by linarith)) hn0.le
      simp only [hb]
      split_ifs
      · rw [Real.coe_toNNReal _ (hc ▸ h0), hc]
      · simpa using h0
    calc (∑ k, (b A k : ℝ)) ≤ ∑ _k : Fin n, σ * (1 - τ) / n := Finset.sum_le_sum fun k _ => h1 k
      _ = σ * (1 - τ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      _ ≤ σ := by nlinarith
  have hS : MeasurableSet {y : Fin n → ℝ | |∑ k, y k| ≤ 1} :=
    measurableSet_le (continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)) measurable_const
  have hhit : ∀ A, 1 / 2 ≤ (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A).real
      {y : Fin n → ℝ | |∑ k, y k| ≤ 1} := fun A => by
    have hc : {y : Fin n → ℝ | |∑ k, y k| ≤ 1} = {y : Fin n → ℝ | 1 < |∑ k, y k|}ᶜ := by
      ext y; simp
    have hm : MeasurableSet {y : Fin n → ℝ | 1 < |∑ k, y k|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun k _ => measurable_pi_apply k))
    rw [hc, probReal_compl_eq_one_sub hm]
    have h1 := (htail n (b A) σ Astar 1 hA (hbs A) hσA one_pos Finset.univ).1
    rw [← hstate A] at h1
    have h2 : C * min 1 (σ / 1) ≤ C * σ := by
      rw [div_one]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    linarith
  -- the two integrals over the components
  have hG : Measurable fun p : ℝ × ℝ => if |p.2| ≤ 1 then p.1 else 0 :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd)
      measurable_const) measurable_fst measurable_const
  have hGf : ∀ A, (fun y => (fun p : ℝ × ℝ => if |p.2| ≤ 1 then p.1 else 0) (f A y)) =
      Set.indicator {y : Fin n → ℝ | |∑ k, y k| ≤ 1}
        (fun _ => τ + (1 - τ) / n * ((n : ℝ) - A.card)) := fun A => by
    funext y
    simp only [hf, Set.indicator, Set.mem_ofPred_eq]
  have hint1 : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))), Integrable (fun p : ℝ × ℝ => p.1)
      (ENNReal.ofReal (clockWeight n s A) •
        (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A).map (f A)) := by
    intro A _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine (integrable_map_measure measurable_fst.aestronglyMeasurable
      (hfm A).aemeasurable).2 ?_
    exact integrable_const _
  have hint2 : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))),
      Integrable (fun p : ℝ × ℝ => if |p.2| ≤ 1 then p.1 else 0)
      (ENNReal.ofReal (clockWeight n s A) •
        (stateLaw (fun k : Fin n => copyLaw χ Astar σ τ n k) A).map (f A)) := by
    intro A _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine (integrable_map_measure hG.aestronglyMeasurable (hfm A).aemeasurable).2 ?_
    change Integrable (fun y => (fun p : ℝ × ℝ => if |p.2| ≤ 1 then p.1 else 0) (f A y)) _
    rw [hGf A]
    exact (integrable_const _).indicator hS
  unfold clockStatus
  rw [integral_finsetSum_measure hint1, integral_finsetSum_measure hint2, Finset.sum_div]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [integral_smul_measure, integral_smul_measure,
    integral_map (hfm A).aemeasurable measurable_fst.aestronglyMeasurable,
    integral_map (hfm A).aemeasurable hG.aestronglyMeasurable, hGf A,
    integral_indicator_const _ hS, ENNReal.toReal_ofReal (hw A)]
  simp only [hf, integral_const, probReal_univ, smul_eq_mul]
  have := mul_le_mul_of_nonneg_right (hhit A) (ht0 A)
  have := mul_le_mul_of_nonneg_left this (hw A)
  linarith

/-- The relative strength of the time-`s` status lies in `[0, 1]` almost surely. -/
private theorem cutBond_clock_ae (χ : ℝ → ℝ) {Astar σ τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ∀ᵐ p ∂clockStatus χ Astar σ τ n s, 0 ≤ p.1 ∧ p.1 ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : MeasurableSet {p : ℝ × ℝ | ¬(0 ≤ p.1 ∧ p.1 ≤ 1)} :=
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)).compl
  rw [ae_iff]
  unfold clockStatus
  rw [_root_.sum_apply]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [smul_apply, Measure.map_apply (measurable_const.prodMk
    (Finset.measurable_sum _ fun k _ => measurable_pi_apply k)) hS]
  have hc : (A.card : ℝ) ≤ n := by
    have := A.card_le_univ
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ A.card := by positivity
  have h0 : 0 ≤ (1 - τ) / n * ((n : ℝ) - A.card) :=
    mul_nonneg (div_nonneg (by linarith) hn0.le) (by linarith)
  have h1 : (1 - τ) / n * ((n : ℝ) - A.card) ≤ 1 - τ := by
    calc (1 - τ) / n * ((n : ℝ) - A.card) ≤ (1 - τ) / n * n :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hn0.le)
      _ = 1 - τ := div_mul_cancel₀ _ hn0.ne'
  have : (fun y : Fin n → ℝ => (τ + (1 - τ) / n * ((n : ℝ) - A.card), ∑ k, y k)) ⁻¹'
      {p : ℝ × ℝ | ¬(0 ≤ p.1 ∧ p.1 ≤ 1)} = ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    constructor <;> linarith
  rw [this, measure_empty, smul_zero]

end Status

section CellMass

/-- A cell with a status law has the total mass of the cell law. -/
private theorem cutBond_cellState_mass {Lc : ℕ} (μ : Measure (Bool × CellCoord Lc))
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    cellStateLaw μ ν Set.univ = μ Set.univ := by
  have hf : MeasurableSet {p : Bool × CellCoord Lc | p.1 = false} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hd : Disjoint {p : Bool × CellCoord Lc | p.1 = true} {p | p.1 = false} :=
    Set.disjoint_left.2 fun p h1 h2 => by simp_all
  have hu : {p : Bool × CellCoord Lc | p.1 = true} ∪ {p | p.1 = false} = Set.univ := by
    ext p; cases p.1 <;> simp
  rw [cellStateLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.prod_prod]
  simp only [measure_univ, mul_one, Measure.restrict_apply_univ]
  rw [← measure_union hd hf, hu]

/-- Under the exposed law with relative strengths `t ≥ 0` at every candidate and `σ ≥ 0`, all
strengths are nonnegative almost surely. -/
private theorem cutBond_ae_str {L Lc P : ℕ} [NeZero L] (c₀ : Site L) (M σ : ℝ)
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

end CellMass

section BondIns

/-- The sites of `𝒟 ∪ ℬ` lie within `80 L_c + 1` of the centre. -/
private theorem cutBond_loc_near {L : ℕ} [NeZero L] {Lc : ℕ} (hLc : 1 ≤ Lc) (o : Site L)
    (b : SqIdx (8 * Lc) ⊕ LayerIdx (80 * (8 * Lc) - 12)) :
    torusDist (cellEmb L o (cutBond_locPlane Lc b)) o ≤ 80 * Lc + 1 := by
  refine (cutBond_near o _).trans ?_
  have hdist := cutBond_loc_dist Lc hLc
  rcases b with i | q
  · exact ((hdist.1 i).2).trans (by omega)
  · exact (hdist.2 q).2

/-- The insertion step of (39.13) (§39.3.4) with statuses per candidate: under the exposed law,
the mass on `B` of the response with extra damping on `B` is at most `K E a_o |v_o|²` plus twice
`κ' 16 |ℬ|/δ`, given the conditional bound (39.5) at the centre `o` with error `κ' ‖k‖²`. -/
private theorem cutBond_bond_ins {χ : ℝ → ℝ} {M D₁ D₂ Db : ℝ} {cc : CellChoice (cellSide M)}
    (hLc : 1 ≤ cellSide M) {L : ℕ} [NeZero L] (hPL : candPeriod M ∣ L)
    (hL : 1000 * cellSide M ≤ L) (c₀ : Site L) (st : Site L → Measure (ℝ × ℝ))
    [hst : ∀ z, IsProbabilityMeasure (st z)]
    (γ : Site L → ℝ) (hγ : ∀ z, 0 ≤ γ z) (j o : Site L)
    (ho : o ∈ candSet L (candPeriod M) c₀) (hoj : 80 * cellSide M + 1 < torusDist j o)
    (B : Finset (Site L)) (hB : ∀ z ∈ B, torusDist z o ≤ 60 * cellSide M) {δ : ℝ} (hδ : 0 < δ)
    (K κ' : ℝ) (hκ' : 0 ≤ κ')
    (hins : ∀ X : Finset (SqIdx (8 * cellSide M)),
      (∀ i ∈ X, planeDist (sqPlane _ i) 0 ≤ 60 * cellSide M) →
      ∀ T : Matrix (LayerIdx (80 * (8 * cellSide M) - 12))
        (LayerIdx (80 * (8 * cellSide M) - 12)) ℂ, Tᵀ = T → AbsorbsOn T 1 δ →
      ∀ k : LayerIdx (80 * (8 * cellSide M) - 12) → ℂ,
        ∫⁻ w, ENNReal.ofReal (∑ i ∈ X, ‖localSol (8 * cellSide M) w.1 cc.E
            (fun i => δ + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
              (if i = none then w.2.2 else 0) + (if i ∈ X then 1 else 0)) T w.2.1 k
              (Sum.inl i)‖ ^ 2) ∂insertLaw χ M D₁ D₂ Db cc (st o) ≤
          ENNReal.ofReal K * ∫⁻ w, ENNReal.ofReal (w.2.2 * ‖localSol (8 * cellSide M) w.1 cc.E
              (fun i => δ + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
                (if i = none then w.2.2 else 0)) T w.2.1 k (Sum.inl none)‖ ^ 2)
              ∂insertLaw χ M D₁ D₂ Db cc (st o) +
          ENNReal.ofReal (κ' * vecSq k))
    (hμ2 : stdExposed χ M D₁ D₂ Db cc L c₀ st Set.univ ≤ 2) :
    ∫⁻ w, Set.indicator {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z}
        (fun w => ENNReal.ofReal (∑ z ∈ B, ‖(scatResolvent (torusHam L w.1)
          (w.2 + γ + fun z => if z ∈ B then 1 else 0) cc.E δ *ᵥ
          Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) z‖ ^ 2)) w
        ∂stdExposed χ M D₁ D₂ Db cc L c₀ st ≤
      ENNReal.ofReal K * ∫⁻ w, ENNReal.ofReal (w.2 o * ‖(scatResolvent (torusHam L w.1)
          (w.2 + γ) cc.E δ *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) o‖ ^ 2)
        ∂stdExposed χ M D₁ D₂ Db cc L c₀ st +
      2 * ENNReal.ofReal (κ' *
        (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) * 4 ^ 2 / δ)) := by
  classical
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hP : candPeriod M = 100 * cellSide M := rfl
  have hP90 : 90 * cellSide M + 3 ≤ candPeriod M := by rw [hP]; omega
  have hPL' : 0 < candPeriod M := by rw [hP]; omega
  have hL' : 20 * (8 * cellSide M + 1) + 3 ≤ L := by omega
  have hinj := cutBond_locEmb_inj hLc hL' o
  have ho_emb : cellEmb L o (cutBond_locPlane (cellSide M) (Sum.inl none)) = o := by
    simp [cutBond_locPlane, sqPlane, cellEmb]
  have hjw : ∀ b, cellEmb L o (cutBond_locPlane (cellSide M) b) ≠ j := by
    intro b h
    have h1 := cutBond_loc_near hLc o b
    rw [h] at h1
    omega
  have hjo : j ≠ o := fun h => hjw (Sum.inl none) (ho_emb.trans h.symm)
  -- measurability
  set m : candSet L (candPeriod M) c₀ → Measure ((Bool × CellCoord (cellSide M)) × (ℝ × ℝ)) :=
    fun c => cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c) with hm
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by unfold stdCellLaw cellLaw; infer_instance
  have : ∀ c, SigmaFinite (m c) := fun c => by rw [hm]; unfold cellStateLaw; infer_instance
  have hem := exposedMap_measurable L (cellSide M) (candPeriod M) c₀ (markProb M)
  have hGset : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z} := by
    have : {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z} =
        ⋂ z, {w | 0 ≤ w.2 z} := by ext; simp
    rw [this]
    have hz : ∀ z, Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => w.2 z := fun z =>
      (measurable_pi_apply z).comp measurable_snd
    exact MeasurableSet.iInter fun z => measurableSet_le measurable_const (hz z)
  have hHg : Measurable (Set.indicator {w : (Site L → ℝ) × (Site L → ℝ) |
      ∀ z, 0 ≤ w.2 z} (fun w => ENNReal.ofReal (∑ z ∈ B,
        ‖(scatResolvent (torusHam L w.1) (w.2 + γ + fun z => if z ∈ B then 1 else 0) cc.E
          δ *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) z‖ ^ 2))) := by
    refine Measurable.indicator ?_ hGset
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun z _ => ?_)
    have := cutBond_meas_vec (γ + fun z => if z ∈ B then (1 : ℝ) else 0) γ cc.E
      δ j z
    simp only [← add_assoc] at this
    exact this.norm.pow_const 2
  have hH' : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) => ENNReal.ofReal (w.2 o *
      ‖(scatResolvent (torusHam L w.1) (w.2 + γ) cc.E δ *ᵥ
        Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) o‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply o).comp measurable_snd).mul
      ((cutBond_meas_vec γ γ cc.E _ j o).norm.pow_const 2))
  -- the mass of one cell
  set a := stdCellLaw χ M D₁ D₂ Db cc Set.univ with ha
  have hma : ∀ c, m c Set.univ = a := fun c => cutBond_cellState_mass _ _
  set n := Fintype.card (candSet L (candPeriod M) c₀) with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 ⟨⟨o, ho⟩⟩
  have hmass : (((Measure.pi m).prod
      (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))) Set.univ) = a ^ n := by
    rw [← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹)),
      mul_one, ← Set.pi_univ, Measure.pi_pi]
    simp only [hma, Finset.prod_const, Finset.card_univ]
    rfl
  have hμu : stdExposed χ M D₁ D₂ Db cc L c₀ st Set.univ = a ^ n := by
    rw [← hmass]
    exact Measure.map_apply hem MeasurableSet.univ
  have han : a ^ n ≤ 2 := hμu ▸ hμ2
  have hatop : a ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_pow (by omega)] at han
    exact absurd han (by simp)
  have hpow : a ^ (n - 1) ≤ 2 := by
    by_cases ha1 : a ≤ 1
    · exact (pow_le_one₀ zero_le ha1).trans (by norm_num)
    · exact (pow_le_pow_right₀ (le_of_lt (not_le.1 ha1)) (Nat.sub_le n 1)).trans han
  set e₀ : ℝ := κ' *
    (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) * 4 ^ 2 / δ) with he₀
  set E₁ : ℝ≥0∞ := ENNReal.ofReal e₀ * a⁻¹ with hE₁
  have hE₁a : E₁ * a ^ n ≤ 2 * ENNReal.ofReal e₀ := by
    by_cases ha0 : a = 0
    · rw [ha0, zero_pow (by omega), mul_zero]; exact zero_le
    · have : a ^ n = a * a ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this, hE₁, mul_assoc, ← mul_assoc a⁻¹, ENNReal.inv_mul_cancel ha0 hatop, one_mul,
        mul_comm]
      gcongr
  -- the comparison in the cell of `o` and the window streets
  set Hg : (Site L → ℝ) × (Site L → ℝ) → ℝ≥0∞ := Set.indicator {w : (Site L → ℝ) × (Site L → ℝ) |
      ∀ z, 0 ≤ w.2 z} (fun w => ENNReal.ofReal (∑ z ∈ B,
        ‖(scatResolvent (torusHam L w.1) (w.2 + γ + fun z => if z ∈ B then 1 else 0) cc.E
          δ *ᵥ Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) z‖ ^ 2))
    with hHgdef
  set Hp : (Site L → ℝ) × (Site L → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (w.2 o *
      ‖(scatResolvent (torusHam L w.1) (w.2 + γ) cc.E δ *ᵥ
        Pi.single j (Real.sqrt ((w.2 + γ) j) : ℂ)) o‖ ^ 2) with hHpdef
  rw [show stdExposed χ M D₁ D₂ Db cc L c₀ st =
    ((Measure.pi m).prod
      (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal M⁻¹))).map
        (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M)) from rfl,
    lintegral_map hHg hem, lintegral_map hH' hem]
  refine (cutBond_dm_le m (gaussianReal 0 (Real.toNNReal M⁻¹)) ⟨o, ho⟩
    (Finset.univ.image fun b => cellEmb L o (cutBond_locPlane (cellSide M) b))
    (H := fun p => Hg (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M) p))
    (H' := fun p => ENNReal.ofReal K *
      Hp (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M) p) + E₁)
    (hHg.comp hem) (((hH'.comp hem).const_mul (ENNReal.ofReal K)).add measurable_const)
    ?_).trans ?_
  · intro c s
    set w₀ := exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M) (c, s) with hw₀def
    have hwin := fun t y => cutBond_em_window (L := L) hLc hP90 hPL hL' (markProb M)
      (⟨o, ho⟩ : candSet L (candPeriod M) c₀) c s t y
    by_cases ha0 : a = 0
    · have hm0 : m ⟨o, ho⟩ = 0 := Measure.measure_univ_eq_zero.1 ((hma _).trans ha0)
      rw [hm0, lintegral_zero_measure]
      exact zero_le
    by_cases hext : ∀ z, z ≠ o → 0 ≤ w₀.2 z
    swap
    · obtain ⟨z, hzo, hz⟩ : ∃ z, z ≠ o ∧ ¬ 0 ≤ w₀.2 z := by
        by_contra h
        exact hext fun z hzo => by_contra fun h' => h ⟨z, hzo, h'⟩
      have h0 : ∀ t y, Hg (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M)
          (Function.update c ⟨o, ho⟩ t, Function.updateFinset s
            (Finset.univ.image fun b => cellEmb L o (cutBond_locPlane (cellSide M) b)) y)) =
            0 := by
        intro t y
        rw [hwin t y, hHgdef]
        refine Set.indicator_of_notMem (fun hg => hz ?_) _
        have := hg z
        simpa [cutBond_place, hzo] using this
      simp only [h0, lintegral_const, zero_mul]
      exact zero_le
    -- the exterior data
    have hw₀' : ∀ i, i ≠ none → w₀.2 (cellEmb L o (sqPlane (8 * cellSide M) i)) = 0 := by
      intro i hi
      have hne : cellEmb L o (sqPlane (8 * cellSide M) i) ≠ o := by
        intro h
        have h' : cellEmb L o (cutBond_locPlane (cellSide M) (Sum.inl i)) =
            cellEmb L o (cutBond_locPlane (cellSide M) (Sum.inl none)) := h.trans ho_emb.symm
        exact hi (Sum.inl_injective (hinj h'))
      have hnc : cellEmb L o (sqPlane (8 * cellSide M) i) ∉ candSet L (candPeriod M) c₀ := by
        intro hc
        have h1 := cutBond_cand_sep hPL hc ho hne
        have h2 : torusDist (cellEmb L o (sqPlane (8 * cellSide M) i)) o ≤ 80 * cellSide M + 1 :=
          cutBond_loc_near hLc o (Sum.inl i)
        rw [hP] at h1
        omega
      simp [hw₀def, exposedMap, hnc]
    obtain ⟨T, k, hTs, hTa, hkb, hsol⟩ := cutBond_window_sol hLc hL' o w₀ γ
      hγ hext hw₀' cc.E hδ j hjw
    set X : Finset (SqIdx (8 * cellSide M)) :=
      Finset.univ.filter fun i => cellEmb L o (sqPlane (8 * cellSide M) i) ∈ B with hXdef
    have hZB : ∀ z ∈ B, ∃ i, cellEmb L o (sqPlane (8 * cellSide M) i) = z := fun z hz => by
      obtain ⟨i, hi, -⟩ := cutBond_win_rep hLc o z (hB z hz)
      exact ⟨i, hi⟩
    have hX : ∀ i ∈ X, planeDist (sqPlane _ i) 0 ≤ 60 * cellSide M := by
      intro i hi
      have hiB := (Finset.mem_filter.1 hi).2
      obtain ⟨i', hi', hd⟩ := cutBond_win_rep hLc o _ (hB _ hiB)
      have : i' = i := Sum.inl_injective (@hinj (Sum.inl i') (Sum.inl i) hi')
      subst this
      rw [hd]; exact hB _ hiB
    have hBX : B = X.image fun i => cellEmb L o (sqPlane (8 * cellSide M) i) := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi⟩ := hZB z hz
        exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi ▸ hz⟩, hi⟩
      · intro hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
        exact (Finset.mem_filter.1 hi).2
    have hsumB : ∀ f : Site L → ℝ, ∑ z ∈ B, f z =
        ∑ i ∈ X, f (cellEmb L o (sqPlane (8 * cellSide M) i)) := by
      intro f
      rw [hBX, Finset.sum_image (g := fun i => cellEmb L o (sqPlane (8 * cellSide M) i))
        fun i _ i' _ h => Sum.inl_injective (@hinj (Sum.inl i) (Sum.inl i') h)]
    have hsrc : ∀ ℓ : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ)
        × ℝ, ((cutBond_place L (cellSide M) o w₀ ℓ).2 + γ) j = w₀.2 j + γ j := fun ℓ => by
      simp [cutBond_place, hjo]
    have hpo : ∀ ℓ : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ)
        × ℝ, (cutBond_place L (cellSide M) o w₀ ℓ).2 o = ℓ.2.2 := fun ℓ => by
      simp [cutBond_place]
    have hins' := hins X hX T hTs hTa k
    set FX : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ →
        ℝ≥0∞ := fun w => ENNReal.ofReal (∑ i ∈ X, ‖localSol (8 * cellSide M) w.1 cc.E
          (fun i => δ + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then w.2.2 else 0) + (if i ∈ X then 1 else 0)) T w.2.1 k
            (Sum.inl i)‖ ^ 2) with hFXdef
    set F' : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ →
        ℝ≥0∞ := fun w => ENNReal.ofReal (w.2.2 * ‖localSol (8 * cellSide M) w.1 cc.E
          (fun i => δ + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then w.2.2 else 0)) T w.2.1 k (Sum.inl none)‖ ^ 2) with hF'def
    have hins'' : ∫⁻ w, FX w ∂insertLaw χ M D₁ D₂ Db cc (st o) ≤
        ENNReal.ofReal K * ∫⁻ w, F' w ∂insertLaw χ M D₁ D₂ Db cc (st o) +
          ENNReal.ofReal (κ' * vecSq k) := hins'
    have hFX : Measurable FX := by
      refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ => ?_)
      refine (cutBond_meas_lsol (cellSide M) cc.E T k _ (fun i => ?_)
        (Sum.inl i)).norm.pow_const 2
      split_ifs <;> fun_prop
    have hF' : Measurable F' := by
      refine ENNReal.measurable_ofReal.comp ((measurable_snd.snd).mul ?_)
      refine (cutBond_meas_lsol (cellSide M) cc.E T k _ (fun i => ?_)
        (Sum.inl none)).norm.pow_const 2
      split_ifs <;> fun_prop
    -- the pointwise comparisons
    have ptw1 : ∀ ℓ, Hg (cutBond_place L (cellSide M) o w₀ ℓ) ≤ FX ℓ := by
      intro ℓ
      by_cases hℓ : 0 ≤ ℓ.2.2
      · rw [hHgdef]
        refine (Set.indicator_le_self _ _ _).trans (le_of_eq ?_)
        rw [hFXdef]
        dsimp only
        congr 1
        rw [hsumB]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := hsol ℓ B hℓ hZB (Sum.inl i)
        have eD : (fun i => δ + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then ℓ.2.2 else 0) +
            (if cellEmb L o (sqPlane (8 * cellSide M) i) ∈ B then 1 else 0)) =
            fun i => δ + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then ℓ.2.2 else 0) + (if i ∈ X then 1 else 0) := by
          funext i
          simp [hXdef]
        rw [eD] at h
        rw [hsrc ℓ]
        exact congrArg (fun u => ‖u‖ ^ 2) h
      · rw [hHgdef]
        refine (le_of_eq (Set.indicator_of_notMem (fun hg => hℓ ?_) _)).trans zero_le
        have := hg o
        rwa [hpo] at this
    have ptw2 : ∀ ℓ, F' ℓ ≤ Hp (cutBond_place L (cellSide M) o w₀ ℓ) := by
      intro ℓ
      by_cases hℓ : 0 ≤ ℓ.2.2
      · refine le_of_eq ?_
        have h := hsol ℓ ∅ hℓ (by simp) (Sum.inl none)
        have e1 : (cutBond_place L (cellSide M) o w₀ ℓ).2 + γ +
            (fun z => if z ∈ (∅ : Finset (Site L)) then (1 : ℝ) else 0) =
            (cutBond_place L (cellSide M) o w₀ ℓ).2 + γ := by
          funext z; simp
        have eD : (fun i => δ + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then ℓ.2.2 else 0) +
            (if cellEmb L o (sqPlane (8 * cellSide M) i) ∈ (∅ : Finset (Site L)) then 1 else 0)) =
            fun i => δ + γ (cellEmb L o (sqPlane (8 * cellSide M) i)) +
            (if i = none then ℓ.2.2 else 0) := by
          funext i; simp
        rw [e1, eD, ho_emb] at h
        rw [hHpdef, hF'def]
        dsimp only
        rw [hpo, hsrc ℓ, h]
      · rw [hF'def]
        dsimp only
        rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hℓ)
          (sq_nonneg _))]
        exact zero_le
    -- the window integrals
    have hwinI : ∀ (G : (Site L → ℝ) × (Site L → ℝ) → ℝ≥0∞) t,
        ∫⁻ y, G (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M)
          (Function.update c ⟨o, ho⟩ t, Function.updateFinset s
            (Finset.univ.image fun b => cellEmb L o (cutBond_locPlane (cellSide M) b)) y))
          ∂Measure.pi (fun _ : ↥(Finset.univ.image
            fun b => cellEmb L o (cutBond_locPlane (cellSide M) b)) =>
              gaussianReal 0 (Real.toNNReal M⁻¹)) =
        ∫⁻ p, G (cutBond_place L (cellSide M) o w₀
            (cutBond_local (cellSide M) (markProb M) t p))
          ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) =>
            gaussianReal 0 (Real.toNNReal M⁻¹)).prod
              (gaussLayer (80 * (8 * cellSide M) - 12) M) := by
      intro G t
      rw [lintegral_congr fun y => congrArg G (hwin t y)]
      exact cutBond_pi_window _ hinj (fun p => G (cutBond_place L (cellSide M) o w₀
        (cutBond_local (cellSide M) (markProb M) t p)))
    have hE₁a' : E₁ * a = ENNReal.ofReal e₀ := by
      rw [hE₁, mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, mul_one]
    have hvk : κ' * vecSq k ≤ e₀ := by
      rw [he₀]
      refine mul_le_mul_of_nonneg_left ?_ hκ'
      rw [le_div_iff₀ hδ, mul_comm]
      exact hkb
    calc ∫⁻ t, ∫⁻ y, Hg (exposedMap L (cellSide M) (candPeriod M) c₀ (markProb M)
          (Function.update c ⟨o, ho⟩ t, Function.updateFinset s
            (Finset.univ.image fun b => cellEmb L o (cutBond_locPlane (cellSide M) b)) y))
          ∂Measure.pi (fun _ : ↥(Finset.univ.image
            fun b => cellEmb L o (cutBond_locPlane (cellSide M) b)) =>
              gaussianReal 0 (Real.toNNReal M⁻¹)) ∂m ⟨o, ho⟩
        = ∫⁻ t, ∫⁻ p, Hg (cutBond_place L (cellSide M) o w₀
            (cutBond_local (cellSide M) (markProb M) t p))
          ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) =>
            gaussianReal 0 (Real.toNNReal M⁻¹)).prod (gaussLayer (80 * (8 * cellSide M) - 12) M)
            ∂m ⟨o, ho⟩ := lintegral_congr fun t => hwinI Hg t
      _ ≤ ∫⁻ t, ∫⁻ p, FX (cutBond_local (cellSide M) (markProb M) t p)
          ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) =>
            gaussianReal 0 (Real.toNNReal M⁻¹)).prod (gaussLayer (80 * (8 * cellSide M) - 12) M)
            ∂m ⟨o, ho⟩ := lintegral_mono fun t => lintegral_mono fun p => ptw1 _
      _ = ∫⁻ ℓ, FX ℓ ∂insertLaw χ M D₁ D₂ Db cc (st o) := cutBond_cell_ins hFX
      _ ≤ ENNReal.ofReal K * ∫⁻ w, F' w ∂insertLaw χ M D₁ D₂ Db cc (st o) +
          ENNReal.ofReal (κ' * vecSq k) := hins''
      _ ≤ ENNReal.ofReal K * ∫⁻ t, ∫⁻ p, Hp (cutBond_place L (cellSide M) o w₀
            (cutBond_local (cellSide M) (markProb M) t p))
          ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) =>
            gaussianReal 0 (Real.toNNReal M⁻¹)).prod (gaussLayer (80 * (8 * cellSide M) - 12) M)
            ∂m ⟨o, ho⟩ + E₁ * a := by
        rw [← cutBond_cell_ins hF', hE₁a']
        gcongr with t p
        exact ptw2 _
      _ = ∫⁻ t, ∫⁻ y, (ENNReal.ofReal K * Hp (exposedMap L (cellSide M) (candPeriod M) c₀
            (markProb M) (Function.update c ⟨o, ho⟩ t, Function.updateFinset s
            (Finset.univ.image fun b => cellEmb L o (cutBond_locPlane (cellSide M) b)) y)) + E₁)
          ∂Measure.pi (fun _ : ↥(Finset.univ.image
            fun b => cellEmb L o (cutBond_locPlane (cellSide M) b)) =>
              gaussianReal 0 (Real.toNNReal M⁻¹)) ∂m ⟨o, ho⟩ := by
        have hR : ∀ t, ∫⁻ y, (ENNReal.ofReal K * Hp (exposedMap L (cellSide M) (candPeriod M) c₀
            (markProb M) (Function.update c ⟨o, ho⟩ t, Function.updateFinset s
            (Finset.univ.image fun b => cellEmb L o (cutBond_locPlane (cellSide M) b)) y)) + E₁)
            ∂Measure.pi (fun _ : ↥(Finset.univ.image
              fun b => cellEmb L o (cutBond_locPlane (cellSide M) b)) =>
                gaussianReal 0 (Real.toNNReal M⁻¹)) =
            ENNReal.ofReal K * ∫⁻ p, Hp (cutBond_place L (cellSide M) o w₀
              (cutBond_local (cellSide M) (markProb M) t p))
            ∂(Measure.pi fun _ : SqIdx (8 * cellSide M) =>
              gaussianReal 0 (Real.toNNReal M⁻¹)).prod
                (gaussLayer (80 * (8 * cellSide M) - 12) M) + E₁ := by
          intro t
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const, measure_univ, mul_one, hwinI Hp t]
        rw [lintegral_congr hR, lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, hma]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, hmass]
  gcongr


/-- `K Mⁿ ≤ e^{εP/2}` for large `M`, `P = M^{1 - 5·10⁻⁹}`. -/
private theorem cutBond_poly_exp' (ε K : ℝ) (n : ℕ) (hε : 0 < ε) :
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

/-- `|Im(v̄_x v_y)| ≤ 1/δ` for the response `v = R e_j √a_j` with damping `a ≥ 0`. -/
private theorem cutBond_im_le {N : ℕ} [NeZero N] (v a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x)
    (E : ℝ) {δ : ℝ} (hδ : 0 < δ) (j x y : Site N) :
    |(star ((scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ)) x) *
      (scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ)) y).im| ≤
        1 / δ := by
  set u := scatResolvent (torusHam N v) a E δ *ᵥ Pi.single j (Real.sqrt (a j) : ℂ) with hu
  have h := cutBond_absorb_le v a ha E hδ j
  rw [← hu] at h
  have hz : ∀ z, ‖u z‖ ^ 2 ≤ 1 / δ := by
    intro z
    have h1 := Finset.single_le_sum (f := fun z => (a z + δ) * ‖u z‖ ^ 2)
      (fun z _ => mul_nonneg (by linarith [ha z]) (sq_nonneg _)) (Finset.mem_univ z)
    rw [le_div_iff₀ hδ]
    nlinarith [ha z, sq_nonneg ‖u z‖]
  calc |(star (u x) * u y).im| ≤ ‖star (u x) * u y‖ := Complex.abs_im_le_norm _
    _ = ‖u x‖ * ‖u y‖ := by rw [norm_mul, norm_star]
    _ ≤ (‖u x‖ ^ 2 + ‖u y‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖u x‖ - ‖u y‖)]
    _ ≤ (1 / δ + 1 / δ) / 2 := by gcongr <;> exact hz _
    _ = 1 / δ := by ring

/-- `ofReal ∫ g ≤ ∫⁻ ofReal g` for nonnegative `g`. -/
private theorem cutBond_ofReal_int_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  calc ENNReal.ofReal (∫ x, g x ∂μ) ≤ ‖∫ x, g x ∂μ‖ₑ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ x, ‖g x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm g
    _ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := lintegral_congr fun x => by
        rw [← ofReal_norm, Real.norm_of_nonneg (hg x)]


/-- The bond current at a tested centre `o` with time-`T` status, (39.13) in the form of
§46.1.2: `E |Im(v̄_x v_y)| ≤ (e^{εP}/q) E a_o |v_o|² + N^{-κ_e}`, `q = σ²(τ + (1 - τ)e^{-T})`,
`δ = N^{-C_δ}`, any per-candidate statuses, also with unit damping on the eight sites. -/
theorem bond_current {χ : ℝ → ℝ} {κ C₀ C c D₁ Db C₀' C₁' : ℝ} {L₁ : ℕ}
    (hK : CompConsts χ κ C₀ C c D₁ Db C₀' C₁' L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∀ ε Cδ κe : ℝ, 0 < ε → 0 < Cδ → 0 < κe →
      ∀ CT CN cκ Cκ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < cκ → 0 < Cκ →
      ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      ∀ (cc : CellChoice (cellSide M)) (τ T : ℝ) (n N : ℕ) [NeZero N],
      CompSetting κ C₀ C c M Y CT CN τ T cc n N →
      ∀ (c₀ : Site N) (st : Site N → Measure (ℝ × ℝ)), (∀ z, IsProbabilityMeasure (st z)) →
      (∀ z, ∀ᵐ p ∂st z, 0 ≤ p.1) → ∀ o ∈ candSet N (candPeriod M) c₀,
      st o = clockStatus χ (shiftCut M) (markProb M) τ n T →
      ∀ x y : Site N, (y = x + (1, 0) ∨ y = x + (0, 1)) →
      torusDist o x ≤ 50 * cellSide M + 2 →
      (∀ z ∈ bondNbhd N x y, ∀ o' ∈ candSet N (candPeriod M) c₀,
        10 * cellSide M + 1 < torusDist z o') →
      ∀ (k : Site N) (γ e : Site N → ℝ), (∀ z, 0 ≤ γ z) →
      (∀ z, k = z ∨ γ z ≠ 0 → 80 * cellSide M + 1 < torusDist z o) →
      (e = 0 ∨ e = fun z => if z ∈ bondNbhd N x y then 1 else 0) →
        ∫⁻ w, ENNReal.ofReal |(star ((scatResolvent (torusHam N w.1) (w.2 + γ + e) cc.E
            ((N : ℝ) ^ (-Cδ)) *ᵥ Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) x) *
            (scatResolvent (torusHam N w.1) (w.2 + γ + e) cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
              Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) y).im|
            ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
          ENNReal.ofReal (Real.exp (ε * transP M) /
              (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T)))) *
            ∫⁻ w, ENNReal.ofReal (w.2 o * ‖(scatResolvent (torusHam N w.1) (w.2 + γ + e) cc.E
              ((N : ℝ) ^ (-Cδ)) *ᵥ Pi.single k ((Real.sqrt ((w.2 + γ) k) : ℝ) : ℂ)) o‖ ^ 2)
              ∂stdExposed χ M D₁ D₂ Db cc N c₀ st +
          ENNReal.ofReal ((N : ℝ) ^ (-κe)) := by
  obtain ⟨hχ, hκ, hC₀, hC, hc, hD₁, hDb, -, -, -⟩ := hK
  refine ⟨2 * C₀ + 5, fun D₂ hD₂ ε Cδ κe hε hCδ hκe CT CN cκ Cκ hCT hCN hcκ hCκ => ?_⟩
  obtain ⟨C₈, hC₈, h8⟩ := eight_site
  obtain ⟨M₁, hM₁⟩ := insertion hχ κ C₀ C c D₁ D₂ Db 2 Cδ (κe + Cδ + 1) hκ hC₀ hC hc hD₁ hD₂
    hDb (by norm_num) hCδ (by positivity) (ε / 2) (by positivity)
  obtain ⟨M₂, hdom⟩ := exposed_dominated hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨M₃, hpoly⟩ := cutBond_poly_exp' ε (C₈ * (1 + Cδ) ^ 8) 20 hε
  obtain ⟨Cs, hCs, hhit⟩ := cutBond_clock_hit hχ
  obtain ⟨M₄, hsc⟩ := scales_eventually 1 one_pos (1 / 10) (by norm_num) le_rfl
  obtain ⟨M₅, hcs⟩ := Filter.eventually_atTop.1 (comparison_scales_eventually hcκ hCκ hCT hCN)
  set Cerr : ℝ := 40960 * C₈ * (1 + Cδ) ^ 8 with hCerr
  refine ⟨max (max (max M₁ M₂) (max M₃ M₄)) (max M₅ (max (2 * Cs) (max Cerr 2000))),
    fun M hM Y hY1 hY2 cc τ T n N _ hS c₀ st hstp hst0 o ho hsto x y hy hox hQ k γ e hγ hkγ he
      => ?_⟩
  obtain ⟨⟨⟨hM1', hM2⟩, hM3, hM4⟩, hM5, hMs, hMe, hM2000⟩ := by simpa only [max_le_iff] using hM
  obtain ⟨hadm, hn, -, hN, hT, hτ⟩ := hS
  obtain ⟨-, -, -, -, hM4N, -, hlogN, h9K, hexpN⟩ := hcs M hM5 Y hY1 hY2
  rw [← hN] at hM4N hlogN hexpN
  set K := trialMass M / Y with hKdef
  obtain ⟨hσA, -⟩ := hsc M hM4
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hcell : 1 ≤ cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
  have hPL : candPeriod M ∣ N := by
    rw [hN]; unfold refSide; exact dvd_mul_right _ _
  have hcellM : (cellSide M : ℝ) ≤ 2 * M := by
    have h1 : (cellSide M : ℝ) < M ^ (1 / 5 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le _)
    have h2 : M ^ (1 / 5 : ℝ) ≤ M := Real.rpow_le_self_of_one_le hM1 (by norm_num)
    linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1000 : 1000 * cellSide M ≤ N := by
    have h3 : (2000 : ℝ) ≤ M ^ 3 := by
      have : (2000 : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM2000 3
      linarith
    have h4 : M * 2000 ≤ M * M ^ 3 := mul_le_mul_of_nonneg_left h3 hM0.le
    have : (1000 : ℝ) * cellSide M ≤ N := by
      have : M * M ^ 3 = M ^ 4 := by ring
      linarith
    exact_mod_cast this
  have hN4 : 4 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hδ : (0 : ℝ) < (N : ℝ) ^ (-Cδ) := Real.rpow_pos_of_pos hN0 _
  have hδ1 : (N : ℝ) ^ (-Cδ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogδ : Real.log ((N : ℝ) ^ (-Cδ))⁻¹ = Cδ * Real.log N := by
    rw [Real.log_inv, Real.log_rpow hN0]; ring
  have hlog2 : Real.log (N : ℝ) ≤ M ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hlogN
  have hE4 : |cc.E| ≤ 4 := hadm.energy.trans (by linarith)
  -- the status at `o`
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hKpos : 0 < K := by linarith
  have hT0 : 0 ≤ T := by rw [hT]; exact mul_nonneg (by linarith) hKpos.le
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact (Real.exp_pos _).le
  have hτ1 : τ < 1 := by
    rw [hτ, Real.exp_lt_one_iff, neg_lt_zero]
    unfold passTime
    rw [← hN]
    have h1 : 0 ≤ Real.log (10 * (N : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have h2 : 0 < CT * K := mul_pos (by linarith) hKpos
    positivity
  have hTP : 0 ≤ transP M := by rw [transP_eq_rpow hM0]; exact Real.rpow_nonneg hM0.le _
  have hσ0 : 0 < markProb M := Real.exp_pos _
  have hσ1 : markProb M ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hTP)
  have hA0 : 0 < shiftCut M := Real.rpow_pos_of_pos hM0 _
  have hσM : markProb M ≤ M⁻¹ := hσA.trans (by
    unfold shiftCut
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num))
  have hCsσ : Cs * markProb M ≤ 1 / 2 := by
    calc Cs * markProb M ≤ Cs * M⁻¹ := mul_le_mul_of_nonneg_left hσM hCs.le
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hM0]
        linarith
  obtain ⟨-, hmean⟩ := clockStatus_mean hχ hA0 hσ0 hτ0 hτ1 hn hT0
  have hhalf := hhit hA0 hσ0 hσA hCsσ hτ0 hτ1 hn hT0
  have hae01 := cutBond_clock_ae χ (Astar := shiftCut M) (σ := markProb M) hτ0 hτ1.le hn T
  rw [← hsto] at hmean hhalf hae01
  have hq : 0 < τ + (1 - τ) * Real.exp (-T) := by
    have := mul_pos (sub_pos.2 hτ1) (Real.exp_pos (-T))
    linarith
  have hmean0 : 0 < ∫ p, p.1 ∂st o := hmean ▸ hq
  -- geometry of the bond
  have hQnear : ∀ z ∈ bondNbhd N x y, torusDist z o ≤ 50 * cellSide M + 4 := fun z hz => by
    have h1 := (cutBond_bnd_near hy hz).1
    have h2 := cutBond_dist_triangle z x o
    rw [cutBond_dist_comm x o] at h2
    omega
  have hB60 : ∀ z ∈ bondNbhd N x y, torusDist z o ≤ 60 * cellSide M := fun z hz => by
    have := hQnear z hz
    omega
  have hBslot : ∀ z ∈ bondNbhd N x y, ¬ ∃ p : candSet N (candPeriod M) c₀ ×
      CellSlot (cellSide M), cellEmb N (p.1 : Site N) (slotPlane (cellSide M) p.2) = z := by
    rintro z hz ⟨p, hp⟩
    have h1 := hQ z hz p.1 p.1.property
    have h2 := cutBond_slot_near (L := N) hcell (p.1 : Site N) p.2
    rw [hp] at h2
    omega
  have hBcand : ∀ z ∈ bondNbhd N x y, z ∉ candSet N (candPeriod M) c₀ := by
    intro z hz hzc
    have h1 := hQ z hz z hzc
    have h2 : torusDist z z = 0 := by simp [torusDist, cyclicDist]
    omega
  have hko : 80 * cellSide M + 1 < torusDist k o := hkγ k (Or.inl rfl)
  have hkB : k ∉ bondNbhd N x y := fun h => by
    have := hB60 k h
    omega
  have hγwin : ∀ z, torusDist z o ≤ 80 * cellSide M + 1 → γ z = 0 := fun z hz => by
    by_contra h
    have := hkγ z (Or.inr h)
    omega
  have he01 : ∀ z, 0 ≤ e z ∧ e z ≤ 1 := fun z => by
    rcases he with rfl | rfl
    · simp
    · dsimp only
      split_ifs <;> norm_num
  have heQ : ∀ z, z ∉ bondNbhd N x y → e z = 0 := fun z hz => by
    rcases he with rfl | rfl
    · rfl
    · simp [hz]
  have hek : e k = 0 := heQ k hkB
  -- the damping `γ' = γ + e`
  have hrw1 : ∀ w2 : Site N → ℝ, w2 + γ + e = w2 + (γ + e) := fun w2 => add_assoc _ _ _
  have hrw2 : ∀ w2 : Site N → ℝ, (w2 + γ) k = (w2 + (γ + e)) k := fun w2 => by
    simp only [Pi.add_apply, hek, add_zero]
  simp only [hrw1, hrw2]
  set γ' := γ + e with hγ'
  have hγ'0 : ∀ z, 0 ≤ γ' z := fun z => add_nonneg (hγ z) (he01 z).1
  have hγ'Q : ∀ z ∈ bondNbhd N x y, γ' z ≤ 1 := fun z hz => by
    have := hγwin z (by have := hB60 z hz; omega)
    simp only [hγ', Pi.add_apply, this, zero_add]
    exact (he01 z).2
  have hγ'win : ∀ z, torusDist z o ≤ 80 * cellSide M + 1 → 0 ≤ γ' z ∧ γ' z ≤ 1 := fun z hz => by
    refine ⟨hγ'0 z, ?_⟩
    simp only [hγ', Pi.add_apply, hγwin z hz, zero_add]
    exact (he01 z).2
  have hγ'near : ∀ z, torusDist z o ≤ 10 * cellSide M + 1 → γ' z = 0 := fun z hz => by
    have hzQ : z ∉ bondNbhd N x y := fun h => by
      have := hQ z h o ho
      omega
    simp only [hγ', Pi.add_apply, hγwin z (by omega), heQ z hzQ, add_zero]
  clear_value γ'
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
  have hm : ∀ c, SigmaFinite (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c)) := fun c => by
    unfold cellStateLaw; infer_instance
  have hae := cutBond_ae_str (P := candPeriod M) c₀ M (markProb M) hσ0.le
    (stdCellLaw χ M D₁ D₂ Db cc) st hst0
  have hem := exposedMap_measurable N (cellSide M) (candPeriod M) c₀ (markProb M)
  set Gs : Set ((Site N → ℝ) × (Site N → ℝ)) := {w | (∀ z, 0 ≤ w.2 z) ∧
    ∀ z ∈ bondNbhd N x y, w.2 z = 0} with hGs
  have hw2 : ∀ z, Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => w.2 z := fun z =>
    (measurable_pi_apply z).comp measurable_snd
  have hGsm : MeasurableSet Gs := by
    have : Gs = (⋂ z, {w : (Site N → ℝ) × (Site N → ℝ) | 0 ≤ w.2 z}) ∩
        ⋂ z ∈ bondNbhd N x y, {w | w.2 z = 0} := by
      ext w; simp [hGs]
    rw [this]
    refine (MeasurableSet.iInter fun z => measurableSet_le measurable_const (hw2 z)).inter ?_
    exact MeasurableSet.biInter (Set.toFinite _).countable fun z _ =>
      measurableSet_eq_fun (hw2 z) measurable_const
  have haeGs : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st, w ∈ Gs := by
    have h2 : ∀ᵐ w ∂stdExposed χ M D₁ D₂ Db cc N c₀ st,
        ∀ z ∈ bondNbhd N x y, w.2 z = 0 := by
      rw [show stdExposed χ M D₁ D₂ Db cc N c₀ st =
        ((Measure.pi fun c : candSet N (candPeriod M) c₀ =>
          cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c)).prod
          (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹))).map
            (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)) from rfl]
      have hset : MeasurableSet {w : (Site N → ℝ) × (Site N → ℝ) |
          ∀ z ∈ bondNbhd N x y, w.2 z = 0} := by
        have : {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z ∈ bondNbhd N x y, w.2 z = 0} =
            ⋂ z ∈ bondNbhd N x y, {w | w.2 z = 0} := by ext w; simp
        rw [this]
        exact MeasurableSet.biInter (Set.toFinite _).countable fun z _ =>
          measurableSet_eq_fun (hw2 z) measurable_const
      rw [ae_map_iff hem.aemeasurable hset]
      refine Filter.Eventually.of_forall fun p z hz => ?_
      simp [exposedMap, hBcand z hz]
    filter_upwards [hae, h2] with w hw1 hw2' using ⟨hw1, hw2'⟩
  -- the constants
  set K₈ : ℝ := C₈ * M ^ 4 * (1 + Real.log ((N : ℝ) ^ (-Cδ))⁻¹) ^ 8 with hK₈
  have hK₈0 : 0 ≤ K₈ := by rw [hK₈, hlogδ]; positivity
  have hK₈M : K₈ ≤ C₈ * (1 + Cδ) ^ 8 * M ^ 20 := by
    rw [hK₈, hlogδ]
    have h1 : 1 + Cδ * Real.log N ≤ (1 + Cδ) * M ^ 2 := by
      have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
      nlinarith
    calc C₈ * M ^ 4 * (1 + Cδ * Real.log N) ^ 8 ≤ C₈ * M ^ 4 * ((1 + Cδ) * M ^ 2) ^ 8 := by
          gcongr
      _ = C₈ * (1 + Cδ) ^ 8 * M ^ 20 := by ring
  -- step (39.12): the current is bounded by the mass on `bondNbhd` with extra damping
  have hmI : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      |(star ((scatResolvent (torusHam N w.1) (w.2 + γ') cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
        Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) x) *
        (scatResolvent (torusHam N w.1) (w.2 + γ') cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
          Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) y).im| :=
    continuous_abs.measurable.comp (Complex.measurable_im.comp
      ((continuous_star.measurable.comp (cutBond_meas_vec γ' γ' cc.E _ k x)).mul
        (cutBond_meas_vec γ' γ' cc.E _ k y)))
  have hmS : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) => ENNReal.ofReal
      (∑ z ∈ bondNbhd N x y, ‖(scatResolvent (torusHam N w.1)
        (w.2 + γ' + fun z => if z ∈ bondNbhd N x y then 1 else 0) cc.E
        ((N : ℝ) ^ (-Cδ)) *ᵥ Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) z‖ ^ 2) := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun z _ => ?_)
    have := cutBond_meas_vec (γ' + fun z => if z ∈ bondNbhd N x y then (1 : ℝ) else 0) γ' cc.E
      ((N : ℝ) ^ (-Cδ)) k z
    simp only [← add_assoc] at this
    exact this.norm.pow_const 2
  have hstepE : ∫⁻ w, Gs.indicator (fun w => ENNReal.ofReal
        |(star ((scatResolvent (torusHam N w.1) (w.2 + γ') cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
          Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) x) *
          (scatResolvent (torusHam N w.1) (w.2 + γ') cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
            Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) y).im|) w
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st ≤
      ENNReal.ofReal K₈ * ∫⁻ w, Gs.indicator (fun w => ENNReal.ofReal
        (∑ z ∈ bondNbhd N x y, ‖(scatResolvent (torusHam N w.1)
          (w.2 + γ' + fun z => if z ∈ bondNbhd N x y then 1 else 0) cc.E
          ((N : ℝ) ^ (-Cδ)) *ᵥ Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) z‖ ^ 2)) w
        ∂stdExposed χ M D₁ D₂ Db cc N c₀ st := by
    refine cutBond_transfer (markProb M)
      (fun c : candSet N (candPeriod M) c₀ => cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (st c))
      (gaussianReal 0 (Real.toNNReal M⁻¹)) (bondNbhd N x y) hBslot
      ((ENNReal.measurable_ofReal.comp hmI).indicator hGsm) (hmS.indicator hGsm) _ ?_
    intro w
    by_cases hw : w ∈ Gs
    · have hmem : ∀ v : Site N → ℝ, ((v, w.2) : (Site N → ℝ) × (Site N → ℝ)) ∈ Gs := fun v => hw
      rw [lintegral_congr fun v => Set.indicator_of_mem (hmem v) _,
        lintegral_congr fun v => Set.indicator_of_mem (hmem v) _]
      have : ∀ z, IsProbabilityMeasure (if z ∈ bondNbhd N x y then
          gaussianReal (0 : ℝ) (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z)) := fun z => by
        split_ifs <;> infer_instance
      have ha : ∀ z, 0 ≤ (w.2 + γ') z := fun z => add_nonneg (hw.1 z) (hγ'0 z)
      have haQ : ∀ z ∈ bondNbhd N x y, (w.2 + γ') z ≤ 1 := fun z hz => by
        simp only [Pi.add_apply, hw.2 z hz, zero_add]; exact hγ'Q z hz
      have hfQ : ∀ z ∈ bondNbhd N x y,
          (Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ) : Site N → ℂ) z = 0 := fun z hz =>
        Pi.single_eq_of_ne (fun h : z = k => hkB (h ▸ hz)) _
      have h8' := h8 N hN4 x y hy M _ cc.E hM1 hδ hδ1 hE4 w.1 (w.2 + γ') ha haQ _ hfQ
      have hint : Integrable (fun v : Site N → ℝ =>
          |(star ((scatResolvent (torusHam N v) (w.2 + γ') cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
            Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) x) *
            (scatResolvent (torusHam N v) (w.2 + γ') cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
              Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) y).im|)
          (Measure.pi fun z => if z ∈ bondNbhd N x y then
            gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z)) := by
        refine (integrable_const (1 / (N : ℝ) ^ (-Cδ))).mono'
          (hmI.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun v => ?_)
        rw [Real.norm_eq_abs, abs_abs]
        exact cutBond_im_le v (w.2 + γ') ha cc.E hδ k x y
      calc ∫⁻ v, ENNReal.ofReal
            |(star ((scatResolvent (torusHam N v) (w.2 + γ') cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
              Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) x) *
              (scatResolvent (torusHam N v) (w.2 + γ') cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
                Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) y).im|
            ∂(Measure.pi fun z => if z ∈ bondNbhd N x y then
              gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z)) =
          ENNReal.ofReal (∫ v,
            |(star ((scatResolvent (torusHam N v) (w.2 + γ') cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
              Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) x) *
              (scatResolvent (torusHam N v) (w.2 + γ') cc.E ((N : ℝ) ^ (-Cδ)) *ᵥ
                Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) y).im|
            ∂(Measure.pi fun z => if z ∈ bondNbhd N x y then
              gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z))) :=
            (ofReal_integral_eq_lintegral_ofReal hint
              (Filter.Eventually.of_forall fun v => abs_nonneg _)).symm
        _ ≤ ENNReal.ofReal (K₈ * ∫ v, ∑ z ∈ bondNbhd N x y, ‖(scatResolvent (torusHam N v)
              (w.2 + γ' + fun z => if z ∈ bondNbhd N x y then 1 else 0) cc.E
              ((N : ℝ) ^ (-Cδ)) *ᵥ Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) z‖ ^ 2
            ∂(Measure.pi fun z => if z ∈ bondNbhd N x y then
              gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z))) :=
            ENNReal.ofReal_le_ofReal h8'
        _ = ENNReal.ofReal K₈ * ENNReal.ofReal (∫ v, ∑ z ∈ bondNbhd N x y,
              ‖(scatResolvent (torusHam N v)
              (w.2 + γ' + fun z => if z ∈ bondNbhd N x y then 1 else 0) cc.E
              ((N : ℝ) ^ (-Cδ)) *ᵥ Pi.single k (Real.sqrt ((w.2 + γ') k) : ℂ)) z‖ ^ 2
            ∂(Measure.pi fun z => if z ∈ bondNbhd N x y then
              gaussianReal 0 (Real.toNNReal M⁻¹) else Measure.dirac (w.1 z))) :=
            ENNReal.ofReal_mul hK₈0
        _ ≤ _ := by
            gcongr
            exact cutBond_ofReal_int_le _ _ fun v => Finset.sum_nonneg fun z _ => sq_nonneg _
    · have hnmem : ∀ v : Site N → ℝ, ((v, w.2) : (Site N → ℝ) × (Site N → ℝ)) ∉ Gs :=
        fun v => hw
      rw [lintegral_congr fun v => Set.indicator_of_notMem (hnmem v) _, lintegral_zero]
      exact zero_le
  -- step (39.5): the mass on `bondNbhd` by the insertion bound at `o`
  have hstepI := cutBond_bond_ins (χ := χ) (D₁ := D₁) (D₂ := D₂) (Db := Db) (cc := cc) hcell
    hPL hN1000 c₀ st γ' hγ'0 k o ho hko (bondNbhd N x y) hB60 hδ
    (Real.exp (ε / 2 * transP M) / (markProb M * markProb M * ∫ p, p.1 ∂st o))
    ((N : ℝ) ^ (-(κe + Cδ + 1))) (Real.rpow_nonneg hN0.le _)
    (fun X hX T hT hTa k' => hM₁ M hM1' cc hadm N (by exact_mod_cast hN1000) hlog2 (st o)
      (hstp o) hae01 hmean0 hhalf (fun i => γ' (cellEmb N o (sqPlane (8 * cellSide M) i)))
      (fun i => hγ'win _ (cutBond_loc_near hcell o (Sum.inl i)))
      (fun i hi => hγ'near _ ((cutBond_near o _).trans hi)) X hX T hT hTa k') hμ2
  -- the constants
  have hK8le : K₈ ≤ Real.exp (ε * transP M / 2) := hK₈M.trans (hpoly M hM3)
  have hKK : K₈ * (Real.exp (ε / 2 * transP M) / (markProb M * markProb M * ∫ p, p.1 ∂st o)) ≤
      Real.exp (ε * transP M) / (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T))) := by
    rw [hmean, ← sq]
    calc K₈ * (Real.exp (ε / 2 * transP M) / (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T))))
        ≤ Real.exp (ε * transP M / 2) *
          (Real.exp (ε / 2 * transP M) / (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T)))) :=
          mul_le_mul_of_nonneg_right hK8le (by positivity)
      _ = Real.exp (ε * transP M) / (markProb M ^ 2 * (τ + (1 - τ) * Real.exp (-T))) := by
          rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  have hcard : (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) ≤ 1280 * M := by
    have : Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) = 640 * cellSide M := by
      simp only [LayerIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      omega
    rw [this]
    push_cast
    linarith
  have herr : K₈ * (2 * ((N : ℝ) ^ (-(κe + Cδ + 1)) *
      (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) * 4 ^ 2 / (N : ℝ) ^ (-Cδ)))) ≤
      (N : ℝ) ^ (-κe) := by
    have hpow : (N : ℝ) ^ (-(κe + Cδ + 1)) / (N : ℝ) ^ (-Cδ) = (N : ℝ) ^ (-κe) * (N : ℝ)⁻¹ := by
      rw [← Real.rpow_sub hN0, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
      congr 1; ring
    have hM22 : M ^ 22 ≤ (N : ℝ) := by
      have h1 : M ^ 22 ≤ M ^ 4500 := pow_le_pow_right₀ hM1 (by norm_num)
      have h2 : M ^ 4500 = Real.exp (4500 * Real.log M) := by
        rw [← Real.exp_log hM0, ← Real.exp_natCast_mul, Real.log_exp]
        norm_num
      have h3 : Real.exp (4500 * Real.log M) ≤ Real.exp (500 * K) :=
        Real.exp_le_exp.2 (by linarith)
      linarith
    have hbig : 32 * K₈ * (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) ≤ N := by
      calc 32 * K₈ * (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ)
          ≤ 32 * (C₈ * (1 + Cδ) ^ 8 * M ^ 20) * (1280 * M) := by gcongr
        _ = Cerr * M ^ 21 := by rw [hCerr]; ring
        _ ≤ M * M ^ 21 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = M ^ 22 := by ring
        _ ≤ N := hM22
    calc K₈ * (2 * ((N : ℝ) ^ (-(κe + Cδ + 1)) *
          (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) * 4 ^ 2 / (N : ℝ) ^ (-Cδ))))
        = 32 * K₈ * (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) *
          ((N : ℝ) ^ (-(κe + Cδ + 1)) / (N : ℝ) ^ (-Cδ)) := by ring
      _ = 32 * K₈ * (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) *
          (N : ℝ)⁻¹ * (N : ℝ) ^ (-κe) := by rw [hpow]; ring
      _ ≤ N * (N : ℝ)⁻¹ * (N : ℝ) ^ (-κe) := by gcongr
      _ = (N : ℝ) ^ (-κe) := by rw [mul_inv_cancel₀ hN0.ne', one_mul]
  have hGsub : Gs ⊆ {w : (Site N → ℝ) × (Site N → ℝ) | ∀ z, 0 ≤ w.2 z} := fun w hw => hw.1
  refine (le_of_eq ?_).trans (hstepE.trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [haeGs] with w hw
    rw [Set.indicator_of_mem hw]
  refine (mul_le_mul_of_nonneg_left (lintegral_mono fun w =>
    Set.indicator_le_indicator_of_subset hGsub (fun _ => zero_le) w) zero_le).trans ?_
  refine (mul_le_mul_of_nonneg_left hstepI zero_le).trans ?_
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hK₈0]
  have h2 : ENNReal.ofReal K₈ * (2 * ENNReal.ofReal ((N : ℝ) ^ (-(κe + Cδ + 1)) *
      (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) * 4 ^ 2 / (N : ℝ) ^ (-Cδ)))) =
      ENNReal.ofReal (K₈ * (2 * ((N : ℝ) ^ (-(κe + Cδ + 1)) *
        (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) * 4 ^ 2 / (N : ℝ) ^ (-Cδ))))) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hK₈0]
  rw [h2]
  exact add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hKK) zero_le)
    (ENNReal.ofReal_le_ofReal herr)

end BondIns

end Anderson2D.Comparison
