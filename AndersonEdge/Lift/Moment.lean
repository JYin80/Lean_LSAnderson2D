module

public import AndersonEdge.Lift.Scale
public import AndersonEdge.Restart.Decay
public import AndersonEdge.Restart.Diagonal
public import AndersonEdge.Restart.Interp

/-!
# The derivative of a high moment along the interpolation

§23.2 [sub:warm-lift-2], grouping each endpoint: the test `|Z|^{2m}` of the difference of two
entries, the generator of the interpolation on it, and the differential inequality behind (23.6)
[eq:G45].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The test `|Z|^{2m}` before (23.6) [eq:G45], `Z = G_1(x, y) − G_2(x, y)` for the two fields of
the pair. -/
def momTest (E : ℝ) (ζ : Site l → ℂ) (x y : Site l) (m : ℕ)
    (p : (Site l → ℝ) × (Site l → ℝ)) : ℂ :=
  ((‖unitG E ζ p.1 x y - unitG E ζ p.2 x y‖ ^ (2 * m) : ℝ) : ℂ)

/-- The differential inequality of (23.6) [eq:G45]: `f' ≤ Af^{1−1/m} + e` and `f(0) = 0` give
`f ≤ (2A)^m + 2e` on `[0, 1]`. -/
theorem moment_ode {f f' : ℝ → ℝ} {A e : ℝ} {m : ℕ} (hm : 1 ≤ m) (hA : 0 ≤ A) (he : 0 ≤ e)
    (hc : ContinuousOn f (Set.Icc 0 1)) (h0 : f 0 = 0) (hf : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f τ)
    (hd : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (hb : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, f' τ ≤ A * f τ ^ (1 - 1 / (m : ℝ)) + e) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, f τ ≤ (2 * A) ^ m + 2 * e := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ hc
  have hmax' : ∀ τ ∈ Set.Icc (0 : ℝ) 1, f τ ≤ f t := fun τ hτ => hmax hτ
  refine fun τ hτ => (hmax' τ hτ).trans ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hexp : 0 ≤ 1 - 1 / (m : ℝ) := sub_nonneg.2 ((div_le_one hm0).2 hm1)
  have hA2 : 0 ≤ (2 * A) ^ m := by positivity
  rcases (hf t ht).eq_or_lt with hs | hs
  · rw [← hs]
    positivity
  obtain ⟨P, hP⟩ : ∃ P, P = A * f t ^ (1 - 1 / (m : ℝ)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ mul_nonneg hA (Real.rpow_nonneg hs.le _)
  have hstep : f t ≤ P + e := by
    have h1 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) 1) hc
      (fun τ hτ => by
        rw [interior_Icc] at hτ
        exact (hd τ hτ).differentiableAt.differentiableWithinAt)
      (C := P + e) (fun τ hτ => by
        rw [interior_Icc] at hτ
        have hτ' := Set.Ioo_subset_Icc_self hτ
        rw [(hd τ hτ).deriv, hP]
        refine (hb τ hτ).trans ?_
        have := Real.rpow_le_rpow (hf τ hτ') (hmax' τ hτ') hexp
        gcongr)
      0 (by simp) t ht ht.1
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) ht.2)
  rcases le_total e P with h | h
  · have hsplit : f t = f t ^ (1 / (m : ℝ)) * f t ^ (1 - 1 / (m : ℝ)) := by
      rw [← Real.rpow_add hs, add_sub_cancel, Real.rpow_one]
    have hroot : f t ^ (1 / (m : ℝ)) ≤ 2 * A := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hs (1 - 1 / (m : ℝ)))
      rw [← hsplit]
      linarith
    have h2 : (f t ^ (1 / (m : ℝ))) ^ m = f t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, one_div_mul_cancel hm0.ne', Real.rpow_one]
    have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hs.le _) hroot m
    rw [h2] at h3
    linarith
  · linarith

/-! ### Two derivatives of the test -/

/-- The two outer differentials before (23.6) [eq:G45]: the first and the second derivative of
`|g|^{2m}` in two directions, for a complex function `g`. -/
private lemma moment_calc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → ℂ}
    (hg : ContDiff ℝ 2 g) (m : ℕ) :
    ContDiff ℝ 2 (fun p => ((‖g p‖ ^ (2 * m) : ℝ) : ℂ)) ∧
      (∀ p a, fderiv ℝ (fun p => ((‖g p‖ ^ (2 * m) : ℝ) : ℂ)) p a =
        ((m * (‖g p‖ ^ 2) ^ (m - 1) * (2 * inner ℝ (g p) (fderiv ℝ g p a)) : ℝ) : ℂ)) ∧
      ∀ p a b, fderiv ℝ (fun q => fderiv ℝ (fun p => ((‖g p‖ ^ (2 * m) : ℝ) : ℂ)) q a) p b =
        ((m * ((m - 1 : ℕ) * (‖g p‖ ^ 2) ^ (m - 1 - 1) * (2 * inner ℝ (g p) (fderiv ℝ g p b))) *
            (2 * inner ℝ (g p) (fderiv ℝ g p a)) +
          m * (‖g p‖ ^ 2) ^ (m - 1) * (2 * (inner ℝ (g p) (fderiv ℝ (fun q => fderiv ℝ g q a) p b) +
            inner ℝ (fderiv ℝ g p b) (fderiv ℝ g p a))) : ℝ) : ℂ) := by
  have hgd : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hs : ∀ p, HasFDerivAt (fun p => ‖g p‖ ^ 2) (2 • (innerSL ℝ (g p)).comp (fderiv ℝ g p)) p :=
    fun p => (hgd p).hasFDerivAt.norm_sq
  have hsa : ∀ p a, (2 • (innerSL ℝ (g p)).comp (fderiv ℝ g p)) a =
      2 * inner ℝ (g p) (fderiv ℝ g p a) := fun p a => by
    rw [two_smul, _root_.add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_mul]
  have h1 : ∀ p a, fderiv ℝ (fun p => ((‖g p‖ ^ (2 * m) : ℝ) : ℂ)) p a =
      ((m * (‖g p‖ ^ 2) ^ (m - 1) * (2 * inner ℝ (g p) (fderiv ℝ g p a)) : ℝ) : ℂ) := fun p a => by
    simp only [pow_mul]
    have h := Complex.ofRealCLM.hasFDerivAt.comp p ((hs p).pow m)
    refine (DFunLike.congr_fun h.fderiv a).trans ?_
    rw [ContinuousLinearMap.comp_apply, _root_.smul_apply, hsa, Complex.ofRealCLM_apply]
    simp [nsmul_eq_mul]
  refine ⟨?_, h1, fun p a b => ?_⟩
  · simp only [pow_mul]
    exact Complex.ofRealCLM.contDiff.comp ((hg.norm_sq ℝ).pow m)
  · simp only [h1]
    have hga : DifferentiableAt ℝ (fun q => fderiv ℝ g q a) p := by
      have : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
      exact ((this.differentiable one_ne_zero) p).clm_apply (differentiableAt_const a)
    have h2 := ((hs p).pow (m - 1)).const_mul (m : ℝ)
    have h3 := ((hgd p).hasFDerivAt.inner ℝ hga.hasFDerivAt).const_mul 2
    have h := Complex.ofRealCLM.hasFDerivAt.comp p (h2.mul h3)
    refine (DFunLike.congr_fun h.fderiv b).trans ?_
    rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    congr 1
    simp only [_root_.add_apply, _root_.smul_apply, hsa, smul_eq_mul, nsmul_eq_mul,
      ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
    ring

/-- The derivatives of `Z = G₁(x, y) − G₂(x, y)` before (23.6) [eq:G45] in the coordinates of the
two fields: `∂_jZ = −G₁(x, j)G₁(j, y)`, `∂_wZ = G₂(x, w)G₂(w, y)`, and the mixed second derivatives
are zero. -/
private lemma moment_diff {E η : ℝ} (hη : 0 < η) {ζ : Site l → ℂ} (hζ : ∀ x, η ≤ (ζ x).im)
    (x y : Site l) {g : (Site l → ℝ) × (Site l → ℝ) → ℂ}
    (hg : g = fun p => unitG E ζ p.1 x y - unitG E ζ p.2 x y) :
    ContDiff ℝ 2 g ∧
      (∀ p j, fderiv ℝ g p (dirFst j) = -(unitG E ζ p.1 x j * unitG E ζ p.1 j y)) ∧
      (∀ p j, fderiv ℝ g p (dirSnd j) = unitG E ζ p.2 x j * unitG E ζ p.2 j y) ∧
      (∀ p j k, fderiv ℝ (fun q => fderiv ℝ g q (dirFst j)) p (dirFst k) =
        unitG E ζ p.1 x k * unitG E ζ p.1 k j * unitG E ζ p.1 j y +
          unitG E ζ p.1 x j * unitG E ζ p.1 j k * unitG E ζ p.1 k y) ∧
      (∀ p j k, fderiv ℝ (fun q => fderiv ℝ g q (dirFst j)) p (dirSnd k) = 0) ∧
      (∀ p j k, fderiv ℝ (fun q => fderiv ℝ g q (dirSnd j)) p (dirFst k) = 0) ∧
      ∀ p j k, fderiv ℝ (fun q => fderiv ℝ g q (dirSnd j)) p (dirSnd k) =
        -(unitG E ζ p.2 x k * unitG E ζ p.2 k j * unitG E ζ p.2 j y +
          unitG E ζ p.2 x j * unitG E ζ p.2 j k * unitG E ζ p.2 k y) := by
  obtain ⟨hC, -, h1, h2⟩ := unitG_deriv (E := E) hη hζ x y
  obtain ⟨f, hf⟩ : ∃ f : (Site l → ℝ) → ℂ, f = fun Z => unitG E ζ Z x y := ⟨_, rfl⟩
  rw [← hf] at hC
  simp only [← hf] at h1 h2
  have hC2 : ContDiff ℝ 2 f := contDiff_infty.1 hC 2
  have hF1 : ∀ (F : (Site l → ℝ) → ℂ), Differentiable ℝ F → ∀ p : (Site l → ℝ) × (Site l → ℝ),
      HasFDerivAt (fun q : (Site l → ℝ) × (Site l → ℝ) => F q.1)
        ((fderiv ℝ F p.1).comp (ContinuousLinearMap.fst ℝ _ _)) p :=
    fun F hF p => (hF p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have hF2 : ∀ (F : (Site l → ℝ) → ℂ), Differentiable ℝ F → ∀ p : (Site l → ℝ) × (Site l → ℝ),
      HasFDerivAt (fun q : (Site l → ℝ) × (Site l → ℝ) => F q.2)
        ((fderiv ℝ F p.2).comp (ContinuousLinearMap.snd ℝ _ _)) p :=
    fun F hF p => (hF p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have hfst : ∀ (F : (Site l → ℝ) → ℂ), Differentiable ℝ F → ∀ p a,
      fderiv ℝ (fun q : (Site l → ℝ) × (Site l → ℝ) => F q.1) p a = fderiv ℝ F p.1 a.1 :=
    fun F hF p a => DFunLike.congr_fun (hF1 F hF p).fderiv a
  have hsnd : ∀ (F : (Site l → ℝ) → ℂ), Differentiable ℝ F → ∀ p a,
      fderiv ℝ (fun q : (Site l → ℝ) × (Site l → ℝ) => F q.2) p a = fderiv ℝ F p.2 a.2 :=
    fun F hF p a => DFunLike.congr_fun (hF2 F hF p).fderiv a
  have hfd : Differentiable ℝ f := hC2.differentiable two_ne_zero
  have hgf : g = fun p => f p.1 - f p.2 := by rw [hg, hf]
  have hD : ∀ p a, fderiv ℝ g p a = fderiv ℝ f p.1 a.1 - fderiv ℝ f p.2 a.2 := fun p a => by
    rw [hgf]
    exact DFunLike.congr_fun ((hF1 f hfd p).fun_sub (hF2 f hfd p)).fderiv a
  have hf' : ∀ c : Site l → ℝ, Differentiable ℝ fun Z => fderiv ℝ f Z c := fun c Z => by
    have : ContDiff ℝ 1 (fderiv ℝ f) := hC2.fderiv_right (by norm_num)
    exact ((this.differentiable one_ne_zero) Z).clm_apply (differentiableAt_const c)
  have d1 : ∀ p j, fderiv ℝ g p (dirFst j) = fderiv ℝ f p.1 (Pi.single j 1) := fun p j => by
    rw [hD]
    simp only [dirFst, map_zero, sub_zero]
  have d2 : ∀ p j, fderiv ℝ g p (dirSnd j) = -fderiv ℝ f p.2 (Pi.single j 1) := fun p j => by
    rw [hD]
    simp only [dirSnd, map_zero, zero_sub]
  refine ⟨?_, fun p j => by rw [d1, h1], fun p j => by rw [d2, h1, neg_neg], ?_, ?_, ?_, ?_⟩
  · rw [hgf]
    exact (hC2.comp contDiff_fst).sub (hC2.comp contDiff_snd)
  · intro p j k
    simp only [d1]
    rw [hfst _ (hf' _)]
    simp only [dirFst, h2]
  · intro p j k
    simp only [d1]
    rw [hfst _ (hf' _)]
    simp only [dirSnd, map_zero]
  · intro p j k
    simp only [d2]
    rw [fderiv_fun_neg, _root_.neg_apply, hsnd _ (hf' _)]
    simp only [dirFst, map_zero, neg_zero]
  · intro p j k
    simp only [d2]
    rw [fderiv_fun_neg, _root_.neg_apply, hsnd _ (hf' _)]
    simp only [dirSnd, h2]

/-- The sizes of the two outer differentials before (23.6) [eq:G45]: with `|g|^{2m−2}` taken out,
the first costs `2m|g|` and the second `4m²`. -/
private lemma moment_outer {m : ℕ} (hm : 1 ≤ m) (g a b c : ℂ) :
    |m * (‖g‖ ^ 2) ^ (m - 1) * (2 * inner ℝ g c)| ≤ 2 * m ^ 2 * (‖g‖ * ‖c‖) * ‖g‖ ^ (2 * m - 2) ∧
      |m * (‖g‖ ^ 2) ^ (m - 1) * (2 * inner ℝ a b)| ≤
        2 * m ^ 2 * (‖a‖ * ‖b‖) * ‖g‖ ^ (2 * m - 2) ∧
      |m * ((m - 1 : ℕ) * (‖g‖ ^ 2) ^ (m - 1 - 1) * (2 * inner ℝ g b)) * (2 * inner ℝ g a)| ≤
        4 * m ^ 2 * (‖a‖ * ‖b‖) * ‖g‖ ^ (2 * m - 2) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (m : ℝ) ≤ m ^ 2 := by nlinarith
  have e : (‖g‖ ^ 2) ^ (m - 1) = ‖g‖ ^ (2 * m - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have key : ∀ a b : ℂ, |m * (‖g‖ ^ 2) ^ (m - 1) * (2 * inner ℝ a b)| ≤
      2 * m ^ 2 * (‖a‖ * ‖b‖) * ‖g‖ ^ (2 * m - 2) := fun a b => by
    rw [e, abs_mul, abs_mul, abs_mul, abs_two, Nat.abs_cast, abs_of_nonneg (by positivity)]
    calc _ ≤ (m : ℝ) ^ 2 * ‖g‖ ^ (2 * m - 2) * (2 * (‖a‖ * ‖b‖)) := by
          gcongr
          exact abs_real_inner_le_norm a b
      _ = _ := by ring
  refine ⟨key g c, key a b, ?_⟩
  rcases Nat.eq_or_lt_of_le hm with h1 | h1
  · rw [← h1]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, abs_zero]
    positivity
  · have e2 : (‖g‖ ^ 2) ^ (m - 1 - 1) * (‖g‖ * ‖g‖) = ‖g‖ ^ (2 * m - 2) := by
      rw [← sq, ← pow_mul, ← pow_add]
      congr 1
      omega
    have h3 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, Nat.abs_cast, Nat.abs_cast,
      abs_of_nonneg (by positivity : 0 ≤ (‖g‖ ^ 2) ^ (m - 1 - 1))]
    calc _ ≤ (m : ℝ) * (m * (‖g‖ ^ 2) ^ (m - 1 - 1) * (2 * (‖g‖ * ‖b‖))) * (2 * (‖g‖ * ‖a‖)) := by
          gcongr
          · exact abs_real_inner_le_norm g b
          · exact abs_real_inner_le_norm g a
      _ = 4 * m ^ 2 * (‖a‖ * ‖b‖) * ((‖g‖ ^ 2) ^ (m - 1 - 1) * (‖g‖ * ‖g‖)) := by ring
      _ = _ := by rw [e2]

/-- The second derivatives of the test before (23.6) [eq:G45] in two directions `a, b`, in terms of
the derivatives of `Z`. -/
private lemma moment_sec {E η : ℝ} (hη : 0 < η) {ζ : Site l → ℂ} (hζ : ∀ x, η ≤ (ζ x).im)
    (x y : Site l) (m : ℕ) {g : (Site l → ℝ) × (Site l → ℝ) → ℂ}
    (hg : g = fun p => unitG E ζ p.1 x y - unitG E ζ p.2 x y)
    (p a b : (Site l → ℝ) × (Site l → ℝ)) :
    ContDiff ℝ 2 (momTest E ζ x y m) ∧
    fderiv ℝ (momTest E ζ x y m) p a =
      ((m * (‖g p‖ ^ 2) ^ (m - 1) * (2 * inner ℝ (g p) (fderiv ℝ g p a)) : ℝ) : ℂ) ∧
    secDeriv (momTest E ζ x y m) p a b =
      ((m * ((m - 1 : ℕ) * (‖g p‖ ^ 2) ^ (m - 1 - 1) * (2 * inner ℝ (g p) (fderiv ℝ g p b))) *
            (2 * inner ℝ (g p) (fderiv ℝ g p a)) +
          m * (‖g p‖ ^ 2) ^ (m - 1) * (2 * (inner ℝ (g p) (fderiv ℝ (fun q => fderiv ℝ g q a) p b) +
            inner ℝ (fderiv ℝ g p b) (fderiv ℝ g p a))) : ℝ) : ℂ) := by
  have hF : momTest E ζ x y m = fun p => ((‖g p‖ ^ (2 * m) : ℝ) : ℂ) := by
    funext p
    rw [hg, momTest]
  obtain ⟨c0, c1, c2⟩ := moment_calc (moment_diff (E := E) hη hζ x y hg).1 m
  rw [← hF] at c0 c1 c2
  exact ⟨c0, c1 p a, c2 p a b⟩

/-- A linear map on the pairs of fields is bounded by its values in the coordinate directions, for
the deterministic bound before (23.6) [eq:G45]. -/
private lemma moment_opNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : (Site l → ℝ) × (Site l → ℝ) →L[ℝ] V) {B : ℝ} (h1 : ∀ j, ‖L (dirFst j)‖ ≤ B)
    (h2 : ∀ j, ‖L (dirSnd j)‖ ≤ B) : ‖L‖ ≤ 2 * (l : ℝ) ^ 2 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h1 0)
  refine L.opNorm_le_bound (by positivity) fun p => ?_
  have hp : p = (∑ j, p.1 j • dirFst j) + ∑ j, p.2 j • dirSnd j := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [dirFst, dirSnd, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [dirFst, dirSnd, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hcard : ((Finset.univ : Finset (Site l)).card : ℝ) = (l : ℝ) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hs : ∀ (z : Site l → ℝ) (d : Site l → (Site l → ℝ) × (Site l → ℝ)), ‖z‖ ≤ ‖p‖ →
      (∀ j, ‖L (d j)‖ ≤ B) → ‖∑ j, z j • L (d j)‖ ≤ (l : ℝ) ^ 2 * (‖p‖ * B) := fun z d hz hd => by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul]
    exact mul_le_mul ((norm_le_pi_norm z j).trans hz) (hd j) (norm_nonneg _) (norm_nonneg _)
  have h3 := hs p.1 dirFst (norm_fst_le p) h1
  have h4 := hs p.2 dirSnd (norm_snd_le p) h2
  calc ‖L p‖ = ‖(∑ j, p.1 j • L (dirFst j)) + ∑ j, p.2 j • L (dirSnd j)‖ := by
        conv_lhs => rw [hp]
        simp only [map_add, map_sum, map_smul]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- The test is twice continuously differentiable and bounded with two derivatives; this is the
deterministic bound used off the regular event before (23.6) [eq:G45]. -/
theorem momTest_smooth {l : ℕ} [NeZero l] {E η : ℝ} (hη : 0 < η) {ζ : Site l → ℂ}
    (hζ : ∀ x, η ≤ (ζ x).im) (x y : Site l) {m : ℕ} (hm : 1 ≤ m) :
    ContDiff ℝ 2 (momTest E ζ x y m) ∧ ∀ p,
      ‖momTest E ζ x y m p‖ ≤ 64 * (m : ℝ) ^ 2 * (l : ℝ) ^ 4 * (2 / η + 1) ^ (2 * m + 4) ∧
      ‖fderiv ℝ (momTest E ζ x y m) p‖ ≤
        64 * (m : ℝ) ^ 2 * (l : ℝ) ^ 4 * (2 / η + 1) ^ (2 * m + 4) ∧
      ‖fderiv ℝ (fderiv ℝ (momTest E ζ x y m)) p‖ ≤
        64 * (m : ℝ) ^ 2 * (l : ℝ) ^ 4 * (2 / η + 1) ^ (2 * m + 4) := by
  obtain ⟨g, hg⟩ : ∃ g : (Site l → ℝ) × (Site l → ℝ) → ℂ,
    g = fun p => unitG E ζ p.1 x y - unitG E ζ p.2 x y := ⟨_, rfl⟩
  have hsec := moment_sec (E := E) hη hζ x y m hg
  obtain ⟨-, d1, d2, e1, e2, e3, e4⟩ := moment_diff (E := E) hη hζ x y hg
  have hC := (hsec 0 0 0).1
  refine ⟨hC, fun p => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / η := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ one_div_pos.2 hη
  have hG : ∀ Z a b, ‖unitG E ζ Z a b‖ ≤ t := fun Z a b => ht ▸ (unitG_deriv hη hζ a b).2.1 Z
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 / η + 1 := ⟨_, rfl⟩
  have hQt : Q = 2 * t + 1 := by rw [hQ, ht]; ring
  have hQ1 : 1 ≤ Q := by linarith
  have htQ : t ≤ Q / 2 := by linarith
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [← hQ]
  have hgp : ‖g p‖ ≤ Q := by
    rw [hg]
    refine (norm_sub_le _ _).trans ?_
    linarith [hG p.1 x y, hG p.2 x y]
  have hgm : ‖g p‖ ^ (2 * m - 2) ≤ Q ^ (2 * m - 2) := pow_le_pow_left₀ (norm_nonneg _) hgp _
  have h2 : ∀ Z a b c d, ‖unitG E ζ Z a b * unitG E ζ Z c d‖ ≤ t ^ 2 := fun Z a b c d => by
    rw [norm_mul, sq]
    exact mul_le_mul (hG _ _ _) (hG _ _ _) (norm_nonneg _) ht0.le
  have h3 : ∀ Z a b c d e f, ‖unitG E ζ Z a b * unitG E ζ Z c d * unitG E ζ Z e f‖ ≤ t ^ 3 :=
    fun Z a b c d e f => by
      rw [norm_mul, pow_succ]
      exact mul_le_mul (h2 _ _ _ _ _) (hG _ _ _) (norm_nonneg _) (by positivity)
  have hd1 : ∀ j, ‖fderiv ℝ g p (dirFst j)‖ ≤ t ^ 2 := fun j => by
    rw [d1, norm_neg]
    exact h2 _ _ _ _ _
  have hd2 : ∀ j, ‖fderiv ℝ g p (dirSnd j)‖ ≤ t ^ 2 := fun j => by
    rw [d2]
    exact h2 _ _ _ _ _
  have h33 : ∀ {a b : ℂ}, ‖a‖ ≤ t ^ 3 → ‖b‖ ≤ t ^ 3 → ‖a + b‖ ≤ 2 * t ^ 3 := fun ha hb =>
    (norm_add_le _ _).trans (by linarith)
  have h00 : (0 : ℝ) ≤ 2 * t ^ 3 := by positivity
  have hD1 : ∀ a, ‖fderiv ℝ g p a‖ ≤ t ^ 2 →
      ‖fderiv ℝ (momTest E ζ x y m) p a‖ ≤
        2 * m ^ 2 * (Q * t ^ 2) * Q ^ (2 * m - 2) := fun a ha => by
    rw [(hsec p a a).2.1, Complex.norm_real, Real.norm_eq_abs]
    refine (moment_outer hm (g p) 0 0 _).1.trans ?_
    gcongr
  have hD2 : ∀ a b, ‖fderiv ℝ g p a‖ ≤ t ^ 2 → ‖fderiv ℝ g p b‖ ≤ t ^ 2 →
      ‖fderiv ℝ (fun q => fderiv ℝ g q a) p b‖ ≤ 2 * t ^ 3 →
      ‖fderiv ℝ (fderiv ℝ (momTest E ζ x y m)) p b a‖ ≤
        (6 * m ^ 2 * (t ^ 2 * t ^ 2) + 2 * m ^ 2 * (Q * (2 * t ^ 3))) * Q ^ (2 * m - 2) :=
    fun a b ha hb hab => by
      have hd : ContDiff ℝ 1 (fderiv ℝ (momTest E ζ x y m)) := hC.fderiv_right (by norm_num)
      have e : fderiv ℝ (fderiv ℝ (momTest E ζ x y m)) p b a =
          secDeriv (momTest E ζ x y m) p a b :=
        (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp p
          (hd.differentiable one_ne_zero p).hasFDerivAt).fderiv b).symm
      rw [e, (hsec p a b).2.2, Complex.norm_real, Real.norm_eq_abs]
      obtain ⟨k1, k2, k3⟩ := moment_outer hm (g p) (fderiv ℝ g p a) (fderiv ℝ g p b)
        (fderiv ℝ (fun q => fderiv ℝ g q a) p b)
      rw [real_inner_comm] at k2
      rw [mul_add 2, mul_add (m * (‖g p‖ ^ 2) ^ (m - 1))]
      refine (abs_add_le _ _).trans ((add_le_add k3 ((abs_add_le _ _).trans
        (add_le_add k1 k2))).trans ?_)
      calc _ ≤ 4 * m ^ 2 * (t ^ 2 * t ^ 2) * Q ^ (2 * m - 2) +
            (2 * m ^ 2 * (Q * (2 * t ^ 3)) * Q ^ (2 * m - 2) +
              2 * m ^ 2 * (t ^ 2 * t ^ 2) * Q ^ (2 * m - 2)) := by gcongr
        _ = _ := by ring
  have hB1 := moment_opNorm (fderiv ℝ (momTest E ζ x y m) p) (fun j => hD1 _ (hd1 j))
    fun j => hD1 _ (hd2 j)
  have hB2 := moment_opNorm (fderiv ℝ (fderiv ℝ (momTest E ζ x y m)) p)
    (fun k => moment_opNorm _
      (fun j => hD2 (dirFst j) (dirFst k) (hd1 j) (hd1 k)
        (by rw [e1]; exact h33 (h3 _ _ _ _ _ _ _) (h3 _ _ _ _ _ _ _)))
      fun j => hD2 (dirSnd j) (dirFst k) (hd2 j) (hd1 k) (by rw [e3, norm_zero]; exact h00))
    fun k => moment_opNorm _
      (fun j => hD2 (dirFst j) (dirSnd k) (hd1 j) (hd2 k) (by rw [e2, norm_zero]; exact h00))
      fun j => hD2 (dirSnd j) (dirSnd k) (hd2 j) (hd2 k)
        (by rw [e4, norm_neg]; exact h33 (h3 _ _ _ _ _ _ _) (h3 _ _ _ _ _ _ _))
  have hl4 : (l : ℝ) ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ hl (by norm_num)
  have hl41 : (1 : ℝ) ≤ l ^ 4 := one_le_pow₀ hl
  have hm21 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hQm : Q ^ (2 * m + 4) = Q ^ (2 * m - 2) * Q ^ 6 := by
    rw [← pow_add]
    congr 1
    omega
  have hQ46 : Q ^ 4 ≤ Q ^ 6 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hQ36 : Q ^ 3 ≤ Q ^ 6 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hQ0 : 0 ≤ Q ^ (2 * m - 2) := by positivity
  refine ⟨?_, hB1.trans ?_, hB2.trans ?_⟩
  · have h5 : ‖momTest E ζ x y m p‖ = ‖g p‖ ^ (2 * m) := by
      rw [hg, momTest, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h5]
    refine (pow_le_pow_left₀ (norm_nonneg _) hgp _).trans ?_
    have h6 : Q ^ (2 * m) ≤ Q ^ (2 * m + 4) := pow_le_pow_right₀ hQ1 (by omega)
    refine h6.trans (le_mul_of_one_le_left (by positivity) ?_)
    nlinarith
  · calc _ ≤ 2 * (l : ℝ) ^ 4 * (2 * m ^ 2 * (Q * (Q / 2) ^ 2) * Q ^ (2 * m - 2)) := by gcongr
      _ = m ^ 2 * l ^ 4 * Q ^ (2 * m - 2) * Q ^ 3 := by ring
      _ ≤ 64 * m ^ 2 * l ^ 4 * Q ^ (2 * m - 2) * Q ^ 6 := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by rw [hQm]; ring
  · calc _ ≤ 2 * (l : ℝ) ^ 2 * (2 * l ^ 2 * ((6 * m ^ 2 * ((Q / 2) ^ 2 * (Q / 2) ^ 2) +
          2 * m ^ 2 * (Q * (2 * (Q / 2) ^ 3))) * Q ^ (2 * m - 2))) := by gcongr
      _ = 7 / 2 * m ^ 2 * l ^ 4 * Q ^ (2 * m - 2) * Q ^ 4 := by ring
      _ ≤ 64 * m ^ 2 * l ^ 4 * Q ^ (2 * m - 2) * Q ^ 6 := by
        gcongr
        norm_num
      _ = _ := by rw [hQm]; ring

/-! ### Cells and sums over the torus -/

/-- Two sites of one cell are at distance at most `n`, for the cells of side `δ = hn` before (23.6)
[eq:G45]. -/
private lemma moment_cell_dist {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) {x y : Site l} (hxy : cg.cell x = cg.cell y) :
    (torusDist x y : ℝ) ≤ n := by
  have hn : 0 < n := by linarith [hs.side.1]
  have ep : (1 + 1 / n) * n = n + 1 := by field_simp
  have arc : ∀ {k : ℕ} {c : ZMod l → Fin k}, ArcComparable c (1 - 1 / n) (1 + 1 / n) n →
      ∀ s t, c s = c t → (cyclicDist s t : ℝ) ≤ n := fun {k c} hc s t hst => by
    obtain ⟨a, m, -, -, hm, -, hup⟩ := hc (c s)
    rw [ep] at hup
    have hs' := (hm s).1 rfl
    have ht' := (hm t).1 hst.symm
    have h1 : cyclicDist s t + 1 ≤ m := by
      unfold cyclicDist
      rcases le_total (s - a).val (t - a).val with h | h <;>
      · have h2 := ZMod.val_sub h
        rw [sub_sub_sub_cancel_right] at h2
        omega
    have h2 : (cyclicDist s t : ℝ) + 1 ≤ m := by exact_mod_cast h1
    linarith
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hxy
  unfold torusDist
  rw [Nat.cast_max]
  exact max_le (arc hs.cells.1 _ _ e1) (arc hs.cells.2 _ _ e2)

/-- One cell of the generator before (23.6) [eq:G45], repeated and mixed term, from a size and a
variation on that cell only. -/
private lemma moment_cell_err {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) {w : Site l} (hw : o w = w) (φ : Site l → ℂ) {S ω : ℝ}
    (hS : ∀ y, cg.cell y = cg.cell w → ‖φ y‖ ≤ S)
    (hω : ∀ y, cg.cell y = cg.cell w → ‖φ y - φ w‖ ≤ ω) :
    ‖(∑ y with cg.cell y = cg.cell w, φ y) - (n : ℂ) ^ 2 * φ w‖ ≤ 4 * n ^ 2 * ω + 3 * n * S ∧
      ‖((n / Real.sqrt (cellCard cg w) : ℝ) : ℂ) * (∑ y with cg.cell y = cg.cell w, φ y) -
        (n : ℂ) ^ 2 * φ w‖ ≤ 4 * n ^ 2 * ω + 3 * n * S := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS w rfl)
  obtain ⟨φ', hφ'⟩ : ∃ φ' : Site l → ℂ,
    φ' = fun y => if cg.cell y = cg.cell w then φ y else 0 := ⟨_, rfl⟩
  have e : ∀ y, cg.cell y = cg.cell w → φ' y = φ y := fun y hy => by
    simp only [hφ', ite_eq_left hy]
  have h := sampling_cell_sum hs w φ' (S := S) (ω := ω) (fun y => by
      by_cases hy : cg.cell y = cg.cell w
      · rw [e y hy]
        exact hS y hy
      · simp only [hφ', ite_eq_right hy, norm_zero]
        exact hS0)
    fun y hy => by
      rw [hw, e y hy, e w rfl]
      exact hω y hy
  rwa [hw, e w rfl, Finset.sum_congr rfl fun y hy => e y (Finset.mem_filter.1 hy).2] at h

/-- The sum over the cells before (23.6) [eq:G45], each of about `n² ≥ 64²` sites, is at most twice
the sum over the sites. -/
private lemma moment_cell_count {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (hn : 64 ≤ n) {a : Site l → ℝ} (ha : ∀ x, 0 ≤ a x) :
    ∑ w ∈ Finset.univ.image o, n ^ 2 * a w ≤ 2 * ∑ j, a (o j) := by
  have hrep : ∀ x, o (o x) = o x := fun x => hs.rep_const _ _ (hs.rep_mem x)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image o) (g := o)
    (fun j _ => Finset.mem_image_of_mem o (Finset.mem_univ j)), Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hw
  have hfil : (Finset.univ.filter fun j => o j = o z) =
      Finset.univ.filter fun j => cg.cell j = cg.cell (o z) := by
    refine Finset.filter_congr fun j _ => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, hs.rep_mem]
    · rw [hs.rep_const _ _ h, hrep]
  rw [Finset.sum_congr rfl fun j hj => congrArg a (Finset.mem_filter.1 hj).2, Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (ha _)
  have h1 := (sampling_cell_sum hs (o z) (fun _ => 1) (S := 1) (ω := 0) (fun _ => by simp)
    fun _ _ => by simp).1
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one, ← hfil] at h1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (Finset.univ.filter fun j => o j = o z).card := ⟨_, rfl⟩
  rw [← hN] at h1 ⊢
  have e : ((N : ℂ) - (n : ℂ) ^ 2) = (((N : ℝ) - n ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := (abs_le.1 h1).1
  nlinarith

/-- The sum of the exponential decay over a circle, for the sum over the cells before (23.6)
[eq:G45]. -/
private lemma moment_exp_cycle {a : ℝ} (ha : 0 < a) (x : ZMod l) :
    ∑ t : ZMod l, Real.exp (-(a * cyclicDist t x)) ≤ 2 * (1 + 1 / a) := by
  have hq : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo : ∑ t : ZMod l, Real.exp (-(a * t.val)) ≤ 1 + 1 / a := by
    have h1 := hasSum_geometric_of_lt_one (Real.exp_pos (-a)).le hq
    have h2 : ∑ t : ZMod l, Real.exp (-(a * t.val)) =
        ∑ k ∈ Finset.univ.image (ZMod.val : ZMod l → ℕ), Real.exp (-a) ^ k := by
      rw [Finset.sum_image fun u _ v _ h => ZMod.val_injective l h]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Real.exp_natCast_mul, mul_neg, mul_comm]
    rw [h2]
    refine (sum_le_hasSum _ (fun k _ => pow_nonneg (Real.exp_pos _).le k) h1).trans ?_
    have h3 : Real.exp (-a) * (1 + a) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      linarith
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have h4 : (1 + 1 / a) * (1 - Real.exp (-a)) =
        1 + (1 - Real.exp (-a) * (1 + a)) / a := by
      field_simp
      ring
    rw [h4]
    have := div_nonneg (sub_nonneg.2 h3) ha.le
    linarith
  have hsplit : ∀ t : ZMod l, Real.exp (-(a * cyclicDist t x)) ≤
      Real.exp (-(a * (t - x).val)) + Real.exp (-(a * (x - t).val)) := fun t => by
    unfold cyclicDist
    rcases min_choice (t - x).val (x - t).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  have h2 := (Equiv.subRight x).sum_comp fun t : ZMod l => Real.exp (-(a * t.val))
  have h3 := (Equiv.subLeft x).sum_comp fun t : ZMod l => Real.exp (-(a * t.val))
  simp only [Equiv.subRight_apply, Equiv.subLeft_apply] at h2 h3
  refine (Finset.sum_le_sum fun t _ => hsplit t).trans ?_
  rw [Finset.sum_add_distrib, h2, h3]
  linarith

/-- The sum of the exponential decay over the torus, for the sum over the cells before (23.6)
[eq:G45]. -/
private lemma moment_exp_torus {b : ℝ} (hb : 0 < b) (x : Site l) :
    ∑ j : Site l, Real.exp (-(b * torusDist j x)) ≤ (2 * (1 + 2 / b)) ^ 2 := by
  have h1 : ∀ j : Site l, Real.exp (-(b * torusDist j x)) ≤
      Real.exp (-(b / 2 * cyclicDist j.1 x.1)) * Real.exp (-(b / 2 * cyclicDist j.2 x.2)) :=
    fun j => by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h2 : (cyclicDist j.1 x.1 : ℝ) ≤ torusDist j x := Nat.cast_le.2 (le_max_left _ _)
      have h3 : (cyclicDist j.2 x.2 : ℝ) ≤ torusDist j x := Nat.cast_le.2 (le_max_right _ _)
      nlinarith
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h4 : 1 + 1 / (b / 2) = 1 + 2 / b := by rw [one_div_div]
  have h5 := moment_exp_cycle (half_pos hb) x.1
  have h6 := moment_exp_cycle (half_pos hb) x.2
  rw [h4] at h5 h6
  rw [sq]
  exact mul_le_mul h5 h6 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)

/-! ### The entries of one field -/

/-- (23.5) [eq:G44] and the modulus in a cell for one field with the local bounds: decay with one
number `A ≤ Cu^C`, and variation at most `Wδ^{1/2}` with `W ≤ Cu^C`. -/
private lemma moment_entry (κ : ℝ) : ∃ (c C : ℝ), 1 ≤ c ∧ 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l]
    (u h E n a K Lam : ℝ) (cg : CellGrid l) (o : Site l → Site l) (ζ : Site l → ℂ)
    (Z : Site l → ℝ), 1 ≤ u → RestartScale l u h E → CellSampling cg o n → h * n ≤ 1 / 64 →
    UnitHeight h a (h * n) K Lam Z ζ → a ≤ u ^ κ → K ≤ u ^ κ → Lam ≤ u ^ κ →
      (∀ x y, ‖unitG E ζ Z x y‖ ≤ Real.exp c * u ^ (c * (1 + 2 * κ)) *
        Real.exp (-(h * torusDist x y / (Real.exp c * u ^ (c * (1 + 2 * κ)))))) ∧
      ∀ w j : Site l, cg.cell j = cg.cell w →
        ‖unitG E ζ Z j j - unitG E ζ Z w w‖ ≤ C * u ^ (3 * κ + 2) * Real.sqrt (h * n) ∧
          ∀ z, 2 * Real.sqrt (h * n) ≤ h * torusDist w z →
            ‖unitG E ζ Z j z - unitG E ζ Z w z‖ ≤ C * u ^ (3 * κ + 2) * Real.sqrt (h * n) := by
  obtain ⟨Cd, hCd, Hd⟩ := restart_decay
  obtain ⟨Cm, hCm, Hm⟩ := restart_modulus_entry
  refine ⟨Cd, 8 * (Cm + 1), hCd, by linarith,
    fun l _ u h E n a K Lam cg o ζ Z hu hs hS hn hU ha hK hL => ?_⟩
  obtain ⟨ha1, hK1, hL1, hδ, -⟩ := hU.range
  have hh := hs.mesh.1
  have hu0 : 0 < u := by linarith
  have hlu := Real.log_nonneg hu
  refine ⟨fun x y => ?_, fun w j hj => ?_⟩
  · have hdec := (Hd l u h E K Lam 1 Z ζ hs hK1 hL1 one_pos le_rfl hU.good.full
      (fun x => (Complex.abs_re_le_norm _).trans (hU.size x)) fun x => by
        rw [one_mul]
        exact hU.height x).2
    have hlK : Real.log K ≤ κ * Real.log u := by
      rw [← Real.log_rpow hu0]
      exact Real.log_le_log (by linarith) hK
    have hlL : Real.log Lam ≤ κ * Real.log u := by
      rw [← Real.log_rpow hu0]
      exact Real.log_le_log (by linarith) hL
    have hb : Cd * (1 + Real.log u + Real.log K + Real.log Lam + Real.log (1 / 1)) ≤
        Cd * (1 + (1 + 2 * κ) * Real.log u) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [div_one, Real.log_one]
      linarith
    have h1 := hdec.mono hh.le hb x y
    have e : Real.exp (Cd * (1 + (1 + 2 * κ) * Real.log u)) =
        Real.exp Cd * u ^ (Cd * (1 + 2 * κ)) := by
      rw [Real.rpow_def_of_pos hu0, ← Real.exp_add]
      ring_nf
    rw [Real.exp_neg (Cd * _), e] at h1
    rwa [div_eq_inv_mul]
  · have hdist : h * torusDist w j ≤ h * n :=
      mul_le_mul_of_nonneg_left (moment_cell_dist hS hj.symm) hh.le
    have hroot : Real.sqrt (h * torusDist w j + h * n) ≤ 2 * Real.sqrt (h * n) := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      rw [mul_pow, Real.sq_sqrt hδ]
      linarith
    obtain ⟨k₁, k₂⟩ := Hm l u h E a _ K Lam Z ζ hs hU w j (by linarith)
    have hpow : a * (K + Lam) ^ 2 * u ^ 2 ≤ 4 * u ^ (3 * κ + 2) := by
      have e : u ^ (3 * κ + 2) = u ^ κ * (u ^ κ) ^ 2 * u ^ 2 := by
        rw [← pow_succ', ← Real.rpow_natCast (u ^ κ), ← Real.rpow_mul hu0.le,
          ← Real.rpow_natCast u, ← Real.rpow_add hu0]
        push_cast
        ring_nf
      have hκ0 := Real.rpow_nonneg hu0.le κ
      have h2 : (K + Lam) ^ 2 ≤ (2 * u ^ κ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc _ ≤ u ^ κ * (2 * u ^ κ) ^ 2 * u ^ 2 := by gcongr
        _ = _ := by rw [e]; ring
    have hfin : Cm * (a * (K + Lam) ^ 2 * u ^ 2) * Real.sqrt (h * torusDist w j + h * n) ≤
        8 * (Cm + 1) * u ^ (3 * κ + 2) * Real.sqrt (h * n) := by
      have hp := Real.rpow_nonneg hu0.le (3 * κ + 2)
      calc _ ≤ (Cm + 1) * (4 * u ^ (3 * κ + 2)) * (2 * Real.sqrt (h * n)) := by
            gcongr
            linarith
        _ = _ := by ring
    refine ⟨?_, fun z hz => ?_⟩
    · rw [norm_sub_rev]
      exact k₁.trans hfin
    · rw [norm_sub_rev]
      exact (k₂ z (hroot.trans hz)).trans hfin

/-! ### The generator on the test -/

/-- The second derivative of the test before (23.6) [eq:G45] as a form in the derivatives of `Z`:
its size, and its variation when the derivatives vary, with `|g|^{2m−2}` taken out. -/
private lemma moment_form {m : ℕ} (hm : 1 ≤ m) (g : ℂ) {Φ : ℂ → ℂ → ℂ → ℝ}
    (hΦ : ∀ a b c, Φ a b c =
      m * ((m - 1 : ℕ) * (‖g‖ ^ 2) ^ (m - 1 - 1) * (2 * inner ℝ g b)) * (2 * inner ℝ g a) +
        m * (‖g‖ ^ 2) ^ (m - 1) * (2 * (inner ℝ g c + inner ℝ b a))) :
    (∀ a b c, |Φ a b c| ≤
      m ^ 2 * (6 * (‖a‖ * ‖b‖) + 2 * (‖g‖ * ‖c‖)) * ‖g‖ ^ (2 * m - 2)) ∧
      ∀ a b c a' b' c', |Φ a b c - Φ a' b' c'| ≤
        m ^ 2 * (6 * (‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖) + 2 * (‖g‖ * ‖c - c'‖)) *
          ‖g‖ ^ (2 * m - 2) := by
  have hsize : ∀ a b c, |Φ a b c| ≤
      m ^ 2 * (6 * (‖a‖ * ‖b‖) + 2 * (‖g‖ * ‖c‖)) * ‖g‖ ^ (2 * m - 2) := fun a b c => by
    obtain ⟨k1, k2, k3⟩ := moment_outer hm g a b c
    rw [real_inner_comm] at k2
    rw [hΦ, mul_add 2, mul_add (m * (‖g‖ ^ 2) ^ (m - 1))]
    refine (abs_add_le _ _).trans ((add_le_add k3 ((abs_add_le _ _).trans
      (add_le_add k1 k2))).trans (le_of_eq ?_))
    ring
  refine ⟨hsize, fun a b c a' b' c' => ?_⟩
  have e : Φ a b c - Φ a' b' c' = Φ (a - a') b (c - c') + Φ a' (b - b') 0 := by
    simp only [hΦ, inner_sub_right, inner_sub_left, inner_zero_right]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (hsize _ _ _) (hsize _ _ _)).trans (le_of_eq ?_))
  rw [norm_zero]
  ring

/-- The change of products of two and of three entries before (23.6) [eq:G45]. -/
private lemma moment_prod {p q r p' q' r' : ℂ} {A ω : ℝ} (hA : 0 ≤ A) (hp : ‖p‖ ≤ A) (hq : ‖q‖ ≤ A)
    (hq' : ‖q'‖ ≤ A) (hr' : ‖r'‖ ≤ A) (h1 : ‖p' - p‖ ≤ ω) (h2 : ‖q' - q‖ ≤ ω)
    (h3 : ‖r' - r‖ ≤ ω) :
    ‖p' * q' - p * q‖ ≤ 2 * A * ω ∧ ‖p' * q' * r' - p * q * r‖ ≤ 3 * A ^ 2 * ω := by
  have hω : 0 ≤ ω := (norm_nonneg _).trans h1
  have k : ‖p' * q' - p * q‖ ≤ 2 * A * ω := by
    rw [show p' * q' - p * q = (p' - p) * q' + p * (q' - q) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul h1 hq' (norm_nonneg _) hω
    have a2 := mul_le_mul hp h2 (norm_nonneg _) hA
    linarith
  refine ⟨k, ?_⟩
  rw [show p' * q' * r' - p * q * r = (p' * q' - p * q) * r' + p * q * (r' - r) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul p q]
  have a1 := mul_le_mul k hr' (norm_nonneg _) (by positivity)
  have a2 := mul_le_mul (mul_le_mul hp hq (norm_nonneg _) hA) h3 (norm_nonneg _) (by positivity)
  linarith

/-- The geometric mean of the variation and the decay before (23.6) [eq:G45], in one cell: `θ` is
`δ^{1/4}` and `ε²` the decay from the cell. -/
private lemma moment_mean {n M θ ε S ω : ℝ} (hn : 0 ≤ n) (hM : 0 ≤ M) (hθ : 0 ≤ θ)
    (hnθ : 1 ≤ n * θ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hS : S ≤ M * ε ^ 2) (hω : ω ≤ M * θ ^ 2) :
    4 * n ^ 2 * min ω (2 * S) + 3 * n * S ≤ 11 * M * (n ^ 2 * (θ * ε)) := by
  have h1 : min ω (2 * S) ≤ 2 * M * (θ * ε) := by
    rcases le_total θ ε with h | h
    · refine (min_le_left _ _).trans (hω.trans ?_)
      have := mul_le_mul_of_nonneg_left h hθ
      nlinarith [mul_nonneg hM (mul_nonneg hθ hε)]
    · refine (min_le_right _ _).trans ?_
      have := mul_le_mul_of_nonneg_right h hε
      nlinarith
  have h2 : n * S ≤ M * (n ^ 2 * (θ * ε)) := by
    have a1 : ε ^ 2 ≤ ε := by nlinarith
    calc n * S ≤ n * (M * ε) := by gcongr; exact hS.trans (by gcongr)
      _ ≤ n * (M * ε) * (n * θ) := le_mul_of_one_le_right (by positivity) hnθ
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * n ^ 2)
  linarith

/-- The generator on the test before (23.6) [eq:G45], from the decay with the number `A` of the
entries of both fields and the variation `Wδ^{1/2}` in a cell of the first one. -/
private lemma moment_gen_bound {E h n v A W Cs : ℝ} {cg : CellGrid l} {o : Site l → Site l}
    {ζ : Site l → ℂ} {p : (Site l → ℝ) × (Site l → ℝ)} {m : ℕ} (hS : CellSampling cg o n)
    (hh : 0 < h) (hh1 : h ≤ 1) (hδ : h * n ≤ 1 / 64) (hhδ : h ≤ (h * n) ^ 2) (hv0 : 0 ≤ v)
    (hv : v ≤ h ^ 2) (hA : 1 ≤ A) (hW : 1 ≤ W) (hCs : 0 ≤ Cs) (hm : 1 ≤ m)
    (hζ : ∀ x, h ^ 2 ≤ (ζ x).im)
    (hG₁ : ∀ x y, ‖unitG E ζ p.1 x y‖ ≤ A * Real.exp (-(h * torusDist x y / A)))
    (hG₂ : ∀ x y, ‖unitG E ζ p.2 x y‖ ≤ A * Real.exp (-(h * torusDist x y / A)))
    (hosc : ∀ w j : Site l, cg.cell j = cg.cell w →
      ‖unitG E ζ p.1 j j - unitG E ζ p.1 w w‖ ≤ W * Real.sqrt (h * n) ∧
        ∀ z, 2 * Real.sqrt (h * n) ≤ h * torusDist w z →
          ‖unitG E ζ p.1 j z - unitG E ζ p.1 w z‖ ≤ W * Real.sqrt (h * n))
    (hnear : ∀ z : Site l, h ^ 2 * ((Finset.univ.filter fun x => ∃ y, cg.cell y = cg.cell x ∧
      h * torusDist y z ≤ 2 * Real.sqrt (h * n)).card : ℝ) ≤
        Cs * (2 * Real.sqrt (h * n) + h * n) ^ 2) (x y : Site l) :
    ‖genPair cg o n v (momTest E ζ x y m) p‖ ≤
      44 * (48 * m ^ 2 * A ^ 4 * W) * (200 * A ^ 2 + 18 * Cs) * (h * n) ^ (1 / 4 : ℝ) *
        ‖unitG E ζ p.1 x y - unitG E ζ p.2 x y‖ ^ (2 * m - 2) := by
  have hA0 : 0 < A := by linarith
  have hn1 := hS.side.1
  have hn0 : 0 < n := by linarith
  -- the number `θ = δ^{1/4}`
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (h * n) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hδ0 : 0 < h * n := mul_pos hh hn0
  have hθ0 : 0 < θ := hθ ▸ Real.rpow_pos_of_pos hδ0 _
  have hθ1 : θ ≤ 1 := hθ ▸ Real.rpow_le_one hδ0.le (by linarith) (by norm_num)
  have hθ4 : θ ^ 4 = h * n := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    norm_num
  have hθ2 : Real.sqrt (h * n) = θ ^ 2 := by
    rw [← hθ4, show θ ^ 4 = (θ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hθ4θ : θ ^ 4 ≤ θ := pow_le_of_le_one hθ0.le hθ1 (by norm_num)
  have hδn : 1 ≤ h * n * n := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [show (h * n) ^ 2 = h * (h * n * n) by ring]
  have hn64 : 64 ≤ n := by nlinarith
  have hnθ : 1 ≤ n * θ := hδn.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hθ4 ▸ hθ4θ) hn0.le)
  rw [← hθ]
  simp only [hθ2] at hosc hnear
  -- the derivatives of the test
  obtain ⟨g, hg⟩ : ∃ g : (Site l → ℝ) × (Site l → ℝ) → ℂ,
    g = fun p => unitG E ζ p.1 x y - unitG E ζ p.2 x y := ⟨_, rfl⟩
  have hgp : unitG E ζ p.1 x y - unitG E ζ p.2 x y = g p := by rw [hg]
  rw [hgp]
  have hsec := moment_sec (E := E) (pow_pos hh 2) hζ x y m hg
  obtain ⟨-, d1, d2, e1, e2, -, -⟩ := moment_diff (E := E) (pow_pos hh 2) hζ x y hg
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ → ℂ → ℝ, ∀ a b c, Φ a b c =
      m * ((m - 1 : ℕ) * (‖g p‖ ^ 2) ^ (m - 1 - 1) * (2 * inner ℝ (g p) b)) *
          (2 * inner ℝ (g p) a) +
        m * (‖g p‖ ^ 2) ^ (m - 1) * (2 * (inner ℝ (g p) c + inner ℝ b a)) :=
    ⟨fun _ _ _ => _, fun _ _ _ => rfl⟩
  obtain ⟨hsize, hdiff⟩ := moment_form hm (g p) hΦ
  obtain ⟨P, hP⟩ : ∃ P : Site l → ℂ, ∀ j, P j = unitG E ζ p.1 x j * unitG E ζ p.1 j y :=
    ⟨fun _ => _, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Site l → ℂ,
      ∀ j, R j = unitG E ζ p.1 x j * unitG E ζ p.1 j j * unitG E ζ p.1 j y :=
    ⟨fun _ => _, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Site l → ℂ, ∀ j, V j = unitG E ζ p.2 x j * unitG E ζ p.2 j y :=
    ⟨fun _ => _, fun _ => rfl⟩
  have hrep : ∀ j, secDeriv (momTest E ζ x y m) p (dirFst j) (dirFst j) =
      ((Φ (-P j) (-P j) (R j + R j) : ℝ) : ℂ) := fun j => by
    rw [(hsec p _ _).2.2, d1, e1, hΦ, hP, hR]
  have hmix : ∀ j w, secDeriv (momTest E ζ x y m) p (dirFst j) (dirSnd w) =
      ((Φ (-P j) (V w) 0 : ℝ) : ℂ) := fun j w => by
    rw [(hsec p _ _).2.2, d1, d2, e2, hΦ, hP, hV]
  -- sizes of the entries
  have hexp1 : ∀ a b : Site l, Real.exp (-(h * torusDist a b / A)) ≤ 1 := fun a b =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hB₁ : ∀ a b, ‖unitG E ζ p.1 a b‖ ≤ A := fun a b =>
    (hG₁ a b).trans (mul_le_of_le_one_right hA0.le (hexp1 a b))
  have hB₂ : ∀ a b, ‖unitG E ζ p.2 a b‖ ≤ A := fun a b =>
    (hG₂ a b).trans (mul_le_of_le_one_right hA0.le (hexp1 a b))
  have hgA : ‖g p‖ ≤ 2 * A := by
    rw [← hgp]
    refine (norm_sub_le _ _).trans ?_
    linarith [hB₁ x y, hB₂ x y]
  obtain ⟨ε, hε⟩ : ∃ ε : Site l → ℝ, ∀ w, ε w = Real.exp (-(h * torusDist w x / (2 * A))) :=
    ⟨fun _ => _, fun _ => rfl⟩
  have hε0 : ∀ w, 0 ≤ ε w := fun w => hε w ▸ (Real.exp_pos _).le
  have hε1 : ∀ w, ε w ≤ 1 := fun w => by
    rw [hε]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hexp2 : ∀ {t : ℝ}, t ≤ 1 / 64 → Real.exp t ≤ 2 := fun ht =>
    (Real.exp_le_exp.2 (ht.trans (by
      have := Real.log_two_gt_d9
      linarith : (1 / 64 : ℝ) ≤ Real.log 2))).trans (Real.exp_log two_pos).le
  have hdiv : h * n / A ≤ 1 / 64 := (div_le_self hδ0.le hA).trans hδ
  have hcellexp : ∀ w j, cg.cell j = cg.cell w →
      Real.exp (-(h * torusDist x j / A)) ≤ 2 * ε w ^ 2 := fun w j hj => by
    have t1 : (torusDist w x : ℝ) ≤ torusDist w j + torusDist j x := by
      exact_mod_cast Return.transferSquares_torusDist_triangle w j x
    have t2 : (torusDist j x : ℝ) = torusDist x j := by
      exact_mod_cast Return.transferSquares_torusDist_comm j x
    have t3 := moment_cell_dist hS hj.symm
    have t4 : h * torusDist w x ≤ h * n + h * torusDist x j := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hh.le
    have t5 : -(h * torusDist x j / A) ≤ h * n / A + -(h * torusDist w x / A) := by
      have := div_le_div_of_nonneg_right t4 hA0.le
      rw [add_div] at this
      linarith
    have t6 : ε w ^ 2 = Real.exp (-(h * torusDist w x / A)) := by
      rw [hε, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      field_simp
    rw [t6]
    refine (Real.exp_le_exp.2 t5).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (hexp2 hdiv) (Real.exp_pos _).le
  have hPs : ∀ w j, cg.cell j = cg.cell w → ‖P j‖ ≤ 2 * A ^ 2 * ε w ^ 2 := fun w j hj => by
    rw [hP, norm_mul]
    calc _ ≤ A * (2 * ε w ^ 2) * A := by
          gcongr
          · exact (hG₁ x j).trans (by gcongr; exact hcellexp w j hj)
          · exact hB₁ j y
      _ = _ := by ring
  have hRs : ∀ w j, cg.cell j = cg.cell w → ‖R j‖ ≤ 2 * A ^ 3 * ε w ^ 2 := fun w j hj => by
    rw [hR, norm_mul, norm_mul]
    calc _ ≤ A * (2 * ε w ^ 2) * A * A := by
          gcongr
          · exact (hG₁ x j).trans (by gcongr; exact hcellexp w j hj)
          · exact hB₁ j j
          · exact hB₁ j y
      _ = _ := by ring
  have hPA : ∀ j, ‖P j‖ ≤ A ^ 2 := fun j => by
    rw [hP, norm_mul, sq]
    exact mul_le_mul (hB₁ _ _) (hB₁ _ _) (norm_nonneg _) hA0.le
  have hVA : ∀ j, ‖V j‖ ≤ A ^ 2 := fun j => by
    rw [hV, norm_mul, sq]
    exact mul_le_mul (hB₂ _ _) (hB₂ _ _) (norm_nonneg _) hA0.le
  -- one constant for all cells
  obtain ⟨N, hN⟩ : ∃ N, N = ‖g p‖ ^ (2 * m - 2) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN]
  simp only [← hN] at hsize hdiff
  obtain ⟨M, hM⟩ : ∃ M, M = 48 * m ^ 2 * A ^ 4 * W * N := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hMa : ∀ {t : ℝ}, 0 ≤ t → 28 * m ^ 2 * A ^ 4 * t * N ≤ M * t := fun {t} ht => by
    have k0 : 0 ≤ (m : ℝ) ^ 2 * A ^ 4 * t * N := by positivity
    have k1 := mul_le_mul_of_nonneg_left hW k0
    rw [hM]
    linarith
  have hMb : 48 * m ^ 2 * A ^ 3 * (W * θ ^ 2) * N ≤ M * θ ^ 2 := by
    have k0 : 0 ≤ 48 * (m : ℝ) ^ 2 * A ^ 3 * (W * θ ^ 2) * N := by positivity
    have k1 := mul_le_mul_of_nonneg_left hA k0
    rw [hM]
    linarith
  have hrepS : ∀ w j, cg.cell j = cg.cell w →
      ‖((Φ (-P j) (-P j) (R j + R j) : ℝ) : ℂ)‖ ≤ M * ε w ^ 2 := fun w j hj => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (hsize _ _ _).trans (le_trans ?_ (hMa (sq_nonneg (ε w))))
    rw [norm_neg]
    have h2 : ‖R j + R j‖ ≤ 4 * A ^ 3 * ε w ^ 2 := (norm_add_le _ _).trans (by
      linarith [hRs w j hj])
    calc _ ≤ (m : ℝ) ^ 2 * (6 * (2 * A ^ 2 * ε w ^ 2 * A ^ 2) +
          2 * (2 * A * (4 * A ^ 3 * ε w ^ 2))) * N := by
          gcongr
          · exact hPs w j hj
          · exact hPA j
      _ = _ := by ring
  have hmixS : ∀ w j, cg.cell j = cg.cell w →
      ‖((Φ (-P j) (V w) 0 : ℝ) : ℂ)‖ ≤ M * ε w ^ 2 := fun w j hj => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (hsize _ _ _).trans (le_trans ?_ (hMa (sq_nonneg (ε w))))
    rw [norm_neg, norm_zero, mul_zero, mul_zero, add_zero]
    have k0 : 0 ≤ (m : ℝ) ^ 2 * A ^ 4 * ε w ^ 2 * N := by positivity
    calc _ ≤ (m : ℝ) ^ 2 * (6 * (2 * A ^ 2 * ε w ^ 2 * A ^ 2)) * N := by
          gcongr
          · exact hPs w j hj
          · exact hVA w
      _ ≤ _ := by linarith
  -- the variation in a cell away from `x` and `y`
  have hprod : ∀ w j, 2 * θ ^ 2 ≤ h * torusDist w x → 2 * θ ^ 2 ≤ h * torusDist w y →
      cg.cell j = cg.cell w → ‖P j - P w‖ ≤ 2 * A * (W * θ ^ 2) ∧
        ‖R j - R w‖ ≤ 3 * A ^ 2 * (W * θ ^ 2) := fun w j hx hy hj => by
    obtain ⟨k₁, k₂⟩ := hosc w j hj
    have k₃ : ‖unitG E ζ p.1 x j - unitG E ζ p.1 x w‖ ≤ W * θ ^ 2 := by
      rw [unitG_symm E ζ p.1 x j, unitG_symm E ζ p.1 x w]
      exact k₂ x hx
    rw [hP, hP, hR, hR]
    exact ⟨(moment_prod hA0.le (hB₁ x w) (hB₁ w y) (hB₁ j y) (hB₁ j y) k₃ (k₂ y hy) (k₂ y hy)).1,
      (moment_prod hA0.le (hB₁ x w) (hB₁ w w) (hB₁ j j) (hB₁ j y) k₃ k₁ (k₂ y hy)).2⟩
  have hrepD : ∀ w j, 2 * θ ^ 2 ≤ h * torusDist w x → 2 * θ ^ 2 ≤ h * torusDist w y →
      cg.cell j = cg.cell w → ‖((Φ (-P j) (-P j) (R j + R j) : ℝ) : ℂ) -
        ((Φ (-P w) (-P w) (R w + R w) : ℝ) : ℂ)‖ ≤ M * θ ^ 2 := fun w j hx hy hj => by
    obtain ⟨k1, k2⟩ := hprod w j hx hy hj
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (hdiff _ _ _ _ _ _).trans (le_trans ?_ hMb)
    have k3 : ‖-P j - -P w‖ ≤ 2 * A * (W * θ ^ 2) := by
      rwa [← neg_sub', norm_neg]
    have k4 : ‖R j + R j - (R w + R w)‖ ≤ 2 * (3 * A ^ 2 * (W * θ ^ 2)) := by
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans (by linarith)
    calc _ ≤ (m : ℝ) ^ 2 * (6 * (2 * A * (W * θ ^ 2) * A ^ 2 + A ^ 2 * (2 * A * (W * θ ^ 2))) +
          2 * (2 * A * (2 * (3 * A ^ 2 * (W * θ ^ 2))))) * N := by
          gcongr
          · rw [norm_neg]
            exact hPA j
          · rw [norm_neg]
            exact hPA w
      _ = _ := by ring
  have hmixD : ∀ w j, 2 * θ ^ 2 ≤ h * torusDist w x → 2 * θ ^ 2 ≤ h * torusDist w y →
      cg.cell j = cg.cell w → ‖((Φ (-P j) (V w) 0 : ℝ) : ℂ) -
        ((Φ (-P w) (V w) 0 : ℝ) : ℂ)‖ ≤ M * θ ^ 2 := fun w j hx hy hj => by
    obtain ⟨k1, -⟩ := hprod w j hx hy hj
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (hdiff _ _ _ _ _ _).trans (le_trans ?_ hMb)
    have k3 : ‖-P j - -P w‖ ≤ 2 * A * (W * θ ^ 2) := by
      rwa [← neg_sub', norm_neg]
    rw [sub_self, sub_self, norm_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    have k0 : 0 ≤ (m : ℝ) ^ 2 * A ^ 3 * (W * θ ^ 2) * N := by positivity
    calc _ ≤ (m : ℝ) ^ 2 * (6 * (2 * A * (W * θ ^ 2) * A ^ 2)) * N := by
          gcongr
          exact hVA w
      _ ≤ _ := by linarith
  -- one cell
  obtain ⟨b, hb⟩ : ∃ b : Site l → ℝ, ∀ w, b w = θ * ε w +
      if 2 * θ ^ 2 ≤ h * torusDist w x ∧ 2 * θ ^ 2 ≤ h * torusDist w y then 0 else 1 :=
    ⟨fun _ => _, fun _ => rfl⟩
  have hb0 : ∀ w, 0 ≤ b w := fun w => by
    rw [hb]
    have := mul_nonneg hθ0.le (hε0 w)
    split_ifs <;> linarith
  have hrr : ∀ w ∈ Finset.univ.image o, o w = w := fun w hw => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hw
    exact hS.rep_const _ _ (hS.rep_mem z)
  have hcell : ∀ w ∈ Finset.univ.image o, ∀ φ : Site l → ℂ,
      (∀ j, cg.cell j = cg.cell w → ‖φ j‖ ≤ M * ε w ^ 2) →
      (∀ j, 2 * θ ^ 2 ≤ h * torusDist w x → 2 * θ ^ 2 ≤ h * torusDist w y →
        cg.cell j = cg.cell w → ‖φ j - φ w‖ ≤ M * θ ^ 2) →
      ‖(∑ j with cg.cell j = cg.cell w, φ j) - (n : ℂ) ^ 2 * φ w‖ ≤ 11 * M * (n ^ 2 * b w) ∧
      ‖((n / Real.sqrt (cellCard cg w) : ℝ) : ℂ) * (∑ j with cg.cell j = cg.cell w, φ j) -
        (n : ℂ) ^ 2 * φ w‖ ≤ 11 * M * (n ^ 2 * b w) := fun w hw φ h1 h2 => by
    have h3 : ∀ j, cg.cell j = cg.cell w → ‖φ j - φ w‖ ≤ 2 * (M * ε w ^ 2) := fun j hj =>
      (norm_sub_le _ _).trans (by linarith [h1 j hj, h1 w rfl])
    by_cases hfar : 2 * θ ^ 2 ≤ h * torusDist w x ∧ 2 * θ ^ 2 ≤ h * torusDist w y
    · have hbw : b w = θ * ε w := by rw [hb, ite_eq_left hfar, add_zero]
      have h4 := moment_mean hn0.le hM0 hθ0.le hnθ (hε0 w) (hε1 w) le_rfl (le_refl (M * θ ^ 2))
      obtain ⟨k1, k2⟩ := moment_cell_err hS (hrr w hw) φ h1 fun j hj =>
        le_min (h2 j hfar.1 hfar.2 hj) (h3 j hj)
      rw [hbw]
      exact ⟨k1.trans h4, k2.trans h4⟩
    · have hbw : 1 ≤ b w := by
        rw [hb, ite_eq_right hfar]
        linarith [mul_nonneg hθ0.le (hε0 w)]
      have h4 : 4 * n ^ 2 * (2 * (M * ε w ^ 2)) + 3 * n * (M * ε w ^ 2) ≤
          11 * M * (n ^ 2 * b w) := by
        have a1 : M * ε w ^ 2 ≤ M := mul_le_of_le_one_right hM0 (pow_le_one₀ (hε0 w) (hε1 w))
        have a2 : n ≤ n ^ 2 := by nlinarith
        have a3 := mul_nonneg hM0 (sq_nonneg n)
        calc _ ≤ 4 * n ^ 2 * (2 * M) + 3 * n ^ 2 * M := by gcongr
          _ = 11 * M * (n ^ 2 * 1) := by ring
          _ ≤ _ := by gcongr
      obtain ⟨k1, k2⟩ := moment_cell_err hS (hrr w hw) φ h1 h3
      exact ⟨k1.trans h4, k2.trans h4⟩
  -- the sum of the bounds of the cells
  have hsumb : h ^ 2 * ∑ j, b (o j) ≤ θ * (200 * A ^ 2 + 18 * Cs) := by
    have hεo : ∀ j, ε (o j) ≤ 2 * Real.exp (-(h / (2 * A) * torusDist j x)) := fun j => by
      have t1 : (torusDist j x : ℝ) ≤ torusDist j (o j) + torusDist (o j) x := by
        exact_mod_cast Return.transferSquares_torusDist_triangle j (o j) x
      have t2 := moment_cell_dist hS (hS.rep_mem j).symm
      have t3 : h / (2 * A) * torusDist j x ≤ h / (2 * A) * (n + torusDist (o j) x) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have t4 : h / (2 * A) * n ≤ 1 / 64 := by
        rw [div_mul_eq_mul_div]
        exact (div_le_self hδ0.le (by linarith)).trans hδ
      rw [hε]
      calc _ ≤ Real.exp (h / (2 * A) * n + -(h / (2 * A) * torusDist j x)) := by
            refine Real.exp_le_exp.2 ?_
            rw [mul_add] at t3
            rw [mul_div_right_comm]
            linarith
        _ ≤ _ := by
            rw [Real.exp_add]
            exact mul_le_mul_of_nonneg_right (hexp2 t4) (Real.exp_pos _).le
    have hs1 : h ^ 2 * ∑ j, ε (o j) ≤ 200 * A ^ 2 := by
      have hr : 0 < h / (2 * A) := by positivity
      have k1 := moment_exp_torus hr x
      have k2 : 2 * (1 + 2 / (h / (2 * A))) ≤ 10 * A / h := by
        have : 1 ≤ A / h := (one_le_div hh).2 (hh1.trans hA)
        have e : 2 / (h / (2 * A)) = 4 * (A / h) := by field_simp; ring
        rw [e, mul_div_assoc]
        linarith
      have k3 : (2 * (1 + 2 / (h / (2 * A)))) ^ 2 ≤ (10 * A / h) ^ 2 :=
        pow_le_pow_left₀ (by positivity) k2 2
      calc _ ≤ h ^ 2 * ∑ j, 2 * Real.exp (-(h / (2 * A) * torusDist j x)) := by
            gcongr with j _
            exact hεo j
        _ ≤ h ^ 2 * (2 * (10 * A / h) ^ 2) := by
            rw [← Finset.mul_sum]
            gcongr
            exact k1.trans k3
        _ = _ := by field_simp; ring
    have hs2 : h ^ 2 * ∑ j, (if 2 * θ ^ 2 ≤ h * torusDist (o j) x ∧
        2 * θ ^ 2 ≤ h * torusDist (o j) y then (0 : ℝ) else 1) ≤ 18 * Cs * θ := by
      have k1 : ∀ j, (if 2 * θ ^ 2 ≤ h * torusDist (o j) x ∧
          2 * θ ^ 2 ≤ h * torusDist (o j) y then (0 : ℝ) else 1) ≤
          (if ∃ z, cg.cell z = cg.cell j ∧ h * torusDist z x ≤ 2 * θ ^ 2 then 1 else 0) +
            if ∃ z, cg.cell z = cg.cell j ∧ h * torusDist z y ≤ 2 * θ ^ 2 then 1 else 0 :=
        fun j => by
          by_cases hx : 2 * θ ^ 2 ≤ h * torusDist (o j) x
          · by_cases hy : 2 * θ ^ 2 ≤ h * torusDist (o j) y
            · rw [ite_eq_left ⟨hx, hy⟩]
              positivity
            · rw [ite_eq_right fun h => hy h.2,
                ite_eq_left (c := ∃ z, cg.cell z = cg.cell j ∧ h * torusDist z y ≤ 2 * θ ^ 2)
                  ⟨o j, hS.rep_mem j, (not_le.1 hy).le⟩]
              exact le_add_of_nonneg_left (by positivity)
          · rw [ite_eq_right fun h => hx h.1,
              ite_eq_left (c := ∃ z, cg.cell z = cg.cell j ∧ h * torusDist z x ≤ 2 * θ ^ 2)
                ⟨o j, hS.rep_mem j, (not_le.1 hx).le⟩]
            exact le_add_of_nonneg_right (by positivity)
      have k2 : Cs * (2 * θ ^ 2 + h * n) ^ 2 ≤ 9 * Cs * θ := by
        have a1 : θ ^ 4 ≤ θ ^ 2 := pow_le_pow_of_le_one hθ0.le hθ1 (by norm_num)
        calc _ ≤ Cs * (3 * θ ^ 2) ^ 2 := by
              gcongr
              linarith
          _ = 9 * Cs * θ ^ 4 := by ring
          _ ≤ _ := by gcongr
      have k3 := (hnear x).trans k2
      have k4 := (hnear y).trans k2
      calc _ ≤ h ^ 2 * ∑ j, ((if ∃ z, cg.cell z = cg.cell j ∧
              h * torusDist z x ≤ 2 * θ ^ 2 then (1 : ℝ) else 0) +
            if ∃ z, cg.cell z = cg.cell j ∧ h * torusDist z y ≤ 2 * θ ^ 2 then 1 else 0) := by
            gcongr with j _
            exact k1 j
        _ ≤ _ := by
            rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, mul_add]
            linarith
    simp only [hb]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have k5 := mul_le_mul_of_nonneg_left hs1 hθ0.le
    linarith
  -- the generator
  have hsum : ∀ f : Site l → ℂ, (∀ w ∈ Finset.univ.image o, ‖f w‖ ≤ 11 * M * (n ^ 2 * b w)) →
      ‖∑ w ∈ Finset.univ.image o, f w‖ ≤ 22 * M * ∑ j, b (o j) := fun f hf => by
    refine (norm_sum_le_of_le _ hf).trans ?_
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (moment_cell_count hS hn64 hb0)
      (by positivity : 0 ≤ 11 * M)
    linarith
  unfold genPair
  simp only [hrep, hmix]
  have q1 := hsum _ fun w hw =>
    (hcell w hw (fun j => ((Φ (-P j) (-P j) (R j + R j) : ℝ) : ℂ)) (hrepS w) (hrepD w)).1
  have q2 := hsum _ fun w hw =>
    (hcell w hw (fun j => ((Φ (-P j) (V w) 0 : ℝ) : ℂ)) (hmixS w) (hmixD w)).2
  have hsb0 : 0 ≤ ∑ j, b (o j) := Finset.sum_nonneg fun j _ => hb0 _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hv0,
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ v * (22 * M * ∑ j, b (o j)) + v * (22 * M * ∑ j, b (o j)) := by
        gcongr
        linarith
    _ = v * (44 * M * ∑ j, b (o j)) := by ring
    _ ≤ h ^ 2 * (44 * M * ∑ j, b (o j)) := by gcongr
    _ = 44 * M * (h ^ 2 * ∑ j, b (o j)) := by ring
    _ ≤ 44 * M * (θ * (200 * A ^ 2 + 18 * Cs)) := by gcongr
    _ = _ := by rw [hM]; ring

/-- The generator on the test, before (23.6) [eq:G45]: at a pair of potentials with the local bounds
it is at most `u^{C₀}δ^{1/4}|Z|^{2m−2}` for `1 ≤ m ≤ 2u`, with `δ = hn`. The exponent `C₀` depends
only on the power `κ` of the bounds. -/
theorem momTest_gen (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (l : ℕ) [NeZero l]
    (u h E n v a K Lam : ℝ) (cg : CellGrid l) (o : Site l → Site l) (ζ : Site l → ℂ)
    (p : (Site l → ℝ) × (Site l → ℝ)) (m : ℕ), 2 ≤ u → RestartScale l u h E → CellSampling cg o n →
    h * n ≤ 1 / 64 → h ≤ (h * n) ^ 2 → 0 ≤ v → v ≤ 2 * h ^ 2 / u →
    UnitHeight h a (h * n) K Lam p.1 ζ → UnitHeight h a (h * n) K Lam p.2 ζ →
    a ≤ u ^ κ → K ≤ u ^ κ → Lam ≤ u ^ κ → 1 ≤ m → (m : ℝ) ≤ 2 * u → ∀ x y : Site l,
      ‖genPair cg o n v (momTest E ζ x y m) p‖ ≤ u ^ C₀ * (h * n) ^ (1 / 4 : ℝ) *
        ‖unitG E ζ p.1 x y - unitG E ζ p.2 x y‖ ^ (2 * m - 2) := by
  obtain ⟨c, C, hc, hC, H⟩ := moment_entry κ
  obtain ⟨Cs, hCs, Hs⟩ := sampling_near
  -- the constant and the exponent
  obtain ⟨k, hk⟩ : ∃ k, k = 44 * (48 * 4 * C) * (218 * (Cs + 1)) * Real.exp c ^ 6 := ⟨_, rfl⟩
  have hec : 1 ≤ Real.exp c := Real.one_le_exp (by linarith)
  have hk1 : 1 ≤ k := by
    have a1 : 1 ≤ Real.exp c ^ 6 := one_le_pow₀ hec
    have a2 : 1 ≤ C * (Cs + 1) := one_le_mul_of_one_le_of_one_le hC (by linarith)
    have a3 := one_le_mul_of_one_le_of_one_le a2 a1
    have e : k = 44 * (48 * 4) * 218 * (C * (Cs + 1) * Real.exp c ^ 6) := by rw [hk]; ring
    rw [e]
    linarith
  have hlogk : 0 ≤ Real.log k / Real.log 2 :=
    div_nonneg (Real.log_nonneg hk1) (Real.log_nonneg one_le_two)
  refine ⟨Real.log k / Real.log 2 + (2 + (3 * κ + 2) + c * (1 + 2 * κ) * 6), by positivity,
    fun l _ u h E n v a K Lam cg o ζ p m hu hs hS hδ hhδ hv0 hv hU₁ hU₂ ha hK hL hm hmu x y => ?_⟩
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨g1, o1⟩ := H l u h E n a K Lam cg o ζ p.1 hu1 hs hS hδ hU₁ ha hK hL
  obtain ⟨g2, -⟩ := H l u h E n a K Lam cg o ζ p.2 hu1 hs hS hδ hU₂ ha hK hL
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp c * u ^ (c * (1 + 2 * κ)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = C * u ^ (3 * κ + 2) := ⟨_, rfl⟩
  rw [← hA] at g1 g2
  rw [← hW] at o1
  have hA1 : 1 ≤ A :=
    hA ▸ one_le_mul_of_one_le_of_one_le hec (Real.one_le_rpow hu1 (by positivity))
  have hW1 : 1 ≤ W :=
    hW ▸ one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hu1 (by positivity))
  have hv' : v ≤ h ^ 2 := hv.trans (by
    rw [div_le_iff₀ hu0, mul_comm]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg h))
  refine (moment_gen_bound hS hs.mesh.1 hs.mesh.2 hδ hhδ hv0 hv' hA1 hW1 hCs.le hm hU₁.height g1 g2
    o1 (fun z => Hs l h n _ cg o hs.mesh.1 (by positivity) hS z) x y).trans ?_
  have hnn : 0 ≤ (h * n) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg hs.mesh.1.le (by linarith [hS.side.1])) _
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hnn) (by positivity)
  have hkpow : k ≤ u ^ (Real.log k / Real.log 2) := by
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h3 : (2 : ℝ) ^ (Real.log k / Real.log 2) = k := by
      rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ h2.ne', Real.exp_log (by linarith)]
    calc k = 2 ^ (Real.log k / Real.log 2) := h3.symm
      _ ≤ _ := Real.rpow_le_rpow two_pos.le hu hlogk
  have hA2 : 200 * A ^ 2 + 18 * Cs ≤ 218 * (Cs + 1) * A ^ 2 := by
    have a1 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
    have a2 := mul_le_mul_of_nonneg_left a1 hCs.le
    have a3 := mul_nonneg hCs.le (by linarith : 0 ≤ A ^ 2)
    linarith
  have hA6 : A ^ 6 = Real.exp c ^ 6 * u ^ (c * (1 + 2 * κ) * 6) := by
    rw [hA, mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu0.le]
    norm_num
  calc _ ≤ 44 * (48 * (2 * u) ^ 2 * A ^ 4 * W) * (218 * (Cs + 1) * A ^ 2) := by gcongr
    _ = 44 * (48 * 4) * (218 * (Cs + 1)) * W * u ^ 2 * A ^ 6 := by ring
    _ = k * (u ^ (2 : ℝ) * u ^ (3 * κ + 2) * u ^ (c * (1 + 2 * κ) * 6)) := by
        rw [hA6, hW, hk, Real.rpow_two]
        ring
    _ ≤ u ^ (Real.log k / Real.log 2) *
          (u ^ (2 : ℝ) * u ^ (3 * κ + 2) * u ^ (c * (1 + 2 * κ) * 6)) := by gcongr
    _ = _ := by rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]

end AndersonEdge
