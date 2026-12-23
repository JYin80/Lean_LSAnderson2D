module

public import Anderson2D.Stage.PropAssemblyProb
public import Anderson2D.Stage.AsmTail
public import Anderson2D.Stage.AsmBridge
public import Anderson2D.Stage.PassDiagPath
public import Anderson2D.Stage.FourthWeight
public import Anderson2D.Return.JumpRest
public import Anderson2D.PathWarm.TrRestart

/-!
# The induction along the joins of Proposition 8

The stopped bundle of §14 at every node and incoming state of a history that passes the tests,
over an abstract frame and abstract allowances (Proposition 8 [wa:prop]): the uniqueness of the
positive root without a gap, the join with zero correction, the corrections stopped at a join, the
order of the lines at one place, the induction over the joins, the constants of the step units, and
Proposition 9 [co:jump] at a join of the process.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The positive root without a gap -/

section Unique

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two resolvents: `G' − G = G'·diag(a' − a)·G`. -/
private theorem ap_resolvent_diff {S G G' : Matrix ι ι ℂ} {a a' : ι → ℂ}
    (hG : (S - diagonal a) * G = 1) (hG' : (S - diagonal a') * G' = 1) :
    G' - G = G' * diagonal (fun z => a' z - a z) * G := by
  have h1 : G' * (S - diagonal a') = 1 := mul_eq_one_comm.1 hG'
  have h2 : diagonal (fun z => a' z - a z) = (S - diagonal a) - (S - diagonal a') := by
    rw [sub_sub_sub_cancel_left, diagonal_sub]
  rw [h2, Matrix.mul_sub, h1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hG, Matrix.mul_one]

/-- The real part of the product of two numbers of the open upper half plane is negative when the
product is real. -/
private theorem ap_mul_re_neg {p q : ℂ} (hp : 0 < p.im) (hq : 0 < q.im) (h : (p * q).im = 0) :
    (p * q).re < 0 := by
  rw [Complex.mul_im] at h
  rw [Complex.mul_re]
  have h1 : (p.re * q.re - p.im * q.im) * p.im = -(q.im * (p.re ^ 2 + p.im ^ 2)) := by
    linear_combination p.re * h
  have h2 : 0 < q.im * (p.re ^ 2 + p.im ^ 2) := by positivity
  by_contra h3
  have := mul_nonneg (not_lt.1 h3) hp.le
  linarith

omit [DecidableEq ι] in
/-- If `‖∑ c‖ ≥ ∑ ‖c‖` then every term has the direction of the sum. -/
private theorem ap_aligned (c : ι → ℂ) (h : ∑ z, ‖c z‖ ≤ ‖∑ z, c z‖) (x : ι) :
    (c x * star (∑ z, c z)).re = ‖c x‖ * ‖∑ z, c z‖ := by
  set s := ∑ z, c z with hs
  have hle : ∀ z, (c z * star s).re ≤ ‖c z‖ * ‖s‖ := fun z =>
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have h1 : ∑ z, (c z * star s).re = ‖s‖ * ‖s‖ := by
    rw [← Complex.re_sum, ← Finset.sum_mul, ← hs, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq]
  have h2 : ∑ z, ‖c z‖ * ‖s‖ ≤ ∑ z, (c z * star s).re := by
    rw [h1, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  exact (Finset.sum_eq_sum_iff_of_le fun z _ => hle z).1
    (le_antisymm (Finset.sum_le_sum fun z _ => hle z) h2) x (Finset.mem_univ x)

/-- Uniqueness in the product of upper half planes for the diagonal equation of a Hermitian matrix
`S`, (4.2) [eq:field], without a gap: two fields `a, a'` with positive imaginary parts, whose
resolvents `G = (S − a)⁻¹`, `G' = (S − a')⁻¹` have `Im G_xx = w_x Im a_x` and
`(G' − G)_xx = w_x(a' − a)_x` with weights `w_x > 0`, are equal. -/
theorem prop_asm_halfplane_unique {S G G' : Matrix ι ι ℂ} (hS : S.IsHermitian) {a a' : ι → ℂ}
    {w : ι → ℝ} (hw : ∀ x, 0 < w x) (ha : ∀ x, 0 < (a x).im) (ha' : ∀ x, 0 < (a' x).im)
    (hG : (S - diagonal a) * G = 1) (hG' : (S - diagonal a') * G' = 1)
    (him : ∀ x, (G x x).im = w x * (a x).im)
    (hd : ∀ x, G' x x - G x x = (w x : ℂ) * (a' x - a x)) : a' = a := by
  classical
  have him' : ∀ x, (G' x x).im = w x * (a' x).im := fun x => by
    have h := congrArg Complex.im (hd x)
    rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.sub_im, him x] at h
    linarith
  by_contra hne
  obtain ⟨x₁, hx₁⟩ : ∃ x, a' x ≠ a x := by
    by_contra h
    exact hne (funext fun x => not_not.1 fun h' => h ⟨x, h'⟩)
  set f : ι → ℝ := fun z => ‖a' z - a z‖ / Real.sqrt ((a' z).im * (a z).im) with hf
  have hs0 : ∀ z, 0 < Real.sqrt ((a' z).im * (a z).im) := fun z =>
    Real.sqrt_pos.2 (mul_pos (ha' z) (ha z))
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ f ⟨x₁, Finset.mem_univ _⟩
  have hM : 0 < f x := (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hx₁)) (hs0 x₁)).trans_le
    (hx x₁ (Finset.mem_univ _))
  have hδ : ∀ z, ‖a' z - a z‖ = f z * Real.sqrt ((a' z).im * (a z).im) := fun z =>
    (div_mul_cancel₀ _ (hs0 z).ne').symm
  -- the equation at the maximum
  set c : ι → ℂ := fun z => G' x z * (a' z - a z) * G z x with hc
  have hsum : ∑ z, c z = (w x : ℂ) * (a' x - a x) := by
    have h := congrFun (congrFun (ap_resolvent_diff hG hG') x) x
    rw [Matrix.sub_apply, hd x, Matrix.mul_apply] at h
    rw [h]
    exact Finset.sum_congr rfl fun z _ => by rw [mul_diagonal]
  set u : ι → ℝ := fun z => Real.sqrt (a' z).im * ‖G' x z‖ with hu
  set v : ι → ℝ := fun z => Real.sqrt (a z).im * ‖G z x‖ with hv
  have hu2 : ∑ z, u z ^ 2 = w x * (a' x).im := by
    rw [← him' x, Ward.weighted_row hS hG' x]
    exact Finset.sum_congr rfl fun z _ => by rw [hu, mul_pow, Real.sq_sqrt (ha' z).le]
  have hv2 : ∑ z, v z ^ 2 = w x * (a x).im := by
    rw [← him x, Ward.weighted_column hS hG x]
    exact Finset.sum_congr rfl fun z _ => by rw [hv, mul_pow, Real.sq_sqrt (ha z).le]
  have hCS : ∑ z, u z * v z ≤ w x * Real.sqrt ((a' x).im * (a x).im) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    rw [hu2, hv2] at h
    refine le_of_sq_le_sq ?_ (mul_nonneg (hw x).le (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (mul_pos (ha' x) (ha x)).le]
    linarith
  have hterm : ∑ z, ‖c z‖ ≤ ‖∑ z, c z‖ := by
    calc ∑ z, ‖c z‖ ≤ ∑ z, f x * (u z * v z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [hc, norm_mul, norm_mul, hδ z, Real.sqrt_mul (ha' z).le]
          have h1 : 0 ≤ u z * v z := by positivity
          calc ‖G' x z‖ * (f z * (Real.sqrt (a' z).im * Real.sqrt (a z).im)) * ‖G z x‖
              = f z * (u z * v z) := by rw [hu, hv]; ring
            _ ≤ f x * (u z * v z) := mul_le_mul_of_nonneg_right (hx z (Finset.mem_univ _)) h1
      _ = f x * ∑ z, u z * v z := by rw [Finset.mul_sum]
      _ ≤ f x * (w x * Real.sqrt ((a' x).im * (a x).im)) := mul_le_mul_of_nonneg_left hCS hM.le
      _ = ‖∑ z, c z‖ := by
          rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x).le, hδ x]
          ring
  have hal := ap_aligned c hterm x
  have hδx : 0 < ‖a' x - a x‖ := by
    rw [hδ x]
    exact mul_pos hM (hs0 x)
  have hGx : 0 < (G x x).im := by rw [him x]; exact mul_pos (hw x) (ha x)
  have hGx' : 0 < (G' x x).im := by rw [him' x]; exact mul_pos (hw x) (ha' x)
  have e1 : c x * star (∑ z, c z) =
      ((w x * ‖a' x - a x‖ ^ 2 : ℝ) : ℂ) * (G' x x * G x x) := by
    have h := Complex.mul_conj' (a' x - a x)
    rw [hsum, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    rw [← h]
    simp only [hc]
    ring
  have e2 : ‖c x‖ * ‖∑ z, c z‖ = (w x * ‖a' x - a x‖ ^ 2) * ‖G' x x * G x x‖ := by
    rw [hsum, hc, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hw x).le]
    ring
  rw [e1, e2, Complex.re_ofReal_mul] at hal
  have hal' := mul_left_cancel₀ (mul_pos (hw x) (pow_pos hδx 2)).ne' hal
  have him0 : (G' x x * G x x).im = 0 := by
    have h1 := Complex.sq_norm (G' x x * G x x)
    rw [← hal', Complex.normSq_apply] at h1
    have h2 : (G' x x * G x x).im * (G' x x * G x x).im = 0 := by linarith
    exact mul_self_eq_zero.1 h2
  have h3 := ap_mul_re_neg hGx' hGx him0
  rw [hal'] at h3
  exact absurd (norm_nonneg _) (not_le.2 h3)

end Unique

/-- The positive root of the field equation (4.2) [eq:field] for a Hermitian `H` and `β > 0` is
unique; no gap is assumed. -/
theorem prop_asm_root_unique {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E β : ℝ}
    (hβ : 0 < β) {ν ν' : Site l → ℂ} (h : IsPositiveRoot H E β ν)
    (h' : IsPositiveRoot H E β ν') : ν' = ν := by
  have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have key : ∀ {μ : Site l → ℂ}, IsPositiveRoot H E β μ →
      (H - diagonal (fun z => (E : ℂ) + (β : ℂ) * μ z)) * (fieldPencil H E β μ)⁻¹ = 1 :=
    fun hμ => by
      rw [← root_pencil_eq]
      exact mul_nonsing_inv _ hμ.1
  have him : ∀ (μ : Site l → ℂ) x, ((E : ℂ) + (β : ℂ) * μ x).im = β * (μ x).im := fun μ x => by
    simp
  have hu := prop_asm_halfplane_unique hH (w := fun _ => β⁻¹) (fun _ => inv_pos.2 hβ)
    (fun x => by rw [him]; exact mul_pos hβ (h.2.2 x))
    (fun x => by rw [him]; exact mul_pos hβ (h'.2.2 x)) (key h) (key h')
    (fun x => by rw [← h.2.1 x, him]; field_simp)
    (fun x => by
      rw [← h.2.1 x, ← h'.2.1 x]
      push_cast
      field_simp
      ring)
  funext x
  have h1 := congrFun hu x
  exact mul_left_cancel₀ hβ' (add_left_cancel h1)

/-! ### The join with zero correction -/

section ZeroJoin

/-- The pencil of (15.10) [co:wood] with zero correction. -/
private theorem ap_pencil_zero (d : RespData l) (v : Site l → ℂ) :
    CommonJump.pencil (realL d) 1 (jumpPhi d 0) v =
      (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) - diagonal v := by
  simp [CommonJump.pencil, jumpPhi]

/-- The fixed point with zero correction is unique in every ball of radius `t < 1` at a positive
solution. -/
private theorem ap_jumpOk_root {d : RespData l} (hd : RootState d) (hL : (realL d).IsSymm)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) : JumpOk d 0 t := by
  obtain ⟨hβ, -, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ x, 0 < d.y x := hν.2.2
  set S : Matrix (Site l) (Site l) ℂ := (realL d).map Complex.ofReal with hS
  have hSH : S.IsHermitian := by
    refine Matrix.IsHermitian.ext fun x z => ?_
    simp only [hS, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    rw [hL.apply]
  have hI : Complex.I • (1 : Matrix (Site l) (Site l) ℂ) = diagonal fun _ => Complex.I :=
    Matrix.smul_one_eq_diagonal _
  have hdet : IsUnit d.C.det := by
    by_contra hn
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hn] at hroot
    have h := congrArg Complex.im (congrFun (congrFun hroot 0) 0)
    simp [hS] at h
  have hCinv : (S - diagonal fun _ => Complex.I) * d.C = 1 := by
    rw [← hI, ← hroot]
    exact nonsing_inv_mul _ hdet
  have hres : CommonJump.resolvent (realL d) = d.C := by
    rw [CommonJump.resolvent, ← hroot]
    exact Matrix.nonsing_inv_nonsing_inv _ hdet
  have hCx : ∀ x, d.C x x = ((d.β * d.y x : ℝ) : ℂ) * d.ν x := fun x => by
    have h1 : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have h2 : d.G x x = d.ν x := by rw [hG]; exact (hν.2.1 x).symm
    simp only [RespData.C, of_apply, h2]
    push_cast
    linear_combination (d.β : ℂ) * d.ν x * h1
  have hw0 : ∀ x, 0 < jumpW d x := fun x => mul_pos hβ (pow_pos (hy x) 2)
  have him : ∀ x, (d.C x x).im = jumpW d x * Complex.I.im := fun x => by
    rw [hCx, Complex.im_ofReal_mul, Complex.I_im, mul_one, jumpW]
    change d.β * d.y x * d.y x = _
    ring
  have hpen0 : CommonJump.pencil (realL d) 1 (jumpPhi d 0) 0 = d.C⁻¹ := by
    rw [ap_pencil_zero, hroot]
    simp [hS]
  refine ⟨0, ⟨fun x => by simpa using ht0, funext fun x => ?_⟩, fun v ⟨hv, hfix⟩ => ?_⟩
  · rw [fieldMap, hpen0, hres, Matrix.nonsing_inv_nonsing_inv _ hdet]
    simp
  have hvim : ∀ x, 0 < (Complex.I + v x).im := fun x => by
    have h1 := (Complex.abs_im_le_norm (v x)).trans (hv x)
    have h2 := neg_abs_le (v x).im
    rw [Complex.add_im, Complex.I_im]
    linarith
  have hpen : CommonJump.pencil (realL d) 1 (jumpPhi d 0) v =
      S - diagonal fun x => Complex.I + v x := by
    rw [ap_pencil_zero, hI, sub_sub, diagonal_add]
  have hunit : IsUnit (S - diagonal fun x => Complex.I + v x).det := by
    have h := root_det_ne_zero hSH (E := 0) one_pos hvim
    rw [root_pencil_eq] at h
    simpa using isUnit_iff_ne_zero.2 h
  have hu := prop_asm_halfplane_unique hSH hw0 (fun _ => by simp) hvim hCinv
    (mul_nonsing_inv _ hunit)
    him fun x => by
      have h := congrFun hfix x
      rw [fieldMap, hpen, hres, div_eq_iff (Complex.ofReal_ne_zero.2 (hw0 x).ne'),
        Matrix.sub_apply] at h
      rw [h]
      ring
  funext x
  have h := congrFun hu x
  simpa using h

/-- The fixed point with zero correction at the zero field, the state of a failed search. -/
private theorem ap_jumpOk_fail {d : RespData l} (hν : d.ν = 0) {t : ℝ} (ht0 : 0 ≤ t) :
    JumpOk d 0 t := by
  have hw : ∀ x, jumpW d x = 0 := fun x => by simp [jumpW, RespData.y, hν]
  have hf : ∀ v, fieldMap (realL d) 1 (jumpPhi d 0) (jumpW d) v = 0 := fun v => by
    funext x
    simp [fieldMap, hw]
  exact ⟨0, ⟨fun x => by simpa using ht0, hf 0⟩, fun v hv => by rw [← hv.2, hf]⟩

/-- The mixed bound weakens. -/
private theorem ap_mixLe_mono {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) {M : Matrix (Site l) (Site l) ℂ}
    {t t' : ℝ} (h : MixLe c M t) (ht : 0 ≤ t → t ≤ t') : MixLe c M t' := by
  intro x
  have h0 : ∀ (p : ℝ) (v : Site l → ℂ), 0 ≤ wNorm p c v := fun p v =>
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _
  rcases le_or_gt 0 t with h1 | h1
  · exact (h x).trans (mul_le_mul_of_nonneg_right (ht h1) (h0 _ _))
  · have h2 := (h0 4 (M *ᵥ x)).trans (h x)
    have h3 : wNorm (4 / 3) c x = 0 := by
      refine le_antisymm ?_ (h0 _ _)
      by_contra h4
      have := mul_neg_of_neg_of_pos h1 (not_le.1 h4)
      linarith
    have h4 := h x
    rw [h3, mul_zero] at h4
    rwa [h3, mul_zero]

/-- `0 ≤ 𝒫` and the passive diagonals and the form at a positive solution or a zero field. -/
private theorem ap_state_facts {d : RespData l} (hβ : 0 ≤ d.β) (hm : 0 ≤ d.m)
    (hd : RootState d ∨ d.ν = 0) :
    (∀ x, 0 ≤ d.mass x) ∧ LoewnerLe 0 d.Lap ∧
      ∀ w : ℝ, 1 ≤ w → ∀ x, 0 ≤ (passiveN d.C w x x).re / (d.m * d.mass x) := by
  have hmass : ∀ x, 0 ≤ d.mass x := fun x => mul_nonneg (div_nonneg hβ hm) (sq_nonneg _)
  rcases hd with hd | hν
  · refine ⟨hmass, (field_markov d hd).2.2.2.2.2.1, fun w hw x => ?_⟩
    have h := (passDiagPath_obs_root d hd (v := (w - 1) * d.β)
      (mul_nonneg (by linarith) hβ) x).2
    have e : wideLam d ((w - 1) * d.β) = w := by
      rw [wideLam, mul_div_assoc, div_self hd.1.ne', mul_one]
      ring
    rwa [e] at h
  · have hy : ∀ x, d.y x = 0 := fun x => by simp [RespData.y, hν]
    have hC : d.C = 0 := by
      ext a b
      simp [RespData.C, hy]
    have hms : d.mass = fun _ => 0 := funext fun x => by simp [RespData.mass, hy]
    have hT : (of d.T0 : Matrix (Site l) (Site l) ℝ) = 0 := by
      ext a b
      simp [RespData.T0, hC]
    refine ⟨hmass, fun f => ?_, fun w _ x => by simp [hms]⟩
    rw [RespData.Lap, hT, hms]
    simp

/-- Proposition 9 [co:jump] at a join with zero correction: the state agrees with itself, with the
outputs `JoinOK` of the join, both at a positive solution and at the zero field of a failed search.
The root is not assumed to exist. -/
theorem prop_asm_joinOK_zero {d : RespData l} (hβ : 0 ≤ d.β) (hm : 0 ≤ d.m)
    (hd : (RootState d ∧ (realL d).IsSymm ∧ d.C⁻¹ = (realL d).map Complex.ofReal -
      Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) ∨ d.ν = 0)
    {𝔟 Ab aEnd bS s₀ s : ℝ} {A : ℝ → ℝ} (h𝔟 : 1 < 𝔟) (hA : 0 ≤ A s) :
    JoinOK 𝔟 Ab aEnd bS A s₀ d d 0 s := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have ht0 : 0 ≤ tStar 𝔟 := (Real.rpow_pos_of_pos h𝔟0 _).le
  have ht : tStar 𝔟 < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg h𝔟 (by norm_num [bcExp, kwExp])
  have hξ : 0 ≤ 𝔟 ^ (-bjExp) := (Real.rpow_pos_of_pos h𝔟0 _).le
  obtain ⟨hmass, hLap, hpas⟩ := ap_state_facts hβ hm (hd.imp_left fun h => h.1)
  have hop : ∀ {M : Matrix (Site l) (Site l) ℂ}, M = 0 → OpNormLe M 0 := fun h => by
    subst h
    intro x
    simp
  have hw4 : ∀ (p : ℝ) (c : Site l → ℝ), 0 < p → wNorm p c 0 = 0 := fun p c hp => by
    simp [wNorm, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]
  have hsm : ∀ r : ℝ, ∀ f : Site l → ℝ, f ⬝ᵥ ((r • d.Lap) *ᵥ f) = r * (f ⬝ᵥ (d.Lap *ᵥ f)) :=
    fun r f => by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hL0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (d.Lap *ᵥ f) := fun f => by simpa using hLap f
  have hwt : ∀ (c : Site l → ℝ) (q : ℝ), JumpWeighted' c d d (𝔟 ^ (-bjExp)) (A s) q bS
      (capLen 𝔟 s₀ s) := by
    intro c q
    refine ⟨⟨0, 0, by simpa using hξ, le_rfl, fun w _ F _ σ _ => hop (by simp), fun x => ?_⟩,
      fun x => ?_, 0, 0, by simpa using mul_nonneg hξ (sq_nonneg _), fun x => ?_, fun I _ x => ?_⟩
    · rw [sub_self, mulVec_zero, hw4 _ _ (by norm_num)]
    · rw [sub_self, mulVec_zero, hw4 _ _ (by norm_num)]
      exact mul_nonneg hξ hA
    · simp [hw4 4 c (by norm_num)]
    · simp [hw4 4 c (by norm_num)]
  refine ⟨hd.elim (fun h => ap_jumpOk_root h.1 h.2.1 h.2.2 ht0 ht) fun h => ap_jumpOk_fail h ht0,
    ⟨⟨⟨0, 0, by simpa using hξ, le_rfl, fun x z => by simp, hop (by simp)⟩,
      ⟨0, 0, by simpa using hξ, fun f => ?_, fun f => ?_⟩,
      ⟨0, 0, by simpa using hξ, fun f x => by simp, fun f x => by simp⟩⟩,
      fun f => ?_, fun f => ?_⟩, fun w hw => ⟨fun x => ?_, fun t ht' => ?_, fun x => ?_⟩,
    fun q _ _ => ⟨hwt _ q, hwt _ q⟩⟩
  · simp [cFieldNorm, Real.zero_rpow]
  · simp [fieldNorm, Real.zero_rpow]
  · rw [hsm]
    nlinarith [hL0 f]
  · rw [hsm]
    nlinarith [hL0 f]
  · rw [sub_self, abs_zero]
    exact mul_nonneg hξ (add_nonneg (hpas w hw x) (Real.rpow_nonneg (by linarith) _))
  · refine ap_mixLe_mono hmass ht' fun h0 => ?_
    have h1 : 0 ≤ 𝔟 ^ (-bjExp) * A s ^ 2 * w ^ (-(0.02 : ℝ)) :=
      mul_nonneg (mul_nonneg hξ (sq_nonneg _)) (Real.rpow_nonneg (by linarith) _)
    nlinarith [mul_nonneg hξ h0]
  · rw [sub_self, zero_mulVec, hw4 4 _ (by norm_num)]
    refine mul_nonneg (mul_nonneg hξ (sq_nonneg _)) (Real.rpow_nonneg (Finset.sum_nonneg
      fun a _ => mul_nonneg (Real.rpow_nonneg (hmass a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _)

end ZeroJoin

/-! ### The process and the corrections stopped at a join -/

section Trunc

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The corrections stopped at join `J`: `ℰ_j` for `j < J` and `0` from `J` on. -/
def prop_Trunc {Ω : Type*} (J : ℕ) (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ) :
    ℕ → Ω → Matrix (Site l) (Site l) ℝ := fun j ω => if j < J then ℰ j ω else 0

/-- The last join at or before a node before `k_{J+1}` is at most `J`. -/
private theorem ap_lastJoin_le {k : ℕ → ℕ} (hk : StrictMono k) {J i : ℕ} (hi : i < k (J + 1)) :
    lastJoin k i ≤ J := by
  unfold lastJoin
  by_contra h
  have h1 : 0 < Nat.findGreatest (fun j => k j ≤ i) i := by omega
  have h2 := Nat.findGreatest_of_ne_zero (P := fun j => k j ≤ i) rfl h1.ne'
  have h3 := hk.monotone (show J + 1 ≤ Nat.findGreatest (fun j => k j ≤ i) i by omega)
  omega

/-- The last join of a node of stage `j` is `j`. -/
private theorem ap_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  refine le_antisymm (ap_lastJoin_le hk hi') ?_
  exact Nat.le_findGreatest ((hk.le_apply).trans hi) hi

variable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base before join `j` reads the corrections at the joins `< j`. -/
private theorem ap_base_congr {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω j = stageBaseE m.im ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => h j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after join `j` reads the corrections at the joins `≤ j`. -/
private theorem ap_post_congr {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (k : ℕ → ℕ) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω)
    (ν : Option (Site l → ℂ)) :
    stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν := by
  have hP : stagePreOfE E 𝔪 m g ℰ k ω j ν = stagePreOfE E 𝔪 m g ℰ' k ω j ν := by
    simp only [stagePreOfE, ap_base_congr m fun j' hj' => h j' hj'.le]
  unfold stagePostE
  rw [hP, h j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at the joins `< j`. -/
private theorem ap_preRoot_congr {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (k : ℕ → ℕ) {ω : GridSpace (Site l) n Ωs} : ∀ j, (∀ j' < j, ℰ j' ω = ℰ' j' ω) →
      stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 𝔟 ρ m g ℰ' k ω j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [stagePreRootE]
    rw [ap_base_congr m h, ap_preRoot_congr k j fun j' hj' => h j' (by omega),
      ap_post_congr E 𝔪 𝔟 m g k fun j' hj' => h j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state before join `j` reads the corrections at the joins `< j` (§14.1). -/
theorem prop_asm_preE_congr {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (k : ℕ → ℕ) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePreE E 𝔪 𝔟 ρ m g ℰ' k ω j := by
  simp only [stagePreE, stagePreOfE, ap_base_congr m h, ap_preRoot_congr E 𝔪 𝔟 ρ m g k j h]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state at a node before `k_{J+1}` reads the corrections at the joins `≤ J` (§14.1). -/
theorem prop_asm_dataE_congr {ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {k : ℕ → ℕ} (hk : StrictMono k) {ω : GridSpace (Site l) n Ωs} {J i : ℕ}
    (hi : i < k (J + 1)) (h : ∀ j' ≤ J, ℰ j' ω = ℰ' j' ω) :
    stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
  by_cases h0 : i < k 0
  · simp only [stageDataE, h0, ↓reduceIte]
  · have hle := ap_lastJoin_le hk hi
    have hR : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
      simp only [stageRootE, h0, ↓reduceIte]
      rw [ap_base_congr m fun j' hj' => h j' (by omega),
        ap_preRoot_congr E 𝔪 𝔟 ρ m g k _ fun j' hj' => h j' (by omega),
        ap_post_congr E 𝔪 𝔟 m g k fun j' hj' => h j' (by omega)]
    simp only [stageDataE, h0, ↓reduceIte, hR]
    rw [ap_base_congr m fun j' hj' => h j' (by omega)]

/-- The hypotheses on the corrections pass to the corrections stopped at a join: the zero matrix is
symmetric, measurable, of norm `0` and of range `0`. -/
theorem prop_asm_corrHyp_trunc {k : ℕ → ℕ} {N : ℕ} {CJ Cc : ℝ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (h : CorrHyp E 𝔪 𝔟 ρ m g k N CJ Cc ℰ) (J : ℕ) :
    CorrHyp E 𝔪 𝔟 ρ m g k N CJ Cc (prop_Trunc J ℰ) := by
  obtain ⟨⟨hs, hm⟩, hn, hr⟩ := h
  have hpre : ∀ ω j, j ≤ J → stagePreE E 𝔪 𝔟 ρ m g (prop_Trunc J ℰ) k ω j =
      stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j := fun ω j hj =>
    prop_asm_preE_congr E 𝔪 𝔟 ρ m g k fun j' hj' => by simp [prop_Trunc, hj'.trans_le hj]
  refine ⟨⟨fun j ω => ?_, fun j => ?_⟩, fun j ω hj hy hG => ?_, fun j ω hj x z hxz => ?_⟩
  · by_cases hj : j < J
    · simpa [prop_Trunc, hj] using hs j ω
    · simp [prop_Trunc, hj]
  · by_cases hj : j < J
    · rw [show prop_Trunc J ℰ j = ℰ j from funext fun ω => by simp [prop_Trunc, hj]]
      exact hm j
    · rw [show prop_Trunc J ℰ j = fun _ => 0 from funext fun ω => by simp [prop_Trunc, hj]]
      exact measurable_const
  · by_cases hj' : j < J
    · rw [hpre ω j hj'.le] at hy hG ⊢
      simpa [prop_Trunc, hj'] using hn j ω hj hy hG
    · intro x
      simp only [prop_Trunc, hj', ↓reduceIte, Matrix.map_zero _ Complex.ofReal_zero, zero_mulVec,
        Pi.zero_apply, norm_zero]
      norm_num
      positivity
  · by_cases hj' : j < J
    · rw [hpre ω j hj'.le]
      exact hr j ω hj x z (by simpa [prop_Trunc, hj'] using hxz)
    · simp [prop_Trunc, hj'] at hxz

/-- The state before a join is a positive solution, or its field is zero because the root search
failed. -/
theorem prop_asm_pre_state {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    ((stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).isSome ∧
      RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j) ∧
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).C⁻¹ =
        (realL (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j)).map Complex.ofReal -
          Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) ∨
      stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j = none ∧ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).ν = 0 := by
  cases h : stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j with
  | none =>
    refine Or.inr ⟨rfl, ?_⟩
    rw [stagePreE, h]
    funext x
    simp [stagePreOfE, baseData]
  | some ν =>
    have hsome : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).isSome := by rw [h]; rfl
    refine Or.inl ⟨rfl, rowBarrier_preRS hs hk h𝔪 hY h𝔟 j hsome, ?_⟩
    have hE : stageCorrE (oneCell ℰ) = ℰ :=
      funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
    have h1 := (stagePre_root E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY ω j
      (by rw [stagePreRoot_eq_E, hE]; exact hsome)).2
    rwa [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω j] at h1

/-- The state at a node from `k₀` on is a positive solution, or its field is zero because the root
search failed. -/
theorem prop_asm_data_state {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) :
    ((stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i).isSome ∧
      RootState (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i)) ∨
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = none ∧ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν = 0 := by
  cases h : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i with
  | none =>
    refine Or.inr ⟨rfl, ?_⟩
    rw [stageDataE, h, ite_eq_right (not_lt.2 hi)]
    funext x
    simp [baseData]
  | some ν =>
    have hE : stageCorrE (oneCell ℰ) = ℰ :=
      funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
    have h1 := (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω).2 i hi
      (by rw [stageRoot_eq_E, hE, h]; rfl)
    refine Or.inl ⟨rfl, ?_⟩
    rwa [← stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i] at h1

/-- At a join with zero correction the corrected state is the incoming state, whether or not the
root search succeeded. -/
theorem prop_asm_data_zero {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h0 : ℰ j ω = 0) :
    stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j) = stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j := by
  have hk0 : ¬ k j < k 0 := not_lt.2 (hk.monotone (Nat.zero_le j))
  have hB : stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ ω j := by
    simp [stageBaseE, Finset.sum_range_succ, h0]
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hD : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j) = baseData (stageBaseE m.im ℰ ω j) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k j) ω, gridTime g (k j))
      ((stagePostE E 𝔪 𝔟 m g ℰ k ω j (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j)).getD 0) := by
    simp only [stageDataE, stageRootE, hk0, ↓reduceIte,
      ap_lastJoin hk le_rfl (hk (Nat.lt_add_one j)), Nat.sub_self, baseRun, hB]
  rw [hD]
  cases h : stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j with
  | none => simp [stagePreE, stagePreOfE, stagePostE, h]
  | some ν =>
    rcases prop_asm_pre_state E 𝔪 𝔟 ρ m g hs hk h𝔪 hY h𝔟 ω j with ⟨-, hr, hC⟩ | ⟨hn, -⟩
    · have ht0 : 0 ≤ tStar 𝔟 := (Real.rpow_pos_of_pos (by linarith) _).le
      have ht : tStar 𝔟 < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg h𝔟 (by norm_num [bcExp, kwExp])
      have hok := ap_jumpOk_root hr (stagePreE_realL_isSymm E 𝔪 𝔟 ρ m g ℰ k hs ω j) hC ht0 ht
      have hz := jumpState_zero _ _ hr.1 hC ht0 hok
      have e : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePreOfE E 𝔪 m g ℰ k ω j (some ν) := by
        rw [stagePreE, h]
      rw [e] at hok hz ⊢
      rw [stagePostE, h0, Option.bind_some, ite_eq_left hok, hz]
      simp only [stagePreOfE, Option.getD_some]
      congr 1
      funext x
      simp only [baseData]
      field_simp
    · rw [h] at hn
      exact absurd hn (by simp)

/-- The outputs `JoinOK` at a join of the process with zero correction (§15.1): the root before the
join is not assumed to exist. -/
theorem prop_asm_joinOK_data_zero {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) {ω : GridSpace (Site l) n Ωs} {j : ℕ} (h0 : ℰ j ω = 0) {Ab aEnd bS s₀ s : ℝ}
    {A : ℝ → ℝ} (hA : 0 ≤ A s) :
    JoinOK 𝔟 Ab aEnd bS A s₀ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j)) 0
      s := by
  rw [prop_asm_data_zero E 𝔪 𝔟 ρ m g hs hk h𝔪 hY h𝔟 h0]
  refine prop_asm_joinOK_zero ?_ ?_ ?_ h𝔟 hA
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (one_div_pos.2 h𝔪).le (Real.exp_pos _).le)
  · exact (one_div_pos.2 (mul_pos (one_div_pos.2 h𝔪) hY)).le
  · exact (prop_asm_pre_state E 𝔪 𝔟 ρ m g hs hk h𝔪 hY h𝔟 ω j).imp
      (fun h' => ⟨h'.2.1, stagePreE_realL_isSymm E 𝔪 𝔟 ρ m g ℰ k hs ω j, h'.2.2⟩) fun h' => h'.2

end Trunc

/-! ### The induction over the joins -/

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}
  {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ}
  {Start : Set (GridSpace (Site l) n Ωs)}
  {Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop}
  {Prov LineN LineJ : RespData l → ℝ → RespData l → ℝ → Prop}

/-- A pathwise piece passes to a smaller start event, smaller tests and weaker lines. -/
theorem prop_asm_stepPath_mono {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {Start' : Set (GridSpace (Site l) n Ωs)} {T T' : ℕ → Set (GridSpace (Site l) n Ωs)}
    {LineN' LineJ' : RespData l → ℝ → RespData l → ℝ → Prop} (hS : Start' ⊆ Start)
    (hT : ∀ j, T' j ⊆ T j) (hN : ∀ dF sF d s, LineN dF sF d s → LineN' dF sF d s)
    (hJ : ∀ dF sF d s, LineJ dF sF d s → LineJ' dF sF d s)
    (h : StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start T Jn Prov LineN LineJ) :
    StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start' T' Jn Prov LineN' LineJ' := by
  intro ω j hj hω ht hjn
  obtain ⟨h1, h2⟩ := h ω j hj (hS hω) (fun j' hj' => hT j' (ht j' hj')) hjn
  exact ⟨fun i hi hi' hp hq => hN _ _ _ _ (h1 i hi hi' hp hq),
    fun j' hj' hj'' hp hq => hJ _ _ _ _ (h2 j' hj' hj'' hp hq)⟩

/-- Two pathwise pieces with the same premises give the conjunction of their lines. -/
theorem prop_asm_stepPath_and {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {T : ℕ → Set (GridSpace (Site l) n Ωs)}
    {LineN' LineJ' : RespData l → ℝ → RespData l → ℝ → Prop}
    (h : StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start T Jn Prov LineN LineJ)
    (h' : StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start T Jn Prov LineN' LineJ') :
    StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start T Jn Prov
      (fun dF sF d s => LineN dF sF d s ∧ LineN' dF sF d s)
      (fun dF sF d s => LineJ dF sF d s ∧ LineJ' dF sF d s) := by
  intro ω j hj hω ht hjn
  obtain ⟨h1, h2⟩ := h ω j hj hω ht hjn
  obtain ⟨h1', h2'⟩ := h' ω j hj hω ht hjn
  exact ⟨fun i hi hi' hp hq => ⟨h1 i hi hi' hp hq, h1' i hi hi' hp hq⟩,
    fun j' hj' hj'' hp hq => ⟨h2 j' hj' hj'' hp hq, h2' j' hj' hj'' hp hq⟩⟩

/-- The frozen stage start at the node before join `j + 1` is the state at `k_j`. -/
private theorem ap_frozen_succ (hk : StrictMono k) (j : ℕ) : lastJoin k (k (j + 1) - 1) = j := by
  have h := hk (Nat.lt_add_one j)
  exact ap_lastJoin hk (by omega) (by omega)

/-- The frozen stage start at the node before the first join is the state at `k_0`. -/
private theorem ap_frozen_zero (hk : StrictMono k) : lastJoin k (k 0 - 1) = 0 := by
  have h := hk (Nat.lt_add_one 0)
  exact Nat.le_zero.1 (ap_lastJoin_le hk (by omega))

/-- The induction of Proposition 8 [wa:prop] over the joins, for an abstract bundle `Prov`, join
output `Jn` and lines. The pathwise piece holds for all corrections with `Hyp`; `Hyp` passes to
corrections stopped at a join, and a join with zero correction has the output `Jn`. For a history
of the start event with the bundle before the first join and the output of join `0`, and whose joins
`J + 1 ≤ N` have the output as soon as the line at their incoming state holds, the tests of the
stages `< J` give: the output of every join `≤ J`, the line at every incoming state up to join `J`,
and, for `J ≥ 1`, the line at every node of `[k_0, k_J]`. -/
theorem prop_asm_path_run (hk : StrictMono k)
    {Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop}
    {T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)} (hT : TestCausalE T)
    (hHyp : ∀ ℰ J, Hyp ℰ → Hyp (prop_Trunc J ℰ))
    (hzero : ∀ ℰ, Hyp ℰ → ∀ ω j, j ≤ N → ℰ j ω = 0 → Jn (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j)
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j)) 0 (gridTime g (k j)))
    (hpath : ∀ ℰ, Hyp ℰ → StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start (T ℰ) Jn Prov LineN LineJ)
    (hN : ∀ dF sF d s, LineN dF sF d s → Prov dF sF d s)
    (hJ : ∀ dF sF d s, LineJ dF sF d s → Prov dF sF d s)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} (hℰ : Hyp ℰ)
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ Start)
    (hbP : Prov (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0)) (gridTime g (k 0))
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) (gridTime g (k 0)))
    (hbJ : Jn (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0)) (ℰ 0 ω)
      (gridTime g (k 0)))
    (hjoin : ∀ J < N, LineJ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) (gridTime g (k J))
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1)) (gridTime g (k (J + 1))) →
      Jn (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1)) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (J + 1)))
        (ℰ (J + 1) ω) (gridTime g (k (J + 1)))) :
    ∀ J ≤ N, (∀ j < J, ω ∈ T ℰ j) →
      (∀ j ≤ J, Jn (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j)) (ℰ j ω)
        (gridTime g (k j))) ∧
      (∀ j < J, LineJ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j)) (gridTime g (k j))
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (j + 1)) (gridTime g (k (j + 1)))) ∧
      (1 ≤ J → ∀ i, k 0 ≤ i → i ≤ k J →
        LineN (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k i))) (gridTime g (k (lastJoin k i)))
          (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) := by
  intro J
  induction J with
  | zero =>
    intro _ _
    exact ⟨fun j hj => by rw [Nat.le_zero.1 hj]; exact hbJ,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun h => absurd h (by norm_num)⟩
  | succ J ih =>
    intro hJN htest
    obtain ⟨ihJ, ihL, -⟩ := ih (Nat.le_of_succ_le hJN) fun j hj => htest j (by omega)
    -- the bundle at the incoming states up to join `J`
    have hPre : ∀ j ≤ J, Prov (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k (k j - 1))))
        (gridTime g (k (lastJoin k (k j - 1)))) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j)
        (gridTime g (k j)) := by
      intro j hj
      rcases j with - | j
      · rw [ap_frozen_zero hk]
        exact hbP
      · rw [ap_frozen_succ hk]
        exact hJ _ _ _ _ (ihL j (by omega))
    -- the corrections stopped at join `J + 1`
    set ℰ' := prop_Trunc (J + 1) ℰ with hℰ'
    have hag : ∀ j ≤ J, ℰ' j ω = ℰ j ω := fun j hj => by
      simp [hℰ', prop_Trunc, show j < J + 1 by omega]
    have hD : ∀ i < k (J + 1), stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω i = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
      fun i hi => prop_asm_dataE_congr E 𝔪 𝔟 ρ m g hk hi hag
    have hP : ∀ j ≤ J + 1, stagePreE E 𝔪 𝔟 ρ m g ℰ' k ω j = stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j :=
      fun j hj => prop_asm_preE_congr E 𝔪 𝔟 ρ m g k fun j' hj' => hag j' (by omega)
    have hkl : ∀ i < k (J + 1), k (lastJoin k i) < k (J + 1) := fun i hi =>
      hk (Nat.lt_succ_of_le (ap_lastJoin_le hk hi))
    have hkp : ∀ j ≤ J + 1, k j - 1 < k (J + 1) := fun j hj => by
      have h1 := hk.monotone hj
      have h2 : 0 < k (J + 1) := (Nat.zero_le _).trans_lt (hk (Nat.lt_add_one J))
      omega
    have hjn' : ∀ j ≤ J + 1, Jn (stagePreE E 𝔪 𝔟 ρ m g ℰ' k ω j)
        (stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω (k j)) (ℰ' j ω) (gridTime g (k j)) := by
      intro j hj
      rcases Nat.lt_or_ge j (J + 1) with h | h
      · rw [hP j hj, hD _ (hk h), hag j (by omega)]
        exact ihJ j (by omega)
      · have e : ℰ' j ω = 0 := by simp [hℰ', prop_Trunc, not_lt.2 h]
        rw [e]
        exact hzero ℰ' (hHyp ℰ _ hℰ) ω j (hj.trans hJN) e
    obtain ⟨n1, n2⟩ := hpath ℰ' (hHyp ℰ _ hℰ) ω J (by omega) hω
      (fun j' hj' => (hT ℰ ℰ' j' ω fun j'' hj'' => (hag j'' (by omega)).symm).1
        (htest j' (by omega))) hjn'
    have hnode : ∀ i, k 0 ≤ i → i < k (J + 1) →
        Prov (stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω (k (lastJoin k i)))
        (gridTime g (k (lastJoin k i))) (stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω i) (gridTime g i) := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i IH =>
        intro hi hi'
        refine hN _ _ _ _ (n1 i hi hi'.le (fun i' h1 h2 => IH i' h2 h1 (h2.trans hi'))
          fun j' hj' => ?_)
        have hj1 : j' ≤ J := by
          by_contra h
          have := hk.monotone (show J + 1 ≤ j' by omega)
          omega
        beta_reduce
        rw [hP j' (by omega), hD _ (hkl _ (hkp j' (by omega)))]
        exact hPre j' hj1
    have hlast : LineJ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J)) (gridTime g (k J))
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1)) (gridTime g (k (J + 1))) := by
      have h := n2 (J + 1) (by omega) le_rfl hnode fun j'' hj'' => by
        beta_reduce
        rw [hP j'' hj''.le, hD _ (hkl _ (hkp j'' hj''.le))]
        exact hPre j'' (by omega)
      beta_reduce at h
      rwa [hP _ le_rfl, ap_frozen_succ hk, hD _ (hk (Nat.lt_add_one J))] at h
    -- the corrections themselves
    have hjn : ∀ j ≤ J + 1, Jn (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j)
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j)) (ℰ j ω) (gridTime g (k j)) := by
      intro j hj
      rcases Nat.lt_or_ge j (J + 1) with h | h
      · exact ihJ j (by omega)
      · obtain rfl : j = J + 1 := by omega
        exact hjoin J (by omega) hlast
    have hline : ∀ j < J + 1, LineJ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j)) (gridTime g (k j))
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (j + 1)) (gridTime g (k (j + 1))) := by
      intro j hj
      rcases Nat.lt_or_ge j J with h | h
      · exact ihL j h
      · obtain rfl : j = J := by omega
        exact hlast
    refine ⟨hjn, hline, fun _ => ?_⟩
    obtain ⟨n3, -⟩ := hpath ℰ hℰ ω J (by omega) hω (fun j' hj' => htest j' (by omega)) hjn
    intro i
    induction i using Nat.strong_induction_on with
    | _ i IH =>
      intro hi hi'
      refine n3 i hi hi' (fun i' h1 h2 => hN _ _ _ _ (IH i' h2 h1 (h2.le.trans hi')))
        fun j' hj' => ?_
      have hj1 : j' ≤ J + 1 := hk.le_iff_le.1 (hj'.trans hi')
      rcases Nat.lt_or_ge j' (J + 1) with h | h
      · exact hPre j' (by omega)
      · obtain rfl : j' = J + 1 := by omega
        beta_reduce
        rw [ap_frozen_succ hk]
        exact hJ _ _ _ _ hlast

end Run

/-! ### The lines at one place and the bundle -/

section Place

/-- The provisional bundle of Proposition 8 [wa:prop] against the reference state `ref0`. -/
abbrev prop_Prov (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx) (Δ : ℝ)
    (Fam : Set (Site l → ℝ)) (Mo : ℕ) : RespData l → ℝ → RespData l → ℝ → Prop :=
  ProvBundleF t2 t4 t6 t8 c Δ Fam Mo (ref0 l c) ((ref0 l c).β / (ref0 l c).m) c.mf

/-- The facts of the process at one place: the state is a positive solution or its field is zero
(the root search failed), and the place is after `s₀` and after its frozen stage start. -/
def prop_StateLine (c : Ctx) (_dF : RespData l) (sF : ℝ) (d : RespData l) (s : ℝ) : Prop :=
  (RootState d ∨ d.ν = 0) ∧ c.s₀ ≤ s ∧ sF ≤ s

/-- The lines of the scalar, smoothing and row steps of (14.2) [wa:ordinary] at one place; the row
step reads the scalar lines at the same place. -/
def prop_PieceLine (t2 : Tier2) (t8 : Tier8) (c : Ctx) (Δ : ℝ) (_dF : RespData l) (_sF : ℝ)
    (d : RespData l) (s : ℝ) : Prop :=
  ScalarLines d (ref0 l c) ((ref0 l c).β / (ref0 l c).m) s c.mf c.𝔟 Δ ∧ SmoothLine d c.𝔟 t2.CP ∧
    (ScalarLines d (ref0 l c) ((ref0 l c).β / (ref0 l c).m) s c.mf c.𝔟 Δ →
      RowLines d c.𝔟 c.Λ (c.B s) t8.C Δ)

/-- The lines of the step units of §§14.2–14.9 at one place, at the ratios of the bundle; at the
final time also the terminal lines (14.4) [wa:terminal]. -/
structure prop_UnitLine (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx)
    (Fam : Set (Site l → ℝ)) (Mo : ℕ) (dF : RespData l) (sF : ℝ) (d : RespData l) (s : ℝ) :
    Prop where
  /-- The passive diagonals of §14.2. -/
  pass : PassiveDiagLine d t2.Cpass
  /-- The two mixed bounds of (14.2) [wa:ordinary]. -/
  mixed : MixedLines d c.𝔟 (c.A s) t2.CP
  /-- The fixed shifts (14.8) [wa:fixed]. -/
  fixed : FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi
  /-- The displacement (14.10) [wa:displacement]. -/
  displ : DisplLine d (capLen c.𝔟 c.s₀ s) t4.K₀ t4.n₀ 1
  /-- The exponential row tests (14.11) [wa:high], (14.12) [wa:decline]. -/
  row : RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR (zetaRamp t6.ζm sF s) t6.bS t6.τ
    c.j30 s 1
  /-- The active conjugation (14.15) [wa:active]. -/
  active : ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C
    t6.L₁
  /-- The passive conjugation (14.17) [wa:pass4]. -/
  passive : PassConjLine d Fam c.𝔪 c.𝔟 t6.ap (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C
    t6.L₂
  /-- The fourth moments of §14.8. -/
  fourth : c.j30 ≤ s → FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 c.𝔪 c.j30 s) 1
  /-- The pair tests (14.18) [wa:pair]. -/
  pair : c.j31 ≤ s →
    PairLine d (pairWeightE t6.δE (zetaRamp t6.ζm sF s) t6.bS t6.kE)
      (pairCap t6.BE c.K sF c.j31 s) ∧
    ∀ v : ℕ, v ≤ Mo →
      PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) c.K sF c.j31 s)
  /-- The terminal lines at the final time. -/
  term : 60 * c.Λ ≤ s → SpatialEnd d t6.aS t6.bS 1 t8.C ∧
    ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v')

/-- The relations of the constants and of the realization that turn the lines at one place into the
bundle: the rate `a_*` and the constant `C` of the bridge (§14.7), `C_{m'} = B_* + 1 + 2δ_l^{−4l}`
(§14.8), `Δ < 1`, the allowances, and `j₀ + .01Λ ≤ 31Λ`. -/
structure prop_Scale (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx) (Δ θ : ℝ) :
    Prop where
  /-- The constants of step 2. -/
  ok2 : t2.OK
  /-- The constants of step 4. -/
  ok4 : t4.OK
  /-- The constants of step 6. -/
  ok6 : t6.OK
  /-- The common rate is at most the rate of the bridge. -/
  rate : t6.aS ≤ bridgeRate t6.τ t6.bS t6.δR t6.ap t6.ζm
  /-- The constant `C` is at least the constant of the bridge. -/
  const : bridgeConst t2.Bs t6.τ t6.L₂ ≤ t8.C
  /-- The constants `C_{m'}` of §14.8. -/
  cm : ∀ m' : ℕ, t4.Cm m' = t2.Bs + 1 +
    2 * t4.δl (max 100 ((m' + 1) / 2)) ^ (-(4 * max 100 ((m' + 1) / 2) : ℤ))
  /-- The scale `𝔪` is at least one. -/
  m1 : 1 ≤ c.𝔪
  /-- The free root is in the upper half plane. -/
  im : 0 < c.mf.im
  /-- The error of (14.2) [wa:ordinary] is below one. -/
  delta : Δ < 1
  /-- The allowances. -/
  caps : CapHyp c.A c.B c.K c.𝔟 c.s₀ c.Λ θ (t2.Bs + 1) 2
  /-- The first stage start after `30Λ`. -/
  start : c.j30 + 0.01 * c.Λ ≤ 31 * c.Λ

/-- The scalar line excludes a zero field: `‖ν − m/Y‖ ≤ Δ < 1 = Im(m/Y)`. -/
theorem prop_asm_field_ne_zero {d d₀ : RespData l} {c₀ s 𝔟 Δ : ℝ} {m : ℂ} (hY : 0 < m.im)
    (hΔ : Δ < 1)
    (h : ScalarLines d d₀ c₀ s m 𝔟 Δ) : d.ν ≠ 0 := by
  intro h0
  have h1 := h.1 0
  rw [h0, Pi.zero_apply, zero_sub, norm_neg] at h1
  have h2 := Complex.abs_im_le_norm (m / (m.im : ℂ))
  rw [Complex.div_ofReal_im, div_self hY.ne', abs_one] at h2
  linarith

/-- The order of the lines at one place (§§14.1–14.8 of Proposition 8 [wa:prop]): the scalar line
gives the root, then the row lines, then the lines of the units give the first two lines of (14.3)
[wa:spatial] at the common rate, and the fourth moments give `J_{m'} ≤ C_{m'}` from `31Λ` on.
Together they are the bundle. -/
theorem prop_asm_bundle {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} {c : Ctx} {Δ θ : ℝ}
    (hS : prop_Scale t2 t4 t6 t8 c Δ θ) {Fam : Set (Site l → ℝ)} {Mo : ℕ} {dF : RespData l} {sF : ℝ}
    {d : RespData l} {s : ℝ} (h1 : prop_StateLine c dF sF d s)
    (h2 : prop_PieceLine t2 t8 c Δ dF sF d s)
    (h3 : prop_UnitLine t2 t4 t6 t8 c Fam Mo dF sF d s) :
    RootState d ∧ prop_Prov t2 t4 t6 t8 c Δ Fam Mo dF sF d s := by
  obtain ⟨hst, hs0, hsF⟩ := h1
  obtain ⟨hsc, hsm, hrw⟩ := h2
  have hrow := hrw hsc
  have hd : RootState d := hst.resolve_right (prop_asm_field_ne_zero hS.im hS.delta hsc)
  obtain ⟨-, -, hBs, -, hCP⟩ := hS.ok2
  obtain ⟨haS, -, hb, hb1, -, hτ, hδ, hζ0, hζ1, -, hap, -, hL2, -⟩ := hS.ok6
  have hR : 0 < capLen c.𝔟 c.s₀ s := lt_max_of_lt_left one_pos
  have hζ : t6.ζm ≤ zetaRamp t6.ζm sF s :=
    le_min hζ1 (le_mul_of_one_le_right hζ0.le (Real.one_le_exp (by linarith)))
  have hζ' : zetaRamp t6.ζm sF s ≤ 1 := min_le_left _ _
  obtain ⟨hsp, hlate⟩ := asm_spatial_bridge hd hτ hb hb1 hδ hap hζ0 hBs haS hS.rate hS.const hL2.le
    hR hζ hζ' h3.row h3.passive
  have hΛ : 0 ≤ c.Λ := Real.log_nonneg hS.m1
  have hmass : ∀ x, 0 ≤ d.mass x := fun x => ((field_markov d hd).2.2.2.2.1 x).le
  refine ⟨hd, (ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).2 ⟨(ordScalar_split _ _ _ _ _ _ _ _ _ _ _).2
    ⟨hsc, hsm, hrow⟩, h3.mixed.1, fun w hw x => (h3.pass w hw x).trans hCP, h3.mixed.2⟩, hsp,
    fun h31 => ?_, h3.pass, h3.fixed, h3.displ, h3.row, h3.active, h3.passive, h3.fourth, h3.pair⟩
  have hj : c.j30 ≤ s := by linarith [hS.start]
  have hB4 : rowB4 c.𝔪 c.j30 s ≤ 2 := by
    refine fourth_rowB4_le_two (by linarith [hS.m1]) ?_
    change 0.01 * c.Λ ≤ _
    linarith [hS.start]
  have hJ0 : d.J 0 ≤ t2.Bs + 1 := hrow.2.1.trans (hS.caps.2.2 s (by linarith)).1
  refine ⟨hlate hj hB4 hJ0, fun m' hm' => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = max 100 ((m' + 1) / 2) := ⟨_, rfl⟩
  have h100 : 100 ≤ q := hq ▸ le_max_left _ _
  have hmax : q ≤ fourthMax t4 Mo := by
    unfold fourthMax
    omega
  have h := fourth_J_le d (l' := q) (m' := m') (δ := t4.δl q) (B := 2) (J := t2.Bs + 1) hmass
    (by omega) (hS.ok4.2.2.1 q).1
    (fun a => (h3.fourth hj q h100 hmax a).trans (by rw [one_mul]; exact hB4)) hJ0
  refine h.trans (le_of_eq ?_)
  rw [hS.cm m', ← hq]
  ring

end Place

/-! ### The path of one realization -/

section Realization

/-- The grid times increase. -/
private theorem ap_time_mono {n : ℕ} (g : GridNodes n) : Monotone (gridTime g) := fun _ _ h =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- The extra lines at an incoming state: the first line of (14.3) [wa:spatial] at the rate `a_end`
of §14.7, and the hypotheses of Proposition 9 [co:jump]. -/
def prop_InLine (t6 : Tier6) (t8 : Tier8) (c : Ctx) (Cgp : ℝ) (Fam : Set (Site l → ℝ))
    (d : RespData l) (s : ℝ) : Prop :=
  SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C ∧
    JumpHyp d (ref0 l c) ((ref0 l c).β / (ref0 l c).m) s c.𝔪 c.𝔟 (c.A s) (c.B s) t8.C t6.aEnd t6.bS
      (capLen c.𝔟 c.s₀ s) ∧ LocalPoinc d Cgp

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The history `ω` up to join `J` in Proposition 8 [wa:prop]: at every join up to `J` the outputs
`JoinOK` and, at its incoming state, the root and the bundle; at the incoming states of the joins
`1, …, J` the lines `prop_InLine`; for `J ≥ 1`, at every node of `[k_0, k_J]` the root and the
bundle, and at the final time the terminal lines (14.4) [wa:terminal]. -/
structure prop_History (Ab : ℝ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx)
    (Δ Cgp : ℝ) (Fam : Set (Site l → ℝ)) (Mo : ℕ) (ρ : ℝ) (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (ω : GridSpace (Site l) n Ωs)
    (J : ℕ) : Prop where
  /-- The outputs of the joins. -/
  join : ∀ j ≤ J, JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀ (stagePreE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j)
    (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω (k j)) (ℰ j ω) (gridTime g (k j))
  /-- The root and the bundle at the incoming states. -/
  pre : ∀ j ≤ J, (stagePreRootE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j).isSome ∧
    prop_Prov t2 t4 t6 t8 c Δ Fam Mo (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω (k (j - 1)))
      (gridTime g (k (j - 1))) (stagePreE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j) (gridTime g (k j))
  /-- The lines at the rate `a_end` and the hypotheses of the join. -/
  incoming : ∀ j, 1 ≤ j → j ≤ J →
    prop_InLine t6 t8 c Cgp Fam (stagePreE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j) (gridTime g (k j))
  /-- The root and the bundle at the nodes. -/
  node : 1 ≤ J → ∀ i, k 0 ≤ i → i ≤ k J → (stageRootE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω i).isSome ∧
    prop_Prov t2 t4 t6 t8 c Δ Fam Mo (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω (k (lastJoin k i)))
      (gridTime g (k (lastJoin k i))) (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω i) (gridTime g i)
  /-- The terminal lines at the final time. -/
  term : 1 ≤ J → 60 * c.Λ ≤ gridTime g (k J) →
    SpatialEnd (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω (k J)) t6.aS t6.bS 1 t8.C ∧
      ∀ v' : ℕ, v' ≤ Mo →
        TerminalEnd (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω (k J)) v' (t4.Cv v')

/-- The process facts at every place as a pathwise piece, for symmetric corrections and arbitrary
premises. -/
theorem prop_asm_stepPath_state {ρ : ℝ} {c : Ctx} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < c.𝔪) (hY : 0 < c.mf.im)
    (h𝔟 : 1 < c.𝔟) (ht : gridTime g (k 0) = c.s₀) {Start : Set (GridSpace (Site l) n Ωs)}
    {T : ℕ → Set (GridSpace (Site l) n Ωs)}
    {Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop}
    {Prov : RespData l → ℝ → RespData l → ℝ → Prop} :
    StepPathE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k N Start T Jn Prov (prop_StateLine c) (prop_StateLine c) := by
  have hmono := ap_time_mono g
  intro ω j _ _ _ _
  refine ⟨fun i hi _ _ _ => ⟨?_, ?_, ?_⟩, fun j' hj' _ _ _ => ⟨?_, ?_, ?_⟩⟩
  · exact (prop_asm_data_state c.E c.𝔪 c.𝔟 ρ c.mf g hs hk h𝔪 hY h𝔟 ω hi).imp
      (fun h => h.2) fun h => h.2
  · rw [← ht]
    exact hmono hi
  · refine hmono ?_
    exact Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi
  · exact (prop_asm_pre_state c.E c.𝔪 c.𝔟 ρ c.mf g hs hk h𝔪 hY h𝔟 ω j').imp (fun h => h.2.1)
      fun h => h.2
  · rw [← ht]
    exact hmono (hk.monotone (Nat.zero_le _))
  · obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
    beta_reduce
    rw [ap_frozen_succ hk]
    exact hmono (hk (Nat.lt_add_one j)).le

/-- The path of Proposition 8 [wa:prop] for one realization, over abstract allowances: from the
pathwise pieces of the step units and of the scalar, smoothing and row steps for all corrections
with `CorrHyp`, the bundle before the first join, the output of join `0`, and Proposition 9
[co:jump] at the later joins, every history of the start event that passes the tests of the stages
`< J` has `prop_History` up to join `J`. -/
theorem prop_asm_path_realization {Ab : ℝ} {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8}
    {c : Ctx} {Δ θ Cgp : ℝ} (hS : prop_Scale t2 t4 t6 t8 c Δ θ) (h𝔟 : 1 < c.𝔟)
    {Fam : Set (Site l → ℝ)} {Mo : ℕ}
    {ρ : ℝ} {g : GridNodes n} {k : ℕ → ℕ} (hk : StrictMono k) (ht : gridTime g (k 0) = c.s₀) {N : ℕ}
    {CJ Cc : ℝ} {Start : Set (GridSpace (Site l) n Ωs)}
    {T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)} (hT : TestCausalE T)
    (hunits : ∀ ℰ, CorrHyp c.E c.𝔪 c.𝔟 ρ c.mf g k N CJ Cc ℰ →
      StepPathE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k N Start (T ℰ) (JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀)
        (prop_Prov t2 t4 t6 t8 c Δ Fam Mo) (prop_UnitLine t2 t4 t6 t8 c Fam Mo)
        (fun dF sF d s => prop_UnitLine t2 t4 t6 t8 c Fam Mo dF sF d s ∧
          prop_InLine t6 t8 c Cgp Fam d s))
    (hpieces : ∀ ℰ, CorrHyp c.E c.𝔪 c.𝔟 ρ c.mf g k N CJ Cc ℰ →
      StepPathE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k N Start (T ℰ) (JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀)
        (prop_Prov t2 t4 t6 t8 c Δ Fam Mo) (prop_PieceLine t2 t8 c Δ) (prop_PieceLine t2 t8 c Δ))
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : CorrHyp c.E c.𝔪 c.𝔟 ρ c.mf g k N CJ Cc ℰ) {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ Start)
    (hbP : prop_Prov t2 t4 t6 t8 c Δ Fam Mo (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω (k 0))
      (gridTime g (k 0)) (stagePreE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω 0) (gridTime g (k 0)))
    (hbJ : JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀ (stagePreE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω 0)
      (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω (k 0)) (ℰ 0 ω) (gridTime g (k 0)))
    (hjoin : ∀ j, 1 ≤ j → j ≤ N → (stagePreRootE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j).isSome →
      prop_InLine t6 t8 c Cgp Fam (stagePreE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j) (gridTime g (k j)) →
      JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀ (stagePreE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j)
        (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω (k j)) (ℰ j ω) (gridTime g (k j)))
    {J : ℕ} (hJ : J ≤ N) (htest : ∀ j < J, ω ∈ T ℰ j) :
    prop_History Ab t2 t4 t6 t8 c Δ Cgp Fam Mo ρ g k ℰ ω J := by
  have h𝔪 : 0 < c.𝔪 := by linarith [hS.m1]
  have hmono := ap_time_mono g
  have hs0 : ∀ j, c.s₀ ≤ gridTime g (k j) := fun j => by
    rw [← ht]
    exact hmono (hk.monotone (Nat.zero_le _))
  -- the root from the field line of the bundle
  have hne : ∀ {dF : RespData l} {sF : ℝ} {d : RespData l} {s : ℝ},
      prop_Prov t2 t4 t6 t8 c Δ Fam Mo dF sF d s → d.ν ≠ 0 := fun h =>
    prop_asm_field_ne_zero hS.im hS.delta ((ordScalar_split _ _ _ _ _ _ _ _ _ _ _).1
      ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 h.1).1).1
  have hpr : ∀ j, (stagePreE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j).ν ≠ 0 →
      (stagePreRootE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j).isSome := fun j h =>
    ((prop_asm_pre_state c.E c.𝔪 c.𝔟 ρ c.mf g hℰ.1.1 hk h𝔪 hS.im h𝔟 ω j).resolve_right
      fun h' => h h'.2).1
  have hnr : ∀ i, k 0 ≤ i → (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω i).ν ≠ 0 →
      (stageRootE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω i).isSome := fun i hi h =>
    ((prop_asm_data_state c.E c.𝔪 c.𝔟 ρ c.mf g hℰ.1.1 hk h𝔪 hS.im h𝔟 ω hi).resolve_right
      fun h' => h h'.2).1
  obtain ⟨r1, r2, r3⟩ := prop_asm_path_run (E := c.E) (𝔪 := c.𝔪) (𝔟 := c.𝔟) (ρ := ρ) (m := c.mf)
    (g := g)
    (N := N) (Start := Start) (Jn := JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀)
    (Prov := prop_Prov t2 t4 t6 t8 c Δ Fam Mo)
    (LineN := fun dF sF d s => prop_StateLine c dF sF d s ∧ prop_PieceLine t2 t8 c Δ dF sF d s ∧
      prop_UnitLine t2 t4 t6 t8 c Fam Mo dF sF d s)
    (LineJ := fun dF sF d s => prop_StateLine c dF sF d s ∧ prop_PieceLine t2 t8 c Δ dF sF d s ∧
      prop_UnitLine t2 t4 t6 t8 c Fam Mo dF sF d s ∧ prop_InLine t6 t8 c Cgp Fam d s)
    hk (Hyp := CorrHyp c.E c.𝔪 c.𝔟 ρ c.mf g k N CJ Cc) hT
    (fun ℰ J h => prop_asm_corrHyp_trunc c.E c.𝔪 c.𝔟 ρ c.mf g h J)
    (fun ℰ h ω j _ h0 => prop_asm_joinOK_data_zero c.E c.𝔪 c.𝔟 ρ c.mf g h.1.1 hk h𝔪 hS.im h𝔟 h0
      ((Real.rpow_nonneg (by linarith) _).trans (hS.caps.2.1 _ (hs0 j)).1))
    (fun ℰ h => prop_asm_stepPath_and (prop_asm_stepPath_state h.1.1 hk h𝔪 hS.im h𝔟 ht)
      (prop_asm_stepPath_and (hpieces ℰ h) (hunits ℰ h)))
    (fun _ _ _ _ h => (prop_asm_bundle hS h.1 h.2.1 h.2.2).2)
    (fun _ _ _ _ h => (prop_asm_bundle hS h.1 h.2.1 h.2.2.1).2) hℰ hω hbP hbJ
    (fun J hJ h => hjoin (J + 1) (by omega) (by omega)
      (hpr _ (hne (prop_asm_bundle hS h.1 h.2.1 h.2.2.1).2)) h.2.2.2) J hJ htest
  have hpre : ∀ j ≤ J, prop_Prov t2 t4 t6 t8 c Δ Fam Mo
      (stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω (k (j - 1))) (gridTime g (k (j - 1)))
      (stagePreE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j) (gridTime g (k j)) := by
    intro j hj
    rcases j with - | j
    · exact hbP
    · have h := r2 j (by omega)
      exact (prop_asm_bundle hS h.1 h.2.1 h.2.2.1).2
  refine ⟨r1, fun j hj => ⟨hpr j (hne (hpre j hj)), hpre j hj⟩, fun j hj hj' => ?_,
    fun h1 i hi hi' => ?_, fun h1 h60 => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (r2 j (by omega)).2.2.2
  · have h := r3 h1 i hi hi'
    have h' := (prop_asm_bundle hS h.1 h.2.1 h.2.2).2
    exact ⟨hnr i hi (hne h'), h'⟩
  · exact (r3 h1 (k J) (hk.monotone (Nat.zero_le _)) le_rfl).2.2.term h60

end Realization

/-! ### The tail of the path -/

section Tail

/-- The deterministic frame of one realization for the allowances `A, B`. -/
abbrev prop_Ctx (DS 𝔪 𝔟 : ℝ) (l : ℕ) (E : ℝ) (m : ℂ) {n : ℕ} (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ)
    (AB : (ℝ → ℝ) × (ℝ → ℝ)) : Ctx :=
  ⟨𝔪, 𝔟, m.im, l, DS, firstStart g k N (30 * Real.log 𝔪), firstStart g k N (31 * Real.log 𝔪), AB.1,
    AB.2, E, m⟩

/-- The start event of the path: the start event of the frame, the increment test `startPot`, and
the fixed-shift ratios at most `1/2` against `A(s₀)²` at the state before the first join, which
reads no correction. -/
def prop_Start (U : UnitFrame) (Ab B₀ DS aρ CF : ℝ) (t2 : Tier2) (t6 : Tier6) (t8 : Tier8) (𝔪 𝔟 : ℝ)
    (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (k : ℕ → ℕ) (Fam : Set (Site l → ℝ)) (c : Ctx) :
    Set (GridSpace (Site l) n Ωs) :=
  U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g (k 0) Fam ∩ startPot 𝔪 g (k 0) ∩
    {ω | FixedRatioLine (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (fun _ _ => 0) k ω 0)
      (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (fun _ _ => 0) k ω 0) 𝔟 (c.A c.s₀ ^ 2) (1 / 2)
      c.vlo c.vhi}

/-- The eleven step units of §14 at one choice of the tiers, as they enter Propositions 8
[wa:prop] and 16 [tw:warm]. -/
structure prop_UnitTails (U : UnitFrame) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4)
    (t6 : Tier6) (Cgp : ℝ) : Prop where
  /-- §14.2, the passive diagonals. -/
  u2a : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ _ _ _ _ _ d _ => PassiveDiagLine d t2.Cpass)
    (fun _ _ _ t2 _ _ _ _ _ _ _ _ d _ => PassiveDiagLine d t2.Cpass)
  /-- §14.3, the fixed shifts. -/
  u2b : UnitTailMF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ c _ _ dF sF d s => MixedLines d c.𝔟 (c.A s) t2.CP ∧
      FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi)
    (fun _ _ _ t2 _ _ _ c _ _ dF sF d s => MixedLines d c.𝔟 (c.A s) t2.CP ∧
      FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi)
  /-- §14.4, the displacement. -/
  u3a : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 _ _ c _ _ _ _ d s => DisplLine d (capLen c.𝔟 c.s₀ s) t4.K₀ t4.n₀ 1)
    (fun _ _ _ _ t4 _ _ c _ _ _ _ d s => DisplLine d (capLen c.𝔟 c.s₀ s) t4.K₀ t4.n₀ (1 / 5))
  /-- §14.5, the row tests. -/
  u3b : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR
      (zetaRamp t6.ζm sF s) t6.bS t6.τ c.j30 s 1)
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR
      (zetaRamp t6.ζm sF s) t6.bS t6.τ c.j30 s 1)
  /-- §14.6, the active conjugation. -/
  u3c1 : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm sF s)
      t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₁)
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm sF s)
      t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₁)
  /-- §14.6, the passive conjugation. -/
  u3c2 : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => PassConjLine d Fam c.𝔪 c.𝔟 t6.ap
      (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₂)
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => PassConjLine d Fam c.𝔪 c.𝔟 t6.ap
      (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₂)
  /-- §14.7, the restart. -/
  u3d : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => sF = s → c.s₀ < s →
      RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR (zetaRamp t6.ζm sF s) t6.bS t6.τ
        c.j30 s (1 / 4))
    (fun _ _ _ _ _ t6 t8 c Fam _ _ _ d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C)
  /-- §14.8, the fourth moments. -/
  u4a : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 _ _ c _ Mo _ _ d s =>
      (c.j30 ≤ s → FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 c.𝔪 c.j30 s) 1) ∧
      (c.j31 ≤ s → ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ t4.Cm m'))
    (fun _ _ _ _ t4 _ _ c _ Mo _ _ d s =>
      (c.j30 ≤ s → FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 c.𝔪 c.j30 s) (1 / 4)) ∧
      (c.j31 ≤ s → ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ t4.Cm m'))
  /-- §14.9, the pair tests. -/
  u4b1 : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 t6 _ c _ Mo _ sF d s => c.j31 ≤ s →
      PairLine d (pairWeightE t6.δE (zetaRamp t6.ζm sF s) t6.bS t6.kE)
        (pairCap t6.BE c.K sF c.j31 s) ∧
      ∀ v : ℕ, v ≤ Mo →
        PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) c.K sF c.j31 s))
    (fun _ _ _ _ t4 t6 _ c _ Mo _ sF d s => c.j31 ≤ s →
      PairLine d (pairWeightE t6.δE (zetaRamp t6.ζm sF s) t6.bS t6.kE)
        (pairCap t6.BE c.K sF c.j31 s) ∧
      ∀ v : ℕ, v ≤ Mo →
        PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) c.K sF c.j31 s))
  /-- §14.9, the terminal lines. -/
  u4b2 : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 t6 t8 c _ Mo _ _ d s => 60 * c.Λ ≤ s →
      SpatialEnd d t6.aS t6.bS 1 t8.C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v'))
    (fun _ _ _ _ t4 t6 t8 c _ Mo _ _ d s => 60 * c.Λ ≤ s →
      SpatialEnd d t6.aS t6.bS 1 t8.C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v'))
  /-- The inputs of Proposition 9 [co:jump]. -/
  u4c : UnitTailPot U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
    (fun _ l _ _ _ t6 t8 c Fam _ _ _ d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C →
      let d₀ := clData (l := l) c.E (1 / c.𝔪) c.Y (0, 0) (fun _ => c.mf)
      JumpHyp d d₀ (d₀.β / d₀.m) s c.𝔪 c.𝔟 (c.A s) (c.B s) t8.C t6.aEnd t6.bS
        (capLen c.𝔟 c.s₀ s) ∧ LocalPoinc d Cgp)

/-- One pathwise piece with its tests, on the start event `prop_Start`, for the allowances `caps`:
the tests have the property `Q` and the piece holds for all corrections with `CorrHyp`. -/
def prop_PathBody (U : UnitFrame) (caps : CapsFn) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2)
    (t4 : Tier4) (t6 : Tier6)
    (r : ℝ → ℝ) (LineN LineJ : ℝ → LineFn) : BodyFn :=
  fun _ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam =>
    let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let c := prop_Ctx DS 𝔪 𝔟 l E m g N k (caps t2.Bs 𝔪 𝔟 m.im)
    ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
        Set (GridSpace (Site l) n Ωs),
    prop_Tests (r 𝔪) P k N (CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc) T ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc ℰ →
    StepPathE E 𝔪 𝔟 ρ m g ℰ k N
      (prop_Start U Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g k ↑Fam c) (T ℰ)
      (JoinOK 𝔟 Ab t6.aEnd t6.bS c.A c.s₀) (prop_Prov t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) ↑Fam Mo)
      (LineN (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)
      (LineJ (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)

/-- The properties of the allowances that the units ask: `CapHyp` and the margin
`A(s₀)⁴ ≤ 16K𝔟^{−d/250}` at the start. -/
def prop_CapsBody (caps : CapsFn) (t2 : Tier2) : BodyFn :=
  fun _ _ _ _ _ 𝔪 𝔟 _ _ _ m _ _ _ _ _ _ _ _ _ =>
    CapHyp (caps t2.Bs 𝔪 𝔟 m.im).1 (caps t2.Bs 𝔪 𝔟 m.im).2 (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟)
      (Real.log 𝔪) ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 ∧
    (caps t2.Bs 𝔪 𝔟 m.im).1 (dExp * Real.log 𝔟) ^ 4 ≤ 16 * (𝔪 / m.im) * 𝔟 ^ (-(dExp / 250))

variable {U : UnitFrame} {caps : CapsFn} {Ab B₀ DS aρ CF Cc : ℝ} {Mo : ℕ} {t2 : Tier2} {t4 : Tier4}
  {t6 : Tier6}

/-- The rate of the tests of one step unit. -/
abbrev prop_UnitRate (DS : ℝ) : ℝ → ℝ := fun 𝔪 => 𝔪 ^ (-DS) / 64

/-- A step unit with the start margins as a pathwise piece for the allowances `caps`. -/
theorem prop_asm_body_of_unitMF {LineN LineJ : ℝ → LineFn} (hU : U.MeshMono)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (prop_CapsBody caps t2))
    (h : UnitTailMF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ) :
    AsmTail U Ab B₀ CF t6.L₀s
      (prop_PathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 (prop_UnitRate DS) LineN LineJ) := by
  refine AsmTail.mono (AsmTail.and hU hcap h) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨⟨h1, h2⟩, T, hT, h3⟩
  refine ⟨T, prop_tests_of_step hT, fun ℰ hℰ => stepPathE_mono ?_ (h3 ℰ hℰ _ _ h1 h2)⟩
  rintro ω ⟨⟨hω, -⟩, hω'⟩
  refine ⟨hω, ?_⟩
  have e := prop_asm_preE_congr E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (ℰ := ℰ) (ℰ' := fun _ _ => 0) k
    (ω := ω) (j := 0) fun j hj => absurd hj (Nat.not_lt_zero j)
  simp only [Set.mem_ofPred_eq] at hω' ⊢
  rw [e]
  exact hω'

/-- A step unit as a pathwise piece for the allowances `caps`. -/
theorem prop_asm_body_of_unitF {LineN LineJ : ℝ → LineFn} (hU : U.MeshMono)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (prop_CapsBody caps t2))
    (h : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ) :
    AsmTail U Ab B₀ CF t6.L₀s
      (prop_PathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 (prop_UnitRate DS) LineN LineJ) :=
  prop_asm_body_of_unitMF hU hcap (unitTailMF_of_F h)

/-- A step unit on `startPot` as a pathwise piece for the allowances `caps`. -/
theorem prop_asm_body_of_unitPot {LineN LineJ : ℝ → LineFn} (hU : U.MeshMono)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (prop_CapsBody caps t2))
    (h : UnitTailPot U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ) :
    AsmTail U Ab B₀ CF t6.L₀s
      (prop_PathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 (prop_UnitRate DS) LineN LineJ) := by
  refine AsmTail.mono (AsmTail.and hU hcap h) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨⟨h1, -⟩, T, hT, h3⟩
  exact ⟨T, prop_tests_of_step hT, fun ℰ hℰ =>
    stepPathE_mono Set.inter_subset_left (h3 ℰ hℰ _ _ h1)⟩

/-- The scale `𝔪` is at least one past the threshold. -/
private theorem ap_tail_one (U : UnitFrame) (Ab B₀ CF L₀s : ℝ) :
    AsmTail U Ab B₀ CF L₀s (fun _ _ _ _ _ 𝔪 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => 1 ≤ 𝔪) :=
  ⟨0, fun _ _ _ _ _ _ => ⟨1, 1, one_pos, one_pos, fun _ _ _ => ⟨0, 1,
    fun _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h⟩⟩⟩

/-- Two pathwise pieces for the allowances `caps` give the conjunction of their lines on the
intersection of the tests, at the sum of the rates. -/
theorem prop_asm_body_and (hU : U.MeshMono) {r r' : ℝ → ℝ} (hr : ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r 𝔪)
    (hr' : ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r' 𝔪) {LineN LineJ LineN' LineJ' : ℝ → LineFn}
    (h : AsmTail U Ab B₀ CF t6.L₀s
      (prop_PathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 r LineN LineJ))
    (h' : AsmTail U Ab B₀ CF t6.L₀s
      (prop_PathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 r' LineN' LineJ')) :
    AsmTail U Ab B₀ CF t6.L₀s
      (prop_PathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 (fun 𝔪 => r 𝔪 + r' 𝔪)
        (fun Δ l _ t2 t4 t6 t8 c Fam Mo dF sF d s =>
          LineN Δ l t2 t4 t6 t8 c Fam Mo dF sF d s ∧ LineN' Δ l t2 t4 t6 t8 c Fam Mo dF sF d s)
        (fun Δ l _ t2 t4 t6 t8 c Fam Mo dF sF d s =>
          LineJ Δ l t2 t4 t6 t8 c Fam Mo dF sF d s ∧
            LineJ' Δ l t2 t4 t6 t8 c Fam Mo dF sF d s)) := by
  refine AsmTail.mono (AsmTail.and hU (ap_tail_one U Ab B₀ CF t6.L₀s) (AsmTail.and hU h h')) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨h1, ⟨T, hT, hp⟩, T', hT', hp'⟩
  refine ⟨_, hT.inter (hr 𝔪 h1) (hr' 𝔪 h1) hT', fun ℰ hℰ => prop_asm_stepPath_and ?_ ?_⟩
  · exact prop_asm_stepPath_mono (le_refl _) (fun _ => Set.inter_subset_left) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (hp ℰ hℰ)
  · exact prop_asm_stepPath_mono (le_refl _) (fun _ => Set.inter_subset_right) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (hp' ℰ hℰ)

/-- The eleven step units together: one pathwise piece with the lines `prop_UnitLine` at the nodes
and the incoming states and `prop_InLine` at the incoming states, with tests of rate
`(11/64)𝔪^{−D_*}`. The premise of L4-c, the spatial line at the rate `a_end`, is the join line of
the restart, §14.7, at the same state. -/
theorem prop_asm_units_body (hU : U.MeshMono)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (prop_CapsBody caps t2))
    (h4 : t4.OK) {Cgp : ℝ} (h : prop_UnitTails U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 Cgp) :
    AsmTail U Ab B₀ CF t6.L₀s
      (prop_PathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 (fun 𝔪 => 11 * (𝔪 ^ (-DS) / 64))
        (fun _ _ _ t2 t4 t6 t8 c Fam Mo dF sF d s => prop_UnitLine t2 t4 t6 t8 c Fam Mo dF sF d s)
        (fun _ _ _ t2 t4 t6 t8 c Fam Mo dF sF d s => prop_UnitLine t2 t4 t6 t8 c Fam Mo dF sF d s ∧
          prop_InLine t6 t8 c Cgp Fam d s)) := by
  have h0 : ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ prop_UnitRate DS 𝔪 := fun 𝔪 h1 =>
    div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have ha : ∀ {r r' : ℝ → ℝ}, (∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r 𝔪) → (∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r' 𝔪) →
      ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r 𝔪 + r' 𝔪 := fun h h' 𝔪 h1 => add_nonneg (h 𝔪 h1) (h' 𝔪 h1)
  have b1 := prop_asm_body_and hU h0 h0 (prop_asm_body_of_unitF hU hcap h.u4b2)
    (prop_asm_body_of_unitPot hU hcap h.u4c)
  have b2 := prop_asm_body_and hU h0 (ha h0 h0) (prop_asm_body_of_unitF hU hcap h.u4b1) b1
  have b3 := prop_asm_body_and hU h0 (ha h0 (ha h0 h0)) (prop_asm_body_of_unitF hU hcap h.u4a) b2
  have b4 := prop_asm_body_and hU h0 (ha h0 (ha h0 (ha h0 h0)))
    (prop_asm_body_of_unitF hU hcap h.u3d) b3
  have b5 := prop_asm_body_and hU h0 (ha h0 (ha h0 (ha h0 (ha h0 h0))))
    (prop_asm_body_of_unitF hU hcap h.u3c2) b4
  have b6 := prop_asm_body_and hU h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 h0)))))
    (prop_asm_body_of_unitF hU hcap h.u3c1) b5
  have b7 := prop_asm_body_and hU h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 h0))))))
    (prop_asm_body_of_unitF hU hcap h.u3b) b6
  have b8 := prop_asm_body_and hU h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 h0)))))))
    (prop_asm_body_of_unitF hU hcap h.u3a) b7
  have b9 := prop_asm_body_and hU h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0
    (ha h0 h0))))))))
    (prop_asm_body_of_unitMF hU hcap h.u2b) b8
  have b10 := prop_asm_body_and hU h0
    (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 h0)))))))))
    (prop_asm_body_of_unitF hU hcap h.u2a) b9
  refine AsmTail.mono (AsmTail.and hU (ap_tail_one U Ab B₀ CF t6.L₀s) b10) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨h1, T, hT, hp⟩
  refine ⟨T, hT.mono (le_of_eq ?_), fun ℰ hℰ => prop_asm_stepPath_mono (le_refl _)
    (fun _ => le_refl _)
    (fun dF sF d s h => ?_) (fun dF sF d s h => ?_) (hp ℰ hℰ)⟩
  · simp only [prop_UnitRate]
    ring
  · obtain ⟨p1, ⟨p2, p3⟩, p4, p5, p6, p7, -, ⟨p8, -⟩, p9, p10, -⟩ := h
    exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
  · obtain ⟨p1, ⟨p2, p3⟩, p4, p5, p6, p7, p11, ⟨p8, -⟩, p9, p10, p12⟩ := h
    refine ⟨⟨p1, p2, p3, fun j hj hj' x => (p4 j hj hj' x).trans ?_, p5, p6, p7,
      fun h30 l' hl hl' x => (p8 h30 l' hl hl' x).trans ?_, p9, p10⟩, p11, p12 p11⟩
    · have h2 : 0 ≤ (j : ℝ) ^ 2 * t4.K₀ := mul_nonneg (sq_nonneg _) h4.2.1.le
      nlinarith
    · have h2 := fourth_one_le_rowB4 (𝔪 := 𝔪) (by linarith)
        (firstStart g k N (30 * Real.log 𝔪)) s
      change _ ≤ 1 * rowB4 𝔪 (firstStart g k N (30 * Real.log 𝔪)) s
      change 1 / 4 * rowB4 𝔪 (firstStart g k N (30 * Real.log 𝔪)) s ≤ _
      linarith

/-- The scale `𝔪` is above any given value past the threshold, which may depend on `L₀`. -/
private theorem ap_tail_large (U : UnitFrame) (Ab B₀ CF L₀s : ℝ) (M : ℝ → ℝ) :
    AsmTail U Ab B₀ CF L₀s (fun L₀ _ _ _ _ 𝔪 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => M L₀ ≤ 𝔪) :=
  ⟨0, fun L₀ _ _ _ _ _ => ⟨1, 1, one_pos, one_pos, fun _ _ _ => ⟨0, M L₀,
    fun _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h⟩⟩⟩

/-- The deterministic relations of the path at large `𝔪` over a frame with the fields R1, R2, R5:
`prop_Scale`, `1 < 𝔟`, and the first join at `s₀`. -/
theorem prop_asm_scale_tail (hAb : 1 ≤ Ab) (hU : U.MeshMono) (hB : U.BaseOK) {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hR : U.RootOK c₀ C₀) (hD : U.DeltaOK)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (prop_CapsBody caps t2))
    (h2 : t2.OK) (h4 : t4.OK) (h6 : t6.OK)
    (hrate : t6.aS ≤ bridgeRate t6.τ t6.bS t6.δR t6.ap t6.ζm)
    (hcm : ∀ m' : ℕ, t4.Cm m' = t2.Bs + 1 +
      2 * t4.δl (max 100 ((m' + 1) / 2)) ^ (-(4 * max 100 ((m' + 1) / 2) : ℤ))) :
    AsmTail U Ab B₀ CF t6.L₀s (fun _ Cs jmax C ϑ 𝔪 𝔟 l _ E m _ _ _ _ _ g N k _ =>
      prop_Scale t2 t4 t6 ⟨Cs, jmax, C, ϑ⟩ (prop_Ctx DS 𝔪 𝔟 l E m g N k (caps t2.Bs 𝔪 𝔟 m.im))
        (U.delta ⟨Cs, jmax, C, ϑ⟩ 𝔟 m.im) ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) ∧
      1 < 𝔟 ∧ StrictMono k ∧ gridTime g (k 0) = dExp * Real.log 𝔟) := by
  obtain ⟨m1, hB⟩ := hB Ab
  obtain ⟨m2, hR⟩ := hR Ab
  have hframe : AsmTail U Ab B₀ CF t6.L₀s
      (fun L₀ Cs jmax C ϑ 𝔪 𝔟 l _ _ m _ _ _ _ _ g N k _ =>
        bridgeConst t2.Bs t6.τ t6.L₂ ≤ C ∧ 𝔟 ≤ 2 * 𝔪 ∧ 0 < 𝔟 ∧ 𝔪 ≤ 𝔟 ^ Ab ∧ c₀ ≤ m.im ∧
        U.delta ⟨Cs, jmax, C, ϑ⟩ 𝔟 m.im ≤ 1 / 2 ∧
        IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k) := by
    refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨max 1 (bridgeConst t2.Bs t6.τ t6.L₂), 1,
      lt_max_of_lt_left one_pos, one_pos, fun C ϑ hok => ?_⟩⟩
    obtain ⟨-, -, hC, hϑ, -⟩ := hok
    obtain ⟨m3, hD⟩ := hD ⟨Cs, jmax, C, ϑ⟩ hϑ (one_pos.trans_le (le_of_max_le_left hC)) (1 / 2)
      (by norm_num) Ab
    refine ⟨0, max m1 (max m2 m3), fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ => ?_⟩
    simp only [max_le_iff] at h𝔪
    obtain ⟨b1, b2, b3, -, -, -, -, -, b9⟩ := hB _ _ _ 𝔪 𝔟 l E m n g N k h𝔪.1 hf
    exact ⟨le_of_max_le_right hC, b2, b1, b3, (hR _ _ _ 𝔪 𝔟 l E m n g N k h𝔪.2.1 hf).1,
      (hD _ _ _ 𝔪 𝔟 l E m n g N k h𝔪.2.2 hf).2, b9⟩
  refine AsmTail.mono (AsmTail.and hU (AsmTail.and hU hframe hcap)
    (ap_tail_large U Ab B₀ CF t6.L₀s fun L₀ => max 2 (Real.exp (3 * L₀)))) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam
    ⟨⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, hcap, -⟩, hM⟩
  obtain ⟨hM2, hMe⟩ := max_le_iff.1 hM
  have h𝔪 : 0 < 𝔪 := by linarith
  have hΛ : 3 * L₀ ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪).2 hMe
  have hl2 : Real.log 2 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) hM2
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h𝔟 : 1 < 𝔟 := by
    by_contra h
    have := Real.rpow_le_one f3.le (not_lt.1 h) (by linarith : 0 ≤ Ab)
    linarith
  have hb : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have := Real.log_le_log f3 f2
    rw [Real.log_mul (by norm_num) h𝔪.ne'] at this
    linarith
  have hstart := terminal_firstStart f7 (x := 30 * Real.log 𝔪)
    (by norm_num [dExp]; linarith) (by linarith)
  exact ⟨⟨h2, h4, h6, hrate, f1, hcm, by change 1 ≤ 𝔪; linarith, hc₀.trans_le f5, by linarith, hcap,
    by change firstStart g k N (30 * Real.log 𝔪) + 0.01 * Real.log 𝔪 ≤ 31 * Real.log 𝔪; linarith⟩,
    h𝔟, f7.1, f7.2.2.1⟩

/-- The body of the path of Proposition 8 [wa:prop]: tests of rate `r(𝔪)` such that, for all
corrections with `CorrHyp`, every history of the start event with the bundle before the first join,
the output of join `0` and Proposition 9 [co:jump] at the later joins, has `prop_History` up to
every join `J ≤ N` whose earlier stages pass the tests. -/
def prop_HistoryBody (U : UnitFrame) (caps : CapsFn) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2)
    (t4 : Tier4) (t6 : Tier6) (Cgp : ℝ) (r : ℝ → ℝ) : BodyFn :=
  fun _ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam =>
    let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let c := prop_Ctx DS 𝔪 𝔟 l E m g N k (caps t2.Bs 𝔪 𝔟 m.im)
    ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
        Set (GridSpace (Site l) n Ωs),
    prop_Tests (r 𝔪) P k N (CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc) T ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc ℰ →
    ∀ ω ∈ prop_Start U Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g k ↑Fam c,
    let D := fun i => stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i
    let Pre := fun j => stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j
    prop_Prov t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) ↑Fam Mo (D (k 0)) c.s₀ (Pre 0) c.s₀ →
    JoinOK 𝔟 Ab t6.aEnd t6.bS c.A c.s₀ (Pre 0) (D (k 0)) (ℰ 0 ω) c.s₀ →
    (∀ j, 1 ≤ j → j ≤ N → (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).isSome →
      prop_InLine t6 t8 c Cgp ↑Fam (Pre j) (gridTime g (k j)) →
      JoinOK 𝔟 Ab t6.aEnd t6.bS c.A c.s₀ (Pre j) (D (k j)) (ℰ j ω) (gridTime g (k j))) →
    ∀ J ≤ N, (∀ j < J, ω ∈ T ℰ j) →
      prop_History Ab t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) Cgp ↑Fam Mo ρ g k ℰ ω J

/-- The path of Proposition 8 [wa:prop] over a frame `U` and allowances `caps` (§14, the induction
over the stages; also the path of Proposition 16 [tw:warm] at the transition frame): the eleven step
units and the scalar, smoothing and row pieces, with the relations of the constants, give
`prop_HistoryBody`, with tests of rate `r(𝔪) + (11/64)𝔪^{−D_*}`. -/
theorem prop_asm_path (hAb : 1 ≤ Ab) (hU : U.MeshMono) (hB : U.BaseOK) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hR : U.RootOK c₀ C₀) (hD : U.DeltaOK)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (prop_CapsBody caps t2))
    (h2 : t2.OK) (h4 : t4.OK) (h6 : t6.OK)
    (hrate : t6.aS ≤ bridgeRate t6.τ t6.bS t6.δR t6.ap t6.ζm)
    (hcm : ∀ m' : ℕ, t4.Cm m' = t2.Bs + 1 +
      2 * t4.δl (max 100 ((m' + 1) / 2)) ^ (-(4 * max 100 ((m' + 1) / 2) : ℤ)))
    {Cgp : ℝ} (hunits : prop_UnitTails U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 Cgp) {r : ℝ → ℝ}
    (hr : ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r 𝔪)
    (hpieces : AsmTail U Ab B₀ CF t6.L₀s
      (prop_PathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 r
        (fun Δ _ _ t2 _ _ t8 c _ _ dF sF d s => prop_PieceLine t2 t8 c Δ dF sF d s)
        (fun Δ _ _ t2 _ _ t8 c _ _ dF sF d s => prop_PieceLine t2 t8 c Δ dF sF d s))) :
    AsmTail U Ab B₀ CF t6.L₀s (prop_HistoryBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 Cgp
      (fun 𝔪 => r 𝔪 + 11 * (𝔪 ^ (-DS) / 64))) := by
  have h0 : ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → 0 ≤ 11 * (𝔪 ^ (-DS) / 64) := fun 𝔪 h1 =>
    mul_nonneg (by norm_num) (div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num))
  refine AsmTail.mono (AsmTail.and hU
    (prop_asm_scale_tail (DS := DS) hAb hU hB hc₀ hR hD hcap h2 h4 h6 hrate hcm)
    (prop_asm_body_and hU hr h0 hpieces (prop_asm_units_body hU hcap h4 hunits))) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨⟨hS, h𝔟, hk, ht⟩, T, hT, hp⟩
  refine ⟨T, hT, fun ℰ hℰ ω hω hbP hbJ hjoin J hJ htest => ?_⟩
  refine prop_asm_path_realization hS h𝔟 hk ht (CJ := 2) (Cc := Cc) hT.1
    (fun ℰ hℰ => prop_asm_stepPath_mono (le_refl _) (fun _ => le_refl _) (fun _ _ _ _ h => h.2)
      (fun _ _ _ _ h => h.2) (hp ℰ hℰ))
    (fun ℰ hℰ => prop_asm_stepPath_mono (le_refl _) (fun _ => le_refl _) (fun _ _ _ _ h => h.1)
      (fun _ _ _ _ h => h.1) (hp ℰ hℰ)) hℰ hω ?_ ?_ hjoin hJ htest
  · rw [ht]
    exact hbP
  · rw [ht]
    exact hbJ

end Tail

/-! ### The constants of the step units -/

/-- The constants of the step units in the order of Proposition 8 [wa:prop], for one frame with the
record `UnitFrame.OK`. After `C_g`: `C_pass ≥ C_a` and a lower bound of `C_P`; after `A_b`: the tier
of step 4 with `C_{m'} = B_* + 1 + 2δ_l^{−4l}`; after `M_o, B₀, D_*, a_ρ, C_F, C_c`: the tier of
step 6 with the common rate `a_*` below the rate of the bridge and the rates of §14.9, `L₁ ≥ 2` and
`L₂ > 32`. At these tiers the eleven units hold together, so that the hypotheses of `prop_asm_path`
on the constants and on the units are compatible. -/
theorem prop_asm_units_choice (h : Asm.Units) {U : UnitFrame} {c₀ C₀ cf Cf cg : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hcf : 0 < cf) (hCf : 0 < Cf) (hcg : 0 < cg) (hU : U.OK c₀ C₀ cf Cf cg) :
    ∃ Cgp : ℝ, 0 < Cgp ∧ ∀ Ca : ℝ, 0 < Ca → ∃ Cpass CPb : ℝ, Ca ≤ Cpass ∧ 0 < CPb ∧
    ∀ t2 : Tier2, t2.OK → t2.Ca = Ca → t2.Cpass = Cpass → CPb ≤ t2.CP →
    ∀ Ab : ℝ, 1 ≤ Ab → ∃ t4 : Tier4, t4.OK ∧
      (∀ m' : ℕ, t4.Cm m' = t2.Bs + 1 +
        2 * t4.δl (max 100 ((m' + 1) / 2)) ^ (-(4 * max 100 ((m' + 1) / 2) : ℤ))) ∧
    ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∃ t6 : Tier6, t6.OK ∧
      t6.aS ≤ bridgeRate t6.τ t6.bS t6.δR t6.ap t6.ζm ∧ t6.aS ≤ t6.δE ^ t6.bS ∧
      t6.aS ≤ t6.aEnd * kwExp / (1600 * Ab) ∧ 2 ≤ t6.L₁ ∧ 32 < t6.L₂ ∧
      prop_UnitTails U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 Cgp := by
  have hk : (0 : ℝ) < kwExp := by norm_num [kwExp]
  obtain ⟨Cgp, hCgp, u4c⟩ := h.u4c U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU
  refine ⟨Cgp, hCgp, fun Ca hCa => ?_⟩
  obtain ⟨Cpass, hCpass, u2a⟩ := h.u2a U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU Ca hCa
  obtain ⟨CPb, hCPb, u2b⟩ := h.u2b U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU
  refine ⟨Cpass, CPb, hCpass, hCPb, fun t2 h2 e1 e2 h2P Ab hAb => ?_⟩
  obtain ⟨n₀, K₀, hn₀, hK₀, u3a⟩ := h.u3a U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU t2 h2 Ab hAb
  obtain ⟨δl, Cm, hδl, hCm, u4a⟩ := h.u4a U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU t2 h2 Ab hAb K₀ hK₀
  obtain ⟨kP, δ₁, B0', hv⟩ := h.u4b1 U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU t2 h2 Ab hAb K₀ Cm δl hK₀
    hδl
  obtain ⟨Cv, -, u4b2⟩ := h.u4b2 U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU t2 h2 Ab hAb K₀ Cm kP δ₁ B0'
    hK₀
  have h4 : Tier4.OK ⟨Cm, Cv, n₀, K₀, δl, kP, δ₁, B0'⟩ :=
    ⟨hn₀, hK₀, hδl, fun v => ⟨(hv v).1, (hv v).2.1, (hv v).2.2.1, (hv v).2.2.2.1⟩⟩
  refine ⟨⟨Cm, Cv, n₀, K₀, δl, kP, δ₁, B0'⟩, h4, hCm, fun Mo B₀ DS aρ CF Cc h5 => ?_⟩
  obtain ⟨τ, b, δ, hτ, hb, hb1, hδ, -, -, u3b⟩ := h.u3b U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU t2 h2
    Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5
  obtain ⟨aac, L₁, haac, hL₁, u3c1⟩ := h.u3c1 U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU t2 h2 Ab hAb _ h4
    Mo B₀ DS aρ CF Cc h5 τ b δ hτ hb hb1 hδ
  obtain ⟨L₂, ap, hL₂, hap, -, u3c2⟩ := h.u3c2 U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU t2 h2 Ab hAb _ h4
    Mo B₀ DS aρ CF Cc h5 τ b δ aac L₁ hτ hb hb1 hδ haac (by linarith)
  obtain ⟨aEnd, ζm, ad, L₀s, haE, hζ, hζ1, hζτ, hζa, had, hadE, hLs, hLs', u3d⟩ :=
    h.u3d U _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hU t2 h2 Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5 τ b δ aac ap hτ
      hb hb1 hδ haac hap
  obtain ⟨kE, δE, BE, hkE, hδE, -, hBE, u4b1⟩ := (hv 0).2.2.2.2 _ h4 rfl rfl rfl rfl rfl rfl
    Mo B₀ DS aρ CF Cc h5 τ b δ aac ap aEnd hb hb1 haE
  obtain ⟨aS, haS⟩ : ∃ aS : ℝ, aS = min (min ad (δE ^ b))
    (min (aEnd * kwExp / (1600 * Ab)) (bridgeRate τ b δ ap ζm)) := ⟨_, rfl⟩
  have haS0 : 0 < aS := by
    have h1 : 0 < δE ^ b := Real.rpow_pos_of_pos hδE _
    have h2 : 0 < ζm ^ b := Real.rpow_pos_of_pos hζ _
    have h3 : 0 < (δ * ζm) ^ b := Real.rpow_pos_of_pos (mul_pos hδ hζ) _
    rw [haS]
    exact lt_min (lt_min had h1) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hs1 : aS ≤ ad := haS.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : aS ≤ δE ^ b := haS.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : aS ≤ aEnd * kwExp / (1600 * Ab) :=
    haS.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : aS ≤ bridgeRate τ b δ ap ζm :=
    haS.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hLs0 : 0 < L₀s := by
    have : 0 < Real.log 16 := Real.log_pos (by norm_num)
    linarith
  have h6 : Tier6.OK ⟨aS, aEnd, b, L₀s, τ, δ, ζm, aac, ap, L₁, L₂, kE, δE, BE⟩ :=
    ⟨haS0, hs1.trans_lt hadE, hb, hb1, hLs0, hτ, hδ, hζ, hζ1, haac, hap, by linarith, by linarith,
      hLs, hLs', hkE, hδE, hBE⟩
  exact ⟨_, h6, hs4, hs2, hs3, hL₁, by linarith,
    { u2a := u2a t2 h2 e1 e2 Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5 _ h6
      u2b := u2b t2 h2 h2P Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5 _ h6
      u3a := u3a _ h4 rfl rfl Mo B₀ DS aρ CF Cc h5 _ h6
      u3b := u3b _ h6 rfl rfl rfl hζτ hζa
      u3c1 := u3c1 _ h6 rfl rfl rfl rfl rfl hζτ hζa
      u3c2 := u3c2 _ h6 rfl rfl rfl rfl rfl rfl rfl hζτ hζa
      u3d := u3d _ h6 rfl rfl rfl rfl rfl rfl rfl hs1 rfl
      u4a := u4a _ h4 rfl rfl rfl Mo B₀ DS aρ CF Cc h5 _ h6
      u4b1 := u4b1 _ h6 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      u4b2 := u4b2 _ h4 rfl rfl rfl rfl rfl rfl Mo B₀ DS aρ CF Cc h5 _ h6 hs2 hs3
      u4c := u4c t2 h2 Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5 _ h6 }⟩

/-! ### Proposition 9 at a join of the process -/

section Join

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- At a join with an existing root and a unique fixed point in the `t_*`-ball the corrected state
is the continued state of Proposition 9 [co:jump]. -/
theorem prop_asm_data_join (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (hpre : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).isSome)
    (hok : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟)) :
    stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j) =
      jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have h := stageData_join E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY ω j
    (by rw [stagePreRoot_eq_E, hE]; exact hpre) (by rw [stagePre_eq_E, hE]; exact hok)
  rwa [stageData_eq_E, stagePre_eq_E, hE] at h

/-- Proposition 9 [co:jump] at a join of the process of a per-join family of allowed corrections:
the premise on the later joins (and the output of join `0`) in `prop_HistoryBody`. At an incoming
state with a root, the hypotheses `JumpHyp`, the local Poincaré inequality, cells of the join
geometry and allowed corrections give the outputs `JoinOK`. -/
theorem prop_asm_joinOK_jump (C aEnd bS CL Ab Cc Cg : ℝ) (hC : 0 < C) (haE : 0 < aEnd)
    (hbS : 0 < bS)
    (hb1 : bS < 1) (hAb : 1 ≤ Ab) (hCc : 0 < Cc) (hCg : 0 < Cg) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (E ρ : ℝ) (m : ℂ)
      (g : GridNodes n) (k : ℕ → ℕ) (κ : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ),
    0 < m.im → StrictMono k → ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ) (d₀ : RespData l)
      (c₀ s₀ s B : ℝ) (A : ℝ → ℝ),
    let d := stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j
    (stagePreRootE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j).isSome → s₀ ≤ s → 0 < A s →
    JumpHyp d d₀ c₀ s 𝔪 𝔟 (A s) B C aEnd bS (capLen 𝔟 s₀ s) → LocalPoinc d Cg →
    CellGeom d (c.cell j) Cc → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω d →
    JoinOK 𝔟 Ab aEnd bS A s₀ d (stageDataE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω (k j))
      (stageCorrE' c j ω) s := by
  obtain ⟨𝔪₀, h⟩ := jump_rest' C aEnd bS CL Ab Cc Cg hC haE hbS hb1 hAb hCc hCg
  refine ⟨max 2 𝔪₀, fun 𝔪 𝔟 h𝔪 h𝔟 h𝔟' hmb l _ hl hlC n Ωs _ E ρ m g k κ c hY hk ω j d₀ c₀ s₀ s B A
    hroot hs hA hJ hP hcell hall => ?_⟩
  have h𝔪2 : 2 ≤ 𝔪 := le_of_max_le_left h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h1
    have := Real.rpow_le_one h𝔟.le (not_lt.1 h1) (by linarith : 0 ≤ Ab)
    linarith
  have hsym : ∀ j ω, (stageCorrE' c j ω).IsSymm := stageCorrE'_isSymm c
  obtain ⟨-, hd, hC'⟩ := (prop_asm_pre_state E 𝔪 𝔟 ρ m g hsym hk h𝔪0 hY h𝔟1 ω j).resolve_right
    fun h1 => by
    rw [h1.1] at hroot
    exact absurd hroot (by simp)
  set d := stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j with hdef
  have hdiag : ∀ x, d.ν x = d.G x x := by
    obtain ⟨-, -, H, E', -, hν, hG⟩ := hd
    intro x
    rw [hG]
    exact hν.2.1 x
  have hR : capLen 𝔟 s₀ s ≤ 𝔟 ^ dExp := by
    have h1 : 1 ≤ 𝔟 ^ dExp := Real.one_le_rpow h𝔟1.le (by norm_num [dExp])
    refine max_le h1 (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by linarith)))
  obtain ⟨r1, -, -, -, -, -, r2, r3, r4⟩ := h 𝔪 𝔟 (le_of_max_le_right h𝔪) h𝔟 h𝔟' hmb l hl hlC
    (capLen 𝔟 s₀ s) (le_max_left _ _) hR d d₀ c₀ s (A s) B hJ hA hd.1 hC'
    (stagePreE_realL_isSymm E 𝔪 𝔟 ρ m g _ k hsym ω j) hdiag hP κ (c.cell j) (c.V j ω) (c.Φ j ω)
    hcell hall
  have e := Anderson2D.PathWarm.stageCorrE'_eq_cellEtot c j ω fun i => (hall i).1.1
  rw [← e] at r1 r2 r3 r4
  rw [prop_asm_data_join E 𝔪 𝔟 ρ m g hsym hk h𝔪0 hY hroot r1]
  exact ⟨r1, r2, r3, r4⟩

end Join

end Anderson2D.Stage
