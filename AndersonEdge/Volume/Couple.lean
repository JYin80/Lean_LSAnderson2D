module

public import AndersonEdge.Across.Form
public import AndersonEdge.Count.Branch
public import AndersonEdge.Gap.Main

/-!
# The coupling of the tori and the good event

One sample on the plane carries the fields of all tori, §69.4 [ss:limit:4]: the torus of side `l`
reads its centered window, and two tori agree on the common square. The good event collects the form
bounds and the gaps of §69.2 [ss:limit:2] for one torus.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The matrix of the scaled operator at the edge is self-adjoint. -/
theorem scaledK_herm (sg h : ℝ) (U : Site l → ℝ) : (scaledK sg h 0 U).IsHermitian :=
  torusK_isHermitian _ _ _ _ _

/-- The good event of §69.4 [ss:limit:4] for one torus, as a condition on the field that enters the
matrix: the form is at least `-P²` on every ball of radius `⌈1/h⌉`, and all gaps with lower end at
most `R` are larger than `P^{-a}`. -/
structure TorusGood (sg h R P a : ℝ) (U : Site l → ℝ) : Prop where
  /-- The form bound on the balls of radius `⌈1/h⌉`. -/
  form : ∀ x, FormGE (scaledK sg h 0 U) (P ^ 2) (tball x ⌈1 / h⌉₊)
  /-- The gaps below `R`. -/
  gap : ¬LowGap (scaledK_herm sg h U) R (P ^ (-a))

/-! ### The matrices on the sites -/

/-- The hopping of (2.2) [eq:model] on the torus adds the values at the four neighbours. -/
private theorem couple_hopping (w : Site l → ℂ) (z : Site l) :
    (hopping l *ᵥ w) z =
      w (z + (1, 0)) + w (z - (1, 0)) + w (z + (0, 1)) + w (z - (0, 1)) := by
  simp only [Matrix.mulVec, dotProduct, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The operator `H` of (2.2) [eq:model] on the torus, applied at a site. -/
private theorem couple_hamiltonian (M : ℝ) (ω : Site l → ℝ) (w : Site l → ℂ) (z : Site l) :
    (hamiltonian M ω *ᵥ w) z =
      w (z + (1, 0)) + w (z - (1, 0)) + w (z + (0, 1)) + w (z - (0, 1)) +
        ((ω z / Real.sqrt M : ℝ) : ℂ) * w z := by
  rw [hamiltonian, Matrix.add_mulVec, Pi.add_apply, couple_hopping, Matrix.mulVec_diagonal]

/-- The matrix `K = h⁻²(B_h - sg A) - U / h` of §69.2 [ss:limit:2], applied at a site. -/
private theorem couple_scaled (sg h : ℝ) (U : Site l → ℝ) (w : Site l → ℂ) (z : Site l) :
    (scaledK sg h 0 U *ᵥ w) z = (invDisorder h : ℂ) * ((shiftedEdge h : ℂ) * w z -
      (sg : ℂ) * (w (z + (1, 0)) + w (z - (1, 0)) + w (z + (0, 1)) + w (z - (0, 1))) -
      ((h * U z : ℝ) : ℂ) * w z) := by
  simp only [scaledK, torusK, torusH, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal,
    couple_hopping, smul_eq_mul]
  push_cast
  ring

/-! ### The patches -/

/-- The distance on a circle is the absolute value of the representative of the difference. -/
private theorem couple_cyclic (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality for the distance on the torus. -/
private theorem couple_tri (x y z : Site l) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [couple_cyclic]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- A small integer is the representative of its residue. -/
private theorem couple_rep {k : ℤ} (h : 2 * k.natAbs < l) : (k : ZMod l).valMinAbs = k :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩

omit [NeZero l] in
/-- The side `L = ⌈1/h⌉` is positive, and a patch of radius `2L` does not wrap,
§69.2 [ss:limit:2]. -/
private theorem couple_len {h R P : ℝ} (H : GapRange h R P l) :
    1 ≤ formLen h ∧ 4 * formLen h + 2 ≤ l := by
  have hh := H.h_pos
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), ?_⟩
  have h2 : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (formLen h : ℝ) * h < 1 + h := by
    have := mul_lt_mul_of_pos_right h2 hh
    rwa [add_mul, one_mul, one_div_mul_cancel hh.ne'] at this
  have h4 : ((4 * formLen h + 2 : ℕ) : ℝ) * h ≤ l * h := by
    push_cast
    linarith [H.h_le, H.R_ge, H.side_ge]
  exact_mod_cast le_of_mul_le_mul_right h4 hh

/-- Every site lies within distance less than `a` of a node of the partition of unity of
§4.1 [ext:3.1]. -/
private theorem couple_node {a : ℕ} (ha : 1 ≤ a) (hl : 2 * a ≤ l) (x : Site l) :
    ∃ c ∈ hatNodes l a, torusDist x c < a := by
  obtain ⟨θ, -, hsupp, hsq, -⟩ := torusHats ha hl
  by_contra hcon
  push Not at hcon
  have h0 : ∑ c ∈ hatNodes l a, θ c x ^ 2 = 0 := Finset.sum_eq_zero fun c hc => by
    have : θ c x = 0 := by_contra fun h => absurd (hsupp c x h) (not_lt.2 (hcon c hc))
    rw [this]
    ring
  rw [hsq x] at h0
  exact one_ne_zero h0

/-! ### The alternating sign -/

/-- The alternating sign is real. -/
private theorem couple_stagger_star (sg : ℝ) (y : Plane) : star (stagger sg y) = stagger sg y := by
  unfold stagger
  split_ifs <;> simp

/-- The square of the alternating sign is `1`. -/
private theorem couple_stagger_sq (sg : ℝ) (y : Plane) : stagger sg y * stagger sg y = 1 := by
  unfold stagger
  split_ifs <;> simp

/-- The alternating sign has modulus `1`. -/
private theorem couple_stagger_norm (sg : ℝ) (y : Plane) : ‖stagger sg y‖ = 1 := by
  unfold stagger
  split_ifs <;> simp

/-- The product of the alternating signs at two sites of opposite parity is the sign of the
edge. -/
private theorem couple_stagger_mul {sg : ℝ} (hsg : IsEdgeSign sg) (y y' : Plane)
    (h : Odd (y'.1 + y'.2 - (y.1 + y.2))) : stagger sg y * stagger sg y' = sg := by
  rcases hsg with rfl | rfl
  · have e : (1 : ℝ) ≠ -1 := by norm_num
    simp [stagger, e]
  · have h' : Odd (y'.1 + y'.2) ↔ ¬Odd (y.1 + y.2) := by
      rw [Int.odd_iff] at h
      rw [Int.odd_iff, Int.odd_iff]
      omega
    by_cases h0 : Odd (y.1 + y.2) <;> simp [stagger, h', h0]

/-! ### The good event -/

/-- The good patches of the gap estimate give the form bound on every ball of radius `⌈1/h⌉`, for
both signs of the bonds, §69.2 [ss:limit:2]. -/
theorem patch_formGE {h R P : ℝ} (hR : GapRange h R P l) {sg : ℝ} (hsg : IsEdgeSign sg)
    {U : Site l → ℝ} (hU : PatchBound h P U) (x : Site l) :
    FormGE (scaledK sg h 0 U) (P ^ 2) (tball x ⌈1 / h⌉₊) := by
  obtain ⟨hL, hl⟩ := couple_len hR
  have hh := hR.h_pos
  obtain ⟨c, hc, hxc⟩ := couple_node hL (by omega) x
  have hrad : ⌈1 / h⌉₊ = formLen h := rfl
  intro w hw
  rw [hrad] at hw
  set L := formLen h with hLdef
  set D := square (-(2 * L : ℤ), -(2 * L : ℤ)) (4 * L + 1) with hD
  -- the sites of the patch about the node `c`
  set e : Plane → Site l := fun y => (c.1 + (y.1 : ZMod l), c.2 + (y.2 : ZMod l)) with he
  have hmemD : ∀ y : Plane, y ∈ D ↔ y.1.natAbs ≤ 2 * L ∧ y.2.natAbs ≤ 2 * L := by
    intro y
    simp only [hD, square, Finset.mem_product, Finset.mem_Ico]
    push_cast
    omega
  have hrep : ∀ y ∈ D, (e y - c).1.valMinAbs = y.1 ∧ (e y - c).2.valMinAbs = y.2 := by
    intro y hy
    rw [hmemD] at hy
    simp only [he, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
    exact ⟨couple_rep (by omega), couple_rep (by omega)⟩
  have hinj : Set.InjOn e D := by
    intro y hy z hz hyz
    obtain ⟨a1, a2⟩ := hrep y hy
    obtain ⟨b1, b2⟩ := hrep z hz
    rw [hyz] at a1 a2
    exact Prod.ext (a1.symm.trans b1) (a2.symm.trans b2)
  have hsup : ∀ z, w z ≠ 0 →
      (z.1 - c.1).valMinAbs.natAbs < 2 * L ∧ (z.2 - c.2).valMinAbs.natAbs < 2 * L := by
    intro z hz
    have hzx : torusDist z x ≤ L := by
      by_contra hcon
      exact hz (hw z fun hmem => hcon (by simpa [tball] using hmem))
    have htri := couple_tri z x c
    have : torusDist z c < 2 * L := by omega
    rw [torusDist, couple_cyclic, couple_cyclic] at this
    exact max_lt_iff.1 this
  have himg : ∀ z, w z ≠ 0 → z ∈ D.image e := by
    intro z hz
    obtain ⟨a1, a2⟩ := hsup z hz
    refine Finset.mem_image.2 ⟨((z.1 - c.1).valMinAbs, (z.2 - c.2).valMinAbs),
      (hmemD _).2 ⟨by omega, by omega⟩, ?_⟩
    simp only [he, ZMod.coe_valMinAbs, add_sub_cancel]
  have hsum : ∀ {M : Type} [AddCommMonoid M] (F : Site l → M), (∀ z, w z = 0 → F z = 0) →
      ∑ z, F z = ∑ y ∈ D, F (e y) := by
    intro M _ F hF
    rw [← Finset.sum_image hinj]
    exact (Finset.sum_subset (Finset.subset_univ _) fun z _ hz =>
      hF z (by_contra fun h => hz (himg z h))).symm
  -- the vector on the plane
  set v : Plane → ℂ := fun y => if y ∈ D then stagger sg y * w (e y) else 0 with hv
  have hv0 : ∀ y ∉ D, v y = 0 := fun y hy => by simp [hv, hy]
  have hvD : ∀ y ∈ D, v y = stagger sg y * w (e y) := fun y hy => by simp [hv, hy]
  have hstep : ∀ y ∈ D, w (e y) ≠ 0 → ∀ a : Plane, a.1.natAbs + a.2.natAbs = 1 →
      v (y + a) = stagger sg (y + a) * w (e (y + a)) ∧
        stagger sg y * stagger sg (y + a) = sg ∧
        e (y + a) = e y + ((a.1 : ZMod l), (a.2 : ZMod l)) := by
    intro y hy hne a ha
    obtain ⟨a1, a2⟩ := hsup _ hne
    obtain ⟨r1, r2⟩ := hrep y hy
    have b1 : y.1.natAbs < 2 * L := by
      rw [← r1]
      exact a1
    have b2 : y.2.natAbs < 2 * L := by
      rw [← r2]
      exact a2
    have hm : y + a ∈ D := (hmemD _).2 (by
      simp only [Prod.fst_add, Prod.snd_add]
      omega)
    refine ⟨hvD _ hm, couple_stagger_mul hsg y (y + a) ?_, ?_⟩
    · rw [Int.odd_iff]
      simp only [Prod.fst_add, Prod.snd_add]
      omega
    · simp only [he, Prod.fst_add, Prod.snd_add, Int.cast_add, Prod.mk_add_mk, add_assoc]
  have hterm : ∀ y ∈ D, star (w (e y)) * (scaledK sg h 0 U *ᵥ w) (e y) =
      (invDisorder h : ℂ) * (star (v y) * ((shiftedEdge h : ℂ) * v y -
        planeApply (invDisorder h) (torusPull c U) v y)) := by
    intro y hy
    by_cases h0 : w (e y) = 0
    · simp [hvD y hy, h0]
    obtain ⟨v1, s1, e1⟩ := hstep y hy h0 (1, 0) rfl
    obtain ⟨v2, s2, e2⟩ := hstep y hy h0 (-1, 0) rfl
    obtain ⟨v3, s3, e3⟩ := hstep y hy h0 (0, 1) rfl
    obtain ⟨v4, s4, e4⟩ := hstep y hy h0 (0, -1) rfl
    have m2 : y - (1, 0) = y + (-1, 0) := by
      rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
    have m4 : y - (0, 1) = y + (0, -1) := by
      rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
    have f1 : e (y + (1, 0)) = e y + (1, 0) := by
      rw [e1, Int.cast_one, Int.cast_zero]
    have f2 : e (y + (-1, 0)) = e y - (1, 0) := by
      rw [e2, Int.cast_neg, Int.cast_one, Int.cast_zero, sub_eq_add_neg (e y), Prod.neg_mk,
        neg_zero]
    have f3 : e (y + (0, 1)) = e y + (0, 1) := by
      rw [e3, Int.cast_one, Int.cast_zero]
    have f4 : e (y + (0, -1)) = e y - (0, 1) := by
      rw [e4, Int.cast_neg, Int.cast_one, Int.cast_zero, sub_eq_add_neg (e y), Prod.neg_mk,
        neg_zero]
    have hsqrt : Real.sqrt (invDisorder h) = h⁻¹ := by
      rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hh.le]
    have hpull : torusPull c U y = U (e y) := by simp only [torusPull, he]
    rw [couple_scaled, planeApply, hvD y hy, m2, m4, v1, v2, v3, v4, f1, f2, f3, f4, hsqrt,
      hpull, star_mul', couple_stagger_star, div_inv_eq_mul]
    have hs := couple_stagger_sq sg y
    push_cast
    linear_combination
      (-((invDisorder h : ℂ) * star (w (e y)) *
          ((shiftedEdge h : ℂ) * w (e y) - (h : ℂ) * (U (e y) : ℂ) * w (e y)))) * hs +
      ((invDisorder h : ℂ) * star (w (e y)) * w (e y + (1, 0))) * s1 +
      ((invDisorder h : ℂ) * star (w (e y)) * w (e y - (1, 0))) * s2 +
      ((invDisorder h : ℂ) * star (w (e y)) * w (e y + (0, 1))) * s3 +
      ((invDisorder h : ℂ) * star (w (e y)) * w (e y - (0, 1))) * s4
  have hform : (∑ z, star (w z) * (scaledK sg h 0 U *ᵥ w) z).re =
      localForm h h (torusPull c U) v := by
    rw [hsum _ fun z hz => by rw [hz, star_zero, zero_mul], Finset.sum_congr rfl hterm,
      ← Finset.mul_sum, localForm,
      tsum_eq_sum (s := D) fun y hy => by rw [hv0 y hy, star_zero, zero_mul],
      Complex.re_ofReal_mul]
    simp only [invDisorder]
  have hmass : mass v = ∑ z, ‖w z‖ ^ 2 := by
    rw [mass, tsum_eq_sum (s := D) fun y hy => by rw [hv0 y hy, norm_zero]; ring,
      hsum (fun z => ‖w z‖ ^ 2) fun z hz => by rw [hz, norm_zero]; ring]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hvD y hy, norm_mul, couple_stagger_norm, one_mul]
  have h1 := neg_formWeight_sq_le (lam := h) hh D (torusPull c U) v hv0
  have hW1 : 1 ≤ formWeight h h D (torusPull c U) := ((formWeight_spec hh D _).2 le_rfl).1
  have hWP : formWeight h h D (torusPull c U) ≤ P := hU c hc
  rw [hmass, ← hform] at h1
  have h2 : 0 ≤ ∑ z, ‖w z‖ ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans hW1) hWP 2) h2
  linarith

/-- A real diagonal that vanishes, and the full field: the matrix of the gap estimate of
§69.2 [ss:limit:2] is the matrix of the scaled operator. -/
private theorem couple_gapK (sg h : ℝ) (U : Site l → ℝ) :
    gapK sg h 0 (residual false U) = scaledK sg h 0 U := by
  simp [gapK, addDiag, residual]

/-- The gap condition of §69.2 [ss:limit:2] depends on the matrix only. -/
private theorem couple_lowGap {n : Type*} [Fintype n] [DecidableEq n] {K K' : Matrix n n ℂ}
    (e : K = K') (hK : K.IsHermitian) (hK' : K'.IsHermitian) {R ε : ℝ} (h : LowGap hK R ε) :
    LowGap hK' R ε := by
  subst e
  exact h

/-- The good event fails with probability at most `C P^{-D}`; the gap exponent `a` and `C` come
after `D`, §69.4 [ss:limit:4]. -/
theorem torusGood_prob (D : ℝ) : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (h R P : ℝ) (l : ℕ) [NeZero l],
    GapRange h R P l → ∀ sg, IsEdgeSign sg →
      noiseLaw l {U | ¬TorusGood sg h R P a U} ≤ ENNReal.ofReal (C * P ^ (-D)) := by
  obtain ⟨a, C₁, ha, h1, hgap⟩ := gap_fact D
  obtain ⟨C₂, h2, hpatch⟩ := patchBound_prob D
  refine ⟨a, C₁ + C₂, ha, add_pos h1 h2, fun h R P l _ hR sg hsg => ?_⟩
  have hP0 : 0 < P := by linarith [hR.R_ge, hR.R_le]
  have hsub : {U : Site l → ℝ | ¬TorusGood sg h R P a U} ⊆
      {V | LowGap (gapK_isHermitian sg h 0 (residual false V)) R (P ^ (-a))} ∪
        {V | ¬PatchBound h P (residual false V)} := by
    intro U hU
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    have e : residual false U = U := by simp [residual]
    have hpb : PatchBound h P (residual false U) := not_not.1 hc.2
    rw [e] at hpb
    exact hU ⟨fun x => patch_formGE hR hsg hpb x, fun hg =>
      hc.1 (couple_lowGap (couple_gapK sg h U).symm _ (gapK_isHermitian _ _ _ _) hg)⟩
  have hz : ∀ x : Site l, |(0 : Site l → ℝ) x| ≤ R := fun x => by
    rw [Pi.zero_apply, abs_zero]
    linarith [hR.R_ge]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hgap h R P l hR sg hsg false 0 hz) (hpatch h R P l hR false)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- On the good event a window of half width `δ` with `2δ ≤ P^{-a}` below `R` contains at most one
eigenvalue, with multiplicity: "The retained projection is nonzero and one dimensional by the gap",
§69.4 [ss:limit:4]. -/
theorem window_unique {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    {hK : K.IsHermitian} {R ε δ u : ℝ} (hg : ¬LowGap hK R ε) (hδ : 2 * δ ≤ ε) (hu : u + δ ≤ R)
    (i j : n) (hi : |hK.eigenvalues i - u| ≤ δ) (hj : |hK.eigenvalues j - u| ≤ δ) : i = j := by
  by_contra hij
  have key : ∀ a b : n, a ≠ b → |hK.eigenvalues a - u| ≤ δ → |hK.eigenvalues b - u| ≤ δ →
      hK.eigenvalues a ≤ hK.eigenvalues b → False := by
    intro a b hab ha hb hle
    rw [abs_le] at ha hb
    exact hg ⟨a, b, hab, by linarith [ha.2], hle, by linarith [ha.1, hb.2]⟩
  rcases le_total (hK.eigenvalues i) (hK.eigenvalues j) with h | h
  · exact key i j hij hi hj h
  · exact key j i (Ne.symm hij) hj hi h

/-! ### The coupling -/

/-- The law of the field on the torus is symmetric, (2.2) [eq:model]. -/
private theorem couple_noise_neg (l : ℕ) [NeZero l] :
    MeasurePreserving (fun U : Site l → ℝ => -U) (noiseLaw l) (noiseLaw l) := by
  have h1 : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact measurePreserving_pi (fun _ : Site l => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
    fun _ => h1

/-- The window of a plane sample on the torus, with the sign of the edge, has the law of the noise
on the torus: every torus is a marginal of the one sample, §69.4 [ss:limit:4]. -/
theorem coupling_law {sg : ℝ} (hsg : IsEdgeSign sg) (l : ℕ) [NeZero l] :
    MeasurePreserving (fun ω : Plane → ℝ => sg • Anderson2D.planeSquare l ω 0) planeLaw
      (noiseLaw l) := by
  have h1 : MeasurePreserving (fun ω : Plane → ℝ => Anderson2D.planeSquare l ω 0) planeLaw
      (noiseLaw l) := by
    rw [bridge_planeLaw, bridge_noiseLaw]
    exact Anderson2D.measurePreserving_planeSquare l 0
  rcases hsg with rfl | rfl
  · simpa only [one_smul] using h1
  · have e : (fun ω : Plane → ℝ => (-1 : ℝ) • Anderson2D.planeSquare l ω 0) =
        (fun U : Site l → ℝ => -U) ∘ fun ω => Anderson2D.planeSquare l ω 0 := by
      funext ω
      rw [Function.comp_apply, neg_one_smul]
    rw [e]
    exact (couple_noise_neg l).comp h1

/-- All tori of side larger than `2 |y|` read the same value of the sample at `y`: the fields agree
"on a common square about the origin", §69.4 [ss:limit:4]. -/
theorem planeSquare_pull (ω : Plane → ℝ) {y : Plane} (hy : 2 * planeDist y 0 < l) :
    torusPull 0 (Anderson2D.planeSquare l ω 0) y = ω y := by
  have h := Anderson2D.coupling_planeSquare (l := l) ω (y := y) (by rwa [← bridge_planeDist])
  have e : torusPull 0 (Anderson2D.planeSquare l ω 0) y =
      Anderson2D.planeSquare l ω 0 (Anderson2D.torusSite l y) := by
    simp only [torusPull, Anderson2D.torusSite, Prod.fst_zero, Prod.snd_zero, zero_add]
  rw [e, h]

/-! ### The count of the states -/

/-- A real number with a nonzero eigenvector is one of the eigenvalues. -/
private theorem couple_eigen {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {v : ℝ} {f : n → ℂ} (hf : f ≠ 0) (h : K *ᵥ f = (v : ℂ) • f) :
    ∃ i, hK.eigenvalues i = v := by
  have h1 : v ∈ spectrum ℝ K := by
    rw [spectrum.mem_iff]
    intro hu
    apply hf
    have h2 : (algebraMap ℝ (Matrix n n ℂ) v - K) *ᵥ f = 0 := by
      rw [Matrix.sub_mulVec, h, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      funext x
      simp
    exact Matrix.mulVec_injective_of_isUnit hu (h2.trans (Matrix.mulVec_zero _).symm)
  rw [hK.spectrum_real_eq_range_eigenvalues] at h1
  exact h1

/-- A state of `H` with energy in `J_±` at the field `sg U` is an eigenvector of `K` at the field
`U`, so its energy is `±(B_h - h² v)` for an eigenvalue `v ≤ T`, §69.2 [ss:limit:2]. -/
private theorem couple_energy {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {U : Site l → ℝ}
    {J : Set ℝ} {T : ℝ} (hJ : ∀ u ∈ J, u ≤ T) {E : ℝ} {ψ : Site l → ℂ} (hE : E ∈ branchSet sg h J)
    (hψ : TorusState (invDisorder h) (sg • U) E ψ) :
    ∃ i, (scaledK_herm sg h U).eigenvalues i ≤ T ∧
      branchEnergy sg h ((scaledK_herm sg h U).eigenvalues i) = E := by
  have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hsc : (sg : ℂ) * (sg : ℂ) = 1 := by exact_mod_cast hs
  set v := invDisorder h * (shiftedEdge h - sg * E) with hv
  have hvJ : v ∈ J := (mem_branchSet_iff hsg hh J E).1 hE
  have hne : ψ ≠ 0 := fun h0 => by
    have := hψ.2
    simp [h0] at this
  have hsqrt : Real.sqrt (invDisorder h) = h⁻¹ := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hh.le]
  have hK : scaledK sg h 0 U *ᵥ ψ = (v : ℂ) • ψ := by
    funext z
    have hz := congrFun hψ.1 z
    rw [couple_hamiltonian, hsqrt, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
      div_inv_eq_mul] at hz
    rw [couple_scaled, Pi.smul_apply, smul_eq_mul, hv]
    push_cast at hz ⊢
    linear_combination (-((invDisorder h : ℂ) * (sg : ℂ))) * hz +
      ((invDisorder h : ℂ) * (h : ℂ) * (U z : ℂ) * ψ z) * hsc
  obtain ⟨i, hi⟩ := couple_eigen (scaledK_herm sg h U) hne hK
  refine ⟨i, hi.trans_le (hJ v hvJ), ?_⟩
  have h2 : h ^ 2 * v = shiftedEdge h - sg * E := by
    rw [hv, invDisorder, mul_inv_cancel_left₀ (pow_ne_zero 2 hh.ne')]
  rw [hi, branchEnergy, h2]
  linear_combination E * hs

/-- The number of states with coordinate at most `T` in terms of the weight of the counts,
§69.2 [ss:limit:2]. -/
theorem states_count {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (U : Site l → ℝ) {J : Set ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hJ : ∀ u ∈ J, u ≤ T) :
    torusSum (invDisorder h) (branchSet sg h J) (fun _ _ => 1) (sg • U) ≤
      ENNReal.ofReal (opWeight (scaledK_herm sg h U) * (1 + T)) := by
  set s : Finset ℝ :=
    (Finset.univ.filter fun i => (scaledK_herm sg h U).eigenvalues i ≤ T).image
      fun i => branchEnergy sg h ((scaledK_herm sg h U).eigenvalues i) with hs
  have h0 : ∀ E ∉ s, (⨆ (ψ : Site l → ℂ)
      (_ : E ∈ branchSet sg h J ∧ TorusState (invDisorder h) (sg • U) E ψ), (1 : ℝ≥0∞)) = 0 := by
    intro E hE
    simp only [ENNReal.iSup_eq_zero]
    intro ψ hψ
    obtain ⟨i, hi, hiE⟩ := couple_energy hsg hh hJ hψ.1 hψ.2
    exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, hiE⟩) hE
  unfold torusSum
  rw [tsum_eq_sum h0]
  calc _ ≤ s.card • (1 : ℝ≥0∞) :=
        Finset.sum_le_card_nsmul _ _ _ fun _ _ => iSup₂_le fun _ _ => le_rfl
    _ ≤ (specCount (scaledK_herm sg h U) T : ℝ≥0∞) := by
      rw [nsmul_eq_mul, mul_one, hs]
      exact_mod_cast Finset.card_image_le
    _ = ENNReal.ofReal (specCount (scaledK_herm sg h U) T) := (ENNReal.ofReal_natCast _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((opWeight_spec (scaledK_herm sg h U)).2.1 T hT)

end AndersonEdge
