module

public import AndersonEdge.Lift.GapLift
public import AndersonEdge.Restart.Root

/-!
# The exact physical root

§23.3 [sub:warm-lift-3], exact physical root: the inverse of `I − Q⁰` in the sup norm, the root near
the trial field, and the output on the physical grid.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-- The output of §23.3 [sub:warm-lift-3] for the exact physical root, with the constant `C₀` of the
decay and the accuracy `D`. -/
structure LiftOut {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l') (C₀ D : ℝ) : Prop where
  /-- The physical operator `A − T_*` with the endpoint potential has a positive root with a gap at
  the native time. -/
  mem : (P.X, liftTime P.u P.h) ∈ rootDomain' P.base (4 - P.d) (1 / P.u)
  /-- The field is close to `Pν' + c1`. -/
  field : ∀ x, ‖P.dat.ν x - P.ν₀ x‖ ≤ P.u ^ (-D)
  /-- The kernel is close to the trial inverse. -/
  trial : ∀ x y, ‖P.dat.G x y - P.G₀ x y‖ ≤ P.u ^ (-D)
  /-- (23.4) [eq:G43] for the exact inverses. -/
  entries : EntryClose P.h P.δ (P.u ^ (-D)) P.c P.a₀ P.dat.G P.dat'.G
  /-- (23.5) [eq:G44] for the exact physical inverse. -/
  decay : ExpKernel P.h (C₀ * Real.log P.u) P.dat.G
  /-- (23.5) [eq:G44] for the primed inverse. -/
  decay' : ExpKernel P.h' (C₀ * Real.log P.u) P.dat'.G
  /-- `‖Q‖ ≤ q₀ + u^{−D}`, after (23.14) [eq:G53]. -/
  gap : OpNormLe (analyticQ P.dat.G P.dat.β) (P.q₀ + P.u ^ (-D))

/-! ### The physical operator and the trial field -/

/-- The tolerance of the map of the grids of §23.1 [sub:warm-lift-1] is at most `1/2` for
`u ≥ 16`. -/
private lemma exact_tol {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    {b B : ℝ} (hg : P.Grid c b B) (hu : 16 ≤ P.u) (hB : 1 ≤ B) : P.η ≤ 1 / 2 := by
  have h1 : P.u ^ (-B) ≤ P.u ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at h1
  have h2 : P.u⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hu
  linarith [hg.tol]

/-- The physical base matrix `A − T_*`, with the residual of (23.3) [eq:G42], is real
symmetric. -/
private lemma exact_base_sym {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    {b B : ℝ} (hg : P.Grid c b B) (hH : P.Host c) (hη : P.η ≤ 1 / 2) : RealSym P.base := by
  have hD := (lift_layers hg.map hη hH.layers).real
  have hhop : ∀ x y, (Anderson2D.hopping l x y).im = 0 := fun x y => by
    simp only [Anderson2D.hopping, Matrix.of_apply]
    split_ifs <;> simp
  have hdiag : (diagonal fun x => ((liftDiag P.a₀ P.q x : ℝ) : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
  have hsum : (∑ j, liftMat P.a₀ (P.Bl j)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (hD j).1
  refine ⟨hopping_isHermitian.sub (hsum.add hdiag), fun x y => ?_⟩
  have h1 : ((diagonal fun x => ((liftDiag P.a₀ P.q x : ℝ) : ℂ)) x y).im = 0 := by
    by_cases h : x = y
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have h2 : ((∑ j, liftMat P.a₀ (P.Bl j)) x y).im = 0 := by
    rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => (hD j).2 x y
  unfold LiftData.base LiftData.resid residSum
  rw [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im, hhop, h1, h2, add_zero,
    sub_zero]

/-- The operator `A − T_* + diag X` of §23.3 [sub:warm-lift-3] is Hermitian, real and symmetric. -/
private lemma exact_ham {l : ℕ} [NeZero l] {A : Matrix (Site l) (Site l) ℂ} (hA : RealSym A)
    (X : Site l → ℝ) : (respHam' A X).IsHermitian ∧ (∀ x y, (respHam' A X x y).im = 0) ∧
      ∀ x y, respHam' A X x y = respHam' A X y x := by
  have h1 : (respHam' A X).IsHermitian :=
    hA.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (X x)))
  have h2 : ∀ x y, (respHam' A X x y).im = 0 := fun x y => by
    have h : ((diagonal fun x => ((X x : ℝ) : ℂ)) x y).im = 0 := by
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp [diagonal_apply_ne _ hxy]
    rw [respHam', Matrix.add_apply, Complex.add_im, hA.2 x y, h, add_zero]
  refine ⟨h1, h2, fun x y => ?_⟩
  rw [← h1.apply x y, Complex.star_def]
  exact Complex.conj_eq_iff_im.2 (h2 y x)

/-- `Im ν⁰` lies in `[y₋/2, 3Y_p/2]`, §23.3 [sub:warm-lift-3]. -/
private lemma exact_center {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) (hH : P.Host c) (x : Site l) :
    c.ym / 2 ≤ (P.ν₀ x).im ∧ (P.ν₀ x).im ≤ 3 * c.Yp / 2 := by
  have h := (Complex.abs_im_le_norm _).trans (hH.near.2.2 (fibreSite P.a₀ x))
  rw [Complex.sub_im] at h
  have h1 := abs_le.1 h
  have e : (P.ν₀ x).im = (P.ν (fibreSite P.a₀ x)).im := by
    unfold LiftData.ν₀
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  have := hc.center.2
  rw [e]
  exact ⟨by linarith [hH.near.2.1, hH.center.1, h1.1],
    by linarith [hH.near.2.1, hH.center.2.1, h1.2]⟩

/-! ### Kernels and resolvents -/

/-- Ward's identity for the pencil of a Hermitian matrix, used after (23.14) [eq:G53]:
`Im G_xx = β∑_z |G_zx|² Im ν_z`. -/
private lemma exact_ward {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (E β : ℝ) (ν : Site l → ℂ) (hu : IsUnit (fieldPencil H E β ν).det) (x : Site l) :
    ((fieldPencil H E β ν)⁻¹ x x).im =
      β * ∑ z, ‖(fieldPencil H E β ν)⁻¹ z x‖ ^ 2 * (ν z).im := by
  obtain ⟨M, hM⟩ : ∃ M, M = fieldPencil H E β ν := ⟨_, rfl⟩
  rw [← hM] at hu ⊢
  have h1 : M * M⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : M⁻¹ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have h3 : Mᴴ - M = diagonal fun z => (β : ℂ) * (ν z - star (ν z)) := by
    rw [hM, root_pencil_eq, conjTranspose_sub, hH.eq, diagonal_conjTranspose,
      sub_sub_sub_cancel_left, diagonal_sub]
    refine congrArg diagonal (funext fun z => ?_)
    simp only [Pi.star_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have h4 : M⁻¹ - M⁻¹ᴴ = M⁻¹ᴴ * (Mᴴ - M) * M⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h5 := congrFun (congrFun h4 x) x
  rw [h3, Matrix.sub_apply, conjTranspose_apply, Matrix.mul_apply] at h5
  simp only [mul_diagonal, conjTranspose_apply] at h5
  have hterm : ∀ z, star (M⁻¹ z x) * ((β : ℂ) * (ν z - star (ν z))) * M⁻¹ z x =
      ((2 * (β * (‖M⁻¹ z x‖ ^ 2 * (ν z).im)) : ℝ) : ℂ) * Complex.I := fun z => by
    have h := Complex.conj_mul' (M⁻¹ z x)
    rw [Complex.star_def, Complex.sub_conj]
    push_cast
    linear_combination (β : ℂ) * (2 * ((ν z).im : ℂ)) * Complex.I * h
  have h6 := congrArg Complex.im h5
  simp only [hterm] at h6
  rw [Complex.sub_im, Complex.star_def, Complex.conj_im, ← Finset.sum_mul, ← Complex.ofReal_sum,
    Complex.im_ofReal_mul, Complex.I_im, mul_one, ← Finset.mul_sum, ← Finset.mul_sum] at h6
  linarith

/-- The resolvent identity for two fields, §23.3 [sub:warm-lift-3]:
`G_ν − G_μ = G_ν β[ν − μ] G_μ`. -/
private lemma exact_resolvent {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ)
    (ν μ : Site l → ℂ) (hν : IsUnit (fieldPencil H E β ν).det)
    (hμ : IsUnit (fieldPencil H E β μ).det) (x y : Site l) :
    (fieldPencil H E β ν)⁻¹ x y - (fieldPencil H E β μ)⁻¹ x y =
      ∑ z, (fieldPencil H E β ν)⁻¹ x z * ((β : ℂ) * (ν z - μ z)) *
        (fieldPencil H E β μ)⁻¹ z y := by
  have e : fieldPencil H E β μ - fieldPencil H E β ν =
      diagonal fun z => (β : ℂ) * (ν z - μ z) := by
    rw [root_pencil_eq, root_pencil_eq, sub_sub_sub_cancel_left, diagonal_sub]
    refine congrArg diagonal (funext fun z => ?_)
    ring
  have h : (fieldPencil H E β ν)⁻¹ - (fieldPencil H E β μ)⁻¹ =
      (fieldPencil H E β ν)⁻¹ * diagonal (fun z => (β : ℂ) * (ν z - μ z)) *
        (fieldPencil H E β μ)⁻¹ := by
    rw [← e, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hν, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hμ, Matrix.mul_one]
  rw [← Matrix.sub_apply, h, Matrix.mul_apply]
  simp only [mul_diagonal]

/-- The added diagonal `β[ν₁ − ν]` moves the field of the pencil from `ν₁` back to `ν`, §23.3
[sub:warm-lift-3]. -/
private lemma exact_shift {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ)
    (ν ν₁ : Site l → ℂ) :
    fieldPencil (H + diagonal fun x => (β : ℂ) * (ν₁ x - ν x)) E β ν₁ = fieldPencil H E β ν := by
  rw [root_pencil_eq, root_pencil_eq]
  ext x y
  by_cases h : x = y
  · subst h
    simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_eq]
    ring
  · simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_ne _ h]
    ring

/-- The decay (23.5) [eq:G44] with parameter `C₀ log u` gives it with every larger constant `C`,
and the entries are at most `u^C`. -/
private lemma exact_exp {l : ℕ} [NeZero l] {u h C₀ C : ℝ} (hu : 1 ≤ u) (hh : 0 ≤ h) (hC : C₀ ≤ C)
    {G : Matrix (Site l) (Site l) ℂ} (hG : ExpKernel h (C₀ * Real.log u) G) :
    ExpKernel h (C * Real.log u) G ∧ ∀ x y, ‖G x y‖ ≤ u ^ C := by
  have hb : C₀ * Real.log u ≤ C * Real.log u := mul_le_mul_of_nonneg_right hC (Real.log_nonneg hu)
  have h1 : ExpKernel h (C * Real.log u) G := fun x y => by
    have r0 : 0 ≤ h * torusDist x y := mul_nonneg hh (Nat.cast_nonneg _)
    refine (hG x y).trans (mul_le_mul (Real.exp_le_exp.2 hb) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (Real.exp_pos _).le)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hb)) r0)
  refine ⟨h1, fun x y => (h1 x y).trans ?_⟩
  have e : Real.exp (C * Real.log u) = u ^ C := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  rw [e]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hh (Nat.cast_nonneg _)))))

/-- `β_w ∑_y |G_xy| ≤ u^{3C}` for large `u` and a kernel with the decay (23.5) [eq:G44] of
parameter `C log u`, §23.3 [sub:warm-lift-3]. -/
private lemma exact_row : ∃ K : ℝ, 1 ≤ K ∧ ∀ (l : ℕ) [NeZero l] (u h C : ℝ)
    (G : Matrix (Site l) (Site l) ℂ), 0 < h → h ≤ 1 → 2 ≤ h * l → 1 ≤ u → K ≤ u → 0 ≤ C →
    ExpKernel h (C * Real.log u) G → ∀ x, warmBeta u h * ∑ y, ‖G x y‖ ≤ (u ^ C) ^ 3 := by
  obtain ⟨K, hK, H⟩ := unitMass_sum
  refine ⟨K, hK, fun l _ u h C G hh hh1 hl hu hKu hC hG x => ?_⟩
  have u0 : 0 < u := by linarith
  have hb : 0 ≤ C * Real.log u := mul_nonneg hC (Real.log_nonneg hu)
  have hU : UnitMass h (fun _ : Site l => ((h ^ 2 : ℝ) : ℂ)) 1 := fun v m _ _ hm => by
    have hcard : (Packet.latBox v m m).card ≤ m * m := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
    rw [Finset.sum_const, nsmul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    calc ((Packet.latBox v m m).card : ℝ) * h ^ 2 ≤ ((m * m : ℕ) : ℝ) * h ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (sq_nonneg _)
      _ = (h * m) ^ 2 := by push_cast; ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hh.le (Nat.cast_nonneg _)) hm
  have h1 := (H l h (C * Real.log u) 1 G _ hh hh1 hl hb hG hU x).1
  have e3 : Real.exp (3 * (C * Real.log u)) = (u ^ C) ^ 3 := by
    rw [Real.rpow_def_of_pos u0, ← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  have h2 : h ^ 2 * ∑ y, ‖G x y‖ ≤ K * (u ^ C) ^ 3 := by
    rw [← e3, ← mul_one (K * _), Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) h1
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg h), mul_comm]
    exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (Real.one_le_exp (div_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg hh.le (Nat.cast_nonneg _))) two_pos.le))
  have hw : warmBeta u h ≤ h ^ 2 * (1 / K) := by
    have e : warmBeta u h = h ^ 2 * (Real.exp (-(60 * Real.log u)) / u) := by
      unfold warmBeta
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h60 : Real.exp (-(60 * Real.log u)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [Real.log_nonneg hu])
    calc _ ≤ 1 / u := div_le_div_of_nonneg_right h60 u0.le
      _ ≤ 1 / K := one_div_le_one_div_of_le (by linarith) hKu
  calc warmBeta u h * ∑ y, ‖G x y‖ ≤ h ^ 2 * (1 / K) * ∑ y, ‖G x y‖ :=
        mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = (h ^ 2 * ∑ y, ‖G x y‖) / K := by ring
    _ ≤ (u ^ C) ^ 3 := by
        rw [div_le_iff₀ (by linarith)]
        linarith

/-- The triangle inequality for the operator bounds of (23.14) [eq:G53]. -/
private lemma exact_gap_add {l : ℕ} [NeZero l] {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hM : OpNormLe M s) (hN : OpNormLe N t) :
    OpNormLe (M + N) (s + t) := by
  intro v
  have key : ∀ (R : Matrix (Site l) (Site l) ℂ) (r : ℝ), 0 ≤ r → OpNormLe R r →
      ‖WithLp.toLp 2 (R *ᵥ v)‖ ≤ r * ‖WithLp.toLp 2 v‖ := fun R r hr hR => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact hR v
  have h1 : ‖WithLp.toLp 2 ((M + N) *ᵥ v)‖ ≤ (s + t) * ‖WithLp.toLp 2 v‖ := by
    rw [add_mulVec, WithLp.toLp_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (key M s hs hM) (key N t ht hN))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2

/-- An operator bound of (23.14) [eq:G53] holds with every larger constant. -/
private lemma exact_gap_mono {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ}
    (hM : OpNormLe M s) (hs : 0 ≤ s) (hst : s ≤ t) : OpNormLe M t :=
  fun v => (hM v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- (23.4) [eq:G43] is stable under a change of the first kernel by `ε'` in all entries. -/
private lemma exact_close {l l' : ℕ} [NeZero l] [NeZero l'] {h δ ε ε' t c : ℝ}
    {a₀ : ZMod l → ZMod l'} {G G₁ : Matrix (Site l) (Site l) ℂ}
    {G' : Matrix (Site l') (Site l') ℂ} (hc : EntryClose h δ ε c a₀ G₁ G')
    (hd : ∀ x y, ‖G x y - G₁ x y‖ ≤ ε') (ht : ε' + ε ≤ t) : EntryClose h δ t c a₀ G G' := by
  refine ⟨fun x => ?_, fun x y => ?_, fun x y hxy => ?_⟩
  · refine le_trans (le_of_eq (congrArg norm ?_))
      ((norm_add_le _ _).trans ((add_le_add (hd x x) (hc.diag x)).trans ht))
    ring
  · have h1 := (Complex.abs_im_le_norm _).trans (hd x y)
    rw [Complex.sub_im] at h1
    refine le_trans ?_ ((add_le_add h1 (hc.im x y)).trans ht)
    refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
    ring
  · refine le_trans (le_of_eq (congrArg norm ?_))
      ((norm_add_le _ _).trans ((add_le_add (hd x y) (hc.off x y hxy)).trans ht))
    ring

/-- The physical state at `s_w` with the root field `ν`, §23.3 [sub:warm-lift-3]: its field, its
kernel and its width. -/
private lemma exact_state {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l') {ν : Site l → ℂ}
    (hfld : rootField' P.base (4 - P.d) (1 / P.u) (P.X, liftTime P.u P.h) = ν)
    (hrem : remVar (1 / P.u) (liftTime P.u P.h) = warmBeta P.u P.h) :
    P.dat.ν = ν ∧ P.dat.G = (P.pen ν)⁻¹ ∧ P.dat.β = warmBeta P.u P.h := by
  refine ⟨hfld, ?_, hrem⟩
  unfold LiftData.dat stateData' stateG' LiftData.pen
  simp only [hfld, hrem]

/-! ### The exact root -/

/-- The inverse of `I − Q⁰` in the sup norm, after (23.14) [eq:G53]: by Ward's identity at the trial
point, `log L ≤ C_lu` and the gap it is at most a fixed power of `u`. -/
theorem trial_supInverse (c : LiftPar) (hc : c.Ok) : ∃ C₀ : ℝ, 0 < C₀ ∧
    LiftFor c fun _ l _ _ _ P => ∀ (f : Site l → ℂ) (t : ℝ),
      (∀ x, ‖f x - (analyticQ P.G₀ (warmBeta P.u P.h) *ᵥ f) x‖ ≤ t) →
        ∀ x, ‖f x‖ ≤ P.u ^ C₀ * t := by
  have κ1 := hc.power
  have y0 := hc.center.1
  have Y0 : 0 < c.Yp := y0.trans_le hc.center.2
  obtain ⟨r, hr⟩ : ∃ r, r = 3 * c.Yp / c.ym := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (3 * c.Yp / 2 + 1) * (2 / c.ym) := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ div_pos (by linarith) y0
  have M0 : 0 < M := hM ▸ mul_pos (by linarith) (div_pos two_pos y0)
  have h3 : 0 < c.κ + 3 := by linarith
  refine ⟨c.κ + 3, h3, ?_⟩
  obtain ⟨D, b₀, H⟩ := liftFor_and (trial_diag c hc (c.κ + 3) h3)
    (gap_trial c hc (c.κ + 1) (by linarith))
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ 1, fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) j
  have B1 : 1 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ (max (max 16 (6 * r * (1 + c.Cl))) (4 * M / c.ym)),
    fun l l' _ _ P hu hP f t hf x => ?_⟩
  have hu' := (le_max_right _ _).trans hu
  have hu16 : 16 ≤ P.u := (le_max_left _ _).trans ((le_max_left _ _).trans hu')
  have hur : 6 * r * (1 + c.Cl) ≤ P.u := (le_max_right _ _).trans ((le_max_left _ _).trans hu')
  have huM : 4 * M / c.ym ≤ P.u := (le_max_right _ _).trans hu'
  obtain ⟨hdiag, -, hgap⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  have u1 : 1 ≤ P.u := by linarith
  have u0 : 0 < P.u := by linarith
  have hg := hP.grid
  have hsym := exact_base_sym hg hP.host (exact_tol hg hu16 B1)
  obtain ⟨herm, hreal, -⟩ := exact_ham hsym P.X
  have hβ : 0 < warmBeta P.u P.h := by
    have := hg.map.mesh.1
    unfold warmBeta
    positivity
  have y1 := fun z => exact_center hc hP.host z
  have ypos : ∀ z, 0 < (P.ν₀ z).im := fun z => by linarith [(y1 z).1]
  have hunit : IsUnit (fieldPencil (respHam' P.base P.X) (4 - P.d) (warmBeta P.u P.h) P.ν₀).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero herm hβ ypos)
  have eG : (fieldPencil (respHam' P.base P.X) (4 - P.d) (warmBeta P.u P.h) P.ν₀)⁻¹ = P.G₀ := by
    simp only [LiftData.G₀, LiftData.pen]
  have ward := exact_ward herm (4 - P.d) (warmBeta P.u P.h) P.ν₀ hunit
  have symm := root_resolvent_symm herm hreal hunit
  rw [eG] at ward symm
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = analyticQ P.G₀ (warmBeta P.u P.h) := ⟨_, rfl⟩
  rw [← hQ] at hf hgap
  have nQ : ∀ x z, ‖Q x z‖ = warmBeta P.u P.h * ‖P.G₀ x z‖ ^ 2 := fun x z => by
    rw [hQ, analyticQ, Matrix.of_apply, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hβ.le]
  have rowy : ∀ x, ∑ z, ‖Q x z‖ * (P.ν₀ z).im = (P.G₀ x x).im := fun x => by
    rw [ward x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [nQ, symm x z]
    ring
  -- the accuracy of (23.13) [eq:G52]
  obtain ⟨e, he⟩ : ∃ e, e = P.u ^ (-(c.κ + 3)) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ Real.rpow_nonneg u0.le _
  have e1 : e ≤ 1 := he ▸ Real.rpow_le_one_of_one_le_of_nonpos u1 (by linarith)
  have imG : ∀ x, (P.G₀ x x).im ≤ (P.ν₀ x).im + e := fun x => by
    have h := (Complex.abs_im_le_norm _).trans (hdiag x)
    rw [Complex.sub_im, ← he] at h
    linarith [(abs_le.1 h).2]
  have rowM : ∀ x, ∑ z, ‖Q x z‖ ≤ M := fun x => by
    have h1 : c.ym / 2 * ∑ z, ‖Q x z‖ ≤ 3 * c.Yp / 2 + 1 := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun z _ => ?_)
        ((rowy x).trans_le ((imG x).trans (add_le_add (y1 x).2 e1)))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (y1 z).1 (norm_nonneg _)
    have h2 : c.ym / 2 * (∑ z, ‖Q x z‖) * (2 / c.ym) = ∑ z, ‖Q x z‖ := by field_simp
    rw [hM, ← h2]
    exact mul_le_mul_of_nonneg_right h1 (div_nonneg two_pos.le y0.le)
  -- the scaled matrix
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 2 * e / c.ym := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ div_nonneg (mul_nonneg two_pos.le e0) y0.le
  have εy : ∀ x, (P.ν₀ x).im + e ≤ (1 + ε) * (P.ν₀ x).im := fun x => by
    have h1 : e ≤ ε * (P.ν₀ x).im := by
      calc e = ε * (c.ym / 2) := by rw [hε]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (y1 x).1 ε0
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = (1 + ε)⁻¹ := ⟨_, rfl⟩
  have k0 : 0 ≤ k := hk ▸ inv_nonneg.2 (by linarith)
  have k1 : k ≤ 1 := hk ▸ inv_le_one_of_one_le₀ (by linarith)
  have kε : 1 - k ≤ ε := by
    have h : k * (1 + ε) = 1 := hk ▸ inv_mul_cancel₀ (by linarith : (1 + ε) ≠ 0)
    nlinarith [mul_le_mul_of_nonneg_right k1 ε0]
  have mv : ∀ (v : Site l → ℂ) x, (((k : ℂ) • Q) *ᵥ v) x = (k : ℂ) * (Q *ᵥ v) x := fun v x => by
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have nk : ‖(k : ℂ)‖ = k := by rw [Complex.norm_real, Real.norm_of_nonneg k0]
  have gap : AnalyticGap ((k : ℂ) • Q) (P.q₀ + P.u ^ (-(c.κ + 1))) := fun v => by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hgap v)
    rw [mv, norm_mul, nk]
    exact pow_le_pow_left₀ (mul_nonneg k0 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) k1) 2
  -- the gap of the scaled matrix
  obtain ⟨w, hw⟩ : ∃ w, w = P.u ^ c.κ := ⟨_, rfl⟩
  have w1 : 1 ≤ w := hw ▸ Real.one_le_rpow u1 (by linarith)
  have w0 : 0 < w := by linarith
  have p1 : P.u ^ (-c.κ) = w⁻¹ := by rw [hw, Real.rpow_neg u0.le]
  have p2 : P.u ^ (-(c.κ + 1)) = (w * P.u)⁻¹ := by
    rw [hw, Real.rpow_neg u0.le, Real.rpow_add_one u0.ne']
  have p4 : P.u ^ (c.κ + 3) = w * P.u ^ 3 := by
    rw [hw, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_add_natCast u0.ne']
  have p3 : P.u ^ (-(c.κ + 3)) = (w * P.u ^ 3)⁻¹ := by rw [Real.rpow_neg u0.le, p4]
  have q0 : 0 ≤ P.q₀ + P.u ^ (-(c.κ + 1)) :=
    add_nonneg hP.host.gap_lt.1 (Real.rpow_nonneg u0.le _)
  have qgap : w⁻¹ / 2 ≤ 1 - (P.q₀ + P.u ^ (-(c.κ + 1))) := by
    have h1 := hP.host.gap_lt.2
    rw [p1] at h1
    have h2 : P.u ^ (-(c.κ + 1)) ≤ w⁻¹ / 2 := by
      rw [p2, mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ two_pos (by linarith)) (inv_nonneg.2 w0.le)
    linarith
  have hq1 : 0 < 1 - (P.q₀ + P.u ^ (-(c.κ + 1))) :=
    lt_of_lt_of_le (half_pos (inv_pos.2 w0)) qgap
  -- the maximum of `f` and the defect of the scaled matrix
  obtain ⟨x₁, -, hx₁⟩ :=
    Finset.exists_max_image Finset.univ (fun z => ‖f z‖) Finset.univ_nonempty
  have t0 : 0 ≤ t := (norm_nonneg _).trans (hf x)
  have hf1 : ∀ z, ‖f z - (((k : ℂ) • Q) *ᵥ f) z‖ ≤ t + ε * (M * ‖f x₁‖) := fun z => by
    have hQf : ‖(Q *ᵥ f) z‖ ≤ M * ‖f x₁‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ y, ‖Q z y * f y‖ ≤ ∑ y, ‖Q z y‖ * ‖f x₁‖ := Finset.sum_le_sum fun y _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hx₁ y (Finset.mem_univ y)) (norm_nonneg _)
        _ = (∑ y, ‖Q z y‖) * ‖f x₁‖ := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (rowM z) (norm_nonneg _)
    have split : f z - (((k : ℂ) • Q) *ᵥ f) z =
        (f z - (Q *ᵥ f) z) + ((1 - k : ℝ) : ℂ) * (Q *ᵥ f) z := by
      rw [mv]
      push_cast
      ring
    rw [split]
    refine (norm_add_le _ _).trans (add_le_add (hf z) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - k)]
    exact mul_le_mul kε hQf (norm_nonneg _) ε0
  have ybound : ∀ x z, (P.ν₀ x).im ≤ r * (P.ν₀ z).im := fun x z => by
    calc (P.ν₀ x).im ≤ 3 * c.Yp / 2 := (y1 x).2
      _ = r * (c.ym / 2) := by rw [hr]; field_simp
      _ ≤ r * (P.ν₀ z).im := mul_le_mul_of_nonneg_left (y1 z).1 r0.le
  have rowQ1 : ∀ x, ∑ z, ‖((k : ℂ) • Q) x z‖ * (P.ν₀ z).im ≤ (P.ν₀ x).im := fun x => by
    have scaled : ∑ z, ‖((k : ℂ) • Q) x z‖ * (P.ν₀ z).im = k * (P.G₀ x x).im := by
      rw [← rowy x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, nk, mul_assoc]
    rw [scaled]
    calc k * (P.G₀ x x).im ≤ k * ((1 + ε) * (P.ν₀ x).im) :=
          mul_le_mul_of_nonneg_left ((imG x).trans (εy x)) k0
      _ = (P.ν₀ x).im := by rw [hk, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  have main := restart_supInverse (Q := (k : ℂ) • Q) (y := fun z => (P.ν₀ z).im) ypos ybound rowQ1
    ⟨q0, by linarith⟩ gap hf1 x₁
  -- the constants
  have R1 : 3 * r * (1 + Real.log l) / (1 - (P.q₀ + P.u ^ (-(c.κ + 1)))) ≤ w * P.u ^ 2 := by
    rw [div_le_iff₀ hq1]
    have hlog : 1 + Real.log l ≤ (1 + c.Cl) * P.u := by
      have := hg.vol.1
      linarith
    calc 3 * r * (1 + Real.log l) ≤ 3 * r * ((1 + c.Cl) * P.u) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 6 * r * (1 + c.Cl) * (P.u / 2) := by ring
      _ ≤ P.u * (P.u / 2) := mul_le_mul_of_nonneg_right hur (by linarith)
      _ = w * P.u ^ 2 * (w⁻¹ / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left qgap (by positivity)
  have half : w * P.u ^ 2 * (ε * M) ≤ 1 / 2 := by
    have h1 : w * P.u ^ 2 * (ε * M) = 2 * M / c.ym / P.u := by
      rw [hε, he, p3]
      field_simp
    have h2 : 4 * M / c.ym = 2 * (2 * M / c.ym) := by ring
    rw [h1, div_le_iff₀ u0]
    linarith
  have step : ‖f x₁‖ ≤ w * P.u ^ 2 * (t + ε * (M * ‖f x₁‖)) :=
    main.trans (mul_le_mul_of_nonneg_right R1 (by positivity))
  have step2 : ‖f x₁‖ ≤ 2 * (w * P.u ^ 2 * t) := by
    have h := mul_le_mul_of_nonneg_right half (norm_nonneg (f x₁))
    linarith
  calc ‖f x‖ ≤ ‖f x₁‖ := hx₁ x (Finset.mem_univ x)
    _ ≤ 2 * (w * P.u ^ 2 * t) := step2
    _ ≤ P.u * (w * P.u ^ 2 * t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = P.u ^ (c.κ + 3) * t := by rw [p4]; ring

/-- The exact positive root near the trial field, §23.3 [sub:warm-lift-3]: the inverse Jacobian at
the trial point contracts on an inverse polynomial ball, by (23.13) [eq:G52]. -/
theorem lift_root (c : LiftPar) (hc : c.Ok) (D₆ : ℝ) (hD₆ : 0 < D₆) :
    LiftFor c fun _ l _ _ _ P => ∃ ν : Site l → ℂ,
      IsPositiveRoot (respHam' P.base P.X) (4 - P.d) (warmBeta P.u P.h) ν ∧
        (∀ x, ‖ν x - P.ν₀ x‖ ≤ P.u ^ (-D₆)) ∧
        ∀ x y, ‖(P.pen ν)⁻¹ x y - P.G₀ x y‖ ≤ P.u ^ (-D₆) := by
  have y0 := hc.center.1
  obtain ⟨Cs, hCs, hS⟩ := trial_supInverse c hc
  obtain ⟨Cd, -, hT⟩ := trial_decay c hc
  obtain ⟨K, hK, hrow⟩ := exact_row
  obtain ⟨C, hC⟩ : ∃ C, C = max Cd 1 := ⟨_, rfl⟩
  have C1 : 1 ≤ C := hC ▸ le_max_right _ _
  have CdC : Cd ≤ C := hC ▸ le_max_left _ _
  obtain ⟨D₄, hD⟩ : ∃ D, D = D₆ + 2 * Cs + 11 * C + 1 := ⟨_, rfl⟩
  obtain ⟨D, b₀, H⟩ := liftFor_and hS (liftFor_and hT (trial_diag c hc D₄ (by linarith)))
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ 1, fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) j
  have B1 : 1 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ (max (max 100 K) (8 / c.ym)), fun l l' _ _ P hu hP => ?_⟩
  have hu' := (le_max_right _ _).trans hu
  have hu100 : 100 ≤ P.u := (le_max_left _ _).trans ((le_max_left _ _).trans hu')
  have huK : K ≤ P.u := (le_max_right _ _).trans ((le_max_left _ _).trans hu')
  have huy : 8 / c.ym ≤ P.u := (le_max_right _ _).trans hu'
  obtain ⟨hsup, ⟨-, hdec⟩, hdiag⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  have u1 : 1 ≤ P.u := by linarith
  have u0 : 0 < P.u := by linarith
  have hg := hP.grid
  obtain ⟨hh, hhh', hh'1⟩ := hg.map.mesh
  have hh1 : P.h ≤ 1 := hhh'.trans hh'1
  have hl2 : 2 ≤ P.h * l := by
    have h1 : P.u ≤ P.u ^ 40 := le_self_pow₀ u1 (by norm_num)
    linarith [hg.side]
  have hsym := exact_base_sym hg hP.host (exact_tol hg (by linarith) B1)
  obtain ⟨-, -, hHs⟩ := exact_ham hsym P.X
  have hβ : 0 ≤ warmBeta P.u P.h := by
    unfold warmBeta
    positivity
  obtain ⟨hdet0, hG0⟩ := hdec P.ν₀ fun x => by
    rw [sub_self, norm_zero]
    linarith
  have hA0 := (exact_exp u1 hh.le CdC hG0).2
  have hrow0 := hrow l P.u P.h C _ hh hh1 hl2 u1 huK (by linarith) (exact_exp u1 hh.le CdC hG0).1
  -- the exact root of the pencil with the added diagonal
  obtain ⟨ν₁, hν₁⟩ : ∃ f : Site l → ℂ, f = fun x => P.G₀ x x := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ f : Site l → ℂ,
      f = fun x => (warmBeta P.u P.h : ℂ) * (ν₁ x - P.ν₀ x) := ⟨_, rfl⟩
  have e1 : fieldPencil (respHam' P.base P.X + diagonal U) (4 - P.d) (warmBeta P.u P.h) ν₁ =
      P.pen P.ν₀ := by
    rw [hUd]
    exact exact_shift _ _ _ _ _
  have e2 : (fieldPencil (respHam' P.base P.X + diagonal U) (4 - P.d) (warmBeta P.u P.h) ν₁)⁻¹ =
      P.G₀ := by
    rw [e1]
    simp only [LiftData.G₀]
  -- the constants of the contraction
  obtain ⟨a, ha⟩ : ∃ a, a = P.u ^ Cs := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = P.u ^ C := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = P.u ^ (-D₄) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = P.u ^ (-D₆) := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Real.one_le_rpow u1 hCs.le
  have A1 : 1 ≤ A := hA ▸ Real.one_le_rpow u1 (by linarith)
  have a0 : 0 < a := by linarith
  have A0 : 0 < A := by linarith
  have uA : P.u ≤ A := by
    have h := Real.rpow_le_rpow_of_exponent_le u1 C1
    rwa [Real.rpow_one, ← hA] at h
  have e0 : 0 ≤ e := he ▸ Real.rpow_nonneg u0.le _
  have s0 : 0 ≤ s := hs ▸ Real.rpow_nonneg u0.le _
  have s1 : s ≤ 1 := hs ▸ Real.rpow_le_one_of_one_le_of_nonpos u1 (by linarith)
  have key : a ^ 2 * A ^ 11 * P.u * e = s := by
    rw [ha, hA, he, hs, ← Real.rpow_mul_natCast u0.le, ← Real.rpow_mul_natCast u0.le,
      ← Real.rpow_add u0, ← Real.rpow_add_one u0.ne', ← Real.rpow_add u0]
    exact congrArg (fun z : ℝ => P.u ^ z) (by rw [hD]; push_cast; ring)
  have aA : 1 ≤ a * A ^ 4 := one_le_mul_of_one_le_of_one_le a1 (one_le_pow₀ A1)
  have small : A ^ 3 * e * (1 + 4 * a * A * A ^ 3) ^ 2 ≤ 1 / 4 := by
    have h2 : 1 + 4 * a * A * A ^ 3 ≤ 5 * (a * A ^ 4) := by
      have : 4 * a * A * A ^ 3 = 4 * (a * A ^ 4) := by ring
      linarith
    have h3 : 100 * (a ^ 2 * A ^ 11 * e) ≤ 1 := by
      have h4 : 100 * (a ^ 2 * A ^ 11 * e) ≤ P.u * (a ^ 2 * A ^ 11 * e) :=
        mul_le_mul_of_nonneg_right hu100 (by positivity)
      have h5 : P.u * (a ^ 2 * A ^ 11 * e) = s := by
        rw [← key]
        ring
      linarith
    calc A ^ 3 * e * (1 + 4 * a * A * A ^ 3) ^ 2 ≤ A ^ 3 * e * (5 * (a * A ^ 4)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) (by positivity)
      _ = 25 * (a ^ 2 * A ^ 11 * e) := by ring
      _ ≤ 1 / 4 := by linarith
  have hsymm : ∀ x y, (respHam' P.base P.X + diagonal U) x y =
      (respHam' P.base P.X + diagonal U) y x := fun x y => by
    rw [Matrix.add_apply, Matrix.add_apply, hHs x y]
    by_cases hxy : x = y
    · rw [hxy]
    · rw [diagonal_apply_ne _ hxy, diagonal_apply_ne _ (Ne.symm hxy)]
  have hdiag1 : ∀ y, ‖ν₁ y - P.ν₀ y‖ ≤ e := fun y => by
    rw [hν₁, he]
    exact hdiag y
  have nU : ∀ y, ‖-U y‖ ≤ warmBeta P.u P.h * e := fun y => by
    rw [norm_neg, hUd]
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (hdiag1 y) hβ
  have hrowA : ∀ x, warmBeta P.u P.h * ∑ y, ‖P.G₀ x y‖ ≤ A ^ 3 := fun x => by
    rw [hA]
    exact hrow0 x
  have hrowU : ∀ x, ∑ y, ‖P.G₀ x y‖ * ‖-U y‖ ≤ A ^ 3 * e := fun x => by
    calc ∑ y, ‖P.G₀ x y‖ * ‖-U y‖ ≤ ∑ y, ‖P.G₀ x y‖ * (warmBeta P.u P.h * e) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (nU y) (norm_nonneg _)
      _ = (warmBeta P.u P.h * ∑ y, ‖P.G₀ x y‖) * e := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ A ^ 3 * e := mul_le_mul_of_nonneg_right (hrowA x) e0
  obtain ⟨ν, ⟨h1, h2, h3⟩, -⟩ := restart_rootCore (H := respHam' P.base P.X + diagonal U)
    (E := 4 - P.d) (β := warmBeta P.u P.h) (ν := ν₁) (U := fun x => -U x) (R := a) (A := A)
    (σU := A ^ 3 * e) (σβ := A ^ 3) hsymm hβ a0.le (by rw [e1]; exact hdet0)
    (fun x => by rw [e2, hν₁])
    (fun f t hf => by
      rw [e2] at hf
      rw [ha]
      exact hsup f t hf)
    (fun x y => by
      rw [e2, hA]
      exact hA0 x y)
    (fun x => by
      rw [e2]
      exact hrowU x)
    (fun x => by
      rw [e2]
      exact hrowA x)
    small
  have eH : respHam' P.base P.X + diagonal U + diagonal (fun x => -U x) =
      respHam' P.base P.X := by
    rw [add_assoc, diagonal_add]
    simp
  rw [eH] at h2 h3
  -- the three conclusions
  have fieldle : 4 * a * A * (A ^ 3 * e) + e ≤ s / A ^ 7 := by
    rw [le_div_iff₀ (by positivity)]
    have h4 : (4 * a * A * (A ^ 3 * e) + e) * A ^ 7 = (4 * (a * A ^ 4) + 1) * (e * A ^ 7) := by
      ring
    rw [h4, ← key]
    calc (4 * (a * A ^ 4) + 1) * (e * A ^ 7) ≤ (5 * (a * A ^ 4)) * (e * A ^ 7) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 5 * (a * A ^ 11 * e) := by ring
      _ ≤ P.u * (a * (a * A ^ 11 * e)) :=
          mul_le_mul (by linarith) (le_mul_of_one_le_left (by positivity) a1) (by positivity) u0.le
      _ = a ^ 2 * A ^ 11 * P.u * e := by ring
  have near : ∀ x, ‖ν x - P.ν₀ x‖ ≤ s / A ^ 7 := fun x => by
    have t1 := norm_sub_le_norm_sub_add_norm_sub (ν x) (ν₁ x) (P.ν₀ x)
    linarith [h1 x, hdiag1 x]
  have δs : s / A ^ 7 ≤ s := div_le_self s0 (one_le_pow₀ A1)
  have δy : s / A ^ 7 ≤ c.ym / 8 := by
    have h4 : s / A ^ 7 ≤ 1 / A :=
      div_le_div₀ zero_le_one s1 A0 (le_self_pow₀ A1 (by norm_num))
    have h5 : 1 / A ≤ c.ym / 8 := by
      rw [div_le_iff₀ A0]
      rw [div_le_iff₀ y0] at huy
      have := mul_le_mul_of_nonneg_right uA y0.le
      linarith
    exact h4.trans h5
  refine ⟨ν, ⟨h2, h3, fun x => ?_⟩, fun x => (near x).trans (δs.trans_eq hs), fun x y => ?_⟩
  · have i1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans ((near x).trans δy))).1
    rw [Complex.sub_im] at i1
    linarith [(exact_center hc hP.host x).1]
  · obtain ⟨hdetν, hGν⟩ := hdec ν fun x => (near x).trans δy
    have row := hrow l P.u P.h C _ hh hh1 hl2 u1 huK (by linarith) (exact_exp u1 hh.le CdC hGν).1 x
    rw [← hA] at row
    unfold LiftData.G₀ LiftData.pen
    rw [exact_resolvent _ _ _ _ _ hdetν hdet0]
    have δ0 : 0 ≤ s / A ^ 7 := div_nonneg s0 (by positivity)
    calc _ ≤ ∑ z, ‖(P.pen ν)⁻¹ x z‖ * (warmBeta P.u P.h * (s / A ^ 7)) * A := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (near z) hβ) (norm_nonneg _)) ?_ (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (mul_nonneg hβ δ0))
          rw [hA]
          exact hA0 z y
      _ = (warmBeta P.u P.h * ∑ z, ‖(P.pen ν)⁻¹ x z‖) * (s / A ^ 7 * A) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ A ^ 3 * (s / A ^ 7 * A) := mul_le_mul_of_nonneg_right row (mul_nonneg δ0 A0.le)
      _ = s / A ^ 3 := by field_simp
      _ ≤ P.u ^ (-D₆) := hs ▸ div_le_self s0 (one_le_pow₀ A1)

/-- The output on the physical grid at every requested accuracy `D₆`, §23.3 [sub:warm-lift-3]:
(23.4) [eq:G43], (23.5) [eq:G44] and (23.14) [eq:G53] for the exact inverses. -/
theorem lift_exact (c : LiftPar) (hc : c.Ok) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ D₆ : ℝ, 0 < D₆ →
    LiftFor c fun _ _ _ _ _ P => LiftOut P C₀ D₆ := by
  obtain ⟨Cd, hCd, hT⟩ := trial_decay c hc
  refine ⟨Cd, hCd, fun D₆ hD₆ => ?_⟩
  have κ1 := hc.power
  have y0 := hc.center.1
  obtain ⟨D₅, h5⟩ : ∃ D, D = max D₆ (c.κ + 1) := ⟨_, rfl⟩
  have D56 : D₆ ≤ D₅ := h5 ▸ le_max_left _ _
  have D5κ : c.κ + 1 ≤ D₅ := h5 ▸ le_max_right _ _
  obtain ⟨Dg, -, hschur⟩ := gap_schur c hc Cd D₅ hCd (by linarith)
  obtain ⟨Di, hi⟩ : ∃ D, D = max D₆ Dg + 1 := ⟨_, rfl⟩
  have Di6 : D₆ + 1 ≤ Di := by linarith [le_max_left D₆ Dg]
  have Dig : Dg + 1 ≤ Di := by linarith [le_max_right D₆ Dg]
  have Di0 : 0 < Di := by linarith
  obtain ⟨D, b₀, H⟩ := liftFor_and hschur (liftFor_and hT
    (liftFor_and (lift_root c hc Di Di0) (trial_compare c hc Di Di0)))
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ 1, fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) j
  have B1 : 1 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ (max 16 (8 / c.ym)), fun l l' _ _ P hu hP => ?_⟩
  have hu' := (le_max_right _ _).trans hu
  have hu16 : 16 ≤ P.u := (le_max_left _ _).trans hu'
  have huy : 8 / c.ym ≤ P.u := (le_max_right _ _).trans hu'
  have u1 : 1 ≤ P.u := by linarith
  have u0 : 0 < P.u := by linarith
  obtain ⟨hS, ⟨hG', hdec⟩, ⟨ν, hroot, hfield, hentry⟩, hcmp⟩ :=
    H l l' P ((le_max_left _ _).trans hu) hP
  have one : ∀ s : ℝ, s + 1 ≤ Di → P.u ^ (-Di) ≤ P.u ^ (-s) := fun s hs =>
    Real.rpow_le_rpow_of_exponent_le u1 (by linarith)
  have two : ∀ s : ℝ, s + 1 ≤ Di → P.u ^ (-Di) + P.u ^ (-Di) ≤ P.u ^ (-s) := fun s hs => by
    have h1 : P.u ^ (-Di) ≤ P.u ^ (-s + -1) :=
      Real.rpow_le_rpow_of_exponent_le u1 (by linarith)
    rw [Real.rpow_add u0, Real.rpow_neg_one] at h1
    have h2 : P.u⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg u0.le (-s))
    linarith
  have near : ∀ x, ‖ν x - P.ν₀ x‖ ≤ c.ym / 8 := fun x => by
    have h1 := inv_anti₀ (div_pos (by norm_num) y0) huy
    rw [inv_div, ← Real.rpow_neg_one] at h1
    exact (hfield x).trans
      ((Real.rpow_le_rpow_of_exponent_le u1 (show -Di ≤ -1 by linarith)).trans h1)
  obtain ⟨-, hGν⟩ := hdec ν near
  have close : ∀ s : ℝ, s + 1 ≤ Di →
      EntryClose P.h P.δ (P.u ^ (-s)) P.c P.a₀ (P.pen ν)⁻¹ P.pen'⁻¹ := fun s hs =>
    exact_close hcmp hentry (two s hs)
  -- the gap at the exact root
  have q0 := hP.host.gap_lt.1
  have hop : OpNormLe (analyticQ (P.pen ν)⁻¹ (warmBeta P.u P.h)) (P.q₀ + P.u ^ (-D₅)) := by
    have h := exact_gap_add q0 (Real.rpow_nonneg u0.le (-D₅))
      (liftJ_norm hP.grid.map.onto hP.host.gap) (hS (P.pen ν)⁻¹ P.pen'⁻¹ hGν hG' (close Dg Dig))
    rwa [add_sub_cancel] at h
  have q1 : P.q₀ + P.u ^ (-D₅) < 1 := by
    have h1 : P.u ^ (-D₅) < P.u ^ (-c.κ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    linarith [hP.host.gap_lt.2]
  -- the state at the native time
  have hsym := exact_base_sym hP.grid hP.host (exact_tol hP.grid hu16 B1)
  have hrem : remVar (1 / P.u) (liftTime P.u P.h) = warmBeta P.u P.h :=
    (point_scale (l := l) u1 hP.grid.map.mesh.1).2.1.symm
  have hgap : IsGappedRoot (respHam' P.base P.X) (4 - P.d)
      (remVar (1 / P.u) (liftTime P.u P.h)) (P.q₀ + P.u ^ (-D₅)) ν := by
    rw [hrem]
    exact ⟨hroot, add_nonneg q0 (Real.rpow_nonneg u0.le _), q1, hop⟩
  obtain ⟨hmem, hfld⟩ := rootField_eq' (p := (P.X, liftTime P.u P.h)) hsym hgap (one_div_pos.2 u0)
  obtain ⟨hν, hG, hβ⟩ := exact_state P hfld hrem
  have hG1 := (point_host hc u1 hP.grid hP.host).2.2.2.1
  refine ⟨hmem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hν]
    exact fun x => (hfield x).trans (one D₆ Di6)
  · rw [hG]
    exact fun x y => (hentry x y).trans (one D₆ Di6)
  · rw [hG, hG1]
    exact close D₆ Di6
  · rw [hG]
    exact hGν
  · rw [hG1]
    exact hG'
  · rw [hG, hβ]
    exact exact_gap_mono hop (add_nonneg q0 (Real.rpow_nonneg u0.le _))
      (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le u1 (neg_le_neg D56)))

end AndersonEdge
