module

public import AndersonEdge.Lift.Couple
public import AndersonEdge.Lift.FreeOff
public import AndersonEdge.Lift.Group
public import AndersonEdge.Lift.Quad
public import AndersonEdge.Lift.Repeat
public import AndersonEdge.Restart.Inverse

/-!
# The comparison at corresponding representatives

§23.2 [sub:warm-lift-2]: the change of an entry under a small form, the deterministic chain (23.7)
[eq:G46], (23.8) [eq:G47], (23.9) [eq:G48], (23.10) [eq:G49], and the comparison (23.4) [eq:G43] of
the grouped pencils at the representatives.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### The change of an entry under a small form -/

/-- Conjugation keeps `‖·‖₁` of §22.1 [sub:restart-1]. -/
private lemma reps_h1_star {l : ℕ} [NeZero l] (h : ℝ) (f : Site l → ℂ) :
    Annular.h1Sq h (fun x => star (f x)) = Annular.h1Sq h f := by
  simp only [Annular.h1Sq, gridEnergy, ← star_sub, norm_star]

/-- The real part of the spectral term `h²(iH − a)` of §23.2 [sub:warm-lift-2]. -/
private lemma reps_re {l : ℕ} (h H a : ℝ) (z : Site l) : (stdHt h H a z).re = h ^ 2 * -a := by
  rw [stdHt, Complex.re_ofReal_mul]
  simp

/-- The imaginary part of the spectral term `h²(iH − a)` of §23.2 [sub:warm-lift-2]. -/
private lemma reps_im {l : ℕ} (h H a : ℝ) (z : Site l) : (stdHt h H a z).im = h ^ 2 * H := by
  rw [stdHt, Complex.im_ofReal_mul]
  simp

/-- The pencils of §23.2 [sub:warm-lift-2] are invertible at every positive height. -/
private lemma reps_det {l : ℕ} [NeZero l] {h H : ℝ} (hh : 0 < h) (hH : 0 < H) (a : ℝ)
    (Z : Site l → ℝ) : IsUnit (fieldPencil (respHam Z) 4 1 (stdHt h H a)).det :=
  isUnit_iff_ne_zero.2 (root_det_ne_zero (Anderson2D.hopping_isHermitian.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x))))
    one_pos fun x => by rw [reps_im]; positivity)

/-- The difference of two pencils of §23.2 [sub:warm-lift-2] is the difference of the potentials
with their scalars. -/
private lemma reps_pencil_sub {l : ℕ} [NeZero l] (h H a a₁ : ℝ) (Z Z₁ : Site l → ℝ) :
    fieldPencil (respHam Z₁) 4 1 (stdHt h H a₁) - fieldPencil (respHam Z) 4 1 (stdHt h H a) =
      diagonal fun x => ((Z₁ x + h ^ 2 * a₁ - (Z x + h ^ 2 * a) : ℝ) : ℂ) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [fieldPencil, respHam, stdHt, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply_eq, diagonal_apply_eq, smul_eq_mul]
    push_cast
    ring
  · simp [fieldPencil, respHam, hxy]

/-- The inverse identity after (23.9) [eq:G48]: if two potentials with their scalars differ by a
form of norm `ε` on `H¹` and `CKε ≤ 1`, then every entry changes by at most `CK²uε`. -/
theorem form_change_entry : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (u h K H a a₁ ε : ℝ)
    (Z Z₁ : Site l → ℝ), RestartScale l u h 4 → 1 ≤ K → 1 ≤ H → |a| ≤ 2 → |a₁| ≤ 2 → 0 ≤ ε →
    C * K * ε ≤ 1 → PotForm (K * h ^ 2) Z →
    FormOn h Finset.univ (fun x => Z₁ x + h ^ 2 * a₁ - (Z x + h ^ 2 * a)) ε → ∀ x y : Site l,
      ‖unitG 4 (stdHt h H a₁) Z₁ x y - unitG 4 (stdHt h H a) Z x y‖ ≤ C * K ^ 2 * u * ε := by
  obtain ⟨C₀, hC₀, Hcol⟩ := restart_columns
  obtain ⟨C₁, hC₁, Hinv⟩ := restart_inverse
  obtain ⟨C₂, hC₂, Hpt⟩ := restart_point_le
  obtain ⟨m, hm⟩ : ∃ m, m = Real.sqrt C₂ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ Real.sqrt_nonneg _
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + 10 * C₁ + 50 * (C₀ * C₁ * m) := ⟨_, rfl⟩
  have hCm : 0 ≤ C₀ * C₁ * m := by positivity
  refine ⟨C, by linarith, ?_⟩
  intro l _ u h K H a a₁ ε Z Z₁ hs hK hH ha ha₁ hε hCε hZ hV x y
  have hh := hs.mesh.1
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have hu0 : 0 < u := by linarith [hs.size]
  have hK0 : 0 < K := by linarith
  have hH0 : 0 < H := by linarith
  have hre : ∀ z : Site l, |(stdHt h H a z).re| ≤ 2 * h ^ 2 := fun z => by
    rw [reps_re, abs_mul, abs_neg, abs_of_pos hh2]
    linarith [mul_le_mul_of_nonneg_left ha hh2.le]
  have him : ∀ z : Site l, H * h ^ 2 ≤ (stdHt h H a z).im := fun z => by
    rw [reps_im, mul_comm]
  have hfac : 1 + (1 + K + 2) / H ≤ 5 * K := by
    have : (1 + K + 2) / H ≤ 1 + K + 2 := div_le_self (by linarith) hH
    linarith
  obtain ⟨V, hVd⟩ : ∃ V : Site l → ℝ, V = fun x => Z₁ x + h ^ 2 * a₁ - (Z x + h ^ 2 * a) :=
    ⟨_, rfl⟩
  rw [← hVd] at hV
  have hdet := reps_det hh hH0 a Z
  have hdet₁ := reps_det hh hH0 a₁ Z₁
  have hsub : fieldPencil (respHam Z₁) 4 1 (stdHt h H a₁) - fieldPencil (respHam Z) 4 1
      (stdHt h H a) = diagonal fun x => ((V x : ℝ) : ℂ) := by
    rw [reps_pencil_sub, hVd]
  -- the column of the second inverse
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℂ, g = fun z => unitG 4 (stdHt h H a₁) Z₁ z y := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Real.sqrt (Annular.h1Sq h g) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ Real.sqrt_nonneg _
  have hPg : fieldPencil (respHam Z₁) 4 1 (stdHt h H a₁) *ᵥ g = Pi.single y 1 := by
    have e : g = (fieldPencil (respHam Z₁) 4 1 (stdHt h H a₁))⁻¹ *ᵥ Pi.single y 1 := by
      rw [mulVec_single_one, hg]
      rfl
    rw [e, mulVec_mulVec, mul_nonsing_inv _ hdet₁, one_mulVec]
  have hpair : ∀ f : Site l → ℂ, star f ⬝ᵥ ((diagonal fun x => ((V x : ℝ) : ℂ)) *ᵥ g) =
      ∑ x ∈ Finset.univ, star (f x) * ((V x : ℝ) : ℂ) * g x := fun f => by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, mul_assoc]
  have hdual : ∀ f : Site l → ℂ,
      ‖star f ⬝ᵥ (fieldPencil (respHam Z) 4 1 (stdHt h H a) *ᵥ g)‖ ≤
        (m * Real.sqrt u + ε * n) * Real.sqrt (Annular.h1Sq h f) := fun f => by
    have e : fieldPencil (respHam Z) 4 1 (stdHt h H a) *ᵥ g =
        Pi.single y 1 - (diagonal fun x => ((V x : ℝ) : ℂ)) *ᵥ g := by
      rw [← hsub, sub_mulVec, hPg, sub_sub_cancel]
    rw [e, dotProduct_sub, dotProduct_single, mul_one, Pi.star_apply, hpair]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hV f g
    have h2 : ‖f y‖ ≤ m * Real.sqrt u * Real.sqrt (Annular.h1Sq h f) := by
      rw [hm, ← Real.sqrt_mul hC₂.le, ← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le
        ((Hpt l h hh hs.mesh.2 (by linarith [hs.side]) f y).2 u 4 hs)
    rw [norm_star]
    rw [← hn] at h1
    linarith
  have hboot := Hinv l u h 4 K 2 H _ Z (stdHt h H a) hs hK0.le two_pos.le hH0 hZ hre him g hdual
  rw [← hn] at hboot
  have hsu := Real.sqrt_nonneg u
  have hA0 : 0 ≤ m * Real.sqrt u + ε * n := by positivity
  have hng : n ≤ 10 * C₁ * K * m * Real.sqrt u := by
    have h1 : n ≤ C₁ * (5 * K) * (m * Real.sqrt u + ε * n) := hboot.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC₁.le) hA0)
    have h2 : 10 * C₁ * K * ε ≤ 1 := by
      refine le_trans ?_ hCε
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK0.le) hε
      rw [hC]
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hn0
    linarith
  -- the row of the first inverse
  have hrow : Real.sqrt (Annular.h1Sq h fun z => star (unitG 4 (stdHt h H a) Z x z)) ≤
      C₀ * (5 * K) * Real.sqrt u := by
    have e : (fun z => unitG 4 (stdHt h H a) Z x z) = fun z => unitG 4 (stdHt h H a) Z z x :=
      funext fun z => unitG_symm _ _ _ _ _
    rw [reps_h1_star h fun z => unitG 4 (stdHt h H a) Z x z, e]
    refine ((Hcol l u h 4 K 2 H Z (stdHt h H a) hs hK0.le two_pos.le hH0 hZ hre him).2 x x).1.trans
      ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC₀.le) hsu
  -- the resolvent identity
  have hres : unitG 4 (stdHt h H a₁) Z₁ - unitG 4 (stdHt h H a) Z =
      -(unitG 4 (stdHt h H a) Z * (diagonal fun x => ((V x : ℝ) : ℂ)) *
        unitG 4 (stdHt h H a₁) Z₁) := by
    unfold unitG
    rw [← hsub, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hdet, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hdet₁, Matrix.mul_one]
    abel
  have hent := congrFun (congrFun hres x) y
  rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at hent
  have hsum : ∑ z, (unitG 4 (stdHt h H a) Z * diagonal fun x => ((V x : ℝ) : ℂ)) x z *
      unitG 4 (stdHt h H a₁) Z₁ z y = ∑ z ∈ Finset.univ,
        star (star (unitG 4 (stdHt h H a) Z x z)) * ((V z : ℝ) : ℂ) * g z := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_diagonal, star_star, hg]
  rw [hent, hsum, norm_neg]
  refine (hV (fun z => star (unitG 4 (stdHt h H a) Z x z)) g).trans ?_
  rw [← hn]
  have h4 := mul_le_mul hrow hng hn0 (by positivity)
  refine (mul_le_mul_of_nonneg_left h4 hε).trans ?_
  have e : ε * (C₀ * (5 * K) * Real.sqrt u * (10 * C₁ * K * m * Real.sqrt u)) =
      50 * (C₀ * C₁ * m) * (K ^ 2 * u * ε) := by
    have := Real.mul_self_sqrt hu0.le
    linear_combination 50 * (C₀ * C₁ * m) * K ^ 2 * ε * this
  rw [e, show C * K ^ 2 * u * ε = C * (K ^ 2 * u * ε) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [hC]
  linarith

/-! ### The rows of the inverse on the representatives -/

/-- A cell of the partition of §22.1 [sub:restart-1] of side `n` has at least `n²/16` sites. -/
private lemma reps_cell_low {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (y : Site l) :
    n ^ 2 / 16 ≤ ((Finset.univ.filter fun z => cg.cell z = cg.cell y).card : ℝ) := by
  have hn := hs.side.1
  obtain ⟨N, hN⟩ : ∃ N, N = (Finset.univ.filter fun z => cg.cell z = cg.cell y).card := ⟨_, rfl⟩
  have h1 : (1 : ℝ) ≤ N := by
    have : 0 < N := hN ▸ Finset.card_pos.2 ⟨y, by simp⟩
    exact_mod_cast this
  rw [← hN]
  rcases le_or_gt n 4 with h4 | h4
  · nlinarith
  · have h2 := (sampling_cell_sum hs y (fun _ => 1) (S := 1) (ω := 0) (by simp) (by simp)).1
    rw [Finset.sum_const, nsmul_eq_mul, ← hN] at h2
    have h3 : ‖((N : ℝ) - n ^ 2 : ℝ)‖ ≤ 3 * n := by
      rw [← Complex.norm_real]
      push_cast
      simpa using h2
    have := (abs_le.1 h3).1
    nlinarith

/-- The packing of the representatives, §23.2 [sub:warm-lift-2]: at most `C(r + 1)²δ^{−2}` of them
lie within the scaled distance `r` of a site. -/
private lemma reps_count : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h n r : ℝ) (cg : CellGrid l)
    (o : Site l → Site l), 0 < h → 0 ≤ r → CellSampling cg o n → h * n ≤ 1 → ∀ x : Site l,
      ((Finset.univ.filter fun y => o y = y ∧ h * torusDist x y ≤ r).card : ℝ) ≤
        C * (h * n)⁻¹ ^ 2 * (r + 1) ^ 2 := by
  obtain ⟨C, hC, Hn⟩ := sampling_near
  refine ⟨16 * C, by positivity, ?_⟩
  intro l _ h n r cg o hh hr hs hhn x
  have hn0 : 0 < n := by linarith [hs.side.1]
  obtain ⟨A, hA⟩ : ∃ A, A = Finset.univ.filter fun y => o y = y ∧ h * torusDist x y ≤ r := ⟨_, rfl⟩
  have hmem : ∀ y ∈ A, o y = y ∧ h * torusDist x y ≤ r := fun y hy => by
    rw [hA] at hy
    exact (Finset.mem_filter.1 hy).2
  obtain ⟨N, hN⟩ : ∃ N : Finset (Site l), N = Finset.univ.filter fun z =>
    ∃ y, cg.cell y = cg.cell z ∧ h * torusDist y x ≤ r := ⟨_, rfl⟩
  have hsub : ∀ z, o z ∈ A → z ∈ N := fun z hz => by
    rw [hN]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, o z, hs.rep_mem z, ?_⟩
    have e : torusDist (o z) x = torusDist x (o z) := by
      simp only [torusDist, cyclicDist, min_comm]
    rw [e]
    exact (hmem _ hz).2
  -- the cells of the representatives are disjoint
  have h1 : (A.card : ℝ) * (n ^ 2 / 16) ≤ (N.card : ℝ) := by
    have h2 : ∑ y ∈ A, (N.filter fun z => o z = y).card ≤ N.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := N) (p := fun z => o z ∈ A)]
      refine le_trans (le_of_eq ?_) (Nat.le_add_right _ _)
      have hmaps : Set.MapsTo o (N.filter fun z => o z ∈ A) A := fun z hz =>
        Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun y hy => congrArg Finset.card ?_
      ext z
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨⟨h3, h4 ▸ hy⟩, h4⟩
      · rintro ⟨⟨h3, -⟩, h4⟩
        exact ⟨h3, h4⟩
    refine le_trans ?_ (Nat.cast_le.2 h2)
    rw [Nat.cast_sum, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun y hy => (reps_cell_low hs y).trans ?_
    refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
    have h3 : o z = y := (hs.rep_const z y (Finset.mem_filter.1 hz).2).trans (hmem y hy).1
    exact Finset.mem_filter.2 ⟨hsub z (h3 ▸ hy), h3⟩
  have h2 := Hn l h n r cg o hh hr hs x
  rw [← hN] at h2
  have h3 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans h2
  have h4 : C * (r + h * n) ^ 2 ≤ C * (r + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hC.le
  have e1 : 16 * C * (h * n)⁻¹ ^ 2 * (r + 1) ^ 2 = 16 * (C * (r + 1) ^ 2) / (h * n) ^ 2 := by
    field_simp
  rw [← hA, e1, le_div_iff₀ (by positivity)]
  linarith

/-- An exponential sum over points whose number within `t` is at most `D(t + 1)²`, the
packing step for the rows after (23.8) [eq:G47]. -/
private lemma reps_exp_sum {ι : Type*} (A : Finset ι) (r : ι → ℝ) {D s : ℝ}
    (hr : ∀ y ∈ A, 0 ≤ r y) (hs : 0 < s) (hs1 : s ≤ 1) (hD : 0 ≤ D)
    (hc : ∀ t : ℝ, 0 ≤ t → ((A.filter fun y => r y ≤ t).card : ℝ) ≤ D * (t + 1) ^ 2) :
    ∑ y ∈ A, Real.exp (-(s * r y)) ≤ 200 * D / s ^ 3 := by
  classical
  have hq1 : Real.exp (-(s / 2)) ≤ 1 - s / 4 := by
    have h3 := Real.add_one_le_exp (s / 2)
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) h3).trans ?_
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(s / 2)) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  rw [← hq] at hq1
  have hlt : q < 1 := by linarith
  -- the number of points in one shell
  have hshell : ∀ j : ℕ, ((A.filter fun y => ⌊r y⌋₊ = j).card : ℝ) * Real.exp (-(s * j)) ≤
      48 * D / s ^ 2 * q ^ j := fun j => by
    have h1 : ((A.filter fun y => ⌊r y⌋₊ = j).card : ℝ) ≤ D * ((j : ℝ) + 2) ^ 2 := by
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_))
        ((hc ((j : ℝ) + 1) (by positivity)).trans_eq (by ring))
      obtain ⟨hyA, hyj⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨hyA, by rw [← hyj]; exact (Nat.lt_floor_add_one _).le⟩
    obtain ⟨v, hv⟩ : ∃ v, v = s * ((j : ℝ) + 2) / 2 := ⟨_, rfl⟩
    have hv0 : 0 ≤ v := by rw [hv]; positivity
    have h2 : v ^ 2 ≤ 2 * Real.exp v := by
      have := Real.quadratic_le_exp_of_nonneg hv0
      linarith
    have h3 : ((j : ℝ) + 2) ^ 2 ≤ 8 / s ^ 2 * Real.exp v := by
      have e : ((j : ℝ) + 2) ^ 2 = 4 / s ^ 2 * v ^ 2 := by rw [hv]; field_simp; ring
      rw [e]
      calc 4 / s ^ 2 * v ^ 2 ≤ 4 / s ^ 2 * (2 * Real.exp v) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have h4 : Real.exp v * Real.exp (-(s * j)) ≤ 6 * q ^ j := by
      rw [hq, ← Real.exp_natCast_mul, ← Real.exp_add]
      have e : v + -(s * j) = s + (j : ℝ) * -(s / 2) := by rw [hv]; ring
      rw [e, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact (Real.exp_le_exp.2 hs1).trans (by linarith [Real.exp_one_lt_d9])
    calc _ ≤ D * (8 / s ^ 2 * Real.exp v) * Real.exp (-(s * j)) :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h3 hD))
            (Real.exp_pos _).le
      _ = 8 * D / s ^ 2 * (Real.exp v * Real.exp (-(s * j))) := by ring
      _ ≤ 8 * D / s ^ 2 * (6 * q ^ j) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = A.image fun y => ⌊r y⌋₊ := ⟨_, rfl⟩
  have hsum : ∑ y ∈ A, Real.exp (-(s * r y)) ≤ ∑ j ∈ J, 48 * D / s ^ 2 * q ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := J) (g := fun y => ⌊r y⌋₊)
      fun y hy => hJ ▸ Finset.mem_image_of_mem _ hy]
    refine Finset.sum_le_sum fun j _ => le_trans ?_ (hshell j)
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
    obtain ⟨hyA, hyj⟩ := Finset.mem_filter.1 hy
    have h3 : (j : ℝ) ≤ r y := hyj ▸ Nat.floor_le (hr y hyA)
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h3 hs.le))
  have hgeo : ∑ j ∈ J, q ^ j ≤ 4 / s := by
    refine ((summable_geometric_of_lt_one hq0.le hlt).sum_le_tsum J fun j _ => by
      positivity).trans ?_
    rw [tsum_geometric_of_lt_one hq0.le hlt]
    exact (inv_anti₀ (by positivity : 0 < s / 4) (by linarith)).trans_eq (inv_div _ _)
  rw [← Finset.mul_sum] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_left hgeo (by positivity)).trans ?_)
  have e : 48 * D / s ^ 2 * (4 / s) = 192 * D / s ^ 3 := by field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The rows of `R(K, W)` after (23.8) [eq:G47], by (23.5) [eq:G44] and packing: at most
`u^{C₀}δ^{−2}` on the representatives, with `C₀` absolute. -/
private lemma reps_row : ∃ C₀ u₀ : ℝ, 0 < C₀ ∧ ∀ (l : ℕ) [NeZero l] (u h n H a : ℝ)
    (cg : CellGrid l) (o : Site l → Site l) (Z : Site l → ℝ), u₀ ≤ u → RestartScale l u h 4 →
    CellSampling cg o n → h * n ≤ 1 → 1 ≤ H → 0 ≤ a → a ≤ 1 → PotForm (u ^ 6 * h ^ 2) Z →
    ∀ x : Site l, ∑ y with o y = y, ‖unitG 4 (stdHt h H a) Z x y‖ ≤ u ^ C₀ * (h * n)⁻¹ ^ 2 := by
  obtain ⟨C, hC, Hd⟩ := restart_decay
  obtain ⟨Cs, hCs, Hc⟩ := reps_count
  refine ⟨28 * C + 1, 200 * Cs * Real.exp (4 * C), by positivity, ?_⟩
  intro l _ u h n H a cg o Z hu hs hcs hhn hH ha0 ha1 hZ x
  have hu1 := hs.size
  have hu0 : 0 < u := by linarith
  have hh := hs.mesh.1
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have hn0 : 0 < n := by linarith [hcs.side.1]
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  obtain ⟨β, hβ⟩ : ∃ β, β = C * (1 + 7 * Real.log u) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hE := (Hd l u h 4 (u ^ 6) 1 1 Z (stdHt h H a) hs (one_le_pow₀ hu1) le_rfl one_pos le_rfl hZ
    (fun z => by
      rw [reps_re, abs_mul, abs_neg, abs_of_nonneg ha0, abs_of_pos hh2, one_mul]
      exact mul_le_of_le_one_right hh2.le ha1)
    (fun z => by
      rw [reps_im, one_mul]
      exact le_mul_of_one_le_right hh2.le hH)).2
  have hb : C * (1 + Real.log u + Real.log (u ^ 6) + Real.log 1 + Real.log (1 / 1)) = β := by
    rw [div_one, Real.log_one, Real.log_pow, hβ]
    push_cast
    ring
  rw [hb] at hE
  obtain ⟨s, hs'⟩ : ∃ s, s = Real.exp (-β) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs' ▸ Real.exp_pos _
  have hs1 : s ≤ 1 := hs' ▸ Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : Finset (Site l), A = Finset.univ.filter fun y => o y = y := ⟨_, rfl⟩
  rw [← hA]
  have hsum := reps_exp_sum A (fun y => h * torusDist x y) (D := Cs * (h * n)⁻¹ ^ 2) (s := s)
    (fun y _ => by positivity) hs0 hs1 (by positivity) fun t ht => by
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_))
        (Hc l h n t cg o hh ht hcs hhn x)
      obtain ⟨hyA, hyt⟩ := Finset.mem_filter.1 hy
      rw [hA] at hyA
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hyA).2, hyt⟩
  have h1 : ∑ y ∈ A, ‖unitG 4 (stdHt h H a) Z x y‖ ≤
      Real.exp β * ∑ y ∈ A, Real.exp (-(s * (h * torusDist x y))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => hs' ▸ hE x y
  refine h1.trans ((mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans ?_)
  have e1 : Real.exp β * (200 * (Cs * (h * n)⁻¹ ^ 2) / s ^ 3) =
      200 * Cs * Real.exp (4 * β) * (h * n)⁻¹ ^ 2 := by
    have e2 : Real.exp (4 * β) * s ^ 3 = Real.exp β := by
      rw [hs', ← Real.exp_natCast_mul, ← Real.exp_add]
      push_cast
      ring_nf
    rw [← e2]
    field_simp
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e3 : Real.exp (4 * β) = Real.exp (4 * C) * u ^ (28 * C) := by
    rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, hβ]
    ring_nf
  rw [e3, Real.rpow_add_one hu0.ne', ← mul_assoc, mul_comm (u ^ (28 * C))]
  exact mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hu0.le _)

/-! ### The chain at the representatives -/

/-- `R(K, W)` of (23.8) [eq:G47] under a relabelling of the representatives. -/
private lemma reps_relabel {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (φ : ι ≃ κ) (K : Matrix κ κ ℂ) (w : κ → ℂ) :
    repMat (K.submatrix φ φ) (fun i => w (φ i)) = (repMat K w).submatrix φ φ := by
  have h1 : (diagonal fun i => w (φ i)) = (diagonal w).submatrix φ φ :=
    (submatrix_diagonal_equiv w φ).symm
  have h2 : (1 : Matrix ι ι ℂ) + K.submatrix φ φ * diagonal (fun i => w (φ i)) =
      (1 + K * diagonal w).submatrix φ φ := by
    rw [h1, submatrix_mul_equiv, ← submatrix_one_equiv φ]
    ext i j
    simp only [Matrix.add_apply, Matrix.submatrix_apply]
  unfold repMat
  rw [h2, inv_submatrix_equiv, submatrix_mul_equiv]

/-- (23.7) [eq:G46] and (23.8) [eq:G47] together: an entry of the grouped inverse on the fine grid
at two representatives is the entry of the primed inverse with the potential `w/(1 + cw)`, with the
factors `(1 + cw)⁻¹` and the constant `c` on the diagonal, up to the change of the free kernel. -/
private lemma reps_core {l l' : ℕ} [NeZero l] [NeZero l'] {h h' H a c A t ε : ℝ} (hh : 0 < h)
    (hh' : 0 < h') (hH : 0 < H) {a₀ : ZMod l → ZMod l'} {o : Site l → Site l}
    {o' : Site l' → Site l'}
    (hbij : Set.BijOn (fibreSite a₀) {x | o x = x} {b | o' b = b}) {Z : Site l → ℝ}
    {w : Site l' → ℝ} (hZ : ∀ x, o x ≠ x → Z x = 0) (hw : ∀ e, o' e ≠ e → w e = 0)
    (hZw : ∀ x, o x = x → Z x = w (fibreSite a₀ x)) (hc : ∀ e, (1 : ℂ) + c * w e ≠ 0)
    (hA : ∀ x, ∑ y with o y = y, ‖unitG 4 (stdHt h H a) Z x y‖ ≤ A) (ht : ∀ e, |w e| ≤ t)
    (hE : ∀ x, o x = x → ∑ y with o y = y, ‖unitG 4 (stdHt h H a) 0 x y -
        unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) (fibreSite a₀ y) -
          (if x = y then (c : ℂ) else 0)‖ ≤ ε)
    (hs : 2 * (1 + A * t) * t * ε ≤ 1) (x y : Site l) (hx : o x = x) (hy : o y = y) :
    ∃ r : ℂ, ‖r‖ ≤ 2 * (1 + A * t) ^ 2 * ε ∧ unitG 4 (stdHt h H a) Z x y =
      r + (if x = y then (c : ℂ) * (1 + (c : ℂ) * w (fibreSite a₀ x))⁻¹ else 0) +
        (1 + (c : ℂ) * w (fibreSite a₀ x))⁻¹ *
          unitG 4 (stdHt h' H a) (fun e => w e / (1 + c * w e)) (fibreSite a₀ x) (fibreSite a₀ y) *
            (1 + (c : ℂ) * w (fibreSite a₀ y))⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site l), S = Finset.univ.filter fun x => o x = x := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (Site l'), S' = Finset.univ.filter fun e => o' e = e :=
    ⟨_, rfl⟩
  have mS : ∀ x, x ∈ S ↔ o x = x := fun x => by rw [hS]; simp
  have mS' : ∀ x, x ∈ S' ↔ o' x = x := fun x => by rw [hS']; simp
  -- the relabelling of the representatives
  have hb : Function.Bijective fun x : S =>
      (⟨fibreSite a₀ x, (mS' _).2 (hbij.mapsTo ((mS x).1 x.property))⟩ : S') := by
    constructor
    · intro p q hpq
      exact Subtype.ext (hbij.injOn ((mS p).1 p.property) ((mS q).1 q.property)
        (congrArg Subtype.val hpq))
    · intro e
      obtain ⟨p, hp, hpe⟩ := hbij.surjOn ((mS' e).1 e.property)
      exact ⟨⟨p, (mS p).2 hp⟩, Subtype.ext hpe⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : S ≃ S', ∀ p : S, (φ p : Site l') = fibreSite a₀ p :=
    ⟨Equiv.ofBijective _ hb, fun p => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Matrix S S ℂ,
    K = Matrix.of fun x y : S => unitG 4 (stdHt h H a) 0 (x : Site l) (y : Site l) := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Matrix S' S' ℂ,
    K' = Matrix.of fun x y : S' => unitG 4 (stdHt h' H a) 0 (x : Site l') (y : Site l') :=
    ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : S → ℂ, k = fun p : S => ((Z (p : Site l) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hkw : ∀ p, k p = ((w (φ p) : ℝ) : ℂ) := fun p => by
    rw [hk, hφ]
    exact congrArg _ (hZw p ((mS p).1 p.property))
  obtain ⟨u1, e1⟩ := repMat_restrict (E := 4) (ζ := stdHt h H a)
    (fun z => by rw [reps_im]; positivity) S (Z := Z) fun x hx => hZ x fun h => hx ((mS x).2 h)
  obtain ⟨-, e2⟩ := repMat_restrict (E := 4) (ζ := stdHt h' H a)
    (fun z => by rw [reps_im]; positivity) S' (Z := fun e => w e / (1 + c * w e)) fun x hx => by
      rw [hw x fun h => hx ((mS' x).2 h), zero_div]
  rw [← hK, ← hk] at u1 e1
  rw [← hK'] at e2
  have hentry : ∀ p q : S, unitG 4 (stdHt h H a) Z p q = repMat K k p q := fun p q =>
    congrFun (congrFun e1 p) q
  -- the change of the free kernel
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Matrix S S ℂ, E₀ = K'.submatrix φ φ + (c : ℂ) • 1 - K := ⟨_, rfl⟩
  have hKE : K + E₀ = K'.submatrix φ φ + (c : ℂ) • 1 := by rw [hE₀, add_sub_cancel]
  have hrowA : ∀ p, ∑ q, ‖repMat K k p q‖ ≤ A := fun p => by
    refine le_trans (le_of_eq ?_) (hA p)
    rw [← hS, ← Finset.sum_coe_sort S fun y => ‖unitG 4 (stdHt h H a) Z p y‖]
    exact Finset.sum_congr rfl fun q _ => by rw [hentry]
  have hrowE : ∀ p, ∑ q, ‖E₀ p q‖ ≤ ε := fun p => by
    refine le_trans (le_of_eq ?_) (hE p ((mS p).1 p.property))
    rw [← hS, ← Finset.sum_coe_sort S fun y => ‖unitG 4 (stdHt h H a) 0 p y -
        unitG 4 (stdHt h' H a) 0 (fibreSite a₀ p) (fibreSite a₀ y) -
          (if (p : Site l) = y then (c : ℂ) else 0)‖]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1 : ((c : ℂ) • (1 : Matrix S S ℂ)) p q = if (p : Site l) = q then (c : ℂ) else 0 := by
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp only [Subtype.ext_iff]
    rw [← norm_neg (E₀ p q), hE₀, Matrix.sub_apply, Matrix.add_apply, h1,
      Matrix.submatrix_apply, hK, hK', Matrix.of_apply, Matrix.of_apply, hφ, hφ, neg_sub, sub_sub]
  have hkt : ∀ p, ‖k p‖ ≤ t := fun p => by
    rw [hkw, Complex.norm_real]
    exact ht _
  obtain ⟨u2, h2⟩ := repMat_stable u1 hrowA hkt hrowE hs
  rw [hKE] at u2 h2
  have hck : ∀ p, 1 + (c : ℂ) * k p ≠ 0 := fun p => by rw [hkw]; exact hc _
  obtain ⟨hiff, h3⟩ := repMat_shift (K := K'.submatrix φ φ) hck
  have h4 := h3 (hiff.1 u2)
  -- the potential of the primed grid
  have h5 : repMat (K'.submatrix φ φ) (fun p => k p / (1 + (c : ℂ) * k p)) =
      (Matrix.of fun x y : S' =>
        unitG 4 (stdHt h' H a) (fun e => w e / (1 + c * w e)) x y).submatrix φ φ := by
    rw [e2, ← reps_relabel]
    congr 1
    funext p
    rw [hkw]
    push_cast
    rfl
  obtain ⟨p, hp⟩ : ∃ p : S, (p : Site l) = x := ⟨⟨x, (mS x).2 hx⟩, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : S, (q : Site l) = y := ⟨⟨y, (mS y).2 hy⟩, rfl⟩
  have h6 := congrFun (congrFun h4 p) q
  rw [h5, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.submatrix_apply, Matrix.of_apply, diagonal_apply, hkw, hkw, hφ, hφ, hp, hq,
    smul_eq_mul, mul_ite, mul_zero] at h6
  refine ⟨repMat K k p q - repMat (K'.submatrix φ φ + (c : ℂ) • 1) k p q, ?_, ?_⟩
  · rw [norm_sub_rev]
    exact (Finset.single_le_sum (f := fun j => ‖repMat (K'.submatrix φ φ + (c : ℂ) • 1) k p j -
      repMat K k p j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ q)).trans (h2 p)
  · have h7 : (p = q) = (x = y) := by rw [Subtype.ext_iff, hp, hq]
    simp only [h7] at h6
    rw [add_assoc, ← h6, sub_add_cancel, ← hentry, hp, hq]

/-- The norms of `(1 + cw)⁻¹` in (23.8) [eq:G47] for `|cw| ≤ s ≤ 1/2`. -/
private lemma reps_theta {c w s : ℝ} (h : |c * w| ≤ s) (hs : s ≤ 1 / 2) :
    (1 : ℂ) + c * w ≠ 0 ∧ ‖(1 + (c : ℂ) * w)⁻¹‖ ≤ 2 ∧ ‖(1 + (c : ℂ) * w)⁻¹ - 1‖ ≤ 2 * s := by
  have h1 : ‖(c : ℂ) * w‖ ≤ s := by
    rw [← Complex.ofReal_mul, Complex.norm_real]
    exact h
  have h2 : 1 / 2 ≤ ‖(1 : ℂ) + c * w‖ := by
    have := norm_sub_le ((1 : ℂ) + c * w) (c * w)
    rw [add_sub_cancel_right, norm_one] at this
    linarith
  have h3 : (1 : ℂ) + c * w ≠ 0 := norm_pos_iff.1 (by linarith)
  have h4 : ‖(1 + (c : ℂ) * w)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
  refine ⟨h3, h4, ?_⟩
  have e : (1 + (c : ℂ) * w)⁻¹ - 1 = -((1 + (c : ℂ) * w)⁻¹ * (c * w)) := by
    field_simp
    ring
  rw [e, norm_neg, norm_mul]
  exact mul_le_mul h4 h1 (norm_nonneg _) two_pos.le

/-- A constant `h²s` has form norm at most `|s|` on `H¹`, for the scalar in (23.9) [eq:G48] and
(23.10) [eq:G49]. -/
private lemma reps_const_form {l : ℕ} [NeZero l] {h : ℝ} (s : ℝ) :
    FormOn h (Finset.univ : Finset (Site l)) (fun _ => h ^ 2 * s) |s| := fun f g => by
  have hm : ∀ k : Site l → ℂ, h ^ 2 * ∑ x, ‖k x‖ ^ 2 ≤ Annular.h1Sq h k := fun k => by
    unfold Annular.h1Sq gridEnergy
    have : 0 ≤ ∑ x, (‖k (x + (1, 0)) - k x‖ ^ 2 + ‖k (x + (0, 1)) - k x‖ ^ 2) := by positivity
    linarith
  have h1 : ‖∑ x, star (f x) * ((h ^ 2 * s : ℝ) : ℂ) * g x‖ ≤
      |s| * (h ^ 2 * ∑ x, ‖f x‖ * ‖g x‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg h)]
    ring
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg s))
  rw [← Real.sqrt_mul (le_trans (by positivity) (hm f))]
  refine Real.le_sqrt_of_sq_le ?_
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖f x‖) fun x => ‖g x‖
  calc (h ^ 2 * ∑ x, ‖f x‖ * ‖g x‖) ^ 2 = (h ^ 2) ^ 2 * (∑ x, ‖f x‖ * ‖g x‖) ^ 2 := by ring
    _ ≤ (h ^ 2) ^ 2 * ((∑ x, ‖f x‖ ^ 2) * ∑ x, ‖g x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (h ^ 2 * ∑ x, ‖f x‖ ^ 2) * (h ^ 2 * ∑ x, ‖g x‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul (hm f) (hm g) (by positivity) (le_trans (by positivity) (hm f))

/-- The exponents of the chain of §23.2 [sub:warm-lift-2], with `q = u^{−b}`, `P = u^{−D}`,
`X = u^{C₁}`, `Y = u^{C₀}`, `ε = u^{−D₂}`: each of the four losses is at most `P/4`. -/
private lemma reps_num {u q P X Y δ C ε : ℝ} (hu : 72 ≤ u) (huC : 240 * C ≤ u) (hC : 1 ≤ C)
    (hq : 0 < q) (h1 : q / 2 ≤ δ) (h2 : δ ≤ 2 * q) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hP : 0 < P)
    (hP1 : P ≤ 1) (hε : 0 < ε) (hb : q * X * u ^ 14 ≤ P)
    (hD : ε * (Y ^ 2 * u ^ 5) = P * q ^ 2) :
    2 * (1 + Y * δ⁻¹ ^ 2 * (u ^ 2 * δ)) * (u ^ 2 * δ) * ε ≤ 1 ∧
    2 * (1 + Y * δ⁻¹ ^ 2 * (u ^ 2 * δ)) ^ 2 * ε ≤ P / 4 ∧
    u * (u ^ 2 * δ) ≤ 1 / 2 ∧ u * (2 * (u * (u ^ 2 * δ))) ≤ P / 4 ∧
    C * u ^ 6 * (X * δ + q) ≤ 1 ∧ C * (u ^ 6) ^ 2 * u * (X * δ + q) ≤ P / 4 ∧
    6 * (u * (u ^ 2 * δ)) * (5 * C * u ^ 7) ≤ P / 4 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hδ : 0 < δ := by linarith
  have hC0 : 0 < C := by linarith
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  -- a power of `u` against `P`
  have hpow : ∀ (k : ℕ) (m : ℝ), k ≤ 13 → 0 ≤ m → m ≤ u / 4 → m * (q * X * u ^ k) ≤ P / 4 := by
    intro k m hk hm hmu
    have h3 : u ^ k * u ≤ u ^ 14 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hu1 (by omega)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ q * X by positivity)
    have h5 := mul_le_mul_of_nonneg_right hmu (show 0 ≤ q * X * u ^ k by positivity)
    linarith
  have hqX : ∀ k : ℕ, q * u ^ k ≤ q * X * u ^ k := fun k =>
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq.le hX) (by positivity)
  have hδk : ∀ k : ℕ, u ^ k * δ ≤ 2 * (q * X * u ^ k) := fun k => by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ u ^ k by positivity)
    linarith [hqX k]
  have hε₁ : X * δ + q ≤ 3 * (q * X) := by
    have h3 := mul_le_mul_of_nonneg_left h2 hX0.le
    have h4 := le_mul_of_one_le_right hq.le hX
    linarith
  have ht1 : u ^ 2 * δ ≤ 1 := by
    have := hpow 2 1 (by norm_num) zero_le_one (by linarith)
    linarith [hδk 2]
  -- the rows
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Y * u ^ 2 / q := ⟨_, rfl⟩
  have hq1 : q ≤ 1 := by
    have := hpow 0 1 (by norm_num) zero_le_one (by linarith)
    have := hqX 0
    simp only [pow_zero, mul_one, one_mul] at *
    linarith
  have hκ1 : 1 ≤ κ := by
    rw [hκ, le_div_iff₀ hq]
    have := one_le_mul_of_one_le_of_one_le hY (one_le_pow₀ hu1 (n := 2))
    linarith
  have hAt : 1 + Y * δ⁻¹ ^ 2 * (u ^ 2 * δ) ≤ 3 * κ := by
    have e : Y * δ⁻¹ ^ 2 * (u ^ 2 * δ) = Y * u ^ 2 / δ := by field_simp
    have h3 : Y * u ^ 2 / δ ≤ Y * u ^ 2 / (q / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h1
    have e2 : Y * u ^ 2 / (q / 2) = 2 * κ := by rw [hκ]; field_simp
    rw [e]
    linarith
  have hκε : κ ^ 2 * ε = P / u := by
    rw [hκ, eq_div_iff hu0.ne', div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_iff (by positivity)]
    linear_combination hD
  have hPu : 72 * (P / u) ≤ P := by
    rw [mul_div_assoc', div_le_iff₀ hu0]
    nlinarith
  have hAt0 : 0 ≤ 1 + Y * δ⁻¹ ^ 2 * (u ^ 2 * δ) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : 2 * (1 + Y * δ⁻¹ ^ 2 * (u ^ 2 * δ)) * (u ^ 2 * δ) ≤ 2 * (3 * κ) * κ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAt two_pos.le) (ht1.trans hκ1) (by positivity)
        (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 hε.le
    have e : 2 * (3 * κ) * κ * ε = 6 * (P / u) := by rw [← hκε]; ring
    have h5 : 0 ≤ P / u := by positivity
    linarith
  · have h3 := pow_le_pow_left₀ hAt0 hAt 2
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 two_pos.le) hε.le
    have e : 2 * (3 * κ) ^ 2 * ε = 18 * (P / u) := by rw [← hκε]; ring
    linarith
  · have := hpow 3 1 (by norm_num) zero_le_one (by linarith)
    have h3 := hδk 3
    have e : u * (u ^ 2 * δ) = u ^ 3 * δ := by ring
    rw [e]
    linarith
  · have := hpow 4 4 (by norm_num) (by norm_num) (by linarith)
    have h3 := hδk 4
    have e : u * (2 * (u * (u ^ 2 * δ))) = 2 * (u ^ 4 * δ) := by ring
    rw [e]
    linarith
  · have h3 := mul_le_mul_of_nonneg_left hε₁ (show 0 ≤ C * u ^ 6 by positivity)
    have h4 := hpow 6 (3 * C) (by norm_num) (by linarith) (by linarith)
    linarith
  · have h3 := mul_le_mul_of_nonneg_left hε₁ (show 0 ≤ C * (u ^ 6) ^ 2 * u by positivity)
    have h4 := hpow 13 (3 * C) (by norm_num) (by linarith) (by linarith)
    linarith
  · have h3 := mul_le_mul_of_nonneg_left (hδk 10) (show 0 ≤ 30 * C by positivity)
    have h4 := hpow 10 (60 * C) (by norm_num) (by linarith) (by linarith)
    linarith

/-- The deterministic chain of §23.2 [sub:warm-lift-2] at the representatives: from (23.7) [eq:G46]
at the accuracy `D₂`, the maximum bound, the form bound of (23.9) [eq:G48] with the exponent `C₁`,
and the scalar (23.10) [eq:G49], the entries agree up to `u^{−D}` and the constant `c` on the
diagonal; `b` is large after `D, C₁`, then `D₂` after `b`. -/
theorem reps_chain (Cl D₀ C₁ D : ℝ) (hCl : 0 < Cl) (hD₀ : 0 ≤ D₀) (hC₁ : 0 < C₁) (hD : 0 < D) :
    ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ D₂ u₀ : ℝ, 0 < D₂ ∧ ∀ (l l' : ℕ) [NeZero l] [NeZero l']
    (u h h' δ H a a' c v : ℝ) (a₀ : ZMod l → ZMod l') (cg' : CellGrid l') (o : Site l → Site l)
    (o' : Site l' → Site l') (p : ℕ) (Z : Site l → ℝ) (w : Site l' → ℝ), u₀ ≤ u →
    RestartScale l u h 4 → RestartScale l' u h' 4 → Real.log l ≤ Cl * u →
    Real.log l' ≤ Cl * u → u ^ (-b) / 2 ≤ δ → δ ≤ 2 * u ^ (-b) → Function.Surjective a₀ →
    CellPair h h' δ a₀ cg' o o' p → 1 ≤ H → H ≤ u ^ D₀ → 0 ≤ a → a ≤ 1 → 0 ≤ a' → a' ≤ 1 →
    |c| ≤ u → |a - c * v - a'| ≤ u ^ (-b) → (∀ x, o x ≠ x → Z x = 0) → (∀ e, o' e ≠ e → w e = 0) →
    (∀ x, o x = x → Z x = w (fibreSite a₀ x)) → (∀ e, |w e| ≤ u ^ 2 * δ) →
    PotForm (u ^ 6 * h' ^ 2) w → PotForm (u ^ 6 * h ^ 2) Z →
    FormOn h' Finset.univ (fun e => w e / (1 + c * w e) - w e + h' ^ 2 * (c * v)) (u ^ C₁ * δ) →
    (∀ x, o x = x → ∑ y with o y = y, ‖unitG 4 (stdHt h H a) 0 x y -
        unitG 4 (stdHt h' H a) 0 (fibreSite a₀ x) (fibreSite a₀ y) -
          (if x = y then (c : ℂ) else 0)‖ ≤ u ^ (-D₂)) →
    ∀ x y, o x = x → o y = y → ‖unitG 4 (stdHt h H a) Z x y -
        unitG 4 (stdHt h' H a') w (fibreSite a₀ x) (fibreSite a₀ y) -
          (if x = y then (c : ℂ) else 0)‖ ≤ u ^ (-D) := by
  have _ := hCl
  have _ := hD₀
  obtain ⟨Ca, hCa, Hcol⟩ := restart_columns
  obtain ⟨Cb, hCb, Hch⟩ := form_change_entry
  obtain ⟨C₀, u₁, hC₀, Hrow⟩ := reps_row
  obtain ⟨C, hC⟩ : ∃ C, C = max Ca Cb := ⟨_, rfl⟩
  have hCaC : Ca ≤ C := hC ▸ le_max_left _ _
  have hCbC : Cb ≤ C := hC ▸ le_max_right _ _
  have hC1 : 1 ≤ C := hCb.trans hCbC
  refine ⟨D + C₁ + 14, fun b hb => ⟨2 * C₀ + 2 * b + D + 5, max u₁ (max (240 * C) 72),
    by linarith, ?_⟩⟩
  intro l l' _ _ u h h' δ H a a' c v a₀ cg' o o' p Z w hu hs hs' _ _ hδ1 hδ2 hon hcp hH _ ha0 ha1
    ha0' ha1' hcu hsc hZ hw hZw hwt hpw hpZ hform hrows x y hx hy
  have huu1 : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu240 : 240 * C ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu72 : 72 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hh := hs.mesh.1
  have hh' := hs'.mesh.1
  have hh2 : 0 < h' ^ 2 := pow_pos hh' 2
  have hH0 : 0 < H := by linarith
  have hP : ∀ s : ℝ, 0 < u ^ s := fun s => Real.rpow_pos_of_pos hu0 s
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := reps_num (u := u) (q := u ^ (-b)) (P := u ^ (-D))
    (X := u ^ C₁) (Y := u ^ C₀) (δ := δ) (C := C) (ε := u ^ (-(2 * C₀ + 2 * b + D + 5))) hu72 hu240
    hC1 (hP _) hδ1 hδ2 (Real.one_le_rpow hu1 hC₁.le) (Real.one_le_rpow hu1 hC₀.le) (hP _)
    (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)) (hP _)
    (by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith))
    (by
      simp only [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
      congr 1
      push_cast
      ring)
  have hδ0 : 0 < δ := lt_of_lt_of_le (half_pos (hP _)) hδ1
  have hδle : δ ≤ 1 := by
    have h1 : 1 * δ ≤ u * (u ^ 2 * δ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (one_le_mul_of_one_le_of_one_le hu1 (one_le_pow₀ hu1)) hδ0.le
    linarith
  have hhδ : h * (δ / h) = δ := mul_div_cancel₀ _ hh.ne'
  -- the rows on the fine grid
  have hA : ∀ x, ∑ y with o y = y, ‖unitG 4 (stdHt h H a) Z x y‖ ≤ u ^ C₀ * δ⁻¹ ^ 2 := fun x => by
    have := Hrow l u h (δ / h) H a (liftCells a₀ cg') o Z huu1 hs hcp.fine (by rw [hhδ]; exact hδle)
      hH ha0 ha1 hpZ x
    rwa [hhδ] at this
  have hcw : ∀ e, |c * w e| ≤ u * (u ^ 2 * δ) := fun e => by
    rw [abs_mul]
    exact mul_le_mul hcu (hwt e) (abs_nonneg _) hu0.le
  obtain ⟨r, hr, hent⟩ := reps_core (a := a) (c := c) hh hh' hH0 (cellPair_reps hcp hon) hZ hw hZw
    (fun e => (reps_theta (hcw e) n3).1) hA hwt hrows n1 x y hx hy
  -- the two inverses on the primed grid
  have hformW : FormOn h' Finset.univ
      (fun e => w e / (1 + c * w e) + h' ^ 2 * a - (w e + h' ^ 2 * a'))
      (u ^ C₁ * δ + u ^ (-b)) := by
    intro f g
    have e1 := hform f g
    have e2 := reps_const_form (h := h') (a - c * v - a') f g
    have hfg : 0 ≤ Real.sqrt (Annular.h1Sq h' f) * Real.sqrt (Annular.h1Sq h' g) := by positivity
    have e3 := mul_le_mul_of_nonneg_right hsc hfg
    have e4 : ∑ e, star (f e) *
        ((w e / (1 + c * w e) + h' ^ 2 * a - (w e + h' ^ 2 * a') : ℝ) : ℂ) * g e =
        (∑ e, star (f e) *
          ((w e / (1 + c * w e) - w e + h' ^ 2 * (c * v) : ℝ) : ℂ) * g e) +
          ∑ e, star (f e) * ((h' ^ 2 * (a - c * v - a') : ℝ) : ℂ) * g e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      push_cast
      ring
    rw [e4, add_mul]
    exact (norm_add_le _ _).trans (add_le_add e1 (e2.trans e3))
  have hε₁ : 0 ≤ u ^ C₁ * δ + u ^ (-b) := by
    have := hP C₁
    have := hP (-b)
    positivity
  have hdiff := Hch l' u h' (u ^ 6) H a' a (u ^ C₁ * δ + u ^ (-b)) w
    (fun e => w e / (1 + c * w e)) hs' (one_le_pow₀ hu1) hH (by rw [abs_of_nonneg ha0']; linarith)
    (by rw [abs_of_nonneg ha0]; linarith) hε₁
    (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbC (by positivity)) hε₁) n5)
    hpw hformW (fibreSite a₀ x) (fibreSite a₀ y)
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = unitG 4 (stdHt h' H a) (fun e => w e / (1 + c * w e))
    (fibreSite a₀ x) (fibreSite a₀ y) := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = unitG 4 (stdHt h' H a') w (fibreSite a₀ x) (fibreSite a₀ y) :=
    ⟨_, rfl⟩
  rw [← hg₁, ← hg₀] at hdiff
  have hd : ‖g₁ - g₀‖ ≤ u ^ (-D) / 4 := by
    refine hdiff.trans (le_trans ?_ n6)
    gcongr
  have hg0 : ‖g₀‖ ≤ 4 * C * u ^ 7 := by
    have h1 := ((Hcol l' u h' 4 (u ^ 6) 1 H w (stdHt h' H a') hs' (by positivity) zero_le_one hH0
      hpw (fun z => by
        rw [reps_re, abs_mul, abs_neg, abs_of_nonneg ha0', abs_of_pos hh2, one_mul]
        exact mul_le_of_le_one_right hh2.le ha1')
      (fun z => by rw [reps_im, mul_comm])).2 (fibreSite a₀ x) (fibreSite a₀ y)).2
    rw [← hg₀] at h1
    have h2 : 1 + (1 + u ^ 6 + 1) / H ≤ 4 * u ^ 6 := by
      have h3 : (1 + u ^ 6 + 1) / H ≤ 1 + u ^ 6 + 1 := div_le_self (by positivity) hH
      have h4 : 1 ≤ u ^ 6 := one_le_pow₀ hu1
      linarith
    refine h1.trans ?_
    calc Ca * (1 + (1 + u ^ 6 + 1) / H) * u ≤ C * (4 * u ^ 6) * u := by
          have : 0 ≤ 1 + (1 + u ^ 6 + 1) / H := by positivity
          gcongr
      _ = _ := by ring
  have hPD : u ^ (-D) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
  have hg1 : ‖g₁‖ ≤ 5 * C * u ^ 7 := by
    have h1 := norm_add_le (g₁ - g₀) g₀
    rw [sub_add_cancel] at h1
    have h2 : 1 ≤ C * u ^ 7 := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hu1)
    linarith
  -- the four losses
  obtain ⟨-, tx, tx1⟩ := reps_theta (hcw (fibreSite a₀ x)) n3
  obtain ⟨-, -, ty1⟩ := reps_theta (hcw (fibreSite a₀ y)) n3
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, θ = (1 + (c : ℂ) * w (fibreSite a₀ x))⁻¹ := ⟨_, rfl⟩
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℂ, θ' = (1 + (c : ℂ) * w (fibreSite a₀ y))⁻¹ := ⟨_, rfl⟩
  rw [← hθ] at tx tx1
  rw [← hθ'] at ty1
  rw [← hg₁, ← hθ, ← hθ'] at hent
  have hs0 : 0 ≤ u * (u ^ 2 * δ) := by positivity
  have l2 : ‖if x = y then (c : ℂ) * (θ - 1) else 0‖ ≤ u ^ (-D) / 4 := by
    split_ifs
    · rw [norm_mul, Complex.norm_real]
      exact (mul_le_mul hcu tx1 (norm_nonneg _) hu0.le).trans n4
    · rw [norm_zero]
      exact (div_pos (hP _) four_pos).le
  have l3 : ‖(θ * (θ' - 1) + (θ - 1)) * g₁‖ ≤ u ^ (-D) / 4 := by
    rw [norm_mul]
    have h1 : ‖θ * (θ' - 1) + (θ - 1)‖ ≤ 6 * (u * (u ^ 2 * δ)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_mul tx ty1 (norm_nonneg _) two_pos.le
      linarith
    exact (mul_le_mul h1 hg1 (norm_nonneg _) (by positivity)).trans n7
  have key : unitG 4 (stdHt h H a) Z x y - g₀ - (if x = y then (c : ℂ) else 0) =
      r + (if x = y then (c : ℂ) * (θ - 1) else 0) + (θ * (θ' - 1) + (θ - 1)) * g₁ +
        (g₁ - g₀) := by
    rw [hent]
    split_ifs <;> ring
  rw [← hg₀, key]
  refine (norm_add_le _ _).trans ?_
  have m1 := norm_add_le (r + (if x = y then (c : ℂ) * (θ - 1) else 0))
    ((θ * (θ' - 1) + (θ - 1)) * g₁)
  have m2 := norm_add_le r (if x = y then (c : ℂ) * (θ - 1) else 0)
  linarith [hr.trans n2]

/-! ### The comparison -/

/-- The law of the grouped potential of §23.2 [sub:warm-lift-2]: independent coordinates with the
variances `n²v` at the representatives. -/
private lemma reps_group_law {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l} {n v : ℝ}
    (hs : CellSampling cg o n) (hv : 0 ≤ v) :
    Measurable (groupField cg o n) ∧
      (fieldLaw fun _ : Site l => v).map (groupField cg o n) = fieldLaw (groupVar o n v) := by
  have hm : Measurable (groupField cg o n) := by
    refine Measurable.of_eval fun x => ?_
    unfold groupField
    split_ifs <;> fun_prop
  have : IsProbabilityMeasure (fieldLaw fun _ : Site l => v) := by
    unfold fieldLaw
    infer_instance
  have h := (pairPath_law (τ := 0) hs hv le_rfl zero_le_one).2
  have e : (fun p : (Site l → ℝ) × (Site l → ℝ) => (pairPath cg o n 0 p).2) =
      groupField cg o n ∘ Prod.snd := by
    funext p x
    simp [pairPath]
  rw [e, ← Measure.map_map hm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact ⟨hm, h⟩

/-- The powers and the exponential in the ranges of (23.10) [eq:G49]: `u^b ≤ e^{√u}` for large
`u`. -/
private lemma reps_sqrt_large (b : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    Real.exp (-Real.sqrt u) ≤ u ^ (-b) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / (|b| + 1) by positivity)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have h1 := hu₀ u ((le_max_left _ _).trans hu)
  rw [Real.norm_of_nonneg (Real.log_nonneg hu1), Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self b) (Real.log_nonneg hu1)
  linarith [Real.log_nonneg hu1]

/-- The ranges of the squares and of the primed mesh in §23.2 [sub:warm-lift-2]: `δ ≤ u^{−3}` and
`h' ≤ δ²` for `b ≥ 4`, `B ≥ 2b + 1`, `u ≥ 8`. -/
private lemma reps_mesh {u b B δ h' : ℝ} (hu : 8 ≤ u) (hb : 4 ≤ b) (hB : 2 * b + 1 ≤ B)
    (h1 : u ^ (-b) / 2 ≤ δ) (h2 : δ ≤ 2 * u ^ (-b)) (h3 : h' ≤ 2 * u ^ (-B)) :
    δ ≤ u ^ (-(3 : ℝ)) ∧ h' ≤ δ ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hq := Real.rpow_pos_of_pos hu0 (-b)
  constructor
  · have h4 : u ^ (-b) * u ≤ u ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add_one hu0.ne']
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have h5 := mul_le_mul_of_nonneg_left hu hq.le
    linarith
  · have h4 : u ^ (-B) * u ≤ (u ^ (-b)) ^ 2 := by
      rw [← Real.rpow_add_one hu0.ne', ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    have h5 := mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos hu0 (-B)).le
    have h6 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow] at h6
    linarith

/-- Four events of failure at most `e^{−(a+1)u}` have total probability at most `e^{−au}` for
`u ≥ 3`, §23.2 [sub:warm-lift-2]. -/
private lemma reps_four_exp {a u : ℝ} (hu : 3 ≤ u) :
    4 * Real.exp (-((a + 1) * u)) ≤ Real.exp (-(a * u)) := by
  have e : Real.exp (-((a + 1) * u)) = Real.exp (-(a * u)) * Real.exp (-u) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-u) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le four_pos (by linarith [Real.add_one_le_exp u])
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(a * u))).le
  rw [e]
  linarith

/-- (23.4) [eq:G43] for the grouped pencils at the representatives, outside probability `e^{−a₁u}`.
The field `X` of variance `h²v_w` and an independent primed field `Y` give the pair of
§23.1 [sub:warm-lift-1]. -/
theorem compare_reps (cT D₀ D a₁ : ℝ) (hcT : 0 < cT) (hD₀ : 0 ≤ D₀) (hD : 0 < D) (ha₁ : 0 < a₁) :
    ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∃ u₀ : ℝ,
    ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (u T M d h M' d' h' δ η H : ℝ) (a₀ : ZMod l → ZMod l')
    (cg' : CellGrid l') (o : Site l → Site l) (o' : Site l' → Site l') (p : ℕ), u₀ ≤ u →
    LiftScale cT b B u T M d h M' d' h' δ l l' → LiftMap h h' η a₀ →
    CellPair h h' δ a₀ cg' o o' p → 1 ≤ H → H ≤ u ^ D₀ →
      ((fieldLaw fun _ : Site l => warmVar u h).prod (fieldLaw fun _ : Site l' => warmVar u h'))
        {q | ∃ x y, o x = x ∧ o y = y ∧ u ^ (-D) <
          ‖unitG 4 (stdHt h H (liftScalar u d h (liftShift h h')))
              (groupField (liftCells a₀ cg') o (δ / h) q.1) x y -
            unitG 4 (stdHt h' H (d' / h' ^ 2))
              (groupField cg' o' p (coupleField a₀ cg' (δ / h) p q.1 q.2))
              (fibreSite a₀ x) (fibreSite a₀ y) - (if x = y then (liftShift h h' : ℂ) else 0)‖} ≤
        ENNReal.ofReal (Real.exp (-(a₁ * u))) := by
  have ha1 : 0 < a₁ + 1 := by linarith
  have hCl : 0 < 6 * cT + 7 := by linarith
  obtain ⟨C₀, bq, hC₀, Hq⟩ := quad_form (6 * cT + 7) (a₁ + 1) hCl ha1
  obtain ⟨br, Hr⟩ := reps_chain (6 * cT + 7) D₀ C₀ D hCl hD₀ hC₀ hD
  obtain ⟨ug, Hg⟩ := group_form (6 * cT + 7) (a₁ + 1) hCl ha1
  obtain ⟨um, Hm⟩ := quad_max (6 * cT + 7) (a₁ + 1) hCl ha1
  refine ⟨max 4 (max bq br), fun b hb => ?_⟩
  have hb4 : 4 ≤ b := (le_max_left _ _).trans hb
  obtain ⟨uq, Hq⟩ := Hq b ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
  obtain ⟨D₂, ur, hD₂, Hr⟩ := Hr b ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  obtain ⟨Bf, Hf⟩ := free_compare (6 * cT + 7) D₀ b D₂ hCl hD₀ (by linarith) hD₂
  obtain ⟨us, -, Hs⟩ := reps_sqrt_large b
  refine ⟨max Bf (2 * b + 1), fun B hB => ?_⟩
  have hB2 : 2 * b + 1 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨uf, Hf⟩ := Hf B ((le_max_left _ _).trans hB)
  obtain ⟨uh, -, Hh⟩ := lift_restart cT b B hcT (by linarith)
  refine ⟨max (max (max uq ur) (max ug um)) (max (max us uf) (max uh 8)), ?_⟩
  intro l l' _ _ u T M d h M' d' h' δ η H a₀ cg' o o' p hu hsc hmap hcp hH hHD
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨huq, hur⟩, hug, hum⟩, ⟨hus, huf⟩, huh, hu8⟩ := hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hrs, hrs', hvol, hvol'⟩ := Hh u T M d h M' d' h' δ l l' huh hsc
  obtain ⟨hh, hhh, hh1⟩ := hmap.mesh
  have hh' : 0 < h' := hh.trans_le hhh
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hcp.size.1
  have hδ : h' * p = δ := hcp.size.2.symm
  have hδ0 : 0 < δ := hδ ▸ mul_pos hh' hp0
  have hhδ : h * (δ / h) = δ := mul_div_cancel₀ _ hh.ne'
  obtain ⟨hδ3, hmesh⟩ := reps_mesh hu8 hb4 hB2 hsc.square.1 hsc.square.2 hsc.mesh.2
  -- the clock and the scalars
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  have hT : 0 < T := hsq.trans_le hsc.clock.1
  obtain ⟨hs1, ha0, ha1', ha0', ha2'⟩ := lift_scalar hu1 hT hsc.fine hsc.coarse hhh hh1
  have hcu := ((lift_relation hu1 hT hsc.fine hsc.coarse).2 hhh hh1).2
  obtain ⟨c, hc⟩ : ∃ c, c = liftShift h h' := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = liftScalar u d h (liftShift h h') := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = d' / h' ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - Real.exp (-(60 * Real.log u))) / u := ⟨_, rfl⟩
  have hvar : ∀ g, warmVar u g = g ^ 2 * v := fun g => by
    rw [warmVar, hv]
    ring
  have hexp1 : Real.exp (-(60 * Real.log u)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [Real.log_nonneg hu1])
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact div_nonneg (by linarith) hu0.le
  have hv2 : v ≤ 2 / u := by
    rw [hv]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(60 * Real.log u))]) hu0.le
  have hvg : ∀ g : ℝ, 0 ≤ g ^ 2 * v ∧ g ^ 2 * v ≤ 2 * g ^ 2 / u := fun g =>
    ⟨by positivity, (mul_le_mul_of_nonneg_left hv2 (sq_nonneg g)).trans_eq (by ring)⟩
  have hscal : |a - c * v - a'| ≤ u ^ (-b) := by
    have e : warmVar u h' / h' ^ 2 = v := by
      rw [hvar, mul_div_cancel_left₀ _ (pow_pos hh' 2).ne']
    rw [e, ← ha, ← hc, ← ha'] at hs1
    have e2 : a - c * v - a' = -(c / u * Real.exp (-T)) := by rw [hs1]; ring
    rw [← hc] at hcu
    rw [e2, abs_neg, abs_mul, abs_div, abs_of_pos hu0, abs_of_pos (Real.exp_pos _)]
    have h1 : |c| / u ≤ 1 := (div_le_one hu0).2 hcu
    refine (mul_le_of_le_one_left (Real.exp_pos _).le h1).trans (le_trans ?_ (Hs u hus))
    exact Real.exp_le_exp.2 (neg_le_neg hsc.clock.1)
  simp only [hvar, ← ha, ← ha']
  simp only [← hc]
  rw [← hc] at hcu
  rw [← ha] at ha0 ha1'
  rw [← ha'] at ha0' ha2'
  -- the laws
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = fieldLaw fun _ : Site l => h ^ 2 * v := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = fieldLaw fun _ : Site l' => h' ^ 2 * v := ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold fieldLaw; infer_instance
  have : IsProbabilityMeasure ν := by rw [hν]; unfold fieldLaw; infer_instance
  obtain ⟨hψm, hψ⟩ := couple_law hh hv0 hcp
  obtain ⟨hgm, hgl⟩ := reps_group_law hcp.coarse (hvg h').1
  rw [← hμ, ← hν] at hψ ⊢
  rw [← hν] at hgl
  obtain ⟨ψ, hψe⟩ : ∃ ψ : (Site l → ℝ) × (Site l' → ℝ) → Site l' → ℝ,
    ψ = fun q => coupleField a₀ cg' (δ / h) p q.1 q.2 := ⟨_, rfl⟩
  have hψa : ∀ q, coupleField a₀ cg' (δ / h) p q.1 q.2 = ψ q := fun q => by rw [hψe]
  rw [← hψe] at hψm hψ
  have hgψ : (μ.prod ν).map (groupField cg' o' p ∘ ψ) =
      fieldLaw (groupVar o' p (h' ^ 2 * v)) := by
    rw [← Measure.map_map hgm hψm, hψ, hgl]
  -- the bad events
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = {X | ¬ (PotForm (u ^ 6 * h ^ 2) X ∧
    PotForm (u ^ 6 * h ^ 2) (groupField (liftCells a₀ cg') o (δ / h) X))} := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = {X | ¬ (PotForm (u ^ 6 * h' ^ 2) X ∧
    PotForm (u ^ 6 * h' ^ 2) (groupField cg' o' p X))} := ⟨_, rfl⟩
  obtain ⟨B₃, hB₃⟩ : ∃ B₃ : Set (Site l' → ℝ), B₃ = {w | ∃ e, u ^ 2 * (h' * p) < |w e|} :=
    ⟨_, rfl⟩
  obtain ⟨B₄, hB₄⟩ : ∃ B₄ : Set (Site l' → ℝ), B₄ = {w | ¬ FormOn h' Finset.univ
    (fun e => w e / (1 + c * w e) - w e + h' ^ 2 * (c * v)) (u ^ C₀ * (h' * p))} := ⟨_, rfl⟩
  have m1 : μ B₁ ≤ ENNReal.ofReal (Real.exp (-((a₁ + 1) * u))) := by
    rw [hμ, hB₁]
    exact Hg l u h 4 (δ / h) _ (liftCells a₀ cg') o hug hrs hvol hcp.fine (hhδ.symm ▸ hδ3)
      (hhδ.symm ▸ hhh.trans hmesh) (hvg h).1 (hvg h).2
  have m2 : ν B₂ ≤ ENNReal.ofReal (Real.exp (-((a₁ + 1) * u))) := by
    rw [hν, hB₂]
    exact Hg l' u h' 4 p _ cg' o' hug hrs' hvol' hcp.coarse (hδ.symm ▸ hδ3) (hδ.symm ▸ hmesh)
      (hvg h').1 (hvg h').2
  have husq : Real.exp (-((a₁ + 1) * u ^ 2)) ≤ Real.exp (-((a₁ + 1) * u)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hu1 two_ne_zero) ha1.le))
  have m3 : fieldLaw (groupVar o' p (h' ^ 2 * v)) B₃ ≤
      ENNReal.ofReal (Real.exp (-((a₁ + 1) * u))) := by
    rw [hB₃]
    exact (Hm l' u h' p _ o' hum hvol' hh' hp0 (hvg h').1 (hvg h').2).trans
      (ENNReal.ofReal_le_ofReal husq)
  have m4 : fieldLaw (groupVar o' p (h' ^ 2 * v)) B₄ ≤
      ENNReal.ofReal (Real.exp (-((a₁ + 1) * u))) := by
    rw [hB₄]
    exact (Hq l' u h' 4 c v p cg' o' huq hrs' hvol' hcp.coarse hcp.exact
      (hδ.symm ▸ hsc.square.2) hcu hv0 hv2).trans (ENNReal.ofReal_le_ofReal husq)
  -- off the bad events the chain applies
  have hsub : {q : (Site l → ℝ) × (Site l' → ℝ) | ∃ x y, o x = x ∧ o y = y ∧ u ^ (-D) <
      ‖unitG 4 (stdHt h H a) (groupField (liftCells a₀ cg') o (δ / h) q.1) x y -
        unitG 4 (stdHt h' H a') (groupField cg' o' p (coupleField a₀ cg' (δ / h) p q.1 q.2))
          (fibreSite a₀ x) (fibreSite a₀ y) - (if x = y then (c : ℂ) else 0)‖} ⊆
      Prod.fst ⁻¹' B₁ ∪ ψ ⁻¹' B₂ ∪ ((groupField cg' o' p ∘ ψ) ⁻¹' B₃ ∪
        (groupField cg' o' p ∘ ψ) ⁻¹' B₄) := by
    intro q hq
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, not_or, Function.comp_apply, hB₁, hB₂, hB₃, hB₄,
      Set.mem_ofPred_eq, not_not, not_exists, not_lt, hδ] at hn
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hn
    obtain ⟨x, y, hx, hy, hlt⟩ := hq
    rw [hψa] at hlt
    refine absurd hlt (not_lt.2 ?_)
    refine Hr l l' u h h' δ H a a' c v a₀ cg' o o' p _ _ hur hrs hrs' hvol hvol' hsc.square.1
      hsc.square.2 hmap.onto hcp hH hHD ha0 ha1' ha0' ha2' hcu hscal
      (fun x hx => ite_eq_right hx) (fun e he => ite_eq_right he) (fun x hx => ?_) n3 n2.2 n1.2 n4
      ?_ x y hx hy
    · rw [← hψa]
      exact (couple_sum hcp q.1 q.2).2 x hx
    · rw [hc]
      exact Hf l l' u h h' η δ H a a₀ cg' o o' p huf hrs hrs' hvol
        ((Real.exp_le_exp.2 (by linarith [hsc.clock.1])).trans hsc.side.1) hsc.mesh.2 hmap
        hsc.square.1 hsc.square.2 hcp hH hHD ha0 ha1'
  refine (measure_mono hsub).trans ?_
  have p1 : (μ.prod ν) (Prod.fst ⁻¹' B₁) ≤ ENNReal.ofReal (Real.exp (-((a₁ + 1) * u))) := by
    refine (Measure.le_map_apply measurable_fst.aemeasurable _).trans ?_
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact m1
  have p2 : (μ.prod ν) (ψ ⁻¹' B₂) ≤ ENNReal.ofReal (Real.exp (-((a₁ + 1) * u))) := by
    refine (Measure.le_map_apply hψm.aemeasurable _).trans ?_
    rw [hψ]
    exact m2
  have p3 : ∀ B' : Set (Site l' → ℝ), (μ.prod ν) ((groupField cg' o' p ∘ ψ) ⁻¹' B') ≤
      fieldLaw (groupVar o' p (h' ^ 2 * v)) B' := fun B' => by
    refine (Measure.le_map_apply (hgm.comp hψm).aemeasurable _).trans ?_
    rw [hgψ]
  refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _)
    (measure_union_le _ _)).trans ((add_le_add (add_le_add p1 p2)
      (add_le_add ((p3 _).trans m3) ((p3 _).trans m4))).trans ?_))
  have hE := (Real.exp_pos (-((a₁ + 1) * u))).le
  rw [← ENNReal.ofReal_add hE hE, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := reps_four_exp (a := a₁) (show 3 ≤ u by linarith)
  linarith

end AndersonEdge
