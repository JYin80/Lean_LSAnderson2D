module

public import AndersonEdge.Lift.Lists
public import AndersonEdge.Lift.Weighted
public import AndersonEdge.Lists.EdgeLists

/-!
# The lists in physical coordinates

§33.4 [sub:hybrid-4]: (20.5) [eq:L6] for the original columns of every list, from (20.5) for the
pushed columns on the lattice of the construction.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

/-! ### Real matrices acting on complex vectors -/

/-- A product of real matrices is the product of their complex forms, §33.4 [sub:hybrid-4]. -/
private lemma listLift_map_mul {α β γ : Type*} [Fintype β] (M : Matrix α β ℝ)
    (N : Matrix β γ ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- A bound of a real matrix on real vectors holds on complex vectors, §33.4 [sub:hybrid-4]. -/
private lemma listLift_norm {α β : Type*} [Fintype α] [Fintype β] {M : Matrix α β ℝ} {C : ℝ}
    (hM : ∀ v : β → ℝ, ∑ i, (M *ᵥ v) i ^ 2 ≤ C * ∑ j, v j ^ 2) (v : β → ℂ) :
    ∑ i, ‖(M.map Complex.ofReal *ᵥ v) i‖ ^ 2 ≤ C * ∑ j, ‖v j‖ ^ 2 := by
  have hre : ∀ i, ((M.map Complex.ofReal *ᵥ v) i).re = (M *ᵥ fun j => (v j).re) i := fun i => by
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.re_ofReal_mul]
  have him : ∀ i, ((M.map Complex.ofReal *ᵥ v) i).im = (M *ᵥ fun j => (v j).im) i := fun i => by
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.im_ofReal_mul]
  have hs : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [hs, hre, him, Finset.sum_add_distrib, mul_add]
  exact add_le_add (hM _) (hM _)

/-- `‖S₀Bv‖₁ ≤ √(C_wk)‖v‖` for `k` probability columns, §33.4 [sub:hybrid-4]. -/
theorem list_coeff {ι : Type} [Fintype ι] {k r : ℕ} {Cw : ℝ} {S₀ : Matrix ι (Fin k) ℝ}
    (h0 : ∀ x j, 0 ≤ S₀ x j) (h1 : ∀ j, ∑ x, S₀ x j = 1) {B : Matrix (Fin k) (Fin r) ℝ}
    (hB : ∀ v : Fin r → ℝ, ∑ j, (B *ᵥ v) j ^ 2 ≤ Cw * ∑ j, v j ^ 2) (v : Fin r → ℂ) :
    (∑ x, ‖((S₀ * B).map Complex.ofReal *ᵥ v) x‖) ^ 2 ≤ Cw * k * ∑ j, ‖v j‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : Fin k → ℂ, w = B.map Complex.ofReal *ᵥ v := ⟨_, rfl⟩
  have e : (S₀ * B).map Complex.ofReal *ᵥ v = S₀.map Complex.ofReal *ᵥ w := by
    rw [hw, mulVec_mulVec, listLift_map_mul]
  have row : ∀ x, ‖(S₀.map Complex.ofReal *ᵥ w) x‖ ≤ ∑ j, S₀ x j * ‖w j‖ := fun x => by
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [Matrix.map_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 x j)]
  have total : ∑ x, ‖(S₀.map Complex.ofReal *ᵥ w) x‖ ≤ ∑ j, ‖w j‖ := by
    refine (Finset.sum_le_sum fun x _ => row x).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, h1 j, one_mul]
  rw [e]
  have cs : (∑ j, ‖w j‖) ^ 2 ≤ k * ∑ j, ‖w j‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖w j‖)
    simpa only [Finset.card_univ, Fintype.card_fin] using this
  have hb := listLift_norm hB v
  rw [← hw] at hb
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) total 2).trans ?_
  refine cs.trans ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)).trans_eq ?_)
  ring

/-! ### The physical and the primed state -/

/-- A symmetric matrix with real entries is Hermitian, §33.4 [sub:hybrid-4]. -/
private lemma listLift_herm {α : Type*} {M : Matrix α α ℂ} (hT : Mᵀ = M)
    (hr : ∀ x y, (M x y).im = 0) : M.IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h1 : M y x = M x y := congrFun (congrFun hT x) y
  rw [h1, Complex.star_def]
  exact Complex.conj_eq_iff_im.2 (hr x y)

/-- A real symmetric block is symmetric, §33.4 [sub:hybrid-4]. -/
private lemma listLift_transpose {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ}
    (hM : RealSym M) : Mᵀ = M := by
  ext x y
  rw [transpose_apply, ← hM.1.apply x y, Complex.star_def]
  exact (Complex.conj_eq_iff_im.2 (hM.2 y x)).symm

/-- The physical base matrix of (23.3) [eq:G42] is symmetric with real entries. -/
private lemma listLift_base {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l')
    (hB : ∀ j, RealSym (P.Bl j)) : P.baseᵀ = P.base ∧ ∀ x y, (P.base x y).im = 0 := by
  have hhopT : (Anderson2D.hopping l)ᵀ = Anderson2D.hopping l := by
    have hr : ∀ x y, (Anderson2D.hopping l x y).im = 0 := fun x y => by
      simp only [Anderson2D.hopping, Matrix.of_apply]
      split_ifs <;> simp
    exact listLift_transpose ⟨hopping_isHermitian, hr⟩
  have hliftT : ∀ j, (liftMat P.a₀ (P.Bl j))ᵀ = liftMat P.a₀ (P.Bl j) := fun j => by
    unfold liftMat
    rw [transpose_mul, transpose_mul, transpose_transpose, listLift_transpose (hB j),
      Matrix.mul_assoc]
  have hU : ∀ x b, (liftU P.a₀ x b).im = 0 := fun x b => by
    simp only [liftU, Matrix.of_apply]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    · exact Complex.zero_im
  have hmul : ∀ {α β γ : Type} [Fintype β] (M : Matrix α β ℂ) (N : Matrix β γ ℂ),
      (∀ x y, (M x y).im = 0) → (∀ x y, (N x y).im = 0) → ∀ x y, ((M * N) x y).im = 0 := by
    intro α β γ _ M N hM hN x y
    rw [Matrix.mul_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun z _ => by rw [Complex.mul_im, hM, hN, mul_zero, zero_mul, add_zero]
  have hliftr : ∀ j x y, (liftMat P.a₀ (P.Bl j) x y).im = 0 := fun j => by
    unfold liftMat
    exact hmul _ _ (hmul _ _ hU (hB j).2) fun x y => hU y x
  constructor
  · unfold LiftData.base LiftData.resid residSum
    rw [transpose_sub, transpose_add, transpose_sum, diagonal_transpose, hhopT]
    simp only [hliftT]
  · intro x y
    have h1 : ((diagonal fun x => ((liftDiag P.a₀ P.q x : ℝ) : ℂ)) x y).im = 0 := by
      by_cases h : x = y
      · subst h
        simp
      · simp [diagonal_apply_ne _ h]
    have h2 : ((∑ j, liftMat P.a₀ (P.Bl j)) x y).im = 0 := by
      rw [Matrix.sum_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun j _ => hliftr j x y
    have h3 : (Anderson2D.hopping l x y).im = 0 := by
      simp only [Anderson2D.hopping, Matrix.of_apply]
      split_ifs <;> simp
    unfold LiftData.base LiftData.resid residSum
    rw [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im, h1, h2, h3, add_zero,
      sub_zero]

/-- The inverse of the pencil of a symmetric matrix is symmetric, §33.4 [sub:hybrid-4]. -/
private lemma listLift_inv_symm {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hT : Hᵀ = H) (E β : ℝ) (ν : Site l → ℂ) :
    ((fieldPencil H E β ν)⁻¹)ᵀ = (fieldPencil H E β ν)⁻¹ := by
  have e : (fieldPencil H E β ν)ᵀ = fieldPencil H E β ν := by
    rw [root_pencil_eq, transpose_sub, hT, diagonal_transpose]
  rw [transpose_nonsing_inv, e]

/-- A real diagonal potential keeps a matrix symmetric, §33.4 [sub:hybrid-4]. -/
private lemma listLift_ham_symm {l : ℕ} [NeZero l] {A : Matrix (Site l) (Site l) ℂ}
    (hA : Aᵀ = A) (X : Site l → ℝ) : (respHam' A X)ᵀ = respHam' A X := by
  unfold respHam'
  rw [transpose_add, hA, diagonal_transpose]

/-- The kernel of the physical state is the inverse of its pencil, §33.4 [sub:hybrid-4]. -/
private lemma listLift_G {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l') :
    P.dat.G = (fieldPencil (respHam' P.base P.X) (4 - P.d) P.dat.β P.dat.ν)⁻¹ := by
  simp only [LiftData.dat, stateData', stateG']

/-- The kernels of the two states of §23.3 [sub:warm-lift-3] are symmetric. -/
private lemma listLift_symm {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hH : P.Host c) : P.dat.Gᵀ = P.dat.G ∧ P.dat'.Gᵀ = P.dat'.G := by
  constructor
  · rw [listLift_G]
    exact listLift_inv_symm
      (listLift_ham_symm (listLift_base P hH.layers.real).1 P.X) _ _ _
  · have e : P.dat'.G = (fieldPencil (respHam' P.base' P.X') (4 - P.d') P.dat'.β P.dat'.ν)⁻¹ := by
      simp only [LiftData.dat', stateData', stateG']
    have hhop : (Anderson2D.hopping l')ᵀ = Anderson2D.hopping l' := by
      have hr : ∀ x y, (Anderson2D.hopping l' x y).im = 0 := fun x y => by
        simp only [Anderson2D.hopping, Matrix.of_apply]
        split_ifs <;> simp
      exact listLift_transpose ⟨hopping_isHermitian, hr⟩
    have hbase : P.base'ᵀ = P.base' := by
      unfold LiftData.base' residSum
      rw [transpose_sub, transpose_add, transpose_sum, diagonal_transpose, hhop]
      simp only [listLift_transpose (hH.layers.real _)]
    rw [e]
    exact listLift_inv_symm (listLift_ham_symm hbase P.X') _ _ _

/-- The mass scale and the width of the physical state at `s_w`, §23.3 [sub:warm-lift-3]. -/
private lemma listLift_state {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l')
    (hu : 1 ≤ P.u) (hh : 0 < P.h) : P.dat.m = P.u ∧ P.dat.β = P.h ^ 2 / P.u ^ 61 := by
  have hu0 : 0 < P.u := by linarith
  have hexp : Real.exp (-(60 * Real.log P.u)) = (P.u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log hu0]
  constructor
  · simp only [LiftData.dat, stateData']
    exact one_div_one_div _
  · have e : P.dat.β = warmBeta P.u P.h := by
      simp only [LiftData.dat, stateData']
      exact (point_scale (l := l) hu hh).2.1.symm
    rw [e]
    unfold warmBeta
    rw [hexp]
    field_simp

/-! ### The error of the lift -/

/-- Jensen's inequality for the weights `‖f z‖`, at the orders `2` and `4`, the sum over `x`
taken first: the step of Minkowski's inequality in §33.4 [sub:hybrid-4]. -/
private lemma listLift_young {ι κ : Type*} [Fintype ι] [Fintype κ] (E : ι → κ → ℂ) (f : κ → ℂ)
    {j : ℕ} {M : ℝ} (hj : j = 2 ∨ j = 4) (hM : ∀ z, ∑ x, ‖E x z‖ ^ j ≤ M) :
    ∑ x, ‖∑ z, E x z * f z‖ ^ j ≤ (∑ z, ‖f z‖) ^ j * M := by
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ z, ‖f z‖ := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  have two : ∀ b : κ → ℝ, (∀ z, 0 ≤ b z) →
      (∑ z, ‖f z‖ * b z) ^ 2 ≤ F * ∑ z, ‖f z‖ * b z ^ 2 := fun b hb => by
    rw [hF]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => norm_nonneg _)
      (fun z _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun z _ => le_of_eq ?_
    ring
  have key : ∀ x, ‖∑ z, E x z * f z‖ ^ j ≤ F ^ (j - 1) * ∑ z, ‖f z‖ * ‖E x z‖ ^ j := by
    intro x
    have h1 : ‖∑ z, E x z * f z‖ ≤ ∑ z, ‖f z‖ * ‖E x z‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun z _ => by rw [norm_mul, mul_comm])
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 j).trans ?_
    have h2 := two (fun z => ‖E x z‖) fun z => norm_nonneg _
    rcases hj with rfl | rfl
    · simpa only [Nat.add_one_sub_one, pow_one] using h2
    · have h3 := two (fun z => ‖E x z‖ ^ 2) fun z => sq_nonneg _
      simp only [← pow_mul, Nat.reduceMul] at h3
      have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
      rw [← pow_mul, mul_pow] at h4
      refine h4.trans ((mul_le_mul_of_nonneg_left h3 (sq_nonneg F)).trans_eq ?_)
      rw [show 4 - 1 = 3 from rfl]
      ring
  rw [← hF]
  refine (Finset.sum_le_sum fun x _ => key x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h5 : ∑ z, ∑ x, ‖f z‖ * ‖E x z‖ ^ j ≤ F * M := by
    rw [hF, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left h5 (pow_nonneg hF0 _)).trans_eq ?_
  rw [← mul_assoc, ← pow_succ, show j - 1 + 1 = j by omega]

/-- The error `RE_0f` of §33.4 [sub:hybrid-4], `E_0 = G − PG'Pᵗ`, for a source `f` of finite first
norm: the fourth norm and the second norm are at most `u^{−N}‖f‖₁`, by Minkowski's inequality and
(23.15) [eq:G54] at the orders `4` and `2`. No pointwise bound of `E_0` on the diagonal is used. -/
theorem list_error (c : LiftPar) (hc : c.Ok) (N : ℝ) (hN : 0 < N) :
    LiftFor c fun _ l _ _ _ P => P.MomIn' c 21 → ∀ f : Site l → ℂ,
      let g := fun x => ((Real.sqrt (P.dat.β * P.dat.y x) : ℝ) : ℂ) * ∑ z, P.err x z * f z
      ∑ x, ‖g x‖ ^ 4 / P.dat.mass x ≤ P.u ^ (-N) * (∑ z, ‖f z‖) ^ 4 ∧
        ∑ x, ‖g x‖ ^ 2 ≤ P.u ^ (-N) * (∑ z, ‖f z‖) ^ 2 := by
  obtain ⟨D, b₀, H⟩ := liftFor_and (lift_weighted c hc N hN) (lift_mass c hc 1 one_pos)
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨B₀, fun B hB _ => ?_⟩
  obtain ⟨u₀, H⟩ := H B hB 0
  refine ⟨max u₀ (max 1 (2 * c.Yp)), fun l l' _ _ P hu hP hmom f => ?_⟩
  intro g
  have hu' := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := (le_max_left _ _).trans hu'
  have huY : 2 * c.Yp ≤ P.u := (le_max_right _ _).trans hu'
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hW, hmass⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  have hw := hW (show P.MomIn' c (0 + 21) by rwa [Nat.zero_add])
  have hh := hP.grid.scale.mesh.1
  obtain ⟨hm, hβ⟩ := listLift_state P hu1 hh
  have hβ0 : 0 < P.dat.β := by rw [hβ]; positivity
  have hy : ∀ x, 0 < P.dat.y x := fun x =>
    lt_of_lt_of_le (by have := hc.center.1; positivity) (hmass x).2.2.1
  have herr : ∀ x z, P.err x z = P.err z x := fun x z => by
    obtain ⟨s1, s2⟩ := listLift_symm hP.host
    have e1 : P.dat.G x z = P.dat.G z x := congrFun (congrFun s1 z) x
    have e2 : P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ z) =
        P.dat'.G (fibreSite P.a₀ z) (fibreSite P.a₀ x) := congrFun (congrFun s2 _) _
    unfold LiftData.err
    rw [e1, e2]
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ z, ‖f z‖ := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN0 : 0 ≤ P.u ^ (-N) := Real.rpow_nonneg hu0.le _
  have col : ∀ j : ℕ, j = 2 ∨ j = 4 → ∀ z, ∑ x, ‖P.err x z‖ ^ j ≤ P.u ^ (-N) / P.h ^ 2 := by
    intro j hj z
    have hj' : j ∈ ({1, 2, 4} : Finset ℕ) := by
      rcases hj with rfl | rfl <;> decide
    have h1 := hw j hj' z
    simp only [pow_zero, one_mul] at h1
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_of_eq_of_le ?_ h1
    refine congrArg (P.h ^ 2 * ·) (Finset.sum_congr rfl fun x _ => ?_)
    rw [herr]
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ, v = fun x => ∑ z, P.err x z * f z := ⟨_, rfl⟩
  have sum2 : ∑ x, ‖v x‖ ^ 2 ≤ F ^ 2 * (P.u ^ (-N) / P.h ^ 2) := by
    rw [hv, hF]
    exact listLift_young P.err f (Or.inl rfl) (col 2 (Or.inl rfl))
  have sum4 : ∑ x, ‖v x‖ ^ 4 ≤ F ^ 4 * (P.u ^ (-N) / P.h ^ 2) := by
    rw [hv, hF]
    exact listLift_young P.err f (Or.inr rfl) (col 4 (Or.inr rfl))
  have gsq : ∀ x, ‖g x‖ ^ 2 = P.dat.β * P.dat.y x * ‖v x‖ ^ 2 := fun x => by
    have h1 : 0 ≤ P.dat.β * P.dat.y x := (mul_pos hβ0 (hy x)).le
    have h2 : g x = ((Real.sqrt (P.dat.β * P.dat.y x) : ℝ) : ℂ) * v x := by rw [hv]
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt h1]
  have g4 : ∀ x, ‖g x‖ ^ 4 / P.dat.mass x = P.dat.β * P.u * ‖v x‖ ^ 4 := fun x => by
    have h1 : P.dat.mass x = P.dat.β / P.u * P.dat.y x ^ 2 := by
      unfold RespData.mass RespData.h
      rw [hm]
    have h2 : ‖g x‖ ^ 4 = (‖g x‖ ^ 2) ^ 2 := by ring
    have := hy x
    rw [h2, gsq, h1]
    field_simp
  rw [← hF]
  constructor
  · simp only [g4]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left sum4 (mul_nonneg hβ0.le hu0.le)).trans ?_
    have e : P.dat.β * P.u * (F ^ 4 * (P.u ^ (-N) / P.h ^ 2)) =
        P.u ^ (-N) * F ^ 4 / P.u ^ 60 := by
      rw [hβ]
      field_simp
    rw [e]
    exact div_le_self (mul_nonneg hN0 (pow_nonneg hF0 _)) (one_le_pow₀ hu1)
  · simp only [gsq]
    have h1 : ∑ x, P.dat.β * P.dat.y x * ‖v x‖ ^ 2 ≤
        P.dat.β * (2 * c.Yp) * ∑ x, ‖v x‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmass x).2.2.2 hβ0.le) (sq_nonneg _)
    have hY : 0 ≤ 2 * c.Yp := by
      have := hc.center.1
      have := hc.center.2
      linarith
    refine h1.trans ((mul_le_mul_of_nonneg_left sum2 (mul_nonneg hβ0.le hY)).trans ?_)
    have e : P.dat.β * (2 * c.Yp) * (F ^ 2 * (P.u ^ (-N) / P.h ^ 2)) =
        P.u ^ (-N) * F ^ 2 * (2 * c.Yp / P.u ^ 61) := by
      rw [hβ]
      field_simp
    rw [e]
    refine mul_le_of_le_one_right (mul_nonneg hN0 (sq_nonneg _)) ?_
    rw [div_le_one (pow_pos hu0 _)]
    exact huY.trans (le_self_pow₀ hu1 (by norm_num))

/-! ### The main term -/

/-- From `r = 1 + O(η)` and `rq² = 1 + O(ε)` to `rq = 1 + O(η + ε)`: the near-one factor of
§33.4 [sub:hybrid-4]. -/
private lemma listLift_root {r q η ε : ℝ} (hq : 0 ≤ q) (hη : η ≤ 1) (hε : ε ≤ 1)
    (hr : |r - 1| ≤ η) (h : |r * q ^ 2 - 1| ≤ ε) : |r * q - 1| ≤ η + ε + η * ε := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hr
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨s1, s2⟩ := abs_le.1 h
  have hr0 : 0 ≤ r := by linarith
  have hs0 : 0 ≤ r * q ^ 2 := mul_nonneg hr0 (sq_nonneg _)
  have e : (r * q) ^ 2 = r * (r * q ^ 2) := by ring
  have up : (r * q) ^ 2 ≤ (1 + η) * (1 + ε) := by
    rw [e]
    exact mul_le_mul (by linarith) (by linarith) hs0 (by linarith)
  have low : (1 - η) * (1 - ε) ≤ (r * q) ^ 2 := by
    rw [e]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) hr0
  have ht : 0 ≤ r * q := mul_nonneg hr0 hq
  have h1 : |r * q - 1| ≤ |(r * q) ^ 2 - 1| := by
    rw [show (r * q) ^ 2 - 1 = (r * q - 1) * (r * q + 1) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ r * q + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  refine h1.trans (abs_le.2 ⟨?_, by linarith⟩)
  nlinarith [mul_nonneg hη0 hε0]

/-- The main term of §33.4 [sub:hybrid-4]: for a function `g'` on the lattice of the construction
the lift `R(g' ∘ a)` has the second norm and the weighted fourth norm of `R'g'`, up to `u^{−N}`. -/
theorem list_main (c : LiftPar) (hc : c.Ok) (N : ℝ) (hN : 0 < N) :
    LiftFor c fun _ l l' _ _ P => ∀ g' : Site l' → ℂ,
      let s := ∑ x : Site l, P.dat.β * P.dat.y x * ‖g' (fibreSite P.a₀ x)‖ ^ 2
      let s' := ∑ b, P.dat'.β * P.dat'.y b * ‖g' b‖ ^ 2
      |s - s'| ≤ P.u ^ (-N) * s' ∧
        ∑ x : Site l, (P.dat.β * P.dat.y x * ‖g' (fibreSite P.a₀ x)‖ ^ 2) ^ 2 / P.dat.mass x ≤
          (1 + P.u ^ (-N)) *
            ∑ b, (P.dat'.β * P.dat'.y b * ‖g' b‖ ^ 2) ^ 2 / P.dat'.mass b := by
  obtain ⟨D, b₀, H⟩ := lift_mass c hc (N + 1) (by linarith)
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ (N + 1), fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) j
  have hB' : N + 1 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ 17, fun l l' _ _ P hu hP g' => ?_⟩
  intro s s'
  have hu17 : 17 ≤ P.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have hmass := H l l' P ((le_max_left _ _).trans hu) hP
  obtain ⟨-, -, hν, -, hm', hβ'w⟩ := point_host hc hu1 hP.grid hP.host
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  obtain ⟨hm, hβ⟩ := listLift_state P hu1 hh
  have hβ' : P.dat'.β = P.h' ^ 2 / P.u ^ 61 := by
    have hexp : Real.exp (-(60 * Real.log P.u)) = (P.u ^ 60)⁻¹ := by
      rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
        Real.exp_log hu0]
    rw [hβ'w]
    unfold warmBeta
    rw [hexp]
    field_simp
  have hβ0 : 0 < P.dat.β := by rw [hβ]; positivity
  have hβ'0 : 0 < P.dat'.β := by rw [hβ']; positivity
  have hy : ∀ x, 0 < P.dat.y x := fun x =>
    lt_of_lt_of_le (by have := hc.center.1; positivity) (hmass x).2.2.1
  have hy' : ∀ b, 0 < P.dat'.y b := fun b => by
    unfold RespData.y
    rw [hν]
    exact hP.host.root.2.2 b
  have hcard : ∀ b, 0 < (fibreCard P.a₀ b : ℝ) := fun b => by
    obtain ⟨s1, hs1⟩ := hP.grid.map.onto b.1
    obtain ⟨s2, hs2⟩ := hP.grid.map.onto b.2
    have : 0 < fibreCard P.a₀ b := by
      unfold fibreCard
      exact Finset.card_pos.2 ⟨(s1, s2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Prod.ext hs1 hs2⟩⟩
    exact_mod_cast this
  -- the accuracies
  obtain ⟨e, he⟩ : ∃ e, e = P.u ^ (-(N + 1)) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ Real.rpow_nonneg hu0.le _
  have e1 : e ≤ 1 := he ▸ Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
  have heN : 17 * e ≤ P.u ^ (-N) := by
    have h1 : P.u ^ (-N) = P.u * e := by
      rw [he]
      have h2 := Real.rpow_add hu0 1 (-(N + 1))
      rw [Real.rpow_one, show (1 : ℝ) + -(N + 1) = -N by ring] at h2
      exact h2
    rw [h1]
    exact mul_le_mul_of_nonneg_right hu17 e0
  have hηe : P.η ≤ 8 * e := by
    refine hP.grid.tol.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hsmall : 8 * e ≤ 1 := by
    have h1 : P.u ^ (-N) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
    linarith
  have hcount : ∀ b, |P.h ^ 2 * (fibreCard P.a₀ b : ℝ) / P.h' ^ 2 - 1| ≤ 8 * e := fun b => by
    have h1 := hP.grid.map.count b
    have h2 : 0 < P.h' ^ 2 := by positivity
    rw [div_sub_one h2.ne', abs_div, abs_of_pos h2, div_le_iff₀ h2]
    exact h1.trans (mul_le_mul_of_nonneg_right hηe h2.le)
  have point : ∀ x, |P.dat.β * P.dat.y x * fibreCard P.a₀ (fibreSite P.a₀ x) -
      P.dat'.β * P.dat'.y (fibreSite P.a₀ x)| ≤
        P.u ^ (-N) * (P.dat'.β * P.dat'.y (fibreSite P.a₀ x)) := by
    intro x
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (fibreCard P.a₀ (fibreSite P.a₀ x) : ℝ) := ⟨_, rfl⟩
    obtain ⟨y, hyd⟩ : ∃ y, y = P.dat.y x := ⟨_, rfl⟩
    obtain ⟨y', hy'd⟩ : ∃ y', y' = P.dat'.y (fibreSite P.a₀ x) := ⟨_, rfl⟩
    have n0 : 0 < n := hn ▸ hcard _
    have y0 : 0 < y := hyd ▸ hy x
    have y'0 : 0 < y' := hy'd ▸ hy' _
    have emass : P.dat.mass x = P.h ^ 2 / P.u ^ 62 * y ^ 2 := by
      unfold RespData.mass RespData.h
      rw [hm, hβ, ← hyd]
      field_simp
    have echat : P.chat x = P.h' ^ 2 / P.u ^ 62 * y' ^ 2 / n := by
      unfold LiftData.chat RespData.mass RespData.h
      rw [hm', hβ', ← hy'd, ← hn]
      field_simp
    have h1 := (hmass x).2.1
    rw [← he, emass, echat] at h1
    have den : 0 < P.u ^ 62 * n := mul_pos (pow_pos hu0 _) n0
    have h2 : |P.h ^ 2 * n * y ^ 2 - P.h' ^ 2 * y' ^ 2| ≤ e * (P.h' ^ 2 * y' ^ 2) := by
      have a1 : P.h ^ 2 / P.u ^ 62 * y ^ 2 - P.h' ^ 2 / P.u ^ 62 * y' ^ 2 / n =
          (P.h ^ 2 * n * y ^ 2 - P.h' ^ 2 * y' ^ 2) / (P.u ^ 62 * n) := by
        field_simp
      have a2 : e * (P.h' ^ 2 / P.u ^ 62 * y' ^ 2 / n) =
          e * (P.h' ^ 2 * y' ^ 2) / (P.u ^ 62 * n) := by
        field_simp
      rw [a1, a2, abs_div, abs_of_pos den] at h1
      exact (div_le_div_iff_of_pos_right den).1 h1
    have t0 : 0 < P.h' ^ 2 * y' ^ 2 := by positivity
    have h3 : |P.h ^ 2 * n / P.h' ^ 2 * (y / y') ^ 2 - 1| ≤ e := by
      have a1 : P.h ^ 2 * n / P.h' ^ 2 * (y / y') ^ 2 - 1 =
          (P.h ^ 2 * n * y ^ 2 - P.h' ^ 2 * y' ^ 2) / (P.h' ^ 2 * y' ^ 2) := by
        field_simp
      rw [a1, abs_div, abs_of_pos t0, div_le_iff₀ t0]
      exact h2
    have h4 := listLift_root (div_nonneg y0.le y'0.le) hsmall e1 (hn ▸ hcount _) h3
    have h5 : 8 * e + e + 8 * e * e ≤ P.u ^ (-N) := by
      have := mul_le_mul_of_nonneg_left e1 e0
      linarith
    have h6 : P.dat.β * y * n - P.dat'.β * y' =
        P.dat'.β * y' * (P.h ^ 2 * n / P.h' ^ 2 * (y / y') - 1) := by
      rw [hβ, hβ']
      field_simp
    rw [← hyd, ← hy'd, ← hn, h6, abs_mul, abs_of_pos (mul_pos hβ'0 y'0), mul_comm (P.u ^ (-N))]
    exact mul_le_mul_of_nonneg_left (h4.trans h5) (mul_pos hβ'0 y'0).le
  have fib : ∀ b,
      |(∑ x with fibreSite P.a₀ x = b, P.dat.β * P.dat.y x) - P.dat'.β * P.dat'.y b| ≤
      P.u ^ (-N) * (P.dat'.β * P.dat'.y b) := by
    intro b
    have n0 := hcard b
    refine le_of_mul_le_mul_right ?_ n0
    have h1 : ((∑ x with fibreSite P.a₀ x = b, P.dat.β * P.dat.y x) - P.dat'.β * P.dat'.y b) *
        (fibreCard P.a₀ b : ℝ) = ∑ x with fibreSite P.a₀ x = b,
          (P.dat.β * P.dat.y x * fibreCard P.a₀ b - P.dat'.β * P.dat'.y b) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_mul, nsmul_eq_mul, sub_mul]
      unfold fibreCard
      ring
    rw [← abs_of_pos n0, ← abs_mul, h1, abs_of_pos n0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (P.u ^ (-N) * (P.dat'.β * P.dat'.y b))
      fun x hx => ?_).trans (by rw [nsmul_eq_mul, mul_comm]; rfl)
    have h2 := point x
    rw [(Finset.mem_filter.1 hx).2] at h2
    exact h2
  constructor
  · have hs : s = ∑ b, (∑ x with fibreSite P.a₀ x = b, P.dat.β * P.dat.y x) * ‖g' b‖ ^ 2 := by
      change ∑ x : Site l, P.dat.β * P.dat.y x * ‖g' (fibreSite P.a₀ x)‖ ^ 2 = _
      rw [← Finset.sum_fiberwise Finset.univ (fibreSite P.a₀)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
    have hs' : P.u ^ (-N) * s' = ∑ b, P.u ^ (-N) * (P.dat'.β * P.dat'.y b) * ‖g' b‖ ^ 2 := by
      change P.u ^ (-N) * ∑ b, P.dat'.β * P.dat'.y b * ‖g' b‖ ^ 2 = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hs', hs]
    change |_ - ∑ b, P.dat'.β * P.dat'.y b * ‖g' b‖ ^ 2| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖g' b‖)]
    exact mul_le_mul_of_nonneg_right (fib b) (sq_nonneg _)
  · have t1 : ∀ x, (P.dat.β * P.dat.y x * ‖g' (fibreSite P.a₀ x)‖ ^ 2) ^ 2 / P.dat.mass x =
        P.dat.β * P.u * ‖g' (fibreSite P.a₀ x)‖ ^ 4 := fun x => by
      have h1 : P.dat.mass x = P.dat.β / P.u * P.dat.y x ^ 2 := by
        unfold RespData.mass RespData.h
        rw [hm]
      have := hy x
      rw [h1]
      field_simp
    have t2 : ∀ b, (P.dat'.β * P.dat'.y b * ‖g' b‖ ^ 2) ^ 2 / P.dat'.mass b =
        P.dat'.β * P.u * ‖g' b‖ ^ 4 := fun b => by
      have h1 : P.dat'.mass b = P.dat'.β / P.u * P.dat'.y b ^ 2 := by
        unfold RespData.mass RespData.h
        rw [hm']
      have := hy' b
      rw [h1]
      field_simp
    simp only [t1, t2]
    rw [← Finset.sum_fiberwise Finset.univ (fibreSite P.a₀), Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h1 : ∑ x with fibreSite P.a₀ x = b, P.dat.β * P.u * ‖g' (fibreSite P.a₀ x)‖ ^ 4 =
        (fibreCard P.a₀ b : ℝ) * (P.dat.β * P.u * ‖g' b‖ ^ 4) := by
      rw [Finset.sum_congr rfl (g := fun _ => P.dat.β * P.u * ‖g' b‖ ^ 4)
        fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
      rfl
    have h2 : (fibreCard P.a₀ b : ℝ) * P.dat.β ≤ (1 + P.u ^ (-N)) * P.dat'.β := by
      have a1 := (abs_le.1 (hcount b)).2
      have a2 : P.h ^ 2 * (fibreCard P.a₀ b : ℝ) / P.h' ^ 2 ≤ 1 + P.u ^ (-N) := by
        linarith
      rw [div_le_iff₀ (by positivity)] at a2
      rw [hβ, hβ', ← mul_div_assoc, ← mul_div_assoc, mul_comm (fibreCard P.a₀ b : ℝ)]
      exact div_le_div_of_nonneg_right a2 (pow_nonneg hu0.le _)
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_right h2
      (mul_nonneg hu0.le (pow_nonneg (norm_nonneg (g' b)) 4))
    refine le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring))

/-! ### The whitening -/

/-- The quadratic form of `BᵗNB`, §33.4 [sub:hybrid-4]. -/
private lemma listLift_quad {α β : Type*} [Fintype α] [Fintype β] (B : Matrix α β ℝ)
    (N : Matrix α α ℝ) (v : β → ℝ) : v ⬝ᵥ ((Bᵀ * N * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (N *ᵥ (B *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The sum of the squares as a dot product, §33.4 [sub:hybrid-4]. -/
private lemma listLift_sq {α : Type*} [Fintype α] (v : α → ℝ) : ∑ j, v j ^ 2 = v ⬝ᵥ v :=
  Finset.sum_congr rfl fun _ _ => sq _

/-- The real whitening at the end of §33.4 [sub:hybrid-4]: a real symmetric matrix within `ε ≤ 1/2`
of the identity has a real symmetric `R` with `RAR = 1` and `‖Rv‖² ≤ (1 + 2ε)‖v‖²`. -/
theorem list_white {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) {ε : ℝ}
    (hε : 0 ≤ ε ∧ ε ≤ 1 / 2)
    (h : ∀ v : Fin r → ℝ, |v ⬝ᵥ (A *ᵥ v) - ∑ j, v j ^ 2| ≤ ε * ∑ j, v j ^ 2) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ, R.IsHermitian ∧ R * A * R = 1 ∧
      ∀ v : Fin r → ℝ, ∑ j, (R *ᵥ v) j ^ 2 ≤ (1 + 2 * ε) * ∑ j, v j ^ 2 := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin r) (Fin r) ℝ, U = (hA.eigenvectorUnitary : Matrix _ _ ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin r → ℝ, d = hA.eigenvalues := ⟨_, rfl⟩
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : Uᵀ * U = 1 := by
    rw [← hstar, hU]
    exact Unitary.coe_star_mul_self _
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hUU
  have hdec : A = U * diagonal d * Uᵀ := by
    have h1 := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← hU, hstar, ← hd, RCLike.ofReal_real_eq_id,
      Function.id_comp] at h1
    exact h1
  have prod : ∀ M N : Matrix (Fin r) (Fin r) ℝ,
      (U * M * Uᵀ) * (U * N * Uᵀ) = U * (M * N) * Uᵀ := fun M N => by
    calc _ = U * M * (Uᵀ * U) * N * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have eig : ∀ i, |d i - 1| ≤ ε := fun i => by
    obtain ⟨w, hw⟩ : ∃ w : Fin r → ℝ, w = Pi.single i 1 := ⟨_, rfl⟩
    have h1 : Uᵀ * A * U = diagonal d := by
      calc Uᵀ * A * U = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by
            rw [hdec]; simp only [Matrix.mul_assoc]
        _ = diagonal d := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    have h2 : (U *ᵥ w) ⬝ᵥ (A *ᵥ (U *ᵥ w)) = d i := by
      rw [← listLift_quad, h1, hw, single_one_dotProduct, mulVec_diagonal, Pi.single_eq_same,
        mul_one]
    have h3 : ∑ j, (U *ᵥ w) j ^ 2 = 1 := by
      have a1 := listLift_quad U 1 w
      rw [Matrix.mul_one, hUU, one_mulVec, one_mulVec] at a1
      rw [listLift_sq, ← a1, hw, single_one_dotProduct, Pi.single_eq_same]
    have h4 := h (U *ᵥ w)
    rwa [h2, h3, mul_one] at h4
  have dlow : ∀ i, 1 - ε ≤ d i := fun i => by
    have := (abs_le.1 (eig i)).1
    linarith
  have dpos : ∀ i, 0 < d i := fun i => by
    have := dlow i
    linarith [hε.2]
  obtain ⟨t, ht⟩ : ∃ t : Fin r → ℝ, t = fun i => (Real.sqrt (d i))⁻¹ := ⟨_, rfl⟩
  have htt : ∀ i, t i * t i = (d i)⁻¹ := fun i => by
    rw [ht]
    simp only
    rw [← mul_inv, Real.mul_self_sqrt (dpos i).le]
  have hsym : (U * diagonal t * Uᵀ)ᵀ = U * diagonal t * Uᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  refine ⟨U * diagonal t * Uᵀ, ?_, ?_, fun v => ?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, hsym]
  · have h1 : diagonal t * diagonal d * diagonal t = (1 : Matrix (Fin r) (Fin r) ℝ) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      refine congrArg diagonal (funext fun i => ?_)
      rw [mul_right_comm, htt, inv_mul_cancel₀ (dpos i).ne']
    rw [hdec, prod, prod, h1, Matrix.mul_one, hUU']
  · obtain ⟨w, hw⟩ : ∃ w : Fin r → ℝ, w = Uᵀ *ᵥ v := ⟨_, rfl⟩
    have h1 : ∑ j, ((U * diagonal t * Uᵀ) *ᵥ v) j ^ 2 = ∑ i, (d i)⁻¹ * w i ^ 2 := by
      have a1 := listLift_quad (U * diagonal t * Uᵀ) 1 v
      rw [Matrix.mul_one, hsym, one_mulVec, prod, diagonal_mul_diagonal] at a1
      rw [listLift_sq, ← a1]
      have a2 := listLift_quad Uᵀ (diagonal fun i => t i * t i) v
      rw [transpose_transpose] at a2
      rw [a2, ← hw]
      simp only [dotProduct, mulVec_diagonal, htt]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, w i ^ 2 = ∑ j, v j ^ 2 := by
      have a1 := listLift_quad Uᵀ 1 v
      rw [transpose_transpose, Matrix.mul_one, hUU', one_mulVec, one_mulVec] at a1
      rw [listLift_sq, listLift_sq, hw, ← a1]
    have h3 : ∀ i, (d i)⁻¹ ≤ 1 + 2 * ε := fun i => by
      rw [inv_le_iff_one_le_mul₀ (dpos i)]
      have a1 := mul_le_mul_of_nonneg_left (dlow i) (by linarith [hε.1] : 0 ≤ 1 + 2 * ε)
      have a2 := mul_nonneg hε.1 (by linarith [hε.2] : 0 ≤ 1 - 2 * ε)
      nlinarith
    rw [h1, ← h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h3 i) (sq_nonneg _)

/-! ### The lists -/

/-- (20.5) [eq:L6] weakens with the constants. -/
theorem listOut_mono {l : ℕ} [NeZero l] {k : ℕ} {d : RespData l} {S₀ : Matrix (Site l) (Fin k) ℝ}
    {cw Cw cw' Cw' : ℝ} (hc : cw' ≤ cw) (hC : Cw ≤ Cw') (h : ListOut d S₀ cw Cw) :
    ListOut d S₀ cw' Cw' := by
  obtain ⟨r, B, hr, hB, hU, hG, h4⟩ := h
  have hlog : 0 ≤ (k : ℝ) / Real.log (2 + k) := by
    refine div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  refine ⟨r, B, (mul_le_mul_of_nonneg_right hc hlog).trans hr, fun v => ?_, hU, hG, fun v => ?_⟩
  · exact (hB v).trans
      (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact (h4 v).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

/-- Ward's identity for the pencil of a real symmetric matrix at a field with positive imaginary
part, `G*[β Im ν]G = Im G`: the Gram matrix of §33.4 [sub:hybrid-4] is real. -/
private lemma listLift_ward {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : H.IsHermitian) (hT : Hᵀ = H) (E : ℝ) {β : ℝ} (hβ : 0 < β) {ν : Site l → ℂ}
    (hν : ∀ x, 0 < (ν x).im) :
    ((fieldPencil H E β ν)⁻¹)ᴴ * diagonal (fun x => ((β * (ν x).im : ℝ) : ℂ)) *
        (fieldPencil H E β ν)⁻¹ = ((fieldPencil H E β ν)⁻¹.map Complex.im).map Complex.ofReal := by
  have hsym := listLift_inv_symm hT E β ν
  have hu : IsUnit (fieldPencil H E β ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hH hβ hν)
  obtain ⟨M, hM⟩ : ∃ M, M = fieldPencil H E β ν := ⟨_, rfl⟩
  rw [← hM] at hu hsym ⊢
  have h1 : M * M⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : M⁻¹ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have h3 : Mᴴ - M = (2 * Complex.I) • diagonal (fun x => ((β * (ν x).im : ℝ) : ℂ)) := by
    rw [hM, root_pencil_eq, conjTranspose_sub, hH.eq, diagonal_conjTranspose,
      sub_sub_sub_cancel_left, diagonal_sub, ← diagonal_smul]
    refine congrArg diagonal (funext fun z => ?_)
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    have := Complex.sub_conj (ν z)
    push_cast at this ⊢
    linear_combination (β : ℂ) * this
  have h4 : M⁻¹ᴴ * (Mᴴ - M) * M⁻¹ = M⁻¹ - M⁻¹ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [h3, Matrix.mul_smul, Matrix.smul_mul] at h4
  ext x y
  have h5 := congrFun (congrFun h4 x) y
  rw [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul] at h5
  have h6 : M⁻¹ y x = M⁻¹ x y := congrFun (congrFun hsym x) y
  rw [h6, Complex.star_def, Complex.sub_conj] at h5
  have h7 : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine mul_left_cancel₀ h7 (h5.trans ?_)
  rw [Matrix.map_apply, Matrix.map_apply]
  push_cast
  ring

/-- `U*U` of the source `U = RGS` of (20.5) [eq:L6] is the real Gram matrix `Sᵗ(Im G)S`,
§33.4 [sub:hybrid-4]. -/
private lemma listLift_gram {l k : ℕ} [NeZero l] (d : RespData l)
    (T : Matrix (Site l) (Fin k) ℝ) (hy : ∀ x, 0 ≤ d.β * d.y x)
    (hW : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) :
    (Stage.srcU d T)ᴴ * Stage.srcU d T = (Stage.srcGram d T).map Complex.ofReal := by
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Site l) (Site l) ℂ,
    R = diagonal fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hRh : Rᴴ = R := by
    rw [hR, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun x => ?_)
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hRR : R * R = diagonal fun x => ((d.β * d.y x : ℝ) : ℂ) := by
    rw [hR, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun x => ?_)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x)]
  have hTh : (T.map Complex.ofReal)ᴴ = Tᵀ.map Complex.ofReal := by
    ext i j
    rw [conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal, transpose_apply]
  have e : Stage.srcU d T = R * d.G * T.map Complex.ofReal := by rw [hR]; rfl
  unfold Stage.srcGram
  rw [e, conjTranspose_mul, conjTranspose_mul, hRh, hTh, listLift_map_mul, listLift_map_mul,
    ← hW, ← hRR]
  simp only [Matrix.mul_assoc]

/-- The fourth power of a sum with a small weight on the second term, §33.4 [sub:hybrid-4]. -/
private lemma listLift_four {t : ℝ} (ht : 0 < t) (a b : ℂ) :
    ‖a + b‖ ^ 4 ≤ (1 + t) ^ 3 * ‖a‖ ^ 4 + (1 + 1 / t) ^ 3 * ‖b‖ ^ 4 := by
  have ht1 : 0 < 1 + t := by linarith
  have hx : (1 + t) * ‖a‖ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (mul_nonneg ht1.le (norm_nonneg _))
  have hy : (1 + 1 / t) * ‖b‖ ∈ Set.Ici (0 : ℝ) :=
    Set.mem_Ici.2 (mul_nonneg (add_nonneg zero_le_one (one_div_nonneg.2 ht.le)) (norm_nonneg _))
  have h := (convexOn_pow (𝕜 := ℝ) 4).2 hx hy (one_div_nonneg.2 ht1.le)
    (div_nonneg ht.le ht1.le) (by field_simp : 1 / (1 + t) + t / (1 + t) = 1)
  simp only [smul_eq_mul] at h
  have e1 : 1 / (1 + t) * ((1 + t) * ‖a‖) + t / (1 + t) * ((1 + 1 / t) * ‖b‖) = ‖a‖ + ‖b‖ := by
    field_simp
    ring
  have e2 : 1 / (1 + t) * ((1 + t) * ‖a‖) ^ 4 + t / (1 + t) * ((1 + 1 / t) * ‖b‖) ^ 4 =
      (1 + t) ^ 3 * ‖a‖ ^ 4 + (1 + 1 / t) ^ 3 * ‖b‖ ^ 4 := by
    field_simp
    ring
  rw [e1, e2] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 4).trans h

/-- The constants of the fourth norm after the whitening, §33.4 [sub:hybrid-4]: they change by at
most the factor two. -/
private lemma listLift_num {u Cw k W V M E : ℝ} (hu : 16 ≤ u) (hC1 : 1 ≤ Cw) (hCu : Cw ≤ u)
    (hk0 : 0 ≤ k) (hk : k ≤ u) (hW0 : 0 ≤ W) (hW : W ≤ (1 + 2 * u⁻¹) * V)
    (hM : M ≤ (1 + (u ^ 8)⁻¹) * (Cw * W ^ 2)) (hE : E ≤ (u ^ 8)⁻¹ * (Cw * k * W) ^ 2) :
    (1 + u⁻¹) ^ 3 * M + (1 + 1 / u⁻¹) ^ 3 * E ≤ 2 * Cw * V ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hC0 : 0 ≤ Cw := by linarith
  have hi0 : 0 ≤ u⁻¹ := (inv_pos.2 hu0).le
  have hi : u⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hu
  have h8 : (u ^ 8)⁻¹ ≤ (16 ^ 8)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hu 8)
  have h80 : 0 ≤ (u ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hu0.le _)
  have a1 : (1 + u⁻¹) ^ 3 * (1 + (u ^ 8)⁻¹) ≤ 121 / 100 := by
    refine (mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith : 1 + u⁻¹ ≤ 17 / 16) 3)
      (by linarith : 1 + (u ^ 8)⁻¹ ≤ 1 + (16 ^ 8)⁻¹) (by linarith) (by positivity)).trans
      (by norm_num)
  have a2 : (1 + 1 / u⁻¹) ^ 3 * (u ^ 8)⁻¹ * (Cw * k ^ 2) ≤ 1 / 100 := by
    rw [one_div, inv_inv]
    have b1 : (1 + u) ^ 3 ≤ (17 / 16 * u) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have b2 : Cw * k ^ 2 ≤ u ^ 3 := by
      have := mul_le_mul hCu (pow_le_pow_left₀ hk0 hk 2) (sq_nonneg k) hu0.le
      exact this.trans_eq (by ring)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right b1 h80) b2
      (mul_nonneg hC0 (sq_nonneg _)) (mul_nonneg (by positivity) h80)).trans ?_
    have e : (17 / 16 * u) ^ 3 * (u ^ 8)⁻¹ * u ^ 3 = (17 / 16) ^ 3 * (u ^ 2)⁻¹ := by
      field_simp
    rw [e]
    have b3 : (u ^ 2)⁻¹ ≤ (16 ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hu 2)
    exact (mul_le_mul_of_nonneg_left b3 (by positivity)).trans (by norm_num)
  have hT : 0 ≤ Cw * W ^ 2 := mul_nonneg hC0 (sq_nonneg _)
  have c1 : (1 + u⁻¹) ^ 3 * M ≤ 121 / 100 * (Cw * W ^ 2) := by
    refine (mul_le_mul_of_nonneg_left hM (pow_nonneg (by linarith) 3)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right a1 hT
  have c2 : (1 + 1 / u⁻¹) ^ 3 * E ≤ 1 / 100 * (Cw * W ^ 2) := by
    have p : 0 ≤ (1 + 1 / u⁻¹) ^ 3 := by
      rw [one_div, inv_inv]
      exact pow_nonneg (by linarith) 3
    refine (mul_le_mul_of_nonneg_left hE p).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right a2 hT)
    ring
  have c3 : W ^ 2 ≤ (9 / 8 * V) ^ 2 := by
    have d1 : 0 ≤ V := by
      by_contra h
      have := mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < 1 + 2 * u⁻¹) (not_le.1 h)
      linarith
    refine pow_le_pow_left₀ hW0 (hW.trans (mul_le_mul_of_nonneg_right ?_ d1)) 2
    linarith
  have c4 := mul_le_mul_of_nonneg_left c3 hC0
  have c5 : 0 ≤ Cw * V ^ 2 := mul_nonneg hC0 (sq_nonneg _)
  linarith

/-- The pushed columns of `S₀B` at a complex vector are the sums over the fibers, §23.3
[sub:warm-lift-3]. -/
private lemma listLift_push {l l' k r : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    (S₀ : Matrix (Site l) (Fin k) ℝ) (B : Matrix (Fin k) (Fin r) ℝ) (w : Fin r → ℂ)
    (b : Site l') :
    ((pushList a₀ S₀ * B).map Complex.ofReal *ᵥ w) b =
      ∑ z with fibreSite a₀ z = b, ((S₀ * B).map Complex.ofReal *ᵥ w) z := by
  have e : ∀ j, (pushList a₀ S₀ * B) b j = ∑ z with fibreSite a₀ z = b, (S₀ * B) z j := fun j => by
    simp only [Matrix.mul_apply, pushList, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simp only [mulVec, dotProduct, Matrix.map_apply, e, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- (20.5) [eq:L6] in the actual physical coordinates, §33.4 [sub:hybrid-4], for every list of at
most `u` probability columns: from the pushed list with the constants `c_w, C_w` one gets the
original list with `c_w, 2C_w`. The number of directions does not change. -/
theorem listOut_lift (c : LiftPar) (hc : c.Ok) :
    LiftFor c fun _ l _ _ _ P => P.MomIn' c 21 → ∀ (k : ℕ) (S₀ : Matrix (Site l) (Fin k) ℝ)
      (cw Cw : ℝ), (∀ x j, 0 ≤ S₀ x j) → (∀ j, ∑ x, S₀ x j = 1) → (k : ℝ) ≤ P.u →
      1 ≤ Cw → Cw ≤ P.u → ListOut P.dat' (pushList P.a₀ S₀) cw Cw →
        ListOut P.dat S₀ cw (2 * Cw) := by
  obtain ⟨C₀, -, hX⟩ := lift_exact c hc
  obtain ⟨D, b₀, H⟩ := liftFor_and (hX 3 (by norm_num))
    (liftFor_and (list_error c hc 8 (by norm_num))
      (liftFor_and (list_main c hc 8 (by norm_num)) (lift_mass c hc 1 one_pos)))
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨B₀, fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B hB j
  refine ⟨max u₀ 16, fun l l' _ _ P hu hP hmom k S₀ cw Cw h0 h1 hk hC1 hCu hL => ?_⟩
  obtain ⟨r, Bm, hr, hB, -, hGram, h4⟩ := hL
  have hu16 : 16 ≤ P.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hout, herr, hmain, hmass⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  -- the two states
  have hh := hP.grid.scale.mesh.1
  obtain ⟨hm, hβ⟩ := listLift_state P hu1 hh
  have hβ0 : 0 < P.dat.β := by rw [hβ]; positivity
  have hy : ∀ x, 0 < P.dat.y x := fun x =>
    lt_of_lt_of_le (by have := hc.center.1; positivity) (hmass x).2.2.1
  have hmpos : ∀ x, 0 < P.dat.mass x := fun x => by
    have := hy x
    unfold RespData.mass RespData.h
    rw [hm]
    positivity
  have hsym := (listLift_symm hP.host).1
  have hbase := listLift_base P hP.host.layers.real
  have hham : (respHam' P.base P.X).IsHermitian := by
    refine listLift_herm (listLift_ham_symm hbase.1 P.X) fun x y => ?_
    have h2 : ((diagonal fun x => ((P.X x : ℝ) : ℂ)) x y).im = 0 := by
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp [diagonal_apply_ne _ hxy]
    rw [respHam', Matrix.add_apply, Complex.add_im, hbase.2 x y, h2, add_zero]
  have hW : P.dat.Gᴴ * diagonal (fun x => ((P.dat.β * P.dat.y x : ℝ) : ℂ)) * P.dat.G =
      (P.dat.G.map Complex.im).map Complex.ofReal := by
    have := listLift_ward hham (listLift_ham_symm hbase.1 P.X) (4 - P.d) hβ0 (ν := P.dat.ν) hy
    rw [← listLift_G] at this
    exact this
  -- the Gram matrix of the physical source with the pushed coefficients
  obtain ⟨A, hAd⟩ : ∃ A, A = Stage.srcGram P.dat (S₀ * Bm) := ⟨_, rfl⟩
  have hIm : (P.dat.G.map Complex.im)ᵀ = P.dat.G.map Complex.im := by
    rw [← transpose_map, hsym]
  have hsymT : ∀ T : Matrix (Site l) (Fin r) ℝ,
      (Tᵀ * P.dat.G.map Complex.im * T)ᵀ = Tᵀ * P.dat.G.map Complex.im * T := fun T => by
    rw [transpose_mul, transpose_mul, transpose_transpose, hIm, Matrix.mul_assoc]
  have hA : A.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, hAd]
    exact hsymT _
  have hform : ∀ v : Fin r → ℝ, |v ⬝ᵥ (A *ᵥ v) - ∑ j, v j ^ 2| ≤ P.u⁻¹ * ∑ j, v j ^ 2 := by
    intro v
    have quad : ∀ {n : ℕ} [NeZero n] (d : RespData n) (S : Matrix (Site n) (Fin k) ℝ),
        v ⬝ᵥ (Stage.srcGram d (S * Bm) *ᵥ v) =
          (Bm *ᵥ v) ⬝ᵥ ((Sᵀ * d.G.map Complex.im * S) *ᵥ (Bm *ᵥ v)) := by
      intro n _ d S
      rw [← listLift_quad]
      unfold Stage.srcGram
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    have g := gram_lift (a₀ := P.a₀) hout.entries.im h0 h1 (Bm *ᵥ v)
    rw [← quad P.dat S₀, ← quad P.dat' (pushList P.a₀ S₀), hGram, one_mulVec, ← listLift_sq,
      ← hAd] at g
    refine g.trans ?_
    have e3 : P.u ^ (-(3 : ℝ)) = (P.u ^ 3)⁻¹ := by
      rw [Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hv : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : (k : ℝ) * P.u ^ (-(3 : ℝ)) * Cw ≤ P.u⁻¹ := by
      rw [e3]
      have a1 := mul_le_mul hk hCu (by linarith) hu0.le
      have a2 := mul_le_mul_of_nonneg_right a1 (inv_nonneg.2 (pow_nonneg hu0.le 3))
      refine le_trans (le_of_eq (by ring)) (a2.trans_eq ?_)
      field_simp
    calc (k : ℝ) * P.u ^ (-(3 : ℝ)) * ∑ j, (Bm *ᵥ v) j ^ 2
        ≤ (k : ℝ) * P.u ^ (-(3 : ℝ)) * (Cw * ∑ j, v j ^ 2) :=
          mul_le_mul_of_nonneg_left (hB v)
            (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hu0.le _))
      _ = (k : ℝ) * P.u ^ (-(3 : ℝ)) * Cw * ∑ j, v j ^ 2 := by ring
      _ ≤ P.u⁻¹ * ∑ j, v j ^ 2 := mul_le_mul_of_nonneg_right h3 hv
  have hinv : P.u⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hu16
  obtain ⟨R, hR, hRAR, hRb⟩ := list_white hA
    (ε := P.u⁻¹) ⟨(inv_pos.2 hu0).le, hinv.trans (by norm_num)⟩ hform
  have hRT : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hR
  have hG1 : Stage.srcGram P.dat (S₀ * (Bm * R)) = 1 := by
    have e : Stage.srcGram P.dat (S₀ * Bm * R) = Rᵀ * Stage.srcGram P.dat (S₀ * Bm) * R := by
      unfold Stage.srcGram
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S₀, e, hRT, ← hAd]
    exact hRAR
  refine ⟨r, Bm * R, hr, fun v => ?_, ?_, hG1, fun v => ?_⟩
  · rw [← mulVec_mulVec]
    refine (hB _).trans ?_
    have hv : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : (1 + 2 * P.u⁻¹) * ∑ j, v j ^ 2 ≤ 2 * ∑ j, v j ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hv
    exact (mul_le_mul_of_nonneg_left ((hRb v).trans h2) (by linarith)).trans_eq (by ring)
  · rw [listLift_gram P.dat _ (fun x => (mul_pos hβ0 (hy x)).le) hW, hG1]
    exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  -- the fourth norm
  obtain ⟨w, hw⟩ : ∃ w : Fin r → ℂ, w = R.map Complex.ofReal *ᵥ v := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℂ, f = (S₀ * Bm).map Complex.ofReal *ᵥ w := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : Site l' → ℂ,
    g' = P.dat'.G *ᵥ ((pushList P.a₀ S₀ * Bm).map Complex.ofReal *ᵥ w) := ⟨_, rfl⟩
  have srcv : ∀ {n m : ℕ} [NeZero n] (d : RespData n) (S : Matrix (Site n) (Fin m) ℝ)
      (z : Fin m → ℂ) (x : Site n), (Stage.srcU d S *ᵥ z) x =
        ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * (d.G *ᵥ (S.map Complex.ofReal *ᵥ z)) x := by
    intro n m _ d S z x
    unfold Stage.srcU
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  have split : ∀ x, (P.dat.G *ᵥ f) x = g' (fibreSite P.a₀ x) + ∑ z, P.err x z * f z := by
    intro x
    have a1 : g' (fibreSite P.a₀ x) =
        ∑ z, P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ z) * f z := by
      rw [hg']
      simp only [mulVec, dotProduct]
      rw [← Finset.sum_fiberwise Finset.univ (fibreSite P.a₀)
        fun z => P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ z) * f z]
      refine Finset.sum_congr rfl fun b _ => ?_
      have a2 := listLift_push P.a₀ S₀ Bm w b
      rw [← hf] at a2
      simp only [mulVec, dotProduct] at a2
      rw [a2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2]
    rw [a1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold LiftData.err
    ring
  obtain ⟨mn, hmn⟩ : ∃ mn : Site l → ℂ, mn = fun x =>
    ((Real.sqrt (P.dat.β * P.dat.y x) : ℝ) : ℂ) * g' (fibreSite P.a₀ x) := ⟨_, rfl⟩
  obtain ⟨er, her⟩ : ∃ er : Site l → ℂ, er = fun x =>
    ((Real.sqrt (P.dat.β * P.dat.y x) : ℝ) : ℂ) * ∑ z, P.err x z * f z := ⟨_, rfl⟩
  have hUv : ∀ x, (Stage.srcU P.dat (S₀ * (Bm * R)) *ᵥ v) x = mn x + er x := by
    intro x
    have a1 : (S₀ * (Bm * R)).map Complex.ofReal *ᵥ v = f := by
      rw [hf, hw, ← Matrix.mul_assoc, listLift_map_mul, mulVec_mulVec]
    rw [srcv, a1, split, hmn, her, mul_add]
  have e8 : P.u ^ (-(8 : ℝ)) = (P.u ^ 8)⁻¹ := by
    rw [Real.rpow_neg hu0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hM : ∑ x, ‖mn x‖ ^ 4 / P.dat.mass x ≤
      (1 + (P.u ^ 8)⁻¹) * (Cw * (∑ j, ‖w j‖ ^ 2) ^ 2) := by
    have a1 : ∀ x, ‖mn x‖ ^ 4 =
        (P.dat.β * P.dat.y x * ‖g' (fibreSite P.a₀ x)‖ ^ 2) ^ 2 := fun x => by
      have b1 : ‖mn x‖ ^ 2 = P.dat.β * P.dat.y x * ‖g' (fibreSite P.a₀ x)‖ ^ 2 := by
        rw [hmn]
        simp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (mul_pos hβ0 (hy x)).le]
      rw [← b1, ← pow_mul]
    obtain ⟨-, -, hν, -, -, hβ'w⟩ := point_host hc hu1 hP.grid hP.host
    have hy' : ∀ b, 0 ≤ P.dat'.β * P.dat'.y b := fun b => by
      have b1 : 0 < P.dat'.y b := by
        unfold RespData.y
        rw [hν]
        exact hP.host.root.2.2 b
      have b2 : 0 < P.dat'.β := by
        rw [hβ'w]
        unfold warmBeta
        have := hP.grid.scale'.mesh.1
        positivity
      exact (mul_pos b2 b1).le
    have a2 : ∀ b, (P.dat'.β * P.dat'.y b * ‖g' b‖ ^ 2) ^ 2 =
        ‖(Stage.srcU P.dat' (pushList P.a₀ S₀ * Bm) *ᵥ w) b‖ ^ 4 := fun b => by
      have b1 : ‖(Stage.srcU P.dat' (pushList P.a₀ S₀ * Bm) *ᵥ w) b‖ ^ 2 =
          P.dat'.β * P.dat'.y b * ‖g' b‖ ^ 2 := by
        rw [srcv, ← hg', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (hy' b)]
      rw [← b1, ← pow_mul]
    have a3 := (hmain g').2
    simp only [← a1, a2] at a3
    rw [← e8]
    exact a3.trans (mul_le_mul_of_nonneg_left (h4 w)
      (add_nonneg zero_le_one (Real.rpow_nonneg hu0.le _)))
  have hE : ∑ x, ‖er x‖ ^ 4 / P.dat.mass x ≤
      (P.u ^ 8)⁻¹ * (Cw * k * ∑ j, ‖w j‖ ^ 2) ^ 2 := by
    have a1 : ∑ x, ‖er x‖ ^ 4 / P.dat.mass x ≤ P.u ^ (-(8 : ℝ)) * (∑ z, ‖f z‖) ^ 4 := by
      rw [her]
      exact (herr hmom f).1
    have a2 := list_coeff h0 h1 hB w
    rw [← hf] at a2
    have a3 := pow_le_pow_left₀ (sq_nonneg _) a2 2
    rw [← pow_mul] at a3
    rw [← e8]
    exact a1.trans (mul_le_mul_of_nonneg_left a3 (Real.rpow_nonneg hu0.le _))
  have hWb : ∑ j, ‖w j‖ ^ 2 ≤ (1 + 2 * P.u⁻¹) * ∑ j, ‖v j‖ ^ 2 := by
    rw [hw]
    exact listLift_norm hRb v
  have total : ∑ x, ‖(Stage.srcU P.dat (S₀ * (Bm * R)) *ᵥ v) x‖ ^ 4 / P.dat.mass x ≤
      (1 + P.u⁻¹) ^ 3 * (∑ x, ‖mn x‖ ^ 4 / P.dat.mass x) +
        (1 + 1 / P.u⁻¹) ^ 3 * (∑ x, ‖er x‖ ^ 4 / P.dat.mass x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hUv, mul_div_assoc', mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (listLift_four (inv_pos.2 hu0) _ _) (hmpos x).le
  exact total.trans (listLift_num hu16 hC1 hCu (Nat.cast_nonneg _) hk
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hWb hM hE)

end AndersonEdge
