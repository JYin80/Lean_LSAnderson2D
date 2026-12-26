module

public import AndersonEdge.Assembly.Endpoints
public import AndersonEdge.Period.Test
public import Anderson2D.Return.TransferSquares
public import Anderson2D.Native.BudgetMean

/-!
# The first use of (L) [eq:lower] in §68

The reference spacing (68.1) [eq:hybridmesh] gives the parameters of Proposition 15 [pr:lower], and
the first two conclusions of (L) [eq:lower] give (68.2) [disp:lower:1] on the reference mesh.
-/

@[expose] public section

open MeasureTheory Matrix Filter
open Anderson2D.Flow

noncomputable section

namespace AndersonEdge

/-- The reference spacing (68.1) [eq:hybridmesh]. -/
def refMesh (lam J cs us : ℝ) : ℝ := max lam (1 / (⌈Real.exp (J * cs * us)⌉₊ : ℝ))

/-- The nearest even integer. -/
def evenNear (x : ℝ) : ℕ := 2 * ⌊x / 2 + 1 / 2⌋₊

/-- The side `L₀(v)` of the reference square, §68. -/
def refSide (a cs v : ℝ) : ℕ := evenNear (Real.exp (5 * (cs * v)) / (a * √v))

section Row

variable {l : ℕ} [NeZero l]

/-- The matrix of §10 is `−M` times the pencil at the energy `B_λ − λ²v`. -/
theorem scaledK_pencil {lam : ℝ} (hlam : 0 < lam) (v : ℝ) (V : Site l → ℝ) :
    scaledK 1 lam v V = ((-(invDisorder lam) : ℝ) : ℂ) •
      pencil (invDisorder lam) (branchEnergy 1 lam v) V := by
  have h : √(invDisorder lam) = lam⁻¹ := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hlam.le]
  ext x y
  simp only [scaledK, torusK, torusH, pencil, hamiltonian, h, branchEnergy, one_mul,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, div_inv_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [diagonal_apply_eq, one_apply_eq]
    push_cast
    ring
  · simp only [diagonal_apply_ne _ hxy, one_apply_ne hxy]
    push_cast
    ring

/-- The operator (2.2) [eq:model] is self-adjoint with real entries. -/
theorem hamiltonian_real (M : ℝ) (V : Site l → ℝ) : (hamiltonian M V).IsHermitian ∧
    ∀ x y, (hamiltonian M V x y).im = 0 := by
  refine ⟨Anderson2D.hamiltonian_isHermitian M V, fun x y => ?_⟩
  have h1 : (hopping l x y).im = 0 := by
    simp only [hopping, of_apply, Complex.add_im]
    split_ifs <;> simp
  have h2 : (diagonal (fun x => ((V x / √M : ℝ) : ℂ)) x y).im = 0 := by
    by_cases h : x = y
    · subst h; rw [diagonal_apply_eq, Complex.ofReal_im]
    · rw [diagonal_apply_ne _ h, Complex.zero_im]
  rw [hamiltonian, Matrix.add_apply, Complex.add_im, h1, h2, add_zero]

/-- The Ward identity `β∑_z y_z|G_xz|² = y_x` at a positive root. -/
theorem row_ward {M E β : ℝ} {V : Site l → ℝ} {ν : Site l → ℂ}
    (h : IsPositiveRoot (hamiltonian M V) E β ν) (x : Site l) :
    β * ∑ z, (ν z).im * ‖(fieldPencil (hamiltonian M V) E β ν)⁻¹ x z‖ ^ 2 = (ν x).im := by
  obtain ⟨hH, hHr⟩ := hamiltonian_real M V
  set H := hamiltonian M V
  set G := (fieldPencil H E β ν)⁻¹ with hG
  set w : Site l → ℂ := fun z => G z x with hw
  have hsymm : ∀ z, G x z = w z := fun z => root_resolvent_symm hH hHr h.1 z x
  have h1 : fieldPencil H E β ν * G = 1 := mul_nonsing_inv _ h.1
  have h2 : ∀ z, (H *ᵥ w) z - E * w z - β * (ν z * w z) = if z = x then 1 else 0 := by
    intro z
    have h3 := congrFun (congrFun h1 z) x
    rw [Matrix.one_apply] at h3
    rw [← h3, Matrix.mul_apply]
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Matrix.one_apply, diagonal_apply, mulVec, dotProduct]
    simp [mul_assoc, hw]
  have h3 : (star w ⬝ᵥ H *ᵥ w).im = 0 := by
    simpa using hH.im_star_dotProduct_mulVec_self w
  have h4 : star w ⬝ᵥ H *ᵥ w =
      (∑ z, (E + β * ν z) * (‖w z‖ ^ 2 : ℝ)) + star (w x) := by
    have e : ∀ z, star w z * (H *ᵥ w) z =
        (E + β * ν z) * (‖w z‖ ^ 2 : ℝ) + star (w z) * if z = x then 1 else 0 := by
      intro z
      have h5 : star (w z) * w z = (‖w z‖ ^ 2 : ℝ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [← h2 z, ← h5, Pi.star_apply]
      ring
    simp only [dotProduct]
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib]
    simp
  rw [h4, Complex.add_im, Complex.im_sum] at h3
  have h6 : (star (w x)).im = -(ν x).im := by
    rw [Complex.star_def, Complex.conj_im, h.2.1 x]
  have h7 : ∀ z, ((E + β * ν z) * (‖w z‖ ^ 2 : ℝ) : ℂ).im = β * ((ν z).im * ‖w z‖ ^ 2) := by
    intro z
    rw [Complex.im_mul_ofReal, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add,
      mul_assoc]
  simp only [h7, h6, ← Finset.mul_sum] at h3
  simp only [hsymm]
  linarith

/-- The resolvent bound `‖(K − iζ)⁻¹‖ ≤ 1/ζ` for a self-adjoint matrix, in coordinates. -/
theorem resolvent_le {K : Matrix (Site l) (Site l) ℂ} (hK : K.IsHermitian) {ζ : ℝ}
    (w : Site l → ℂ) : ζ ^ 2 * ∑ x, ‖w x‖ ^ 2 ≤
      ∑ x, ‖(K *ᵥ w) x - (ζ * Complex.I) * w x‖ ^ 2 := by
  have h3 : (star w ⬝ᵥ K *ᵥ w).im = 0 := by simpa using hK.im_star_dotProduct_mulVec_self w
  have e : ∀ x, ‖(K *ᵥ w) x - (ζ * Complex.I) * w x‖ ^ 2 =
      ‖(K *ᵥ w) x‖ ^ 2 + ζ ^ 2 * ‖w x‖ ^ 2 + 2 * ζ * (star (w x) * (K *ᵥ w) x).im * (-1) := by
    intro x
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h4 : ∑ x, (star (w x) * (K *ᵥ w) x).im = 0 := by
    rw [← h3, dotProduct, Complex.im_sum]; rfl
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, h4]
  have : 0 ≤ ∑ x, ‖(K *ᵥ w) x‖ ^ 2 := by positivity
  linarith

/-- **(68.2) [disp:lower:1] at one site from (L) [eq:lower].** Only the root and the bound of `ν`
are read. The resolvent of `K_a − ie^{−T}` at one row costs `a²e^T` up to powers of `e^{o(T)}`. -/
theorem lower_entry {a v u T C cap : ℝ} (ha : 0 < a) (hT : 1 ≤ T) {V : Site l → ℝ} {ν : Site l → ℂ}
    (h : LowerRoot (invDisorder a) u (branchEnergy 1 a v) (termVar (invDisorder a) T) C cap V ν)
    (w : Site l → ℂ) (x : Site l) :
    ‖w x‖ ^ 2 ≤ 20 * a ^ 2 * Real.exp T * cap ^ 4 *
      ∑ z, ‖(scaledK 1 a v V *ᵥ w) z - (Real.exp (-T) * Complex.I) * w z‖ ^ 2 := by
  set M := invDisorder a with hMdef
  have hM : 0 < M := by rw [hMdef, invDisorder]; positivity
  have hMa : M * a ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  set E := branchEnergy 1 a v
  set β := termVar M T with hβdef
  have he : 2 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have hβ : 0 < β := by rw [hβdef, termVar]; exact one_div_pos.2 (mul_pos hM (by linarith))
  set S := ∑ z, ‖(scaledK 1 a v V *ᵥ w) z - (Real.exp (-T) * Complex.I) * w z‖ ^ 2 with hS
  set P := fieldPencil (hamiltonian M V) E β ν with hP
  set G := P⁻¹ with hG
  have hy : ∀ z, 0 < (ν z).im := h.root.2.2
  have hcap1 : ∀ z, ‖ν z‖ ≤ cap := fun z =>
    (le_add_of_nonneg_right (by have := hy z; positivity)).trans (h.cap z)
  have hcap2 : ∀ z, 1 ≤ cap * (ν z).im := fun z =>
    (div_le_iff₀ (hy z)).1 ((le_add_of_nonneg_left (norm_nonneg _)).trans (h.cap z))
  have hcap : 1 ≤ cap := by
    have h1 := (hcap2 x).trans (mul_le_mul_of_nonneg_left
      ((Complex.abs_im_le_norm (ν x)).trans' (le_abs_self _) |>.trans (hcap1 x))
      ((norm_nonneg _).trans (hcap1 x)))
    nlinarith [(norm_nonneg _).trans (hcap1 x)]
  set f : Site l → ℂ := fun z => (scaledK 1 a v V *ᵥ w) z - (Real.exp (-T) * Complex.I) * w z
  set k : Site l → ℂ := fun z => (Real.exp (-T) * Complex.I + (M * β : ℝ) * ν z) * w z
  have hPw : ∀ z, f z + k z = -(M : ℂ) * (P *ᵥ w) z := by
    intro z
    have h1 : (scaledK 1 a v V *ᵥ w) z =
        -(M : ℂ) * ((pencil M E V *ᵥ w) z) := by
      rw [scaledK_pencil ha, smul_mulVec, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
    have h2 : (P *ᵥ w) z = (pencil M E V *ᵥ w) z - β * (ν z * w z) := by
      rw [hP, fieldPencil, pencil, sub_mulVec _ ((β : ℂ) • diagonal ν), Pi.sub_apply, smul_mulVec,
        Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
    simp only [f, k]
    rw [h1, h2]; push_cast; ring
  have hw : w x = -(M : ℂ)⁻¹ * ∑ z, G x z * (f z + k z) := by
    have h1 : G *ᵥ (P *ᵥ w) = w := by
      rw [mulVec_mulVec, hG, nonsing_inv_mul _ h.root.1, one_mulVec]
    have h2 : ∑ z, G x z * (f z + k z) = -(M : ℂ) * w x := by
      have h3 : w x = ∑ z, G x z * (P *ᵥ w) z := (congrFun h1 x).symm
      rw [h3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [hPw z]; ring
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [h2]; field_simp
  have hrow : β * ∑ z, ‖G x z‖ ^ 2 ≤ cap ^ 2 := by
    have h1 := row_ward h.root x
    calc β * ∑ z, ‖G x z‖ ^ 2 ≤ β * ∑ z, cap * ((ν z).im * ‖G x z‖ ^ 2) := by
          gcongr with z
          nlinarith [hcap2 z, sq_nonneg ‖G x z‖]
      _ = cap * (β * ∑ z, (ν z).im * ‖G x z‖ ^ 2) := by rw [← Finset.mul_sum]; ring
      _ = cap * (ν x).im := by rw [h1]
      _ ≤ cap * cap := by
          gcongr
          exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hcap1 x))
      _ = cap ^ 2 := by ring
  have hS0 : 0 ≤ S := by positivity
  have hres : Real.exp (-T) ^ 2 * ∑ z, ‖w z‖ ^ 2 ≤ S :=
    resolvent_le (torusK_isHermitian _ _ _ _ _) w
  have hMβ : M * β ≤ 2 * Real.exp (-T) := by
    have h1 : M * β = 1 / (Real.exp T - 1) := by
      rw [hβdef, termVar]; field_simp
    rw [h1, Real.exp_neg, div_le_iff₀ (by linarith)]
    have : (Real.exp T)⁻¹ * Real.exp T = 1 := inv_mul_cancel₀ (by positivity)
    have h2 : (Real.exp T)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ two_pos he
    nlinarith
  have hk : ∑ z, ‖k z‖ ^ 2 ≤ 9 * cap ^ 2 * S := by
    have h1 : ∀ z, ‖k z‖ ≤ 3 * cap * Real.exp (-T) * ‖w z‖ := by
      intro z
      rw [norm_mul]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
      have h2 : M * β * ‖ν z‖ ≤ 2 * Real.exp (-T) * cap := by gcongr; exact hcap1 z
      nlinarith [Real.exp_pos (-T)]
    calc ∑ z, ‖k z‖ ^ 2 ≤ ∑ z, (3 * cap * Real.exp (-T) * ‖w z‖) ^ 2 := by
          gcongr with z; exact h1 z
      _ = 9 * cap ^ 2 * (Real.exp (-T) ^ 2 * ∑ z, ‖w z‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := by gcongr
  have hg : ∑ z, ‖f z + k z‖ ^ 2 ≤ 20 * cap ^ 2 * S := by
    calc ∑ z, ‖f z + k z‖ ^ 2 ≤ ∑ z, (2 * ‖f z‖ ^ 2 + 2 * ‖k z‖ ^ 2) := by
          gcongr with z
          have := norm_add_le (f z) (k z)
          nlinarith [sq_nonneg (‖f z‖ - ‖k z‖), norm_nonneg (f z + k z)]
      _ = 2 * S + 2 * ∑ z, ‖k z‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * S + 2 * (9 * cap ^ 2 * S) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ cap ^ 2 - 1) hS0]
  have hcs : ‖∑ z, G x z * (f z + k z)‖ ^ 2 ≤ (∑ z, ‖G x z‖ ^ 2) * ∑ z, ‖f z + k z‖ ^ 2 := by
    calc ‖∑ z, G x z * (f z + k z)‖ ^ 2 ≤ (∑ z, ‖G x z‖ * ‖f z + k z‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun z _ => norm_mul _ _)
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hGs : ∑ z, ‖G x z‖ ^ 2 ≤ cap ^ 2 * (M * Real.exp T) := by
    have h1 : 1 ≤ β * (M * Real.exp T) := by
      rw [hβdef, termVar, one_div_mul_eq_div, le_div_iff₀ (mul_pos hM (by linarith))]
      nlinarith
    calc ∑ z, ‖G x z‖ ^ 2 ≤ (β * (M * Real.exp T)) * ∑ z, ‖G x z‖ ^ 2 :=
          le_mul_of_one_le_left (by positivity) h1
      _ = (β * ∑ z, ‖G x z‖ ^ 2) * (M * Real.exp T) := by ring
      _ ≤ _ := by gcongr
  have hMi : M⁻¹ = a ^ 2 := by rw [hMdef, invDisorder, inv_inv]
  calc ‖w x‖ ^ 2 = (a ^ 2) ^ 2 * ‖∑ z, G x z * (f z + k z)‖ ^ 2 := by
        rw [hw, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM.le, hMi,
          mul_pow]
    _ ≤ (a ^ 2) ^ 2 * ((cap ^ 2 * (M * Real.exp T)) * (20 * cap ^ 2 * S)) := by
        gcongr
        exact hcs.trans (by gcongr)
    _ = (M * a ^ 2) * (20 * a ^ 2 * Real.exp T * cap ^ 4 * S) := by ring
    _ = _ := by rw [hMa, one_mul]

/-- **(68.2) [disp:lower:1] on the reference mesh from (L) [eq:lower]**: on the good event the
resolvent of `K_a − ie^{−T}` restricted to any square of scaled side at most `50` has norm at most
`229e^{T/2}cap²`. -/
theorem lower_square {a v u T C cap : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hT : 1 ≤ T) (hcap : 0 ≤ cap)
    {V : Site l → ℝ}
    (h : LowerGood (invDisorder a) u (branchEnergy 1 a v) (termVar (invDisorder a) T) C cap V)
    (c : Site l) (r : ℕ) (hr : a * r ≤ 25) :
    IsUnit (scaledK 1 a v V - (Real.exp (-T) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ)).det ∧
      opOn (scaledK 1 a v V - (Real.exp (-T) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹
        (tball c r) Finset.univ ≤ 229 * Real.exp (T / 2) * cap ^ 2 := by
  classical
  obtain ⟨ν, hν⟩ := h
  set A := scaledK 1 a v V - (Real.exp (-T) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  have hAw : ∀ (w : Site l → ℂ) z, (A *ᵥ w) z =
      (scaledK 1 a v V *ᵥ w) z - (Real.exp (-T) * Complex.I) * w z := by
    intro w z
    rw [hA, sub_mulVec, Pi.sub_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hu : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hw0 (funext fun x => ?_)
    have h1 := lower_entry ha hT hν w x
    have h2 : ∑ z, ‖(scaledK 1 a v V *ᵥ w) z - (Real.exp (-T) * Complex.I) * w z‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [← hAw, hw]; simp
    rw [h2, mul_zero] at h1
    have h3 : ‖w x‖ = 0 := by nlinarith [norm_nonneg (w x)]
    simpa using h3
  refine ⟨hu, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_⟩
  set f' : Site l → ℂ := fun z => f ⟨z, Finset.mem_univ z⟩
  set w := A⁻¹ *ᵥ f' with hw
  have hAf : A *ᵥ w = f' := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hval : ∀ x : tball c r, (toEuclideanLin (A⁻¹.submatrix (fun x : tball c r => (x : Site l))
      fun y : (Finset.univ : Finset (Site l)) => (y : Site l)) f) x = w x := by
    intro x
    change ((A⁻¹.submatrix (fun x : tball c r => (x : Site l))
      fun y : (Finset.univ : Finset (Site l)) => (y : Site l)) *ᵥ f.ofLp) x = _
    simp only [mulVec, dotProduct, submatrix_apply, hw, f']
    exact Finset.sum_coe_sort_eq_attach Finset.univ _ |>.trans
      (Finset.sum_attach Finset.univ fun z => A⁻¹ x z * f ⟨z, Finset.mem_univ z⟩)
  have hfs : ∑ z, ‖f' z‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_attach Finset.univ fun z => ‖f ⟨z, Finset.mem_univ z⟩‖ ^ 2).symm
  have hcard : ((tball c r).card : ℝ) * a ^ 2 ≤ 2601 := by
    have h1 : tball c r ⊆ Finset.univ.image (Anderson2D.Native.winSite c r) := by
      intro z hz
      have hz : torusDist z c ≤ r := (Finset.mem_filter.1 hz).2
      have hz' : Anderson2D.torusDist c z ≤ r :=
        (Anderson2D.Return.transferSquares_torusDist_comm c z).trans_le hz
      obtain ⟨v, hv⟩ := Anderson2D.Native.budgetMean_exists_winSite c z r hz'
      exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, hv⟩
    have h2 : (tball c r).card ≤ (2 * r + 1) ^ 2 := by
      refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_univ]
      simp [Anderson2D.Native.Win, Fintype.card_prod, Fintype.card_fin, sq]
    have h3 : ((tball c r).card : ℝ) ≤ (2 * r + 1) ^ 2 := by exact_mod_cast h2
    calc ((tball c r).card : ℝ) * a ^ 2 ≤ (2 * r + 1) ^ 2 * a ^ 2 := by gcongr
      _ = (2 * (a * r) + a) ^ 2 := by ring
      _ ≤ 51 ^ 2 := by gcongr; linarith
      _ = 2601 := by norm_num
  have hent : ∀ x, ‖w x‖ ^ 2 ≤ 20 * a ^ 2 * Real.exp T * cap ^ 4 * ‖f‖ ^ 2 := by
    intro x
    have h1 := lower_entry ha hT hν w x
    simp only [← hAw, hAf, hfs] at h1
    exact h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_sq_eq]
  calc ∑ x : tball c r, ‖(toEuclideanLin _ f) x‖ ^ 2
      ≤ ∑ _x : tball c r, 20 * a ^ 2 * Real.exp T * cap ^ 4 * ‖f‖ ^ 2 := by
        gcongr with x; rw [hval x]; exact hent x
    _ = (((tball c r).card : ℝ) * a ^ 2) * (20 * Real.exp T * cap ^ 4 * ‖f‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    _ ≤ 2601 * (20 * Real.exp T * cap ^ 4 * ‖f‖ ^ 2) := by gcongr
    _ ≤ (229 * Real.exp (T / 2) * cap ^ 2 * ‖f‖) ^ 2 := by
        have h1 : Real.exp (T / 2) ^ 2 = Real.exp T := by rw [← Real.exp_natCast_mul]; congr 1; ring
        have h2 : (229 * Real.exp (T / 2) * cap ^ 2 * ‖f‖) ^ 2 =
            229 ^ 2 * (Real.exp T * cap ^ 4 * ‖f‖ ^ 2) := by rw [← h1]; ring
        rw [h2]
        have h3 : 0 ≤ Real.exp T * cap ^ 4 * ‖f‖ ^ 2 := by positivity
        nlinarith

end Row

/-! ### The reference host -/

/-- The nearest even integer is at distance at most one. -/
private theorem useLower_even {x : ℝ} (hx : 0 ≤ x) : |(evenNear x : ℝ) - x| ≤ 1 := by
  have h1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ x / 2 + 1 / 2)
  have h2 := Nat.lt_floor_add_one (x / 2 + 1 / 2)
  rw [abs_le, evenNear]; push_cast
  constructor <;> linarith

/-- A linear function is small against the exponential. -/
private theorem useLower_exp {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → (1 + u) * Real.exp (-(k * u)) ≤ ε := by
  have h1 : Tendsto (fun u : ℝ => Real.exp (-(k * u)) + u * Real.exp (-(k * u))) atTop
      (nhds (0 + 0)) := by
    refine Tendsto.add ?_ ?_
    · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
    · have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hk)
      have h2 := this.const_mul (1 / k)
      rw [mul_zero] at h2
      refine h2.congr fun u => ?_
      simp only [Function.comp, id, pow_one]; field_simp
  rw [add_zero] at h1
  obtain ⟨u₀, h⟩ := eventually_atTop.1 (h1.eventually_le_const hε)
  exact ⟨u₀, fun u hu => by have := h u hu; linarith⟩

/-- **The choice (68.1) [eq:hybridmesh] is a host of (L) [eq:lower]** with `J_ref = J + 1`, at every
`v` of the strip of width two. -/
theorem ref_host {J cs η₁ : ℝ} (hJ : 1 ≤ J) (hcs : 0 < cs) (hJc : (J + 1) * cs < Real.pi)
    (hη : 0 < η₁) : ∃ us₀ d₁ : ℝ, 0 < d₁ ∧ ∀ us lam v : ℝ, us₀ ≤ us → 0 < lam → lam ^ 2 ≤ d₁ →
      lam ^ 2 * (us - edgeShift lam) ≤ d₁ → |v - us| ≤ 1 →
      let a := refMesh lam J cs us
      (0 < a ∧ a ≤ 1) ∧ Lower.HostParams cs (J + 1) η₁ v (cs * v) (invDisorder a)
        (4 - branchEnergy 1 a v) (refSide a cs v) := by
  have hJ0 : 0 < J := by linarith
  obtain ⟨u₁, h₁⟩ := useLower_exp (k := 2 * J * cs) (by positivity) hη
  obtain ⟨u₂, h₂⟩ := useLower_exp (k := 5 * cs) (by positivity)
    (ε := 1 / (1 + 1 / η₁)) (by positivity)
  refine ⟨max (max u₁ (u₂ + 1)) (max 4 ((1 + (J + 1) * cs) / cs)), min (1 / 4) (η₁ / 2),
    lt_min (by norm_num) (by positivity), ?_⟩
  intro us lam v hus hlam hl1 hl2 hv a
  have hu1 : u₁ ≤ us := ((le_max_left _ _).trans (le_max_left _ _)).trans hus
  have hu2 : u₂ + 1 ≤ us := ((le_max_right _ _).trans (le_max_left _ _)).trans hus
  have hu3 : 4 ≤ us := ((le_max_left _ _).trans (le_max_right _ _)).trans hus
  have hu4 : 1 + (J + 1) * cs ≤ cs * us := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hus
    rw [div_le_iff₀ hcs] at this; linarith
  have hv' := abs_le.1 hv
  have hv0 : 0 < v := by linarith
  set X := Real.exp (J * cs * us) with hX
  set n := ⌈X⌉₊ with hn
  have hX1 : 1 < X := Real.one_lt_exp_iff.2 (by positivity)
  have hnX : X ≤ n := Nat.le_ceil _
  have hn2 : (2 : ℝ) ≤ n := by
    have : 1 < n := Nat.lt_ceil.2 (by simpa using hX1)
    exact_mod_cast this
  have hnX2 : (n : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X); linarith
  have haeq : a = max lam (1 / (n : ℝ)) := rfl
  have ha0 : 0 < a := haeq ▸ lt_max_of_lt_left hlam
  have hlam2 : lam ≤ 1 / 2 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith [hl1.trans (min_le_left _ _)]
  have ha2 : a ≤ 1 / 2 := by
    rw [haeq]
    exact max_le hlam2 (one_div_le_one_div_of_le two_pos hn2)
  have han : 1 / a ≤ 2 * X := by
    refine le_trans ?_ hnX2
    rw [div_le_iff₀ ha0]
    have : 1 / (n : ℝ) ≤ a := haeq ▸ le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  set L := Real.log (1 / a) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
  have hL1 : L ≤ 1 + J * cs * us := by
    calc L ≤ Real.log (2 * X) := Real.log_le_log (by positivity) han
      _ = Real.log 2 + J * cs * us := by
        rw [Real.log_mul two_ne_zero (by positivity), hX, Real.log_exp]
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have hMpos : 0 < invDisorder a := by rw [invDisorder]; positivity
  have hMa : invDisorder a * a ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hlogM : Real.log (invDisorder a) = 2 * L := by
    rw [hL, invDisorder, Real.log_inv, Real.log_pow, one_div, Real.log_inv]; push_cast; ring
  have hshift : edgeShift a = L / (2 * Real.pi) := by
    rw [edgeShift, hlogM]; field_simp; ring
  have hd : 4 - branchEnergy 1 a v = a ^ 2 * (v - edgeShift a) := by
    unfold branchEnergy shiftedEdge; ring
  have hsv : edgeShift a ≤ v := by
    rw [hshift, div_le_iff₀ (by positivity)]
    have h1 : J * cs * us ≤ Real.pi * us := by
      gcongr; nlinarith
    have h2 := Real.pi_gt_three
    nlinarith
  refine ⟨⟨ha0, by linarith⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [invDisorder]
    refine (one_lt_inv₀ (by positivity)).2 ?_
    nlinarith
  · have h1 : Real.log (invDisorder a) / (4 * Real.pi) = edgeShift a := by
      unfold edgeShift; ring
    rw [hd, h1]
    linear_combination -(v - edgeShift a) * hMa
  · rw [hd]; exact mul_nonneg (sq_nonneg _) (by linarith)
  · rw [hd]
    rcases le_total (1 / (n : ℝ)) lam with h | h
    · have e : a = lam := by rw [haeq, max_eq_left h]
      rw [e]
      have h3 : lam ^ 2 * (v - edgeShift lam) ≤ lam ^ 2 * (us - edgeShift lam) + lam ^ 2 := by
        nlinarith [sq_nonneg lam]
      linarith [hl1.trans (min_le_right _ _), hl2.trans (min_le_right _ _)]
    · have e : a = 1 / (n : ℝ) := by rw [haeq, max_eq_right h]
      have h3 : a ≤ Real.exp (-(J * cs * us)) := by
        rw [e, Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) hnX
      have h4 : a ^ 2 ≤ Real.exp (-(2 * J * cs * us)) := by
        calc a ^ 2 ≤ Real.exp (-(J * cs * us)) ^ 2 := by gcongr
          _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have h5 : 0 ≤ edgeShift a := by rw [hshift]; positivity
      calc a ^ 2 * (v - edgeShift a) ≤ Real.exp (-(2 * J * cs * us)) * (1 + us) := by
            gcongr
            linarith
        _ = (1 + us) * Real.exp (-(2 * J * cs * us)) := by ring
        _ ≤ η₁ := h₁ us hu1
  · rw [hlogM]
    nlinarith [mul_pos hcs hv0]
  · exact ⟨⌊Real.exp (5 * (cs * v)) / (a * √v) / 2 + 1 / 2⌋₊, by
      rw [refSide, evenNear, two_mul]⟩
  · set x := Real.exp (5 * (cs * v)) / (a * √v) with hx
    have hsq : 0 < √v := Real.sqrt_pos.2 hv0
    have hx0 : 0 < x := by positivity
    have hxl : 1 + 1 / η₁ ≤ x := by
      have h3 := h₂ v (by linarith)
      have h4 : √v ≤ 1 + v := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have h5 : (1 + v) ≤ 1 / (1 + 1 / η₁) * Real.exp (5 * (cs * v)) := by
        calc (1 + v) = (1 + v) * Real.exp (-(5 * cs * v)) * Real.exp (5 * (cs * v)) := by
              rw [mul_assoc, ← Real.exp_add,
                show -(5 * cs * v) + 5 * (cs * v) = 0 by ring, Real.exp_zero, mul_one]
          _ ≤ _ := by gcongr
      rw [hx, le_div_iff₀ (by positivity)]
      have h6 : a * √v ≤ 1 + v := by
        calc a * √v ≤ 1 * (1 + v) := by gcongr; linarith
          _ = _ := one_mul _
      calc (1 + 1 / η₁) * (a * √v) ≤
            (1 + 1 / η₁) * (1 / (1 + 1 / η₁) * Real.exp (5 * (cs * v))) := by
              exact mul_le_mul_of_nonneg_left (h6.trans h5) (by positivity)
        _ = _ := by field_simp
    have hN := abs_le.1 (useLower_even hx0.le)
    have h1e : 0 < 1 / η₁ := by positivity
    have hN0 : 0 < (evenNear x : ℝ) := by linarith
    have hsqM : √(v / invDisorder a) = a * √v := by
      rw [invDisorder, div_inv_eq_mul, Real.sqrt_mul hv0.le, Real.sqrt_sq ha0.le, mul_comm]
    have e : √(v / invDisorder a) * (refSide a cs v : ℝ) =
        Real.exp (5 * (cs * v)) * ((evenNear x : ℝ) / x) := by
      rw [hsqM, refSide, ← hx]
      rw [hx]; field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_exp, add_sub_cancel_left]
    have h7 : 1 / x ≤ η₁ := by
      rw [div_le_iff₀ hx0]
      have : η₁ * (1 + 1 / η₁) ≤ η₁ * x := by gcongr
      have h8 : η₁ * (1 / η₁) = 1 := by field_simp
      linarith
    have h9 : 1 / (evenNear x : ℝ) ≤ η₁ := by
      rw [div_le_iff₀ hN0]
      have : η₁ * (1 / η₁) ≤ η₁ * (evenNear x : ℝ) := by gcongr; linarith
      have h8 : η₁ * (1 / η₁) = 1 := by field_simp
      linarith
    rw [abs_le]
    constructor
    · have h10 := Real.log_le_sub_one_of_pos (div_pos hx0 hN0)
      rw [← inv_div, Real.log_inv]
      have h11 : x / (evenNear x : ℝ) - 1 ≤ 1 / (evenNear x : ℝ) := by
        rw [div_sub_one hN0.ne']; gcongr; linarith
      linarith
    · have h10 := Real.log_le_sub_one_of_pos (div_pos hN0 hx0)
      have h11 : (evenNear x : ℝ) / x - 1 ≤ 1 / x := by
        rw [div_sub_one hx0.ne']; gcongr; linarith
      linarith

end AndersonEdge
