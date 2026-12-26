module

public import AndersonEdge.Across.Events
public import AndersonEdge.Assembly.UseLower

/-!
# The imaginary part of a column on the reference mesh

§68.1 [ss:lower:1]: from one solution of (L) [eq:lower] on the mesh of (68.1) [eq:hybridmesh], the
rows whose column of the Green matrix has a large imaginary part, and the vector of
(68.3) [disp:lower:2] made from it.
-/

@[expose] public section

open MeasureTheory Matrix
open Anderson2D.Flow
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The square of an imaginary part by the modulus and the real part of the square, used before
(68.3) [disp:lower:2]. -/
private theorem row_im_sq (z : ℂ) : z.im ^ 2 = (‖z‖ ^ 2 - (z ^ 2).re) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq z, Complex.mul_re]
  ring

/-- The square of the imaginary part is at most the square of the modulus. -/
private theorem row_im_le (z : ℂ) : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2

/-- The identity for the imaginary part of the Green matrix `G` at a positive root, before
(68.3) [disp:lower:2]: `β ∑ y_x y_z |Im G_xz|² = (‖y‖² - Re⟨y, Q y⟩) / 2` with `Q = β (G_xz²)`. -/
theorem imag_row_sum {M E β : ℝ} {V : Site l → ℝ} {ν : Site l → ℂ}
    (h : IsPositiveRoot (hamiltonian M V) E β ν) :
    β * ∑ x, ∑ z, (ν x).im * (ν z).im * ((fieldPencil (hamiltonian M V) E β ν)⁻¹ x z).im ^ 2 =
      ((∑ x, (ν x).im ^ 2) - (∑ x, ((ν x).im : ℂ) *
        (analyticQ (fieldPencil (hamiltonian M V) E β ν)⁻¹ β *ᵥ fun z => ((ν z).im : ℂ)) x).re) /
          2 := by
  have hw := row_ward h
  set G := (fieldPencil (hamiltonian M V) E β ν)⁻¹
  have hA : β * ∑ x, ∑ z, (ν x).im * (ν z).im * ‖G x z‖ ^ 2 = ∑ x, (ν x).im ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ∑ z, (ν x).im * (ν z).im * ‖G x z‖ ^ 2 = (ν x).im * ∑ z, (ν z).im * ‖G x z‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e]
    linear_combination (ν x).im * hw x
  have hB : (∑ x, ((ν x).im : ℂ) * (analyticQ G β *ᵥ fun z => ((ν z).im : ℂ)) x).re =
      β * ∑ x, ∑ z, (ν x).im * (ν z).im * (G x z ^ 2).re := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_ofReal_mul]
    simp only [mulVec, dotProduct, analyticQ, of_apply]
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    ring
  have e : ∀ x z, (ν x).im * (ν z).im * (G x z).im ^ 2 =
      ((ν x).im * (ν z).im * ‖G x z‖ ^ 2 - (ν x).im * (ν z).im * (G x z ^ 2).re) / 2 := by
    intro x z
    rw [row_im_sq]
    ring
  simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [hB, ← hA]
  ring

/-- The bounds of `ν` given by the cap of (L) [eq:lower]. -/
private theorem row_cap {M u E β C cap : ℝ} {V : Site l → ℝ} {ν : Site l → ℂ}
    (h : LowerRoot M u E β C cap V ν) (x : Site l) :
    0 < (ν x).im ∧ ‖ν x‖ ≤ cap ∧ (ν x).im ≤ cap ∧ 1 ≤ cap * (ν x).im ∧ 1 ≤ cap := by
  have hy : 0 < (ν x).im := h.root.2.2 x
  have h1 := h.cap x
  have h2 : 0 < 1 / (ν x).im := by positivity
  have h3 : (ν x).im ≤ ‖ν x‖ := Complex.im_le_norm _
  have h4 : ‖ν x‖ ≤ cap := by linarith
  have h5 : 1 / (ν x).im ≤ cap := by linarith [norm_nonneg (ν x)]
  have h6 : 1 ≤ cap * (ν x).im := (div_le_iff₀ hy).1 h5
  have h7 : (ν x).im ≤ cap := h3.trans h4
  have h8 : 0 ≤ cap := hy.le.trans h7
  refine ⟨hy, h4, h7, h6, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h7 h8]

/-- The rows with a large imaginary part, before (68.3) [disp:lower:2]: at least the fraction
`(5/16) cap⁻⁴` of the sites `x` satisfies `y_x² / 8 ≤ β ∑_z y_x y_z |Im G_xz|²`. -/
theorem imag_rows {M u E β C cap : ℝ} (hβ : 0 < β) {V : Site l → ℝ} {ν : Site l → ℂ}
    (h : LowerRoot M u E β C cap V ν) :
    5 / 16 * (cap ^ 4)⁻¹ * (l : ℝ) ^ 2 ≤ ({x | (ν x).im ^ 2 / 8 ≤ β * ∑ z, (ν x).im * (ν z).im *
      ((fieldPencil (hamiltonian M V) E β ν)⁻¹ x z).im ^ 2} : Set (Site l)).ncard := by
  classical
  have hy : ∀ x, 0 < (ν x).im := fun x => (row_cap h x).1
  have hsum := imag_row_sum h.root
  have hw := row_ward h.root
  have hgap := h.gap fun z => ((ν z).im : ℂ)
  set G := (fieldPencil (hamiltonian M V) E β ν)⁻¹
  set S := Finset.univ.filter (fun x => (ν x).im ^ 2 / 8 ≤
    β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2) with hS
  have hr : ∀ x, β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2 ≤ (ν x).im ^ 2 := by
    intro x
    have h1 : ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2 ≤
        (ν x).im * ∑ z, (ν z).im * ‖G x z‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (row_im_le _) (mul_nonneg (hy x).le (hy z).le)
    calc _ ≤ β * ((ν x).im * ∑ z, (ν z).im * ‖G x z‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hβ.le
      _ = (ν x).im ^ 2 := by linear_combination (ν x).im * hw x
  have hre : (∑ x, ((ν x).im : ℂ) * (analyticQ G β *ᵥ fun z => ((ν z).im : ℂ)) x).re ≤
      (∑ x, (ν x).im ^ 2) / 8 := by
    set q := analyticQ G β *ᵥ fun z => ((ν z).im : ℂ)
    have hn : ∑ x, ‖((ν x).im : ℂ)‖ ^ 2 = ∑ x, (ν x).im ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h64 : (1 / 8 : ℝ) ^ 2 = 1 / 64 := by norm_num
    rw [hn, h64] at hgap
    have h1 : ∀ x, (((ν x).im : ℂ) * q x).re ≤ (ν x).im ^ 2 / 16 + 4 * ‖q x‖ ^ 2 := by
      intro x
      rw [Complex.re_ofReal_mul]
      nlinarith [mul_le_mul_of_nonneg_left (Complex.re_le_norm (q x)) (hy x).le,
        sq_nonneg ((ν x).im - 8 * ‖q x‖)]
    rw [Complex.re_sum]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    linarith
  have htot : 7 / 16 * ∑ x, (ν x).im ^ 2 ≤
      ∑ x, β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2 := by
    rw [← Finset.mul_sum, hsum]
    linarith
  have key : 5 / 16 * ∑ x, (ν x).im ^ 2 ≤ ∑ x ∈ S, (ν x).im ^ 2 := by
    have e1 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => (ν x).im ^ 2 / 8 ≤ β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2)
      (fun x => β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2)
    have e2 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => (ν x).im ^ 2 / 8 ≤ β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2)
      (fun x => (ν x).im ^ 2)
    rw [← hS] at e1 e2
    have h1 : ∑ x ∈ S, β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2 ≤
        ∑ x ∈ S, (ν x).im ^ 2 := Finset.sum_le_sum fun x _ => hr x
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬(ν x).im ^ 2 / 8 ≤
          β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2),
          β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2 ≤
        (∑ x ∈ Finset.univ.filter (fun x => ¬(ν x).im ^ 2 / 8 ≤
          β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2), (ν x).im ^ 2) / 8 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun x hx => (not_le.1 (Finset.mem_filter.1 hx).2).le
    have hY : 0 ≤ ∑ x, (ν x).im ^ 2 := by positivity
    linarith
  have hcap : 1 ≤ cap := (row_cap h (0 : Site l)).2.2.2.2
  have hcard : (Finset.univ : Finset (Site l)).card = l * l := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
  have hlow : (l : ℝ) ^ 2 / cap ^ 2 ≤ ∑ x, (ν x).im ^ 2 := by
    have h1 : ∀ x : Site l, 1 / cap ^ 2 ≤ (ν x).im ^ 2 := by
      intro x
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) = 1 ^ 2 := by ring
        _ ≤ (cap * (ν x).im) ^ 2 := pow_le_pow_left₀ zero_le_one (row_cap h x).2.2.2.1 2
        _ = (ν x).im ^ 2 * cap ^ 2 := by ring
    have h2 := Finset.card_nsmul_le_sum Finset.univ _ _ fun x _ => h1 x
    rw [hcard, nsmul_eq_mul] at h2
    push_cast at h2
    calc (l : ℝ) ^ 2 / cap ^ 2 = l * l * (1 / cap ^ 2) := by ring
      _ ≤ _ := h2
  have hup : ∑ x ∈ S, (ν x).im ^ 2 ≤ S.card * cap ^ 2 := by
    have h1 := Finset.sum_le_card_nsmul S (fun x => (ν x).im ^ 2) (cap ^ 2) fun x _ =>
      pow_le_pow_left₀ (hy x).le (row_cap h x).2.2.1 2
    rwa [nsmul_eq_mul] at h1
  have e : ({x | (ν x).im ^ 2 / 8 ≤ β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2} :
      Set (Site l)) = ↑S := by
    ext x
    simp [hS]
  rw [e, Set.ncard_coe_finset]
  have hc0 : 0 < cap := by linarith
  calc 5 / 16 * (cap ^ 4)⁻¹ * (l : ℝ) ^ 2 = 5 / 16 * ((l : ℝ) ^ 2 / cap ^ 2) / cap ^ 2 := by
        field_simp
    _ ≤ (S.card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- The imaginary part of the equation for the column of the Green matrix at `x`, used for
(68.3) [disp:lower:2]. -/
private theorem row_column {M E β : ℝ} {V : Site l → ℝ} {ν : Site l → ℂ}
    (h : IsPositiveRoot (hamiltonian M V) E β ν) (x z : Site l) :
    (hamiltonian M V *ᵥ fun w => (((fieldPencil (hamiltonian M V) E β ν)⁻¹ x w).im : ℂ)) z -
        E * (((fieldPencil (hamiltonian M V) E β ν)⁻¹ x z).im : ℂ) =
      ((β * (ν z * (fieldPencil (hamiltonian M V) E β ν)⁻¹ x z).im : ℝ) : ℂ) := by
  obtain ⟨hH, hHr⟩ := hamiltonian_real M V
  set H := hamiltonian M V
  set G := (fieldPencil H E β ν)⁻¹ with hG
  have h1 : (fieldPencil H E β ν *ᵥ fun w => G x w) z =
      (1 : Matrix (Site l) (Site l) ℂ) z x := by
    rw [← mul_nonsing_inv _ h.1, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show (fieldPencil H E β ν)⁻¹ w x = G x w from root_resolvent_symm hH hHr h.1 x w]
  have h2 : (fieldPencil H E β ν *ᵥ fun w => G x w) z =
      (H *ᵥ fun w => G x w) z - E * G x z - β * (ν z * G x z) := by
    rw [fieldPencil, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  have h3 := congrArg Complex.im (h2.symm.trans h1)
  have h4 : ((1 : Matrix (Site l) (Site l) ℂ) z x).im = 0 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  rw [h4, Complex.sub_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul] at h3
  have h5 : (H *ᵥ fun w => ((G x w).im : ℂ)) z = (((H *ᵥ fun w => G x w) z).im : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : H z w = ((H z w).re : ℂ) := Complex.ext (by simp) (by simp [hHr z w])
    rw [e, Complex.im_ofReal_mul, Complex.ofReal_mul]
  rw [h5]
  have h6 : β * (ν z * G x z).im = ((H *ᵥ fun w => G x w) z).im - E * (G x z).im := by linarith
  rw [h6]
  push_cast
  ring

omit [NeZero l] in
/-- The max distance is at most the graph distance. -/
private theorem row_torusDist_graphDist (x w : Site l) : torusDist w x ≤ graphDist x w := by
  have h : ∀ a b : ZMod l, cyclicDist a b = cyclicDist b a := fun a b => by
    unfold cyclicDist
    exact min_comm _ _
  unfold torusDist graphDist
  rw [h w.1, h w.2]
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- (68.3) [disp:lower:2] at one row, for any `M`, `E` with `K = -M (H - E)`. -/
private theorem row_null {a v M E β C cap n ε : ℝ} (ha : 0 < a) (hv : 0 < v) (hβ : 0 < β)
    (hC : 0 ≤ C) (hn : 0 < n) (hε : 8 * (M * β) ^ 2 * cap ^ 4 ≤ ε ^ 2) {V : Site l → ℝ}
    {ν : Site l → ℂ} (hK : scaledK 1 a v V = ((-M : ℝ) : ℂ) • pencil M E V)
    (h : LowerRoot M v E β C cap V ν) {x : Site l}
    (hx : (ν x).im ^ 2 / 8 ≤ β * ∑ z, (ν x).im * (ν z).im *
      ((fieldPencil (hamiltonian M V) E β ν)⁻¹ x z).im ^ 2) :
    NearNull a v ε (√(8 * β * cap ^ 3 * l * (a * √(v / β) / n) ^ 60 * √(C / (β * v)))) n V x := by
  classical
  have hy : ∀ z, 0 < (ν z).im := fun z => (row_cap h z).1
  have hcap1 : 1 ≤ cap := (row_cap h x).2.2.2.2
  have hcap0 : 0 < cap := by linarith
  have hyx : 0 < (ν x).im := hy x
  set G := (fieldPencil (hamiltonian M V) E β ν)⁻¹ with hG
  set g : Site l → ℂ := fun z => ((G x z).im : ℂ) with hg
  set S := ∑ z, (G x z).im ^ 2 with hSdef
  have hgn : ∀ z, ‖g z‖ ^ 2 = (G x z).im ^ 2 := fun z => by
    simp [hg, Complex.norm_real, sq_abs]
  have hS : (ν x).im ≤ 8 * β * cap * S := by
    have h1 : β * ∑ z, (ν x).im * (ν z).im * (G x z).im ^ 2 ≤ β * ((ν x).im * cap * S) := by
      refine mul_le_mul_of_nonneg_left ?_ hβ.le
      rw [hSdef, Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (row_cap h z).2.2.1 (hy x).le) (sq_nonneg _)
    have h2 := hx.trans h1
    exact le_of_mul_le_mul_left (show (ν x).im * (ν x).im ≤ (ν x).im * (8 * β * cap * S) by
      nlinarith) (hy x)
  have hS0 : 0 < S :=
    pos_of_mul_pos_right (lt_of_lt_of_le (hy x) hS) (by positivity)
  have hward : β * ∑ z, (ν z).im * ‖G x z‖ ^ 2 = (ν x).im := row_ward h.root x
  have hW : β * ∑ z, ‖G x z‖ ^ 2 ≤ cap * (ν x).im := by
    have h1 : ∑ z, ‖G x z‖ ^ 2 ≤ cap * ∑ z, (ν z).im * ‖G x z‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (row_cap h z).2.2.2.1
    calc _ ≤ β * (cap * ∑ z, (ν z).im * ‖G x z‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hβ.le
      _ = cap * (β * ∑ z, (ν z).im * ‖G x z‖ ^ 2) := by ring
      _ = cap * (ν x).im := by rw [hward]
  have hKg : ∀ z, (scaledK 1 a v V *ᵥ g) z = ((-(M * β * (ν z * G x z).im) : ℝ) : ℂ) := by
    intro z
    have h1 : (hamiltonian M V *ᵥ g) z - E * g z = ((β * (ν z * G x z).im : ℝ) : ℂ) :=
      row_column h.root x z
    rw [hK, Matrix.smul_mulVec, Pi.smul_apply, pencil, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1]
    push_cast
    ring
  have hKg2 : ∑ z, ‖(scaledK 1 a v V *ᵥ g) z‖ ^ 2 ≤
      (M * β) ^ 2 * cap ^ 2 * ∑ z, ‖G x z‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [hKg, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq, mul_pow,
      mul_assoc ((M * β) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (row_im_le _).trans ?_
    rw [← mul_pow, norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (row_cap h z).2.1 (norm_nonneg _)) 2
  set f : Site l → ℂ := (((√S)⁻¹ : ℝ) : ℂ) • g with hf
  have hfn : ∀ z, ‖f z‖ ^ 2 = S⁻¹ * (G x z).im ^ 2 := fun z => by
    rw [hf, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt hS0.le, hgn]
  have hfK : ∀ z, ‖(scaledK 1 a v V *ᵥ f) z‖ ^ 2 =
      S⁻¹ * ‖(scaledK 1 a v V *ᵥ g) z‖ ^ 2 := fun z => by
    rw [hf, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hS0.le]
  refine ⟨f, ?_, ?_, ?_⟩
  · simp only [hfn, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hS0.ne'
  · simp only [hfK, ← Finset.mul_sum]
    refine le_trans ?_ hε
    rw [inv_mul_le_iff₀ hS0]
    refine hKg2.trans ?_
    have h1 : ∑ z, ‖G x z‖ ^ 2 ≤ 8 * cap ^ 2 * S := by
      refine le_of_mul_le_mul_left (hW.trans ?_) hβ
      nlinarith [mul_le_mul_of_nonneg_left hS hcap0.le]
    calc (M * β) ^ 2 * cap ^ 2 * ∑ z, ‖G x z‖ ^ 2
        ≤ (M * β) ^ 2 * cap ^ 2 * (8 * cap ^ 2 * S) := by gcongr
      _ = S * (8 * (M * β) ^ 2 * cap ^ 4) := by ring
  · set q := a * √(v / β) / n with hq
    have hsq : 0 < √(v / β) := Real.sqrt_pos.2 (div_pos hv hβ)
    have hq0 : 0 < q := by positivity
    set F := Finset.univ.filter (fun w => n ≤ a * (torusDist w x : ℝ)) with hF
    have hdist : ∀ w ∈ F, q⁻¹ ≤ graphDist x w / √(v / β) := by
      intro w hw
      have h1 : n ≤ a * (graphDist x w : ℝ) :=
        (Finset.mem_filter.1 hw).2.trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast row_torusDist_graphDist x w) ha.le)
      rw [hq, inv_div, div_le_div_iff₀ (mul_pos ha hsq) hsq]
      calc n * √(v / β) ≤ a * (graphDist x w : ℝ) * √(v / β) :=
            mul_le_mul_of_nonneg_right h1 hsq.le
        _ = (graphDist x w : ℝ) * (a * √(v / β)) := by ring
    have hmom : ∑ w ∈ F, ‖G x w‖ ^ 4 ≤ C * (ν x).im ^ 2 / (β * v) * q ^ 120 := by
      have h1 : β * v / (ν x).im ^ 2 *
          ∑ z, (graphDist x z / √(v / β)) ^ 120 * ‖G x z‖ ^ 4 ≤ C := h.moment x
      have h2 : (∑ w ∈ F, ‖G x w‖ ^ 4) * q⁻¹ ^ 120 ≤
          ∑ z, (graphDist x z / √(v / β)) ^ 120 * ‖G x z‖ ^ 4 := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum fun w hw => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun w _ _ => by positivity)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (inv_nonneg.2 hq0.le) (hdist w hw) 120) (by positivity)
      have h3 : ∑ z, (graphDist x z / √(v / β)) ^ 120 * ‖G x z‖ ^ 4 ≤
          C * (ν x).im ^ 2 / (β * v) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (hy x) 2)] at h1
        rw [le_div_iff₀ (mul_pos hβ hv), mul_comm]
        exact h1
      rw [inv_pow] at h2
      exact ((mul_inv_le_iff₀ (pow_pos hq0 120)).1 h2).trans
        (mul_le_mul_of_nonneg_right h3 (pow_nonneg hq0.le _))
    have hcs : ∑ w ∈ F, ‖G x w‖ ^ 2 ≤ l * (ν x).im * √(C / (β * v)) * q ^ 60 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun w => ‖G x w‖ ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have h2 : (F.card : ℝ) ≤ (l : ℝ) ^ 2 := by
        have h3 := Finset.card_le_univ F
        rw [Fintype.card_prod, ZMod.card, ← sq] at h3
        exact_mod_cast h3
      have h3 : ∑ w ∈ F, (‖G x w‖ ^ 2) ^ 2 = ∑ w ∈ F, ‖G x w‖ ^ 4 :=
        Finset.sum_congr rfl fun w _ => by ring
      rw [h3] at h1
      have h4 : (∑ w ∈ F, ‖G x w‖ ^ 2) ^ 2 ≤
          (l * (ν x).im * √(C / (β * v)) * q ^ 60) ^ 2 := by
        refine h1.trans ((mul_le_mul h2 hmom (by positivity) (by positivity)).trans_eq ?_)
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hC (mul_pos hβ hv).le)]
        ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h4
    rw [Real.sq_sqrt (by positivity)]
    simp only [hfn, ← Finset.mul_sum]
    rw [inv_mul_le_iff₀ hS0]
    refine ((Finset.sum_le_sum fun w _ => row_im_le (G x w)).trans hcs).trans ?_
    have h2 : (ν x).im ≤ 8 * β * cap ^ 3 * S :=
      hS.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_self_pow₀ hcap1 three_ne_zero) (by positivity)) hS0.le)
    calc l * (ν x).im * √(C / (β * v)) * q ^ 60
        = (ν x).im * (l * √(C / (β * v)) * q ^ 60) := by ring
      _ ≤ 8 * β * cap ^ 3 * S * (l * √(C / (β * v)) * q ^ 60) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = S * (8 * β * cap ^ 3 * l * q ^ 60 * √(C / (β * v))) := by ring

/-- (68.3) [disp:lower:2] on the reference mesh at one row with a large imaginary part, from the
column of the imaginary part, with the four factors of the estimate of its tail kept. The power
`60` is half of the moment order `120` of (L) [eq:lower]. -/
theorem imag_row_null {a v T C cap n : ℝ} (ha : 0 < a) (hv : 0 < v) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hn : 0 < n) {V : Site l → ℝ} {ν : Site l → ℂ}
    (h : LowerRoot (invDisorder a) v (branchEnergy 1 a v) (termVar (invDisorder a) T) C cap V ν)
    {x : Site l} (hx : (ν x).im ^ 2 / 8 ≤ termVar (invDisorder a) T * ∑ z, (ν x).im * (ν z).im *
      ((fieldPencil (hamiltonian (invDisorder a) V) (branchEnergy 1 a v)
        (termVar (invDisorder a) T) ν)⁻¹ x z).im ^ 2) :
    NearNull a v (6 * cap ^ 3 * Real.exp (-T))
      (√(8 * termVar (invDisorder a) T * cap ^ 3 * l *
        (a * √(v / termVar (invDisorder a) T) / n) ^ 60 *
          √(C / (termVar (invDisorder a) T * v)))) n V x := by
  have hM : 0 < invDisorder a := by
    rw [invDisorder]
    positivity
  have he : 2 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have he1 : 0 < Real.exp T - 1 := by linarith
  have hβ : 0 < termVar (invDisorder a) T := by
    rw [termVar]
    positivity
  have hMβ : invDisorder a * termVar (invDisorder a) T = (Real.exp T - 1)⁻¹ := by
    rw [termVar]
    field_simp
  have hρ : invDisorder a * termVar (invDisorder a) T ≤ 2 * Real.exp (-T) := by
    rw [hMβ, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ he1 (Real.exp_pos T)]
    linarith
  have hcap1 : 1 ≤ cap := (row_cap h x).2.2.2.2
  refine row_null ha hv hβ hC hn ?_ (scaledK_pencil ha v V) h hx
  have h1 : (invDisorder a * termVar (invDisorder a) T) ^ 2 ≤ (2 * Real.exp (-T)) ^ 2 :=
    pow_le_pow_left₀ (mul_pos hM hβ).le hρ 2
  have h2 : cap ^ 4 ≤ cap ^ 6 := pow_le_pow_right₀ hcap1 (by norm_num)
  calc 8 * (invDisorder a * termVar (invDisorder a) T) ^ 2 * cap ^ 4
      ≤ 8 * (2 * Real.exp (-T)) ^ 2 * cap ^ 6 := by gcongr
    _ ≤ (6 * cap ^ 3 * Real.exp (-T)) ^ 2 := by
        nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans hcap1) 6)
          (sq_nonneg (Real.exp (-T)))]

end AndersonEdge
