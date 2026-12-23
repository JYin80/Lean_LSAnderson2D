module

public import Anderson2D.Native.Contact
public import Anderson2D.Native.Root
public import Anderson2D.Scatter.Matrix

/-!
# The two-copy matrix of the native evolution

The two-copy matrix `𝒯 = [R; √B] G [R, √B]` at the regularized root, its energy `𝓔_f`, the
mixed moment `J`, the weights `H_x²` and the halved chord coordinates; the identities (40.8)
[ct:full], the contraction of `S_g` and the chord bound before (40.17).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

variable {L : ℕ} [NeZero L]

/-! ### The two-copy objects -/

/-- The lattice site of a two-copy index (`inl` = active copy 𝒜, `inr` = permanent copy ℬ). -/
def twoSite : Site L ⊕ Site L → Site L := Sum.elim id id

/-- The weights `R = √(βy)` on 𝒜 and `√B`, `B = Y(D + δ)`, on ℬ. -/
def twoW (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L) : Site L ⊕ Site L → ℝ :=
  Sum.elim (fun x => Real.sqrt (d.β * d.y x)) (fun x => Real.sqrt (Y * (a x + δ)))

/-- The two-copy matrix `𝒯 = [R; √B] G [R, √B]` of §40.5. -/
def ctTwo (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L) :
    Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ :=
  Matrix.of fun i j => ((twoW Y δ a d i : ℝ) : ℂ) * d.G (twoSite i) (twoSite j) *
    ((twoW Y δ a d j : ℝ) : ℂ)

/-- The energy `𝓔_f = ½∑_{a,b}|𝒯_ab|²(f_a − f_b)²` of §40.6. -/
def ctEnergy (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) (f : Site L → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, ‖T i j‖ ^ 2 * (f (twoSite i) - f (twoSite j)) ^ 2

/-- The mixed moment `J = ∑_{b ∈ ℬ, x ∈ 𝒜} ρ_bx^k |U_bx|² / (βV)` of §40.6. -/
def ctJ (k : ℕ) (d : RespData L) (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) : ℝ :=
  (∑ b, ∑ x, d.rho b x ^ k * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2) / (d.β * (L : ℝ) ^ 2)

/-- `H_x² = 1 + s_x^{−2}∑_a ρ_ax^k |𝒯_ax|²` of §40.6. -/
def ctHsq (k : ℕ) (d : RespData L) (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
    (x : Site L) : ℝ :=
  1 + (d.β * d.y x ^ 2)⁻¹ * ∑ i, d.rho (twoSite i) x ^ k * ‖T i (Sum.inl x)‖ ^ 2

/-- The halved chord coordinates `X_c^{(L)}/2`, `c = 1, …, 4`, before (40.17). -/
def ctChordCoord (L : ℕ) [NeZero L] (c : Fin 4) (x : Site L) : ℝ :=
  (L : ℝ) / (2 * Real.pi) *
    ![Real.cos (2 * Real.pi * ((x.1.val : ℕ) : ℝ) / L),
      Real.sin (2 * Real.pi * ((x.1.val : ℕ) : ℝ) / L),
      Real.cos (2 * Real.pi * ((x.2.val : ℕ) : ℝ) / L),
      Real.sin (2 * Real.pi * ((x.2.val : ℕ) : ℝ) / L)] c

/-! ### The Ward identity of the pencil in matrix form -/

omit [NeZero L] in
/-- The entries of the pencil of (40.6) [ct:ward]. -/
private lemma two_pencil_apply (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ)
    (E δ η : ℝ) (z : ℂ) (ν : Site L → ℂ) (i j : Site L) :
    ctPencil H a E δ η z ν i j = (H i j : ℂ) +
      if i = j then -(E : ℂ) + z * (a i : ℂ) - Complex.I * δ - (η : ℂ) * ν i else 0 := by
  by_cases h : i = j
  · subst h
    simp only [ctPencil, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply_eq, diagonal_apply_eq, Matrix.map_apply, smul_eq_mul, ite_true]
    ring
  · simp [ctPencil, h]

/-- The torus Hamiltonian is symmetric. -/
private lemma two_ham_symm (v : Site L → ℝ) : (torusHam L v).IsSymm := by
  have hhop : ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  unfold Matrix.IsSymm
  simp only [torusHam, Matrix.transpose_add, hhop, Matrix.diagonal_transpose]

omit [NeZero L] in
/-- At `z = −i` the pencil of (40.6) differs from its conjugate transpose by
`2i diag(a + δ + η Im ν)`. -/
private lemma two_pencil_conj (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (E δ η : ℝ) (ν : Site L → ℂ) :
    (ctPencil H a E δ η (-Complex.I) ν)ᴴ - ctPencil H a E δ η (-Complex.I) ν =
      (2 * Complex.I) • diagonal (fun k => ((a k + δ + η * (ν k).im : ℝ) : ℂ)) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, two_pencil_apply,
    two_pencil_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true, diagonal_apply_eq, smul_eq_mul, Complex.star_def]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_re, Complex.mul_im]
      ring
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ite_false, diagonal_apply_ne _ h, smul_zero, add_zero, Complex.star_def,
      Complex.conj_ofReal, hH.apply i j, sub_self]

/-- If `GP = PG = 1` and `Pᴴ − P = 2i B` with `B` diagonal, then
`G − Gᴴ = 2i G B Gᴴ = 2i Gᴴ B G`. -/
private lemma two_ward_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (P G : Matrix ι ι ℂ)
    (hGP : G * P = 1) (hPG : P * G = 1) (b : ι → ℂ)
    (hb : Pᴴ - P = (2 * Complex.I) • diagonal b) :
    G - Gᴴ = (2 * Complex.I) • (G * diagonal b * Gᴴ) ∧
      G - Gᴴ = (2 * Complex.I) • (Gᴴ * diagonal b * G) := by
  have h1 : Pᴴ * Gᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hGP, Matrix.conjTranspose_one]
  have h2 : Gᴴ * Pᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hPG, Matrix.conjTranspose_one]
  constructor
  · have : G * (Pᴴ - P) * Gᴴ = G - Gᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc G Pᴴ Gᴴ, h1, Matrix.mul_one, hGP,
        Matrix.one_mul]
    rw [← this, hb, Matrix.mul_smul, Matrix.smul_mul]
  · have : Gᴴ * (Pᴴ - P) * G = G - Gᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc Gᴴ P G, hPG,
        Matrix.mul_one]
    rw [← this, hb, Matrix.mul_smul, Matrix.smul_mul]

/-- The entries of `G − Gᴴ = 2i Gᴴ B G` for symmetric `G` and real `B`:
`Im G_ij = ∑ₖ conj(G_ki) b_k G_kj`. -/
private lemma two_ward_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (hsym : ∀ i j, G i j = G j i) (b : ι → ℝ)
    (hmat : G - Gᴴ = (2 * Complex.I) • (Gᴴ * diagonal (fun k => (b k : ℂ)) * G)) (i j : ι) :
    (((G i j).im : ℝ) : ℂ) = ∑ k, starRingEnd ℂ (G k i) * (b k : ℂ) * G k j := by
  have h := congrFun (congrFun hmat i) j
  rw [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply] at h
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, smul_eq_mul] at h
  rw [hsym j i, Complex.sub_conj] at h
  have h2 : ((2 * (G i j).im : ℝ) : ℂ) = 2 * ((((G i j).im : ℝ) : ℂ)) := by push_cast; ring
  rw [h2] at h
  have h3 : (2 * Complex.I) * (((G i j).im : ℝ) : ℂ) =
      (2 * Complex.I) * ∑ k, starRingEnd ℂ (G k i) * (b k : ℂ) * G k j := by
    rw [← h]; ring
  exact mul_left_cancel₀ (by simp) h3


/-- (40.6) [ct:ward] in physical units, entrywise: for the inverse `G` of the pencil at `z = −i`,
`Im G_ij = ∑ₖ conj(G_ki) (a_k + δ + η Im ν_k) G_kj`. -/
private lemma two_ward_root (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm) (a : Site L → ℝ)
    (E δ η : ℝ) (ν : Site L → ℂ) (hu : IsUnit (ctPencil H a E δ η (-Complex.I) ν).det)
    (i j : Site L) :
    ((((ctPencil H a E δ η (-Complex.I) ν)⁻¹ i j).im : ℝ) : ℂ) =
      ∑ k, starRingEnd ℂ ((ctPencil H a E δ η (-Complex.I) ν)⁻¹ k i) *
        ((a k + δ + η * (ν k).im : ℝ) : ℂ) * (ctPencil H a E δ η (-Complex.I) ν)⁻¹ k j := by
  have hGP := Matrix.nonsing_inv_mul _ hu
  have hPG := Matrix.mul_nonsing_inv _ hu
  have hmat := (two_ward_mat _ _ hGP hPG _ (two_pencil_conj H hH a E δ η ν)).2
  exact two_ward_entry _ (fun i j => root_inv_symm H hH a E δ η (-Complex.I) ν i j) _ hmat i j

/-- The regularized root at `z = −i` is a root of (40.6) in physical units. -/
private lemma two_root (Y E δ γ s : ℝ) (v a : Site L → ℝ) (hδ : 0 < δ) (hγ : 0 < γ)
    (ha : ∀ x, 0 ≤ a x) :
    IsCtRoot (torusHam L v) a E δ (remVar γ s / Y ^ 2) (-Complex.I)
      (ctRoot (torusHam L v) a E δ (remVar γ s / Y ^ 2) (-Complex.I)) := by
  have hβ : 0 ≤ remVar γ s / Y ^ 2 := div_nonneg (by unfold remVar; positivity) (sq_nonneg _)
  exact rootAnalytic_isCtRoot (torusHam L v) (two_ham_symm v) a ha E δ _ hδ hβ (-Complex.I)
    (by simp)

/-- (40.6) [ct:ward] for the regularized state in scaled units, entrywise:
`Im G_ij = ∑ₖ conj(G_ki) (β y_k + Y (a_k + δ)) G_kj`. -/
private lemma two_ward_scaled (Y E δ γ s : ℝ) (v a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (i j : Site L) :
    ((((ctRegState Y E δ γ s v a (-Complex.I)).G i j).im : ℝ) : ℂ) =
      ∑ k, starRingEnd ℂ ((ctRegState Y E δ γ s v a (-Complex.I)).G k i) *
        (((ctRegState Y E δ γ s v a (-Complex.I)).β *
          (ctRegState Y E δ γ s v a (-Complex.I)).y k + Y * (a k + δ) : ℝ) : ℂ) *
        (ctRegState Y E δ γ s v a (-Complex.I)).G k j := by
  have hr := two_root Y E δ γ s v a hδ hγ ha
  have hW := two_ward_root (torusHam L v) (two_ham_symm v) a E δ (remVar γ s / Y ^ 2) _ hr.1 i j
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  simp only [ctRegState, Matrix.smul_apply, smul_eq_mul, RespData.y, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, map_mul, Complex.conj_ofReal] at hW ⊢
  set Gp := (ctPencil (torusHam L v) a E δ (remVar γ s / Y ^ 2) (-Complex.I)
    (ctRoot (torusHam L v) a E δ (remVar γ s / Y ^ 2) (-Complex.I)))⁻¹ with hGp
  set ν := ctRoot (torusHam L v) a E δ (remVar γ s / Y ^ 2) (-Complex.I) with hν
  rw [Complex.ofReal_mul, hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  field_simp
  ring


/-- For a symmetric matrix `M`, the imaginary part of the quadratic form
`∑ conj(uᵢ) Mᵢⱼ uⱼ` is `∑ conj(uᵢ) (Im Mᵢⱼ) uⱼ`. -/
private lemma two_im_quad {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (hM : ∀ i j, M i j = M j i)
    (u : ι → ℂ) :
    (((∑ i, ∑ j, starRingEnd ℂ (u i) * M i j * u j).im : ℝ) : ℂ) =
      ∑ i, ∑ j, starRingEnd ℂ (u i) * (((M i j).im : ℝ) : ℂ) * u j := by
  set q := ∑ i, ∑ j, starRingEnd ℂ (u i) * M i j * u j with hq
  have hconj : starRingEnd ℂ q = ∑ i, ∑ j, starRingEnd ℂ (u i) * starRingEnd ℂ (M i j) * u j := by
    simp only [hq, map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hM i j]
    ring
  have h1 : q - starRingEnd ℂ q =
      ∑ i, ∑ j, starRingEnd ℂ (u i) * (((2 * (M i j).im : ℝ) : ℂ) * Complex.I) * u j := by
    rw [hconj, hq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.sub_conj]
    ring
  rw [Complex.sub_conj] at h1
  have h2 : (2 * Complex.I) * (((q.im : ℝ)) : ℂ) =
      (2 * Complex.I) * ∑ i, ∑ j, starRingEnd ℂ (u i) * (((M i j).im : ℝ) : ℂ) * u j := by
    have e1 : ((2 * q.im : ℝ) : ℂ) * Complex.I = (2 * Complex.I) * ((q.im : ℝ) : ℂ) := by
      push_cast; ring
    rw [← e1, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  exact mul_left_cancel₀ (by simp) h2


/-- (40.8) [ct:full] for a state whose resolvent is symmetric and satisfies the entrywise Ward
identity `Im G_ij = ∑ₖ conj(G_ki) (β y_k + Y (a_k + δ)) G_kj` with `Im G_xx = y_x`. -/
private lemma two_full_of_ward (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L) (hY : 0 < Y)
    (hδ : 0 < δ) (ha : ∀ x, 0 ≤ a x) (hβ : 0 ≤ d.β) (hy : ∀ x, 0 ≤ d.y x)
    (hsym : ∀ i j, d.G i j = d.G j i)
    (hward : ∀ i j, (((d.G i j).im : ℝ) : ℂ) =
      ∑ k, starRingEnd ℂ (d.G k i) * ((d.β * d.y k + Y * (a k + δ) : ℝ) : ℂ) * d.G k j)
    (hdiag : ∀ x, (d.G x x).im = d.y x) :
    (ctTwo Y δ a d)ᵀ = ctTwo Y δ a d ∧
      (Matrix.of fun i j => (((ctTwo Y δ a d i j).im : ℝ) : ℂ)) =
        (ctTwo Y δ a d)ᴴ * ctTwo Y δ a d ∧
      (ctTwo Y δ a d)ᴴ * ctTwo Y δ a d = ctTwo Y δ a d * (ctTwo Y δ a d)ᴴ ∧
      (∀ u : Site L ⊕ Site L → ℂ,
        ∑ i, ‖(ctTwo Y δ a d *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2) ∧
      ∀ x, ∑ i, ‖ctTwo Y δ a d i (Sum.inl x)‖ ^ 2 = d.β * d.y x ^ 2 := by
  set T := ctTwo Y δ a d with hT
  set w := twoW Y δ a d with hw
  have hTij : ∀ i j, T i j =
      ((w i : ℝ) : ℂ) * d.G (twoSite i) (twoSite j) * ((w j : ℝ) : ℂ) := fun i j => rfl
  have hsum : ∀ f : Site L → ℂ, ∑ k : Site L ⊕ Site L, ((w k : ℝ) : ℂ) ^ 2 * f (twoSite k) =
      ∑ x, ((d.β * d.y x + Y * (a x + δ) : ℝ) : ℂ) * f x := by
    intro f
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hax := ha x
    have h1 : ((w (Sum.inl x) : ℝ) : ℂ) ^ 2 = ((d.β * d.y x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]
      exact congrArg _ (Real.sq_sqrt (mul_nonneg hβ (hy x)))
    have h2 : ((w (Sum.inr x) : ℝ) : ℂ) ^ 2 = ((Y * (a x + δ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]
      exact congrArg _ (Real.sq_sqrt (by positivity))
    have e1 : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
    have e2 : twoSite (Sum.inr x : Site L ⊕ Site L) = x := rfl
    rw [e1, e2, h1, h2]
    push_cast
    ring
  have hTHT : ∀ i j, (Tᴴ * T) i j = ((w i * w j : ℝ) : ℂ) *
      ∑ x, ((d.β * d.y x + Y * (a x + δ) : ℝ) : ℂ) *
        (starRingEnd ℂ (d.G x (twoSite i)) * d.G x (twoSite j)) := by
    intro i j
    rw [Matrix.mul_apply, ← hsum (fun x => starRingEnd ℂ (d.G x (twoSite i)) * d.G x (twoSite j)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, hTij, Complex.star_def, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hTTH : ∀ i j, (T * Tᴴ) i j = ((w i * w j : ℝ) : ℂ) *
      ∑ x, ((d.β * d.y x + Y * (a x + δ) : ℝ) : ℂ) *
        (d.G (twoSite i) x * starRingEnd ℂ (d.G (twoSite j) x)) := by
    intro i j
    rw [Matrix.mul_apply, ← hsum (fun x => d.G (twoSite i) x * starRingEnd ℂ (d.G (twoSite j) x)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, hTij, Complex.star_def, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hImT : ∀ i j, (((T i j).im : ℝ) : ℂ) =
      ((w i * w j : ℝ) : ℂ) * (((d.G (twoSite i) (twoSite j)).im : ℝ) : ℂ) := by
    intro i j
    have : T i j = ((w i * w j : ℝ) : ℂ) * d.G (twoSite i) (twoSite j) := by
      rw [hTij]; push_cast; ring
    rw [this, Complex.im_ofReal_mul]
    push_cast
    rfl
  have hward' : ∀ i j, (((d.G i j).im : ℝ) : ℂ) =
      ∑ k, d.G i k * ((d.β * d.y k + Y * (a k + δ) : ℝ) : ℂ) * starRingEnd ℂ (d.G j k) := by
    intro i j
    have h := congrArg (starRingEnd ℂ) (hward i j)
    rw [Complex.conj_ofReal, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal, hsym k i, hsym k j]
  have hIm1 : (Matrix.of fun i j => (((T i j).im : ℝ) : ℂ)) = Tᴴ * T := by
    ext i j
    rw [Matrix.of_apply, hImT, hTHT, hward (twoSite i) (twoSite j)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hIm2 : (Matrix.of fun i j => (((T i j).im : ℝ) : ℂ)) = T * Tᴴ := by
    ext i j
    rw [Matrix.of_apply, hImT, hTTH, hward' (twoSite i) (twoSite j)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hTsym : ∀ i j, T i j = T j i := by
    intro i j
    rw [hTij, hTij, hsym (twoSite i) (twoSite j)]
    ring
  refine ⟨?_, hIm1, hIm1.symm.trans hIm2, ?_, ?_⟩
  · ext i j
    exact (hTsym j i)
  · intro u
    set v := T *ᵥ u with hv
    have hN2 : ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, starRingEnd ℂ (u i) * (((T i j).im : ℝ) : ℂ) * u j := by
      have e1 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      have e2 : star v ⬝ᵥ v = star u ⬝ᵥ ((Tᴴ * T) *ᵥ u) := by
        rw [hv, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← dotProduct_mulVec]
      rw [← e1, e2, ← hIm1]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hq := two_im_quad T hTsym u
    have hqv : ∑ i, ∑ j, starRingEnd ℂ (u i) * T i j * u j = ∑ i, starRingEnd ℂ (u i) * v i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hv, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    set q := ∑ i, starRingEnd ℂ (u i) * v i with hqdef
    have hN2q : ∑ i, ‖v i‖ ^ 2 = q.im := by
      have := hN2.trans hq.symm
      rw [hqv] at this
      exact Complex.ofReal_injective this
    have hqc : q.im ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
      refine (Complex.im_le_norm q).trans ((norm_sum_le _ _).trans (le_of_eq ?_))
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, Complex.norm_conj]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
    have hN1 : 0 ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hN2n : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hN2q] at hN2n hcs ⊢
    by_contra hlt
    push Not at hlt
    nlinarith
  · intro x
    have h := congrFun (congrFun hIm1.symm (Sum.inl x)) (Sum.inl x)
    rw [Matrix.mul_apply, Matrix.of_apply, hImT] at h
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul'] at h
    have hw2 : w (Sum.inl x) * w (Sum.inl x) = d.β * d.y x :=
      Real.mul_self_sqrt (mul_nonneg hβ (hy x))
    have hdx : (d.G (twoSite (Sum.inl x)) (twoSite (Sum.inl x))).im = d.y x := hdiag x
    rw [hw2, hdx] at h
    have h2 : ((∑ k, ‖T k (Sum.inl x)‖ ^ 2 : ℝ) : ℂ) = ((d.β * d.y x ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [h]
      push_cast
      ring
    exact_mod_cast h2


/-- For symmetric `G` obeying the entrywise Ward identity `Im G_ij = ∑ₖ conj(G_ki) bₖ G_kj` with
real `b`, the quadratic form of `G` has imaginary part `Im ⟨w, G w⟩ = ∑ₖ bₖ |(G w)ₖ|²`. -/
private lemma two_ward_quad {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ)
    (hsym : ∀ i j, G i j = G j i) (b : ι → ℝ)
    (hW : ∀ i j, (((G i j).im : ℝ) : ℂ) = ∑ k, starRingEnd ℂ (G k i) * (b k : ℂ) * G k j)
    (w : ι → ℂ) :
    (∑ i, starRingEnd ℂ (w i) * (G *ᵥ w) i).im = ∑ k, b k * ‖(G *ᵥ w) k‖ ^ 2 := by
  set g := G *ᵥ w with hg
  have hQ : ∑ i, starRingEnd ℂ (w i) * g i = ∑ i, ∑ j, starRingEnd ℂ (w i) * G i j * w j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hQ]
  apply Complex.ofReal_injective
  rw [two_im_quad G hsym w]
  have hk : ∀ k, ∑ i, ∑ j, starRingEnd ℂ (w i) *
      (starRingEnd ℂ (G k i) * (b k : ℂ) * G k j) * w j =
      (b k : ℂ) * (starRingEnd ℂ (g k) * g k) := by
    intro k
    have h1 : starRingEnd ℂ (g k) * g k = ∑ i, ∑ j,
        starRingEnd ℂ (G k i) * starRingEnd ℂ (w i) * (G k j * w j) := by
      simp only [hg, Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [Finset.sum_mul_sum]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  calc ∑ i, ∑ j, starRingEnd ℂ (w i) * (((G i j).im : ℝ) : ℂ) * w j
      = ∑ i, ∑ j, ∑ k, starRingEnd ℂ (w i) *
          (starRingEnd ℂ (G k i) * (b k : ℂ) * G k j) * w j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hW, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ k, ∑ j, starRingEnd ℂ (w i) *
          (starRingEnd ℂ (G k i) * (b k : ℂ) * G k j) * w j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, starRingEnd ℂ (w i) *
          (starRingEnd ℂ (G k i) * (b k : ℂ) * G k j) * w j := Finset.sum_comm
    _ = ∑ k, (b k : ℂ) * (starRingEnd ℂ (g k) * g k) := Finset.sum_congr rfl fun k _ => hk k
    _ = ((∑ k, b k * ‖g k‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.conj_mul']

/-- The square of the modulus of `u + 2i s g` for real `s`. -/
private lemma two_norm_expand (u g : ℂ) (s : ℝ) :
    ‖u + 2 * Complex.I * (s : ℂ) * g‖ ^ 2 =
      ‖u‖ ^ 2 + 4 * s ^ 2 * ‖g‖ ^ 2 - 4 * (s * (starRingEnd ℂ u * g).im) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

/-! ### (40.8) [ct:full], the contraction of `S_g`, the chord bound -/


/-- (40.8) [ct:full]: `𝒯` is symmetric, `Im 𝒯 = 𝒯*𝒯 = 𝒯𝒯*`, `‖𝒯‖ ≤ 1`, and the column of an
active site has squared norm `s_x² = βy_x²`. -/
theorem ct_full (Y E δ γ s : ℝ) (v a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (ha : ∀ x, 0 ≤ a x) :
    (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)))ᵀ =
        ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) ∧
      (Matrix.of fun i j =>
          (((ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) i j).im : ℝ) : ℂ)) =
        (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)))ᴴ *
          ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) ∧
      (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)))ᴴ *
          ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) =
        ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) *
          (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)))ᴴ ∧
      (∀ u : Site L ⊕ Site L → ℂ,
        ∑ i, ‖(ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) *ᵥ u) i‖ ^ 2 ≤
          ∑ i, ‖u i‖ ^ 2) ∧
      ∀ x, ∑ i, ‖ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) i (Sum.inl x)‖ ^ 2 =
        (ctRegState Y E δ γ s v a (-Complex.I)).β *
          (ctRegState Y E δ γ s v a (-Complex.I)).y x ^ 2 := by
  have hr := two_root Y E δ γ s v a hδ hγ ha
  have hGsym : ∀ i j, (ctRegState Y E δ γ s v a (-Complex.I)).G i j =
      (ctRegState Y E δ γ s v a (-Complex.I)).G j i := by
    intro i j
    simp only [ctRegState, Matrix.smul_apply, smul_eq_mul]
    rw [root_inv_symm (torusHam L v) (two_ham_symm v) a E δ _ (-Complex.I) _ i j]
  refine two_full_of_ward Y δ a _ hY hδ ha ?_ ?_ hGsym
    (two_ward_scaled Y E δ γ s v a hY hδ hγ ha) ?_
  · change 0 ≤ remVar γ s
    unfold remVar
    positivity
  · intro x
    change 0 ≤ (((Y⁻¹ : ℝ) : ℂ) *
      ctRoot (torusHam L v) a E δ (remVar γ s / Y ^ 2) (-Complex.I) x).im
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 hY.le) (hr.2.1 x)
  · intro x
    simp only [ctRegState, Matrix.smul_apply, smul_eq_mul, RespData.y]
    rw [← hr.2.2 x]

/-- (O3): `S_g` is a contraction at nonnegative strengths, by (40.6) [ct:ward]. -/
theorem ctScat_contract (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm) (a : Site L → ℝ)
    (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) :
    OpNormLe (ctScat H a E δ η) 1 := by
  intro u
  have hr := rootAnalytic_isCtRoot H hH a ha E δ η hδ hη (-Complex.I) (by simp)
  set ν := ctRoot H a E δ η (-Complex.I) with hν
  set Gp := (ctPencil H a E δ η (-Complex.I) ν)⁻¹ with hGp
  have hsym : ∀ i j, Gp i j = Gp j i := fun i j => root_inv_symm H hH a E δ η (-Complex.I) ν i j
  have hW := two_ward_root H hH a E δ η ν hr.1
  set s : Site L → ℝ := fun x => Real.sqrt (a x) with hs
  have hs2 : ∀ x, s x ^ 2 = a x := fun x => Real.sq_sqrt (ha x)
  set w : Site L → ℂ := fun x => (s x : ℂ) * u x with hw
  set g : Site L → ℂ := Gp *ᵥ w with hg
  have hSu : ∀ x, (ctScat H a E δ η *ᵥ u) x = u x + 2 * Complex.I * (s x : ℂ) * g x := by
    intro x
    have hd : (diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)) *ᵥ u) = w := by
      funext y
      simp [Matrix.mulVec_diagonal, hw, hs]
    have : ctScat H a E δ η *ᵥ u = u + (2 * Complex.I) •
        (diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)) *ᵥ (Gp *ᵥ w)) := by
      unfold ctScat
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hd]
    rw [this, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
    ring
  have hnorm : ∀ x, ‖(ctScat H a E δ η *ᵥ u) x‖ ^ 2 = ‖u x‖ ^ 2 + 4 * a x * ‖g x‖ ^ 2 -
      4 * (s x * (starRingEnd ℂ (u x) * g x).im) := by
    intro x
    rw [hSu, two_norm_expand, hs2]
  have hQim : (∑ i, starRingEnd ℂ (w i) * g i).im =
      ∑ k, (a k + δ + η * (ν k).im) * ‖g k‖ ^ 2 :=
    two_ward_quad Gp hsym (fun k => a k + δ + η * (ν k).im) hW w
  have hQ2 : (∑ i, starRingEnd ℂ (w i) * g i).im =
      ∑ i, s i * (starRingEnd ℂ (u i) * g i).im := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : starRingEnd ℂ (w i) * g i = (s i : ℂ) * (starRingEnd ℂ (u i) * g i) := by
      simp only [hw, map_mul, Complex.conj_ofReal]
      ring
    rw [this, Complex.im_ofReal_mul]
  have hb : ∑ k, (a k + δ + η * (ν k).im) * ‖g k‖ ^ 2 =
      (∑ k, a k * ‖g k‖ ^ 2) + ∑ k, (δ + η * (ν k).im) * ‖g k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hnn : 0 ≤ ∑ k, (δ + η * (ν k).im) * ‖g k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by have := hr.2.1 k; positivity) (sq_nonneg _)
  have h1 : ∑ x, ‖(ctScat H a E δ η *ᵥ u) x‖ ^ 2 = (∑ x, ‖u x‖ ^ 2) +
      4 * (∑ x, a x * ‖g x‖ ^ 2) - 4 * ∑ x, s x * (starRingEnd ℂ (u x) * g x).im := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hnorm]
    ring
  rw [h1, ← hQ2, hQim, hb]
  linarith

/-- `chordSq = 4∑_c (X_c/2(x) − X_c/2(y))²`. -/
theorem chordSq_eq_ctChord (x y : Site L) :
    chordSq L x y = 4 * ∑ c : Fin 4, (ctChordCoord L c x - ctChordCoord L c y) ^ 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [chordSq, ctChordCoord, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- Two points of `ZMod L` differing by the residue of `k` have angles differing by `2πk/L`
modulo a multiple of `2π`. -/
private lemma two_angle_shift (u v : ZMod L) (k : ℤ) (hk : (k : ZMod L) = u - v) :
    ∃ m : ℤ, 2 * Real.pi * ((u.val : ℕ) : ℝ) / L =
      2 * Real.pi * ((v.val : ℕ) : ℝ) / L + 2 * Real.pi * (k : ℝ) / L - m * (2 * Real.pi) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h : (((u.val : ℤ) - v.val : ℤ) : ZMod L) = ((k : ℤ) : ZMod L) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hk]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨m, hm⟩ := h
  have hm' : (k : ℝ) - ((u.val : ℕ) - (v.val : ℕ) : ℝ) = L * m := by exact_mod_cast hm
  refine ⟨m, ?_⟩
  field_simp
  linear_combination (-1 : ℝ) * hm'

/-- The cosine and sine of the angle of `u` differ from those of `v` by at most `2π|k|/L`,
where `k` is any integer representative of `u − v`. -/
private lemma two_trig_le (u v : ZMod L) (k : ℤ) (hk : (k : ZMod L) = u - v) :
    |Real.cos (2 * Real.pi * ((u.val : ℕ) : ℝ) / L) -
        Real.cos (2 * Real.pi * ((v.val : ℕ) : ℝ) / L)| ≤ 2 * Real.pi / L * |(k : ℝ)| ∧
      |Real.sin (2 * Real.pi * ((u.val : ℕ) : ℝ) / L) -
        Real.sin (2 * Real.pi * ((v.val : ℕ) : ℝ) / L)| ≤ 2 * Real.pi / L * |(k : ℝ)| := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨m, hm⟩ := two_angle_shift u v k hk
  have hab : |2 * Real.pi * (k : ℝ) / L| = 2 * Real.pi / L * |(k : ℝ)| := by
    rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    ring
  rw [hm, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  constructor
  · have := Real.abs_cos_sub_cos_le
      (2 * Real.pi * ((v.val : ℕ) : ℝ) / L + 2 * Real.pi * (k : ℝ) / L)
      (2 * Real.pi * ((v.val : ℕ) : ℝ) / L)
    rw [add_sub_cancel_left, hab] at this
    exact this
  · have := Real.abs_sin_sub_sin_le
      (2 * Real.pi * ((v.val : ℕ) : ℝ) / L + 2 * Real.pi * (k : ℝ) / L)
      (2 * Real.pi * ((v.val : ℕ) : ℝ) / L)
    rw [add_sub_cancel_left, hab] at this
    exact this

/-- The cosine and sine of the angle differ by at most `2π d/L`, `d` the cyclic distance. -/
private lemma two_trig_cyc (u v : ZMod L) :
    |Real.cos (2 * Real.pi * ((u.val : ℕ) : ℝ) / L) -
        Real.cos (2 * Real.pi * ((v.val : ℕ) : ℝ) / L)| ≤
        2 * Real.pi / L * (cyclicDist u v : ℝ) ∧
      |Real.sin (2 * Real.pi * ((u.val : ℕ) : ℝ) / L) -
        Real.sin (2 * Real.pi * ((v.val : ℕ) : ℝ) / L)| ≤
        2 * Real.pi / L * (cyclicDist u v : ℝ) := by
  unfold cyclicDist
  rcases le_total (u - v).val (v - u).val with h | h
  · rw [min_eq_left h]
    have := two_trig_le u v ((u - v).val : ℤ) (by simp)
    rwa [Int.cast_natCast, Nat.abs_cast] at this
  · rw [min_eq_right h]
    have := two_trig_le u v (-((v - u).val : ℤ)) (by simp)
    rwa [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] at this

/-- Each halved chord coordinate is `1`-Lipschitz for the torus distance. -/
theorem ctChordCoord_lip (c : Fin 4) (x y : Site L) :
    |ctChordCoord L c x - ctChordCoord L c y| ≤ torusDist x y := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hpi := Real.pi_pos
  have h1 : (cyclicDist x.1 y.1 : ℝ) ≤ torusDist x y := by
    unfold torusDist
    exact_mod_cast le_max_left _ _
  have h2 : (cyclicDist x.2 y.2 : ℝ) ≤ torusDist x y := by
    unfold torusDist
    exact_mod_cast le_max_right _ _
  have key : ∀ (A B : ℝ) (d : ℝ), |A - B| ≤ 2 * Real.pi / L * d → d ≤ torusDist x y →
      |(L : ℝ) / (2 * Real.pi) * A - (L : ℝ) / (2 * Real.pi) * B| ≤ torusDist x y := by
    intro A B d hAB hd
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ) / (2 * Real.pi))]
    calc (L : ℝ) / (2 * Real.pi) * |A - B|
        ≤ (L : ℝ) / (2 * Real.pi) * (2 * Real.pi / L * d) := by gcongr
      _ = d := by field_simp
      _ ≤ _ := hd
  have t1 := two_trig_cyc x.1 y.1
  have t2 := two_trig_cyc x.2 y.2
  fin_cases c
  · exact key _ _ _ t1.1 h1
  · exact key _ _ _ t1.2 h1
  · exact key _ _ _ t2.1 h2
  · exact key _ _ _ t2.2 h2

/-- The off-diagonal entries of `S_g` are bounded by the permanent block of `𝒯`, because
`Y D ≤ B`: `|(S_g)_yx|² ≤ 4 |𝒯_{(ℬ,y)(ℬ,x)}|²` for `y ≠ x`. -/
private lemma two_scat_le (Y E δ γ s : ℝ) (v a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (ha : ∀ x, 0 ≤ a x) (x y : Site L) (hxy : y ≠ x) :
    ‖ctScat (torusHam L v) a E δ (remVar γ s / Y ^ 2) y x‖ ^ 2 ≤
      4 * ‖ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) (Sum.inr y) (Sum.inr x)‖ ^ 2 := by
  set Gp := (ctPencil (torusHam L v) a E δ (remVar γ s / Y ^ 2) (-Complex.I)
    (ctRoot (torusHam L v) a E δ (remVar γ s / Y ^ 2) (-Complex.I)))⁻¹ with hGp
  have hS : ctScat (torusHam L v) a E δ (remVar γ s / Y ^ 2) y x =
      2 * Complex.I * (((Real.sqrt (a y) : ℝ) : ℂ) * Gp y x * ((Real.sqrt (a x) : ℝ) : ℂ)) := by
    rw [hGp]
    simp only [ctScat, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.one_apply_ne hxy, smul_eq_mul, zero_add]
  have hT : ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) (Sum.inr y) (Sum.inr x) =
      ((Real.sqrt (Y * (a y + δ)) : ℝ) : ℂ) * (((Y⁻¹ : ℝ) : ℂ) * Gp y x) *
        ((Real.sqrt (Y * (a x + δ)) : ℝ) : ℂ) := rfl
  have hay := ha y
  have hax := ha x
  have hSn : ‖ctScat (torusHam L v) a E δ (remVar γ s / Y ^ 2) y x‖ ^ 2 =
      4 * (a y * a x) * ‖Gp y x‖ ^ 2 := by
    have h2 : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
    rw [hS, norm_mul, h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have e1 := Real.sq_sqrt hay
    have e2 := Real.sq_sqrt hax
    calc (2 * (√(a y) * ‖Gp y x‖ * √(a x))) ^ 2
        = 4 * (√(a y) ^ 2 * √(a x) ^ 2) * ‖Gp y x‖ ^ 2 := by ring
      _ = _ := by rw [e1, e2]
  have hTn : ‖ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) (Sum.inr y) (Sum.inr x)‖ ^ 2 =
      (a y + δ) * (a x + δ) * ‖Gp y x‖ ^ 2 := by
    rw [hT, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.2 hY.le)]
    have e1 := Real.sq_sqrt (by positivity : 0 ≤ Y * (a y + δ))
    have e2 := Real.sq_sqrt (by positivity : 0 ≤ Y * (a x + δ))
    calc (√(Y * (a y + δ)) * (Y⁻¹ * ‖Gp y x‖) * √(Y * (a x + δ))) ^ 2
        = (√(Y * (a y + δ)) ^ 2 * √(Y * (a x + δ)) ^ 2) * (Y⁻¹) ^ 2 * ‖Gp y x‖ ^ 2 := by ring
      _ = _ := by
        rw [e1, e2]
        field_simp
  rw [hSn, hTn]
  have : a y * a x ≤ (a y + δ) * (a x + δ) := by nlinarith
  nlinarith [sq_nonneg ‖Gp y x‖, mul_le_mul_of_nonneg_right this (sq_nonneg ‖Gp y x‖)]

/-- Before (40.17): `YD ≤ B` bounds the off-diagonal entries of `S_g` by the permanent block,
so `∑_{x,y} chordSq·|(S_g)_yx|² ≤ 32∑_c 𝓔_{X_c/2}`. -/
theorem ctScat_chord_le (Y E δ γ s : ℝ) (v a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) :
    ∑ x, ∑ y, chordSq L x y *
        ‖ctScat (torusHam L v) a E δ (remVar γ s / Y ^ 2) y x‖ ^ 2 ≤
      32 * ∑ c : Fin 4,
        ctEnergy (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I))) (ctChordCoord L c) := by
  set T := ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) with hT
  have hpt : ∀ x y : Site L, chordSq L x y *
      ‖ctScat (torusHam L v) a E δ (remVar γ s / Y ^ 2) y x‖ ^ 2 ≤
      16 * ∑ c : Fin 4, (ctChordCoord L c x - ctChordCoord L c y) ^ 2 *
        ‖T (Sum.inr y) (Sum.inr x)‖ ^ 2 := by
    intro x y
    by_cases hxy : y = x
    · subst hxy
      have : chordSq L y y = 0 := by simp [chordSq]
      rw [this, zero_mul]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => by positivity)
    · have hle := two_scat_le Y E δ γ s v a hY hδ ha x y hxy
      have hQ : 0 ≤ ∑ c : Fin 4, (ctChordCoord L c x - ctChordCoord L c y) ^ 2 :=
        Finset.sum_nonneg fun c _ => sq_nonneg _
      have hsm : ∑ c : Fin 4, (ctChordCoord L c x - ctChordCoord L c y) ^ 2 *
          ‖T (Sum.inr y) (Sum.inr x)‖ ^ 2 =
          (∑ c : Fin 4, (ctChordCoord L c x - ctChordCoord L c y) ^ 2) *
            ‖T (Sum.inr y) (Sum.inr x)‖ ^ 2 := by
        rw [Finset.sum_mul]
      rw [chordSq_eq_ctChord, hsm]
      have := mul_le_mul_of_nonneg_left hle hQ
      nlinarith
  have hE : ∀ c : Fin 4, ∑ x, ∑ y, (ctChordCoord L c x - ctChordCoord L c y) ^ 2 *
      ‖T (Sum.inr y) (Sum.inr x)‖ ^ 2 ≤ 2 * ctEnergy T (ctChordCoord L c) := by
    intro c
    set f := ctChordCoord L c with hf
    set F : Site L ⊕ Site L → Site L ⊕ Site L → ℝ :=
      fun i j => ‖T i j‖ ^ 2 * (f (twoSite i) - f (twoSite j)) ^ 2 with hF
    have hF0 : ∀ i j, 0 ≤ F i j := fun i j => by positivity
    have h1 : ∑ i, ∑ j, F i j =
        (∑ x, ∑ j, F (Sum.inl x) j) + ∑ y, ∑ j, F (Sum.inr y) j := Fintype.sum_sum_type _
    have h2 : ∀ y, ∑ j, F (Sum.inr y) j =
        (∑ x, F (Sum.inr y) (Sum.inl x)) + ∑ x, F (Sum.inr y) (Sum.inr x) :=
      fun y => Fintype.sum_sum_type _
    have h3 : ∑ y, ∑ x, F (Sum.inr y) (Sum.inr x) ≤ ∑ i, ∑ j, F i j := by
      rw [h1]
      have a1 : 0 ≤ ∑ x, ∑ j, F (Sum.inl x) j :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => hF0 _ _
      have a2 : ∑ y, ∑ x, F (Sum.inr y) (Sum.inr x) ≤ ∑ y, ∑ j, F (Sum.inr y) j := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [h2 y]
        have : 0 ≤ ∑ x, F (Sum.inr y) (Sum.inl x) := Finset.sum_nonneg fun x _ => hF0 _ _
        linarith
      linarith
    have h4 : ∑ x, ∑ y, (f x - f y) ^ 2 * ‖T (Sum.inr y) (Sum.inr x)‖ ^ 2 =
        ∑ y, ∑ x, F (Sum.inr y) (Sum.inr x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      simp only [hF, twoSite, Sum.elim_inr, id]
      ring
    have hEn : ctEnergy T f = 1 / 2 * ∑ i, ∑ j, F i j := rfl
    rw [h4, hEn]
    linarith
  calc ∑ x, ∑ y, chordSq L x y * ‖ctScat (torusHam L v) a E δ (remVar γ s / Y ^ 2) y x‖ ^ 2
      ≤ ∑ x, ∑ y, 16 * ∑ c : Fin 4, (ctChordCoord L c x - ctChordCoord L c y) ^ 2 *
          ‖T (Sum.inr y) (Sum.inr x)‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = 16 * ∑ c : Fin 4, ∑ x, ∑ y, (ctChordCoord L c x - ctChordCoord L c y) ^ 2 *
          ‖T (Sum.inr y) (Sum.inr x)‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]
        congr 1
        calc ∑ x, ∑ y, ∑ c : Fin 4, (ctChordCoord L c x - ctChordCoord L c y) ^ 2 *
              ‖T (Sum.inr y) (Sum.inr x)‖ ^ 2
            = ∑ x, ∑ c : Fin 4, ∑ y, (ctChordCoord L c x - ctChordCoord L c y) ^ 2 *
              ‖T (Sum.inr y) (Sum.inr x)‖ ^ 2 := Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ ≤ 16 * ∑ c : Fin 4, 2 * ctEnergy T (ctChordCoord L c) := by
        gcongr with c _
        exact hE c
    _ = 32 * ∑ c : Fin 4, ctEnergy T (ctChordCoord L c) := by
        rw [← Finset.mul_sum]
        ring

end Anderson2D.Native
