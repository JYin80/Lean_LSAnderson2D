module

public import Anderson2D.Flow.BaseRoot
public import AndersonEdge.Lift.Map

/-!
# The residuals on the two grids

§23.1 [sub:warm-lift-1]: the matrices `P` and `U = P[N_a⁻¹]`, the local bound (23.1) [eq:localdiag]
of a real diagonal, signed blocks assembled on the cells of a partition in each layer, and the lift
(23.3) [eq:G42] of both.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

/-- The matrix `P_{xa} = 1_{a(x) = a}` of §23.1 [sub:warm-lift-1]. -/
def liftP {l l' : ℕ} (a₀ : ZMod l → ZMod l') : Matrix (Site l) (Site l') ℂ :=
  Matrix.of fun x b => if fibreSite a₀ x = b then 1 else 0

/-- The matrix `U = P[N_a⁻¹]` of §23.1 [sub:warm-lift-1]. -/
def liftU {l l' : ℕ} [NeZero l] (a₀ : ZMod l → ZMod l') : Matrix (Site l) (Site l') ℂ :=
  Matrix.of fun x b => if fibreSite a₀ x = b then ((fibreCard a₀ b : ℂ))⁻¹ else 0

/-- The lifted block `T_I = UT'_IUᵗ` of (23.3) [eq:G42]. -/
def liftMat {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    (T : Matrix (Site l') (Site l') ℂ) : Matrix (Site l) (Site l) ℂ :=
  liftU a₀ * T * (liftU a₀)ᵀ

/-- The lifted diagonal `q_x = q'_{a(x)}/N_{a(x)}` of (23.3) [eq:G42]. -/
def liftDiag {l l' : ℕ} [NeZero l] (a₀ : ZMod l → ZMod l') (q : Site l' → ℝ) (x : Site l) : ℝ :=
  q (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)

variable {l l' : ℕ} [NeZero l] [NeZero l']

/-- (23.1) [eq:localdiag]: `∑_{a ∈ K}|q_a|² ≤ C_*h²` on every square `K` of scaled side at most
one. -/
def LocalDiag (h Cq : ℝ) (q : Site l → ℝ) : Prop :=
  ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 → ∑ y ∈ latBox x m m, q y ^ 2 ≤ Cq * h ^ 2

/-- The signed blocks of §23.1 [sub:warm-lift-1]: in each layer `j` a real symmetric matrix that is
block diagonal for the cells of a partition; number of layers, rank of a block, scaled norm, scaled
diameter of a cell, and number of cells meeting a unit square are all at most `K`. -/
structure SignedLayers (h K : ℝ) {nl : ℕ} (cg : Fin nl → CellGrid l)
    (D : Fin nl → Matrix (Site l) (Site l) ℂ) : Prop where
  /-- `K ≥ 1`. -/
  one_le : 1 ≤ K
  /-- The number of layers. -/
  layers : (nl : ℝ) ≤ K
  /-- Each layer is real symmetric. -/
  real : ∀ j, RealSym (D j)
  /-- Each layer is block diagonal. -/
  block : ∀ j x y, (cg j).cell x ≠ (cg j).cell y → D j x y = 0
  /-- The scaled operator norm. -/
  norm : ∀ j, OpNormLe (D j) (K * h ^ 2)
  /-- The rank of each block. -/
  rank : ∀ j I, ((Matrix.of fun x y => if (cg j).cell x = I then D j x y else 0).rank : ℝ) ≤ K
  /-- The scaled diameter of each cell. -/
  range : ∀ j x y, (cg j).cell x = (cg j).cell y → h * torusDist x y ≤ K
  /-- The number of cells that meet a unit square. -/
  meet : ∀ (j : Fin nl) (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
    (((latBox x m m).image (cg j).cell).card : ℝ) ≤ K

/-- The residual `T_* = ∑_IT_I + diag(q)` of §23.1 [sub:warm-lift-1]. -/
def residSum {nl : ℕ} (D : Fin nl → Matrix (Site l) (Site l) ℂ) (q : Site l → ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  (∑ j, D j) + diagonal fun x => ((q x : ℝ) : ℂ)

/-- Every fiber of a surjective map is nonempty. -/
private lemma residual_card_pos {l l' : ℕ} [NeZero l] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) (b : Site l') : 0 < fibreCard a₀ b := by
  refine Finset.card_pos.2 ?_
  obtain ⟨s, hs⟩ := ha b.1
  obtain ⟨t, ht⟩ := ha b.2
  exact ⟨(s, t), Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext hs ht⟩⟩

/-- A sum of a function of `a(x)` counts each primed site `N_a` times. -/
private lemma residual_sum_comp {l l' : ℕ} [NeZero l] [NeZero l'] {R : Type*} [Semiring R]
    (a₀ : ZMod l → ZMod l') (g : Site l' → R) :
    ∑ x : Site l, g (fibreSite a₀ x) = ∑ b, (fibreCard a₀ b : R) * g b := by
  rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ x ∈ Finset.univ.filter (fun x => fibreSite a₀ x = b), g (fibreSite a₀ x) = g b :=
    fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
  unfold fibreCard
  rfl

/-- The entries of the lifted block. -/
private lemma residual_entry {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    (T : Matrix (Site l') (Site l') ℂ) (x y : Site l) :
    liftMat a₀ T x y = ((fibreCard a₀ (fibreSite a₀ x) : ℂ))⁻¹ *
      T (fibreSite a₀ x) (fibreSite a₀ y) * ((fibreCard a₀ (fibreSite a₀ y) : ℂ))⁻¹ := by
  simp only [liftMat, liftU, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp [ite_mul, mul_ite]

/-- `PᵗU = 1`. -/
private lemma residual_PtU {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) : (liftP a₀)ᵀ * liftU a₀ = 1 := by
  ext b c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, liftP, liftU, Matrix.of_apply]
  rw [residual_sum_comp a₀ fun d => (if d = b then (1 : ℂ) else 0) *
    if d = c then ((fibreCard a₀ c : ℂ))⁻¹ else 0]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.one_apply]
  by_cases h : b = c
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (residual_card_pos ha b).ne')
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- The algebra of (23.3) [eq:G42]: `PᵗU = 1`, `PᵗP = diag(N_a)`, `PᵗT_IP = T'_I`, `Pᵗdiag(q)P =
diag(q')`, and the rank of a block is unchanged. -/
theorem lift_algebra {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) :
    (liftP a₀)ᵀ * liftU a₀ = 1 ∧
    (liftP a₀)ᵀ * liftP a₀ = diagonal (fun b => (fibreCard a₀ b : ℂ)) ∧
    (∀ T : Matrix (Site l') (Site l') ℂ, (liftP a₀)ᵀ * liftMat a₀ T * liftP a₀ = T) ∧
    (∀ q : Site l' → ℝ, (liftP a₀)ᵀ * diagonal (fun x => ((liftDiag a₀ q x : ℝ) : ℂ)) * liftP a₀ =
      diagonal fun b => ((q b : ℝ) : ℂ)) ∧
    ∀ T : Matrix (Site l') (Site l') ℂ, (liftMat a₀ T).rank = T.rank := by
  have h1 := residual_PtU ha
  have h2 : (liftU a₀)ᵀ * liftP a₀ = 1 := by
    have := congrArg Matrix.transpose h1
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  have h3 : ∀ T : Matrix (Site l') (Site l') ℂ, (liftP a₀)ᵀ * liftMat a₀ T * liftP a₀ = T := by
    intro T
    have e : (liftP a₀)ᵀ * liftMat a₀ T * liftP a₀ =
        ((liftP a₀)ᵀ * liftU a₀) * T * ((liftU a₀)ᵀ * liftP a₀) := by
      simp only [liftMat, Matrix.mul_assoc]
    rw [e, h1, h2, Matrix.one_mul, Matrix.mul_one]
  refine ⟨h1, ?_, h3, fun q => ?_, fun T => le_antisymm ?_ ?_⟩
  · ext b c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, liftP, Matrix.of_apply]
    rw [residual_sum_comp a₀ fun d => (if d = b then (1 : ℂ) else 0) * if d = c then 1 else 0]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.diagonal_apply]
    by_cases h : b = c
    · subst h; rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  · ext b c
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, liftP, liftDiag, Matrix.of_apply]
    rw [residual_sum_comp a₀ fun d => (if d = b then (1 : ℂ) else 0) *
      ((q d / fibreCard a₀ d : ℝ) : ℂ) * if d = c then 1 else 0]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.diagonal_apply]
    by_cases h : b = c
    · subst h
      have : (fibreCard a₀ b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (residual_card_pos ha b).ne'
      rw [ite_eq_left rfl, ite_eq_left rfl]
      push_cast
      field_simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [← h3 T]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The tolerance of a map between two grids is nonnegative. -/
private lemma residual_eta_nonneg {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η : ℝ}
    {a₀ : ZMod l → ZMod l'} (ha : LiftMap h h' η a₀) : 0 ≤ η := by
  have h0 : 0 < h' := ha.mesh.1.trans_le ha.mesh.2.1
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (ha.count 0)) (pow_pos h0 2)

/-- The inverse fiber count is at most `h²/((1 − η)h'²)`. -/
private lemma residual_inv_card {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η : ℝ}
    {a₀ : ZMod l → ZMod l'} (ha : LiftMap h h' η a₀) (hη : η ≤ 1 / 2) (b : Site l') :
    (fibreCard a₀ b : ℝ)⁻¹ ≤ h ^ 2 / ((1 - η) * h' ^ 2) := by
  have h0 : 0 < h' := ha.mesh.1.trans_le ha.mesh.2.1
  have hN : (0 : ℝ) < fibreCard a₀ b := by exact_mod_cast residual_card_pos ha.onto b
  have h1 : 0 < (1 - η) * h' ^ 2 := mul_pos (by linarith) (pow_pos h0 2)
  rw [inv_eq_one_div, div_le_div_iff₀ hN h1]
  have := (abs_le.1 (ha.count b)).1
  nlinarith

/-- The norms after (23.3) [eq:G42]: a real symmetric block stays real symmetric, its scaled
operator norm costs `1 + 2η`, and its absolute sum does not change. -/
theorem lift_norm {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η t : ℝ} {a₀ : ZMod l → ZMod l'}
    (ha : LiftMap h h' η a₀) (hη : η ≤ 1 / 2) (ht : 0 ≤ t) {T : Matrix (Site l') (Site l') ℂ}
    (hT : RealSym T) (hn : OpNormLe T (t * h' ^ 2)) :
    RealSym (liftMat a₀ T) ∧ OpNormLe (liftMat a₀ T) ((1 + 2 * η) * t * h ^ 2) ∧
      (∑ x, ∑ y, ‖liftMat a₀ T x y‖) = ∑ a, ∑ b, ‖T a b‖ := by
  have hN : ∀ b, (fibreCard a₀ b : ℝ) ≠ 0 := fun b =>
    Nat.cast_ne_zero.2 (residual_card_pos ha.onto b).ne'
  refine ⟨⟨Matrix.IsHermitian.ext fun x y => ?_, fun x y => ?_⟩, fun v => ?_, ?_⟩
  · rw [residual_entry, residual_entry]
    simp only [star_mul', star_inv₀, star_natCast, hT.1.apply]
    ring
  · have e : liftMat a₀ T x y = (((fibreCard a₀ (fibreSite a₀ x) : ℝ)⁻¹ *
        (fibreCard a₀ (fibreSite a₀ y) : ℝ)⁻¹ : ℝ) : ℂ) * T (fibreSite a₀ x) (fibreSite a₀ y) := by
      rw [residual_entry]; push_cast; ring
    rw [e, Complex.im_ofReal_mul, hT.2, mul_zero]
  · have h0 : 0 < h' := ha.mesh.1.trans_le ha.mesh.2.1
    have hη0 := residual_eta_nonneg ha
    have h1η : 0 < 1 - η := by linarith
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = h ^ 2 / ((1 - η) * h' ^ 2) := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := hw ▸ div_nonneg (sq_nonneg _) (mul_nonneg h1η.le (sq_nonneg _))
    have hinv : ∀ b, (fibreCard a₀ b : ℝ)⁻¹ ≤ w := fun b => hw ▸ residual_inv_card ha hη b
    obtain ⟨g, hg⟩ : ∃ g : Site l' → ℂ, g = fun c => ((fibreCard a₀ c : ℂ))⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun j => fibreSite a₀ j = c), v j := ⟨_, rfl⟩
    have hM : ∀ i, (liftMat a₀ T *ᵥ v) i =
        ((fibreCard a₀ (fibreSite a₀ i) : ℂ))⁻¹ * (T *ᵥ g) (fibreSite a₀ i) := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hg]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [residual_entry, (Finset.mem_filter.1 hj).2]
      ring
    have hgn : ∀ c, ‖g c‖ ^ 2 ≤
        w * ∑ j ∈ Finset.univ.filter (fun j => fibreSite a₀ j = c), ‖v j‖ ^ 2 := by
      intro c
      have h2 : ‖∑ j ∈ Finset.univ.filter (fun j => fibreSite a₀ j = c), v j‖ ^ 2 ≤
          (fibreCard a₀ c : ℝ) *
            ∑ j ∈ Finset.univ.filter (fun j => fibreSite a₀ j = c), ‖v j‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
          sq_sum_le_card_mul_sum_sq
      have h3 : ‖g c‖ ^ 2 = ((fibreCard a₀ c : ℝ)⁻¹) ^ 2 *
          ‖∑ j ∈ Finset.univ.filter (fun j => fibreSite a₀ j = c), v j‖ ^ 2 := by
        rw [hg]; simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
      rw [h3]
      refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans ?_
      rw [← mul_assoc, show ((fibreCard a₀ c : ℝ)⁻¹) ^ 2 * (fibreCard a₀ c : ℝ) =
        (fibreCard a₀ c : ℝ)⁻¹ by have := hN c; field_simp]
      exact mul_le_mul_of_nonneg_right (hinv c) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hgs : ∑ c, ‖g c‖ ^ 2 ≤ w * ∑ j, ‖v j‖ ^ 2 := by
      refine (Finset.sum_le_sum fun c _ => hgn c).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_fiberwise]
    have hL : ∑ i, ‖(liftMat a₀ T *ᵥ v) i‖ ^ 2 ≤ w * ∑ b, ‖(T *ᵥ g) b‖ ^ 2 := by
      have e : ∀ i, ‖(liftMat a₀ T *ᵥ v) i‖ ^ 2 =
          ((fibreCard a₀ (fibreSite a₀ i) : ℝ)⁻¹) ^ 2 * ‖(T *ᵥ g) (fibreSite a₀ i)‖ ^ 2 := by
        intro i
        rw [hM, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
      rw [Finset.sum_congr rfl fun i _ => e i, residual_sum_comp a₀ fun b =>
        ((fibreCard a₀ b : ℝ)⁻¹) ^ 2 * ‖(T *ᵥ g) b‖ ^ 2, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_assoc, show (fibreCard a₀ b : ℝ) * ((fibreCard a₀ b : ℝ)⁻¹) ^ 2 =
        (fibreCard a₀ b : ℝ)⁻¹ by have := hN b; field_simp]
      exact mul_le_mul_of_nonneg_right (hinv b) (sq_nonneg _)
    have hwt : w * (t * h' ^ 2) ≤ (1 + 2 * η) * t * h ^ 2 := by
      have e : w * (t * h' ^ 2) = t * h ^ 2 / (1 - η) := by
        rw [hw]; field_simp
      rw [e, div_le_iff₀ h1η]
      have h4 : 1 ≤ (1 + 2 * η) * (1 - η) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg ht (sq_nonneg h))]
    calc ∑ i, ‖(liftMat a₀ T *ᵥ v) i‖ ^ 2 ≤ w * ∑ b, ‖(T *ᵥ g) b‖ ^ 2 := hL
      _ ≤ w * ((t * h' ^ 2) ^ 2 * (w * ∑ j, ‖v j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          ((hn g).trans (mul_le_mul_of_nonneg_left hgs (sq_nonneg _))) hw0
      _ = (w * (t * h' ^ 2)) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by ring
      _ ≤ ((1 + 2 * η) * t * h ^ 2) ^ 2 * ∑ j, ‖v j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (mul_nonneg hw0 (mul_nonneg ht (sq_nonneg _))) hwt 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have e : ∀ x y, ‖liftMat a₀ T x y‖ = (fibreCard a₀ (fibreSite a₀ x) : ℝ)⁻¹ *
        ‖T (fibreSite a₀ x) (fibreSite a₀ y)‖ * (fibreCard a₀ (fibreSite a₀ y) : ℝ)⁻¹ := by
      intro x y
      rw [residual_entry, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast,
        Complex.norm_natCast]
    have inner : ∀ x, ∑ y, ‖liftMat a₀ T x y‖ =
        (fibreCard a₀ (fibreSite a₀ x) : ℝ)⁻¹ * ∑ b, ‖T (fibreSite a₀ x) b‖ := by
      intro x
      rw [Finset.sum_congr rfl fun y _ => e x y, residual_sum_comp a₀ fun b =>
        (fibreCard a₀ (fibreSite a₀ x) : ℝ)⁻¹ * ‖T (fibreSite a₀ x) b‖ *
          (fibreCard a₀ b : ℝ)⁻¹, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := hN b
      field_simp
    rw [Finset.sum_congr rfl fun x _ => inner x, residual_sum_comp a₀ fun a =>
      (fibreCard a₀ a : ℝ)⁻¹ * ∑ b, ‖T a b‖]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, mul_inv_cancel₀ (hN a), one_mul]

/-- An arc of at most `1/h` fine sites has an image of at most `⌊1/h'⌋ + 2` primed sites. -/
private lemma residual_arc {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η : ℝ}
    {a₀ : ZMod l → ZMod l'} (ha : LiftMap h h' η a₀) {m : ℕ} (hm : m ≤ l) (hhm : h * m ≤ 1)
    (x : ZMod l) {i : ℕ} (hi : i < m) : (a₀ (x + (i : ZMod l)) - a₀ x).val < ⌊1 / h'⌋₊ + 2 := by
  have h0 : 0 < h' := ha.mesh.1.trans_le ha.mesh.2.1
  have hM : 1 ≤ ⌊1 / h'⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ h0, one_mul]
    exact ha.mesh.2.2
  by_contra hv
  rw [not_lt] at hv
  obtain ⟨v, hvd⟩ : ∃ v, v = (a₀ (x + (i : ZMod l)) - a₀ x).val := ⟨_, rfl⟩
  rw [← hvd] at hv
  have hvl : v < l' := hvd ▸ ZMod.val_lt _
  have : Fact (1 < l') := ⟨by omega⟩
  have h10 : (1 : ZMod l') ≠ 0 := one_ne_zero
  have : NeZero (1 : ZMod l') := ⟨h10⟩
  have hex : ∃ j ≤ i, a₀ (x + (j : ZMod l)) = a₀ x + 1 := by
    by_contra hc
    have key : ∀ t ≤ i, a₀ (x + (t : ZMod l)) = a₀ x := by
      intro t
      induction t with
      | zero => intro _; rw [Nat.cast_zero, add_zero]
      | succ t ih =>
        intro ht
        have e : x + ((t + 1 : ℕ) : ZMod l) = x + (t : ZMod l) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, add_assoc]
        rcases ha.step (x + (t : ZMod l)) with h1 | h1
        · rw [e, h1, ih (by omega)]
        · exact absurd ⟨t + 1, ht, by rw [e, h1, ih (by omega)]⟩ hc
    rw [key i le_rfl, sub_self, ZMod.val_zero] at hvd
    omega
  obtain ⟨j, hji, hj⟩ := hex
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, add_zero] at hj
    exact h10 (left_eq_add.1 hj)
  have hjlt : j < i := by
    refine lt_of_le_of_ne hji fun e => ?_
    rw [← e, hj, add_sub_cancel_left, ZMod.val_one] at hvd
    omega
  have hpl : v - 1 ≤ l' := by omega
  obtain ⟨a, hA⟩ := ha.preimage (a₀ x + 1) (v - 1) hpl
  have harc := (abs_le.1 (ha.arc (a₀ x + 1) (v - 1) hpl)).1
  obtain ⟨N, hN⟩ : ∃ N, N = (Finset.univ.filter fun s => (a₀ s - (a₀ x + 1)).val < v - 1).card :=
    ⟨_, rfl⟩
  rw [← hN] at harc
  simp only [← hN] at hA
  have hx : ¬ (x - a).val < N := by
    rw [← hA, show a₀ x - (a₀ x + 1) = -1 by ring, ZMod.val_neg_of_ne_zero, ZMod.val_one]
    omega
  have hxi : ¬ (x + (i : ZMod l) - a).val < N := by
    have h1 : (1 : ZMod l').val ≤ (a₀ (x + (i : ZMod l)) - a₀ x).val := by
      rw [ZMod.val_one, ← hvd]; omega
    rw [← hA, show a₀ (x + (i : ZMod l)) - (a₀ x + 1) = a₀ (x + (i : ZMod l)) - a₀ x - 1 by ring,
      ZMod.val_sub h1, ZMod.val_one, ← hvd]
    omega
  have hxj : (x + (j : ZMod l) - a).val < N := by
    rw [← hA, hj, sub_self, ZMod.val_zero]
    omega
  obtain ⟨α, hα⟩ : ∃ α, α = (x - a).val := ⟨_, rfl⟩
  have hαl : α < l := hα ▸ ZMod.val_lt _
  rw [← hα, not_lt] at hx
  have shift : ∀ s : ZMod l, (s - a).val = (α + (s - x).val) % l := fun s => by
    rw [hα, ← ZMod.val_add]; congr 1; ring
  have nat : ∀ t : ℕ, t < l → (x + (t : ZMod l) - a).val = (α + t) % l := fun t ht => by
    rw [shift, add_sub_cancel_left, ZMod.val_natCast_of_lt ht]
  have wrap : ∀ t : ℕ, t < l → (α + t) % l < N → l ≤ α + t ∧ α + t - l < N := by
    intro t ht h1
    rcases lt_or_ge (α + t) l with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1; omega
    · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h1; exact ⟨h2, h1⟩
  rw [nat j (by omega)] at hxj
  rw [nat i (by omega), not_lt] at hxi
  have wj := wrap j (by omega) hxj
  have hil : l ≤ α + i := by omega
  rw [Nat.mod_eq_sub_mod hil, Nat.mod_eq_of_lt (by omega)] at hxi
  have hsub : (Finset.univ.filter fun s => (a₀ s - (a₀ x + 1)).val < v - 1) ⊆
      (Finset.Ico 1 i).image fun r : ℕ => x + (r : ZMod l) := by
    intro s hs
    have h1 := (hA s).1 (Finset.mem_filter.1 hs).2
    rw [shift] at h1
    have w := wrap _ (ZMod.val_lt (s - x)) h1
    refine Finset.mem_image.2 ⟨(s - x).val, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have hNi : N + 1 ≤ i := by
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [← hN, Nat.card_Ico] at this
    omega
  have hreal : h' * ((v - 1 : ℕ) : ℝ) ≤ 1 := by
    have h1 : (N : ℝ) + 1 ≤ m := by exact_mod_cast hNi.trans hi.le
    have h2 := mul_le_mul_of_nonneg_left h1 ha.mesh.1.le
    nlinarith
  have hfl : v - 1 ≤ ⌊1 / h'⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ h0, mul_comm]
    exact hreal
  omega

/-- A square of scaled side at most one lies above at most nine primed squares of scaled side at
most one. -/
private lemma residual_cover {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η : ℝ}
    {a₀ : ZMod l → ZMod l'} (ha : LiftMap h h' η a₀) {m : ℕ} (hm : m ≤ l) (hhm : h * m ≤ 1)
    (x : Site l) : ∃ (M : ℕ) (S : Finset (Site l')), 1 ≤ M ∧ M ≤ l' ∧ h' * M ≤ 1 ∧ S.card ≤ 9 ∧
      (latBox x m m).image (fibreSite a₀) ⊆ S.biUnion fun c => latBox c M M := by
  have h0 : 0 < h' := ha.mesh.1.trans_le ha.mesh.2.1
  have hM : 1 ≤ ⌊1 / h'⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ h0, one_mul]
    exact ha.mesh.2.2
  have hl' : 0 < l' := NeZero.pos l'
  obtain ⟨M, hMd⟩ : ∃ M, M = min ⌊1 / h'⌋₊ l' := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by omega
  have hMh : h' * M ≤ 1 := by
    have h1 : (M : ℝ) ≤ 1 / h' :=
      (Nat.cast_le.2 (hMd ▸ min_le_left _ _)).trans (Nat.floor_le (by positivity))
    rwa [le_div_iff₀ h0, mul_comm] at h1
  obtain ⟨T, hT⟩ : ∃ T : ZMod l' → Finset (ZMod l'),
      T = fun c => (Finset.range 3).image fun q => c + ((q * M : ℕ) : ZMod l') := ⟨_, rfl⟩
  have hTc : ∀ c, (T c).card ≤ 3 := fun c => by
    rw [hT]; exact Finset.card_image_le.trans_eq (Finset.card_range 3)
  have one : ∀ (z : ZMod l) (i : ℕ), i < m →
      ∃ d ∈ T (a₀ z), ∃ k < M, a₀ (z + (i : ZMod l)) = d + (k : ZMod l') := by
    intro z i hi
    have h1 := residual_arc ha hm hhm z hi
    obtain ⟨v, hv⟩ : ∃ v, v = (a₀ (z + (i : ZMod l)) - a₀ z).val := ⟨_, rfl⟩
    have h2 : v < l' := hv ▸ ZMod.val_lt _
    rw [← hv] at h1
    have h3 : v < 3 * M := by omega
    refine ⟨a₀ z + ((v / M * M : ℕ) : ZMod l'), ?_, v % M, Nat.mod_lt _ (by omega), ?_⟩
    · rw [hT]
      exact Finset.mem_image.2
        ⟨v / M, Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul (by omega)).2 h3), rfl⟩
    · rw [add_assoc, ← Nat.cast_add, Nat.div_add_mod', hv, ZMod.natCast_zmod_val,
        add_sub_cancel]
  refine ⟨M, T (a₀ x.1) ×ˢ T (a₀ x.2), hM1, hMd ▸ min_le_right _ _, hMh, ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul (hTc _) (hTc _)
  · intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    unfold latBox at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    obtain ⟨d, hd, k, hk, e1⟩ := one x.1 i hij.1
    obtain ⟨d', hd', k', hk', e2⟩ := one x.2 j hij.2
    refine Finset.mem_biUnion.2 ⟨(d, d'), Finset.mem_product.2 ⟨hd, hd'⟩, ?_⟩
    unfold latBox
    refine Finset.mem_image.2 ⟨(k, k'), Finset.mem_product.2
      ⟨Finset.mem_range.2 hk, Finset.mem_range.2 hk'⟩, ?_⟩
    exact Prod.ext e1.symm e2.symm

/-- A sum of nonnegative terms over a union is at most the sum over the parts. -/
private lemma residual_sum_biUnion {ι κ : Type*} [DecidableEq κ] (S : Finset ι)
    (t : ι → Finset κ) (f : κ → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ S.biUnion t, f b ≤ ∑ c ∈ S, ∑ b ∈ t c, f b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

/-- (23.1) [eq:localdiag] on the fine grid, after (23.3) [eq:G42]. -/
theorem lift_localDiag {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η Cq : ℝ} {a₀ : ZMod l → ZMod l'}
    (ha : LiftMap h h' η a₀) (hη : η ≤ 1 / 2) (hC : 0 ≤ Cq) {q : Site l' → ℝ}
    (hq : LocalDiag h' Cq q) : LocalDiag h (32 * Cq) (liftDiag a₀ q) := by
  intro x m _ hml hhm
  have h0 : 0 < h' := ha.mesh.1.trans_le ha.mesh.2.1
  obtain ⟨M, S, hM1, hMl, hMh, hS, hcov⟩ := residual_cover ha hml hhm x
  have hinv : ∀ b, (fibreCard a₀ b : ℝ)⁻¹ ≤ 2 * h ^ 2 / h' ^ 2 := fun b => by
    refine (residual_inv_card ha hη b).trans ?_
    rw [div_le_div_iff₀ (mul_pos (by linarith) (pow_pos h0 2)) (pow_pos h0 2)]
    have : 0 ≤ h ^ 2 * h' ^ 2 := by positivity
    nlinarith
  have step : ∑ y ∈ latBox x m m, liftDiag a₀ q y ^ 2 ≤
      2 * h ^ 2 / h' ^ 2 * ∑ b ∈ (latBox x m m).image (fibreSite a₀), q b ^ 2 := by
    unfold liftDiag
    rw [Finset.sum_comp (s := latBox x m m) (fun b => (q b / (fibreCard a₀ b : ℝ)) ^ 2)
      (fibreSite a₀), Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hN : (0 : ℝ) < fibreCard a₀ b := by exact_mod_cast residual_card_pos ha.onto b
    have hc : ((latBox x m m).filter fun y => fibreSite a₀ y = b).card ≤ fibreCard a₀ b :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) (sq_nonneg _)).trans ?_
    rw [show (fibreCard a₀ b : ℝ) * (q b / (fibreCard a₀ b : ℝ)) ^ 2 =
      (fibreCard a₀ b : ℝ)⁻¹ * q b ^ 2 by field_simp]
    exact mul_le_mul_of_nonneg_right (hinv b) (sq_nonneg _)
  have sum : ∑ b ∈ (latBox x m m).image (fibreSite a₀), q b ^ 2 ≤ 9 * (Cq * h' ^ 2) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => sq_nonneg _).trans ?_
    refine (residual_sum_biUnion _ _ _ fun _ => sq_nonneg _).trans ?_
    refine (Finset.sum_le_sum fun c _ => hq c M hM1 hMl hMh).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (mul_nonneg hC (sq_nonneg _))
  refine step.trans ((mul_le_mul_of_nonneg_left sum (by positivity)).trans ?_)
  have e : 2 * h ^ 2 / h' ^ 2 * (9 * (Cq * h' ^ 2)) = 18 * (Cq * h ^ 2) := by
    field_simp
    ring
  rw [e]
  nlinarith [mul_nonneg hC (sq_nonneg h)]

/-- The cell of a site in the lifted partition is the primed cell of `a(x)`. -/
private lemma residual_cell {l l' : ℕ} (a₀ : ZMod l → ZMod l') (cg' : CellGrid l') (x : Site l) :
    (liftCells a₀ cg').cell x = cg'.cell (fibreSite a₀ x) := by
  simp only [CellGrid.cell, liftCells, fibreSite]

/-- The lifted blocks after (23.3) [eq:G42] have the same structure on the union lifts of the
cells; disjointness is exact. -/
theorem lift_layers {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η K : ℝ} {a₀ : ZMod l → ZMod l'}
    (ha : LiftMap h h' η a₀) (hη : η ≤ 1 / 2) {nl : ℕ} {cg : Fin nl → CellGrid l'}
    {D : Fin nl → Matrix (Site l') (Site l') ℂ} (hD : SignedLayers h' K cg D) :
    SignedLayers h (32 * K) (fun j => liftCells a₀ (cg j)) (fun j => liftMat a₀ (D j)) := by
  have hK : 1 ≤ K := hD.one_le
  have hK0 : 0 ≤ K := by linarith
  have hη0 := residual_eta_nonneg ha
  have hN := fun j => lift_norm ha hη hK0 (hD.real j) (hD.norm j)
  refine ⟨by linarith, hD.layers.trans (by linarith), fun j => (hN j).1, fun j x y hxy => ?_,
    fun j v => ?_, fun j I => ?_, fun j x y hxy => ?_, fun j x m _ hml hhm => ?_⟩
  · rw [residual_cell, residual_cell] at hxy
    rw [residual_entry, hD.block j _ _ hxy, mul_zero, zero_mul]
  · refine ((hN j).2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (by linarith) hK0) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (by linarith) hK0
  · have e : ∀ J : Fin (cg j).k₁ × Fin (cg j).k₂,
        (Matrix.of fun x y => if (cg j).cell (fibreSite a₀ x) = J then
          liftMat a₀ (D j) x y else 0) =
        liftMat a₀ (Matrix.of fun a b => if (cg j).cell a = J then D j a b else 0) := by
      intro J
      ext x y
      rw [Matrix.of_apply, residual_entry, residual_entry, Matrix.of_apply]
      split_ifs
      · rfl
      · rw [mul_zero, zero_mul]
    refine (le_of_eq (congrArg
      (fun A : Matrix (Site l) (Site l) ℂ => (A.rank : ℝ)) (e I))).trans ?_
    rw [(lift_algebra ha.onto).2.2.2.2]
    exact (hD.rank j I).trans (by linarith)
  · rw [residual_cell, residual_cell] at hxy
    have h1 := hD.range j _ _ hxy
    have h2 := (abs_le.1 (ha.dist x y)).1
    linarith
  · obtain ⟨M, S, hM1, hMl, hMh, hS, hcov⟩ := residual_cover ha hml hhm x
    have hsub : (latBox x m m).image (liftCells a₀ (cg j)).cell ⊆
        S.biUnion fun c => (latBox c M M).image (cg j).cell := by
      intro I hI
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨c, hc, hmem⟩ := Finset.mem_biUnion.1 (hcov (Finset.mem_image_of_mem _ hy))
      exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image.2 ⟨_, hmem, (residual_cell _ _ _).symm⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : (((latBox x m m).image (liftCells a₀ (cg j)).cell).card : ℝ) ≤
        ∑ c ∈ S, (((latBox c M M).image (cg j).cell).card : ℝ) := by exact_mod_cast h1
    refine h2.trans ((Finset.sum_le_sum fun c _ => hD.meet j c M hM1 hMl hMh).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast hS.trans (by norm_num : 9 ≤ 32)) hK0

/-- Every subfamily of the blocks has the same structure, as used for every subsum after (24.1)
[eq:G59]. -/
theorem layers_sub {l : ℕ} [NeZero l] {h K : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hD : SignedLayers h K cg D)
    (S : ∀ j, Finset (Fin (cg j).k₁ × Fin (cg j).k₂)) :
    SignedLayers h K cg
      (fun j => Matrix.of fun x y => if (cg j).cell x ∈ S j then D j x y else 0) := by
  refine ⟨hD.one_le, hD.layers, fun j => ⟨Matrix.IsHermitian.ext fun x y => ?_, fun x y => ?_⟩,
    fun j x y hxy => ?_, fun j v => ?_, fun j I => ?_, hD.range, hD.meet⟩
  · rw [Matrix.of_apply, Matrix.of_apply]
    by_cases hc : (cg j).cell x = (cg j).cell y
    · rw [← hc]
      split_ifs
      · exact (hD.real j).1.apply x y
      · exact star_zero _
    · rw [hD.block j x y hc, hD.block j y x (Ne.symm hc), ite_self, ite_self, star_zero]
  · rw [Matrix.of_apply]
    split_ifs
    · exact (hD.real j).2 x y
    · exact Complex.zero_im
  · rw [Matrix.of_apply, hD.block j x y hxy, ite_self]
  · refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hD.norm j v)
    have e : ((Matrix.of fun x y => if (cg j).cell x ∈ S j then D j x y else 0) *ᵥ v) a =
        if (cg j).cell a ∈ S j then (D j *ᵥ v) a else 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      split_ifs
      · rfl
      · simp
    rw [e]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  · by_cases hI : I ∈ S j
    · have e : (Matrix.of fun x y => if (cg j).cell x = I then
            (Matrix.of fun x y => if (cg j).cell x ∈ S j then D j x y else 0) x y else 0) =
          Matrix.of fun x y => if (cg j).cell x = I then D j x y else 0 := by
        ext x y
        simp only [Matrix.of_apply]
        by_cases h1 : (cg j).cell x = I
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (h1 ▸ hI)]
        · rw [ite_eq_right h1, ite_eq_right h1]
      rw [e]
      exact hD.rank j I
    · have e : (Matrix.of fun x y => if (cg j).cell x = I then
            (Matrix.of fun x y => if (cg j).cell x ∈ S j then D j x y else 0) x y else 0) =
          0 := by
        ext x y
        simp only [Matrix.of_apply, Matrix.zero_apply]
        by_cases h1 : (cg j).cell x = I
        · rw [ite_eq_left h1, ite_eq_right (h1 ▸ hI)]
        · rw [ite_eq_right h1]
      rw [e, Matrix.rank_zero, Nat.cast_zero]
      exact zero_le_one.trans hD.one_le

end AndersonEdge
