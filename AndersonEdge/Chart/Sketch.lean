module

public import AndersonEdge.Chart.Form

/-!
# The boundary columns on the central square and their sketch, §29.1

The decay (29.2) [eq:P27], the small-ball bound of a Gaussian matrix, the sketch test
(29.3) [eq:P28] with its probability, and its transport along a change of the field.
-/

@[expose] public section

open Matrix MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

open Classical in
/-- `F = G B_∂` restricted to the central square, §29.1 [sub:map-1]. -/
def centerCols {n : ℕ} (o : Sq n) (G : Matrix (Sq n) (Sq n) ℝ) : Matrix (Sq n) (Bd n) ℝ :=
  Matrix.of fun x e => if InCenter o x then (G * bdry ℝ n) x e else 0

/-- The sketch matrix of a Gaussian vector. -/
def sketchMat {n r : ℕ} (Y : Bd n × Fin r → ℝ) : Matrix (Bd n) (Fin r) ℝ :=
  Matrix.of fun e j => Y (e, j)

/-- The test (29.3) [eq:P28]: a right inverse `T` with `‖Y‖ + ‖T‖ ≤ s` and error `τ`. -/
def SketchOK {n r : ℕ} (s τ : ℝ) (F : Matrix (Sq n) (Bd n) ℝ) (Y : Matrix (Bd n) (Fin r) ℝ) :
    Prop :=
  ∃ (T : Matrix (Fin r) (Bd n) ℝ) (s₁ s₂ : ℝ), OpLe Y s₁ ∧ OpLe T s₂ ∧ s₁ + s₂ ≤ s ∧
    OpLe (F - F * Y * T) τ

/-! ### Euclidean and operator norms -/

private lemma sketch_vlen_eq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vlen v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

private lemma sketch_vlen_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vlen v :=
  Real.sqrt_nonneg _

private lemma sketch_vlen_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : vlen v ^ 2 = ∑ i, v i ^ 2 := by
  unfold vlen
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

private lemma sketch_vlen_le {ι : Type*} [Fintype ι] (v : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ i, v i ^ 2 ≤ c ^ 2) : vlen v ≤ c := by
  rw [← sketch_vlen_sq] at h
  exact (pow_le_pow_iff_left₀ (sketch_vlen_nonneg v) hc two_ne_zero).1 h

private lemma sketch_vlen_add {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    vlen (v + w) ≤ vlen v + vlen w := by
  simp only [sketch_vlen_eq, WithLp.toLp_add]
  exact norm_add_le _ _

private lemma sketch_vlen_sub {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    vlen (v - w) ≤ vlen v + vlen w := by
  simp only [sketch_vlen_eq, WithLp.toLp_sub]
  exact norm_sub_le _ _

private lemma sketch_vlen_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    vlen (c • v) = |c| * vlen v := by
  simp only [sketch_vlen_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

private lemma sketch_vlen_zero {ι : Type*} [Fintype ι] : vlen (0 : ι → ℝ) = 0 := by
  simp [vlen]

private lemma sketch_vlen_eq_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) (h : vlen v = 0) :
    v = 0 := by
  rw [sketch_vlen_eq, norm_eq_zero] at h
  exact (WithLp.toLp_eq_zero 2).1 h

private lemma sketch_opLe_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {A : Matrix ι κ ℝ} {B : Matrix κ μ ℝ} {a b : ℝ} (hA : OpLe A a) (hB : OpLe B b)
    (ha : 0 ≤ a) : OpLe (A * B) (a * b) := by
  intro v
  rw [← Matrix.mulVec_mulVec, mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hB v) ha)

private lemma sketch_opLe_add {ι κ : Type*} [Fintype ι] [Fintype κ] {A B : Matrix ι κ ℝ} {a b : ℝ}
    (hA : OpLe A a) (hB : OpLe B b) : OpLe (A + B) (a + b) := by
  intro v
  rw [Matrix.add_mulVec, add_mul]
  exact (sketch_vlen_add _ _).trans (add_le_add (hA v) (hB v))

private lemma sketch_opLe_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    OpLe (1 : Matrix ι ι ℝ) 1 := fun v => by rw [Matrix.one_mulVec, one_mul]

private lemma sketch_opLe_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (δ : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, |δ i| ≤ c) : OpLe (Matrix.diagonal δ) c := by
  intro v
  refine sketch_vlen_le _ (mul_nonneg hc (sketch_vlen_nonneg _)) ?_
  rw [mul_pow, sketch_vlen_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

private lemma sketch_opLe_hs {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) {t : ℝ}
    (ht : 0 ≤ t) (h : ∑ i, ∑ k, A i k ^ 2 ≤ t ^ 2) : OpLe A t := by
  intro v
  refine sketch_vlen_le _ (mul_nonneg ht (sketch_vlen_nonneg _)) ?_
  rw [mul_pow, sketch_vlen_sq v]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The transpose of an isometry is a contraction. -/
private lemma sketch_opLe_isometry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι κ ℝ) (hV : Vᵀ * V = 1) : OpLe Vᵀ 1 := by
  intro w
  rw [one_mul]
  obtain ⟨y, hy⟩ : ∃ y, y = Vᵀ *ᵥ w := ⟨_, rfl⟩
  rw [← hy]
  have h1 : vlen (V *ᵥ y) = vlen y := by
    have h : vlen (V *ᵥ y) ^ 2 = vlen y ^ 2 := by
      rw [sketch_vlen_sq, sketch_vlen_sq]
      have e : (V *ᵥ y) ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hV,
          Matrix.one_mulVec]
      simpa only [dotProduct, sq] using e
    exact (pow_left_inj₀ (sketch_vlen_nonneg _) (sketch_vlen_nonneg _) two_ne_zero).1 h
  have h2 : vlen y ^ 2 ≤ vlen w * vlen y := by
    have e : y ⬝ᵥ y = w ⬝ᵥ (V *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec w V y, ← Matrix.mulVec_transpose V w, ← hy]
    have h3 : vlen y ^ 2 = y ⬝ᵥ y := by
      rw [sketch_vlen_sq]
      simp only [dotProduct, sq]
    have h4 : w ⬝ᵥ (V *ᵥ y) ≤ vlen w * vlen (V *ᵥ y) := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
      simp only [vlen, Real.norm_eq_abs, sq_abs]
    rw [h3, e, ← h1]
    exact h4
  rcases (sketch_vlen_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]
    exact sketch_vlen_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0

/-- The boundary coupling has norm at most two, §29.1 [sub:map-1]. -/
private lemma sketch_bdry (n : ℕ) : OpLe (bdry ℝ n) 2 := by
  have hB : ∀ (x : Sq n) (e : Bd n), bdry ℝ n x e =
      if (e.1 = 0 ∧ x.1.val = 0 ∧ x.2 = e.2) ∨ (e.1 = 1 ∧ x.1.val + 1 = n ∧ x.2 = e.2) ∨
        (e.1 = 2 ∧ x.2.val = 0 ∧ x.1 = e.2) ∨ (e.1 = 3 ∧ x.2.val + 1 = n ∧ x.1 = e.2)
      then 1 else 0 := fun _ _ => rfl
  have h0 : ∀ (x : Sq n) (e : Bd n), 0 ≤ bdry ℝ n x e := fun x e => by
    rw [hB]; split_ifs <;> norm_num
  have h2 : ∀ (x : Sq n) (e : Bd n), bdry ℝ n x e ^ 2 = bdry ℝ n x e := fun x e => by
    rw [hB]; split_ifs <;> norm_num
  have hcol : ∀ e : Bd n, ∑ x, bdry ℝ n x e ≤ 1 := by
    intro e
    simp only [hB, Finset.sum_boole]
    norm_cast
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    obtain ⟨s, k⟩ := e
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> fin_cases s <;>
      simp [Fin.ext_iff] at hx hy <;> omega
  have hrow : ∀ x : Sq n, ∑ e, bdry ℝ n x e ≤ 4 := by
    intro x
    rw [Fintype.sum_prod_type]
    have h1 : ∀ s : Fin 4, ∑ k, bdry ℝ n x (s, k) ≤ 1 := by
      intro s
      have h3 : ∀ k, bdry ℝ n x (s, k) ≤
          if k = (if s.val < 2 then x.2 else x.1) then 1 else 0 := by
        intro k
        by_cases hk : k = if s.val < 2 then x.2 else x.1
        · rw [ite_eq_left hk, hB]
          split_ifs <;> norm_num
        · rw [ite_eq_right hk, hB, ite_eq_right]
          intro h
          apply hk
          rcases h with ⟨hs, -, h⟩ | ⟨hs, -, h⟩ | ⟨hs, -, h⟩ | ⟨hs, -, h⟩ <;>
            simp only at hs h <;> subst hs <;> exact h.symm
      refine (Finset.sum_le_sum fun k _ => h3 k).trans ?_
      simp
    refine (Finset.sum_le_sum fun s _ => h1 s).trans ?_
    simp
  intro z
  refine sketch_vlen_le _ (mul_nonneg zero_le_two (sketch_vlen_nonneg _)) ?_
  rw [mul_pow, sketch_vlen_sq]
  have hx : ∀ x, (bdry ℝ n *ᵥ z) x ^ 2 ≤ 4 * ∑ e, bdry ℝ n x e * z e ^ 2 := by
    intro x
    have h1 : (bdry ℝ n *ᵥ z) x = ∑ e, bdry ℝ n x e * (bdry ℝ n x e * z e) := by
      change ∑ e, bdry ℝ n x e * z e = _
      exact Finset.sum_congr rfl fun e _ => by rw [← mul_assoc, ← sq, h2]
    rw [h1]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h3 : ∑ e, (bdry ℝ n x e * z e) ^ 2 = ∑ e, bdry ℝ n x e * z e ^ 2 :=
      Finset.sum_congr rfl fun e _ => by rw [mul_pow, h2]
    rw [h3]
    simp only [h2]
    exact mul_le_mul_of_nonneg_right (hrow x)
      (Finset.sum_nonneg fun e _ => mul_nonneg (h0 x e) (sq_nonneg _))
  calc ∑ x, (bdry ℝ n *ᵥ z) x ^ 2 ≤ ∑ x, 4 * ∑ e, bdry ℝ n x e * z e ^ 2 :=
        Finset.sum_le_sum fun x _ => hx x
    _ = 4 * ∑ e, (∑ x, bdry ℝ n x e) * z e ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ 4 * ∑ e, 1 * z e ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_right (hcol e) (sq_nonneg _)) (by norm_num)
    _ = 2 ^ 2 * ∑ e, z e ^ 2 := by
        simp only [one_mul]
        norm_num

/-! ### The inverse of the real pencil -/

private lemma sketch_inv : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (M d : ℝ) (X : Sq n → ℝ), 0 < n → 0 < M →
    FormLe M d n (cvec X) (1 / 2) →
    IsUnit (chartPencil M d n X).det ∧ OpLe (chartPencil M d n X)⁻¹ (C * n ^ 2) := by
  obtain ⟨C, hC, h⟩ := form_inverse
  refine ⟨C, hC, fun n M d X hn hM hf => ?_⟩
  obtain ⟨hu, hop, -⟩ := h n M d (cvec X) hn hM hf
  have hmap : chartPencil M d n (cvec X) =
      Complex.ofRealHom.mapMatrix (chartPencil M d n X) := by
    ext x z
    simp only [chartPencil, dirKin, cvec, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply, Complex.ofRealHom_eq_coe]
    split_ifs <;> simp
  have hdet : IsUnit (chartPencil M d n X).det := by
    rw [hmap, ← RingHom.map_det] at hu
    exact isUnit_iff_ne_zero.2 fun h0 => hu.ne_zero (by rw [h0, map_zero])
  refine ⟨hdet, fun v => ?_⟩
  have hinv : (chartPencil M d n (cvec X))⁻¹ =
      Complex.ofRealHom.mapMatrix (chartPencil M d n X)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hmap, ← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
  have e : (chartPencil M d n (cvec X))⁻¹ *ᵥ cvec v =
      cvec ((chartPencil M d n X)⁻¹ *ᵥ v) := by
    rw [hinv]
    ext x
    simp [cvec, Matrix.mulVec, dotProduct]
  have hn' : ∀ w : Sq n → ℝ, vlen (cvec w) = vlen w := fun w => by
    simp [vlen, cvec]
  have := hop (cvec v)
  rwa [e, hn', hn'] at this

/-! ### The kinetic form on real functions -/

private lemma sketch_kin_cvec {n : ℕ} (g : Sq n → ℝ) :
    kinForm (cvec g) = g ⬝ᵥ (dirKin ℝ n *ᵥ g) := by
  have h : star (cvec g) ⬝ᵥ (dirKin ℂ n *ᵥ cvec g) =
      ((g ⬝ᵥ (dirKin ℝ n *ᵥ g) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, cvec, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      simp only [dirKin, Matrix.of_apply]
      split_ifs <;> simp
  rw [kinForm, h, Complex.ofReal_re]

/-- The forward shift in the first direction. -/
def sketch_right (n : ℕ) : Matrix (Sq n) (Sq n) ℝ :=
  Matrix.of fun x z => if z.1.val = x.1.val + 1 ∧ z.2.val = x.2.val then 1 else 0

/-- The forward shift in the second direction. -/
def sketch_up (n : ℕ) : Matrix (Sq n) (Sq n) ℝ :=
  Matrix.of fun x z => if z.1.val = x.1.val ∧ z.2.val = x.2.val + 1 then 1 else 0

/-- The adjacency matrix of the square. -/
def sketch_adj (n : ℕ) : Matrix (Sq n) (Sq n) ℝ :=
  sketch_right n + (sketch_right n)ᵀ + sketch_up n + (sketch_up n)ᵀ

private lemma sketch_right_nonneg {n : ℕ} (x z : Sq n) : 0 ≤ sketch_right n x z := by
  simp only [sketch_right, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma sketch_up_nonneg {n : ℕ} (x z : Sq n) : 0 ≤ sketch_up n x z := by
  simp only [sketch_up, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma sketch_boole_le {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (h : ∀ x y, p x → p y → x = y) : ∑ x, (if p x then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  norm_cast
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact h x y hx hy

private lemma sketch_right_row {n : ℕ} (x : Sq n) : ∑ z, sketch_right n x z ≤ 1 :=
  sketch_boole_le _ fun a b ha hb =>
    Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma sketch_right_col {n : ℕ} (z : Sq n) : ∑ x, sketch_right n x z ≤ 1 :=
  sketch_boole_le _ fun a b ha hb =>
    Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma sketch_up_row {n : ℕ} (x : Sq n) : ∑ z, sketch_up n x z ≤ 1 :=
  sketch_boole_le _ fun a b ha hb =>
    Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma sketch_up_col {n : ℕ} (z : Sq n) : ∑ x, sketch_up n x z ≤ 1 :=
  sketch_boole_le _ fun a b ha hb =>
    Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma sketch_adj_apply {n : ℕ} (x z : Sq n) : sketch_adj n x z =
    sketch_right n x z + sketch_right n z x + sketch_up n x z + sketch_up n z x := rfl

private lemma sketch_adj_nonneg {n : ℕ} (x z : Sq n) : 0 ≤ sketch_adj n x z := by
  rw [sketch_adj_apply]
  have := sketch_right_nonneg x z
  have := sketch_right_nonneg z x
  have := sketch_up_nonneg x z
  have := sketch_up_nonneg z x
  positivity

private lemma sketch_adj_symm {n : ℕ} (x z : Sq n) : sketch_adj n x z = sketch_adj n z x := by
  rw [sketch_adj_apply, sketch_adj_apply]
  ring

private lemma sketch_adj_row {n : ℕ} (x : Sq n) : ∑ z, sketch_adj n x z ≤ 4 := by
  simp only [sketch_adj_apply, Finset.sum_add_distrib]
  linarith [sketch_right_row x, sketch_right_col x, sketch_up_row x, sketch_up_col x]

/-- Neighbors differ by at most one in each coordinate. -/
private lemma sketch_adj_near {n : ℕ} {x z : Sq n} (h : sketch_adj n x z ≠ 0) :
    |(x.1.val : ℤ) - z.1.val| ≤ 1 ∧ |(x.2.val : ℤ) - z.2.val| ≤ 1 := by
  by_contra hc
  apply h
  rw [abs_le, abs_le] at hc
  have h1 : ¬ (z.1.val = x.1.val + 1 ∧ z.2.val = x.2.val) := by omega
  have h2 : ¬ (x.1.val = z.1.val + 1 ∧ x.2.val = z.2.val) := by omega
  have h3 : ¬ (z.1.val = x.1.val ∧ z.2.val = x.2.val + 1) := by omega
  have h4 : ¬ (x.1.val = z.1.val ∧ x.2.val = z.2.val + 1) := by omega
  simp only [sketch_adj_apply, sketch_right, sketch_up, Matrix.of_apply, ite_eq_right h1,
    ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, add_zero]

private lemma sketch_dirKin (n : ℕ) (x z : Sq n) :
    dirKin ℝ n x z = (if x = z then 4 else 0) - sketch_adj n x z := by
  have hx : x = z ↔ x.1.val = z.1.val ∧ x.2.val = z.2.val := by
    rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  have hn : |(x.1.val : ℤ) - z.1.val| + |(x.2.val : ℤ) - z.2.val| = 1 ↔
      (z.1.val = x.1.val + 1 ∧ z.2.val = x.2.val) ∨
      (x.1.val = z.1.val + 1 ∧ x.2.val = z.2.val) ∨
      (z.1.val = x.1.val ∧ z.2.val = x.2.val + 1) ∨
      (x.1.val = z.1.val ∧ x.2.val = z.2.val + 1) := by
    rcases abs_cases ((x.1.val : ℤ) - z.1.val) with h | h <;>
      rcases abs_cases ((x.2.val : ℤ) - z.2.val) with h' | h' <;> omega
  simp only [dirKin, Matrix.of_apply, sketch_adj_apply, sketch_right, sketch_up, hn, hx]
  by_cases h0 : x.1.val = z.1.val ∧ x.2.val = z.2.val
  · have h1 : ¬ (z.1.val = x.1.val + 1 ∧ z.2.val = x.2.val) := by omega
    have h2 : ¬ (x.1.val = z.1.val + 1 ∧ x.2.val = z.2.val) := by omega
    have h3 : ¬ (z.1.val = x.1.val ∧ z.2.val = x.2.val + 1) := by omega
    have h4 : ¬ (x.1.val = z.1.val ∧ x.2.val = z.2.val + 1) := by omega
    simp only [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4, add_zero, sub_zero]
  rw [ite_eq_right h0, ite_eq_right h0, zero_sub]
  by_cases h1 : z.1.val = x.1.val + 1 ∧ z.2.val = x.2.val
  · have h2 : ¬ (x.1.val = z.1.val + 1 ∧ x.2.val = z.2.val) := by omega
    have h3 : ¬ (z.1.val = x.1.val ∧ z.2.val = x.2.val + 1) := by omega
    have h4 : ¬ (x.1.val = z.1.val ∧ x.2.val = z.2.val + 1) := by omega
    rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4]
    norm_num
  by_cases h2 : x.1.val = z.1.val + 1 ∧ x.2.val = z.2.val
  · have h3 : ¬ (z.1.val = x.1.val ∧ z.2.val = x.2.val + 1) := by omega
    have h4 : ¬ (x.1.val = z.1.val ∧ x.2.val = z.2.val + 1) := by omega
    rw [ite_eq_left (Or.inr (Or.inl h2)), ite_eq_right h1, ite_eq_left h2, ite_eq_right h3,
      ite_eq_right h4]
    norm_num
  by_cases h3 : z.1.val = x.1.val ∧ z.2.val = x.2.val + 1
  · have h4 : ¬ (x.1.val = z.1.val ∧ x.2.val = z.2.val + 1) := by omega
    rw [ite_eq_left (Or.inr (Or.inr (Or.inl h3))), ite_eq_right h1, ite_eq_right h2,
      ite_eq_left h3, ite_eq_right h4]
    norm_num
  by_cases h4 : x.1.val = z.1.val ∧ x.2.val = z.2.val + 1
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr h4))), ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h3, ite_eq_left h4]
    norm_num
  rw [ite_eq_right (not_or.2 ⟨h1, not_or.2 ⟨h2, not_or.2 ⟨h3, h4⟩⟩⟩), ite_eq_right h1,
    ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  norm_num

private lemma sketch_shift_le {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ)
    (hr : ∀ x, ∑ z, S x z ≤ 1) (hc : ∀ z, ∑ x, S x z ≤ 1) (g : ι → ℝ) :
    ∑ x, ∑ z, S x z * (g z - g x) ^ 2 ≤
      2 * (∑ x, g x ^ 2) - 2 * ∑ x, ∑ z, S x z * (g x * g z) := by
  have e : ∑ x, ∑ z, S x z * (g z - g x) ^ 2 = (∑ x, ∑ z, S x z * g z ^ 2) +
      (∑ x, ∑ z, S x z * g x ^ 2) - 2 * ∑ x, ∑ z, S x z * (g x * g z) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have h1 : ∑ x, ∑ z, S x z * g z ^ 2 ≤ ∑ x, g x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (hc z)
  have h2 : ∑ x, ∑ z, S x z * g x ^ 2 ≤ ∑ x, g x ^ 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (hr x)
  linarith

/-- The kinetic form bounds the energy of the bonds of the square. -/
private lemma sketch_energy {n : ℕ} (g : Sq n → ℝ) :
    ∑ x, ((∑ z, sketch_right n x z * (g z - g x) ^ 2) +
        ∑ z, sketch_up n x z * (g z - g x) ^ 2) ≤
      g ⬝ᵥ (dirKin ℝ n *ᵥ g) := by
  have h1 := sketch_shift_le (sketch_right n) sketch_right_row sketch_right_col g
  have h2 := sketch_shift_le (sketch_up n) sketch_up_row sketch_up_col g
  have e : g ⬝ᵥ (dirKin ℝ n *ᵥ g) = 4 * (∑ x, g x ^ 2) -
      2 * (∑ x, ∑ z, sketch_right n x z * (g x * g z)) -
      2 * (∑ x, ∑ z, sketch_up n x z * (g x * g z)) := by
    have hsw : ∀ S : Matrix (Sq n) (Sq n) ℝ,
        ∑ x, ∑ z, S z x * (g x * g z) = ∑ x, ∑ z, S x z * (g x * g z) := by
      intro S
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    have h3 : g ⬝ᵥ (dirKin ℝ n *ᵥ g) = ∑ x, ∑ z, dirKin ℝ n x z * (g x * g z) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    have h4 : ∑ x, ∑ z, (if x = z then (4 : ℝ) else 0) * (g x * g z) = 4 * ∑ x, g x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    have h5 : ∑ x, ∑ z, sketch_adj n x z * (g x * g z) =
        2 * (∑ x, ∑ z, sketch_right n x z * (g x * g z)) +
        2 * (∑ x, ∑ z, sketch_up n x z * (g x * g z)) := by
      simp only [sketch_adj_apply, add_mul, Finset.sum_add_distrib]
      rw [hsw, hsw]
      ring
    rw [h3]
    simp only [sketch_dirKin, sub_mul, Finset.sum_sub_distrib]
    rw [h4, h5]
    ring
  rw [e, Finset.sum_add_distrib]
  linarith

/-- The cutoff identity in the proof of (29.2) [eq:P27]. -/
private lemma sketch_cacc {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) (hL : ∀ x z, L x z = L z x)
    (χ f : ι → ℝ) :
    (χ * f) ⬝ᵥ (L *ᵥ (χ * f)) = (χ * (χ * f)) ⬝ᵥ (L *ᵥ f) -
      (∑ x, ∑ z, L x z * (χ x - χ z) ^ 2 * (f x * f z)) / 2 := by
  have h1 : (χ * (χ * f)) ⬝ᵥ (L *ᵥ f) = ∑ x, ∑ z, χ x ^ 2 * (L x z * (f x * f z)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have h2 : (χ * (χ * f)) ⬝ᵥ (L *ᵥ f) = ∑ x, ∑ z, χ z ^ 2 * (L x z * (f x * f z)) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by
      rw [hL z x]
      ring
  have h3 : (χ * f) ⬝ᵥ (L *ᵥ (χ * f)) = ∑ x, ∑ z, χ x * χ z * (L x z * (f x * f z)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have h4 : ∑ x, ∑ z, L x z * (χ x - χ z) ^ 2 * (f x * f z) =
      (∑ x, ∑ z, χ x ^ 2 * (L x z * (f x * f z))) +
      (∑ x, ∑ z, χ z ^ 2 * (L x z * (f x * f z))) -
      2 * ∑ x, ∑ z, χ x * χ z * (L x z * (f x * f z)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  linarith

/-- The bound of the cutoff commutator across a gap of `R` steps, proof of (29.2) [eq:P27]. -/
private lemma sketch_commutator {n : ℕ} (χ f : Sq n → ℝ) (Q : Finset (Sq n)) {R : ℝ}
    (hlip : ∀ x z, sketch_adj n x z ≠ 0 → |χ x - χ z| ≤ 1 / R)
    (hQ : ∀ x z, sketch_adj n x z ≠ 0 → χ x ≠ χ z → x ∈ Q ∧ z ∈ Q) :
    ∑ x, ∑ z, sketch_adj n x z * (χ x - χ z) ^ 2 * (f x * f z) ≤
      4 * (1 / R) ^ 2 * ∑ x ∈ Q, f x ^ 2 := by
  set F : Sq n → ℝ := fun x => if x ∈ Q then f x ^ 2 else 0 with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    rw [hF]
    dsimp only
    split_ifs
    exacts [sq_nonneg _, le_rfl]
  have hterm : ∀ x z, sketch_adj n x z * (χ x - χ z) ^ 2 * (f x * f z) ≤
      (1 / R) ^ 2 / 2 * (sketch_adj n x z * F x + sketch_adj n x z * F z) := by
    intro x z
    have ha := sketch_adj_nonneg x z
    have h0 : 0 ≤ (1 / R) ^ 2 / 2 * (sketch_adj n x z * F x + sketch_adj n x z * F z) :=
      mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg ha (hF0 x)) (mul_nonneg ha (hF0 z)))
    by_cases hw : sketch_adj n x z = 0
    · rw [hw] at h0 ⊢
      simp
    by_cases hχ : χ x = χ z
    · rw [hχ, sub_self]
      simpa using h0
    obtain ⟨hx, hz⟩ := hQ x z hw hχ
    have e1 : F x = f x ^ 2 := ite_eq_left hx
    have e2 : F z = f z ^ 2 := ite_eq_left hz
    have h1 : (χ x - χ z) ^ 2 ≤ (1 / R) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlip x z hw) 2
    have h2 : f x * f z ≤ (f x ^ 2 + f z ^ 2) / 2 := by
      nlinarith [sq_nonneg (f x - f z)]
    have h3 : (χ x - χ z) ^ 2 * (f x * f z) ≤ (1 / R) ^ 2 * ((f x ^ 2 + f z ^ 2) / 2) :=
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right h1 (by positivity))
    have h4 := mul_le_mul_of_nonneg_left h3 ha
    rw [e1, e2]
    calc sketch_adj n x z * (χ x - χ z) ^ 2 * (f x * f z)
        = sketch_adj n x z * ((χ x - χ z) ^ 2 * (f x * f z)) := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  have hsum : ∑ x, F x = ∑ x ∈ Q, f x ^ 2 := by
    rw [hF, Finset.sum_ite_mem, Finset.univ_inter]
  have h1 : ∑ x, ∑ z, sketch_adj n x z * F x ≤ 4 * ∑ x, F x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sketch_adj_row x) (hF0 x)
  have h2 : ∑ x, ∑ z, sketch_adj n x z * F z ≤ 4 * ∑ x, F x := by
    rw [Finset.sum_comm]
    simp only [sketch_adj_symm _ (_ : Sq n)]
    exact h1
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hterm x z).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [← hsum]
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (show 0 ≤ (1 / R) ^ 2 / 2 by positivity)
  linarith

/-- The relative form bound on a real function. -/
private lemma sketch_form {n : ℕ} {M d : ℝ} {X : Sq n → ℝ} (h : FormLe M d n (cvec X) (1 / 2))
    (g : Sq n → ℝ) :
    ∑ x, (d + X x / Real.sqrt M) * g x ^ 2 ≤ 1 / 2 * (g ⬝ᵥ (dirKin ℝ n *ᵥ g)) := by
  have h0 : 0 ≤ g ⬝ᵥ (dirKin ℝ n *ᵥ g) := by
    refine le_trans (Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_) (sketch_energy g)
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (sketch_right_nonneg x z) (sq_nonneg _)
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (sketch_up_nonneg x z) (sq_nonneg _)
  have h1 := h (cvec g) (cvec g)
  have e : ∑ x, star (cvec g x) * ((d : ℂ) + cvec X x / (Real.sqrt M : ℂ)) * cvec g x =
      ((∑ x, (d + X x / Real.sqrt M) * g x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [cvec, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow]
    ring
  rw [e, Complex.norm_real, sketch_kin_cvec, Real.mul_self_sqrt h0, Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans h1

/-! ### Box Poincaré inequality -/

private lemma sketch_line (s a b : ℕ) (h : ℕ → ℝ) (ha : a < s) (hb : b < s) :
    (h b - h a) ^ 2 ≤ s * ∑ t ∈ Finset.range (s - 1), (h (t + 1) - h t) ^ 2 := by
  wlog hab : a ≤ b generalizing a b
  · have := this b a hb ha (le_of_not_ge hab)
    rwa [← neg_sub, neg_sq] at this
  rw [← Finset.sum_Ico_sub h hab]
  have hcs : (∑ t ∈ Finset.Ico a b, (h (t + 1) - h t)) ^ 2 ≤
      (Finset.Ico a b).card * ∑ t ∈ Finset.Ico a b, (h (t + 1) - h t) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico a b) (fun _ => (1 : ℝ))
      (fun t => h (t + 1) - h t)
    simpa using this
  refine hcs.trans ?_
  have hsub : Finset.Ico a b ⊆ Finset.range (s - 1) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [Finset.mem_range]
    omega
  refine mul_le_mul ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [Nat.card_Ico]
  exact_mod_cast (show b - a ≤ s by omega)

private lemma sketch_poincare (s : ℕ) (h : ℕ → ℕ → ℝ)
    (h0 : ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, h i j = 0) :
    ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, h i j ^ 2 ≤ (s : ℝ) ^ 2 *
      ((∑ j ∈ Finset.range s, ∑ t ∈ Finset.range (s - 1), (h (t + 1) j - h t j) ^ 2) +
        ∑ i ∈ Finset.range s, ∑ t ∈ Finset.range (s - 1), (h i (t + 1) - h i t) ^ 2) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  set P := Finset.range s ×ˢ Finset.range s with hP
  set E1 : ℕ → ℝ := fun j => ∑ t ∈ Finset.range (s - 1), (h (t + 1) j - h t j) ^ 2 with hE1
  set E2 : ℕ → ℝ := fun i => ∑ t ∈ Finset.range (s - 1), (h i (t + 1) - h i t) ^ 2 with hE2
  have hsum : ∑ x ∈ P, h x.1 x.2 = 0 := by
    rw [hP, Finset.sum_product]
    exact h0
  have hcard : (P.card : ℝ) = (s : ℝ) ^ 2 := by
    rw [hP, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have hL : ∑ x ∈ P, ∑ y ∈ P, (h x.1 x.2 - h y.1 y.2) ^ 2 =
      2 * (s : ℝ) ^ 2 * ∑ x ∈ P, h x.1 x.2 ^ 2 := by
    have e : ∀ x : ℕ × ℕ, ∑ y ∈ P, (h x.1 x.2 - h y.1 y.2) ^ 2 =
        (s : ℝ) ^ 2 * h x.1 x.2 ^ 2 + ∑ y ∈ P, h y.1 y.2 ^ 2 := by
      intro x
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, hsum, hcard, mul_zero, sub_zero]
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hcard]
    ring
  have hR : ∑ x ∈ P, ∑ y ∈ P, (h x.1 x.2 - h y.1 y.2) ^ 2 ≤
      ∑ x ∈ P, ∑ y ∈ P, (2 * s * E1 x.2 + 2 * s * E2 y.1) := by
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    rw [hP, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx hy
    have h1 := sketch_line s y.1 x.1 (fun i => h i x.2) hy.1 hx.1
    have h2 := sketch_line s y.2 x.2 (fun j => h y.1 j) hy.2 hx.2
    have h3 : (h x.1 x.2 - h y.1 y.2) ^ 2 ≤
        2 * (h x.1 x.2 - h y.1 x.2) ^ 2 + 2 * (h y.1 x.2 - h y.1 y.2) ^ 2 := by
      nlinarith [sq_nonneg (h x.1 x.2 - h y.1 x.2 - (h y.1 x.2 - h y.1 y.2))]
    simp only [hE1, hE2]
    linarith
  have hE : ∑ x ∈ P, ∑ y ∈ P, (2 * s * E1 x.2 + 2 * s * E2 y.1) =
      2 * (s : ℝ) ^ 4 * ((∑ j ∈ Finset.range s, E1 j) + ∑ i ∈ Finset.range s, E2 i) := by
    have e1 : ∑ x ∈ P, E1 x.2 = s * ∑ j ∈ Finset.range s, E1 j := by
      rw [hP, Finset.sum_product]
      simp
    have e2 : ∑ x ∈ P, E2 x.1 = s * ∑ i ∈ Finset.range s, E2 i := by
      rw [hP, Finset.sum_product]
      simp [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard,
      e1, e2]
    ring
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hfin : 2 * (s : ℝ) ^ 2 * ∑ x ∈ P, h x.1 x.2 ^ 2 ≤
      2 * (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 *
        ((∑ j ∈ Finset.range s, E1 j) + ∑ i ∈ Finset.range s, E2 i)) := by
    rw [← hL]
    refine (hR.trans_eq hE).trans_eq ?_
    ring
  have := le_of_mul_le_mul_left hfin (by positivity)
  rwa [hP, Finset.sum_product] at this

/-- The box Poincaré inequality on a square of side `s` with corner `(p, q)`. -/
private lemma sketch_tile {n p q s : ℕ} (hp : p + s ≤ n) (hq : q + s ≤ n) (g : Sq n → ℝ)
    (T : Finset (Sq n)) (hT : ∀ x : Sq n, x ∈ T ↔
      (p ≤ x.1.val ∧ x.1.val < p + s) ∧ (q ≤ x.2.val ∧ x.2.val < q + s))
    (h0 : ∑ x ∈ T, g x = 0) :
    ∑ x ∈ T, g x ^ 2 ≤ (s : ℝ) ^ 2 * ∑ x ∈ T,
      ((∑ z, sketch_right n x z * (g z - g x) ^ 2) +
        ∑ z, sketch_up n x z * (g z - g x) ^ 2) := by
  set ext : (Sq n → ℝ) → ℕ → ℕ → ℝ := fun F a b =>
    if h : a < n ∧ b < n then F (⟨a, h.1⟩, ⟨b, h.2⟩) else 0 with hext
  have hval : ∀ (F : Sq n → ℝ) (a b : ℕ) (ha : a < n) (hb : b < n),
      ext F a b = F (⟨a, ha⟩, ⟨b, hb⟩) := fun F a b ha hb => by
    rw [hext]
    exact dite_eq_left ⟨ha, hb⟩
  have hre : ∀ F : Sq n → ℝ, ∑ x ∈ T, F x =
      ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, ext F (p + i) (q + j) := by
    intro F
    rw [← Finset.sum_product']
    refine Finset.sum_bij' (fun x _ => (x.1.val - p, x.2.val - q))
      (fun ij h => (⟨p + ij.1, ?_⟩, ⟨q + ij.2, ?_⟩)) ?_ ?_ ?_ ?_ ?_
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
      omega
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
      omega
    · intro x hx
      rw [hT] at hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · intro ij h
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
      rw [hT]
      dsimp only
      omega
    · intro x hx
      rw [hT] at hx
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> omega
    · intro ij h
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    · intro x hx
      rw [hT] at hx
      have e1 : p + (x.1.val - p) = x.1.val := by omega
      have e2 : q + (x.2.val - q) = x.2.val := by omega
      rw [e1, e2, hval F _ _ x.1.isLt x.2.isLt]
  have hbond : ∀ (S : Matrix (Sq n) (Sq n) ℝ), (∀ x z, 0 ≤ S x z) → ∀ (x z : Sq n), S x z = 1 →
      (g z - g x) ^ 2 ≤ ∑ w, S x w * (g w - g x) ^ 2 := by
    intro S hS x z h1
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (fun w _ => mul_nonneg (hS x w) (sq_nonneg _)) (Finset.mem_univ z))
    rw [h1, one_mul]
  set D1 : Sq n → ℝ := fun x => ∑ z, sketch_right n x z * (g z - g x) ^ 2 with hD1
  set D2 : Sq n → ℝ := fun x => ∑ z, sketch_up n x z * (g z - g x) ^ 2 with hD2
  have hD10 : ∀ a b, 0 ≤ ext D1 a b := fun a b => by
    rw [hext]
    dsimp only
    split_ifs
    exacts [Finset.sum_nonneg fun z _ => mul_nonneg (sketch_right_nonneg _ z) (sq_nonneg _), le_rfl]
  have hD20 : ∀ a b, 0 ≤ ext D2 a b := fun a b => by
    rw [hext]
    dsimp only
    split_ifs
    exacts [Finset.sum_nonneg fun z _ => mul_nonneg (sketch_up_nonneg _ z) (sq_nonneg _), le_rfl]
  have h1 : ∑ j ∈ Finset.range s, ∑ t ∈ Finset.range (s - 1),
      (ext g (p + (t + 1)) (q + j) - ext g (p + t) (q + j)) ^ 2 ≤
      ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, ext D1 (p + i) (q + j) := by
    have hsub : Finset.range (s - 1) ⊆ Finset.range s := Finset.range_mono (Nat.sub_le _ _)
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
        Finset.sum_nonneg fun j _ => hD10 _ _)
    rw [Finset.mem_range] at ht hj
    dsimp only
    rw [hval g _ _ (show p + (t + 1) < n by omega) (show q + j < n by omega),
      hval g _ _ (show p + t < n by omega) (show q + j < n by omega),
      hval D1 _ _ (show p + t < n by omega) (show q + j < n by omega)]
    refine hbond _ sketch_right_nonneg _ _ ?_
    exact ite_eq_left ⟨(Nat.add_assoc p t 1).symm, rfl⟩
  have h2 : ∑ i ∈ Finset.range s, ∑ t ∈ Finset.range (s - 1),
      (ext g (p + i) (q + (t + 1)) - ext g (p + i) (q + t)) ^ 2 ≤
      ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, ext D2 (p + i) (q + j) := by
    have hsub : Finset.range (s - 1) ⊆ Finset.range s := Finset.range_mono (Nat.sub_le _ _)
    refine Finset.sum_le_sum fun i hi => ?_
    refine le_trans (Finset.sum_le_sum fun t ht => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hD20 _ _)
    rw [Finset.mem_range] at hi ht
    rw [hval g _ _ (show p + i < n by omega) (show q + (t + 1) < n by omega),
      hval g _ _ (show p + i < n by omega) (show q + t < n by omega),
      hval D2 _ _ (show p + i < n by omega) (show q + t < n by omega)]
    refine hbond _ sketch_up_nonneg _ _ ?_
    exact ite_eq_left ⟨rfl, (Nat.add_assoc q t 1).symm⟩
  have h3 := sketch_poincare s (fun i j => ext g (p + i) (q + j)) (by rw [← hre g]; exact h0)
  have h4 : ∑ x ∈ T, g x ^ 2 = ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s,
      ext g (p + i) (q + j) ^ 2 := by
    rw [hre fun x => g x ^ 2]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    rw [hval g _ _ (show p + i < n by omega) (show q + j < n by omega),
      hval (fun x => g x ^ 2) _ _ (show p + i < n by omega) (show q + j < n by omega)]
  rw [h4, Finset.sum_add_distrib, hre D1, hre D2]
  exact h3.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg _))

/-! ### The decay (29.2) [eq:P27] -/

/-- The cutoff that equals one up to distance `H - R` and vanishes from distance `H` on. -/
def sketch_clamp (H R ρ : ℝ) : ℝ := max 0 (min 1 ((H - ρ) / R))

private lemma sketch_clamp_one {H R ρ : ℝ} (hR : 0 < R) (h : ρ ≤ H - R) :
    sketch_clamp H R ρ = 1 := by
  have h1 : 1 ≤ (H - ρ) / R := by
    rw [le_div_iff₀ hR]
    linarith
  rw [sketch_clamp, min_eq_left h1, max_eq_right zero_le_one]

private lemma sketch_clamp_zero {H R ρ : ℝ} (hR : 0 < R) (h : H ≤ ρ) :
    sketch_clamp H R ρ = 0 := by
  have h1 : (H - ρ) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
  rw [sketch_clamp, min_eq_right (h1.trans zero_le_one), max_eq_left h1]

private lemma sketch_clamp_lip {H R ρ ρ' : ℝ} (hR : 0 < R) (h : |ρ - ρ'| ≤ 1) :
    |sketch_clamp H R ρ - sketch_clamp H R ρ'| ≤ 1 / R := by
  have h1 : |(H - ρ) / R - (H - ρ') / R| ≤ 1 / R := by
    rw [← sub_div, abs_div, abs_of_pos hR]
    refine div_le_div_of_nonneg_right ?_ hR.le
    rw [show H - ρ - (H - ρ') = -(ρ - ρ') by ring, abs_neg]
    exact h
  refine le_trans ?_ h1
  unfold sketch_clamp
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

/-- (29.2) [eq:P27] in the form of a subspace: off codimension `C m³` the columns on the central
square have norm at most `C n² 2^(-m)`. -/
theorem centerCols_decay : ∃ (C : ℝ) (C' : ℕ), 0 < C ∧ ∀ (n m : ℕ) (M d : ℝ) (X : Sq n → ℝ)
    (o : Sq n), 0 < M → 0 < m → IsCenter o → FormLe M d n (cvec X) (1 / 2) →
    ∃ S : Submodule ℝ (Bd n → ℝ), 4 * n ≤ Module.finrank ℝ S + C' * m ^ 3 ∧
      ∀ z ∈ S, vlen (centerCols o (chartPencil M d n X)⁻¹ *ᵥ z) ≤
        C * n ^ 2 * (1 / 2) ^ m * vlen z := by
  classical
  obtain ⟨C, hC, hinv⟩ := sketch_inv
  refine ⟨2 * C, 2500, by positivity, fun n m M d X o hM hm ho hF => ?_⟩
  have hn : 0 < n := Fin.pos o.1
  have hm3 : m ≤ m ^ 3 := Nat.le_self_pow (by omega) m
  by_cases hsize : n < 64 * m
  · refine ⟨⊥, ?_, fun z hz => ?_⟩
    · rw [finrank_bot]
      omega
    · rw [(Submodule.mem_bot ℝ).1 hz, Matrix.mulVec_zero, sketch_vlen_zero, sketch_vlen_zero,
        mul_zero]
  obtain ⟨hdet, hG⟩ := hinv n M d X hn hM hF
  set s := n / (64 * m) with hs
  set N := n / 8 / s + 1 with hN
  have hs0 : 0 < s := Nat.div_pos (by omega) (by omega)
  have hsm : 64 * (m * s) ≤ n := by
    have := Nat.div_mul_le_self n (64 * m)
    rw [← hs] at this
    linarith
  have hslt : n < 64 * (m * s) + 64 * m := by
    have := Nat.lt_mul_div_succ n (show 0 < 64 * m by omega)
    rw [← hs] at this
    linarith
  have hsle : s ≤ m * s := Nat.le_mul_of_pos_left s hm
  have hmle : m ≤ m * s := Nat.le_mul_of_pos_right m hs0
  have hNs : N * s = n / 8 / s * s + s := by rw [hN, Nat.add_mul, one_mul]
  have hNle : N * s ≤ n / 8 + s := by
    have := Nat.div_mul_le_self (n / 8) s
    omega
  have hNgt : n / 8 < N * s := by
    have := Nat.lt_div_mul_add (a := n / 8) hs0
    omega
  have hN16 : N ≤ 16 * m + 1 := by
    have h1 : n / 8 / s < 16 * m + 1 := by
      rw [Nat.div_lt_iff_lt_mul hs0, Nat.add_mul, one_mul, Nat.mul_assoc]
      omega
    omega
  set K : ℕ → ℕ := fun k => N + 8 * (m - k) with hK
  have hK0 : 2 * (K 0 * s) + 2 ≤ n := by
    have e : K 0 * s = N * s + 8 * (m * s) := by
      simp only [hK, Nat.sub_zero, Nat.add_mul, Nat.mul_assoc]
    omega
  have hKle : ∀ k, K k * s ≤ K 0 * s := fun k =>
    Nat.mul_le_mul_right s (by simp only [hK]; omega)
  set τ : Sq n → ℤ × ℤ := fun x =>
    (((x.1.val : ℤ) - o.1.val) / (s : ℤ), ((x.2.val : ℤ) - o.2.val) / (s : ℤ)) with hτ
  set box : ℕ → Finset (ℤ × ℤ) := fun k =>
    Finset.Ico (-(K k : ℤ)) (K k) ×ˢ Finset.Ico (-(K k : ℤ)) (K k) with hbox
  set Q : ℕ → Finset (Sq n) := fun k => Finset.univ.filter fun x => τ x ∈ box k with hQ
  set T : ℤ × ℤ → Finset (Sq n) := fun c => Finset.univ.filter fun x => τ x = c with hT
  set G := (chartPencil M d n X)⁻¹ with hGdef
  set Φ : (Bd n → ℝ) →ₗ[ℝ] (box 1 → ℝ) := LinearMap.pi fun c =>
    ∑ x ∈ T c.val, (LinearMap.proj x).comp (G * bdry ℝ n).mulVecLin with hΦ
  refine ⟨LinearMap.ker Φ, ?_, fun z hz => ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 := Submodule.finrank_le (LinearMap.range Φ)
    have h3 : Module.finrank ℝ (Bd n → ℝ) = 4 * n := by simp
    have h4 : Module.finrank ℝ (box 1 → ℝ) = (2 * K 1) * (2 * K 1) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      have e : (Finset.Ico (-(K 1 : ℤ)) (K 1)).card = 2 * K 1 := by
        rw [Int.card_Ico]
        omega
      simp only [hbox, Finset.card_product, e]
    have h5 : (2 * K 1) * (2 * K 1) ≤ 2500 * m ^ 3 := by
      have h6 : 2 * K 1 ≤ 50 * m := by
        simp only [hK]
        omega
      have h7 : m * m ≤ m ^ 3 := by
        rw [← sq]
        exact Nat.pow_le_pow_right hm (by norm_num)
      calc (2 * K 1) * (2 * K 1) ≤ (50 * m) * (50 * m) := Nat.mul_le_mul h6 h6
        _ = 2500 * (m * m) := by ring
        _ ≤ 2500 * m ^ 3 := Nat.mul_le_mul_left _ h7
    omega
  set f : Sq n → ℝ := G *ᵥ (bdry ℝ n *ᵥ z) with hf
  have hΦz : ∀ c ∈ box 1, ∑ x ∈ T c, f x = 0 := by
    intro c hc
    have h1 := congrFun (LinearMap.mem_ker.1 hz) ⟨c, hc⟩
    rw [hf, Matrix.mulVec_mulVec]
    simpa [hΦ, LinearMap.sum_apply] using h1
  have hAf : chartPencil M d n X *ᵥ f = bdry ℝ n *ᵥ z := by
    rw [hf, Matrix.mulVec_mulVec, hGdef, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  set ρ : Sq n → ℤ := fun x =>
    max (max ((x.1.val : ℤ) - o.1.val + 1) (o.1.val - x.1.val))
      (max ((x.2.val : ℤ) - o.2.val + 1) (o.2.val - x.2.val)) with hρ
  have hsZ : (0 : ℤ) < s := by exact_mod_cast hs0
  have hmemQ : ∀ k x, x ∈ Q k ↔ ρ x ≤ ((K k * s : ℕ) : ℤ) := by
    intro k x
    simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and, hbox, Finset.mem_product,
      Finset.mem_Ico, hτ, hρ, Int.le_ediv_iff_mul_le hsZ, Int.ediv_lt_iff_lt_mul hsZ,
      Nat.cast_mul, neg_mul, max_le_iff]
    omega
  have ho1 : K 0 * s ≤ o.1.val ∧ o.1.val + K 0 * s ≤ n := by
    have := abs_le.1 ho.1
    omega
  have ho2 : K 0 * s ≤ o.2.val ∧ o.2.val + K 0 * s ≤ n := by
    have := abs_le.1 ho.2
    omega
  -- one gap
  have hstep : ∀ k, 1 ≤ k → k ≤ m → ∑ x ∈ Q k, f x ^ 2 ≤ 1 / 16 * ∑ x ∈ Q (k - 1), f x ^ 2 := by
    intro k hk1 hkm
    have hKk : K (k - 1) * s = K k * s + 8 * s := by
      have e : K (k - 1) = K k + 8 := by
        simp only [hK]
        omega
      rw [e, Nat.add_mul]
    set R : ℝ := 8 * s with hR
    have hR0 : 0 < R := by
      have : (0 : ℝ) < s := by exact_mod_cast hs0
      positivity
    set χ : Sq n → ℝ := fun x => sketch_clamp ((K (k - 1) * s : ℕ) : ℝ) R (ρ x) with hχ
    have hχ1 : ∀ x ∈ Q k, χ x = 1 := by
      intro x hx
      refine sketch_clamp_one hR0 ?_
      have h1 : (ρ x : ℝ) ≤ ((K k * s : ℕ) : ℝ) := by
        exact_mod_cast (hmemQ k x).1 hx
      rw [hKk, hR]
      push_cast at h1 ⊢
      linarith
    have hχ0 : ∀ x, ((K (k - 1) * s : ℕ) : ℤ) ≤ ρ x → χ x = 0 := by
      intro x hx
      exact sketch_clamp_zero hR0 (by exact_mod_cast hx)
    have hnear : ∀ x z, sketch_adj n x z ≠ 0 → |ρ x - ρ z| ≤ 1 := by
      intro x z h
      obtain ⟨h1, h2⟩ := sketch_adj_near h
      rw [abs_le] at h1 h2 ⊢
      simp only [hρ]
      omega
    have hlip : ∀ x z, sketch_adj n x z ≠ 0 → |χ x - χ z| ≤ 1 / R := by
      intro x z h
      exact sketch_clamp_lip hR0 (by exact_mod_cast hnear x z h)
    have hsupp : ∀ x z, sketch_adj n x z ≠ 0 → χ x ≠ χ z → x ∈ Q (k - 1) ∧ z ∈ Q (k - 1) := by
      intro x z h hne
      have h1 := abs_le.1 (hnear x z h)
      rw [hmemQ, hmemQ]
      by_contra hc
      apply hne
      rw [hχ0 x (by omega), hχ0 z (by omega)]
    have hbdry : ∀ x, χ x * (bdry ℝ n *ᵥ z) x = 0 := by
      intro x
      by_cases hx : x.1.val = 0 ∨ x.1.val + 1 = n ∨ x.2.val = 0 ∨ x.2.val + 1 = n
      · have h1 : ((K (k - 1) * s : ℕ) : ℤ) ≤ ρ x := by
          have h2 := hKle (k - 1)
          simp only [hρ, le_max_iff]
          omega
        rw [hχ0 x h1, zero_mul]
      · have h1 : ∀ e : Bd n, bdry ℝ n x e = 0 := by
          intro e
          simp only [bdry, Matrix.of_apply]
          rw [ite_eq_right]
          rintro (h | h | h | h)
          exacts [hx (Or.inl h.2.1), hx (Or.inr (Or.inl h.2.1)),
            hx (Or.inr (Or.inr (Or.inl h.2.1))), hx (Or.inr (Or.inr (Or.inr h.2.1)))]
        simp [Matrix.mulVec, dotProduct, h1]
    -- the cutoff test
    have hsymm : ∀ x z, dirKin ℝ n x z = dirKin ℝ n z x := by
      intro x z
      rw [sketch_dirKin, sketch_dirKin, sketch_adj_symm]
      simp only [eq_comm]
    have hcacc := sketch_cacc (dirKin ℝ n) hsymm χ f
    have hE : ∑ x, ∑ z, dirKin ℝ n x z * (χ x - χ z) ^ 2 * (f x * f z) =
        -∑ x, ∑ z, sketch_adj n x z * (χ x - χ z) ^ 2 * (f x * f z) := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      rw [sketch_dirKin]
      split_ifs with h
      · subst h
        ring
      · ring
    have htest : (χ * (χ * f)) ⬝ᵥ (dirKin ℝ n *ᵥ f) =
        ∑ x, (d + X x / Real.sqrt M) * (χ * f) x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 := congrFun hAf x
      have h2 : (chartPencil M d n X *ᵥ f) x =
          (dirKin ℝ n *ᵥ f) x - (d + X x / Real.sqrt M) * f x := by
        rw [chartPencil, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
        simp only [RCLike.ofReal_real_eq_id, id]
      have h3 : (dirKin ℝ n *ᵥ f) x =
          (bdry ℝ n *ᵥ z) x + (d + X x / Real.sqrt M) * f x := by linarith
      rw [h3]
      simp only [Pi.mul_apply]
      linear_combination (χ x * f x) * hbdry x
    have hform := sketch_form hF (χ * f)
    have hcomm := sketch_commutator χ f (Q (k - 1)) hlip hsupp
    have hkin : (χ * f) ⬝ᵥ (dirKin ℝ n *ᵥ (χ * f)) ≤
        4 * (1 / R) ^ 2 * ∑ x ∈ Q (k - 1), f x ^ 2 := by
      rw [hE, htest] at hcacc
      linarith
    -- Poincaré on the tiles
    have htile : ∀ c ∈ box k, ∑ x ∈ T c, f x ^ 2 ≤ (s : ℝ) ^ 2 * ∑ x ∈ T c,
        ((∑ w, sketch_right n x w * ((χ * f) w - (χ * f) x) ^ 2) +
          ∑ w, sketch_up n x w * ((χ * f) w - (χ * f) x) ^ 2) := by
      intro c hc
      have hc1 : c ∈ box 1 := by
        have : K k ≤ K 1 := by
          simp only [hK]
          omega
        simp only [hbox, Finset.mem_product, Finset.mem_Ico] at hc ⊢
        omega
      have hcoord : ∀ (a : ℤ) (oc : ℕ), -(K 1 : ℤ) ≤ a → a < K 1 → K 0 * s ≤ oc →
          oc + K 0 * s ≤ n → ∃ p : ℕ, p + s ≤ n ∧ (p : ℤ) = oc + a * s := by
        intro a oc h1 h2 h3 h4
        have h5 : -(K 1 : ℤ) * s ≤ a * s := mul_le_mul_of_nonneg_right h1 hsZ.le
        have h6 : (a + 1) * s ≤ (K 1 : ℤ) * s :=
          mul_le_mul_of_nonneg_right (by omega) hsZ.le
        have h7 : ((K 1 * s : ℕ) : ℤ) ≤ ((K 0 * s : ℕ) : ℤ) := by exact_mod_cast hKle 1
        push_cast at h7
        rw [neg_mul] at h5
        rw [add_mul, one_mul] at h6
        have h8 : ((K 0 * s : ℕ) : ℤ) ≤ oc := by exact_mod_cast h3
        have h9 : ((oc + K 0 * s : ℕ) : ℤ) ≤ n := by exact_mod_cast h4
        push_cast at h8 h9
        refine ⟨((oc : ℤ) + a * s).toNat, ?_, ?_⟩
        · omega
        · omega
      have hc' := hc1
      simp only [hbox, Finset.mem_product, Finset.mem_Ico] at hc'
      obtain ⟨p, hp, hpe⟩ := hcoord c.1 o.1.val hc'.1.1 hc'.1.2 ho1.1 ho1.2
      obtain ⟨q, hq, hqe⟩ := hcoord c.2 o.2.val hc'.2.1 hc'.2.2 ho2.1 ho2.2
      have hmemT : ∀ x, x ∈ T c ↔
          (p ≤ x.1.val ∧ x.1.val < p + s) ∧ (q ≤ x.2.val ∧ x.2.val < q + s) := by
        intro x
        have key : ∀ (y a : ℤ), y / (s : ℤ) = a ↔ a * s ≤ y ∧ y < a * s + s := by
          intro y a
          have h1 := Int.le_ediv_iff_mul_le (a := a) (b := y) hsZ
          have h2 := Int.ediv_lt_iff_lt_mul (a := y) (b := a + 1) hsZ
          rw [add_mul, one_mul] at h2
          omega
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, hτ, Prod.ext_iff, key]
        omega
      have h1χ : ∀ x ∈ T c, (χ * f) x = f x := by
        intro x hx
        have hxQ : x ∈ Q k := by
          simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and, hx]
          exact hc
        rw [Pi.mul_apply, hχ1 x hxQ, one_mul]
      have h0 : ∑ x ∈ T c, (χ * f) x = 0 := by
        rw [Finset.sum_congr rfl h1χ]
        exact hΦz c hc1
      have := sketch_tile hp hq (χ * f) (T c) hmemT h0
      rwa [Finset.sum_congr rfl fun x hx => by rw [h1χ x hx]] at this
    have hsplit : ∀ F : Sq n → ℝ, ∑ x ∈ Q k, F x = ∑ c ∈ box k, ∑ x ∈ T c, F x := by
      intro F
      rw [← Finset.sum_fiberwise_of_maps_to (s := Q k) (t := box k) (g := τ)
        (fun x hx => (Finset.mem_filter.1 hx).2)]
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [hQ, hT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
    have hsum : ∑ x ∈ Q k, f x ^ 2 ≤
        (s : ℝ) ^ 2 * ((χ * f) ⬝ᵥ (dirKin ℝ n *ᵥ (χ * f))) := by
      rw [hsplit]
      refine (Finset.sum_le_sum htile).trans ?_
      rw [← Finset.mul_sum, ← hsplit]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine le_trans ?_ (sketch_energy (χ * f))
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => ?_
      refine add_nonneg ?_ ?_
      · exact Finset.sum_nonneg fun w _ => mul_nonneg (sketch_right_nonneg x w) (sq_nonneg _)
      · exact Finset.sum_nonneg fun w _ => mul_nonneg (sketch_up_nonneg x w) (sq_nonneg _)
    refine (hsum.trans (mul_le_mul_of_nonneg_left hkin (sq_nonneg _))).trans (le_of_eq ?_)
    have : (s : ℝ) ≠ 0 := by
      have : (0 : ℝ) < s := by exact_mod_cast hs0
      exact this.ne'
    rw [hR]
    field_simp
    ring
  have hiter : ∀ k, k ≤ m → ∑ x ∈ Q k, f x ^ 2 ≤ (1 / 16) ^ k * ∑ x ∈ Q 0, f x ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      refine (hstep (k + 1) (by omega) hk).trans ?_
      rw [Nat.add_sub_cancel, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
  have hD : ∀ x, InCenter o x → x ∈ Q m := by
    intro x hx
    rw [hmemQ]
    have e : K m = N := by simp only [hK, Nat.sub_self, mul_zero, add_zero]
    rw [e]
    obtain ⟨h1, h2⟩ := hx
    have h3 : ((n / 8 : ℕ) : ℤ) < ((N * s : ℕ) : ℤ) := by exact_mod_cast hNgt
    rcases abs_cases ((x.1.val : ℤ) - o.1.val) with a | a <;>
      rcases abs_cases ((x.2.val : ℤ) - o.2.val) with b | b <;>
      (simp only [hρ, max_le_iff]; omega)
  have hfnorm : vlen f ≤ 2 * C * n ^ 2 * vlen z := by
    have h1 := (hG (bdry ℝ n *ᵥ z)).trans
      (mul_le_mul_of_nonneg_left (sketch_bdry n z) (by positivity))
    rw [← hf] at h1
    linarith
  have hout : ∑ x, (centerCols o G *ᵥ z) x ^ 2 ≤ ∑ x ∈ Q m, f x ^ 2 := by
    have e : ∀ x, (centerCols o G *ᵥ z) x = if InCenter o x then f x else 0 := by
      intro x
      rw [hf, Matrix.mulVec_mulVec]
      simp only [centerCols, Matrix.mulVec, dotProduct, Matrix.of_apply]
      split_ifs <;> simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (InCenter o)]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ InCenter o x),
        (centerCols o G *ᵥ z) x ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [e, ite_eq_right (Finset.mem_filter.1 hx).2]
      ring
    rw [h2, add_zero]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => hD x (Finset.mem_filter.1 hx).2)
        fun _ _ _ => sq_nonneg _)
    rw [e, ite_eq_left (Finset.mem_filter.1 hx).2]
  have hz0 := sketch_vlen_nonneg z
  refine sketch_vlen_le _ (by positivity) (hout.trans ((hiter m le_rfl).trans ?_))
  have h1 : ∑ x ∈ Q 0, f x ^ 2 ≤ (2 * C * n ^ 2 * vlen z) ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _).trans ?_
    rw [← sketch_vlen_sq]
    exact pow_le_pow_left₀ (sketch_vlen_nonneg _) hfnorm 2
  have h2 : ((1 : ℝ) / 16) ^ m ≤ ((1 / 2) ^ m) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  refine (mul_le_mul h2 h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    (le_of_eq ?_)
  ring

/-! ### Gaussian images -/

/-- A matrix with orthonormal rows maps a standard Gaussian vector to a standard Gaussian vector. -/
private lemma sketch_gauss_map {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (hA : A * Aᵀ = 1) :
    (stdGauss ι).map (fun x => A *ᵥ x) = stdGauss κ := by
  have hm : Measurable fun x : ι → ℝ => A *ᵥ x :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  refine (MeasurableEquiv.toLp 2 (κ → ℝ)).map_measurableEquiv_injective ?_
  rw [Measure.map_map (MeasurableEquiv.toLp 2 (κ → ℝ)).measurable hm]
  have h1 : (stdGauss κ).map (MeasurableEquiv.toLp 2 (κ → ℝ)) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ) := by
    rw [MeasurableEquiv.coe_toLp]
    exact ProbabilityTheory.map_pi_eq_stdGaussian
  rw [h1]
  have : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have hm' : Measurable ((MeasurableEquiv.toLp 2 (κ → ℝ)) ∘ fun x : ι → ℝ => A *ᵥ x) :=
    (MeasurableEquiv.measurable _).comp hm
  have : IsProbabilityMeasure
      ((stdGauss ι).map ((MeasurableEquiv.toLp 2 (κ → ℝ)) ∘ fun x : ι → ℝ => A *ᵥ x)) :=
    (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable).2 this
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [ProbabilityTheory.charFun_stdGaussian, charFun_apply,
    integral_map hm'.aemeasurable (by fun_prop)]
  have e : ∀ x : ι → ℝ,
      inner ℝ (((MeasurableEquiv.toLp 2 (κ → ℝ)) ∘ fun x : ι → ℝ => A *ᵥ x) x) t =
      inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ ι) (WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp)) := by
    intro x
    change inner ℝ (WithLp.toLp 2 (A *ᵥ x)) (WithLp.toLp 2 t.ofLp) = _
    rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp only [e]
  have h2 := ProbabilityTheory.charFun_stdGaussian
    (WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp) : EuclideanSpace ℝ ι)
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)] at h2
  unfold stdGauss
  rw [h2]
  have h3 : ‖(WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp) : EuclideanSpace ℝ ι)‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have h4 : (Aᵀ *ᵥ t.ofLp) ⬝ᵥ (Aᵀ *ᵥ t.ofLp) = t.ofLp ⬝ᵥ t.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hA,
        Matrix.one_mulVec]
    simpa only [dotProduct, sq] using h4
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, h3]

/-- The standard Gaussian law of one coordinate has density at most `1 / 2`. -/
private lemma sketch_one (s : ℝ) :
    stdGauss (Fin 1) {y | |y 0| ≤ s} ≤ ENNReal.ofReal s := by
  have h := measurePreserving_eval (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1) 0
  have e : {y : Fin 1 → ℝ | |y 0| ≤ s} = Function.eval 0 ⁻¹' Set.Icc (-s) s := by
    ext y
    simp [abs_le]
  unfold stdGauss
  rw [e, h.measure_preimage measurableSet_Icc.nullMeasurableSet,
    ProbabilityTheory.gaussianReal_apply 0 one_ne_zero]
  have hp : ∀ x, ProbabilityTheory.gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := by
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [NNReal.coe_one]
      linarith [Real.two_le_pi]
    have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
      exact neg_nonpos.2 (sq_nonneg _)
    rw [ProbabilityTheory.gaussianPDFReal_def]
    refine (mul_le_mul (inv_anti₀ two_pos h1) h2 (Real.exp_pos _).le (by norm_num)).trans
      (le_of_eq (by norm_num))
  refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal (1 / 2)) measurable_const
    fun x _ => hp x).trans ?_
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  exact le_of_eq (congrArg _ (by ring))

/-- Probability that some combination of the columns with coefficient one at `j` is small. -/
private lemma sketch_col {r : ℕ} (j : Fin r) (s B : ℝ) :
    stdGauss (Fin r × Fin r) {W | ∃ c ∈ {c : Fin r → ℝ | c j = 1 ∧ ∀ i, |c i| ≤ B},
      vlen ((Matrix.of fun i k => W (i, k)) *ᵥ c) ≤ s} ≤ ENNReal.ofReal s := by
  set K : Set (Fin r → ℝ) := {c | c j = 1 ∧ ∀ i, |c i| ≤ B} with hK
  have hKc : IsCompact K := by
    have e : K = (Set.univ.pi fun _ => Set.Icc (-B) B) ∩ {c | c j = 1} := by
      ext c
      simp only [hK, abs_le, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc]
      exact and_comm
    rw [e]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (continuous_apply j) continuous_const)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set E := {W : Fin r × Fin r → ℝ | ∃ c ∈ K, vlen ((Matrix.of fun i k => W (i, k)) *ᵥ c) ≤ s}
    with hEdef
  have hE : IsClosed E := by
    have h : E = Prod.snd '' {p : K × (Fin r × Fin r → ℝ) |
        vlen ((Matrix.of fun i k => p.2 (i, k)) *ᵥ (p.1 : Fin r → ℝ)) ≤ s} := by
      ext W
      constructor
      · rintro ⟨c, hc, h⟩
        exact ⟨(⟨c, hc⟩, W), h, rfl⟩
      · rintro ⟨⟨c, W'⟩, h, rfl⟩
        exact ⟨c, c.property, h⟩
    rw [h]
    refine isClosedMap_snd_of_compactSpace _ (isClosed_le ?_ continuous_const)
    have h2 : Continuous fun p : K × (Fin r × Fin r → ℝ) =>
        Real.sqrt (∑ i, ‖∑ k, p.2 (i, k) * (p.1 : Fin r → ℝ) k‖ ^ 2) := by
      refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        (Continuous.norm (continuous_finsetSum _ fun k _ => ?_)).pow 2)
      exact ((continuous_apply (i, k)).comp continuous_snd).mul
        ((continuous_apply k).comp (continuous_subtypeVal.comp continuous_fst))
    exact h2
  set p : Fin r × Fin r → Prop := fun q => q.2 ≠ j with hp
  have hmp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin r × Fin r => ProbabilityTheory.gaussianReal 0 1) p
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin r × Fin r => ℝ) p with he
  have h1 : stdGauss (Fin r × Fin r) E =
      ((Measure.pi fun _ : Subtype p => ProbabilityTheory.gaussianReal 0 1).prod
        (Measure.pi fun _ : {q // ¬ p q} => ProbabilityTheory.gaussianReal 0 1))
        (e.symm ⁻¹' E) := by
    rw [← hmp.measure_preimage_equiv, ← Set.preimage_comp, MeasurableEquiv.symm_comp_self,
      Set.preimage_id]
    rfl
  rw [h1]
  refine (Measure.prod_apply_le (hE.measurableSet.preimage e.symm.measurable)).trans ?_
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal s) fun ω => ?_) (by simp)
  obtain ⟨ν, hν1, hν⟩ : ∃ ν : Fin r → ℝ, ∑ i, ν i ^ 2 = 1 ∧
      ∀ k (hk : k ≠ j), ∑ i, ν i * ω ⟨(i, k), hk⟩ = 0 := by
    set Ψ : (Fin r → ℝ) →ₗ[ℝ] ({k : Fin r // k ≠ j} → ℝ) :=
      LinearMap.pi fun k => ∑ i, (ω ⟨(i, k.val), k.property⟩) • LinearMap.proj i with hΨ
    have h2 : LinearMap.ker Ψ ≠ ⊥ := by
      refine LinearMap.ker_ne_bot_of_finrank_lt ?_
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
      exact Fintype.card_subtype_lt (x := j) (by simp)
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h2
    have hpos : 0 < vlen v := by
      rcases (sketch_vlen_nonneg v).eq_or_lt with h | h
      · exact absurd (sketch_vlen_eq_zero v h.symm) hv0
      · exact h
    refine ⟨(vlen v)⁻¹ • v, ?_, fun k hk => ?_⟩
    · rw [← sketch_vlen_sq, sketch_vlen_smul, abs_of_pos (inv_pos.2 hpos),
        inv_mul_cancel₀ hpos.ne', one_pow]
    · have h3 := congrFun (LinearMap.mem_ker.1 hv) ⟨k, hk⟩
      have h4 : ∑ i, v i * ω ⟨(i, k), hk⟩ = 0 := by
        simpa [hΨ, LinearMap.sum_apply, mul_comm] using h3
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h4, mul_zero]
  have hq : ∀ i : Fin r, ¬ p (i, j) := fun i h => h rfl
  let eqv : Fin r ≃ {q : Fin r × Fin r // ¬ p q} :=
    { toFun := fun i => ⟨(i, j), hq i⟩
      invFun := fun q => q.val.1
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext rfl (not_not.1 q.property).symm) }
  set A : Matrix (Fin 1) {q : Fin r × Fin r // ¬ p q} ℝ := Matrix.of fun _ q => ν q.val.1 with hAd
  have hA : A * Aᵀ = 1 := by
    ext a b
    rw [Subsingleton.elim b a, Matrix.one_apply_eq, Matrix.mul_apply, ← Equiv.sum_comp eqv]
    simp only [hAd, Matrix.transpose_apply, Matrix.of_apply, ← sq]
    exact hν1
  have hm : Measurable fun g : {q : Fin r × Fin r // ¬ p q} → ℝ => A *ᵥ g :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hsub : Prod.mk ω ⁻¹' (e.symm ⁻¹' E) ⊆ (fun g => A *ᵥ g) ⁻¹' {y | |y 0| ≤ s} := by
    intro g hg
    obtain ⟨c, ⟨hcj, -⟩, hc⟩ := hg
    set W := e.symm (ω, g) with hW
    have hW1 : ∀ (i k : Fin r) (hk : k ≠ j), W (i, k) = ω ⟨(i, k), hk⟩ := by
      intro i k hk
      rw [hW, he]
      exact dite_eq_left hk
    have hW2 : ∀ i : Fin r, W (i, j) = g (eqv i) := by
      intro i
      rw [hW, he]
      exact dite_eq_right (hq i)
    have h2 : ∑ i, ν i * ((Matrix.of fun i k => W (i, k)) *ᵥ c) i = (A *ᵥ g) 0 := by
      have h3 : ∀ k, ∑ i, ν i * W (i, k) = if k = j then (A *ᵥ g) 0 else 0 := by
        intro k
        split_ifs with hk
        · subst hk
          have h4 : (A *ᵥ g) 0 = ∑ i, ν i * g (eqv i) :=
            (Equiv.sum_comp eqv fun q => ν q.val.1 * g q).symm
          rw [h4]
          exact Finset.sum_congr rfl fun i _ => by rw [hW2]
        · rw [← hν k hk]
          exact Finset.sum_congr rfl fun i _ => by rw [hW1 i k hk]
      calc ∑ i, ν i * ((Matrix.of fun i k => W (i, k)) *ᵥ c) i
          = ∑ k, c k * ∑ i, ν i * W (i, k) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
        _ = (A *ᵥ g) 0 := by
            simp only [h3, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hcj,
              one_mul]
    have h5 : ∀ u v : Fin r → ℝ, |∑ i, u i * v i| ≤ vlen u * vlen v := by
      intro u v
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg (sketch_vlen_nonneg _) (sketch_vlen_nonneg _))
      rw [mul_pow, sketch_vlen_sq, sketch_vlen_sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h6 : vlen ν = 1 := by
      have : vlen ν ^ 2 = 1 := by rw [sketch_vlen_sq, hν1]
      exact (pow_eq_one_iff_of_nonneg (sketch_vlen_nonneg _) two_ne_zero).1 this
    change |(A *ᵥ g) 0| ≤ s
    rw [← h2]
    refine (h5 _ _).trans ?_
    rw [h6, one_mul]
    exact hc
  refine (measure_mono hsub).trans ((Measure.le_map_apply hm.aemeasurable _).trans ?_)
  have hmap := sketch_gauss_map A hA
  unfold stdGauss at hmap
  rw [hmap]
  exact sketch_one s

/-- The least singular value of a square Gaussian matrix, proof of (29.3) [eq:P28]. -/
theorem gauss_smallBall : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (t : ℝ), 0 < r → 0 ≤ t →
    stdGauss (Fin r × Fin r) {W | ∃ z : Fin r → ℝ, vlen z = 1 ∧
      vlen ((Matrix.of fun i j => W (i, j)) *ᵥ z) ≤ t} ≤
        ENNReal.ofReal (C * (r : ℝ) ^ (3 / 2 : ℝ) * t) := by
  refine ⟨1, one_pos, fun r t hr ht => ?_⟩
  set s := Real.sqrt r * t with hs
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hsub : {W : Fin r × Fin r → ℝ | ∃ z : Fin r → ℝ, vlen z = 1 ∧
      vlen ((Matrix.of fun i j => W (i, j)) *ᵥ z) ≤ t} ⊆
      ⋃ j : Fin r, {W | ∃ c ∈ {c : Fin r → ℝ | c j = 1 ∧ ∀ i, |c i| ≤ Real.sqrt r},
        vlen ((Matrix.of fun i k => W (i, k)) *ᵥ c) ≤ s} := by
    rintro W ⟨z, hz, hW⟩
    have hsum : ∑ i, z i ^ 2 = 1 := by rw [← sketch_vlen_sq, hz, one_pow]
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 1 / (r : ℝ) ≤ z j ^ 2 := by
      refine Finset.exists_le_of_sum_le Finset.univ_nonempty (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
      exact mul_one_div_cancel hr'.ne'
    have hzj : z j ≠ 0 := by
      intro h
      rw [h, zero_pow two_ne_zero] at hj
      exact absurd hj (not_le.2 (one_div_pos.2 hr'))
    have hinv : |z j|⁻¹ ≤ Real.sqrt r := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_pow, sq_abs]
      refine inv_le_of_inv_le₀ hr' ?_
      rwa [← one_div]
    refine Set.mem_iUnion.2 ⟨j, (z j)⁻¹ • z, ⟨?_, fun i => ?_⟩, ?_⟩
    · exact inv_mul_cancel₀ hzj
    · have h1 : |z i| ≤ 1 := by
        refine (sq_le_one_iff_abs_le_one _).1 (hsum ▸ ?_)
        exact Finset.single_le_sum (f := fun i => z i ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
      exact (mul_le_of_le_one_right (inv_nonneg.2 (abs_nonneg _)) h1).trans hinv
    · rw [Matrix.mulVec_smul, sketch_vlen_smul, abs_inv, hs]
      exact mul_le_mul hinv hW (sketch_vlen_nonneg _) (Real.sqrt_nonneg _)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun j _ => sketch_col j s (Real.sqrt r)).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg _ ?_)
  rw [hs, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr', Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  ring

/-- The norm of a Gaussian matrix by its Hilbert–Schmidt norm, proof of (29.3) [eq:P28]. -/
theorem gauss_opLe {n r : ℕ} {t : ℝ} (ht : 0 < t) :
    stdGauss (Bd n × Fin r) {Y | ¬ OpLe (sketchMat Y) t} ≤
      ENNReal.ofReal (4 * n * r / t ^ 2) := by
  have hsq : ∀ i : Bd n × Fin r,
      ∫⁻ Y, ENNReal.ofReal (Y i ^ 2) ∂stdGauss (Bd n × Fin r) = 1 := by
    intro i
    have h := measurePreserving_eval
      (fun _ : Bd n × Fin r => ProbabilityTheory.gaussianReal 0 1) i
    unfold stdGauss
    refine (h.lintegral_comp (f := fun x => ENNReal.ofReal (x ^ 2)) (by fun_prop)).trans ?_
    have hi : Integrable (fun x : ℝ => x ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    have h1 := ProbabilityTheory.variance_of_integral_eq_zero (X := id)
      (μ := ProbabilityTheory.gaussianReal 0 1) aemeasurable_id
      ProbabilityTheory.integral_id_gaussianReal
    rw [ProbabilityTheory.variance_id_gaussianReal] at h1
    simp only [id, NNReal.coe_one] at h1
    rw [← h1, ENNReal.ofReal_one]
  have hsub : {Y : Bd n × Fin r → ℝ | ¬ OpLe (sketchMat Y) t} ⊆
      {Y | ENNReal.ofReal (t ^ 2) ≤ ∑ i, ENNReal.ofReal (Y i ^ 2)} := by
    intro Y hY
    rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_not_ge fun h => hY ?_))
    refine sketch_opLe_hs _ ht.le ?_
    rwa [Fintype.sum_prod_type] at h
  have hmarkov := mul_meas_ge_le_lintegral (μ := stdGauss (Bd n × Fin r))
    (f := fun Y => ∑ i, ENNReal.ofReal (Y i ^ 2)) (by fun_prop) (ENNReal.ofReal (t ^ 2))
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)] at hmarkov
  simp only [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hmarkov
  have hcard : Fintype.card (Bd n × Fin r) = 4 * n * r := by simp
  rw [hcard] at hmarkov
  refine (measure_mono hsub).trans ?_
  have ht2 : 0 < t ^ 2 := by positivity
  rw [ENNReal.ofReal_div_of_pos ht2,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ht2).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine hmarkov.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast]
  push_cast
  ring_nf

/-! ### The sketch test (29.3) [eq:P28] -/

/-- An isometry whose range contains the orthogonal complement of a given subspace. -/
private lemma sketch_frame {ι : Type*} [Fintype ι] (S : Submodule ℝ (ι → ℝ)) {r : ℕ}
    (hr : r ≤ Fintype.card ι) (hS : Fintype.card ι ≤ Module.finrank ℝ S + r) :
    ∃ V : Matrix ι (Fin r) ℝ, Vᵀ * V = 1 ∧ ∀ w : ι → ℝ, Vᵀ *ᵥ w = 0 → w ∈ S := by
  set e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv 2 ℝ (ι → ℝ) with he
  set S' : Submodule ℝ (EuclideanSpace ℝ ι) := S.comap e.toLinearMap with hS'
  have hfin : Module.finrank ℝ S' = Module.finrank ℝ S := by
    have h : S' = S.map e.symm.toLinearMap := Submodule.comap_equiv_eq_map_symm e S
    rw [h]
    exact LinearEquiv.finrank_map_eq e.symm S
  set p := Fintype.card ι - r with hp
  have hpS : p ≤ Module.finrank ℝ S' := by omega
  let u : Fin p → EuclideanSpace ℝ ι := fun i => (stdOrthonormalBasis ℝ S' (Fin.castLE hpS i) : S')
  have hu : Orthonormal ℝ u :=
    ((stdOrthonormalBasis ℝ S').orthonormal.comp _ (Fin.castLE_injective hpS)).comp_linearIsometry
      S'.subtypeₗᵢ
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card (Fin p ⊕ Fin r) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  let v : Fin p ⊕ Fin r → EuclideanSpace ℝ ι := Sum.elim u 0
  have hv : Orthonormal ℝ ((Set.range (Sum.inl : Fin p → Fin p ⊕ Fin r)).domRestrict v) := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    have h := orthonormal_iff_ite.1 hu a b
    simpa [v, Set.domRestrict_apply, Subtype.ext_iff] using h
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  refine ⟨Matrix.of fun i j => b (Sum.inr j) i, ?_, fun w hw => ?_⟩
  · ext j k
    have h := orthonormal_iff_ite.1 b.orthonormal (Sum.inr j) (Sum.inr k)
    rw [PiLp.inner_apply] at h
    simp only [Sum.inr.injEq, RCLike.inner_apply, conj_trivial] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · have h1 : ∀ j, inner ℝ (b (Sum.inr j)) (WithLp.toLp 2 w) = 0 := by
      intro j
      have h := congrFun hw j
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Pi.zero_apply] at h
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 := b.sum_repr' (WithLp.toLp 2 w)
    rw [Fintype.sum_sum_type] at h2
    simp only [h1, zero_smul, Finset.sum_const_zero, add_zero] at h2
    have h3 : WithLp.toLp 2 w ∈ S' := by
      rw [← h2]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      rw [hb (Sum.inl i) ⟨i, rfl⟩]
      exact (stdOrthonormalBasis ℝ S' (Fin.castLE hpS i)).property
    exact h3

/-- The sketch test (29.3) [eq:P28] fails with probability `O(exp (-a u))` at every field with the
form bound; by integration the same holds for the joint law. -/
theorem sketch_prob (a₀ : ℝ) (ha : 1 < a₀) : ∃ Cr₀ : ℝ, 0 < Cr₀ ∧ ∀ Cr B : ℝ, Cr₀ ≤ Cr → 0 ≤ B →
    ∃ Cp u₀ : ℝ, ∀ (u M d : ℝ) (N n r : ℕ), ChartPar B Cr u₀ u M d N n r →
    ∀ (o : Sq n) (X : Sq n → ℝ), IsCenter o → FormLe M d n (cvec X) (1 / 2) →
    stdGauss (Bd n × Fin r) {Y | ¬ SketchOK (2 * Real.exp (2 * accA a₀ * u))
        (Real.exp (-(5 * accA a₀ * u))) (centerCols o (chartPencil M d n X)⁻¹) (sketchMat Y)} ≤
      ENNReal.ofReal (Cp * Real.exp (-(accA a₀ * u))) := by
  obtain ⟨C, C', hC, hdec⟩ := centerCols_decay
  obtain ⟨Cb, hCb, hsb⟩ := gauss_smallBall
  have ha' : 10100 < accA a₀ := by
    unfold accA
    linarith
  set a := accA a₀
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Ca := (10 * a + 14) / Real.log 2 with hCa
  have hCa0 : 0 < Ca := div_pos (by linarith) hl2
  refine ⟨C' * (Ca + 1) ^ 3 + 1, by positivity, fun Cr B hCr hB => ?_⟩
  have hCr1 : 1 ≤ Cr := le_trans (le_add_of_nonneg_left (by positivity)) hCr
  refine ⟨960 * (Cr + 1) + 720 * Cb * (Cr + 1) ^ 2, max 1 (1600 * C),
    fun u M d N n r hP o X ho hF => ?_⟩
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hP.large
  have huC : 1600 * C ≤ u := le_trans (le_max_right _ _) hP.large
  have hu0 : 0 < u := by linarith
  have hM : 0 < M := lt_of_lt_of_le one_pos hP.one_le
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ u ^ (1200000 * B) := Real.one_le_rpow hu1 (by positivity)
    exact_mod_cast h1.trans hP.fine
  have hn : 32 ≤ n := le_trans (by omega) hP.size_ge
  have hsqrt : Real.sqrt M ≤ Real.exp (13 / 2 * u) := by
    have h1 : M ≤ Real.exp (13 * u) := (Real.log_le_iff_le_exp hM).1 hP.log_le
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    exact h1.trans (le_of_eq (congrArg _ (by push_cast; ring)))
  have hnR : (n : ℝ) ≤ 40 * Real.exp (13 / 2 * u) := by
    have h1 : (N : ℝ) ≤ Real.sqrt M := by
      have h2 : u ^ (-(24 * B)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
      have h3 : (N : ℝ) ≤ Real.sqrt M * u ^ (-(24 * B)) := by
        have h4 := Nat.floor_le
          (mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_nonneg hu0.le (-(24 * B))))
        rwa [← hP.side] at h4
      exact h3.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) h2)
    have h5 : (n : ℝ) ≤ 32 * N + 8 := by exact_mod_cast hP.size_le
    have h6 : 1 ≤ Real.exp (13 / 2 * u) := Real.one_le_exp (by positivity)
    linarith
  have hr1 : r ≤ ⌈Cr * u ^ 3⌉₊ := hP.rank ▸ min_le_left _ _
  have hr4 : r ≤ 4 * n := hP.rank ▸ min_le_right _ _
  have hCru : 0 < Cr * u ^ 3 := mul_pos (by linarith) (pow_pos hu0 _)
  have hr0 : 0 < r := by
    have h1 : 0 < ⌈Cr * u ^ 3⌉₊ := Nat.ceil_pos.2 hCru
    have h2 := hP.rank
    omega
  have hru : (r : ℝ) ≤ (Cr + 1) * u ^ 3 := by
    have h1 : (r : ℝ) ≤ ⌈Cr * u ^ 3⌉₊ := by exact_mod_cast hr1
    have h2 := Nat.ceil_lt_add_one hCru.le
    have h3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
    linarith [show (Cr + 1) * u ^ 3 = Cr * u ^ 3 + u ^ 3 by ring]
  -- the number of gaps and the frame
  set m := ⌈Ca * u⌉₊ with hm
  have hm0 : 0 < m := Nat.ceil_pos.2 (mul_pos hCa0 hu0)
  have hmu : (m : ℝ) ≤ (Ca + 1) * u := by
    have h1 := Nat.ceil_lt_add_one (mul_pos hCa0 hu0).le
    rw [← hm] at h1
    linarith [show (Ca + 1) * u = Ca * u + u by ring]
  obtain ⟨S, hS, hSf⟩ := hdec n m M d X o hM hm0 ho hF
  have hcod : C' * m ^ 3 ≤ ⌈Cr * u ^ 3⌉₊ := by
    have h1 : ((C' * m ^ 3 : ℕ) : ℝ) ≤ Cr * u ^ 3 := by
      push_cast
      calc (C' : ℝ) * (m : ℝ) ^ 3 ≤ C' * ((Ca + 1) * u) ^ 3 := by gcongr
        _ = (C' * (Ca + 1) ^ 3) * u ^ 3 := by ring
        _ ≤ Cr * u ^ 3 := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu0.le _)
            linarith
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hcard : Fintype.card (Bd n) = 4 * n := by simp
  have hrS : Fintype.card (Bd n) ≤ Module.finrank ℝ S + r := by
    have h2 := hP.rank
    omega
  obtain ⟨V, hV, hVS⟩ := sketch_frame S (hcard ▸ hr4) hrS
  set b := Real.exp (-(2 * a * u)) with hb
  set t := Real.exp (2 * a * u) with ht
  set Am : Matrix (Fin r × Fin r) (Bd n × Fin r) ℝ :=
    Matrix.of fun q p => if p.2 = q.2 then V p.1 q.1 else 0 with hAmd
  have hAm : Am * Amᵀ = 1 := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    have h1 : ∑ e, V e i * V e i' = if i = i' then 1 else 0 := by
      have h := congrFun (congrFun hV i) i'
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    rw [Fintype.sum_prod_type] at h1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hAmd, Matrix.of_apply,
      Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hj : j = j'
    · subst hj
      simp only [ite_true, and_true]
      exact h1
    · simp [hj]
  have hAY : ∀ Y : Bd n × Fin r → ℝ,
      (Matrix.of fun i j => (Am *ᵥ Y) (i, j)) = Vᵀ * sketchMat Y := by
    intro Y
    ext i j
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, hAmd, Matrix.mul_apply,
      Matrix.transpose_apply, sketchMat, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set SB := {W : Fin r × Fin r → ℝ | ∃ z : Fin r → ℝ, vlen z = 1 ∧
    vlen ((Matrix.of fun i j => W (i, j)) *ᵥ z) ≤ b} with hSB
  -- the error
  have hnum : C * (n : ℝ) ^ 2 * (1 / 2) ^ m * (1 + t * t) ≤ Real.exp (-(5 * a * u)) := by
    have h1 : ((1 : ℝ) / 2) ^ m ≤ Real.exp (-((10 * a + 14) * u)) := by
      have e : ((1 : ℝ) / 2) ^ m = Real.exp (-(m * Real.log 2)) := by
        rw [← mul_neg, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
      rw [e]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h2 : Ca * u ≤ m := Nat.le_ceil _
      calc (10 * a + 14) * u = Ca * u * Real.log 2 := by
            rw [hCa]
            field_simp
        _ ≤ m * Real.log 2 := mul_le_mul_of_nonneg_right h2 hl2.le
    have h3 : (n : ℝ) ^ 2 ≤ 1600 * Real.exp (13 * u) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg n) hnR 2
      rw [mul_pow, ← Real.exp_natCast_mul] at h
      refine h.trans (le_of_eq ?_)
      norm_num
      ring_nf
    have h4 : 1600 * C ≤ Real.exp u := huC.trans (by linarith [Real.add_one_le_exp u])
    have h5 : C * (n : ℝ) ^ 2 * (1 / 2) ^ m ≤ Real.exp (-(10 * a * u)) := by
      calc C * (n : ℝ) ^ 2 * (1 / 2) ^ m
          ≤ C * (1600 * Real.exp (13 * u)) * Real.exp (-((10 * a + 14) * u)) := by gcongr
        _ = (1600 * C) * (Real.exp (13 * u) * Real.exp (-((10 * a + 14) * u))) := by ring
        _ ≤ Real.exp u * (Real.exp (13 * u) * Real.exp (-((10 * a + 14) * u))) := by gcongr
        _ = Real.exp (-(10 * a * u)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
    have h6 : 1 + t * t ≤ Real.exp (5 * a * u) := by
      have h7 : t * t = Real.exp (4 * a * u) := by
        rw [ht, ← Real.exp_add]
        ring_nf
      have h8 : 2 ≤ Real.exp (a * u) := by
        have : 1 ≤ a * u := by nlinarith
        linarith [Real.add_one_le_exp (a * u)]
      have h9 : 1 ≤ Real.exp (4 * a * u) :=
        Real.one_le_exp (mul_nonneg (by linarith) hu0.le)
      have h10 : Real.exp (5 * a * u) = Real.exp (a * u) * Real.exp (4 * a * u) := by
        rw [← Real.exp_add]
        ring_nf
      rw [h7, h10]
      nlinarith
    have ht0 : 0 ≤ t * t := mul_self_nonneg _
    refine (mul_le_mul h5 h6 (by linarith) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    ring_nf
  have hsub : {Y : Bd n × Fin r → ℝ | ¬ SketchOK (2 * t) (Real.exp (-(5 * a * u)))
        (centerCols o (chartPencil M d n X)⁻¹) (sketchMat Y)} ⊆
      {Y | ¬ OpLe (sketchMat Y) t} ∪ (fun Y => Am *ᵥ Y) ⁻¹' SB := by
    intro Y hY
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨hYop, hYSB⟩ := hcon
    rw [Set.mem_ofPred_eq, not_not] at hYop
    apply hY
    set W := Vᵀ * sketchMat Y with hW
    have hlow : ∀ z : Fin r → ℝ, b * vlen z ≤ vlen (W *ᵥ z) := by
      intro z
      rcases (sketch_vlen_nonneg z).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact sketch_vlen_nonneg _
      · by_contra hlt
        push Not at hlt
        apply hYSB
        refine ⟨(vlen z)⁻¹ • z, ?_, ?_⟩
        · rw [sketch_vlen_smul, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
        · rw [hAY, ← hW, Matrix.mulVec_smul, sketch_vlen_smul, abs_of_pos (inv_pos.2 h0),
            inv_mul_le_iff₀ h0, mul_comm]
          exact hlt.le
    have hdet : IsUnit W.det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      obtain ⟨z, hz, hWz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have h1 := hlow z
      rw [hWz, sketch_vlen_zero] at h1
      have h2 : vlen z = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)) (sketch_vlen_nonneg _)
      exact hz (sketch_vlen_eq_zero _ h2)
    have hWinv : OpLe W⁻¹ t := by
      intro v
      have h1 := hlow (W⁻¹ *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * a * u)).le
      have h3 : t * b = 1 := by rw [ht, hb, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rwa [← ht, ← mul_assoc, h3, one_mul] at h2
    have hTop : OpLe (W⁻¹ * Vᵀ) t := by
      have h := sketch_opLe_mul hWinv (sketch_opLe_isometry V hV) (Real.exp_pos _).le
      rwa [mul_one] at h
    refine ⟨W⁻¹ * Vᵀ, t, t, hYop, hTop, (two_mul t).ge, fun w => ?_⟩
    set F := centerCols o (chartPencil M d n X)⁻¹ with hFd
    set y := w - sketchMat Y *ᵥ ((W⁻¹ * Vᵀ) *ᵥ w) with hy
    have e : (F - F * sketchMat Y * (W⁻¹ * Vᵀ)) *ᵥ w = F *ᵥ y := by
      rw [hy, Matrix.sub_mulVec, Matrix.mulVec_sub]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hyS : y ∈ S := by
      refine hVS y ?_
      have h1 : Vᵀ *ᵥ (sketchMat Y *ᵥ ((W⁻¹ * Vᵀ) *ᵥ w)) = Vᵀ *ᵥ w := by
        rw [Matrix.mulVec_mulVec, ← hW, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      rw [hy, Matrix.mulVec_sub, h1, sub_self]
    have hysmall : vlen y ≤ (1 + t * t) * vlen w := by
      refine (sketch_vlen_sub _ _).trans ?_
      have h1 := (hYop ((W⁻¹ * Vᵀ) *ᵥ w)).trans
        (mul_le_mul_of_nonneg_left (hTop w) (Real.exp_pos (2 * a * u)).le)
      linarith
    rw [e]
    refine (hSf y hyS).trans ?_
    refine (mul_le_mul_of_nonneg_left hysmall (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnum (sketch_vlen_nonneg _)
  -- the two exceptional events
  have hm1 : stdGauss (Bd n × Fin r) {Y | ¬ OpLe (sketchMat Y) t} ≤
      ENNReal.ofReal (4 * n * r / t ^ 2) := gauss_opLe (Real.exp_pos _)
  have hm2 : stdGauss (Bd n × Fin r) ((fun Y => Am *ᵥ Y) ⁻¹' SB) ≤
      ENNReal.ofReal (Cb * (r : ℝ) ^ (3 / 2 : ℝ) * b) := by
    have hmeas : Measurable fun Y : Bd n × Fin r → ℝ => Am *ᵥ Y :=
      (Continuous.matrix_mulVec continuous_const continuous_id).measurable
    refine (Measure.le_map_apply hmeas.aemeasurable _).trans ?_
    rw [sketch_gauss_map Am hAm]
    exact hsb r b hr0 (Real.exp_pos _).le
  have hfin : 4 * (n : ℝ) * r / t ^ 2 + Cb * (r : ℝ) ^ (3 / 2 : ℝ) * b ≤
      (960 * (Cr + 1) + 720 * Cb * (Cr + 1) ^ 2) * Real.exp (-(a * u)) := by
    have hpow : ∀ k : ℕ, u ^ k ≤ k.factorial * Real.exp u := by
      intro k
      have h := Real.pow_div_factorial_le_exp u hu0.le k
      rwa [div_le_iff₀ (by positivity), mul_comm] at h
    have hu3 : u ^ 3 ≤ 6 * Real.exp u := by
      simpa [Nat.factorial] using hpow 3
    have hu6 : u ^ 6 ≤ 720 * Real.exp u := by
      simpa [Nat.factorial] using hpow 6
    have ht2 : t ^ 2 = Real.exp (4 * a * u) := by
      rw [ht, ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    have h1 : 4 * (n : ℝ) * r / t ^ 2 ≤ 960 * (Cr + 1) * Real.exp (-(a * u)) := by
      rw [ht2, div_le_iff₀ (Real.exp_pos _)]
      have h2 : (r : ℝ) ≤ (Cr + 1) * (6 * Real.exp u) :=
        hru.trans (mul_le_mul_of_nonneg_left hu3 (by linarith))
      calc 4 * (n : ℝ) * r
          ≤ 4 * (40 * Real.exp (13 / 2 * u)) * ((Cr + 1) * (6 * Real.exp u)) := by gcongr
        _ = 960 * (Cr + 1) * (Real.exp (13 / 2 * u) * Real.exp u) := by ring
        _ ≤ 960 * (Cr + 1) * (Real.exp (-(a * u)) * Real.exp (4 * a * u)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith)
        _ = 960 * (Cr + 1) * Real.exp (-(a * u)) * Real.exp (4 * a * u) := by ring
    have h2 : Cb * (r : ℝ) ^ (3 / 2 : ℝ) * b ≤
        720 * Cb * (Cr + 1) ^ 2 * Real.exp (-(a * u)) := by
      have h3 : (r : ℝ) ^ (3 / 2 : ℝ) ≤ (r : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (r : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr0) (by norm_num)
      have h4 : (r : ℝ) ^ 2 ≤ (Cr + 1) ^ 2 * (720 * Real.exp u) := by
        calc (r : ℝ) ^ 2 ≤ ((Cr + 1) * u ^ 3) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hru 2
          _ = (Cr + 1) ^ 2 * u ^ 6 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hu6 (sq_nonneg _)
      calc Cb * (r : ℝ) ^ (3 / 2 : ℝ) * b
          ≤ Cb * ((Cr + 1) ^ 2 * (720 * Real.exp u)) * b :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h3.trans h4) hCb.le)
              (Real.exp_pos _).le
        _ = 720 * Cb * (Cr + 1) ^ 2 * (Real.exp u * b) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hb, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith)
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hm1 hm2).trans ?_
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  rw [← ENNReal.ofReal_add (by positivity)
    (mul_nonneg (mul_nonneg hCb.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hb0)]
  exact ENNReal.ofReal_le_ofReal hfin

/-! ### Transport of the test -/

/-- The sketch test after a change of the field on the central square, with the same sketch and the
same right inverse, end of the proof of (29.3) [eq:P28]. -/
theorem sketch_transport : ∃ C : ℝ, 0 < C ∧ ∀ (n r : ℕ) (M d s τ q : ℝ) (X X' : Sq n → ℝ)
    (o : Sq n) (Y : Matrix (Bd n) (Fin r) ℝ), 0 < M → FormLe M d n (cvec X) (1 / 2) →
    FormLe M d n (cvec X') (1 / 2) → (∀ x, ¬ InCenter o x → X' x = X x) →
    (∀ x, |X' x - X x| ≤ q) → SketchOK s τ (centerCols o (chartPencil M d n X)⁻¹) Y →
    SketchOK s ((1 + C * n ^ 2 * (q / Real.sqrt M)) * τ)
      (centerCols o (chartPencil M d n X')⁻¹) Y := by
  classical
  obtain ⟨C, hC, hinv⟩ := sketch_inv
  refine ⟨C, hC, fun n r M d s τ q X X' o Y hM hF hF' hout hq h => ?_⟩
  obtain ⟨T, s₁, s₂, hY, hT, hs, he⟩ := h
  have hn : 0 < n := Fin.pos o.1
  have hq0 : 0 ≤ q := (abs_nonneg _).trans (hq o)
  obtain ⟨hu, -⟩ := hinv n M d X hn hM hF
  obtain ⟨hu', hG'⟩ := hinv n M d X' hn hM hF'
  refine ⟨T, s₁, s₂, hY, hT, hs, ?_⟩
  set A := chartPencil M d n X with hA
  set A' := chartPencil M d n X' with hA'
  set δ : Sq n → ℝ := fun x => (X' x - X x) / Real.sqrt M with hδ
  set ind : Sq n → ℝ := fun x => if InCenter o x then 1 else 0 with hind
  have hcol : ∀ H : Matrix (Sq n) (Sq n) ℝ,
      centerCols o H = Matrix.diagonal ind * (H * bdry ℝ n) := by
    intro H
    ext x e
    rw [Matrix.diagonal_mul]
    simp only [centerCols, Matrix.of_apply, hind]
    split_ifs <;> simp
  have hdiff : A' = A - Matrix.diagonal δ := by
    have h1 : Matrix.diagonal (fun x => (d : ℝ) + X' x / Real.sqrt M) =
        Matrix.diagonal (fun x => (d : ℝ) + X x / Real.sqrt M) + Matrix.diagonal δ := by
      rw [Matrix.diagonal_add]
      congr 1
      funext x
      simp only [hδ]
      ring
    simp only [hA, hA', chartPencil, RCLike.ofReal_real_eq_id, id, h1]
    abel
  have hres : A'⁻¹ = A⁻¹ + A'⁻¹ * Matrix.diagonal δ * A⁻¹ := by
    have h1 : Matrix.diagonal δ = A - A' := by
      rw [hdiff]
      abel
    have h2 : A'⁻¹ * Matrix.diagonal δ * A⁻¹ = A'⁻¹ - A⁻¹ := by
      rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
        Matrix.mul_one, Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]
    rw [h2]
    abel
  have hsupp : Matrix.diagonal δ = Matrix.diagonal δ * Matrix.diagonal ind := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases hx : InCenter o x
    · simp only [hind, ite_eq_left hx, mul_one]
    · simp only [hind, hδ, ite_eq_right hx, hout x hx, sub_self, zero_div, mul_zero]
  set L : Matrix (Sq n) (Sq n) ℝ := 1 + Matrix.diagonal ind * A'⁻¹ * Matrix.diagonal δ with hL
  have hfac : centerCols o A'⁻¹ = L * centerCols o A⁻¹ := by
    have h1 : A'⁻¹ * bdry ℝ n =
        A⁻¹ * bdry ℝ n + A'⁻¹ * Matrix.diagonal δ * (Matrix.diagonal ind * (A⁻¹ * bdry ℝ n)) := by
      conv_lhs => rw [hres]
      rw [Matrix.add_mul]
      conv_lhs => arg 2; rw [hsupp]
      simp only [Matrix.mul_assoc]
    rw [hcol, hcol, hL, Matrix.add_mul, Matrix.one_mul]
    conv_lhs => rw [h1]
    rw [Matrix.mul_add]
    simp only [Matrix.mul_assoc]
  have hLop : OpLe L (1 + C * n ^ 2 * (q / Real.sqrt M)) := by
    have h1 : OpLe (Matrix.diagonal ind) 1 := by
      refine sketch_opLe_diagonal _ zero_le_one fun x => ?_
      simp only [hind]
      split_ifs <;> simp
    have h2 : OpLe (Matrix.diagonal δ) (q / Real.sqrt M) := by
      refine sketch_opLe_diagonal _ (div_nonneg hq0 (Real.sqrt_nonneg _)) fun x => ?_
      simp only [hδ, abs_div, abs_of_nonneg (Real.sqrt_nonneg M)]
      exact div_le_div_of_nonneg_right (hq x) (Real.sqrt_nonneg _)
    have h3 := sketch_opLe_mul (sketch_opLe_mul h1 hG' zero_le_one) h2
      (mul_nonneg zero_le_one (by positivity))
    rw [one_mul] at h3
    exact sketch_opLe_add sketch_opLe_one h3
  have e : centerCols o A'⁻¹ - centerCols o A'⁻¹ * Y * T =
      L * (centerCols o A⁻¹ - centerCols o A⁻¹ * Y * T) := by
    rw [hfac, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact sketch_opLe_mul hLop he
    (add_nonneg zero_le_one (mul_nonneg (by positivity)
      (div_nonneg hq0 (Real.sqrt_nonneg _))))

end AndersonEdge.Chart
