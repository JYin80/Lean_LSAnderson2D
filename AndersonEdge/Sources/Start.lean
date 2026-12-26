module

public import AndersonEdge.Sources.Objects

/-!
# The start of the sources

§16.3 [sub:sources-3], first paragraph: the start condition from an exponential bound of the kernel
and the norm of the map from the Euclidean to the first norm, the choice of `C_κ` in
`κ_s = e^{C_κ(1+r)}e^{−(s−r)/100}`, and the size of the regularizer at the end.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-! ### Entries of the commutators and sums over the torus -/

/-- The entries of `∂^jA` are `(w_x − w_z)^j A_{xz}`. -/
private theorem start_derIter_apply {l : ℕ} [NeZero l] (w : Site l → ℝ) (j : ℕ)
    (A : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    derIter w j A x z = ((w x - w z : ℝ) : ℂ) ^ j * A x z := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    have e : derIter w (j + 1) A = der w (derIter w j A) := by
      simp only [derIter, Function.iterate_succ_apply']
    rw [e]
    unfold der diagR
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- `t^j e^{−2t} ≤ j! e^{−t}` for `t ≥ 0`. -/
private theorem start_poly_exp {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    t ^ j * Real.exp (-(2 * t)) ≤ j.factorial * Real.exp (-t) := by
  have h1 : t ^ j ≤ j.factorial * Real.exp t := by
    have h := Real.pow_div_factorial_le_exp t ht j
    rwa [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j), mul_comm] at h
  have h2 : Real.exp t * Real.exp (-(2 * t)) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc t ^ j * Real.exp (-(2 * t)) ≤ j.factorial * Real.exp t * Real.exp (-(2 * t)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = j.factorial * Real.exp (-t) := by rw [mul_assoc, h2]

/-- An entry of `∂^jG` or `∂^j(G*)`, `j ≤ m`, under an exponential bound of the kernel: half of the
decay absorbs the powers of the distance. -/
private theorem start_derEntry {l : ℕ} [NeZero l] (d : RespData l) (φ : Site l → ℝ) (hφ : IsLip φ)
    (rev : Bool) {m j : ℕ} (hj : j ≤ m) {a Φ : ℝ} (ha : 0 < a) (hΦ : 0 ≤ Φ)
    (hG : ∀ x z, ‖d.G x z‖ ≤ Φ * Real.exp (-(a * torusDist x z))) (x z : Site l) :
    ‖srcDer d φ j rev x z‖ ≤ (2 ^ m * m.factorial) * Φ * (1 + Real.sqrt d.h / a) ^ m *
      Real.exp (-(a * torusDist x z / 2)) := by
  have hH : ‖(if rev then d.Gᴴ else d.G) x z‖ ≤ Φ * Real.exp (-(a * torusDist x z)) := by
    cases rev
    · exact hG x z
    · simp only [↓reduceIte, conjTranspose_apply, norm_star]
      rw [transferSquares_torusDist_comm]
      exact hG z x
  have hw : |lipW d φ x - lipW d φ z| ≤ Real.sqrt d.h * torusDist x z := by
    unfold lipW
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hφ x z) (Real.sqrt_nonneg _)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = a * torusDist x z / 2 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt d.h / a := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have e1 : Real.sqrt d.h * torusDist x z = s * 2 * t := by
    rw [hs, ht]; field_simp
  have e2 : a * torusDist x z = 2 * t := by rw [ht]; ring
  rw [← hs, ← ht]
  unfold srcDer
  rw [start_derIter_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [e2] at hH
  rw [e1] at hw
  calc |lipW d φ x - lipW d φ z| ^ j * ‖(if rev then d.Gᴴ else d.G) x z‖
      ≤ (s * 2 * t) ^ j * (Φ * Real.exp (-(2 * t))) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw j) hH (norm_nonneg _) (by positivity)
    _ = Φ * s ^ j * 2 ^ j * (t ^ j * Real.exp (-(2 * t))) := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ Φ * s ^ j * 2 ^ j * (j.factorial * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left (start_poly_exp ht0 j) (by positivity)
    _ ≤ Φ * (1 + s) ^ m * 2 ^ m * (m.factorial * Real.exp (-t)) := by
        have h1 : s ^ j ≤ (1 + s) ^ m :=
          (pow_le_pow_left₀ hs0 (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
        have h2 : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hj
        have h3 : (j.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
        gcongr
    _ = 2 ^ m * m.factorial * Φ * (1 + s) ^ m * Real.exp (-t) := by ring

/-- `∑_t e^{−bt} ≤ 1 + 1/b` over the representatives of a cyclic factor. -/
private theorem start_sum_val {l : ℕ} [NeZero l] {b : ℝ} (hb : 0 < b) :
    ∑ t : ZMod l, Real.exp (-(b * t.val)) ≤ 1 + 1 / b := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-b) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact (Real.exp_pos _).le
  have h1 : ∑ t : ZMod l, Real.exp (-(b * t.val)) ≤ ∑ n ∈ Finset.range l, r ^ n := by
    have e : ∀ n : ℕ, Real.exp (-(b * n)) = r ^ n := fun n => by
      rw [hr, ← Real.exp_natCast_mul]; congr 1; ring
    simp only [e]
    rw [← Finset.sum_image (f := fun n => r ^ n) (g := ZMod.val) (s := Finset.univ)
      (fun x _ y _ h => ZMod.val_injective l h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => pow_nonneg hr0 n
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_range.2 (ZMod.val_lt t)
  have h2 : (∑ n ∈ Finset.range l, r ^ n) * (1 - r) ≤ 1 := by
    rw [geom_sum_mul_neg]; linarith [pow_nonneg hr0 l]
  have h3 : r ≤ 1 / (b + 1) := by
    rw [hr, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (Real.add_one_le_exp b)
  have h4 : b / (b + 1) ≤ 1 - r := by
    have e : b / (b + 1) = 1 - 1 / (b + 1) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_self (by linarith : b + 1 ≠ 0)]
    linarith
  have h5 : (∑ n ∈ Finset.range l, r ^ n) * (b / (b + 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h4 (Finset.sum_nonneg fun n _ => pow_nonneg hr0 n)).trans h2
  have h6 : (∑ n ∈ Finset.range l, r ^ n) ≤ 1 + 1 / b := by
    rw [← mul_div_assoc, div_le_one (by linarith)] at h5
    have e : 1 + 1 / b = (b + 1) / b := by rw [add_div, div_self hb.ne']
    rw [e, le_div_iff₀ hb]
    exact h5
  exact h1.trans h6

/-- `∑_x e^{−b|x−z|} ≤ 2(1 + 1/b)` on a cyclic factor. -/
private theorem start_sum_cyclic {l : ℕ} [NeZero l] {b : ℝ} (hb : 0 < b) (z : ZMod l) :
    ∑ x : ZMod l, Real.exp (-(b * cyclicDist x z)) ≤ 2 * (1 + 1 / b) := by
  have h1 : ∀ x : ZMod l, Real.exp (-(b * cyclicDist x z)) ≤
      Real.exp (-(b * (x - z).val)) + Real.exp (-(b * (z - x).val)) := fun x => by
    unfold cyclicDist
    rcases min_choice (x - z).val (z - x).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  have h2 : ∑ x : ZMod l, Real.exp (-(b * (x - z).val)) =
      ∑ t : ZMod l, Real.exp (-(b * t.val)) :=
    Equiv.sum_comp (Equiv.subRight z) fun t : ZMod l => Real.exp (-(b * t.val))
  have h3 : ∑ x : ZMod l, Real.exp (-(b * (z - x).val)) =
      ∑ t : ZMod l, Real.exp (-(b * t.val)) :=
    Equiv.sum_comp (Equiv.subLeft z) fun t : ZMod l => Real.exp (-(b * t.val))
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_add_distrib, h2, h3]
  linarith [start_sum_val (l := l) hb]

/-- `∑_x e^{−a|x−z|} ≤ 16(1 + 1/a)²` on the torus. -/
private theorem start_sum_torus {l : ℕ} [NeZero l] {a : ℝ} (ha : 0 < a) (z : Site l) :
    ∑ x : Site l, Real.exp (-(a * torusDist x z)) ≤ 16 * (1 + 1 / a) ^ 2 := by
  have h1 : ∀ x : Site l, Real.exp (-(a * torusDist x z)) ≤
      Real.exp (-(a / 2 * cyclicDist x.1 z.1)) *
        Real.exp (-(a / 2 * cyclicDist x.2 z.2)) := fun x => by
    have e1 : (cyclicDist x.1 z.1 : ℝ) ≤ torusDist x z := by
      unfold torusDist; exact_mod_cast le_max_left _ _
    have e2 : (cyclicDist x.2 z.2 : ℝ) ≤ torusDist x z := by
      unfold torusDist; exact_mod_cast le_max_right _ _
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left e1 ha.le, mul_le_mul_of_nonneg_left e2 ha.le]
  have ha2 : 0 < a / 2 := by linarith
  have e3 : 2 * (1 + 1 / (a / 2)) ≤ 4 * (1 + 1 / a) := by
    have e : 1 / (a / 2) = 2 * (1 / a) := by field_simp
    rw [e]; linarith
  have h2 := (start_sum_cyclic ha2 z.1).trans e3
  have h3 := (start_sum_cyclic ha2 z.2).trans e3
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  refine (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (by positivity)).trans (le_of_eq (by ring))

/-- A matrix with entries at most `Pe^{−a|x−z|/2}` applied to `ξ`: the entries are at most
`P‖ξ‖₁` and the square of the second norm is at most `P²W‖ξ‖₁²`, with `W` the sum of
`e^{−a|x−z|}`. -/
private theorem start_column {l : ℕ} [NeZero l] (M : Matrix (Site l) (Site l) ℂ) {P a W : ℝ}
    (hP : 0 ≤ P) (ha : 0 ≤ a)
    (hM : ∀ x z, ‖M x z‖ ≤ P * Real.exp (-(a * torusDist x z / 2)))
    (hW : ∀ z : Site l, ∑ x, Real.exp (-(a * torusDist x z)) ≤ W) (ξ : Site l → ℂ) :
    (∀ x, ‖(M *ᵥ ξ) x‖ ≤ P * ∑ z, ‖ξ z‖) ∧
      ∑ x, ‖(M *ᵥ ξ) x‖ ^ 2 ≤ P ^ 2 * W * (∑ z, ‖ξ z‖) ^ 2 := by
  have h1 : ∀ x, ‖(M *ᵥ ξ) x‖ ≤
      ∑ z, ‖ξ z‖ * (P * Real.exp (-(a * torusDist x z / 2))) := fun x => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hM x z) (norm_nonneg _)
  have hL : 0 ≤ ∑ z, ‖ξ z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨fun x => (h1 x).trans ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have e : Real.exp (-(a * torusDist x z / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ a * torusDist x z := mul_nonneg ha (Nat.cast_nonneg _)
      linarith
    calc ‖ξ z‖ * (P * Real.exp (-(a * torusDist x z / 2))) ≤ ‖ξ z‖ * (P * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e hP) (norm_nonneg _)
      _ = P * ‖ξ z‖ := by ring
  · have h2 : ∀ x, ‖(M *ᵥ ξ) x‖ ^ 2 ≤
        (∑ z, ‖ξ z‖) * ∑ z, ‖ξ z‖ * (P ^ 2 * Real.exp (-(a * torusDist x z))) := fun x => by
      refine (pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2).trans ?_
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => norm_nonneg _)
        (fun z _ => mul_nonneg (norm_nonneg _)
          (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)) fun z _ => le_of_eq ?_
      have e : Real.exp (-(a * torusDist x z / 2)) ^ 2 = Real.exp (-(a * torusDist x z)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, mul_pow, e]; ring
    refine (Finset.sum_le_sum fun x _ => h2 x).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h3 : ∑ z, ∑ x, ‖ξ z‖ * (P ^ 2 * Real.exp (-(a * torusDist x z))) ≤
        ∑ z, ‖ξ z‖ * (P ^ 2 * W) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hW z) (sq_nonneg _)) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left h3 hL).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]; ring

/-! ### The outputs in the entries of `∂^jGξ` -/

/-- `N_j = ∑_x βy_x|(∂^jGξ)_x|²`. -/
private theorem start_outN {l : ℕ} [NeZero l] (d : RespData l) (hβ : 0 ≤ d.β)
    (hy : ∀ x, 0 ≤ d.y x) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    (∀ x, ‖srcOut d φ j rev ξ x‖ = Real.sqrt (d.β * d.y x) * ‖(srcDer d φ j rev *ᵥ ξ) x‖) ∧
      outN d φ j rev ξ = ∑ x, d.β * d.y x * ‖(srcDer d φ j rev *ᵥ ξ) x‖ ^ 2 := by
  have h1 : ∀ x, ‖srcOut d φ j rev ξ x‖ =
      Real.sqrt (d.β * d.y x) * ‖(srcDer d φ j rev *ᵥ ξ) x‖ := fun x => by
    unfold srcOut Rmat
    rw [← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨h1, ?_⟩
  unfold outN l2sq
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h1, mul_pow, Real.sq_sqrt (mul_nonneg hβ (hy x))]

/-- `F_j = 𝔪β ∑_x |(∂^jGξ)_x|⁴`, as the mass is `hy²`. -/
private theorem start_outF {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    outF d φ j rev ξ = ∑ x, d.m * d.β * ‖(srcDer d φ j rev *ᵥ ξ) x‖ ^ 4 := by
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos hh (pow_pos (hy x) 2)
  have h0 : 0 ≤ ∑ x, d.mass x ^ (1 - (4 : ℝ) / 2) * ‖srcOut d φ j rev ξ x‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hmass x).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : outF d φ j rev ξ =
      ∑ x, d.mass x ^ (1 - (4 : ℝ) / 2) * ‖srcOut d φ j rev ξ x‖ ^ (4 : ℝ) := by
    unfold outF wNorm
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  rw [h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : d.mass x ^ (1 - (4 : ℝ) / 2) = (d.mass x)⁻¹ := by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have h3 : ‖srcOut d φ j rev ξ x‖ ^ (4 : ℝ) = ‖srcOut d φ j rev ξ x‖ ^ 4 := by
    rw [← Real.rpow_natCast]; norm_num
  have h4 : Real.sqrt (d.β * d.y x) ^ 4 = (d.β * d.y x) ^ 2 := by
    rw [show Real.sqrt (d.β * d.y x) ^ 4 = (Real.sqrt (d.β * d.y x) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (mul_nonneg hβ.le (hy x).le)]
  have hy0 := (hy x).ne'
  have hm0 := hm.ne'
  have hβ0 := hβ.ne'
  rw [h2, h3, (start_outN d hβ.le (fun x => (hy x).le) φ j rev ξ).1 x, mul_pow, h4]
  unfold RespData.mass RespData.h
  field_simp

/-! ### The start condition -/

/-- The start condition from the kernel, §16.3 [sub:sources-3]: `|G(x,z)| ≤ Φe^{−a|x−z|}`, `y ≤
Φ` and `‖Df‖₁ ≤ K_X|f|` at one state give `StartBounds` with the amplitude `K₀`, if `K₀` is above
the sums of the kernel weighted by `βy`, by `uβ`, and of the entries, with the factor `(1 +
√h/a)^{2m}` of the commutators. -/
theorem start_of_kernel (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l)
    (φ : Site l → ℝ), IsLip φ → ∀ (n : ℕ) (D : Matrix (Site l) (Fin n) ℂ) (a Φ KX K₀ : ℝ),
    0 < d.m → 0 < d.β → (∀ x, 0 < d.y x ∧ d.y x ≤ Φ) →
    (∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im) → 0 < a → a ≤ 1 →
    (∀ x z, ‖d.G x z‖ ≤ Φ * Real.exp (-(a * torusDist x z))) →
    (∀ f, ∑ y, ‖(D *ᵥ f) y‖ ≤ KX * Real.sqrt (∑ i, ‖f i‖ ^ 2)) →
    C * KX ^ 2 * (1 + Real.sqrt d.h / a) ^ (2 * m) *
      (d.β * Φ ^ 3 * (1 + 1 / a) ^ 2 + Real.sqrt (d.m * d.β) * Φ ^ 2 * (1 + 1 / a) + Φ) ≤ K₀ →
    StartBounds d K₀ φ m D := by
  have hfac : (1 : ℝ) ≤ 2 ^ m * m.factorial :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (by exact_mod_cast Nat.factorial_pos m)
  refine ⟨64 * (2 ^ m * m.factorial) ^ 2, by nlinarith, ?_⟩
  intro l _ d φ hφ n D a Φ KX K₀ hm hβ hy hform ha _ hG hD hK rev f j hj
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ m * m.factorial := ⟨_, rfl⟩
  rw [← hc] at hK
  have hc1 : 1 ≤ c := hc ▸ hfac
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (1 + Real.sqrt d.h / a) ^ m := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by
    have : 0 ≤ Real.sqrt d.h / a := by positivity
    rw [hS]; exact one_le_pow₀ (by linarith)
  have h2m : (1 + Real.sqrt d.h / a) ^ (2 * m) = S ^ 2 := by rw [hS, ← pow_mul, mul_comm]
  rw [h2m] at hK
  have hΦ : 0 < Φ := (hy 0).1.trans_le (hy 0).2
  have hc0 : 0 ≤ c := by linarith
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = c * Φ * S := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 16 * (1 + 1 / a) ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  -- the three terms of the hypothesis on `K₀`
  have hmβ : 0 ≤ d.m * d.β := (mul_pos hm hβ).le
  have hT1 : 0 ≤ d.β * Φ ^ 3 * (1 + 1 / a) ^ 2 := by positivity
  have hT2 : 0 ≤ Real.sqrt (d.m * d.β) * Φ ^ 2 * (1 + 1 / a) := by positivity
  have hT3 : 0 ≤ Φ := hΦ.le
  have hpre : 0 ≤ 64 * c ^ 2 * KX ^ 2 * S ^ 2 := by positivity
  have k1 : 64 * c ^ 2 * KX ^ 2 * S ^ 2 * (d.β * Φ ^ 3 * (1 + 1 / a) ^ 2) ≤ K₀ :=
    (mul_le_mul_of_nonneg_left (by linarith) hpre).trans hK
  have k2 : 64 * c ^ 2 * KX ^ 2 * S ^ 2 *
      (Real.sqrt (d.m * d.β) * Φ ^ 2 * (1 + 1 / a)) ≤ K₀ :=
    (mul_le_mul_of_nonneg_left (by linarith) hpre).trans hK
  have k3 : 64 * c ^ 2 * KX ^ 2 * S ^ 2 * Φ ≤ K₀ :=
    (mul_le_mul_of_nonneg_left (by linarith) hpre).trans hK
  have hK0 : 0 ≤ K₀ := le_trans (mul_nonneg hpre hT1) k1
  -- the coefficient vectors
  have hF : ∀ g : Fin n → ℂ, 0 ≤ ∑ i, ‖g i‖ ^ 2 := fun g =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : ∀ g : Fin n → ℂ, K₀ * ∑ i, ‖g i‖ ^ 2 ≤ mapForm d K₀ D g := fun g => by
    unfold mapForm; linarith [hform (D *ᵥ g)]
  have hL0 : ∀ g : Fin n → ℂ, 0 ≤ ∑ y, ‖(D *ᵥ g) y‖ := fun g =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKF : ∀ g : Fin n → ℂ, 0 ≤ KX * Real.sqrt (∑ i, ‖g i‖ ^ 2) := fun g =>
    (hL0 g).trans (hD g)
  have hsq : ∀ g : Fin n → ℂ,
      (∑ y, ‖(D *ᵥ g) y‖) ^ 2 ≤ KX ^ 2 * ∑ i, ‖g i‖ ^ 2 := fun g => by
    refine (pow_le_pow_left₀ (hL0 g) (hD g) 2).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt (hF g)]
  -- the columns of the commutators
  have col := fun g : Fin n → ℂ => start_column (srcDer d φ j rev) hP0 ha.le
    (fun x z => by
      rw [hP, hc, hS]
      exact start_derEntry d φ hφ rev hj ha hΦ.le hG x z)
    (fun z => hW ▸ start_sum_torus ha z) (D *ᵥ g)
  have hsum : ∑ x, ‖(srcDer d φ j rev *ᵥ (D *ᵥ f)) x‖ ^ 2 ≤
      P ^ 2 * W * (KX ^ 2 * ∑ i, ‖f i‖ ^ 2) :=
    (col f).2.trans (mul_le_mul_of_nonneg_left (hsq f) (by positivity))
  refine ⟨?_, ?_, fun _ g => ?_⟩
  · -- `N_j`
    have h1 : outN d φ j rev (D *ᵥ f) ≤
        d.β * Φ * (P ^ 2 * W * (KX ^ 2 * ∑ i, ‖f i‖ ^ 2)) := by
      rw [(start_outN d hβ.le (fun x => (hy x).1.le) φ j rev _).2]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (mul_nonneg hβ.le hΦ.le))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hy x).2 hβ.le) (sq_nonneg _)
    have e : 4 * (d.β * Φ * (P ^ 2 * W * (KX ^ 2 * ∑ i, ‖f i‖ ^ 2))) =
        64 * c ^ 2 * KX ^ 2 * S ^ 2 * (d.β * Φ ^ 3 * (1 + 1 / a) ^ 2) *
          ∑ i, ‖f i‖ ^ 2 := by
      rw [hP, hW]; ring
    have h2 := mul_le_mul_of_nonneg_right k1 (hF f)
    have h3 := hB f
    linarith
  · -- `F_j`
    have h1 : outF d φ j rev (D *ᵥ f) ≤
        d.m * d.β * (P ^ 4 * W * (KX ^ 2 * ∑ i, ‖f i‖ ^ 2) ^ 2) := by
      rw [start_outF d hm hβ (fun x => (hy x).1) φ j rev, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hmβ
      have h4 : ∀ x, ‖(srcDer d φ j rev *ᵥ (D *ᵥ f)) x‖ ^ 4 ≤
          (P ^ 2 * (KX ^ 2 * ∑ i, ‖f i‖ ^ 2)) *
            ‖(srcDer d φ j rev *ᵥ (D *ᵥ f)) x‖ ^ 2 := fun x => by
        have h5 : ‖(srcDer d φ j rev *ᵥ (D *ᵥ f)) x‖ ^ 2 ≤
            P ^ 2 * (KX ^ 2 * ∑ i, ‖f i‖ ^ 2) := by
          refine (pow_le_pow_left₀ (norm_nonneg _) ((col f).1 x) 2).trans ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (hsq f) (sq_nonneg _)
        have h6 := mul_le_mul_of_nonneg_right h5
          (sq_nonneg ‖(srcDer d φ j rev *ᵥ (D *ᵥ f)) x‖)
        exact le_trans (le_of_eq (by ring)) h6
      refine (Finset.sum_le_sum fun x _ => h4 x).trans ?_
      rw [← Finset.mul_sum]
      have hX : 0 ≤ KX ^ 2 * ∑ i, ‖f i‖ ^ 2 := mul_nonneg (sq_nonneg _) (hF f)
      refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg P) hX)).trans
        (le_of_eq (by ring))
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 64 * c ^ 2 * KX ^ 2 * S ^ 2 *
        (Real.sqrt (d.m * d.β) * Φ ^ 2 * (1 + 1 / a)) := ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := hQ ▸ mul_nonneg hpre hT2
    have e1 : Q ^ 2 = 4096 * (d.m * d.β * c ^ 4 * Φ ^ 4 * S ^ 4 * (1 + 1 / a) ^ 2 * KX ^ 4) := by
      have e := Real.sq_sqrt hmβ
      calc Q ^ 2 = 4096 * (c ^ 4 * KX ^ 4 * S ^ 4 * Φ ^ 4 * (1 + 1 / a) ^ 2) *
            Real.sqrt (d.m * d.β) ^ 2 := by rw [hQ]; ring
        _ = _ := by rw [e]; ring
    have e2 : 4 * (d.m * d.β * (P ^ 4 * W * KX ^ 4)) =
        64 * (d.m * d.β * c ^ 4 * Φ ^ 4 * S ^ 4 * (1 + 1 / a) ^ 2 * KX ^ 4) := by
      rw [hP, hW]; ring
    have h7 : 4 * (d.m * d.β * (P ^ 4 * W * KX ^ 4)) ≤ K₀ ^ 2 := by
      have h8 : 0 ≤ d.m * d.β * c ^ 4 * Φ ^ 4 * S ^ 4 * (1 + 1 / a) ^ 2 * KX ^ 4 := by
        positivity
      have h9 : Q ^ 2 ≤ K₀ ^ 2 := pow_le_pow_left₀ hQ0 (hQ ▸ k2) 2
      linarith
    have h10 := mul_le_mul_of_nonneg_right h7 (sq_nonneg (∑ i, ‖f i‖ ^ 2))
    have h11 : (K₀ * ∑ i, ‖f i‖ ^ 2) ^ 2 ≤ mapForm d K₀ D f ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hK0 (hF f)) (hB f) 2
    have e3 : 4 * (d.m * d.β * (P ^ 4 * W * KX ^ 4)) * (∑ i, ‖f i‖ ^ 2) ^ 2 =
        4 * (d.m * d.β * (P ^ 4 * W * (KX ^ 2 * ∑ i, ‖f i‖ ^ 2) ^ 2)) := by ring
    have e4 : K₀ ^ 2 * (∑ i, ‖f i‖ ^ 2) ^ 2 = (K₀ * ∑ i, ‖f i‖ ^ 2) ^ 2 := by ring
    linarith
  · -- `A_j`
    have h1 : ‖srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)‖ ≤
        (∑ y, ‖(D *ᵥ g) y‖) * (P * ∑ y, ‖(D *ᵥ f) y‖) := by
      unfold srcPair
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [norm_mul, Pi.star_apply, norm_star]
      exact mul_le_mul_of_nonneg_left ((col f).1 x) (norm_nonneg _)
    have h2 : ‖srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)‖ ≤
        P * KX ^ 2 * (Real.sqrt (∑ i, ‖g i‖ ^ 2) * Real.sqrt (∑ i, ‖f i‖ ^ 2)) := by
      refine h1.trans ((mul_le_mul (hD g) (mul_le_mul_of_nonneg_left (hD f) hP0)
        (mul_nonneg hP0 (hL0 f)) (hKF g)).trans (le_of_eq (by ring)))
    have h3 : 4 * (P * KX ^ 2) ≤ K₀ := by
      refine le_trans ?_ k3
      have h4 : 4 * c ≤ 64 * c ^ 2 := by nlinarith
      have h5 : S ≤ S ^ 2 := by nlinarith
      have h6 : 4 * c * S ≤ 64 * c ^ 2 * S ^ 2 :=
        mul_le_mul h4 h5 hS0 (by positivity)
      have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg hΦ.le (sq_nonneg KX))
      calc 4 * (P * KX ^ 2) = 4 * c * S * (Φ * KX ^ 2) := by rw [hP]; ring
        _ ≤ 64 * c ^ 2 * S ^ 2 * (Φ * KX ^ 2) := h7
        _ = 64 * c ^ 2 * KX ^ 2 * S ^ 2 * Φ := by ring
    have h8 : ∀ g : Fin n → ℂ,
        Real.sqrt K₀ * Real.sqrt (∑ i, ‖g i‖ ^ 2) ≤ Real.sqrt (mapForm d K₀ D g) := fun g => by
      rw [← Real.sqrt_mul hK0]; exact Real.sqrt_le_sqrt (hB g)
    have h9 := mul_le_mul (h8 g) (h8 f) (by positivity) (Real.sqrt_nonneg _)
    have h10 : Real.sqrt K₀ * Real.sqrt K₀ = K₀ := Real.mul_self_sqrt hK0
    have h11 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg (Real.sqrt_nonneg (∑ i, ‖g i‖ ^ 2)) (Real.sqrt_nonneg (∑ i, ‖f i‖ ^ 2)))
    have e : Real.sqrt K₀ * Real.sqrt (∑ i, ‖g i‖ ^ 2) *
        (Real.sqrt K₀ * Real.sqrt (∑ i, ‖f i‖ ^ 2)) =
        Real.sqrt K₀ * Real.sqrt K₀ *
          (Real.sqrt (∑ i, ‖g i‖ ^ 2) * Real.sqrt (∑ i, ‖f i‖ ^ 2)) := by ring
    rw [e, h10] at h9
    linarith

/-- The initial estimate at the physical time `r` in the form of (24.3) [eq:G61] and (34.4)
[eq:L17]: `|G_r(x,z)| ≤ e^{C(1+r)}exp(−e^{−C(1+r)}h|x−z|)` and `y ≤ e^{C(1+r)}`, with `h =
e^{−X/2}`. -/
def KernelStart {l : ℕ} [NeZero l] (d : RespData l) (CG r X : ℝ) : Prop :=
  (∀ x z, ‖d.G x z‖ ≤ Real.exp (CG * (1 + r)) *
    Real.exp (-(Real.exp (-(CG * (1 + r))) * Real.exp (-X / 2) * torusDist x z))) ∧
  ∀ x, 0 < d.y x ∧ d.y x ≤ Real.exp (CG * (1 + r))

/-- The choice of `C_κ`, §16.3 [sub:sources-3]: at the physical time `r ≥ 60 log u`, with
`β = e^{−(r+X)}/u` and `uγ = e^{−X} ≤ 1`, the initial estimate gives the start condition with
`K₀ = e^{C_κ(1+r)}` for every map with `‖Df‖₁ ≤ 2u^e|f|`. All factors `e^X` cancel. -/
theorem start_edge (CG : ℝ) (hCG : 0 ≤ CG) (m e : ℕ) : ∃ Cκ : ℝ, 0 < Cκ ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (φ : Site l → ℝ), IsLip φ →
    ∀ (n : ℕ) (D : Matrix (Site l) (Fin n) ℂ) (r X : ℝ), 1 ≤ d.m → 0 ≤ X →
    60 * Real.log d.m ≤ r → d.β = Real.exp (-(r + X)) / d.m →
    (∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im) → KernelStart d CG r X →
    (∀ f, ∑ y, ‖(D *ᵥ f) y‖ ≤ 2 * d.m ^ e * Real.sqrt (∑ i, ‖f i‖ ^ 2)) →
    StartBounds d (Real.exp (Cκ * (1 + r))) φ m D := by
  obtain ⟨C, hC1, hC⟩ := start_of_kernel m
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 28 * 4 ^ m * C := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) h1) hC1
  have hQ0 : 0 < Q := by linarith
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hmCG : 0 ≤ (2 * (m : ℝ) + 5) * CG := by positivity
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  refine ⟨Real.log Q + (2 * m + 5) * CG + e / 30 + 1, by positivity, ?_⟩
  intro l _ d φ hφ n D r X hm hX hr hβ hform hK hD
  have hm0 : 0 < d.m := by linarith
  have hr0 : 0 ≤ r := le_trans (mul_nonneg (by norm_num) (Real.log_nonneg hm)) hr
  have hr1 : 0 ≤ CG * (1 + r) := mul_nonneg hCG (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.exp (CG * (1 + r)) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_exp hr1
  have hA0 : 0 < A := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (X / 2) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by linarith)
  have hE0 : 0 < E := by linarith
  have hA' : Real.exp (-(CG * (1 + r))) = A⁻¹ := by rw [hA, Real.exp_neg]
  have hE' : Real.exp (-X / 2) = E⁻¹ := by rw [hE, ← Real.exp_neg, neg_div]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = A⁻¹ * E⁻¹ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by
    rw [ha]
    exact (mul_le_mul (inv_le_one_of_one_le₀ hA1) (inv_le_one_of_one_le₀ hE1)
      (inv_nonneg.2 hE0.le) zero_le_one).trans (one_mul 1).le
  have hβ0 : 0 < d.β := by rw [hβ]; exact div_pos (Real.exp_pos _) hm0
  have hG : ∀ x z, ‖d.G x z‖ ≤ A * Real.exp (-(a * torusDist x z)) := fun x z => by
    have h := hK.1 x z
    rwa [hA', hE', ← hA, ← ha] at h
  have hy : ∀ x, 0 < d.y x ∧ d.y x ≤ A := fun x => hA ▸ hK.2 x
  refine hC l d φ hφ n D a A (2 * d.m ^ e) _ hm0 hβ0 hy hform ha0 ha1 hG hD ?_
  -- the quantities after substitution
  have h1a : 1 / a = A * E := by rw [ha, one_div, mul_inv, inv_inv, inv_inv]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.exp (-r / 2) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; exact (Real.exp_pos _).le
  have hR1 : R ≤ 1 := by rw [hR]; exact Real.exp_le_one_iff.2 (by linarith)
  have hsqrtβ : Real.sqrt (d.m * d.β) = R * E⁻¹ := by
    have h1 : d.m * d.β = (R * E⁻¹) ^ 2 := by
      have e1 : Real.exp (-(r + X)) = (R * E⁻¹) ^ 2 := by
        rw [hR, ← hE', ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
      rw [hβ, ← e1]; field_simp
    rw [h1, Real.sqrt_sq (mul_nonneg hR0 (inv_nonneg.2 hE0.le))]
  have hsqrth : Real.sqrt d.h = R * E⁻¹ / d.m := by
    have h1 : d.h = d.m * d.β / d.m ^ 2 := by
      unfold RespData.h; field_simp
    rw [h1, Real.sqrt_div (mul_pos hm0 hβ0).le, Real.sqrt_sq hm0.le, hsqrtβ]
  have hsa : Real.sqrt d.h / a ≤ A := by
    have h1 : Real.sqrt d.h / a = A * (R / d.m) := by
      rw [div_eq_mul_one_div, h1a, hsqrth]; field_simp
    have h2 : R / d.m ≤ 1 := (div_le_one hm0).2 (hR1.trans hm)
    rw [h1]
    exact (mul_le_mul_of_nonneg_left h2 hA0.le).trans (mul_one A).le
  have hpow : (1 + Real.sqrt d.h / a) ^ (2 * m) ≤ 4 ^ m * A ^ (2 * m) := by
    have h1 : 0 ≤ Real.sqrt d.h / a := by positivity
    refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 + Real.sqrt d.h / a ≤ 2 * A)
      (2 * m)).trans (le_of_eq ?_)
    rw [mul_pow, pow_mul]; norm_num
  have hAE : 1 ≤ A * E := one_le_mul_of_one_le_of_one_le hA1 hE1
  have h1a' : 1 + 1 / a ≤ 2 * (A * E) := by rw [h1a]; linarith
  have h1a0 : 0 ≤ 1 + 1 / a := by positivity
  have hβE : d.β ≤ (E⁻¹) ^ 2 := by
    have h1 : Real.exp (-(r + X)) ≤ (E⁻¹) ^ 2 := by
      rw [← hE', sq, ← Real.exp_add, Real.exp_le_exp]; linarith
    rw [hβ]
    exact (div_le_self (Real.exp_pos _).le hm).trans h1
  have hT1 : d.β * A ^ 3 * (1 + 1 / a) ^ 2 ≤ 4 * A ^ 5 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hβE (by positivity))
      (pow_le_pow_left₀ h1a0 h1a' 2) (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have hT2 : Real.sqrt (d.m * d.β) * A ^ 2 * (1 + 1 / a) ≤ 2 * A ^ 5 := by
    have h1 : R * E⁻¹ * A ^ 2 * (2 * (A * E)) = R * (2 * A ^ 3) := by field_simp
    have h2 : A ^ 3 ≤ A ^ 5 := pow_le_pow_right₀ hA1 (by norm_num)
    rw [hsqrtβ]
    calc R * E⁻¹ * A ^ 2 * (1 + 1 / a) ≤ R * E⁻¹ * A ^ 2 * (2 * (A * E)) :=
          mul_le_mul_of_nonneg_left h1a' (by positivity)
      _ = R * (2 * A ^ 3) := h1
      _ ≤ 1 * (2 * A ^ 3) := mul_le_mul_of_nonneg_right hR1 (by positivity)
      _ ≤ 2 * A ^ 5 := by linarith
  have hT3 : A ≤ A ^ 5 := le_self_pow₀ hA1 (by norm_num)
  have hsum : d.β * A ^ 3 * (1 + 1 / a) ^ 2 + Real.sqrt (d.m * d.β) * A ^ 2 * (1 + 1 / a) + A ≤
      7 * A ^ 5 := by linarith
  have hsum0 : 0 ≤ d.β * A ^ 3 * (1 + 1 / a) ^ 2 +
      Real.sqrt (d.m * d.β) * A ^ 2 * (1 + 1 / a) + A := by positivity
  have hmexp : d.m ≤ Real.exp (r / 60) :=
    (Real.log_le_iff_le_exp hm0).1 (by linarith)
  have hKX : (2 * d.m ^ e) ^ 2 ≤ 4 * Real.exp (e * r / 30) := by
    have h1 : (d.m ^ e) ^ 2 ≤ Real.exp (e * r / 30) := by
      rw [← pow_mul]
      refine (pow_le_pow_left₀ hm0.le hmexp (e * 2)).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [mul_pow]; linarith
  have hC0 : 0 ≤ C := by linarith
  have hfin : Q * A ^ (2 * m + 5) * Real.exp (e * r / 30) ≤
      Real.exp ((Real.log Q + (2 * m + 5) * CG + e / 30 + 1) * (1 + r)) := by
    have h1 : Q * A ^ (2 * m + 5) * Real.exp (e * r / 30) =
        Real.exp (Real.log Q + (2 * m + 5) * CG * (1 + r) + e * r / 30) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hQ0, hA, ← Real.exp_natCast_mul]
      congr 3
      push_cast; ring
    rw [h1, Real.exp_le_exp]
    nlinarith [mul_nonneg hlogQ hr0]
  refine le_trans ?_ hfin
  calc C * (2 * d.m ^ e) ^ 2 * (1 + Real.sqrt d.h / a) ^ (2 * m) *
        (d.β * A ^ 3 * (1 + 1 / a) ^ 2 + Real.sqrt (d.m * d.β) * A ^ 2 * (1 + 1 / a) + A)
      ≤ C * (4 * Real.exp (e * r / 30)) * (4 ^ m * A ^ (2 * m)) * (7 * A ^ 5) := by
        gcongr
    _ = Q * A ^ (2 * m + 5) * Real.exp (e * r / 30) := by rw [hQ, pow_add]; ring

end AndersonEdge
